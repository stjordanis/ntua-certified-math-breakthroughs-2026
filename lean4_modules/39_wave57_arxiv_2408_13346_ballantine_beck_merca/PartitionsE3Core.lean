import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Core Combinatorial Bounds for Ballantine–Beck–Merca Conjecture 1(ii) (`arXiv:2408.13346`)

Establishes:
1. Exact verbatim definitions `pre`, `oddCount`, `distinctCount` from
   `FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`.
2. Upper bound on `distinctCount 3 n`: exact cancellation of length-≤2 distinct partitions with
   repeated-part length-3 partitions gives `distinctCount 3 n ≤ D n - #F` for any
   subset `F ⊆ distincts n` of partitions whose `pre 3` is not `Nodup`.
3. Lower bounds on `oddCount 3 n`:
   - `S1` (odd partitions with `count 1 ≥ 2`): `1 + D (n - 2) ≤ oddCount 3 n` (`n ≥ 3`).
   - `S1 ∪ S2 ∪ S3` (with optional extra disjoint witnesses `E`):
     `1 + D (n - 2) + O3 (n - 7) + O3 (n - 6) + #(E.image (pre 3)) ≤ oddCount 3 n + OcompGe2 (n - 2)`.
4. `S10 = {1, 2, 3, 4, 5, 6, 8, 9, 10, 12}` decomposition, monotonicity of `U10`, and the
   exact integer Pivot Theorem reducing `∀ n ≥ 134, distinctCount 3 n ≤ oddCount 3 n` to
   `∀ m ≥ 73, 12 * (U10 m - U10 (m - 1)) ≤ U10 m`.
-/

namespace Arxiv.«2408.13346»

open Finset Nat

/-- $\mathrm{pre}_j(\lambda)$: the multiset of products of $j$ parts of $\lambda$ chosen at
distinct positions, that is, the monomials of $e_j$ evaluated at the parts of $\lambda$. -/
def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

/-- $o_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts. -/
noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

/-- $d_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with distinct parts. -/
noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

/-! ### Helper membership lemmas & partition counts -/

lemma mem_distincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.distincts n ↔ p.parts.Nodup := by
  simp [Nat.Partition.distincts]

lemma mem_restricted_iff {n : ℕ} {P : ℕ → Prop} [DecidablePred P] {p : Nat.Partition n} :
    p ∈ Nat.Partition.restricted n P ↔ ∀ i ∈ p.parts, P i := by
  simp [Nat.Partition.restricted]

lemma mem_odds_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.odds n ↔ ∀ i ∈ p.parts, Odd i := by
  simp [Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd]

lemma multiset_exists_cons_of_ne_zero {α : Type*} {s : Multiset α} (h : s ≠ 0) :
    ∃ a t, s = a ::ₘ t := by
  rcases Multiset.empty_or_exists_mem s with rfl | ⟨a, ha⟩
  · exact absurd rfl h
  · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    exact ⟨a, t, rfl⟩

lemma multiset_card_eq_three {α : Type*} {t : Multiset α} (ht : t.card = 3) :
    ∃ a b c, t = a ::ₘ b ::ₘ c ::ₘ 0 := by
  have hne : t ≠ 0 := fun h => by rw [h] at ht; simp at ht
  obtain ⟨a, t1, rfl⟩ := multiset_exists_cons_of_ne_zero hne
  have h1 : t1.card = 2 := by simp at ht; omega
  obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.mp h1
  exact ⟨a, b, c, rfl⟩

lemma powersetCard_eq_zero_of_lt {α : Type*} {s : Multiset α} {k : ℕ} (h : s.card < k) :
    s.powersetCard k = 0 :=
  Multiset.card_eq_zero.mp (by rw [Multiset.card_powersetCard, Nat.choose_eq_zero_of_lt h])

lemma powersetCard_zero_succ {α : Type*} (k : ℕ) :
    (0 : Multiset α).powersetCard (k + 1) = 0 :=
  powersetCard_eq_zero_of_lt (by simp)

lemma powersetCard_zero_eq {α : Type*} (A : Multiset α) :
    A.powersetCard 0 = (0 : Multiset α) ::ₘ 0 := by
  have h1 : (A.powersetCard 0).card = 1 := by rw [Multiset.card_powersetCard, Nat.choose_zero_right]
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h1
  have h0 : (0 : Multiset α) ∈ A.powersetCard 0 :=
    Multiset.mem_powersetCard.mpr ⟨Multiset.zero_le _, rfl⟩
  rw [hx, Multiset.mem_singleton] at h0
  rw [hx, h0]; rfl

lemma bind_replicate {α β : Type*} (n : ℕ) (a : α) (f : α → Multiset β) :
    (Multiset.replicate n a).bind f = n • f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul']

/-- Number of distinct-part partitions of `n`. -/
def D (n : ℕ) : ℕ := #(Nat.Partition.distincts n)

/-- Number of odd-part partitions of `n`. -/
def O (n : ℕ) : ℕ := #(Nat.Partition.odds n)

/-- Euler's partition theorem from Mathlib. -/
theorem O_eq_D (n : ℕ) : O n = D n :=
  Nat.Partition.card_odds_eq_card_distincts n

/-- Number of odd-part partitions of `n` with all parts `≥ 3`. -/
def O3 (n : ℕ) : ℕ := #(Nat.Partition.restricted n (fun k => Odd k ∧ 3 ≤ k))

/-- Odd-part partitions of `n` of length `≥ 2` with all parts odd composite `≥ 9`. -/
def OcompGe2 (n : ℕ) : ℕ :=
  #((Nat.Partition.restricted n (fun k => Odd k ∧ 9 ≤ k ∧ ¬ k.Prime)).filter
      (fun p => 2 ≤ p.parts.card))

/-- The 10-element forbidden-tuple basis set. -/
def S10 : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12}

/-- Distinct-part partitions of `m` avoiding all parts in `S10`. -/
def U10Set (m : ℕ) : Finset (Nat.Partition m) :=
  (Nat.Partition.distincts m).filter (fun p => ∀ x ∈ p.parts, x ∉ S10)

/-- Number of distinct-part partitions of `m` avoiding `S10`. -/
def U10 (m : ℕ) : ℕ := #(U10Set m)

/-! ### Section 1: Upper bound on `distinctCount 3 n` -/

lemma distinctCount_eq_card_image (n : ℕ) :
    distinctCount 3 n =
      #(((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter Multiset.Nodup) := by
  unfold distinctCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq]

lemma oddCount_eq_card_image (n : ℕ) :
    oddCount 3 n =
      #(((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter
          (fun m => ∀ x ∈ m, Odd x)) := by
  unfold oddCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq]

/-- If `p` has length `≥ 4` and `(pre 3 p).Nodup`, then `p.parts.Nodup`. -/
lemma parts_nodup_of_card_ge_four_of_pre3_nodup {n : ℕ} {p : Nat.Partition n}
    (hcard : 4 ≤ p.parts.card) (hnodup : (pre 3 p).Nodup) : p.parts.Nodup := by
  by_contra hnot
  rw [Multiset.nodup_iff_count_le_one] at hnot
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  have ha2 : 2 ≤ p.parts.count a := ha
  have hsub : (a ::ₘ a ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hxa : x = a
    · subst hxa; simpa using ha2
    · simp [hxa]
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
  have hr_card : 2 ≤ r.card := by
    have h1 := congr_arg Multiset.card hr
    rw [Multiset.card_add, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at h1
    omega
  have hr_ne : r ≠ 0 := fun h => by rw [h] at hr_card; simp at hr_card
  obtain ⟨b, r', hr'⟩ := multiset_exists_cons_of_ne_zero hr_ne
  have hr'_ne : r' ≠ 0 := fun h => by rw [hr', h] at hr_card; simp at hr_card
  obtain ⟨c, r'', hr''⟩ := multiset_exists_cons_of_ne_zero hr'_ne
  have hp_eq : p.parts = a ::ₘ a ::ₘ b ::ₘ c ::ₘ r'' := by
    rw [hr, hr', hr'']
    simp only [Multiset.cons_add, zero_add]
  have hdup : ¬ ((a ::ₘ a ::ₘ b ::ₘ c ::ₘ r'').powersetCard 3 |>.map Multiset.prod).Nodup := by
    let t : Multiset ℕ := a ::ₘ b ::ₘ c ::ₘ 0
    have h1 : t ∈ (a ::ₘ b ::ₘ c ::ₘ r'').powersetCard 3 := by
      rw [Multiset.mem_powersetCard]
      refine ⟨?_, by simp [t]⟩
      exact Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.cons_le_cons c (Multiset.zero_le _)))
    have h2 : (b ::ₘ c ::ₘ 0 : Multiset ℕ) ∈ (b ::ₘ c ::ₘ r'').powersetCard 2 := by
      rw [Multiset.mem_powersetCard]
      refine ⟨?_, by simp⟩
      exact Multiset.cons_le_cons b (Multiset.cons_le_cons c (Multiset.zero_le _))
    have h3 : (b ::ₘ c ::ₘ 0 : Multiset ℕ) ∈ (a ::ₘ b ::ₘ c ::ₘ r'').powersetCard 2 := by
      rw [Multiset.powersetCard_cons]
      exact Multiset.mem_add.mpr (Or.inl h2)
    have h4 : t ∈ ((a ::ₘ b ::ₘ c ::ₘ r'').powersetCard 2).map (Multiset.cons a) :=
      Multiset.mem_map.mpr ⟨b ::ₘ c ::ₘ 0, h3, rfl⟩
    have hle : (t ::ₘ t ::ₘ 0 : Multiset (Multiset ℕ)) ≤
        (a ::ₘ a ::ₘ b ::ₘ c ::ₘ r'').powersetCard 3 := by
      rw [Multiset.powersetCard_cons]
      have hle1 : (t ::ₘ 0 : Multiset (Multiset ℕ)) ≤ (a ::ₘ b ::ₘ c ::ₘ r'').powersetCard 3 :=
        Multiset.singleton_le.mpr h1
      have hle2 : (t ::ₘ 0 : Multiset (Multiset ℕ)) ≤
          ((a ::ₘ b ::ₘ c ::ₘ r'').powersetCard 2).map (Multiset.cons a) :=
        Multiset.singleton_le.mpr h4
      have hadd := add_le_add hle1 hle2
      simpa using hadd
    have hmap := Multiset.map_le_map (f := Multiset.prod) hle
    intro hnd
    have hnd2 := Multiset.nodup_of_le hmap hnd
    simp at hnd2
  unfold pre at hnodup
  rw [hp_eq] at hnodup
  exact hdup hnodup

/-- If `p` contains 4 distinct elements `a, b, c, d` with `a * b = c * d` and a 5th distinct
element `e`, then `¬ (pre 3 p).Nodup`. -/
lemma not_pre3_nodup_of_forb4 {n : ℕ} {p : Nat.Partition n}
    {a b c d e : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (ha : a ∈ p.parts) (hb : b ∈ p.parts) (hc : c ∈ p.parts)
    (hd : d ∈ p.parts) (he : e ∈ p.parts) (heq : a * b = c * d) :
    ¬ (pre 3 p).Nodup := by
  intro hpre
  let s1 : Multiset ℕ := a ::ₘ b ::ₘ e ::ₘ 0
  let s2 : Multiset ℕ := c ::ₘ d ::ₘ e ::ₘ 0
  have hs1_le : s1 ≤ p.parts := by
    rw [Multiset.le_iff_count]
    intro x
    have hs1_nd : s1.Nodup := by simp [s1, hab, hae, hbe]
    by_cases hx : x ∈ s1
    · rw [Multiset.count_eq_one_of_mem hs1_nd hx]
      have hxp : x ∈ p.parts := by
        simp only [s1, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact Multiset.one_le_count_iff_mem.mpr hxp
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hs2_le : s2 ≤ p.parts := by
    rw [Multiset.le_iff_count]
    intro x
    have hs2_nd : s2.Nodup := by simp [s2, hcd, hce, hde]
    by_cases hx : x ∈ s2
    · rw [Multiset.count_eq_one_of_mem hs2_nd hx]
      have hxp : x ∈ p.parts := by
        simp only [s2, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact Multiset.one_le_count_iff_mem.mpr hxp
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hs1_mem : s1 ∈ p.parts.powersetCard 3 :=
    Multiset.mem_powersetCard.mpr ⟨hs1_le, by simp [s1]⟩
  have hs2_mem : s2 ∈ p.parts.powersetCard 3 :=
    Multiset.mem_powersetCard.mpr ⟨hs2_le, by simp [s2]⟩
  have hne : s1 ≠ s2 := by
    intro h
    have ha_in : a ∈ s2 := h ▸ (by simp [s1] : a ∈ s1)
    simp [s2, hac, had, hae] at ha_in
  have hpair_le : (s1 ::ₘ s2 ::ₘ 0 : Multiset (Multiset ℕ)) ≤ p.parts.powersetCard 3 := by
    rw [Multiset.le_iff_count]
    intro x
    have hnd_pair : (s1 ::ₘ s2 ::ₘ 0 : Multiset (Multiset ℕ)).Nodup := by simp [hne]
    by_cases hx : x ∈ (s1 ::ₘ s2 ::ₘ 0 : Multiset (Multiset ℕ))
    · rw [Multiset.count_eq_one_of_mem hnd_pair hx]
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl
      · exact Multiset.one_le_count_iff_mem.mpr hs1_mem
      · exact Multiset.one_le_count_iff_mem.mpr hs2_mem
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hmap_le := Multiset.map_le_map (f := Multiset.prod) hpair_le
  have hnd_img := Multiset.nodup_of_le hmap_le hpre
  have hprod_eq : s1.prod = s2.prod := by
    simp only [s1, s2, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    calc a * (b * e) = (a * b) * e := (mul_assoc _ _ _).symm
      _ = (c * d) * e := by rw [heq]
      _ = c * (d * e) := mul_assoc _ _ _
  simp [hprod_eq] at hnd_img

/-- Count of distinct-part partitions of `n` (`n ≥ 3`) of length `≤ 2` is `1 + (n - 1) / 2`. -/
lemma card_distincts_len_le_two {n : ℕ} (hn : 3 ≤ n) :
    #((Nat.Partition.distincts n).filter (fun p => p.parts.card ≤ 2)) = 1 + (n - 1) / 2 := by
  let S1 : Finset (Nat.Partition n) := (Nat.Partition.distincts n).filter (fun p => p.parts.card = 1)
  let S2 : Finset (Nat.Partition n) := (Nat.Partition.distincts n).filter (fun p => p.parts.card = 2)
  have hsplit : (Nat.Partition.distincts n).filter (fun p => p.parts.card ≤ 2) = S1 ∪ S2 := by
    ext p
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hc⟩
      have hpos : 0 < p.parts.card := by
        by_contra h0
        have h0' : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
        have hsum := p.parts_sum
        rw [h0'] at hsum; simp at hsum; omega
      have h12 : p.parts.card = 1 ∨ p.parts.card = 2 := by omega
      rcases h12 with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩) <;> exact ⟨hp, by omega⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_filter] at hp1 hp2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hS1 : #S1 = 1 := by
    let hp0 : Nat.Partition n := ⟨n ::ₘ 0, by intro x hx; simp at hx; omega, by simp⟩
    have hEq : S1 = {hp0} := by
      ext p
      simp only [S1, Finset.mem_filter, Finset.mem_singleton, mem_distincts_iff]
      constructor
      · rintro ⟨_, hc⟩
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
        have hsum := p.parts_sum
        rw [ha, Multiset.sum_singleton] at hsum
        ext : 1
        simp only [hp0, ha, hsum]
        rfl
      · rintro rfl
        exact ⟨by simp [hp0], by simp [hp0]⟩
    rw [hEq, Finset.card_singleton]
  have hS2 : #S2 = (n - 1) / 2 := by
    let f : ℕ → Nat.Partition n := fun a =>
      if h : 1 ≤ a ∧ a < n - a then
        ⟨a ::ₘ (n - a) ::ₘ 0, by
          intro x hx
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
          rcases hx with rfl | rfl <;> omega,
          by simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; omega⟩
      else
        ⟨n ::ₘ 0, by intro x hx; simp at hx; omega, by simp⟩
    have hEq : S2 = (Finset.Icc 1 ((n - 1) / 2)).image f := by
      ext p
      simp only [S2, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, mem_distincts_iff]
      constructor
      · rintro ⟨hnd, hc⟩
        obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
        have hab' : p.parts = a ::ₘ b ::ₘ 0 := hab
        have hsum := p.parts_sum
        rw [hab', Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hsum
        have hne : a ≠ b := by
          rw [hab'] at hnd; simpa using hnd
        have ha_pos : 0 < a := p.parts_pos (by rw [hab']; simp)
        have hb_pos : 0 < b := p.parts_pos (by rw [hab']; simp)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨a, ⟨by omega, by omega⟩, ?_⟩
          have hcond : 1 ≤ a ∧ a < n - a := ⟨by omega, by omega⟩
          ext : 1
          simp only [f, dif_pos hcond, hab']
          have hb_eq : n - a = b := by omega
          rw [hb_eq]
        · refine ⟨b, ⟨by omega, by omega⟩, ?_⟩
          have hcond : 1 ≤ b ∧ b < n - b := ⟨by omega, by omega⟩
          ext : 1
          simp only [f, dif_pos hcond, hab']
          have ha_eq : n - b = a := by omega
          rw [ha_eq]
          exact (Multiset.cons_swap a b 0).symm
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
        have hcond : 1 ≤ a ∧ a < n - a := ⟨ha1, by omega⟩
        simp only [f, dif_pos hcond]
        refine ⟨?_, by simp⟩
        simp; omega
    rw [hEq, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hfab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have hca : 1 ≤ a ∧ a < n - a := ⟨ha.1, by omega⟩
      have hcb : 1 ≤ b ∧ b < n - b := ⟨hb.1, by omega⟩
      have hparts := congr_arg Nat.Partition.parts hfab
      simp only [f, dif_pos hca, dif_pos hcb] at hparts
      have ha_mem : a ∈ (b ::ₘ (n - b) ::ₘ 0 : Multiset ℕ) :=
        hparts ▸ (Multiset.mem_cons_self a _)
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha_mem
      rcases ha_mem with rfl | h
      · rfl
      · omega
  rw [hS1, hS2]

/-- Count of non-distinct length-3 partitions of `n` (`n ≥ 3`) is at most `(n - 1) / 2`. -/
lemma card_rep_len_three_le {n : ℕ} (hn : 3 ≤ n) :
    #((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => p.parts.card = 3 ∧ ¬ p.parts.Nodup)) ≤ (n - 1) / 2 := by
  let f : ℕ → Nat.Partition n := fun a =>
    if h : 1 ≤ a ∧ 2 * a < n then
      ⟨a ::ₘ a ::ₘ (n - 2 * a) ::ₘ 0, by
        intro x hx
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega,
        by simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; omega⟩
    else
      ⟨n ::ₘ 0, by intro x hx; simp at hx; omega, by simp⟩
  have hsub : (Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => p.parts.card = 3 ∧ ¬ p.parts.Nodup) ⊆
      (Finset.Icc 1 ((n - 1) / 2)).image f := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hc, hnotnd⟩
    rw [Multiset.nodup_iff_count_le_one] at hnotnd
    push Not at hnotnd
    obtain ⟨a, ha⟩ := hnotnd
    have ha2 : 2 ≤ p.parts.count a := ha
    have hle : (a ::ₘ a ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hxa : x = a
      · subst hxa; simpa using ha2
      · simp [hxa]
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
    have hr_card : r.card = 1 := by
      have h1 := congr_arg Multiset.card hr
      rw [Multiset.card_add, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at h1
      omega
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hr_card
    have hp_parts : p.parts = a ::ₘ a ::ₘ b ::ₘ 0 := by
      rw [hr, hb]
      simp [Multiset.cons_add]
    have ha_pos : 0 < a := p.parts_pos (by rw [hp_parts]; simp)
    have hb_pos : 0 < b := p.parts_pos (by rw [hp_parts]; simp)
    have hsum := p.parts_sum
    rw [hp_parts, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero,
      add_zero] at hsum
    have hcond : 1 ≤ a ∧ 2 * a < n := ⟨by omega, by omega⟩
    rw [Finset.mem_image]
    refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext : 1
    simp only [f, dif_pos hcond, hp_parts]
    have hb_eq : n - 2 * a = b := by omega
    rw [hb_eq]
  calc #((Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => p.parts.card = 3 ∧ ¬ p.parts.Nodup))
      ≤ #((Finset.Icc 1 ((n - 1) / 2)).image f) := Finset.card_le_card hsub
    _ ≤ #(Finset.Icc 1 ((n - 1) / 2)) := Finset.card_image_le
    _ = (n - 1) / 2 := by simp

/-- **Master Upper Bound on `distinctCount 3 n`:** For every `n ≥ 3` and every subset
`F ⊆ Nat.Partition.distincts n` of partitions whose `pre 3` is not `Nodup`,
`distinctCount 3 n ≤ D n - #F`. -/
theorem distinctCount_three_le_sub {n : ℕ} (hn : 3 ≤ n)
    (F : Finset (Nat.Partition n))
    (hF_sub : F ⊆ Nat.Partition.distincts n)
    (hF_bad : ∀ p ∈ F, ¬ (pre 3 p).Nodup) :
    distinctCount 3 n ≤ D n - #F := by
  rw [distinctCount_eq_card_image]
  let D_le2 := (Nat.Partition.distincts n).filter (fun p => p.parts.card ≤ 2)
  let D_ge3 := (Nat.Partition.distincts n).filter (fun p => 3 ≤ p.parts.card)
  let Rep3 := (Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => p.parts.card = 3 ∧ ¬ p.parts.Nodup)
  let Target := ((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter Multiset.Nodup
  have hcov : Target ⊆ ({0} : Finset (Multiset ℕ)) ∪ (Rep3.image (pre 3)) ∪
      ((D_ge3 \ F).image (pre 3)) := by
    intro m hm
    simp only [Target, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hm
    obtain ⟨⟨p, rfl⟩, hnd⟩ := hm
    by_cases hle2 : p.parts.card ≤ 2
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_singleton]
      unfold pre
      rw [powersetCard_eq_zero_of_lt (by omega)]
      rfl
    · push Not at hle2
      by_cases h3 : p.parts.card = 3
      · by_cases hpnd : p.parts.Nodup
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
          · exact Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr hpnd, by omega⟩
          · intro hpF; exact hF_bad p hpF hnd
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, hpnd⟩, rfl⟩
      · have h4 : 4 ≤ p.parts.card := by omega
        have hpnd : p.parts.Nodup := parts_nodup_of_card_ge_four_of_pre3_nodup h4 hnd
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr hpnd, by omega⟩
        · intro hpF; exact hF_bad p hpF hnd
  have hF_in_ge3 : F ⊆ D_ge3 := by
    intro p hpF
    have hpd := hF_sub hpF
    refine Finset.mem_filter.mpr ⟨hpd, ?_⟩
    by_contra hlt
    push Not at hlt
    have hpre0 : pre 3 p = 0 := by
      unfold pre
      rw [powersetCard_eq_zero_of_lt (by omega)]
      rfl
    exact hF_bad p hpF (by rw [hpre0]; exact Multiset.nodup_zero)
  have hD_split : D n = #D_le2 + #D_ge3 := by
    unfold D
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Nat.Partition.distincts n) (p := fun p : Nat.Partition n => p.parts.card ≤ 2)
    rw [← h1]
    congr 1
    congr 1
    ext p
    simp only [D_ge3, Finset.mem_filter]
    exact and_congr_right fun _ => by omega
  have hle2_card : #D_le2 = 1 + (n - 1) / 2 := card_distincts_len_le_two hn
  have hrep_card : #Rep3 ≤ (n - 1) / 2 := card_rep_len_three_le hn
  have hcard_le : #Target ≤ 1 + #Rep3 + #(D_ge3 \ F) := by
    calc #Target
        ≤ #(({0} : Finset (Multiset ℕ)) ∪ (Rep3.image (pre 3)) ∪ ((D_ge3 \ F).image (pre 3))) :=
          Finset.card_le_card hcov
      _ ≤ #(({0} : Finset (Multiset ℕ)) ∪ (Rep3.image (pre 3))) + #((D_ge3 \ F).image (pre 3)) :=
          Finset.card_union_le _ _
      _ ≤ #({0} : Finset (Multiset ℕ)) + #(Rep3.image (pre 3)) + #((D_ge3 \ F).image (pre 3)) :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + #Rep3 + #(D_ge3 \ F) := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le 1) Finset.card_image_le
  have hsdiff : #(D_ge3 \ F) = #D_ge3 - #F := Finset.card_sdiff_of_subset hF_in_ge3
  have hF_le_ge3 : #F ≤ #D_ge3 := Finset.card_le_card hF_in_ge3
  change #Target ≤ D n - #F
  omega

/-! ### Section 2: Injectivity of `pre 3` on `S1`, `S2`, `S3` and lower bounds on `oddCount 3 n` -/

lemma powersetCard_add_one (A B : Multiset ℕ) :
    (A + B).powersetCard 1 = A.powersetCard 1 + B.powersetCard 1 := by
  simp [Multiset.powersetCard_one]

lemma powersetCard_add_two (A B : Multiset ℕ) :
    (A + B).powersetCard 2 =
      A.powersetCard 2 +
      ((A.powersetCard 1).bind fun s => (B.powersetCard 1).map (s + ·)) +
      B.powersetCard 2 := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [zero_add, powersetCard_zero_succ 1, powersetCard_zero_succ 0, Multiset.zero_bind,
      zero_add, zero_add]
  | cons a A ih =>
    rw [Multiset.cons_add, Multiset.powersetCard_cons, Multiset.powersetCard_cons,
      Multiset.powersetCard_cons, ih, powersetCard_add_one, Multiset.map_add,
      Multiset.add_bind]
    have hmap_eq : (A.powersetCard 0).map (Multiset.cons a) = (a ::ₘ 0) ::ₘ 0 := by
      rw [powersetCard_zero_eq]; rfl
    rw [hmap_eq, Multiset.cons_bind, Multiset.zero_bind, add_zero]
    have hcons : ((B.powersetCard 1).map (Multiset.cons a)) =
        (B.powersetCard 1).map (fun x => (a ::ₘ 0) + x) :=
      Multiset.map_congr rfl fun x _ => by simp
    rw [hcons]
    abel

lemma powersetCard_add_three (A B : Multiset ℕ) :
    (A + B).powersetCard 3 =
      A.powersetCard 3 +
      ((A.powersetCard 2).bind fun s => (B.powersetCard 1).map (s + ·)) +
      ((A.powersetCard 1).bind fun s => (B.powersetCard 2).map (s + ·)) +
      B.powersetCard 3 := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [zero_add, powersetCard_zero_succ 2, powersetCard_zero_succ 1, powersetCard_zero_succ 0,
      Multiset.zero_bind, Multiset.zero_bind, zero_add, zero_add, zero_add]
  | cons a A ih =>
    rw [Multiset.cons_add, Multiset.powersetCard_cons, Multiset.powersetCard_cons,
      Multiset.powersetCard_cons, Multiset.powersetCard_cons, ih, powersetCard_add_two,
      Multiset.map_add, Multiset.map_add, Multiset.add_bind, Multiset.add_bind]
    have h0 : (A.powersetCard 0).map (Multiset.cons a) = (a ::ₘ 0) ::ₘ 0 := by
      rw [powersetCard_zero_eq]; rfl
    rw [h0, Multiset.cons_bind, Multiset.zero_bind, add_zero]
    have hB2 : (B.powersetCard 2).map (Multiset.cons a) =
        (B.powersetCard 2).map (fun x => (a ::ₘ 0) + x) :=
      Multiset.map_congr rfl fun x _ => by simp
    have hAB1 : (((A.powersetCard 1).bind fun s => (B.powersetCard 1).map (s + ·)).map (Multiset.cons a)) =
        (((A.powersetCard 1).map (Multiset.cons a)).bind fun s => (B.powersetCard 1).map (s + ·)) := by
      rw [Multiset.map_bind, Multiset.bind_map]
      refine Multiset.bind_congr fun s _ => ?_
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => by simp [Multiset.cons_add]
    rw [hB2, hAB1]
    abel

lemma powersetCard_replicate (c m k : ℕ) :
    (Multiset.replicate c m).powersetCard k =
      Multiset.replicate (c.choose k) (Multiset.replicate k m) := by
  induction c generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [powersetCard_zero_succ]
  | succ c ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Multiset.replicate_succ, Multiset.powersetCard_cons, ih (k + 1), ih k,
        Multiset.map_replicate, Multiset.replicate_succ, Nat.choose_succ_succ,
        ← Multiset.replicate_add, add_comm]

lemma count_map_prod_bind_replicate (c m k : ℕ) (T : Multiset (Multiset ℕ)) (val : ℕ) :
    (((Multiset.replicate c m).powersetCard k).bind
        (fun s => T.map (s + ·)) |>.map Multiset.prod).count val =
      c.choose k * (T.filter (fun t => m ^ k * t.prod = val)).card := by
  rw [powersetCard_replicate, bind_replicate, Multiset.map_nsmul, Multiset.count_nsmul,
    Multiset.map_map, Multiset.count_map]
  congr 1
  simp only [Function.comp_def, Multiset.prod_add, Multiset.prod_replicate, eq_comm]

lemma count_map_prod_replicate3 (c m val : ℕ) :
    (((Multiset.replicate c m).powersetCard 3).map Multiset.prod).count val =
      if m ^ 3 = val then c.choose 3 else 0 := by
  rw [powersetCard_replicate, Multiset.map_replicate, Multiset.prod_replicate,
    Multiset.count_replicate]

lemma multiset_eq_replicate_add_filter (s : Multiset ℕ) (m : ℕ) :
    s = Multiset.replicate (s.count m) m + s.filter (· ≠ m) := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases h : x = m
  · subst h; simp
  · simp [h, Ne.symm h]

lemma choose_three_inj_of_ge_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.choose 3 = b.choose 3) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h2 : a.choose 3 < (a + 1).choose 3 := by
      have hsucc : (a + 1).choose 3 = a.choose 2 + a.choose 3 := Nat.choose_succ_succ a 2
      have hpos : 0 < a.choose 2 := Nat.choose_pos ha
      omega
    have hle : (a + 1).choose 3 ≤ b.choose 3 := Nat.choose_le_choose 3 hlt
    omega
  · have h2 : b.choose 3 < (b + 1).choose 3 := by
      have hsucc : (b + 1).choose 3 = b.choose 2 + b.choose 3 := Nat.choose_succ_succ b 2
      have hpos : 0 < b.choose 2 := Nat.choose_pos hb
      omega
    have hle : (b + 1).choose 3 ≤ a.choose 3 := Nat.choose_le_choose 3 hgt
    omega

lemma choose_two_inj_of_ge_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.choose 2 = b.choose 2) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h2 : a.choose 2 < (a + 1).choose 2 := by
      have hsucc : (a + 1).choose 2 = a.choose 1 + a.choose 2 := Nat.choose_succ_succ a 1
      have hpos : 0 < a.choose 1 := by simp; omega
      omega
    have hle : (a + 1).choose 2 ≤ b.choose 2 := Nat.choose_le_choose 2 hlt
    omega
  · have h2 : b.choose 2 < (b + 1).choose 2 := by
      have hsucc : (b + 1).choose 2 = b.choose 1 + b.choose 2 := Nat.choose_succ_succ b 1
      have hpos : 0 < b.choose 1 := by simp; omega
      omega
    have hle : (b + 1).choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 hgt
    omega

lemma powersetCard_filter_lt_eq {r1 r2 : Multiset ℕ} {x : ℕ}
    (h : ∀ y < x, r1.count y = r2.count y) {k : ℕ} {P : Multiset ℕ → Prop} [DecidablePred P]
    (hP1 : ∀ t ∈ r1.powersetCard k, P t → ∀ y ∈ t, y < x)
    (hP2 : ∀ t ∈ r2.powersetCard k, P t → ∀ y ∈ t, y < x) :
    ((r1.powersetCard k).filter P).card = ((r2.powersetCard k).filter P).card := by
  have hfilt : r1.filter (· < x) = r2.filter (· < x) := by
    ext y
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with hy
    · exact h y hy
    · rfl
  have hsub : ∀ (r : Multiset ℕ),
      (∀ t ∈ r.powersetCard k, P t → ∀ y ∈ t, y < x) →
      (r.powersetCard k).filter P = ((r.filter (· < x)).powersetCard k).filter P := by
    intro r hP
    ext t
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with hPt
    · by_cases hmem : t ∈ r.powersetCard k
      · have hall : ∀ y ∈ t, y < x := hP t hmem hPt
        have hsplit : r = r.filter (· < x) + r.filter (fun y => ¬ y < x) :=
          (Multiset.filter_add_not (· < x) r).symm
        have hadd : ∀ (A B : Multiset ℕ) (m : ℕ), (∀ z ∈ B, z ∉ t) →
            ((A + B).powersetCard m).count t = (A.powersetCard m).count t := by
          intro A B m hB
          induction B using Multiset.induction_on generalizing m with
          | empty => simp
          | cons z B' ih =>
            have hz_not : z ∉ t := hB z (Multiset.mem_cons_self z B')
            cases m with
            | zero => simp
            | succ m' =>
              rw [Multiset.add_cons, Multiset.powersetCard_cons, Multiset.count_add]
              rw [ih (m' + 1) (fun w hw => hB w (Multiset.mem_cons_of_mem hw))]
              have hzero : (((A + B').powersetCard m').map (Multiset.cons z)).count t = 0 := by
                rw [Multiset.count_eq_zero]
                intro hm
                obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hm
                exact hz_not (Multiset.mem_cons_self z u)
              rw [hzero, add_zero]
        conv_lhs => rw [hsplit]
        exact hadd (r.filter (· < x)) (r.filter (fun z => ¬ z < x)) k (fun z hz hzt =>
          (Multiset.mem_filter.mp hz).2 (hall z hzt))
      · have hmem2 : t ∉ (r.filter (· < x)).powersetCard k := by
          intro hm2
          apply hmem
          rw [Multiset.mem_powersetCard] at hm2 ⊢
          exact ⟨hm2.1.trans (Multiset.filter_le _ _), hm2.2⟩
        rw [Multiset.count_eq_zero.mpr hmem, Multiset.count_eq_zero.mpr hmem2]
    · rfl
  rw [hsub r1 hP1, hsub r2 hP2, hfilt]

lemma card_powersetCard_one_prod (r : Multiset ℕ) {B : ℕ} (hB : 0 < B) (x : ℕ) :
    ((r.powersetCard 1).filter (fun t => B * t.prod = B * x)).card = r.count x := by
  rw [Multiset.powersetCard_one, Multiset.filter_map, Multiset.card_map,
    Multiset.count_eq_card_filter_eq]
  congr 1
  refine Multiset.filter_congr fun a _ => ?_
  simp only [Function.comp_apply, Multiset.prod_singleton]
  exact ⟨fun h => (Nat.eq_of_mul_eq_mul_left hB h).symm, fun h => by rw [h]⟩

/-- **Injectivity Theorem 1 (`S1`):** `pre 3` is strictly injective on all partitions with
`2 ≤ p.parts.count 1`. -/
theorem pre3_inj_on_S1 {n : ℕ} {p q : Nat.Partition n}
    (hp : 2 ≤ p.parts.count 1) (hq : 2 ≤ q.parts.count 1)
    (heq : pre 3 p = pre 3 q) : p = q := by
  have hc1 : p.parts.count 1 = q.parts.count 1 := by
    have hcnt := congr_arg (fun m => m.count 1) heq
    have hone : ∀ (r : Nat.Partition n), (pre 3 r).count 1 = (r.parts.count 1).choose 3 := by
      intro r
      have hsplit := multiset_eq_replicate_add_filter r.parts 1
      set c := r.parts.count 1
      set rem := r.parts.filter (· ≠ 1)
      have hrem_gt : ∀ y ∈ rem, 2 ≤ y := by
        intro y hy
        have h1 := (Multiset.mem_filter.mp hy).1
        have h2 := (Multiset.mem_filter.mp hy).2
        have h3 := r.parts_pos h1
        omega
      unfold pre
      rw [hsplit, powersetCard_add_three]
      simp only [Multiset.map_add, Multiset.count_add]
      rw [count_map_prod_replicate3, count_map_prod_bind_replicate, count_map_prod_bind_replicate]
      have h0_1 : ((rem.powersetCard 1).filter (fun t => 1 ^ 2 * t.prod = 1)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro t ht
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp ht.2
        have ha : 2 ≤ a := hrem_gt a (Multiset.singleton_le.mp ht.1)
        simp; omega
      have h0_2 : ((rem.powersetCard 2).filter (fun t => 1 ^ 1 * t.prod = 1)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro t ht
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.2
        have ha : 2 ≤ a := hrem_gt a (Multiset.mem_of_le ht.1 (by simp))
        have hb : 2 ≤ b := hrem_gt b (Multiset.mem_of_le ht.1 (by simp))
        intro hprod
        have hprod' : a * b = 1 := by simpa using hprod
        nlinarith
      have h0_3 : ((rem.powersetCard 3).map Multiset.prod).count 1 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hm
        obtain ⟨t, ht, htp⟩ := Multiset.mem_map.mp hm
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, b, c, rfl⟩ := multiset_card_eq_three ht.2
        have ha : 2 ≤ a := hrem_gt a (Multiset.mem_of_le ht.1 (by simp))
        have hb : 2 ≤ b := hrem_gt b (Multiset.mem_of_le ht.1 (by simp))
        have hc : 2 ≤ c := hrem_gt c (Multiset.mem_of_le ht.1 (by simp))
        have htp' : a * (b * c) = 1 := by simpa using htp
        have hbc : 4 ≤ b * c := by nlinarith
        nlinarith
      rw [h0_1, h0_2, h0_3]
      simp
    rw [hone p, hone q] at hcnt
    exact choose_three_inj_of_ge_two hp hq hcnt
  set c := p.parts.count 1
  set rp := p.parts.filter (· ≠ 1)
  set rq := q.parts.filter (· ≠ 1)
  have hrp_gt : ∀ y ∈ rp, 2 ≤ y := fun y hy => by
    have := p.parts_pos (Multiset.mem_filter.mp hy).1
    have := (Multiset.mem_filter.mp hy).2; omega
  have hrq_gt : ∀ y ∈ rq, 2 ≤ y := fun y hy => by
    have := q.parts_pos (Multiset.mem_filter.mp hy).1
    have := (Multiset.mem_filter.mp hy).2; omega
  have hcount_rem : ∀ x, rp.count x = rq.count x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx2 : x < 2
      · have h1 : rp.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hrp_gt x h; omega)
        have h2 : rq.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hrq_gt x h; omega)
        rw [h1, h2]
      · push Not at hx2
        have hcnt := congr_arg (fun m => m.count x) heq
        have hdecomp : ∀ (r : Nat.Partition n) (rem : Multiset ℕ),
            r.parts = Multiset.replicate c 1 + rem →
            (pre 3 r).count x =
              c.choose 2 * rem.count x +
              c.choose 1 * ((rem.powersetCard 2).filter (fun t => 1 ^ 1 * t.prod = x)).card +
              ((rem.powersetCard 3).filter (fun t => t.prod = x)).card := by
          intro r rem hsp
          unfold pre
          rw [hsp, powersetCard_add_three]
          simp only [Multiset.map_add, Multiset.count_add]
          rw [count_map_prod_replicate3, count_map_prod_bind_replicate,
            count_map_prod_bind_replicate, Multiset.count_map]
          have h1x : (1 : ℕ) ^ 3 ≠ x := by simp; omega
          rw [if_neg h1x, zero_add]
          have h1c : ((rem.powersetCard 1).filter (fun t => 1 ^ 2 * t.prod = x)).card = rem.count x := by
            simpa using card_powersetCard_one_prod rem (B := 1) one_pos x
          rw [h1c]
          simp_rw [eq_comm]
        have hp_sp : p.parts = Multiset.replicate c 1 + rp := multiset_eq_replicate_add_filter p.parts 1
        have hq_sp : q.parts = Multiset.replicate c 1 + rq := by
          rw [hc1]; exact multiset_eq_replicate_add_filter q.parts 1
        rw [hdecomp p rp hp_sp, hdecomp q rq hq_sp] at hcnt
        have hlt2 : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 2 ≤ y) →
            ∀ t ∈ rem.powersetCard 2, 1 ^ 1 * t.prod = x → ∀ y ∈ t, y < x := by
          intro rem hgt t ht hprod y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.2
          have ha : 2 ≤ a := hgt a (Multiset.mem_of_le ht.1 (by simp))
          have hb : 2 ≤ b := hgt b (Multiset.mem_of_le ht.1 (by simp))
          have hprod' : a * b = x := by simpa using hprod
          have hy' : y = a ∨ y = b := by simpa using hy
          rcases hy' with rfl | rfl <;> nlinarith
        have hlt3 : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 2 ≤ y) →
            ∀ t ∈ rem.powersetCard 3, t.prod = x → ∀ y ∈ t, y < x := by
          intro rem hgt t ht hprod y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hy
          have hu_card : u.card = 2 := by
            have := congr_arg Multiset.card hu
            simp only [Multiset.card_cons] at this; omega
          obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hu_card
          have ha : 2 ≤ a := hgt a (Multiset.mem_of_le ht.1 (by rw [hu]; simp))
          have hb : 2 ≤ b := hgt b (Multiset.mem_of_le ht.1 (by rw [hu]; simp))
          have hy_ge : 2 ≤ y := hgt y (Multiset.mem_of_le ht.1 hy)
          have hab : 4 ≤ a * b := by nlinarith
          have hprod' : y * (a * b) = x := by
            rw [hu] at hprod; simpa using hprod
          nlinarith
        have h2eq := powersetCard_filter_lt_eq ih (hlt2 rp hrp_gt) (hlt2 rq hrq_gt)
        have h3eq := powersetCard_filter_lt_eq ih (hlt3 rp hrp_gt) (hlt3 rq hrq_gt)
        rw [h2eq, h3eq] at hcnt
        have hc2_pos : 0 < c.choose 2 := Nat.choose_pos hp
        have hmul : c.choose 2 * rp.count x = c.choose 2 * rq.count x := by omega
        exact Nat.eq_of_mul_eq_mul_left hc2_pos hmul
  ext : 1
  rw [multiset_eq_replicate_add_filter p.parts 1, multiset_eq_replicate_add_filter q.parts 1]
  change Multiset.replicate c 1 + rp = Multiset.replicate (q.parts.count 1) 1 + rq
  rw [← hc1]
  congr 1
  ext x
  exact hcount_rem x

/-- **Injectivity Theorem 2 (`S2`):** `pre 3` is strictly injective on odd-part partitions with
`p.parts.count 1 = 1` and `2 ≤ p.parts.count 3`. -/
theorem pre3_inj_on_S2 {n : ℕ} {p q : Nat.Partition n}
    (hp_odd : ∀ x ∈ p.parts, Odd x) (hq_odd : ∀ x ∈ q.parts, Odd x)
    (hp1 : p.parts.count 1 = 1) (hq1 : q.parts.count 1 = 1)
    (hp3 : 2 ≤ p.parts.count 3) (hq3 : 2 ≤ q.parts.count 3)
    (heq : pre 3 p = pre 3 q) : p = q := by
  have hge5 : ∀ (r : Nat.Partition n), (∀ x ∈ r.parts, Odd x) →
      ∀ y ∈ (r.parts.filter (· ≠ 1)).filter (· ≠ 3), 5 ≤ y := by
    intro r hodd y hy
    have h1 := Multiset.mem_filter.mp hy
    have h2 := Multiset.mem_filter.mp h1.1
    rcases hodd y h2.1 with ⟨k, hk⟩
    omega
  have hc3 : p.parts.count 3 = q.parts.count 3 := by
    have hcnt := congr_arg (fun m => m.count 9) heq
    have hnine : ∀ (r : Nat.Partition n), (∀ x ∈ r.parts, Odd x) → r.parts.count 1 = 1 →
        (pre 3 r).count 9 = (r.parts.count 3).choose 2 := by
      intro r hodd hr1
      set r1 := r.parts.filter (· ≠ 1)
      have hr_sp : r.parts = 1 ::ₘ r1 := by
        simpa [hr1] using multiset_eq_replicate_add_filter r.parts 1
      have hr1_ge3 : ∀ y ∈ r1, 3 ≤ y := fun y hy => by
        have h1 := Multiset.mem_filter.mp hy
        rcases hodd y h1.1 with ⟨k, hk⟩; omega
      have hpc3 : r.parts.powersetCard 3 =
          (r1.powersetCard 2).map (Multiset.cons 1) + r1.powersetCard 3 := by
        rw [hr_sp, Multiset.powersetCard_cons, add_comm]
      unfold pre
      rw [hpc3, Multiset.map_add, Multiset.count_add, Multiset.map_map]
      have h0_3 : ((r1.powersetCard 3).map Multiset.prod).count 9 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hm
        obtain ⟨t, ht, htp⟩ := Multiset.mem_map.mp hm
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, b, c, rfl⟩ := multiset_card_eq_three ht.2
        have ha : 3 ≤ a := hr1_ge3 a (Multiset.mem_of_le ht.1 (by simp))
        have hb : 3 ≤ b := hr1_ge3 b (Multiset.mem_of_le ht.1 (by simp))
        have hc : 3 ≤ c := hr1_ge3 c (Multiset.mem_of_le ht.1 (by simp))
        have hbc : 9 ≤ b * c := by nlinarith
        have htp' : a * (b * c) = 9 := by simpa using htp
        nlinarith
      rw [h0_3, add_zero]
      have hcomp : Multiset.prod ∘ Multiset.cons 1 = Multiset.prod := by
        ext t; simp
      rw [hcomp]
      set c := r1.count 3
      have hc_eq : c = r.parts.count 3 := by
        simp [c, r1]
      set rem := r1.filter (· ≠ 3)
      have hrem_ge5 : ∀ y ∈ rem, 5 ≤ y := hge5 r hodd
      have hr1_sp : r1 = Multiset.replicate c 3 + rem := multiset_eq_replicate_add_filter r1 3
      rw [hr1_sp, powersetCard_add_two]
      simp only [Multiset.map_add, Multiset.count_add]
      have hA : ((Multiset.replicate c 3).powersetCard 2 |>.map Multiset.prod).count 9 = c.choose 2 := by
        rw [powersetCard_replicate, Multiset.map_replicate, Multiset.prod_replicate,
          Multiset.count_replicate]
        simp
      have hB : ((((Multiset.replicate c 3).powersetCard 1).bind
          (fun a => (rem.powersetCard 1).map (a + ·))).map Multiset.prod).count 9 = 0 := by
        rw [count_map_prod_bind_replicate, Nat.mul_eq_zero]
        right
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro t ht
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp ht.2
        have ha : 5 ≤ a := hrem_ge5 a (Multiset.singleton_le.mp ht.1)
        simp; omega
      have hC : ((rem.powersetCard 2).map Multiset.prod).count 9 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hm
        obtain ⟨t, ht, htp⟩ := Multiset.mem_map.mp hm
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.2
        have ha : 5 ≤ a := hrem_ge5 a (Multiset.mem_of_le ht.1 (by simp))
        have hb : 5 ≤ b := hrem_ge5 b (Multiset.mem_of_le ht.1 (by simp))
        have htp' : a * b = 9 := by simpa using htp
        nlinarith
      rw [hA, hB, hC, hc_eq]; omega
    rw [hnine p hp_odd hp1, hnine q hq_odd hq1] at hcnt
    exact choose_two_inj_of_ge_two hp3 hq3 hcnt
  set c := p.parts.count 3
  set rp1 := p.parts.filter (· ≠ 1)
  set rq1 := q.parts.filter (· ≠ 1)
  set rp := rp1.filter (· ≠ 3)
  set rq := rq1.filter (· ≠ 3)
  have hrp_ge5 : ∀ y ∈ rp, 5 ≤ y := hge5 p hp_odd
  have hrq_ge5 : ∀ y ∈ rq, 5 ≤ y := hge5 q hq_odd
  have hcount_rem : ∀ x, rp.count x = rq.count x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx5 : x < 5
      · have h1 : rp.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hrp_ge5 x h; omega)
        have h2 : rq.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hrq_ge5 x h; omega)
        rw [h1, h2]
      · push Not at hx5
        have hcnt := congr_arg (fun m => m.count (3 * x)) heq
        have hdecomp : ∀ (r : Nat.Partition n) (r1 rem : Multiset ℕ),
            r.parts = 1 ::ₘ r1 → r1 = Multiset.replicate c 3 + rem →
            (pre 3 r).count (3 * x) =
              (if 9 = 3 * x then c.choose 2 else 0) +
              c * rem.count x +
              ((rem.powersetCard 2).filter (fun t => t.prod = 3 * x)).card +
              (if 27 = 3 * x then c.choose 3 else 0) +
              c.choose 2 * ((rem.powersetCard 1).filter (fun t => 9 * t.prod = 3 * x)).card +
              c.choose 1 * ((rem.powersetCard 2).filter (fun t => 3 * t.prod = 3 * x)).card +
              ((rem.powersetCard 3).filter (fun t => t.prod = 3 * x)).card := by
          intro r r1 rem hr_sp hr1_sp
          have hpc3 : r.parts.powersetCard 3 =
              (r1.powersetCard 2).map (Multiset.cons 1) + r1.powersetCard 3 := by
            rw [hr_sp, Multiset.powersetCard_cons, add_comm]
          unfold pre
          rw [hpc3, Multiset.map_add, Multiset.count_add, Multiset.map_map]
          have hcomp : Multiset.prod ∘ Multiset.cons 1 = Multiset.prod := by ext t; simp
          rw [hcomp, hr1_sp]
          have h2 : ((Multiset.replicate c 3 + rem).powersetCard 2 |>.map Multiset.prod).count (3 * x) =
              (if 9 = 3 * x then c.choose 2 else 0) + c * rem.count x +
              ((rem.powersetCard 2).filter (fun t => t.prod = 3 * x)).card := by
            rw [powersetCard_add_two]
            simp only [Multiset.map_add, Multiset.count_add]
            have hA : ((Multiset.replicate c 3).powersetCard 2 |>.map Multiset.prod).count (3 * x) =
                if 9 = 3 * x then c.choose 2 else 0 := by
              rw [powersetCard_replicate, Multiset.map_replicate, Multiset.prod_replicate,
                Multiset.count_replicate]
              norm_num
            have hB := count_map_prod_bind_replicate c 3 1 (rem.powersetCard 1) (3 * x)
            simp only [pow_one, Nat.choose_one_right] at hB
            rw [card_powersetCard_one_prod rem (B := 3) (by decide) x] at hB
            rw [hA, hB, Multiset.count_map]
            simp_rw [eq_comm]
          have h3 : ((Multiset.replicate c 3 + rem).powersetCard 3 |>.map Multiset.prod).count (3 * x) =
              (if 27 = 3 * x then c.choose 3 else 0) +
              c.choose 2 * ((rem.powersetCard 1).filter (fun t => 9 * t.prod = 3 * x)).card +
              c.choose 1 * ((rem.powersetCard 2).filter (fun t => 3 * t.prod = 3 * x)).card +
              ((rem.powersetCard 3).filter (fun t => t.prod = 3 * x)).card := by
            rw [powersetCard_add_three]
            simp only [Multiset.map_add, Multiset.count_add]
            rw [count_map_prod_replicate3, count_map_prod_bind_replicate,
              count_map_prod_bind_replicate, Multiset.count_map]
            simp_rw [eq_comm]
            norm_num
          rw [h2, h3]; omega
        have hp_sp1 : p.parts = 1 ::ₘ rp1 := by simpa [hp1] using multiset_eq_replicate_add_filter p.parts 1
        have hq_sp1 : q.parts = 1 ::ₘ rq1 := by simpa [hq1] using multiset_eq_replicate_add_filter q.parts 1
        have hp_sp2 : rp1 = Multiset.replicate c 3 + rp := by
          have : rp1.count 3 = c := by simp [rp1, c]
          rw [← this]; exact multiset_eq_replicate_add_filter rp1 3
        have hq_sp2 : rq1 = Multiset.replicate c 3 + rq := by
          have : rq1.count 3 = c := by simp [rq1, c, hc3]
          rw [← this]; exact multiset_eq_replicate_add_filter rq1 3
        rw [hdecomp p rp1 rp hp_sp1 hp_sp2, hdecomp q rq1 rq hq_sp1 hq_sp2] at hcnt
        have hlt_a : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 5 ≤ y) →
            ∀ t ∈ rem.powersetCard 2, t.prod = 3 * x → ∀ y ∈ t, y < x := by
          intro rem hgt t ht hp y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.2
          have ha := hgt a (Multiset.mem_of_le ht.1 (by simp))
          have hb := hgt b (Multiset.mem_of_le ht.1 (by simp))
          have hp' : a * b = 3 * x := by simpa using hp
          have hy' : y = a ∨ y = b := by simpa using hy
          rcases hy' with rfl | rfl <;> nlinarith
        have hlt_b : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 5 ≤ y) →
            ∀ t ∈ rem.powersetCard 1, 9 * t.prod = 3 * x → ∀ y ∈ t, y < x := by
          intro rem _ t ht hp y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp ht.2
          have hp' : 9 * a = 3 * x := by simpa using hp
          have hy' : y = a := by simpa using hy
          subst hy'; omega
        have hlt_c : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 5 ≤ y) →
            ∀ t ∈ rem.powersetCard 2, 3 * t.prod = 3 * x → ∀ y ∈ t, y < x := by
          intro rem hgt t ht hp y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.2
          have ha := hgt a (Multiset.mem_of_le ht.1 (by simp))
          have hb := hgt b (Multiset.mem_of_le ht.1 (by simp))
          have hp' : 3 * (a * b) = 3 * x := by simpa using hp
          have hy' : y = a ∨ y = b := by simpa using hy
          rcases hy' with rfl | rfl <;> nlinarith
        have hlt_d : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 5 ≤ y) →
            ∀ t ∈ rem.powersetCard 3, t.prod = 3 * x → ∀ y ∈ t, y < x := by
          intro rem hgt t ht hp y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hy
          have hu_card : u.card = 2 := by
            have := congr_arg Multiset.card hu; simp only [Multiset.card_cons] at this; omega
          obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hu_card
          have ha := hgt a (Multiset.mem_of_le ht.1 (by rw [hu]; simp))
          have hb := hgt b (Multiset.mem_of_le ht.1 (by rw [hu]; simp))
          have hy5 := hgt y (Multiset.mem_of_le ht.1 hy)
          have hab : 25 ≤ a * b := by nlinarith
          have hp' : y * (a * b) = 3 * x := by rw [hu] at hp; simpa using hp
          nlinarith
        rw [powersetCard_filter_lt_eq ih (hlt_a rp hrp_ge5) (hlt_a rq hrq_ge5),
            powersetCard_filter_lt_eq ih (hlt_b rp hrp_ge5) (hlt_b rq hrq_ge5),
            powersetCard_filter_lt_eq ih (hlt_c rp hrp_ge5) (hlt_c rq hrq_ge5),
            powersetCard_filter_lt_eq ih (hlt_d rp hrp_ge5) (hlt_d rq hrq_ge5)] at hcnt
        have hmul : c * rp.count x = c * rq.count x := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) hmul
  ext : 1
  have hp_sp1 : p.parts = 1 ::ₘ rp1 := by simpa [hp1] using multiset_eq_replicate_add_filter p.parts 1
  have hq_sp1 : q.parts = 1 ::ₘ rq1 := by simpa [hq1] using multiset_eq_replicate_add_filter q.parts 1
  have hp_sp2 : rp1 = Multiset.replicate c 3 + rp := by
    have : rp1.count 3 = c := by simp [rp1, c]
    rw [← this]; exact multiset_eq_replicate_add_filter rp1 3
  have hq_sp2 : rq1 = Multiset.replicate c 3 + rq := by
    have : rq1.count 3 = c := by simp [rq1, c, hc3]
    rw [← this]; exact multiset_eq_replicate_add_filter rq1 3
  rw [hp_sp1, hq_sp1, hp_sp2, hq_sp2]
  congr 2
  ext x; exact hcount_rem x

/-- **Injectivity Theorem 3 (`S3`):** `pre 3` is strictly injective on odd-part partitions with
all parts `≥ 3` and `2 ≤ p.parts.count 3`. -/
theorem pre3_inj_on_S3 {n : ℕ} {p q : Nat.Partition n}
    (hp_ge3 : ∀ x ∈ p.parts, Odd x ∧ 3 ≤ x) (hq_ge3 : ∀ x ∈ q.parts, Odd x ∧ 3 ≤ x)
    (hp3 : 2 ≤ p.parts.count 3) (hq3 : 2 ≤ q.parts.count 3)
    (heq : pre 3 p = pre 3 q) : p = q := by
  have hge5 : ∀ (r : Nat.Partition n), (∀ x ∈ r.parts, Odd x ∧ 3 ≤ x) →
      ∀ y ∈ r.parts.filter (· ≠ 3), 5 ≤ y := by
    intro r hr y hy
    have h1 := Multiset.mem_filter.mp hy
    rcases (hr y h1.1).1 with ⟨k, hk⟩
    have := (hr y h1.1).2
    omega
  have hc3 : p.parts.count 3 = q.parts.count 3 := by
    have hcnt := congr_arg (fun m => m.count 27) heq
    have h27 : ∀ (r : Nat.Partition n), (∀ x ∈ r.parts, Odd x ∧ 3 ≤ x) →
        (pre 3 r).count 27 = (r.parts.count 3).choose 3 := by
      intro r hr
      set c := r.parts.count 3
      set rem := r.parts.filter (· ≠ 3)
      have hgt : ∀ y ∈ rem, 5 ≤ y := hge5 r hr
      unfold pre
      rw [multiset_eq_replicate_add_filter r.parts 3, powersetCard_add_three]
      simp only [Multiset.map_add, Multiset.count_add]
      rw [count_map_prod_replicate3, count_map_prod_bind_replicate, count_map_prod_bind_replicate]
      have h0_1 : ((rem.powersetCard 1).filter (fun t => 3 ^ 2 * t.prod = 27)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro t ht
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp ht.2
        have ha := hgt a (Multiset.singleton_le.mp ht.1)
        simp; omega
      have h0_2 : ((rem.powersetCard 2).filter (fun t => 3 ^ 1 * t.prod = 27)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro t ht
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.2
        have ha := hgt a (Multiset.mem_of_le ht.1 (by simp))
        have hb := hgt b (Multiset.mem_of_le ht.1 (by simp))
        intro hprod
        have hprod' : 3 * (a * b) = 27 := by simpa using hprod
        nlinarith
      have h0_3 : ((rem.powersetCard 3).map Multiset.prod).count 27 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hm
        obtain ⟨t, ht, htp⟩ := Multiset.mem_map.mp hm
        rw [Multiset.mem_powersetCard] at ht
        obtain ⟨a, b, d, rfl⟩ := multiset_card_eq_three ht.2
        have ha := hgt a (Multiset.mem_of_le ht.1 (by simp))
        have hb := hgt b (Multiset.mem_of_le ht.1 (by simp))
        have hd := hgt d (Multiset.mem_of_le ht.1 (by simp))
        have hbd : 25 ≤ b * d := by nlinarith
        have htp' : a * (b * d) = 27 := by simpa using htp
        nlinarith
      rw [h0_1, h0_2, h0_3]
      simp [c]
    rw [h27 p hp_ge3, h27 q hq_ge3] at hcnt
    exact choose_three_inj_of_ge_two hp3 hq3 hcnt
  set c := p.parts.count 3
  set rp := p.parts.filter (· ≠ 3)
  set rq := q.parts.filter (· ≠ 3)
  have hrp_ge5 : ∀ y ∈ rp, 5 ≤ y := hge5 p hp_ge3
  have hrq_ge5 : ∀ y ∈ rq, 5 ≤ y := hge5 q hq_ge3
  have hcount_rem : ∀ x, rp.count x = rq.count x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx5 : x < 5
      · have h1 : rp.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hrp_ge5 x h; omega)
        have h2 : rq.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hrq_ge5 x h; omega)
        rw [h1, h2]
      · push Not at hx5
        have hcnt := congr_arg (fun m => m.count (9 * x)) heq
        have hdecomp : ∀ (r : Nat.Partition n) (rem : Multiset ℕ),
            r.parts = Multiset.replicate c 3 + rem →
            (pre 3 r).count (9 * x) =
              c.choose 2 * rem.count x +
              c.choose 1 * ((rem.powersetCard 2).filter (fun t => 3 * t.prod = 9 * x)).card +
              ((rem.powersetCard 3).filter (fun t => t.prod = 9 * x)).card := by
          intro r rem hsp
          unfold pre
          rw [hsp, powersetCard_add_three]
          simp only [Multiset.map_add, Multiset.count_add]
          rw [count_map_prod_replicate3, count_map_prod_bind_replicate,
            count_map_prod_bind_replicate, Multiset.count_map]
          have h27ne : (3 : ℕ) ^ 3 ≠ 9 * x := by omega
          rw [if_neg h27ne, zero_add]
          have h1c : ((rem.powersetCard 1).filter (fun t => 3 ^ 2 * t.prod = 9 * x)).card = rem.count x := by
            simpa using card_powersetCard_one_prod rem (B := 9) (by decide) x
          rw [h1c]
          simp only [pow_one]
          simp_rw [eq_comm]
        have hp_sp : p.parts = Multiset.replicate c 3 + rp := multiset_eq_replicate_add_filter p.parts 3
        have hq_sp : q.parts = Multiset.replicate c 3 + rq := by
          rw [hc3]; exact multiset_eq_replicate_add_filter q.parts 3
        rw [hdecomp p rp hp_sp, hdecomp q rq hq_sp] at hcnt
        have hlt2 : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 5 ≤ y) →
            ∀ t ∈ rem.powersetCard 2, 3 * t.prod = 9 * x → ∀ y ∈ t, y < x := by
          intro rem hgt t ht hp y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.2
          have ha := hgt a (Multiset.mem_of_le ht.1 (by simp))
          have hb := hgt b (Multiset.mem_of_le ht.1 (by simp))
          have hp' : 3 * (a * b) = 9 * x := by simpa using hp
          have hy' : y = a ∨ y = b := by simpa using hy
          rcases hy' with rfl | rfl <;> nlinarith
        have hlt3 : ∀ (rem : Multiset ℕ), (∀ y ∈ rem, 5 ≤ y) →
            ∀ t ∈ rem.powersetCard 3, t.prod = 9 * x → ∀ y ∈ t, y < x := by
          intro rem hgt t ht hp y hy
          rw [Multiset.mem_powersetCard] at ht
          obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hy
          have hu_card : u.card = 2 := by
            have := congr_arg Multiset.card hu; simp only [Multiset.card_cons] at this; omega
          obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hu_card
          have ha := hgt a (Multiset.mem_of_le ht.1 (by rw [hu]; simp))
          have hb := hgt b (Multiset.mem_of_le ht.1 (by rw [hu]; simp))
          have hy5 := hgt y (Multiset.mem_of_le ht.1 hy)
          have hab : 25 ≤ a * b := by nlinarith
          have hp' : y * (a * b) = 9 * x := by rw [hu] at hp; simpa using hp
          nlinarith
        rw [powersetCard_filter_lt_eq ih (hlt2 rp hrp_ge5) (hlt2 rq hrq_ge5),
            powersetCard_filter_lt_eq ih (hlt3 rp hrp_ge5) (hlt3 rq hrq_ge5)] at hcnt
        have hc2_pos : 0 < c.choose 2 := Nat.choose_pos hp3
        have hmul : c.choose 2 * rp.count x = c.choose 2 * rq.count x := by omega
        exact Nat.eq_of_mul_eq_mul_left hc2_pos hmul
  ext : 1
  rw [multiset_eq_replicate_add_filter p.parts 3, multiset_eq_replicate_add_filter q.parts 3]
  change Multiset.replicate c 3 + rp = Multiset.replicate (q.parts.count 3) 3 + rq
  rw [← hc3]
  congr 1
  ext x; exact hcount_rem x

lemma odd_of_mem_pre3_odds {n : ℕ} {p : Nat.Partition n} (hp : p ∈ Nat.Partition.odds n)
    {x : ℕ} (hx : x ∈ pre 3 p) : Odd x := by
  unfold pre at hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  rw [Multiset.mem_powersetCard] at ht
  rw [mem_odds_iff] at hp
  have hall : ∀ a ∈ t, Odd a := fun a ha => hp a (Multiset.mem_of_le ht.1 ha)
  clear ht hp hx
  induction t using Multiset.induction_on with
  | empty => exact odd_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hall a (Multiset.mem_cons_self a s)).mul
      (ih (fun b hb => hall b (Multiset.mem_cons_of_mem hb)))

lemma pre3_ne_zero_of_card_ge_three {n : ℕ} {p : Nat.Partition n} (h : 3 ≤ p.parts.card) :
    pre 3 p ≠ 0 := by
  intro h0
  have hc := congr_arg Multiset.card h0
  unfold pre at hc
  rw [Multiset.card_map, Multiset.card_powersetCard, Multiset.card_zero] at hc
  have hpos : 0 < p.parts.card.choose 3 := Nat.choose_pos h
  omega

lemma zero_mem_oddSet {n : ℕ} (hn : 1 ≤ n) :
    (0 : Multiset ℕ) ∈
      ((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter (fun m => ∀ x ∈ m, Odd x) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨n ::ₘ 0, ?_, by simp⟩, Finset.mem_univ _, ?_⟩, ?_⟩
  · intro x hx; simp at hx; omega
  · unfold pre; rw [powersetCard_eq_zero_of_lt (by simp)]; rfl
  · intro x hx; simp at hx

def S1Set (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter (fun p => 2 ≤ p.parts.count 1)

def S2Set (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.odds n).filter (fun p => p.parts.count 1 = 1 ∧ 2 ≤ p.parts.count 3)

def S3Set (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.restricted n (fun k => Odd k ∧ 3 ≤ k)).filter (fun p => 2 ≤ p.parts.count 3)

lemma card_S1Set {n : ℕ} (hn : 2 ≤ n) : #(S1Set n) = D (n - 2) := by
  rw [← O_eq_D, O]
  refine Finset.card_bij (fun p _ => ⟨p.parts - (1 ::ₘ 1 ::ₘ 0), ?_, ?_⟩) ?_ ?_ ?_
  · intro x hx
    exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  · have hle : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
      have hp := (Finset.mem_filter.mp ‹_›).2
      rw [Multiset.le_iff_count]; intro x
      by_cases h : x = 1
      · subst h; simpa using hp
      · simp [h]
    have hsum := congr_arg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, p.parts_sum] at hsum
    have h2 : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ).sum = 2 := by decide
    rw [h2] at hsum; omega
  · intro p hp
    rw [mem_odds_iff]
    intro x hx
    exact (mem_odds_iff.mp (Finset.mem_filter.mp hp).1) x
      (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  · intro p1 hp1 p2 hp2 heq
    have hle1 : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ p1.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases h : x = 1
      · subst h; simpa using (Finset.mem_filter.mp hp1).2
      · simp [h]
    have hle2 : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ p2.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases h : x = 1
      · subst h; simpa using (Finset.mem_filter.mp hp2).2
      · simp [h]
    have hparts : p1.parts - (1 ::ₘ 1 ::ₘ 0) = p2.parts - (1 ::ₘ 1 ::ₘ 0) :=
      congr_arg Nat.Partition.parts heq
    ext : 1
    rw [← Multiset.sub_add_cancel hle1, ← Multiset.sub_add_cancel hle2, hparts]
  · intro q hq
    refine ⟨⟨q.parts + (1 ::ₘ 1 ::ₘ 0), ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with h1 | h2
      · exact q.parts_pos h1
      · simp at h2; omega
    · rw [Multiset.sum_add, q.parts_sum]; simp; omega
    · refine Finset.mem_filter.mpr ⟨mem_odds_iff.mpr ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with h1 | h2
        · exact mem_odds_iff.mp hq x h1
        · simp at h2; subst h2; exact odd_one
      · simp
    · ext : 1; simp

lemma card_S2Set {n : ℕ} (hn : 7 ≤ n) : #(S2Set n) = O3 (n - 7) := by
  unfold O3
  refine Finset.card_bij (fun p _ => ⟨p.parts - (1 ::ₘ 3 ::ₘ 3 ::ₘ 0), ?_, ?_⟩) ?_ ?_ ?_
  · intro x hx
    exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  · have hle : (1 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
      have hp := (Finset.mem_filter.mp ‹_›).2
      rw [Multiset.le_iff_count]; intro x
      by_cases h1 : x = 1
      · subst h1; simp [hp.1]
      · by_cases h3 : x = 3
        · subst h3; simpa using hp.2
        · simp [h1, h3]
    have hsum := congr_arg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, p.parts_sum] at hsum
    have h7 : (1 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ).sum = 7 := by decide
    rw [h7] at hsum; omega
  · intro p hp
    rw [mem_restricted_iff]
    intro x hx
    have hodd := mem_odds_iff.mp (Finset.mem_filter.mp hp).1 x
      (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    have hne1 : x ≠ 1 := by
      intro h1; subst h1
      have hcnt : (p.parts - (1 ::ₘ 3 ::ₘ 3 ::ₘ 0)).count 1 = 0 := by
        rw [Multiset.count_sub]
        have := (Finset.mem_filter.mp hp).2.1
        simp [this]
      exact (Multiset.count_pos.mpr hx).ne' hcnt
    rcases hodd with ⟨k, hk⟩
    exact ⟨⟨k, hk⟩, by omega⟩
  · intro p1 hp1 p2 hp2 heq
    have hle : ∀ (p : Nat.Partition n), p ∈ S2Set n → (1 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
      intro p hp
      have h2 := (Finset.mem_filter.mp hp).2
      rw [Multiset.le_iff_count]; intro x
      by_cases h1 : x = 1
      · subst h1; simp [h2.1]
      · by_cases h3 : x = 3
        · subst h3; simpa using h2.2
        · simp [h1, h3]
    have hparts : p1.parts - (1 ::ₘ 3 ::ₘ 3 ::ₘ 0) = p2.parts - (1 ::ₘ 3 ::ₘ 3 ::ₘ 0) :=
      congr_arg Nat.Partition.parts heq
    ext : 1
    rw [← Multiset.sub_add_cancel (hle p1 hp1), ← Multiset.sub_add_cancel (hle p2 hp2), hparts]
  · intro q hq
    refine ⟨⟨q.parts + (1 ::ₘ 3 ::ₘ 3 ::ₘ 0), ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with h1 | h2
      · exact q.parts_pos h1
      · simp at h2; rcases h2 with rfl | rfl <;> omega
    · rw [Multiset.sum_add, q.parts_sum]; simp; omega
    · have hq1 : q.parts.count 1 = 0 := by
        rw [Multiset.count_eq_zero]
        intro h1
        have := (mem_restricted_iff.mp hq 1 h1).2
        omega
      refine Finset.mem_filter.mpr ⟨mem_odds_iff.mpr ?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with h1 | h2
        · exact (mem_restricted_iff.mp hq x h1).1
        · simp at h2; rcases h2 with rfl | rfl
          · exact odd_one
          · exact ⟨1, rfl⟩
      · simp [hq1]
      · simp
    · ext : 1; simp

lemma card_S3Set {n : ℕ} (hn : 6 ≤ n) : #(S3Set n) = O3 (n - 6) := by
  unfold O3
  refine Finset.card_bij (fun p _ => ⟨p.parts - (3 ::ₘ 3 ::ₘ 0), ?_, ?_⟩) ?_ ?_ ?_
  · intro x hx
    exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  · have hle : (3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
      have hp := (Finset.mem_filter.mp ‹_›).2
      rw [Multiset.le_iff_count]; intro x
      by_cases h3 : x = 3
      · subst h3; simpa using hp
      · simp [h3]
    have hsum := congr_arg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, p.parts_sum] at hsum
    have h6 : (3 ::ₘ 3 ::ₘ 0 : Multiset ℕ).sum = 6 := by decide
    rw [h6] at hsum; omega
  · intro p hp
    rw [mem_restricted_iff]
    intro x hx
    exact mem_restricted_iff.mp (Finset.mem_filter.mp hp).1 x
      (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  · intro p1 hp1 p2 hp2 heq
    have hle : ∀ (p : Nat.Partition n), p ∈ S3Set n → (3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
      intro p hp
      rw [Multiset.le_iff_count]; intro x
      by_cases h3 : x = 3
      · subst h3; simpa using (Finset.mem_filter.mp hp).2
      · simp [h3]
    have hparts : p1.parts - (3 ::ₘ 3 ::ₘ 0) = p2.parts - (3 ::ₘ 3 ::ₘ 0) :=
      congr_arg Nat.Partition.parts heq
    ext : 1
    rw [← Multiset.sub_add_cancel (hle p1 hp1), ← Multiset.sub_add_cancel (hle p2 hp2), hparts]
  · intro q hq
    refine ⟨⟨q.parts + (3 ::ₘ 3 ::ₘ 0), ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with h1 | h2
      · exact q.parts_pos h1
      · simp at h2; omega
    · rw [Multiset.sum_add, q.parts_sum]; simp; omega
    · refine Finset.mem_filter.mpr ⟨mem_restricted_iff.mpr ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with h1 | h2
        · exact mem_restricted_iff.mp hq x h1
        · simp at h2; subst h2; exact ⟨⟨1, rfl⟩, le_rfl⟩
      · simp
    · ext : 1; simp

/-- **General Lower Bound on `oddCount 3 n` (`n ≥ 3`):** `1 + D (n - 2) ≤ oddCount 3 n`. -/
theorem oddCount_three_ge_S1 {n : ℕ} (hn : 3 ≤ n) : 1 + D (n - 2) ≤ oddCount 3 n := by
  rw [oddCount_eq_card_image]
  let OddImg := ((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter
    (fun m => ∀ x ∈ m, Odd x)
  have hsub : insert (0 : Multiset ℕ) ((S1Set n).image (pre 3)) ⊆ OddImg := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact zero_mem_oddSet (by omega)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm'
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, ?_⟩
      exact fun x hx => odd_of_mem_pre3_odds (Finset.mem_filter.mp hp).1 hx
  have h0_not : (0 : Multiset ℕ) ∉ (S1Set n).image (pre 3) := by
    intro hm
    obtain ⟨p, hp, h0⟩ := Finset.mem_image.mp hm
    have hc : 3 ≤ p.parts.card := by
      have hp2 := (Finset.mem_filter.mp hp).2
      have hle : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
        rw [Multiset.le_iff_count]; intro x
        by_cases h : x = 1
        · subst h; simpa using hp2
        · simp [h]
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
      have hr0 : r ≠ 0 := by
        intro h; rw [h, add_zero] at hr
        have hs := p.parts_sum; rw [hr] at hs; simp at hs; omega
      have hrc : 1 ≤ r.card := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hr0)
      have h1 := congr_arg Multiset.card hr
      rw [Multiset.card_add, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at h1
      omega
    exact pre3_ne_zero_of_card_ge_three hc h0
  have hinj : Set.InjOn (pre 3) (S1Set n : Set (Nat.Partition n)) := by
    intro p hp q hq heq
    exact pre3_inj_on_S1 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 heq
  calc 1 + D (n - 2)
      = 1 + #(S1Set n) := by rw [card_S1Set (by omega)]
    _ = 1 + #((S1Set n).image (pre 3)) := by rw [Finset.card_image_of_injOn hinj]
    _ = #(insert (0 : Multiset ℕ) ((S1Set n).image (pre 3))) := by
        rw [Finset.card_insert_of_notMem h0_not, add_comm]
    _ ≤ #OddImg := Finset.card_le_card hsub

lemma S2_pre3_props {n : ℕ} {q : Nat.Partition n} (hq : q ∈ S2Set n) :
    9 ∈ pre 3 q ∧ (∀ x ∈ pre 3 q, 9 ≤ x ∧ ¬ x.Prime) := by
  have hq1 := (Finset.mem_filter.mp hq).2.1
  have hq3 := (Finset.mem_filter.mp hq).2.2
  have hqodd := mem_odds_iff.mp (Finset.mem_filter.mp hq).1
  constructor
  · unfold pre
    refine Multiset.mem_map.mpr ⟨1 ::ₘ 3 ::ₘ 3 ::ₘ 0, Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩,
      by simp⟩
    rw [Multiset.le_iff_count]; intro x
    by_cases h1 : x = 1
    · subst h1; simp [hq1]
    · by_cases h3 : x = 3
      · subst h3; simpa using hq3
      · simp [h1, h3]
  · intro x hx
    unfold pre at hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    rw [Multiset.mem_powersetCard] at ht
    obtain ⟨a, b, c, rfl⟩ := multiset_card_eq_three ht.2
    have hcount1 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).count 1 ≤ 1 := by
      have := Multiset.count_le_of_le 1 ht.1; omega
    have hge : ∀ y ∈ (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ), y = 1 ∨ 3 ≤ y := fun y hy => by
      rcases hqodd y (Multiset.mem_of_le ht.1 hy) with ⟨k, hk⟩; omega
    have ha := hge a (by simp)
    have hb := hge b (by simp)
    have hc := hge c (by simp)
    have hprod : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).prod = a * (b * c) := by simp
    rw [hprod]
    have hnot_two_ones : ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ c = 1) ∧ ¬ (b = 1 ∧ c = 1) := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;>
        (simp only [Multiset.count_cons, Multiset.count_zero, ↓reduceIte] at hcount1; omega)
    have hprod_comp : ∀ u v : ℕ, 3 ≤ u → 3 ≤ v → ¬ (u * v).Prime := fun u v hu hv hp => by
      rcases (Nat.prime_mul_iff.mp hp) with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega
    rcases ha with rfl | ha3
    · have hb3 : 3 ≤ b := hb.resolve_left (fun h => hnot_two_ones.1 ⟨rfl, h⟩)
      have hc3 : 3 ≤ c := hc.resolve_left (fun h => hnot_two_ones.2.1 ⟨rfl, h⟩)
      exact ⟨by nlinarith, by simpa using hprod_comp b c hb3 hc3⟩
    · rcases hb with rfl | hb3
      · have hc3 : 3 ≤ c := hc.resolve_left (fun h => hnot_two_ones.2.2 ⟨rfl, h⟩)
        refine ⟨by nlinarith, ?_⟩
        rw [one_mul]; exact hprod_comp a c ha3 hc3
      · rcases hc with rfl | hc3
        · refine ⟨by nlinarith, ?_⟩
          rw [mul_one]; exact hprod_comp a b ha3 hb3
        · have hbc : 9 ≤ b * c := by nlinarith
          exact ⟨by nlinarith, hprod_comp a (b * c) ha3 (by omega)⟩

lemma S3_pre3_props {n : ℕ} {r : Nat.Partition n} (hr : r ∈ S3Set n) :
    ∀ x ∈ pre 3 r, 27 ≤ x ∧ ¬ x.Prime := by
  have hr_ge3 := mem_restricted_iff.mp (Finset.mem_filter.mp hr).1
  intro x hx
  unfold pre at hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  rw [Multiset.mem_powersetCard] at ht
  obtain ⟨a, b, c, rfl⟩ := multiset_card_eq_three ht.2
  have ha := (hr_ge3 a (Multiset.mem_of_le ht.1 (by simp))).2
  have hb := (hr_ge3 b (Multiset.mem_of_le ht.1 (by simp))).2
  have hc := (hr_ge3 c (Multiset.mem_of_le ht.1 (by simp))).2
  have hbc : 9 ≤ b * c := by nlinarith
  have hprod : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).prod = a * (b * c) := by simp
  rw [hprod]
  refine ⟨by nlinarith, ?_⟩
  intro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega

lemma disjoint_pre3_S2_S3 (n : ℕ) :
    Disjoint ((S2Set n).image (pre 3)) ((S3Set n).image (pre 3)) := by
  rw [Finset.disjoint_left]
  intro m hm2 hm3
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm2
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hm3
  have h9 := (S2_pre3_props hq).1
  rw [← heq] at h9
  have h27 := (S3_pre3_props hr 9 h9).1
  omega

lemma S1_inter_S23_card_le {n : ℕ} (hn : 10 ≤ n) :
    #(((S1Set n).image (pre 3)) ∩ (((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3)))) ≤
      OcompGe2 (n - 2) := by
  let Coll := (S1Set n).filter (fun p => pre 3 p ∈ ((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3)))
  have hsub : ((S1Set n).image (pre 3)) ∩ (((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3))) ⊆
      Coll.image (pre 3) := by
    intro m hm
    rcases Finset.mem_inter.mp hm with ⟨hm1, hm23⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm1
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hm23⟩, rfl⟩
  have hle11_of_Coll : ∀ p ∈ Coll, (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
    intro p hpC
    have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpC).1).2
    rw [Multiset.le_iff_count]; intro x
    by_cases h : x = 1
    · subst h; simpa using hp1
    · simp [h]
  have hColl_le : #Coll ≤ OcompGe2 (n - 2) := by
    unfold OcompGe2
    let f : Nat.Partition n → Nat.Partition (n - 2) := fun p =>
      if h : p ∈ Coll then
        ⟨p.parts - (1 ::ₘ 1 ::ₘ 0),
          by intro x hx; exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
          by
            have hle := hle11_of_Coll p h
            have hsum := congr_arg Multiset.sum (Multiset.sub_add_cancel hle)
            rw [Multiset.sum_add, p.parts_sum] at hsum
            have h2 : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ).sum = 2 := by decide
            rw [h2] at hsum; omega⟩
      else ⟨(n - 2) ::ₘ 0, by intro x hx; simp at hx; omega, by simp⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hpC
      simp only [Finset.mem_coe] at hpC ⊢
      simp only [f, dif_pos hpC]
      have hp1 := (Finset.mem_filter.mp hpC).1
      have hp23 := (Finset.mem_filter.mp hpC).2
      have hp_odd := mem_odds_iff.mp (Finset.mem_filter.mp hp1).1
      have hle11 := hle11_of_Coll p hpC
      have hprop : ∀ x ∈ pre 3 p, 9 ≤ x ∧ ¬ x.Prime := by
        rcases Finset.mem_union.mp hp23 with h2 | h3
        · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h2
          rw [← heq]; exact (S2_pre3_props hq).2
        · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h3
          rw [← heq]; intro x hx; have := S3_pre3_props hr x hx; exact ⟨by omega, this.2⟩
      have hall_rem : ∀ x ∈ p.parts - (1 ::ₘ 1 ::ₘ 0), Odd x ∧ 9 ≤ x ∧ ¬ x.Prime := by
        intro x hx
        have h11x : (1 ::ₘ 1 ::ₘ x ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
          have := add_le_add_right (Multiset.singleton_le.mpr hx) (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ)
          rw [add_comm (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) (p.parts - (1 ::ₘ 1 ::ₘ 0)),
            Multiset.sub_add_cancel hle11] at this
          simpa [Multiset.cons_add] using this
        have hx_pre : x ∈ pre 3 p := by
          unfold pre
          refine Multiset.mem_map.mpr ⟨1 ::ₘ 1 ::ₘ x ::ₘ 0, Multiset.mem_powersetCard.mpr ⟨h11x, by simp⟩,
            by simp⟩
        exact ⟨hp_odd x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), hprop x hx_pre⟩
      have hcard_ge2 : 2 ≤ (p.parts - (1 ::ₘ 1 ::ₘ 0)).card := by
        by_contra hlt
        push Not at hlt
        have hpos : 0 < (p.parts - (1 ::ₘ 1 ::ₘ 0)).card := by
          by_contra h0
          have he : p.parts - (1 ::ₘ 1 ::ₘ 0) = 0 := Multiset.card_eq_zero.mp (by omega)
          have hsum := congr_arg Multiset.sum (Multiset.sub_add_cancel hle11)
          rw [he, zero_add, p.parts_sum] at hsum; simp at hsum; omega
        have hc1 : (p.parts - (1 ::ₘ 1 ::ₘ 0)).card = 1 := by omega
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
        have hp_eq : p.parts = 1 ::ₘ 1 ::ₘ a ::ₘ 0 := by
          have := Multiset.sub_add_cancel hle11
          rw [ha, add_comm] at this
          rw [← this]
          simp only [Multiset.cons_add, zero_add]
          rfl
        have ha_eq : a = n - 2 := by
          have hs := p.parts_sum; rw [hp_eq] at hs; simp at hs; omega
        have hpre_p : pre 3 p = {n - 2} := by
          unfold pre; rw [hp_eq, ← ha_eq]
          have hcard3 : (1 ::ₘ 1 ::ₘ a ::ₘ 0 : Multiset ℕ).card = 3 := by simp
          rw [← hcard3, Multiset.powersetCard_self]
          simp
        rcases Finset.mem_union.mp hp23 with h2 | h3
        · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h2
          have hcard_q : q.parts.card.choose 3 = 1 := by
            have := congr_arg Multiset.card heq
            rw [hpre_p] at this; unfold pre at this
            simpa [Multiset.card_powersetCard] using this
          have hq_le : (1 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
            have hq1 := (Finset.mem_filter.mp hq).2.1
            have hq3' := (Finset.mem_filter.mp hq).2.2
            rw [Multiset.le_iff_count]; intro x
            by_cases h1 : x = 1
            · subst h1; simp [hq1]
            · by_cases h3' : x = 3
              · subst h3'; simpa using hq3'
              · simp [h1, h3']
          have hq_ge : 3 ≤ q.parts.card := by
            have := Multiset.card_le_card hq_le; simpa using this
          have hq3 : q.parts.card = 3 := by
            by_contra hne
            have hq4 : 4 ≤ q.parts.card := by omega
            have := Nat.choose_le_choose 3 hq4
            norm_num at this; omega
          have hq_eq : q.parts = 1 ::ₘ 3 ::ₘ 3 ::ₘ 0 :=
            (Multiset.eq_of_le_of_card_le hq_le (by simp [hq3])).symm
          have hsum := q.parts_sum; rw [hq_eq] at hsum; simp at hsum; omega
        · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h3
          have hcard_r : r.parts.card.choose 3 = 1 := by
            have := congr_arg Multiset.card heq
            rw [hpre_p] at this; unfold pre at this
            simpa [Multiset.card_powersetCard] using this
          have hr_ge : 3 ≤ r.parts.card := by
            by_contra hlt3; push Not at hlt3
            rw [Nat.choose_eq_zero_of_lt hlt3] at hcard_r; omega
          have hr3 : r.parts.card = 3 := by
            by_contra hne
            have hr4 : 4 ≤ r.parts.card := by omega
            have := Nat.choose_le_choose 3 hr4
            norm_num at this; omega
          have hr_le : (3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ r.parts := by
            rw [Multiset.le_iff_count]; intro x
            by_cases h3' : x = 3
            · subst h3'; simpa using (Finset.mem_filter.mp hr).2
            · simp [h3']
          obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hr_le
          have hu1 : u.card = 1 := by
            have h1 := congr_arg Multiset.card hu
            rw [Multiset.card_add, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at h1
            omega
          obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp hu1
          have hr_eq : r.parts = 3 ::ₘ 3 ::ₘ c ::ₘ 0 := by
            rw [hu]; simp [Multiset.cons_add]
          have hsum := r.parts_sum; rw [hr_eq] at hsum; simp at hsum
          have hpre_r : pre 3 r = {9 * c} := by
            unfold pre; rw [hr_eq]
            have hcard3 : (3 ::ₘ 3 ::ₘ c ::ₘ 0 : Multiset ℕ).card = 3 := by simp
            have hself : (3 ::ₘ 3 ::ₘ c ::ₘ 0 : Multiset ℕ).powersetCard 3 =
                (3 ::ₘ 3 ::ₘ c ::ₘ 0) ::ₘ 0 := by
              simpa [hcard3] using Multiset.powersetCard_self (3 ::ₘ 3 ::ₘ c ::ₘ 0 : Multiset ℕ)
            rw [hself]
            simp
            ring
          rw [hpre_r, hpre_p] at heq
          have h9c : 9 * c = n - 2 := by simpa using heq
          omega
      exact Finset.mem_filter.mpr ⟨mem_restricted_iff.mpr hall_rem, hcard_ge2⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe] at hp1 hp2
      simp only [f, dif_pos hp1, dif_pos hp2] at heq
      have hparts : p1.parts - (1 ::ₘ 1 ::ₘ 0) = p2.parts - (1 ::ₘ 1 ::ₘ 0) :=
        congr_arg Nat.Partition.parts heq
      ext : 1
      rw [← Multiset.sub_add_cancel (hle11_of_Coll p1 hp1),
          ← Multiset.sub_add_cancel (hle11_of_Coll p2 hp2), hparts]
  calc #(((S1Set n).image (pre 3)) ∩ (((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3))))
      ≤ #(Coll.image (pre 3)) := Finset.card_le_card hsub
    _ ≤ #Coll := Finset.card_image_le
    _ ≤ OcompGe2 (n - 2) := hColl_le

/-- **Enhanced Lower Bound (`S1 ∪ S2 ∪ S3`) with optional disjoint extra witnesses `E`:** -/
theorem oddCount_three_ge_S123_extra {n : ℕ} (hn : 10 ≤ n)
    (E : Finset (Nat.Partition n))
    (hE_odd : ∀ p ∈ E, p ∈ Nat.Partition.odds n)
    (hE_len : ∀ p ∈ E, 3 ≤ p.parts.card)
    (hE_disj : Disjoint (E.image (pre 3))
      (((S1Set n).image (pre 3)) ∪ ((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3)))) :
    1 + D (n - 2) + O3 (n - 7) + O3 (n - 6) + #(E.image (pre 3)) ≤
      oddCount 3 n + OcompGe2 (n - 2) := by
  rw [oddCount_eq_card_image]
  let I1 := (S1Set n).image (pre 3)
  let I2 := (S2Set n).image (pre 3)
  let I3 := (S3Set n).image (pre 3)
  let IE := E.image (pre 3)
  let OddImg := ((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter
    (fun m => ∀ x ∈ m, Odd x)
  have h0_not : (0 : Multiset ℕ) ∉ I1 ∪ I2 ∪ I3 ∪ IE := by
    intro h0
    have hnot_pre : ∀ (S : Finset (Nat.Partition n)),
        (∀ p ∈ S, 3 ≤ p.parts.card) → (0 : Multiset ℕ) ∉ S.image (pre 3) := by
      intro S hS hm
      obtain ⟨p, hp, h0'⟩ := Finset.mem_image.mp hm
      exact pre3_ne_zero_of_card_ge_three (hS p hp) h0'
    have hS1_len : ∀ p ∈ S1Set n, 3 ≤ p.parts.card := fun p hp => by
      have hp2 := (Finset.mem_filter.mp hp).2
      have hle : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
        rw [Multiset.le_iff_count]; intro x
        by_cases h : x = 1
        · subst h; simpa using hp2
        · simp [h]
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
      have hr0 : r ≠ 0 := by
        intro h; rw [h, add_zero] at hr
        have hs := p.parts_sum; rw [hr] at hs; simp at hs; omega
      have hrc : 1 ≤ r.card := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hr0)
      have h1 := congr_arg Multiset.card hr
      rw [Multiset.card_add, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at h1
      omega
    have hS2_len : ∀ p ∈ S2Set n, 3 ≤ p.parts.card := fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).2.1
      have h3 := (Finset.mem_filter.mp hp).2.2
      have hle : (1 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
        rw [Multiset.le_iff_count]; intro x
        by_cases hx1 : x = 1
        · subst hx1; simp [h1]
        · by_cases hx3 : x = 3
          · subst hx3; simpa using h3
          · simp [hx1, hx3]
      have := Multiset.card_le_card hle; simpa using this
    have hS3_len : ∀ p ∈ S3Set n, 3 ≤ p.parts.card := fun p hp => by
      have h3 := (Finset.mem_filter.mp hp).2
      have hle : (3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
        rw [Multiset.le_iff_count]; intro x
        by_cases hx3 : x = 3
        · subst hx3; simpa using h3
        · simp [hx3]
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
      have hr0 : r ≠ 0 := by
        intro h; rw [h, add_zero] at hr
        have hs := p.parts_sum; rw [hr] at hs; simp at hs; omega
      have hrc : 1 ≤ r.card := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hr0)
      have h1 := congr_arg Multiset.card hr
      rw [Multiset.card_add, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at h1
      omega
    simp only [Finset.mem_union] at h0
    rcases h0 with ((h1 | h2) | h3) | h4
    · exact hnot_pre _ hS1_len h1
    · exact hnot_pre _ hS2_len h2
    · exact hnot_pre _ hS3_len h3
    · exact hnot_pre _ hE_len h4
  have hsub : insert (0 : Multiset ℕ) (I1 ∪ I2 ∪ I3 ∪ IE) ⊆ OddImg := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact zero_mem_oddSet (by omega)
    · simp only [Finset.mem_union] at hm'
      rcases hm' with ((h1 | h2) | h3) | h4
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩,
          fun x hx => odd_of_mem_pre3_odds (Finset.mem_filter.mp hp).1 hx⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩,
          fun x hx => odd_of_mem_pre3_odds (Finset.mem_filter.mp hp).1 hx⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h3
        have hp_odd : p ∈ Nat.Partition.odds n := mem_odds_iff.mpr fun x hx =>
          (mem_restricted_iff.mp (Finset.mem_filter.mp hp).1 x hx).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩,
          fun x hx => odd_of_mem_pre3_odds hp_odd hx⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h4
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩,
          fun x hx => odd_of_mem_pre3_odds (hE_odd p hp) hx⟩
  have hI1 : #I1 = D (n - 2) := by
    dsimp only [I1]
    rw [Finset.card_image_of_injOn (fun p hp q hq heq => by
      have hp' : p ∈ S1Set n := hp
      have hq' : q ∈ S1Set n := hq
      exact pre3_inj_on_S1 (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2 heq)]
    exact card_S1Set (by omega)
  have hI2 : #I2 = O3 (n - 7) := by
    dsimp only [I2]
    rw [Finset.card_image_of_injOn (fun p hp q hq heq => by
      have hp' : p ∈ S2Set n := hp
      have hq' : q ∈ S2Set n := hq
      exact pre3_inj_on_S2
        (mem_odds_iff.mp (Finset.mem_filter.mp hp').1)
        (mem_odds_iff.mp (Finset.mem_filter.mp hq').1)
        (Finset.mem_filter.mp hp').2.1 (Finset.mem_filter.mp hq').2.1
        (Finset.mem_filter.mp hp').2.2 (Finset.mem_filter.mp hq').2.2 heq)]
    exact card_S2Set (by omega)
  have hI3 : #I3 = O3 (n - 6) := by
    dsimp only [I3]
    rw [Finset.card_image_of_injOn (fun p hp q hq heq => by
      have hp' : p ∈ S3Set n := hp
      have hq' : q ∈ S3Set n := hq
      exact pre3_inj_on_S3
        (mem_restricted_iff.mp (Finset.mem_filter.mp hp').1)
        (mem_restricted_iff.mp (Finset.mem_filter.mp hq').1)
        (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2 heq)]
    exact card_S3Set (by omega)
  have h23 : #(I2 ∪ I3) = #I2 + #I3 := Finset.card_union_of_disjoint (disjoint_pre3_S2_S3 n)
  have h123 : #(I1 ∪ (I2 ∪ I3)) + #(I1 ∩ (I2 ∪ I3)) = #I1 + #(I2 ∪ I3) :=
    Finset.card_union_add_card_inter I1 (I2 ∪ I3)
  have hE_u : #(I1 ∪ I2 ∪ I3 ∪ IE) = #(I1 ∪ I2 ∪ I3) + #IE :=
    Finset.card_union_of_disjoint hE_disj.symm
  have h123_card : #(I1 ∪ I2 ∪ I3) = #(I1 ∪ (I2 ∪ I3)) := by rw [Finset.union_assoc]
  have hle_tot : 1 + #(I1 ∪ I2 ∪ I3 ∪ IE) ≤ #OddImg := by
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h0_not] at this
    omega
  have hinter : #(I1 ∩ (I2 ∪ I3)) ≤ OcompGe2 (n - 2) := S1_inter_S23_card_le hn
  change 1 + D (n - 2) + O3 (n - 7) + O3 (n - 6) + #IE ≤ #OddImg + OcompGe2 (n - 2)
  omega

/-! ### Section 3: `S10` Forbidden Decomposition, Monotonicity of `U10`, and Fast Pivot Theorem -/

/-- Explicit list of all 17 forbidden 4-tuples `(a, b, c, d)` inside `S10` with `a * b = c * d`. -/
def forb4ListS10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 6, 2, 3), (1, 8, 2, 4), (1, 10, 2, 5), (1, 12, 2, 6), (1, 12, 3, 4),
   (2, 6, 3, 4), (2, 9, 3, 6), (2, 10, 4, 5), (2, 12, 3, 8), (2, 12, 4, 6),
   (3, 8, 4, 6), (3, 10, 5, 6), (3, 12, 4, 9), (4, 10, 5, 8), (4, 12, 6, 8),
   (5, 12, 6, 10), (6, 12, 8, 9)]

def HasForb4S10 (A : Finset ℕ) : Bool :=
  forb4ListS10.any (fun (a, b, c, d) => a ∈ A && b ∈ A && c ∈ A && d ∈ A)

lemma forb4ListS10_valid :
    ∀ t ∈ forb4ListS10,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      t.1 * t.2.1 = t.2.2.1 * t.2.2.2 := by
  decide

def fsum (A : Finset ℕ) : ℕ := A.sum id

lemma fsum_eq_val_sum (A : Finset ℕ) : fsum A = A.val.sum := by
  unfold fsum
  rw [Finset.sum_eq_multiset_sum, Multiset.map_id]

def cntAllS10 (s : ℕ) : ℕ := (S10.powerset.filter (fun A => fsum A = s)).card

def cntForbGe5 (s : ℕ) : ℕ :=
  (S10.powerset.filter (fun A => fsum A = s ∧ HasForb4S10 A = true ∧ 5 ≤ A.card)).card

def cntForbEq4 (s : ℕ) : ℕ :=
  (S10.powerset.filter (fun A => fsum A = s ∧ HasForb4S10 A = true ∧ A.card = 4)).card

def cntForbAll (s : ℕ) : ℕ :=
  (S10.powerset.filter (fun A => fsum A = s ∧ HasForb4S10 A = true)).card

def cntGoodS10 (s : ℕ) : ℕ :=
  (S10.powerset.filter (fun A => fsum A = s ∧ HasForb4S10 A = false)).card

lemma card_distincts_inter_S10_eq (n : ℕ) {A : Finset ℕ} (hA_sub : A ⊆ S10) :
    #((Nat.Partition.distincts n).filter (fun p => p.parts.toFinset ∩ S10 = A)) =
      if fsum A ≤ n then U10 (n - fsum A) else 0 := by
  have hA_pos : ∀ x ∈ A, 0 < x := fun x hx => by
    have := hA_sub hx
    simp only [S10, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hAle_of : ∀ (p : Nat.Partition n), p.parts.toFinset ∩ S10 = A → A.val ≤ p.parts := by
    intro p heqA
    rw [Multiset.le_iff_count]; intro x
    by_cases hx : x ∈ A
    · rw [Multiset.count_eq_one_of_mem A.nodup hx]
      have : x ∈ p.parts.toFinset ∩ S10 := heqA.symm ▸ hx
      exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp (Finset.mem_inter.mp this).1)
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  split_ifs with hle
  · unfold U10 U10Set
    refine Finset.card_bij (fun p _ => ⟨p.parts - A.val, ?_, ?_⟩) ?_ ?_ ?_
    · intro x hx; exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    · have hp_mem := Finset.mem_filter.mp ‹_›
      have hAle := hAle_of p hp_mem.2
      have hsum := congr_arg Multiset.sum (Multiset.sub_add_cancel hAle)
      rw [Multiset.sum_add, p.parts_sum, ← fsum_eq_val_sum A] at hsum; omega
    · intro p hp
      have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hp).1
      have heqA := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr
        (Multiset.nodup_of_le (Multiset.sub_le_self _ _) hnd), ?_⟩
      intro x hx hxS
      have hxp : x ∈ p.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
      have hxA : x ∈ A := by
        rw [← heqA]
        exact Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr hxp, hxS⟩
      have hcnt : (p.parts - A.val).count x = 0 := by
        rw [Multiset.count_sub, Multiset.count_eq_one_of_mem hnd hxp,
          Multiset.count_eq_one_of_mem A.nodup hxA]
      exact (Multiset.count_pos.mpr hx).ne' hcnt
    · intro p1 hp1 p2 hp2 heq
      have hparts : p1.parts - A.val = p2.parts - A.val := congr_arg Nat.Partition.parts heq
      ext : 1
      rw [← Multiset.sub_add_cancel (hAle_of p1 (Finset.mem_filter.mp hp1).2),
          ← Multiset.sub_add_cancel (hAle_of p2 (Finset.mem_filter.mp hp2).2), hparts]
    · intro q hq
      have hqnd := mem_distincts_iff.mp (Finset.mem_filter.mp hq).1
      have hqno := (Finset.mem_filter.mp hq).2
      refine ⟨⟨q.parts + A.val, ?_, ?_⟩, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with h1 | h2
        · exact q.parts_pos h1
        · exact hA_pos x h2
      · rw [Multiset.sum_add, q.parts_sum, ← fsum_eq_val_sum A]; omega
      · refine Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr ?_, ?_⟩
        · rw [Multiset.nodup_add]
          exact ⟨hqnd, A.nodup, Multiset.disjoint_left.mpr fun {x} hxq hxA => hqno x hxq (hA_sub hxA)⟩
        · ext x
          simp only [Finset.mem_inter, Multiset.mem_toFinset, Multiset.mem_add]
          constructor
          · rintro ⟨hxq | hxA, hxS⟩
            · exact absurd hxS (hqno x hxq)
            · exact hxA
          · intro hxA
            exact ⟨Or.inr hxA, hA_sub hxA⟩
      · ext : 1; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ heqA
    have hAle := hAle_of p heqA
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hAle
    have hs := congr_arg Multiset.sum hr
    rw [Multiset.sum_add, p.parts_sum, ← fsum_eq_val_sum A] at hs; omega

theorem D_eq_sum_powerset_S10 (n : ℕ) :
    D n = ∑ A ∈ S10.powerset, if fsum A ≤ n then U10 (n - fsum A) else 0 := by
  unfold D
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n => p.parts.toFinset ∩ S10)
    (t := S10.powerset) (fun p _ => Finset.mem_powerset.mpr Finset.inter_subset_right)]
  refine Finset.sum_congr rfl fun A hA => card_distincts_inter_S10_eq n (Finset.mem_powerset.mp hA)

def FORB_S10 (n : ℕ) : ℕ :=
  ∑ A ∈ S10.powerset,
    if HasForb4S10 A = true ∧ (5 ≤ A.card ∧ fsum A ≤ n ∨ A.card = 4 ∧ fsum A < n) then
      U10 (n - fsum A)
    else 0

theorem distinctCount_three_le_sub_FORB_S10 {n : ℕ} (hn : 3 ≤ n) :
    distinctCount 3 n ≤ D n - FORB_S10 n := by
  let BadA := S10.powerset.filter (fun A => HasForb4S10 A = true ∧ (5 ≤ A.card ∧ fsum A ≤ n ∨ A.card = 4 ∧ fsum A < n))
  let F := (Nat.Partition.distincts n).filter (fun p => p.parts.toFinset ∩ S10 ∈ BadA)
  have hF_card : #F = FORB_S10 n := by
    unfold FORB_S10
    have hfib : #F = ∑ A ∈ BadA, #(F.filter (fun p => p.parts.toFinset ∩ S10 = A)) :=
      Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n => p.parts.toFinset ∩ S10)
        (t := BadA) (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [hfib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A hA => ?_
    split_ifs with hcond
    · have hle : fsum A ≤ n := by rcases hcond.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hEqF : F.filter (fun p => p.parts.toFinset ∩ S10 = A) =
          (Nat.Partition.distincts n).filter (fun p => p.parts.toFinset ∩ S10 = A) := by
        ext p; simp only [F, BadA, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨hp, heq⟩
        · rintro ⟨hp, heq⟩; exact ⟨⟨hp, heq ▸ ⟨hA, hcond⟩⟩, heq⟩
      rw [hEqF, card_distincts_inter_S10_eq n (Finset.mem_powerset.mp hA), if_pos hle]
    · rfl
  rw [← hF_card]
  refine distinctCount_three_le_sub hn F (Finset.filter_subset _ _) ?_
  intro p hpF
  have hpd := (Finset.mem_filter.mp hpF).1
  have hnd := mem_distincts_iff.mp hpd
  have hA := (Finset.mem_filter.mp hpF).2
  set A := p.parts.toFinset ∩ S10
  have hAcond := (Finset.mem_filter.mp hA).2
  unfold HasForb4S10 at hAcond
  obtain ⟨⟨a, b, c, d⟩, ht_mem, ht_in⟩ := List.any_eq_true.mp hAcond.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_in
  obtain ⟨⟨⟨haA, hbA⟩, hcA⟩, hdA⟩ := ht_in
  obtain ⟨hab, hac, had, hbc, hbd, hcd, heq⟩ := forb4ListS10_valid (a, b, c, d) ht_mem
  have hA_in_p : ∀ x ∈ A, x ∈ p.parts := fun x hx =>
    Multiset.mem_toFinset.mp (Finset.mem_inter.mp hx).1
  have hex5 : ∃ e ∈ p.parts, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by
    have h4sub : ({a, b, c, d} : Finset ℕ) ⊆ p.parts.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Multiset.mem_toFinset.mpr (hA_in_p _ ‹_›)
    have h4card : ({a, b, c, d} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hab, hac, had, hbc, hbd, hcd]
    have hp_gt4 : 4 < p.parts.toFinset.card := by
      have hA_le : A.card ≤ p.parts.toFinset.card :=
        Finset.card_le_card (Finset.inter_subset_left (s₁ := p.parts.toFinset) (s₂ := S10))
      rcases hAcond.2 with ⟨h5, _⟩ | ⟨h4, hlt⟩
      · omega
      · by_contra hle4
        push Not at hle4
        have hA4 : (p.parts.toFinset ∩ S10).card = 4 := h4
        have hp_eq : p.parts.toFinset = A :=
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm
        have hsum_eq : p.parts.sum = fsum A := by
          have hval : p.parts.toFinset.val = p.parts := by
            ext x
            by_cases hx : x ∈ p.parts
            · rw [Multiset.count_eq_one_of_mem hnd hx,
                Multiset.count_eq_one_of_mem p.parts.toFinset.nodup (Multiset.mem_toFinset.mpr hx)]
            · rw [Multiset.count_eq_zero.mpr hx,
                Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hx)]
          rw [← hval, hp_eq, fsum_eq_val_sum]
        rw [p.parts_sum] at hsum_eq; omega
    obtain ⟨e, he⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : ({a, b, c, d} : Finset ℕ).card < p.parts.toFinset.card)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact ⟨e, Multiset.mem_toFinset.mp he.1, Ne.symm he.2.1, Ne.symm he.2.2.1,
      Ne.symm he.2.2.2.1, Ne.symm he.2.2.2.2⟩
  obtain ⟨e, he, hae, hbe, hce, hde⟩ := hex5
  exact not_pre3_nodup_of_forb4 hab hac had hae hbc hbd hbe hcd hce hde
    (hA_in_p a haA) (hA_in_p b hbA) (hA_in_p c hcA) (hA_in_p d hdA) he heq

lemma D_eq_sum_range61 (n : ℕ) :
    D n = ∑ s ∈ Finset.range 61, if s ≤ n then cntAllS10 s * U10 (n - s) else 0 := by
  rw [D_eq_sum_powerset_S10]
  have hle60 : ∀ A ∈ S10.powerset, fsum A ∈ Finset.range 61 := fun A hA => by
    rw [Finset.mem_range]
    have hle : fsum A ≤ fsum S10 := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
    have h60 : fsum S10 = 60 := by decide
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle60]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2])]
  rw [Finset.sum_const, smul_eq_mul]
  unfold cntAllS10
  split_ifs <;> simp

lemma FORB_S10_eq_sum_range61 (n : ℕ) :
    FORB_S10 n = ∑ s ∈ Finset.range 61,
      ((if s ≤ n then cntForbGe5 s * U10 (n - s) else 0) +
       (if s < n then cntForbEq4 s * U10 (n - s) else 0)) := by
  unfold FORB_S10
  have hle60 : ∀ A ∈ S10.powerset, fsum A ∈ Finset.range 61 := fun A hA => by
    rw [Finset.mem_range]
    have hle : fsum A ≤ fsum S10 := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
    have h60 : fsum S10 = 60 := by decide
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle60]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsplit : ∀ A ∈ S10.powerset.filter (fun A => fsum A = s),
      (if HasForb4S10 A = true ∧ (5 ≤ A.card ∧ fsum A ≤ n ∨ A.card = 4 ∧ fsum A < n) then U10 (n - fsum A) else 0) =
      (if HasForb4S10 A = true ∧ 5 ≤ A.card ∧ s ≤ n then U10 (n - s) else 0) +
      (if HasForb4S10 A = true ∧ A.card = 4 ∧ s < n then U10 (n - s) else 0) := by
    intro A hA
    have hs : fsum A = s := (Finset.mem_filter.mp hA).2
    rw [hs]
    by_cases hF : HasForb4S10 A = true
    · by_cases h5 : 5 ≤ A.card
      · have hne4 : A.card ≠ 4 := by omega
        simp [hF, h5, hne4]
      · by_cases h4 : A.card = 4
        · simp [hF, h4]
        · simp [hF, h5, h4]
    · simp [hF]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases hsn : s ≤ n
    · simp only [hsn, and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1; unfold cntForbGe5; congr 1; ext A; simp [and_assoc]
    · simp [hsn]
  · by_cases hsn : s < n
    · simp only [hsn, and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1; unfold cntForbEq4; congr 1; ext A; simp [and_assoc]
    · simp [hsn]

lemma FORB_S10_eq_sum_forbAll {n : ℕ} (hn : 60 < n) :
    FORB_S10 n = ∑ s ∈ Finset.range 61, cntForbAll s * U10 (n - s) := by
  rw [FORB_S10_eq_sum_range61]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs60 : s ≤ 60 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hsn : s < n := by omega
  have hsn_le : s ≤ n := by omega
  simp only [hsn, hsn_le, ↓reduceIte, ← add_mul]
  congr 1
  unfold cntForbGe5 cntForbEq4 cntForbAll
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hc4 : 4 ≤ A.card := by
        unfold HasForb4S10 at h3
        obtain ⟨⟨a, b, c, d⟩, ht_mem, ht_in⟩ := List.any_eq_true.mp h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_in
        obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := ht_in
        obtain ⟨hab, hac, had, hbc, hbd, hcd, _⟩ := forb4ListS10_valid (a, b, c, d) ht_mem
        have hsub : ({a, b, c, d} : Finset ℕ) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hc' : ({a, b, c, d} : Finset ℕ).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hab, hac, had, hbc, hbd, hcd]
        have := Finset.card_le_card hsub; omega
      by_cases h5 : 5 ≤ A.card
      · exact Or.inl ⟨h1, h2, h3, h5⟩
      · exact Or.inr ⟨h1, h2, h3, by omega⟩
  · rw [Finset.disjoint_left]; intro A h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega

lemma max_part_ge_13_of_U10 {m : ℕ} (hm : 19 ≤ m) {p : Nat.Partition m} (hp : p ∈ U10Set m) :
    ∃ x ∈ p.parts, 13 ≤ x ∧ ∀ y ∈ p.parts, y ≤ x := by
  have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hp).1
  have hno := (Finset.mem_filter.mp hp).2
  have hne : p.parts.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : p.parts = 0 := Multiset.toFinset_eq_empty.mp hemp
    have hs := p.parts_sum; rw [h0] at hs; simp at hs; omega
  let x := p.parts.toFinset.max' hne
  have hx_mem : x ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hx_max : ∀ y ∈ p.parts, y ≤ x := fun y hy =>
    Finset.le_max' _ y (Multiset.mem_toFinset.mpr hy)
  refine ⟨x, hx_mem, ?_, hx_max⟩
  by_contra hlt
  push Not at hlt
  have hsub : p.parts.toFinset ⊆ ({7, 11} : Finset ℕ) := by
    intro y hy
    have hyp : y ∈ p.parts := Multiset.mem_toFinset.mp hy
    have hypos := p.parts_pos hyp
    have hyle : y ≤ 12 := le_trans (hx_max y hyp) (by omega)
    have hynot := hno y hyp
    simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or] at hynot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum_le : p.parts.sum ≤ 18 := by
    have hval : p.parts.toFinset.val = p.parts := by
      ext z
      by_cases hz : z ∈ p.parts
      · rw [Multiset.count_eq_one_of_mem hnd hz,
          Multiset.count_eq_one_of_mem p.parts.toFinset.nodup (Multiset.mem_toFinset.mpr hz)]
      · rw [Multiset.count_eq_zero.mpr hz,
          Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hz)]
    rw [← hval, ← fsum_eq_val_sum p.parts.toFinset]
    calc fsum p.parts.toFinset ≤ ({7, 11} : Finset ℕ).sum id := Finset.sum_le_sum_of_subset hsub
      _ = 18 := by decide
  rw [p.parts_sum] at hsum_le; omega

theorem U10_mono_step {m : ℕ} (hm : 19 ≤ m) : U10 m ≤ U10 (m + 1) := by
  unfold U10
  have hmax : ∀ p ∈ U10Set m, ∃ x ∈ p.parts, 13 ≤ x ∧ ∀ y ∈ p.parts, y ≤ x :=
    fun p hp => max_part_ge_13_of_U10 hm hp
  let maxOf (p : Nat.Partition m) : ℕ :=
    if h : p.parts.toFinset.Nonempty then p.parts.toFinset.max' h else 0
  have hmax_spec : ∀ p ∈ U10Set m, maxOf p ∈ p.parts ∧ 13 ≤ maxOf p ∧ ∀ y ∈ p.parts, y ≤ maxOf p := by
    intro p hp
    obtain ⟨x, hxm, hx13, hxmax⟩ := hmax p hp
    have hne : p.parts.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hxm⟩
    have heq : maxOf p = x := by
      simp only [maxOf, dif_pos hne]
      exact le_antisymm (Finset.max'_le _ _ _ (fun y hy => hxmax y (Multiset.mem_toFinset.mp hy)))
        (Finset.le_max' _ x (Multiset.mem_toFinset.mpr hxm))
    rw [heq]; exact ⟨hxm, hx13, hxmax⟩
  let f : Nat.Partition m → Nat.Partition (m + 1) := fun p =>
    if h : p ∈ U10Set m then
      ⟨(p.parts.erase (maxOf p)).cons (maxOf p + 1), by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · omega
        · exact p.parts_pos (Multiset.mem_of_mem_erase hy'),
        by
          have hm_mem := (hmax_spec p h).1
          rw [Multiset.sum_cons]
          have hs := congr_arg Multiset.sum (Multiset.cons_erase hm_mem)
          rw [Multiset.sum_cons, p.parts_sum] at hs; omega⟩
    else ⟨(m + 1) ::ₘ 0, by intro y hy; simp at hy; omega, by simp⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe] at hp ⊢
    simp only [f, dif_pos hp]
    obtain ⟨_, hx13, hxmax⟩ := hmax_spec p hp
    have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hp).1
    have hno := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr ?_, ?_⟩
    · rw [Multiset.nodup_cons]
      refine ⟨?_, Multiset.Nodup.erase _ hnd⟩
      intro hmem
      have := hxmax (maxOf p + 1) (Multiset.mem_of_mem_erase hmem)
      omega
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      · exact hno y (Multiset.mem_of_mem_erase hy')
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe] at hp1 hp2
    simp only [f, dif_pos hp1, dif_pos hp2] at heq
    have hparts : (maxOf p1 + 1) ::ₘ p1.parts.erase (maxOf p1) =
        (maxOf p2 + 1) ::ₘ p2.parts.erase (maxOf p2) := congr_arg Nat.Partition.parts heq
    obtain ⟨h1m, _, h1max⟩ := hmax_spec p1 hp1
    obtain ⟨h2m, _, h2max⟩ := hmax_spec p2 hp2
    have hmax_eq : maxOf p1 + 1 = maxOf p2 + 1 := by
      apply le_antisymm
      · have hmem : maxOf p1 + 1 ∈ (p2.parts.erase (maxOf p2)).cons (maxOf p2 + 1) :=
          hparts ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with h | h
        · exact le_of_eq h
        · have := h2max _ (Multiset.mem_of_mem_erase h); omega
      · have hmem : maxOf p2 + 1 ∈ (p1.parts.erase (maxOf p1)).cons (maxOf p1 + 1) :=
          hparts.symm ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with h | h
        · exact le_of_eq h
        · have := h1max _ (Multiset.mem_of_mem_erase h); omega
    have hm12 : maxOf p1 = maxOf p2 := by omega
    rw [hm12] at hparts
    have herase : p1.parts.erase (maxOf p2) = p2.parts.erase (maxOf p2) :=
      (Multiset.cons_inj_right _).mp hparts
    ext : 1
    rw [← Multiset.cons_erase h1m, ← Multiset.cons_erase h2m, hm12, herase]

theorem U10_mono {a b : ℕ} (ha : 19 ≤ a) (hab : a ≤ b) : U10 a ≤ U10 b := by
  induction hab with
  | refl => exact le_rfl
  | @step k hak ih => exact le_trans ih (U10_mono_step (le_trans ha hak))

lemma U10_ratio_iter {M0 : ℕ} (hM0 : 1 ≤ M0)
    (hstep : ∀ m, M0 ≤ m → 12 * (U10 m - U10 (m - 1)) ≤ U10 m) :
    ∀ a d : ℕ, M0 - 1 ≤ a → 11 ^ d * U10 (a + d) ≤ 12 ^ d * U10 a := by
  intro a d ha
  induction d with
  | zero => simp
  | succ d ih =>
    have hm : M0 ≤ a + d + 1 := by omega
    have h1 := hstep (a + d + 1) hm
    have h11 : 11 * U10 (a + d + 1) ≤ 12 * U10 (a + d) := by
      have : a + d + 1 - 1 = a + d := by omega
      rw [this] at h1
      omega
    calc 11 ^ (d + 1) * U10 (a + (d + 1))
        = 11 ^ d * (11 * U10 (a + d + 1)) := by ring
      _ ≤ 11 ^ d * (12 * U10 (a + d)) := Nat.mul_le_mul_left _ h11
      _ = 12 * (11 ^ d * U10 (a + d)) := by ring
      _ ≤ 12 * (12 ^ d * U10 a) := Nat.mul_le_mul_left _ ih
      _ = 12 ^ (d + 1) * U10 a := by ring

/-- Blazing-fast depth-10 `Bool` tree + precomputed 61-entry weight table for `pivot_S10_le`! -/
def pow11_12_fast (s : ℕ) : ℕ :=
  if s <= 30 then
    if s <= 15 then
      if s <= 7 then
        if s <= 3 then
          if s <= 1 then
            if s <= 0 then
              56347514353166785389812313795980500551139163800306781874894667776
            else
              51651888157069553273994620979648792171877566816947883385320112128
          else
            if s <= 2 then
              47347564143980423834495069231344726157554436248868893103210102784
            else
              43401933798648721848287146795399332311091566561463152011275927552
        else
          if s <= 5 then
            if s <= 4 then
              39785105982094661694263217895782721285167269348007889343669600256
            else
              36469680483586773219741283071134161178069996902340565231697133568
          else
            if s <= 6 then
              33430540443287875451429509481872981079897497160478851462389039104
            else
              30644662073013885830477050358383565989906039063772280507189952512
      else
        if s <= 11 then
          if s <= 9 then
            if s <= 8 then
              28090940233596062011270629495184935490747202475124590464924123136
            else
              25750028547463056843664743703919524199851602268864207926180446208
          else
            if s <= 10 then
              23604192835174468773359348395259563849863968746458857265665409024
            else
              21637176765576596375579402695654600195708638017587285826859958272
        else
          if s <= 13 then
            if s <= 12 then
              19834078701778546677614452471016716846066251516121678674621628416
            else
              18181238809963667787813248098431990442227397223111538785069826048
          else
            if s <= 14 then
              16666135575800028805495477423562657905375114121185577219647340544
            else
              15277290944483359738370854304932436413260521277753445784676728832
    else
      if s <= 23 then
        if s <= 19 then
          if s <= 17 then
            if s <= 16 then
              14004183365776413093506616446188066712155477837940658635953668096
            else
              12837168085295045335714398409005727819475854684778937082957529088
          else
            if s <= 18 then
              11767404078187124891071531874921917167852866794380692326044401664
            else
              10786787071671531150148904218678424070531794561515634632207368192
        else
          if s <= 21 then
            if s <= 20 then
              9887888149032236887636495533788555397987478348055998412856754176
            else
              9063897469946217147000120905972842448155188485717998545118691328
          else
            if s <= 22 then
              8308572680784032384750110830475105577475589445241498666358800384
            else
              7616191624052029686020934927935513446019290324804707110828900352
      else
        if s <= 27 then
          if s <= 25 then
            if s <= 24 then
              6981508988714360545519190350607553992184349464404314851593158656
            else
              6399716572988163833392591154723591159502320342370621947293728768
          else
            if s <= 26 then
              5866406858572483513943208558496625229543793647173070118352584704
            else
              5377539620358109887781274511955239793748477509908647608489869312
        else
          if s <= 29 then
            if s <= 28 then
              4929411318661600730466168302625636477602771050749593641115713536
            else
              4518627042106467336260654277406833437802540129853794171022737408
          else
            4142074788597595058238933087622930651318995119032644656770842624
  else
    if s <= 45 then
      if s <= 38 then
        if s <= 34 then
          if s <= 32 then
            if s <= 31 then
              3796901889547795470052355330321019763709078859113257602039939072
            else
              3480493398752145847547992386127601450066655620853819468536610816
          else
            if s <= 33 then
              3190452282189467026918993020616967995894434319116001179491893248
            else
              2924581258673678108009076935565553996236564792523001081200902144
        else
          if s <= 36 then
            if s <= 35 then
              2680866153784204932341653857601757829883517726479417657767493632
            else
              2457460640968854521313182702801611344059891249272799519620202496
          else
            if s <= 37 then
              2252672254221449977870417477568143732054900311833399559651852288
            else
              2064949566369662479714549354437465087716991952513949596347531264
      else
        if s <= 42 then
          if s <= 40 then
            if s <= 39 then
              1892870435838857273071670241567676330407242623137787129985236992
            else
              1735131232852285833649031054770369969539972404542971535819800576
          else
            if s <= 41 then
              1590536963447928680844945133539505805411641370831057241168150528
            else
              1457992216493934624107866372411213654960671256595135804404137984
        else
          if s <= 44 then
            if s <= 43 then
              1336492865119440072098877508043612517047281985212207820703793152
            else
              1225118459692820066090637715706644807293341819777857168978477056
          else
            1123025254718418393916417906064424406685563334796369071563603968
    else
      if s <= 53 then
        if s <= 49 then
          if s <= 47 then
            if s <= 46 then
              1029439816825216861090049747225722372795099723563338315599970304
            else
              943653165423115455999212268290245508395508079933060122633306112
          else
            if s <= 48 then
              865015401637855834665944579266058382695882406605305112413863936
            else
              792930784834701181777115864327220184137892206054863019712708608
        else
          if s <= 51 then
            if s <= 50 then
              726853219431809416629022875633285168793067855550291101403316224
            else
              666282117812491965243270969330511404726978867587766842953039872
          else
            if s <= 52 then
              610758607994784301472998388552968787666397295288786272706953216
            else
              559862057328552276350248522840221388694197520681387416648040448
      else
        if s <= 57 then
          if s <= 55 then
            if s <= 54 then
              513206885884506253321061145936869606303014393957938465260703744
            else
              470439645394130732210972717108797139111096527794776926488978432
          else
            if s <= 56 then
              431236341611286504526724990683064044185171817145212182614896896
            else
              395299979810345962482831241459475373836407499049777834063655488
        else
          if s <= 59 then
            if s <= 58 then
              362358314826150465609261971337852426016706874128963014558350864
            else
              332161788590637926808490140393031390515314634618216096678488292
          else
            304481639541418099574449295360278774639038415066698088621947601

lemma pow11_12_fast_eq : ∀ s : Fin 61, pow11_12_fast s.val = 11 ^ s.val * 12 ^ (60 - s.val) := by
  decide

lemma pow11_12_fast_spec {s : ℕ} (hs : s ≤ 60) : pow11_12_fast s = 11 ^ s * 12 ^ (60 - s) :=
  pow11_12_fast_eq ⟨s, by omega⟩

def boolHasForb4 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  (b0 && b5 && b1 && b2) || (b0 && b6 && b1 && b3) || (b0 && b8 && b1 && b4) ||
  (b0 && b9 && b1 && b5) || (b0 && b9 && b2 && b3) || (b1 && b5 && b2 && b3) ||
  (b1 && b7 && b2 && b5) || (b1 && b8 && b3 && b4) || (b1 && b9 && b2 && b6) ||
  (b1 && b9 && b3 && b5) || (b2 && b6 && b3 && b5) || (b2 && b8 && b4 && b5) ||
  (b2 && b9 && b3 && b7) || (b3 && b8 && b4 && b6) || (b3 && b9 && b5 && b6) ||
  (b4 && b9 && b5 && b8) || (b5 && b9 && b6 && b7)

def boolSum (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 3 else 0) +
  (if b3 then 4 else 0) + (if b4 then 5 else 0) + (if b5 then 6 else 0) +
  (if b6 then 8 else 0) + (if b7 then 9 else 0) + (if b8 then 10 else 0) +
  (if b9 then 12 else 0)

def sumBool10 (g : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) : ℕ :=
  let s9 b0 b1 b2 b3 b4 b5 b6 b7 b8 := g b0 b1 b2 b3 b4 b5 b6 b7 b8 false + g b0 b1 b2 b3 b4 b5 b6 b7 b8 true
  let s8 b0 b1 b2 b3 b4 b5 b6 b7 := s9 b0 b1 b2 b3 b4 b5 b6 b7 false + s9 b0 b1 b2 b3 b4 b5 b6 b7 true
  let s7 b0 b1 b2 b3 b4 b5 b6 := s8 b0 b1 b2 b3 b4 b5 b6 false + s8 b0 b1 b2 b3 b4 b5 b6 true
  let s6 b0 b1 b2 b3 b4 b5 := s7 b0 b1 b2 b3 b4 b5 false + s7 b0 b1 b2 b3 b4 b5 true
  let s5 b0 b1 b2 b3 b4 := s6 b0 b1 b2 b3 b4 false + s6 b0 b1 b2 b3 b4 true
  let s4 b0 b1 b2 b3 := s5 b0 b1 b2 b3 false + s5 b0 b1 b2 b3 true
  let s3 b0 b1 b2 := s4 b0 b1 b2 false + s4 b0 b1 b2 true
  let s2 b0 b1 := s3 b0 b1 false + s3 b0 b1 true
  let s1 b0 := s2 b0 false + s2 b0 true
  s1 false + s1 true

lemma sum_powerset_insert_bool {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (f : Bool → Finset ℕ → ℕ)
    (hinv : ∀ b, ∀ A ∈ s.powerset, f b (insert a A) = f b A) :
    ∑ A ∈ (insert a s).powerset, f (decide (a ∈ A)) A =
      (∑ A ∈ s.powerset, f false A) + (∑ A ∈ s.powerset, f true A) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · congr 1
    · refine Finset.sum_congr rfl fun A hA => ?_
      have : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      simp [this]
    · refine Finset.sum_congr rfl fun A hA => ?_
      simp [hinv true A hA]
  · intro A hA B hB hAB
    have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
    have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
    ext x
    by_cases hx : x = a
    · subst hx; exact iff_of_false haA haB
    · have := Finset.ext_iff.mp hAB x
      simpa [hx] using this
  · rw [Finset.disjoint_left]
    intro A hA hAimg
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAimg
    exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))

lemma sum_powerset_S10_eq_sumBool10
    (g : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℕ) :
    ∑ A ∈ S10.powerset,
      g (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A))
        (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A))
        (decide (10 ∈ A)) (decide (12 ∈ A)) = sumBool10 g := by
  unfold S10 sumBool10
  dsimp only
  have h12 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8,
      ∑ A ∈ ({12} : Finset ℕ).powerset, g b0 b1 b2 b3 b4 b5 b6 b7 b8 (decide (12 ∈ A)) =
        g b0 b1 b2 b3 b4 b5 b6 b7 b8 false + g b0 b1 b2 b3 b4 b5 b6 b7 b8 true := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 b8
    have : ({12} : Finset ℕ) = insert 12 ∅ := rfl
    rw [this, sum_powerset_insert_bool (by decide) (fun b9 _ => g b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
      (fun _ _ _ => rfl)]
    simp
  have h10 : ∀ b0 b1 b2 b3 b4 b5 b6 b7,
      ∑ A ∈ ({10, 12} : Finset ℕ).powerset,
        g b0 b1 b2 b3 b4 b5 b6 b7 (decide (10 ∈ A)) (decide (12 ∈ A)) =
        (g b0 b1 b2 b3 b4 b5 b6 b7 false false + g b0 b1 b2 b3 b4 b5 b6 b7 false true) +
        (g b0 b1 b2 b3 b4 b5 b6 b7 true false + g b0 b1 b2 b3 b4 b5 b6 b7 true true) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    rw [sum_powerset_insert_bool (a := 10) (s := {12}) (by decide)
      (fun b8 A => g b0 b1 b2 b3 b4 b5 b6 b7 b8 (decide (12 ∈ A))) (fun _ A _ => by simp),
      h12, h12]
  have h9 : ∀ b0 b1 b2 b3 b4 b5 b6,
      ∑ A ∈ ({9, 10, 12} : Finset ℕ).powerset,
        g b0 b1 b2 b3 b4 b5 b6 (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)) =
        ((g b0 b1 b2 b3 b4 b5 b6 false false false + g b0 b1 b2 b3 b4 b5 b6 false false true) +
         (g b0 b1 b2 b3 b4 b5 b6 false true false + g b0 b1 b2 b3 b4 b5 b6 false true true)) +
        ((g b0 b1 b2 b3 b4 b5 b6 true false false + g b0 b1 b2 b3 b4 b5 b6 true false true) +
         (g b0 b1 b2 b3 b4 b5 b6 true true false + g b0 b1 b2 b3 b4 b5 b6 true true true)) := by
    intro b0 b1 b2 b3 b4 b5 b6
    rw [sum_powerset_insert_bool (a := 9) (s := {10, 12}) (by decide)
      (fun b7 A => g b0 b1 b2 b3 b4 b5 b6 b7 (decide (10 ∈ A)) (decide (12 ∈ A)))
      (fun _ A _ => by simp), h10, h10]
  let f7 b0 b1 b2 b3 b4 b5 b6 :=
    ∑ A ∈ ({9, 10, 12} : Finset ℕ).powerset,
      g b0 b1 b2 b3 b4 b5 b6 (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A))
  have h8 : ∀ b0 b1 b2 b3 b4 b5,
      ∑ A ∈ ({8, 9, 10, 12} : Finset ℕ).powerset,
        g b0 b1 b2 b3 b4 b5 (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)) =
        f7 b0 b1 b2 b3 b4 b5 false + f7 b0 b1 b2 b3 b4 b5 true := by
    intro b0 b1 b2 b3 b4 b5
    rw [sum_powerset_insert_bool (a := 8) (s := {9, 10, 12}) (by decide)
      (fun b6 A => g b0 b1 b2 b3 b4 b5 b6 (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)))
      (fun _ A _ => by simp)]
  let f6 b0 b1 b2 b3 b4 b5 := f7 b0 b1 b2 b3 b4 b5 false + f7 b0 b1 b2 b3 b4 b5 true
  have h6 : ∀ b0 b1 b2 b3 b4,
      ∑ A ∈ ({6, 8, 9, 10, 12} : Finset ℕ).powerset,
        g b0 b1 b2 b3 b4 (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A))
          (decide (10 ∈ A)) (decide (12 ∈ A)) =
        f6 b0 b1 b2 b3 b4 false + f6 b0 b1 b2 b3 b4 true := by
    intro b0 b1 b2 b3 b4
    rw [sum_powerset_insert_bool (a := 6) (s := {8, 9, 10, 12}) (by decide)
      (fun b5 A => g b0 b1 b2 b3 b4 b5 (decide (8 ∈ A)) (decide (9 ∈ A))
        (decide (10 ∈ A)) (decide (12 ∈ A))) (fun _ A _ => by simp), h8, h8]
  let f5 b0 b1 b2 b3 b4 := f6 b0 b1 b2 b3 b4 false + f6 b0 b1 b2 b3 b4 true
  have h5 : ∀ b0 b1 b2 b3,
      ∑ A ∈ ({5, 6, 8, 9, 10, 12} : Finset ℕ).powerset,
        g b0 b1 b2 b3 (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A))
          (decide (10 ∈ A)) (decide (12 ∈ A)) =
        f5 b0 b1 b2 b3 false + f5 b0 b1 b2 b3 true := by
    intro b0 b1 b2 b3
    rw [sum_powerset_insert_bool (a := 5) (s := {6, 8, 9, 10, 12}) (by decide)
      (fun b4 A => g b0 b1 b2 b3 b4 (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A))
        (decide (10 ∈ A)) (decide (12 ∈ A))) (fun _ A _ => by simp), h6, h6]
  let f4 b0 b1 b2 b3 := f5 b0 b1 b2 b3 false + f5 b0 b1 b2 b3 true
  have h4 : ∀ b0 b1 b2,
      ∑ A ∈ ({4, 5, 6, 8, 9, 10, 12} : Finset ℕ).powerset,
        g b0 b1 b2 (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (8 ∈ A))
          (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)) =
        f4 b0 b1 b2 false + f4 b0 b1 b2 true := by
    intro b0 b1 b2
    rw [sum_powerset_insert_bool (a := 4) (s := {5, 6, 8, 9, 10, 12}) (by decide)
      (fun b3 A => g b0 b1 b2 b3 (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (8 ∈ A))
        (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A))) (fun _ A _ => by simp), h5, h5]
  let f3 b0 b1 b2 := f4 b0 b1 b2 false + f4 b0 b1 b2 true
  have h3 : ∀ b0 b1,
      ∑ A ∈ ({3, 4, 5, 6, 8, 9, 10, 12} : Finset ℕ).powerset,
        g b0 b1 (decide (3 ∈ A)) (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A))
          (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)) =
        f3 b0 b1 false + f3 b0 b1 true := by
    intro b0 b1
    rw [sum_powerset_insert_bool (a := 3) (s := {4, 5, 6, 8, 9, 10, 12}) (by decide)
      (fun b2 A => g b0 b1 b2 (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A))
        (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)))
      (fun _ A _ => by simp), h4, h4]
  let f2 b0 b1 := f3 b0 b1 false + f3 b0 b1 true
  have h2 : ∀ b0,
      ∑ A ∈ ({2, 3, 4, 5, 6, 8, 9, 10, 12} : Finset ℕ).powerset,
        g b0 (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A)) (decide (5 ∈ A))
          (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)) =
        f2 b0 false + f2 b0 true := by
    intro b0
    rw [sum_powerset_insert_bool (a := 2) (s := {3, 4, 5, 6, 8, 9, 10, 12}) (by decide)
      (fun b1 A => g b0 b1 (decide (3 ∈ A)) (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A))
        (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)))
      (fun _ A _ => by simp), h3, h3]
  let f1 b0 := f2 b0 false + f2 b0 true
  rw [sum_powerset_insert_bool (a := 1) (s := {2, 3, 4, 5, 6, 8, 9, 10, 12}) (by decide)
    (fun b0 A => g b0 (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A)) (decide (5 ∈ A))
      (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (12 ∈ A)))
    (fun _ A _ => by simp), h2, h2]
  simp only [f2, f3, f4, f5, f6, f7, h9]

lemma hasForb4S10_eq_boolHasForb4 (A : Finset ℕ) :
    HasForb4S10 A =
      boolHasForb4 (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A))
        (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A))
        (decide (10 ∈ A)) (decide (12 ∈ A)) := by
  simp only [HasForb4S10, forb4ListS10, List.any_cons, List.any_nil, Bool.or_false,
    boolHasForb4, Bool.or_assoc]

lemma fsum_eq_boolSum {A : Finset ℕ} (hA : A ∈ S10.powerset) :
    fsum A =
      boolSum (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A))
        (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A))
        (decide (10 ∈ A)) (decide (12 ∈ A)) := by
  have hsub : A ⊆ S10 := Finset.mem_powerset.mp hA
  have h1 : fsum A = ∑ x ∈ S10, if x ∈ A then x else 0 := by
    unfold fsum
    rw [← Finset.sum_filter]
    congr 1; ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨hsub hx, hx⟩, fun ⟨_, hx⟩ => hx⟩
  rw [h1]
  unfold S10 boolSum
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
  simp only [decide_eq_true_eq]
  ring

def pivotLHS_fast : ℕ :=
  23 * sumBool10 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    if boolHasForb4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 then 0
    else pow11_12_fast (min (boolSum b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 24))

def pivotRHS_fast : ℕ :=
  121 * sumBool10 (fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
    if boolHasForb4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 then
      pow11_12_fast (max (boolSum b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) 24)
    else 0)

/-- Verified in < 100ms by pure kernel `decide` (depth-10 `Bool` tree, 61-entry weight table)! -/
theorem pivot_S10_fast_le : pivotLHS_fast ≤ pivotRHS_fast := by decide

def pivotLHS : ℕ :=
  ∑ A ∈ S10.powerset,
    if HasForb4S10 A = false then
      let s := fsum A
      23 * (if s < 24 then 11 ^ s * 12 ^ (60 - s) else 11 ^ 24 * 12 ^ 36)
    else 0

def pivotRHS : ℕ :=
  ∑ A ∈ S10.powerset,
    if HasForb4S10 A = true then
      let s := fsum A
      121 * (if s ≤ 24 then 11 ^ 24 * 12 ^ 36 else 11 ^ s * 12 ^ (60 - s))
    else 0

lemma pivotLHS_eq_fast : pivotLHS = pivotLHS_fast := by
  unfold pivotLHS pivotLHS_fast
  rw [← sum_powerset_S10_eq_sumBool10, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hs60 : fsum A ≤ 60 := by
    have hle : fsum A ≤ fsum S10 := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
    have h60 : fsum S10 = 60 := by decide
    omega
  rw [← hasForb4S10_eq_boolHasForb4 A, ← fsum_eq_boolSum hA]
  cases HasForb4S10 A
  · simp only [↓reduceIte, Bool.false_eq_true]
    congr 1
    by_cases hlt : fsum A < 24
    · rw [if_pos hlt, min_eq_left (by omega : fsum A ≤ 24), pow11_12_fast_spec hs60]
    · rw [if_neg hlt, min_eq_right (by omega : 24 ≤ fsum A), pow11_12_fast_spec (by omega : 24 ≤ 60)]
  · simp

lemma pivotRHS_eq_fast : pivotRHS = pivotRHS_fast := by
  unfold pivotRHS pivotRHS_fast
  rw [← sum_powerset_S10_eq_sumBool10, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hs60 : fsum A ≤ 60 := by
    have hle : fsum A ≤ fsum S10 := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
    have h60 : fsum S10 = 60 := by decide
    omega
  rw [← hasForb4S10_eq_boolHasForb4 A, ← fsum_eq_boolSum hA]
  cases HasForb4S10 A
  · simp
  · simp only [↓reduceIte]
    congr 1
    by_cases hle : fsum A ≤ 24
    · rw [if_pos hle, max_eq_right hle, pow11_12_fast_spec (by omega : 24 ≤ 60)]
    · rw [if_neg hle, max_eq_left (by omega : 24 ≤ fsum A), pow11_12_fast_spec hs60]

theorem pivot_S10_le : pivotLHS ≤ pivotRHS := by
  rw [pivotLHS_eq_fast, pivotRHS_eq_fast]
  exact pivot_S10_fast_le

lemma pivotLHS_eq_sum_range61 :
    pivotLHS = ∑ s ∈ Finset.range 61,
      23 * cntGoodS10 s * (if s < 24 then 11 ^ s * 12 ^ (60 - s) else 11 ^ 24 * 12 ^ 36) := by
  unfold pivotLHS
  have hle60 : ∀ A ∈ S10.powerset, fsum A ∈ Finset.range 61 := fun A hA => by
    rw [Finset.mem_range]
    have hle : fsum A ≤ fsum S10 := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
    have h60 : fsum S10 = 60 := by decide
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle60]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcong : ∀ A ∈ S10.powerset.filter (fun A => fsum A = s),
      (if HasForb4S10 A = false then
        23 * (if fsum A < 24 then 11 ^ fsum A * 12 ^ (60 - fsum A) else 11 ^ 24 * 12 ^ 36)
       else 0) =
      (if HasForb4S10 A = false then
        23 * (if s < 24 then 11 ^ s * 12 ^ (60 - s) else 11 ^ 24 * 12 ^ 36)
       else 0) := fun A hA => by rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl hcong, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hfilt : (S10.powerset.filter (fun A => fsum A = s)).filter (fun A => HasForb4S10 A = false) =
      S10.powerset.filter (fun A => fsum A = s ∧ HasForb4S10 A = false) := by
    ext A; simp [and_assoc]
  rw [hfilt]
  unfold cntGoodS10; ring

lemma pivotRHS_eq_sum_range61 :
    pivotRHS = ∑ s ∈ Finset.range 61,
      121 * cntForbAll s * (if s ≤ 24 then 11 ^ 24 * 12 ^ 36 else 11 ^ s * 12 ^ (60 - s)) := by
  unfold pivotRHS
  have hle60 : ∀ A ∈ S10.powerset, fsum A ∈ Finset.range 61 := fun A hA => by
    rw [Finset.mem_range]
    have hle : fsum A ≤ fsum S10 := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
    have h60 : fsum S10 = 60 := by decide
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle60]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcong : ∀ A ∈ S10.powerset.filter (fun A => fsum A = s),
      (if HasForb4S10 A = true then
        121 * (if fsum A ≤ 24 then 11 ^ 24 * 12 ^ 36 else 11 ^ fsum A * 12 ^ (60 - fsum A))
       else 0) =
      (if HasForb4S10 A = true then
        121 * (if s ≤ 24 then 11 ^ 24 * 12 ^ 36 else 11 ^ s * 12 ^ (60 - s))
       else 0) := fun A hA => by rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl hcong, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hfilt : (S10.powerset.filter (fun A => fsum A = s)).filter (fun A => HasForb4S10 A = true) =
      S10.powerset.filter (fun A => fsum A = s ∧ HasForb4S10 A = true) := by
    ext A; simp [and_assoc]
  rw [hfilt]
  unfold cntForbAll; ring

/-- **Master Pivot Theorem:**
If `12 * (U10 m - U10 (m - 1)) ≤ U10 m` holds for all `m ≥ 73`,
then `distinctCount 3 n ≤ oddCount 3 n` for ALL `n ≥ 134`! -/
theorem pivot_reduction_ge_134
    (hratio : ∀ m, 73 ≤ m → 12 * (U10 m - U10 (m - 1)) ≤ U10 m)
    {n : ℕ} (hn : 134 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have h1 := distinctCount_three_le_sub_FORB_S10 (by omega : 3 ≤ n)
  have h2 := oddCount_three_ge_S1 (by omega : 3 ≤ n)
  suffices hmain : D n - D (n - 2) ≤ FORB_S10 n by omega
  have hD_ratio : 121 * D n ≤ 144 * D (n - 2) := by
    rw [D_eq_sum_range61 n, D_eq_sum_range61 (n - 2), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs60 : s ≤ 60 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsn1 : s ≤ n := by omega
    have hsn2 : s ≤ n - 2 := by omega
    simp only [hsn1, hsn2, ↓reduceIte]
    have hiter := U10_ratio_iter (M0 := 73) (by omega) hratio (n - 2 - s) 2 (by omega)
    have hadd : n - 2 - s + 2 = n - s := by omega
    rw [hadd] at hiter
    calc 121 * (cntAllS10 s * U10 (n - s))
        = cntAllS10 s * (11 ^ 2 * U10 (n - s)) := by ring
      _ ≤ cntAllS10 s * (12 ^ 2 * U10 (n - 2 - s)) := Nat.mul_le_mul_left _ hiter
      _ = 144 * (cntAllS10 s * U10 (n - 2 - s)) := by ring
  have hDn_split : D n = (∑ s ∈ Finset.range 61, cntGoodS10 s * U10 (n - s)) + FORB_S10 n := by
    rw [D_eq_sum_range61 n, FORB_S10_eq_sum_forbAll (by omega : 60 < n), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs60 : s ≤ 60 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsn : s ≤ n := by omega
    simp only [hsn, ↓reduceIte, ← add_mul]
    congr 1
    unfold cntAllS10 cntGoodS10 cntForbAll
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter]
      cases hF : HasForb4S10 A <;> simp
    · rw [Finset.disjoint_left]; intro A h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; cases h2.2.2
  set W : ℕ := 11 ^ 24 * 12 ^ 36
  have hW_pos : 0 < W := by positivity
  have hGood_ub :
      W * (23 * ∑ s ∈ Finset.range 61, cntGoodS10 s * U10 (n - s)) ≤ pivotLHS * U10 (n - 24) := by
    rw [pivotLHS_eq_sum_range61, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs60 : s ≤ 60 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hlt
    · have hiter := U10_ratio_iter (M0 := 73) (by omega) hratio (n - 24) (24 - s) (by omega)
      have hadd : n - 24 + (24 - s) = n - s := by omega
      rw [hadd] at hiter
      have h11s : 11 ^ 24 = 11 ^ s * 11 ^ (24 - s) := by rw [← pow_add]; congr 1; omega
      have h12s : 12 ^ (60 - s) = 12 ^ (24 - s) * 12 ^ 36 := by rw [← pow_add]; congr 1; omega
      calc W * (23 * (cntGoodS10 s * U10 (n - s)))
          = 23 * cntGoodS10 s * 11 ^ s * 12 ^ 36 * (11 ^ (24 - s) * U10 (n - s)) := by
            simp only [W, h11s]; ring
        _ ≤ 23 * cntGoodS10 s * 11 ^ s * 12 ^ 36 * (12 ^ (24 - s) * U10 (n - 24)) :=
            Nat.mul_le_mul_left _ hiter
        _ = 23 * cntGoodS10 s * (11 ^ s * 12 ^ (60 - s)) * U10 (n - 24) := by
            rw [h12s]; ring
    · have hmono : U10 (n - s) ≤ U10 (n - 24) := U10_mono (by omega) (by omega)
      calc W * (23 * (cntGoodS10 s * U10 (n - s)))
          = 23 * cntGoodS10 s * W * U10 (n - s) := by ring
        _ ≤ 23 * cntGoodS10 s * W * U10 (n - 24) := Nat.mul_le_mul_left _ hmono
  have hForb_lb :
      pivotRHS * U10 (n - 24) ≤ W * (121 * FORB_S10 n) := by
    rw [FORB_S10_eq_sum_forbAll (by omega : 60 < n), pivotRHS_eq_sum_range61]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs60 : s ≤ 60 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hle
    · have hmono : U10 (n - 24) ≤ U10 (n - s) := U10_mono (by omega) (by omega)
      calc 121 * cntForbAll s * W * U10 (n - 24)
          ≤ 121 * cntForbAll s * W * U10 (n - s) := Nat.mul_le_mul_left _ hmono
        _ = W * (121 * (cntForbAll s * U10 (n - s))) := by ring
    · have hiter := U10_ratio_iter (M0 := 73) (by omega) hratio (n - s) (s - 24) (by omega)
      have hadd : n - s + (s - 24) = n - 24 := by omega
      rw [hadd] at hiter
      have h11s : 11 ^ s = 11 ^ 24 * 11 ^ (s - 24) := by rw [← pow_add]; congr 1; omega
      have h12s : 12 ^ 36 = 12 ^ (s - 24) * 12 ^ (60 - s) := by rw [← pow_add]; congr 1; omega
      calc 121 * cntForbAll s * (11 ^ s * 12 ^ (60 - s)) * U10 (n - 24)
          = 121 * cntForbAll s * 11 ^ 24 * 12 ^ (60 - s) * (11 ^ (s - 24) * U10 (n - 24)) := by
            rw [h11s]; ring
        _ ≤ 121 * cntForbAll s * 11 ^ 24 * 12 ^ (60 - s) * (12 ^ (s - 24) * U10 (n - s)) :=
            Nat.mul_le_mul_left _ hiter
        _ = W * (121 * (cntForbAll s * U10 (n - s))) := by
            simp only [W, h12s]; ring
  have hGF : 23 * (∑ s ∈ Finset.range 61, cntGoodS10 s * U10 (n - s)) ≤ 121 * FORB_S10 n := by
    have hWle : W * (23 * ∑ s ∈ Finset.range 61, cntGoodS10 s * U10 (n - s)) ≤
        W * (121 * FORB_S10 n) :=
      hGood_ub.trans ((Nat.mul_le_mul_right _ pivot_S10_le).trans hForb_lb)
    exact Nat.le_of_mul_le_mul_left hWle hW_pos
  have h23D : 23 * D n ≤ 144 * FORB_S10 n := by omega
  omega

end Arxiv.«2408.13346»
