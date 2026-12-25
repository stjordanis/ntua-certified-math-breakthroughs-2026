import PartitionsE3Core
import PartitionsE3Tables

/-!
# Small Cases `21 ≤ n ≤ 39` for Ballantine–Beck–Merca Conjecture 1(ii)

Closes every single integer `n ∈ {21, 22, ..., 39}` by pairing `oddCount_three_ge_S123_extra`
with tiny explicit odd-partition witness lists `E(n)` (`|E(n)| ≤ 15`):
- Odd `n`: length-3 witnesses `{a, b, c}` with `a*b*c > n - 2` and `a*b*c ≠ 9*(n - 6)`.
- Even `n`: length-4 witnesses `{a, b, c, d}` with `a < b ≤ c ≤ d` and `9 ∉ pre 3`.
- `n = 24`: 10 length-4 witnesses plus the single length-6 witness `{1, 3, 5, 5, 5, 5}`.
-/

namespace Arxiv.«2408.13346»

open Finset Nat

/-! ### Helper Lemmas on Multiset Products and Disjointness from `S1 ∪ S2 ∪ S3` -/

lemma pre3_triple (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    pre 3 (⟨a ::ₘ b ::ₘ c ::ₘ 0, by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption, rfl⟩ : Nat.Partition (a + (b + c))) =
    (a * b * c) ::ₘ 0 := by
  unfold pre
  have hcard : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).card = 3 := by simp
  have hself : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).powersetCard 3 = (a ::ₘ b ::ₘ c ::ₘ 0) ::ₘ 0 := by
    simpa [hcard] using Multiset.powersetCard_self (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ)
  rw [hself]
  simp [mul_assoc]

lemma pre3_of_four {n : ℕ} {p : Nat.Partition n} {a b c d : ℕ}
    (hp : p.parts = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) :
    pre 3 p = (a * b * c) ::ₘ (a * b * d) ::ₘ (a * c * d) ::ₘ (b * c * d) ::ₘ 0 := by
  unfold pre; rw [hp]
  have h3 : (b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ).powersetCard 3 = (b ::ₘ c ::ₘ d ::ₘ 0) ::ₘ 0 := by
    have hc3 : (b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ).card = 3 := by simp
    simpa [hc3] using Multiset.powersetCard_self (b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ)
  have h2 : (b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ).powersetCard 2 =
      (c ::ₘ d ::ₘ 0) ::ₘ (b ::ₘ c ::ₘ 0) ::ₘ (b ::ₘ d ::ₘ 0) ::ₘ 0 := by
    rw [Multiset.powersetCard_cons]
    have hc2 : (c ::ₘ d ::ₘ 0 : Multiset ℕ).card = 2 := by simp
    have hcd : (c ::ₘ d ::ₘ 0 : Multiset ℕ).powersetCard 2 = (c ::ₘ d ::ₘ 0) ::ₘ 0 := by
      simpa [hc2] using Multiset.powersetCard_self (c ::ₘ d ::ₘ 0 : Multiset ℕ)
    rw [hcd, Multiset.powersetCard_one]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, zero_add]
    rfl
  have hpc : (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ).powersetCard 3 =
      (b ::ₘ c ::ₘ d ::ₘ 0) ::ₘ (a ::ₘ c ::ₘ d ::ₘ 0) ::ₘ (a ::ₘ b ::ₘ c ::ₘ 0) ::ₘ (a ::ₘ b ::ₘ d ::ₘ 0) ::ₘ 0 := by
    rw [Multiset.powersetCard_cons, h3, h2]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, zero_add]
  rw [hpc]
  ext x
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
    mul_one, Multiset.count_cons, Multiset.count_zero, mul_assoc]
  ring

lemma pre3_quad (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    pre 3 (⟨a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0, by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption, rfl⟩ : Nat.Partition (a + (b + (c + d)))) =
    (a * b * c) ::ₘ (a * b * d) ::ₘ (a * c * d) ::ₘ (b * c * d) ::ₘ 0 :=
  pre3_of_four rfl

lemma card_eq_three_of_choose_three_eq_one {k : ℕ} (h : k.choose 3 = 1) : k = 3 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Nat.choose_eq_zero_of_lt hlt] at h; omega
  · have h4 : 4 ≤ k := by omega
    have hle := Nat.choose_le_choose 3 h4
    have hc4 : Nat.choose 4 3 = 4 := by decide
    omega

lemma card_eq_four_of_choose_three_eq_four {k : ℕ} (h : k.choose 3 = 4) : k = 4 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h3 : k ≤ 3 := by omega
    have hle := Nat.choose_le_choose 3 h3
    have hc3 : Nat.choose 3 3 = 1 := by decide
    omega
  · have h5 : 5 ≤ k := by omega
    have hle := Nat.choose_le_choose 3 h5
    have hc5 : Nat.choose 5 3 = 10 := by decide
    omega

lemma card_eq_six_of_choose_three_eq_twenty {k : ℕ} (h : k.choose 3 = 20) : k = 6 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h5 : k ≤ 5 := by omega
    have hle := Nat.choose_le_choose 3 h5
    have hc5 : Nat.choose 5 3 = 10 := by decide
    omega
  · have h7 : 7 ≤ k := by omega
    have hle := Nat.choose_le_choose 3 h7
    have hc7 : Nat.choose 7 3 = 35 := by decide
    omega

/-- Disjointness of a clean length-3 witness from `S1 ∪ S2 ∪ S3`. -/
lemma len3_disjoint_S123 {n : ℕ} (hn : 10 ≤ n) {p : Nat.Partition n}
    {a b c : ℕ} (hp : p.parts = a ::ₘ b ::ₘ c ::ₘ 0)
    (hgt : n - 2 < a * b * c) (hne9 : a * b * c ≠ 9 * (n - 6)) :
    pre 3 p ∉ (((S1Set n).image (pre 3)) ∪ ((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3))) := by
  have hpre_p : pre 3 p = (a * b * c) ::ₘ 0 := by
    unfold pre; rw [hp]
    have hcard : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).card = 3 := by simp
    have hself : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).powersetCard 3 = (a ::ₘ b ::ₘ c ::ₘ 0) ::ₘ 0 := by
      simpa [hcard] using Multiset.powersetCard_self (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ)
    rw [hself]; simp [mul_assoc]
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq heq
    have hq3 : q.parts.card = 3 := card_eq_three_of_choose_three_eq_one (by
      have hc := congr_arg Multiset.card heq
      rw [hpre_p] at hc; unfold pre at hc
      simpa [Multiset.card_powersetCard] using hc)
    have hle : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases h1 : x = 1
      · subst h1; simpa using (Finset.mem_filter.mp hq).2
      · simp [h1]
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have hu1 : u.card = 1 := by
      have hc := congr_arg Multiset.card hu; simp [hq3] at hc; omega
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hu1
    have hq_eq : q.parts = 1 ::ₘ 1 ::ₘ x ::ₘ 0 := by
      rw [hu]; simp only [Multiset.cons_add, zero_add]; rfl
    have hsum := q.parts_sum; rw [hq_eq] at hsum; simp at hsum
    have hpre_q : pre 3 q = x ::ₘ 0 := by
      unfold pre; rw [hq_eq]
      have hc3 : (1 ::ₘ 1 ::ₘ x ::ₘ 0 : Multiset ℕ).card = 3 := by simp
      have hs : (1 ::ₘ 1 ::ₘ x ::ₘ 0 : Multiset ℕ).powersetCard 3 = (1 ::ₘ 1 ::ₘ x ::ₘ 0) ::ₘ 0 := by
        simpa [hc3] using Multiset.powersetCard_self (1 ::ₘ 1 ::ₘ x ::ₘ 0 : Multiset ℕ)
      rw [hs]; simp
    rw [hpre_q, hpre_p] at heq
    have hx : x = a * b * c := by simpa using heq
    omega
  · intro q hq heq
    have hq3 : q.parts.card = 3 := card_eq_three_of_choose_three_eq_one (by
      have hc := congr_arg Multiset.card heq
      rw [hpre_p] at hc; unfold pre at hc
      simpa [Multiset.card_powersetCard] using hc)
    have hle : (1 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
      have h2 := (Finset.mem_filter.mp hq).2
      rw [Multiset.le_iff_count]; intro x
      by_cases h1 : x = 1
      · subst h1; simp [h2.1]
      · by_cases h3 : x = 3
        · subst h3; simpa using h2.2
        · simp [h1, h3]
    have hq_eq : q.parts = 1 ::ₘ 3 ::ₘ 3 ::ₘ 0 :=
      (Multiset.eq_of_le_of_card_le hle (by simp [hq3])).symm
    have hsum := q.parts_sum; rw [hq_eq] at hsum; simp at hsum; omega
  · intro q hq heq
    have hq3 : q.parts.card = 3 := card_eq_three_of_choose_three_eq_one (by
      have hc := congr_arg Multiset.card heq
      rw [hpre_p] at hc; unfold pre at hc
      simpa [Multiset.card_powersetCard] using hc)
    have hle : (3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases h3 : x = 3
      · subst h3; simpa using (Finset.mem_filter.mp hq).2
      · simp [h3]
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have hu1 : u.card = 1 := by
      have hc := congr_arg Multiset.card hu; simp [hq3] at hc; omega
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hu1
    have hq_eq : q.parts = 3 ::ₘ 3 ::ₘ x ::ₘ 0 := by
      rw [hu]; simp only [Multiset.cons_add, zero_add]; rfl
    have hsum := q.parts_sum; rw [hq_eq] at hsum; simp at hsum
    have hpre_q : pre 3 q = (9 * x) ::ₘ 0 := by
      unfold pre; rw [hq_eq]
      have hc3 : (3 ::ₘ 3 ::ₘ x ::ₘ 0 : Multiset ℕ).card = 3 := by simp
      have hs : (3 ::ₘ 3 ::ₘ x ::ₘ 0 : Multiset ℕ).powersetCard 3 = (3 ::ₘ 3 ::ₘ x ::ₘ 0) ::ₘ 0 := by
        simpa [hc3] using Multiset.powersetCard_self (3 ::ₘ 3 ::ₘ x ::ₘ 0 : Multiset ℕ)
      rw [hs]
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
      congr 1; ring
    rw [hpre_q, hpre_p] at heq
    have hx : 9 * x = a * b * c := by simpa using heq
    omega

/-- Disjointness of a clean length-4 witness (`a < b ≤ c ≤ d`, `9 ∉ pre 3`) from `S1 ∪ S2 ∪ S3`. -/
lemma len4_disjoint_S123 {n : ℕ} {p : Nat.Partition n}
    {a b c d : ℕ} (hp : p.parts = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h9 : a * b * c ≠ 9 ∧ a * b * d ≠ 9 ∧ a * c * d ≠ 9 ∧ b * c * d ≠ 9) :
    pre 3 p ∉ (((S1Set n).image (pre 3)) ∪ ((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3))) := by
  have hpre_p : pre 3 p = (a * b * c) ::ₘ (a * b * d) ::ₘ (a * c * d) ::ₘ (b * c * d) ::ₘ 0 :=
    pre3_of_four hp
  have hmax_unique : ∀ M, (∀ z ∈ pre 3 p, z ≤ M) → (pre 3 p).count M ≤ 1 := by
    intro M hM
    have hbc_pos : 0 < b * c := Nat.mul_pos (by omega) (by omega)
    have hbd_pos : 0 < b * d := Nat.mul_pos (by omega) (by omega)
    have hcd_pos : 0 < c * d := Nat.mul_pos (by omega) (by omega)
    have hlt1 : a * b * c < b * c * d :=
      calc a * b * c = a * (b * c) := by ring
        _ < b * (b * c) := Nat.mul_lt_mul_of_pos_right hab hbc_pos
        _ ≤ d * (b * c) := Nat.mul_le_mul_right _ (by omega)
        _ = b * c * d := by ring
    have hlt2 : a * b * d < b * c * d :=
      calc a * b * d = a * (b * d) := by ring
        _ < b * (b * d) := Nat.mul_lt_mul_of_pos_right hab hbd_pos
        _ ≤ c * (b * d) := Nat.mul_le_mul_right _ hbc
        _ = b * c * d := by ring
    have hlt3 : a * c * d < b * c * d :=
      calc a * c * d = a * (c * d) := by ring
        _ < b * (c * d) := Nat.mul_lt_mul_of_pos_right hab hcd_pos
        _ = b * c * d := by ring
    have hbcd_le : b * c * d ≤ M := hM (b * c * d) (by rw [hpre_p]; simp)
    rw [hpre_p]
    simp only [Multiset.count_cons, Multiset.count_zero]
    have h1 : M ≠ a * b * c := by omega
    have h2 : M ≠ a * b * d := by omega
    have h3 : M ≠ a * c * d := by omega
    simp only [if_neg h1, if_neg h2, if_neg h3]
    split_ifs <;> omega
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `q ∈ S1Set n`: `q = {1, 1, x, y}` -> max `x * y` has count `≥ 2` in `pre 3 q`!
    intro q hq heq
    have hq4 : q.parts.card = 4 := card_eq_four_of_choose_three_eq_four (by
      have hc := congr_arg Multiset.card heq
      rw [hpre_p] at hc; unfold pre at hc
      simpa [Multiset.card_powersetCard] using hc)
    have hle : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases h1 : x = 1
      · subst h1; simpa using (Finset.mem_filter.mp hq).2
      · simp [h1]
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have hu2 : u.card = 2 := by
      have hc := congr_arg Multiset.card hu; simp [hq4] at hc; omega
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp hu2
    have hq_eq : q.parts = 1 ::ₘ 1 ::ₘ x ::ₘ y ::ₘ 0 := by
      rw [hu]; simp only [Multiset.cons_add, zero_add]; rfl
    have hx1 : 1 ≤ x := q.parts_pos (hq_eq ▸ by simp)
    have hy1 : 1 ≤ y := q.parts_pos (hq_eq ▸ by simp)
    have hpre_q : pre 3 q = x ::ₘ y ::ₘ (x * y) ::ₘ (x * y) ::ₘ 0 := by
      have h := pre3_of_four hq_eq
      rw [h]; simp only [one_mul]
    have hle_xy : ∀ z ∈ pre 3 p, z ≤ x * y := by
      intro z hz; rw [← heq, hpre_q] at hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> nlinarith
    have hcnt2 : 2 ≤ (pre 3 p).count (x * y) := by
      rw [← heq, hpre_q]; simp [Multiset.count_cons]; omega
    have hcnt1 := hmax_unique (x * y) hle_xy
    omega
  · -- `q ∈ S2Set n`: `9 ∈ pre 3 q` contradicts `9 ∉ pre 3 p`!
    intro q hq heq
    have h9in := (S2_pre3_props hq).1
    rw [heq, hpre_p] at h9in
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h9in
    rcases h9in with h | h | h | h
    · exact h9.1 h.symm
    · exact h9.2.1 h.symm
    · exact h9.2.2.1 h.symm
    · exact h9.2.2.2 h.symm
  · -- `q ∈ S3Set n`: `q = {3, 3, x, y}` (`3 ≤ x, y`) -> max `3 * x * y` has count `≥ 2`!
    intro q hq heq
    have hq4 : q.parts.card = 4 := card_eq_four_of_choose_three_eq_four (by
      have hc := congr_arg Multiset.card heq
      rw [hpre_p] at hc; unfold pre at hc
      simpa [Multiset.card_powersetCard] using hc)
    have hle : (3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases h3 : x = 3
      · subst h3; simpa using (Finset.mem_filter.mp hq).2
      · simp [h3]
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have hu2 : u.card = 2 := by
      have hc := congr_arg Multiset.card hu; simp [hq4] at hc; omega
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp hu2
    have hq_eq : q.parts = 3 ::ₘ 3 ::ₘ x ::ₘ y ::ₘ 0 := by
      rw [hu]; simp only [Multiset.cons_add, zero_add]; rfl
    have hrest := mem_restricted_iff.mp (Finset.mem_filter.mp hq).1
    have hx3 : 3 ≤ x := (hrest x (hq_eq ▸ by simp)).2
    have hy3 : 3 ≤ y := (hrest y (hq_eq ▸ by simp)).2
    have hpre_q : pre 3 q = (9 * x) ::ₘ (9 * y) ::ₘ (3 * x * y) ::ₘ (3 * x * y) ::ₘ 0 :=
      pre3_of_four hq_eq
    have hle_3xy : ∀ z ∈ pre 3 p, z ≤ 3 * x * y := by
      intro z hz; rw [← heq, hpre_q] at hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> nlinarith
    have hcnt2 : 2 ≤ (pre 3 p).count (3 * x * y) := by
      rw [← heq, hpre_q]; simp [Multiset.count_cons]; omega
    have hcnt1 := hmax_unique (3 * x * y) hle_3xy
    omega

/-- Sorted 4-tuple equality from multiset equality (elementary max-peeling). -/
lemma sorted4_eq_of_multiset_eq {u1 u2 u3 u4 v1 v2 v3 v4 : ℕ}
    (hu : u1 ≤ u2 ∧ u2 ≤ u3 ∧ u3 ≤ u4) (hv : v1 ≤ v2 ∧ v2 ≤ v3 ∧ v3 ≤ v4)
    (heq : (u1 ::ₘ u2 ::ₘ u3 ::ₘ u4 ::ₘ 0 : Multiset ℕ) = v1 ::ₘ v2 ::ₘ v3 ::ₘ v4 ::ₘ 0) :
    (u1, u2, u3, u4) = (v1, v2, v3, v4) := by
  have h4 : u4 = v4 := by
    have h1 : u4 ∈ (v1 ::ₘ v2 ::ₘ v3 ::ₘ v4 ::ₘ 0 : Multiset ℕ) := heq ▸ by simp
    have h2 : v4 ∈ (u1 ::ₘ u2 ::ₘ u3 ::ₘ u4 ::ₘ 0 : Multiset ℕ) := heq.symm ▸ by simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
    omega
  subst h4
  have hrot4 : ∀ a b c d : ℕ, (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ) = d ::ₘ a ::ₘ b ::ₘ c ::ₘ 0 := by
    intro a b c d
    rw [Multiset.cons_swap c d, Multiset.cons_swap b d, Multiset.cons_swap a d]
  rw [hrot4 u1 u2 u3 u4, hrot4 v1 v2 v3 u4] at heq
  have heq3 : (u1 ::ₘ u2 ::ₘ u3 ::ₘ 0 : Multiset ℕ) = v1 ::ₘ v2 ::ₘ v3 ::ₘ 0 :=
    (Multiset.cons_inj_right u4).mp heq
  have h3 : u3 = v3 := by
    have h1 : u3 ∈ (v1 ::ₘ v2 ::ₘ v3 ::ₘ 0 : Multiset ℕ) := heq3 ▸ by simp
    have h2 : v3 ∈ (u1 ::ₘ u2 ::ₘ u3 ::ₘ 0 : Multiset ℕ) := heq3.symm ▸ by simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
    omega
  subst h3
  have hrot3 : ∀ a b c : ℕ, (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = c ::ₘ a ::ₘ b ::ₘ 0 := by
    intro a b c
    rw [Multiset.cons_swap b c, Multiset.cons_swap a c]
  rw [hrot3 u1 u2 u3, hrot3 v1 v2 u3] at heq3
  have heq2 : (u1 ::ₘ u2 ::ₘ 0 : Multiset ℕ) = v1 ::ₘ v2 ::ₘ 0 :=
    (Multiset.cons_inj_right u3).mp heq3
  have h2 : u2 = v2 := by
    have h1 : u2 ∈ (v1 ::ₘ v2 ::ₘ 0 : Multiset ℕ) := heq2 ▸ by simp
    have h2' : v2 ∈ (u1 ::ₘ u2 ::ₘ 0 : Multiset ℕ) := heq2.symm ▸ by simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2'
    omega
  subst h2
  rw [Multiset.cons_swap u1 u2, Multiset.cons_swap v1 u2] at heq2
  have heq1 : (u1 ::ₘ 0 : Multiset ℕ) = v1 ::ₘ 0 := (Multiset.cons_inj_right u2).mp heq2
  have h1 : u1 = v1 := by simpa using heq1
  subst h1; rfl

/-! ### Generic Closure Lemmas for Odd `n`, Even `n`, and `n = 24` -/

def checkOddLen3List (n : ℕ) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  L.all (fun (a, b, c) =>
    a % 2 == 1 && b % 2 == 1 && c % 2 == 1 &&
    a + b + c == n && decide (n - 2 < a * b * c) && (a * b * c != 9 * (n - 6))) &&
  decide (L.map (fun (a, b, c) => a * b * c)).Nodup &&
  decide (getD n - getD (n - 2) + getOcompGe2 (n - 2) ≤
    1 + getForbS10 n + (getD (n - 7) - getD (n - 8)) + (getD (n - 6) - getD (n - 7)) + L.length)

lemma close_odd_via_len3 (n : ℕ) (hn1 : 21 ≤ n) (hn2 : n ≤ 39) (L : List (ℕ × ℕ × ℕ))
    (hchk : checkOddLen3List n L = true) :
    distinctCount 3 n ≤ oddCount 3 n := by
  unfold checkOddLen3List at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨hall, hnd⟩, hineq⟩
  let mkP : ℕ × ℕ × ℕ → Nat.Partition n := fun t =>
    if h : t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 ∧ t.1 + t.2.1 + t.2.2 = n then
      ⟨t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0,
        by intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
           rcases hx with rfl | rfl | rfl <;> omega,
        by simp; omega⟩
    else ⟨Multiset.replicate n 1, by intro x hx; rw [Multiset.mem_replicate] at hx; omega, by simp⟩
  let E : Finset (Nat.Partition n) := (L.map mkP).toFinset
  have hmkP_ok : ∀ t ∈ L,
      (mkP t).parts = t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0 ∧
      (mkP t) ∈ Nat.Partition.odds n ∧
      3 ≤ (mkP t).parts.card ∧
      pre 3 (mkP t) = (t.1 * t.2.1 * t.2.2) ::ₘ 0 ∧
      pre 3 (mkP t) ∉ (((S1Set n).image (pre 3)) ∪ ((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3))) := by
    intro t ht
    have hcond := hall t ht
    rcases hcond with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hsum⟩, hgt⟩, hne9⟩
    have hif : t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 ∧ t.1 + t.2.1 + t.2.2 = n :=
      ⟨ha, hb, hc, hsum⟩
    have hparts : (mkP t).parts = t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0 := by simp [mkP, hif]
    refine ⟨hparts, ?_, ?_, ?_, ?_⟩
    · rw [mem_odds_iff, hparts]; intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.odd_iff.mpr ha
      · exact Nat.odd_iff.mpr hb
      · exact Nat.odd_iff.mpr hc
    · rw [hparts]; simp
    · unfold pre; rw [hparts]
      have hc3 : (t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0 : Multiset ℕ).card = 3 := by simp
      have hs : (t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0 : Multiset ℕ).powersetCard 3 =
          (t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0) ::ₘ 0 := by
        simpa [hc3] using Multiset.powersetCard_self (t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0 : Multiset ℕ)
      rw [hs]; simp [mul_assoc]
    · exact len3_disjoint_S123 (by omega) hparts hgt hne9
  have hcard : #(E.image (pre 3)) = L.length := by
    have himg : E.image (pre 3) = (L.map (fun t => ((t.1 * t.2.1 * t.2.2) ::ₘ 0 : Multiset ℕ))).toFinset := by
      ext m
      simp only [E, Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, (hmkP_ok t ht).2.2.2.1.symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨mkP t, ⟨t, ht, rfl⟩, (hmkP_ok t ht).2.2.2.1⟩
    rw [himg, List.toFinset_card_of_nodup, List.length_map]
    have hmap : L.map (fun t => ((t.1 * t.2.1 * t.2.2) ::ₘ 0 : Multiset ℕ)) =
        (L.map (fun t => t.1 * t.2.1 * t.2.2)).map (fun x => (x ::ₘ 0 : Multiset ℕ)) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact hnd.map (fun x y h => by simpa using h)
  have h1 := distinctCount_three_le_sub_FORB_S10 (by omega : 3 ≤ n)
  have h2 := oddCount_three_ge_S123_extra (by omega : 10 ≤ n) E
    (fun p hp => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact (hmkP_ok t ht).2.1)
    (fun p hp => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact (hmkP_ok t ht).2.2.1)
    (by
      rw [Finset.disjoint_left]; intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact (hmkP_ok t ht).2.2.2.2)
  rw [hcard] at h2
  have hO3_7 : O3 (n - 7) = D (n - 7) - D (n - 8) := by
    have := O3_eq_D_sub (n := n - 7) (by omega)
    have hsub : n - 7 - 1 = n - 8 := by omega
    rw [hsub] at this; exact this
  have hO3_6 : O3 (n - 6) = D (n - 6) - D (n - 7) := by
    have := O3_eq_D_sub (n := n - 6) (by omega)
    have hsub : n - 6 - 1 = n - 7 := by omega
    rw [hsub] at this; exact this
  have hcomp := OcompGe2_le_get (m := n - 2) (by omega) (by omega)
  rw [getD_eq_D n (by omega), getD_eq_D (n - 2) (by omega),
      getD_eq_D (n - 7) (by omega), getD_eq_D (n - 8) (by omega),
      getD_eq_D (n - 6) (by omega), getForbS10_eq_FORB_S10 (by omega)] at hineq
  omega

def checkEvenLen4List (n : ℕ) (extra : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  L.all (fun (a, b, c, d) =>
    a % 2 == 1 && b % 2 == 1 && c % 2 == 1 && d % 2 == 1 &&
    decide (a < b) && decide (b ≤ c) && decide (c ≤ d) &&
    a + b + c + d == n &&
    (a * b * c != 9) && (a * b * d != 9) && (a * c * d != 9) && (b * c * d != 9)) &&
  decide (L.map (fun (a, b, c, d) => (a * b * c, a * b * d, a * c * d, b * c * d))).Nodup &&
  decide (getD n - getD (n - 2) + getOcompGe2 (n - 2) ≤
    1 + getForbS10 n + (getD (n - 7) - getD (n - 8)) + (getD (n - 6) - getD (n - 7)) + L.length + extra)

lemma build_len4_witnesses (n : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
    (hall : ∀ t ∈ L,
      t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1 ∧
      t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n ∧
      t.1 * t.2.1 * t.2.2.1 ≠ 9 ∧ t.1 * t.2.1 * t.2.2.2 ≠ 9 ∧
      t.1 * t.2.2.1 * t.2.2.2 ≠ 9 ∧ t.2.1 * t.2.2.1 * t.2.2.2 ≠ 9)
    (hnd : (L.map (fun (a, b, c, d) => (a * b * c, a * b * d, a * c * d, b * c * d))).Nodup) :
    ∃ E : Finset (Nat.Partition n),
      (∀ p ∈ E, p ∈ Nat.Partition.odds n) ∧
      (∀ p ∈ E, p.parts.card = 4) ∧
      Disjoint (E.image (pre 3))
        (((S1Set n).image (pre 3)) ∪ ((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3))) ∧
      #(E.image (pre 3)) = L.length := by
  let mkP : ℕ × ℕ × ℕ × ℕ → Nat.Partition n := fun t =>
    if h : t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1 ∧
        t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n then
      ⟨t.1 ::ₘ t.2.1 ::ₘ t.2.2.1 ::ₘ t.2.2.2 ::ₘ 0,
        by intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
           rcases hx with rfl | rfl | rfl | rfl <;> omega,
        by simp; omega⟩
    else ⟨Multiset.replicate n 1, by intro x hx; rw [Multiset.mem_replicate] at hx; omega, by simp⟩
  let E : Finset (Nat.Partition n) := (L.map mkP).toFinset
  have hmkP_ok : ∀ t ∈ L,
      (mkP t).parts = t.1 ::ₘ t.2.1 ::ₘ t.2.2.1 ::ₘ t.2.2.2 ::ₘ 0 ∧
      (mkP t) ∈ Nat.Partition.odds n ∧
      (mkP t).parts.card = 4 ∧
      pre 3 (mkP t) = (t.1 * t.2.1 * t.2.2.1) ::ₘ (t.1 * t.2.1 * t.2.2.2) ::ₘ
        (t.1 * t.2.2.1 * t.2.2.2) ::ₘ (t.2.1 * t.2.2.1 * t.2.2.2) ::ₘ 0 ∧
      pre 3 (mkP t) ∉ (((S1Set n).image (pre 3)) ∪ ((S2Set n).image (pre 3)) ∪ ((S3Set n).image (pre 3))) := by
    intro t ht
    obtain ⟨ha, hb, hc, hd, hab, hbc, hcd, hsum, h9a, h9b, h9c, h9d⟩ := hall t ht
    have hif : t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1 ∧
        t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n := ⟨ha, hb, hc, hd, hsum⟩
    have hparts : (mkP t).parts = t.1 ::ₘ t.2.1 ::ₘ t.2.2.1 ::ₘ t.2.2.2 ::ₘ 0 := by simp [mkP, hif]
    have hpre : pre 3 (mkP t) = (t.1 * t.2.1 * t.2.2.1) ::ₘ (t.1 * t.2.1 * t.2.2.2) ::ₘ
        (t.1 * t.2.2.1 * t.2.2.2) ::ₘ (t.2.1 * t.2.2.1 * t.2.2.2) ::ₘ 0 :=
      pre3_of_four hparts
    refine ⟨hparts, ?_, ?_, hpre, ?_⟩
    · rw [mem_odds_iff, hparts]; intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.odd_iff.mpr ha
      · exact Nat.odd_iff.mpr hb
      · exact Nat.odd_iff.mpr hc
      · exact Nat.odd_iff.mpr hd
    · rw [hparts]; simp
    · exact len4_disjoint_S123 hparts (by omega) hab hbc hcd ⟨h9a, h9b, h9c, h9d⟩
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp); exact (hmkP_ok t ht).2.1
  · intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp); exact (hmkP_ok t ht).2.2.1
  · rw [Finset.disjoint_left]; intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hmkP_ok t ht).2.2.2.2
  · let mkM : ℕ × ℕ × ℕ × ℕ → Multiset ℕ := fun t =>
      (t.1 * t.2.1 * t.2.2.1) ::ₘ (t.1 * t.2.1 * t.2.2.2) ::ₘ
        (t.1 * t.2.2.1 * t.2.2.2) ::ₘ (t.2.1 * t.2.2.1 * t.2.2.2) ::ₘ 0
    have himg : E.image (pre 3) = (L.map mkM).toFinset := by
      ext m
      simp only [E, Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (hmkP_ok t ht).2.2.2.1.symm⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨mkP t, ⟨t, ht, rfl⟩, (hmkP_ok t ht).2.2.2.1⟩
    rw [himg, List.toFinset_card_of_nodup, List.length_map]
    -- Show `(L.map mkM).Nodup` from `hnd` using `sorted4_eq_of_multiset_eq`!
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi_lt : i.val < L.length := by simpa using i.isLt
    have hj_lt : j.val < L.length := by simpa using j.isLt
    have hiL : L[i.val]'hi_lt ∈ L := List.getElem_mem hi_lt
    have hjL : L[j.val]'hj_lt ∈ L := List.getElem_mem hj_lt
    have hsi := hall (L[i.val]'hi_lt) hiL
    have hsj := hall (L[j.val]'hj_lt) hjL
    have hmeq : mkM (L[i.val]'hi_lt) = mkM (L[j.val]'hj_lt) := by simpa using hij
    have hsorted : ∀ {a b c d : ℕ}, a < b → b ≤ c → c ≤ d →
        a * b * c ≤ a * b * d ∧ a * b * d ≤ a * c * d ∧ a * c * d ≤ b * c * d := by
      intro a b c d hab hbc hcd
      refine ⟨Nat.mul_le_mul_left _ hcd, ?_, ?_⟩
      · calc a * b * d = a * d * b := by ring
          _ ≤ a * d * c := Nat.mul_le_mul_left _ hbc
          _ = a * c * d := by ring
      · calc a * c * d = a * (c * d) := by ring
          _ ≤ b * (c * d) := Nat.mul_le_mul_right _ (le_of_lt hab)
          _ = b * c * d := by ring
    have hteq := sorted4_eq_of_multiset_eq
      (hsorted hsi.2.2.2.2.1 hsi.2.2.2.2.2.1 hsi.2.2.2.2.2.2.1)
      (hsorted hsj.2.2.2.2.1 hsj.2.2.2.2.2.1 hsj.2.2.2.2.2.2.1) hmeq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have heq_map : (L.map (fun (a, b, c, d) => (a * b * c, a * b * d, a * c * d, b * c * d)))[i.val]'(by simpa using i.isLt) =
        (L.map (fun (a, b, c, d) => (a * b * c, a * b * d, a * c * d, b * c * d)))[j.val]'(by simpa using j.isLt) := by
      simpa using hteq
    have hij_fin := hinj (a₁ := ⟨i.val, by simpa using i.isLt⟩) (a₂ := ⟨j.val, by simpa using j.isLt⟩) heq_map
    exact Fin.ext (Fin.mk.inj hij_fin)

lemma close_even_via_len4 (n : ℕ) (hn1 : 21 ≤ n) (hn2 : n ≤ 39) (L : List (ℕ × ℕ × ℕ × ℕ))
    (hchk : checkEvenLen4List n 0 L = true) :
    distinctCount 3 n ≤ oddCount 3 n := by
  unfold checkEvenLen4List at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    add_zero] at hchk
  rcases hchk with ⟨⟨hall, hnd⟩, hineq⟩
  have hall' : ∀ t ∈ L,
      t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1 ∧
      t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n ∧
      t.1 * t.2.1 * t.2.2.1 ≠ 9 ∧ t.1 * t.2.1 * t.2.2.2 ≠ 9 ∧
      t.1 * t.2.2.1 * t.2.2.2 ≠ 9 ∧ t.2.1 * t.2.2.1 * t.2.2.2 ≠ 9 := by
    intro t ht
    rcases hall t ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨E, hE_odd, hE_len, hE_disj, hE_card⟩ := build_len4_witnesses n L hall' hnd
  have h1 := distinctCount_three_le_sub_FORB_S10 (by omega : 3 ≤ n)
  have h2 := oddCount_three_ge_S123_extra (by omega : 10 ≤ n) E hE_odd
    (fun p hp => by have := hE_len p hp; omega) hE_disj
  rw [hE_card] at h2
  have hO3_7 : O3 (n - 7) = D (n - 7) - D (n - 8) := by
    have := O3_eq_D_sub (n := n - 7) (by omega)
    have hsub : n - 7 - 1 = n - 8 := by omega
    rw [hsub] at this; exact this
  have hO3_6 : O3 (n - 6) = D (n - 6) - D (n - 7) := by
    have := O3_eq_D_sub (n := n - 6) (by omega)
    have hsub : n - 6 - 1 = n - 7 := by omega
    rw [hsub] at this; exact this
  have hcomp := OcompGe2_le_get (m := n - 2) (by omega) (by omega)
  rw [getD_eq_D n (by omega), getD_eq_D (n - 2) (by omega),
      getD_eq_D (n - 7) (by omega), getD_eq_D (n - 8) (by omega),
      getD_eq_D (n - 6) (by omega), getForbS10_eq_FORB_S10 (by omega)] at hineq
  omega

/-- Special length-6 witness `{1, 3, 5, 5, 5, 5}` for `n = 24`. -/
def p24_len6 : Nat.Partition 24 :=
  ⟨1 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0,
    by intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
       rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega,
    by decide⟩

lemma p24_len6_min_ge_15 : ∀ x ∈ pre 3 p24_len6, 15 ≤ x := by
  intro x hx
  unfold pre at hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  rw [Multiset.mem_powersetCard] at ht
  obtain ⟨a, b, c, rfl⟩ := multiset_card_eq_three ht.2
  have hle : a ::ₘ b ::ₘ c ::ₘ 0 ≤ p24_len6.parts := ht.1
  have hmem : ∀ y ∈ (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ), y = 1 ∨ y = 3 ∨ y = 5 := fun y hy => by
    have := Multiset.mem_of_le hle hy
    simpa [p24_len6] using this
  have hc1 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).count 1 ≤ 1 := by
    have := Multiset.count_le_of_le 1 hle
    have h1 : p24_len6.parts.count 1 = 1 := by decide
    omega
  have hc3 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).count 3 ≤ 1 := by
    have := Multiset.count_le_of_le 3 hle
    have h3 : p24_len6.parts.count 3 = 1 := by decide
    omega
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hc := hmem c (by simp)
  simp only [Multiset.prod_cons, Multiset.prod_zero, mul_one]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  all_goals first | omega | exact absurd hc1 (by decide) | exact absurd hc3 (by decide)

lemma p24_len6_disjoint_S123 :
    pre 3 p24_len6 ∉ (((S1Set 24).image (pre 3)) ∪ ((S2Set 24).image (pre 3)) ∪ ((S3Set 24).image (pre 3))) := by
  have hcard20 : (pre 3 p24_len6).card = 20 := by
    unfold pre; rw [Multiset.card_map, Multiset.card_powersetCard]
    have h6 : p24_len6.parts.card = 6 := by decide
    rw [h6]; decide
  have h15_in : 15 ∈ pre 3 p24_len6 := by
    unfold pre
    refine Multiset.mem_map.mpr ⟨1 ::ₘ 3 ::ₘ 5 ::ₘ 0, Multiset.mem_powersetCard.mpr ⟨?_, by simp⟩, by decide⟩
    rw [Multiset.le_iff_count]; intro x
    by_cases h1 : x = 1
    · subst h1; decide
    by_cases h3 : x = 3
    · subst h3; decide
    by_cases h5 : x = 5
    · subst h5; decide
    simp [h1, h3, h5]
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `q ∈ S1Set 24`: `q = {1, 1, x1, x2, x3, x4}`, each `xi ∈ pre 3 q` so `xi ≥ 15`, sum ≥ 62 > 24!
    intro q hq heq
    have hq6 : q.parts.card = 6 := card_eq_six_of_choose_three_eq_twenty (by
      have hc := congr_arg Multiset.card heq
      rw [hcard20] at hc; unfold pre at hc
      simpa [Multiset.card_powersetCard] using hc)
    have hle : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases h1 : x = 1
      · subst h1; simpa using (Finset.mem_filter.mp hq).2
      · simp [h1]
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have hu4 : u.card = 4 := by
      have hc := congr_arg Multiset.card hu; simp [hq6] at hc; omega
    have hu15 : ∀ x ∈ u, 15 ≤ x := fun x hx => by
      have h11x : (1 ::ₘ 1 ::ₘ x ::ₘ 0 : Multiset ℕ) ≤ q.parts := by
        rw [hu]
        have hcons : (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) + u = 1 ::ₘ 1 ::ₘ u := by
          simp only [Multiset.cons_add, zero_add]
        rw [hcons]
        exact Multiset.cons_le_cons 1 (Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr hx))
      have hx_pre : x ∈ pre 3 q := by
        unfold pre
        exact Multiset.mem_map.mpr ⟨1 ::ₘ 1 ::ₘ x ::ₘ 0, Multiset.mem_powersetCard.mpr ⟨h11x, by simp⟩, by simp⟩
      rw [heq] at hx_pre
      exact p24_len6_min_ge_15 x hx_pre
    have husum : 60 ≤ u.sum := by
      have hle_sum : ∀ s : Multiset ℕ, (∀ x ∈ s, 15 ≤ x) → (s.map (fun _ => 15)).sum ≤ s.sum := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
          exact Nat.add_le_add (hs a (Multiset.mem_cons_self _ _))
            (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      have h1 := hle_sum u hu15
      have hmap : (u.map (fun _ => 15)).sum = u.card * 15 := by
        rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
      rw [hmap, hu4] at h1; omega
    have hqsum := congr_arg Multiset.sum hu
    rw [q.parts_sum, Multiset.sum_add] at hqsum; simp at hqsum; omega
  · -- `q ∈ S2Set 24`: `9 ∈ pre 3 q` contradicts `p24_len6_min_ge_15`!
    intro q hq heq
    have h9 := (S2_pre3_props hq).1
    rw [heq] at h9
    have := p24_len6_min_ge_15 9 h9
    omega
  · -- `q ∈ S3Set 24`: `15 ∈ pre 3 p24_len6 = pre 3 q` contradicts `27 ≤ x`!
    intro q hq heq
    rw [← heq] at h15_in
    have := (S3_pre3_props hq 15 h15_in).1
    omega

lemma close_n24_via_len4_plus_len6 (L : List (ℕ × ℕ × ℕ × ℕ))
    (hchk : checkEvenLen4List 24 1 L = true) :
    distinctCount 3 24 ≤ oddCount 3 24 := by
  unfold checkEvenLen4List at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨hall, hnd⟩, hineq⟩
  have hall' : ∀ t ∈ L,
      t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2.1 % 2 = 1 ∧ t.2.2.2 % 2 = 1 ∧
      t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = 24 ∧
      t.1 * t.2.1 * t.2.2.1 ≠ 9 ∧ t.1 * t.2.1 * t.2.2.2 ≠ 9 ∧
      t.1 * t.2.2.1 * t.2.2.2 ≠ 9 ∧ t.2.1 * t.2.2.1 * t.2.2.2 ≠ 9 := by
    intro t ht
    rcases hall t ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨E, hE_odd, hE_len, hE_disj, hE_card⟩ := build_len4_witnesses 24 L hall' hnd
  let E' : Finset (Nat.Partition 24) := insert p24_len6 E
  have hp24_not_img : pre 3 p24_len6 ∉ E.image (pre 3) := by
    intro hm
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hm
    have hc := congr_arg Multiset.card heq
    unfold pre at hc
    rw [Multiset.card_map, Multiset.card_map, Multiset.card_powersetCard, Multiset.card_powersetCard,
      hE_len p hp] at hc
    have h6 : p24_len6.parts.card = 6 := by decide
    rw [h6] at hc
    exact absurd hc (by decide)
  have hE'_card : #(E'.image (pre 3)) = L.length + 1 := by
    dsimp only [E']
    rw [Finset.image_insert, Finset.card_insert_of_notMem hp24_not_img, hE_card]
  have hp24_odd : p24_len6 ∈ Nat.Partition.odds 24 := by
    rw [mem_odds_iff]; intro x hx
    simp only [p24_len6, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 := distinctCount_three_le_sub_FORB_S10 (by omega : 3 ≤ 24)
  have h2 := oddCount_three_ge_S123_extra (by omega : 10 ≤ 24) E'
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hp24_odd
      · exact hE_odd p hp')
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · decide
      · have := hE_len p hp'; omega)
    (by
      rw [Finset.disjoint_left]; intro m hm
      dsimp only [E'] at hm
      rw [Finset.image_insert] at hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact p24_len6_disjoint_S123
      · exact Finset.disjoint_left.mp hE_disj hm')
  rw [hE'_card] at h2
  have hO3_7 : O3 (24 - 7) = D (24 - 7) - D (24 - 8) := by
    have h := O3_eq_D_sub (n := 24 - 7) (by omega)
    have hsub : D (24 - 7 - 1) = D (24 - 8) := congr_arg D (by omega)
    rw [hsub] at h; exact h
  have hO3_6 : O3 (24 - 6) = D (24 - 6) - D (24 - 7) := by
    have h := O3_eq_D_sub (n := 24 - 6) (by omega)
    have hsub : D (24 - 6 - 1) = D (24 - 7) := congr_arg D (by omega)
    rw [hsub] at h; exact h
  have hcomp := OcompGe2_le_get (m := 24 - 2) (by omega) (by omega)
  have hD24 := getD_eq_D 24 (by omega)
  have hD22 := getD_eq_D (24 - 2) (by omega)
  have hD17 := getD_eq_D (24 - 7) (by omega)
  have hD16 := getD_eq_D (24 - 8) (by omega)
  have hD18 := getD_eq_D (24 - 6) (by omega)
  have hF24 := getForbS10_eq_FORB_S10 (n := 24) (by omega)
  omega

/-! ### Explicit Certified Cases `n = 21..39` -/

private theorem case_21 : distinctCount 3 21 ≤ oddCount 3 21 :=
  close_odd_via_len3 21 (by omega) (by omega) [(1, 3, 17), (1, 5, 15), (1, 7, 13), (1, 9, 11), (3, 5, 13), (3, 7, 11), (3, 9, 9), (5, 5, 11)] (by decide)

private theorem case_22 : distinctCount 3 22 ≤ oddCount 3 22 :=
  close_even_via_len4 22 (by omega) (by omega) [(1, 3, 5, 13), (1, 3, 7, 11), (1, 3, 9, 9), (1, 5, 5, 11), (1, 5, 7, 9), (1, 7, 7, 7), (3, 5, 5, 9), (3, 5, 7, 7)] (by decide)

private theorem case_23 : distinctCount 3 23 ≤ oddCount 3 23 :=
  close_odd_via_len3 23 (by omega) (by omega) [(1, 3, 19), (1, 5, 17), (1, 7, 15), (1, 9, 13), (1, 11, 11), (3, 5, 15), (3, 7, 13), (3, 9, 11), (5, 5, 13), (5, 7, 11), (5, 9, 9), (7, 7, 9)] (by decide)

private theorem case_24 : distinctCount 3 24 ≤ oddCount 3 24 :=
  close_n24_via_len4_plus_len6 [(1, 3, 5, 15), (1, 3, 7, 13), (1, 3, 9, 11), (1, 5, 5, 13), (1, 5, 7, 11), (1, 5, 9, 9), (1, 7, 7, 9), (3, 5, 5, 11), (3, 5, 7, 9), (3, 7, 7, 7)] (by decide)

private theorem case_25 : distinctCount 3 25 ≤ oddCount 3 25 :=
  close_odd_via_len3 25 (by omega) (by omega) [(1, 3, 21), (1, 5, 19), (1, 7, 17), (1, 9, 15), (1, 11, 13), (3, 5, 17), (3, 7, 15), (3, 9, 13), (3, 11, 11)] (by decide)

private theorem case_26 : distinctCount 3 26 ≤ oddCount 3 26 :=
  close_even_via_len4 26 (by omega) (by omega) [(1, 3, 5, 17), (1, 3, 7, 15), (1, 3, 9, 13), (1, 3, 11, 11), (1, 5, 5, 15), (1, 5, 7, 13), (1, 5, 9, 11), (1, 7, 7, 11), (1, 7, 9, 9), (3, 5, 5, 13), (3, 5, 7, 11), (3, 5, 9, 9), (3, 7, 7, 9)] (by decide)

private theorem case_27 : distinctCount 3 27 ≤ oddCount 3 27 :=
  close_odd_via_len3 27 (by omega) (by omega) [(1, 3, 23), (1, 5, 21), (1, 7, 19), (1, 9, 17), (1, 11, 15), (1, 13, 13), (3, 5, 19), (3, 7, 17), (3, 9, 15), (3, 11, 13), (5, 5, 17), (5, 7, 15)] (by decide)

private theorem case_28 : distinctCount 3 28 ≤ oddCount 3 28 :=
  close_even_via_len4 28 (by omega) (by omega) [(1, 3, 5, 19), (1, 3, 7, 17), (1, 3, 9, 15), (1, 3, 11, 13), (1, 5, 5, 17), (1, 5, 7, 15), (1, 5, 9, 13), (1, 5, 11, 11), (1, 7, 7, 13), (1, 7, 9, 11), (1, 9, 9, 9), (3, 5, 5, 15)] (by decide)

private theorem case_29 : distinctCount 3 29 ≤ oddCount 3 29 :=
  close_odd_via_len3 29 (by omega) (by omega) [(1, 3, 25), (1, 5, 23), (1, 7, 21), (1, 9, 19), (1, 11, 17), (1, 13, 15), (3, 5, 21), (3, 7, 19), (3, 9, 17), (3, 11, 15), (3, 13, 13), (5, 5, 19), (5, 7, 17), (5, 9, 15)] (by decide)

private theorem case_30 : distinctCount 3 30 ≤ oddCount 3 30 :=
  close_even_via_len4 30 (by omega) (by omega) [(1, 3, 5, 21), (1, 3, 7, 19), (1, 3, 9, 17), (1, 3, 11, 15), (1, 3, 13, 13), (1, 5, 5, 19), (1, 5, 7, 17), (1, 5, 9, 15), (1, 5, 11, 13), (1, 7, 7, 15), (1, 7, 9, 13), (1, 7, 11, 11), (1, 9, 9, 11), (3, 5, 5, 17), (3, 5, 7, 15)] (by decide)

private theorem case_31 : distinctCount 3 31 ≤ oddCount 3 31 :=
  close_odd_via_len3 31 (by omega) (by omega) [(1, 3, 27), (1, 5, 25), (1, 7, 23), (1, 9, 21), (1, 11, 19), (1, 13, 17), (3, 5, 23), (3, 7, 21), (3, 9, 19), (3, 11, 17), (3, 13, 15), (5, 5, 21)] (by decide)

private theorem case_32 : distinctCount 3 32 ≤ oddCount 3 32 :=
  close_even_via_len4 32 (by omega) (by omega) [(1, 3, 5, 23), (1, 3, 7, 21), (1, 3, 9, 19), (1, 3, 11, 17), (1, 3, 13, 15), (1, 5, 5, 21), (1, 5, 7, 19), (1, 5, 9, 17), (1, 5, 11, 15), (1, 5, 13, 13), (1, 7, 7, 17), (1, 7, 9, 15), (1, 7, 11, 13), (1, 9, 9, 13), (1, 9, 11, 11)] (by decide)

private theorem case_33 : distinctCount 3 33 ≤ oddCount 3 33 :=
  close_odd_via_len3 33 (by omega) (by omega) [(1, 3, 29), (1, 5, 27), (1, 7, 25), (1, 9, 23), (1, 11, 21), (1, 13, 19), (1, 15, 17), (3, 5, 25), (3, 7, 23), (3, 9, 21), (3, 11, 19)] (by decide)

private theorem case_34 : distinctCount 3 34 ≤ oddCount 3 34 :=
  close_even_via_len4 34 (by omega) (by omega) [(1, 3, 5, 25), (1, 3, 7, 23), (1, 3, 9, 21), (1, 3, 11, 19), (1, 3, 13, 17), (1, 3, 15, 15), (1, 5, 5, 23), (1, 5, 7, 21), (1, 5, 9, 19), (1, 5, 11, 17), (1, 5, 13, 15), (1, 7, 7, 19), (1, 7, 9, 17)] (by decide)

private theorem case_35 : distinctCount 3 35 ≤ oddCount 3 35 :=
  close_odd_via_len3 35 (by omega) (by omega) [(1, 3, 31), (1, 5, 29), (1, 7, 27), (1, 9, 25), (1, 11, 23), (1, 13, 21), (1, 15, 19), (1, 17, 17), (3, 5, 27), (3, 7, 25), (3, 9, 23)] (by decide)

private theorem case_36 : distinctCount 3 36 ≤ oddCount 3 36 :=
  close_even_via_len4 36 (by omega) (by omega) [(1, 3, 5, 27), (1, 3, 7, 25), (1, 3, 9, 23), (1, 3, 11, 21), (1, 3, 13, 19), (1, 3, 15, 17), (1, 5, 5, 25), (1, 5, 7, 23), (1, 5, 9, 21)] (by decide)

private theorem case_37 : distinctCount 3 37 ≤ oddCount 3 37 :=
  close_odd_via_len3 37 (by omega) (by omega) [(1, 3, 33), (1, 5, 31), (1, 7, 29), (1, 9, 27), (1, 11, 25), (1, 13, 23), (1, 15, 21)] (by decide)

private theorem case_38 : distinctCount 3 38 ≤ oddCount 3 38 :=
  close_even_via_len4 38 (by omega) (by omega) [(1, 3, 5, 29), (1, 3, 7, 27), (1, 3, 9, 25), (1, 3, 11, 23), (1, 3, 13, 21), (1, 3, 15, 19), (1, 3, 17, 17)] (by decide)

private theorem case_39 : distinctCount 3 39 ≤ oddCount 3 39 :=
  close_odd_via_len3 39 (by omega) (by omega) [(1, 3, 35), (1, 5, 33), (1, 7, 31)] (by decide)

/-- **Closes the ENTIRE small range `21 ≤ n ≤ 39`!** -/
theorem distinctCount_le_oddCount_21_39 {n : ℕ} (hn1 : 21 ≤ n) (hn2 : n ≤ 39) :
    distinctCount 3 n ≤ oddCount 3 n := by
  interval_cases n
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39

end Arxiv.«2408.13346»
