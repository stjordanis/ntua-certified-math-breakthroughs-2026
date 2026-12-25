import PartitionsE3Core
import PartitionsE3Pentagonal
import PartitionsE3Tables

/-!
# Tail Proof (`m ≥ 1000` ⟹ `n ≥ 134`) for Ballantine–Beck–Merca Conjecture 1(ii)

Proves `∀ m ≥ 73, 12 * (U10 m - U10 (m - 1)) ≤ U10 m`, and via `pivot_reduction_ge_134`
closes **`∀ n ≥ 134, distinctCount 3 n ≤ oddCount 3 n`**!

Architecture (100% pure `ℕ`/`ℚ` exact arithmetic, zero floats, pure kernel reduction):
1. **Weighted `Φ₁` Merge Injection (`m ≥ 32`):**
   `13 * (U10 m - U10 (m - 1)) ≤ U10 m + ∑ r ∈ Icc 2 14, (15 - r) * |C_r(m)|`.
2. **4-Case `{7, 11}` Shift-12 Bound + 10-Line Hockey-Stick Induction:**
   `k!^2 * #(SubLe k B) ≤ B^k`, bounding `|C_r(m)|` for every `2 ≤ r ≤ 14`.
3. **Two-Exponential Bridge (`1000 ≤ m ≤ 2400`) via `euler_divisor_sum_D`:**
   - Exp #1 (`r1 = 1023/1000, B1 = 180`): `[1000, 1100]` (`M_cap = 1100`) and `[1100, 1450]` (`M_cap = 1450`).
   - Exp #2 (`r2 = 1016/1000, B2 = 220`): `[1450, 2400]` (pure homogeneous).
4. **Simplex `k = 33` Tail (`m ≥ 2400`):**
   25-line induction on `k` proving `m ^ 33 ≤ 33! * 67!! * D m`, closing ALL `m ≥ 2400`.
-/

namespace Arxiv.«2408.13346»

open Finset Nat

/-! ### Section 1: Hockey-Stick Identities & `SubLe k B` Counting Bound -/

lemma sum_range_choose_eq (k B : ℕ) :
    ∑ y ∈ Finset.range B, y.choose k = B.choose (k + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

lemma sum_range_add_choose_eq (k m : ℕ) :
    ∑ y ∈ Finset.range (m + 1), (y + k).choose k = (m + k + 1).choose (k + 1) := by
  induction m with
  | zero => simp [Nat.choose_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
    have h2 : m + 1 + k = m + k + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (m + k + 1) k, add_comm]

def SubLe (k B : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 B).powersetCard k).filter (fun S => S.sum id ≤ B)

lemma factorial_mul_card_SubLe_le (k : ℕ) :
    ∀ B : ℕ, k.factorial * #(SubLe k B) ≤ B.choose k := by
  induction k with
  | zero =>
    intro B
    have hsub : SubLe 0 B ⊆ {∅} := by
      intro S hS
      have h0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      rw [Finset.mem_singleton, Finset.card_eq_zero.mp h0]
    have hc := Finset.card_le_card hsub
    simp at hc ⊢; exact hc
  | succ k ih =>
    intro B
    have hstep : (k + 1) * #(SubLe (k + 1) B) ≤ ∑ x ∈ Finset.Icc 1 B, #(SubLe k (B - x)) := by
      have hcard : (k + 1) * #(SubLe (k + 1) B) = ∑ S ∈ SubLe (k + 1) B, #S := by
        symm
        calc ∑ S ∈ SubLe (k + 1) B, #S
            = ∑ _S ∈ SubLe (k + 1) B, (k + 1) :=
              Finset.sum_congr rfl fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          _ = (k + 1) * #(SubLe (k + 1) B) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hcard]
      have hdouble : ∑ S ∈ SubLe (k + 1) B, #S =
          ∑ x ∈ Finset.Icc 1 B, #((SubLe (k + 1) B).filter (fun S => x ∈ S)) := by
        have hS : ∀ S ∈ SubLe (k + 1) B, #S = ∑ x ∈ Finset.Icc 1 B, if x ∈ S then 1 else 0 := by
          intro S hS
          have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext x; simp only [Finset.mem_filter]
          exact ⟨fun hx => ⟨hsub hx, hx⟩, fun ⟨_, hx⟩ => hx⟩
        rw [Finset.sum_congr rfl hS, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_boole, Nat.cast_id]
      rw [hdouble]
      refine Finset.sum_le_sum fun x hx => ?_
      refine Finset.card_le_card_of_injOn (fun S => S.erase x) ?_ ?_
      · intro S hS
        simp only [Finset.mem_coe] at hS ⊢
        rcases Finset.mem_filter.mp hS with ⟨hSsub, hxS⟩
        rcases Finset.mem_filter.mp hSsub with ⟨hSpc, hSsum⟩
        rcases Finset.mem_powersetCard.mp hSpc with ⟨hSIcc, hScard⟩
        have hsum_er : (S.erase x).sum id + x = S.sum id := by
          have := Finset.add_sum_erase S id hxS; simp only [id_eq] at this ⊢; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, by omega⟩
        · intro y hy
          have hyS := Finset.mem_of_mem_erase hy
          have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (hSIcc hyS)).1
          have hyle : y ≤ (S.erase x).sum id :=
            Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
          exact Finset.mem_Icc.mpr ⟨hy1, by omega⟩
        · rw [Finset.card_erase_of_mem hxS, hScard]; omega
      · intro S1 hS1 S2 hS2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hS1 hS2
        dsimp only at heq
        rw [← Finset.insert_erase hS1.2, ← Finset.insert_erase hS2.2, heq]
    calc (k + 1).factorial * #(SubLe (k + 1) B)
        = k.factorial * ((k + 1) * #(SubLe (k + 1) B)) := by rw [Nat.factorial_succ]; ring
      _ ≤ k.factorial * ∑ x ∈ Finset.Icc 1 B, #(SubLe k (B - x)) := Nat.mul_le_mul_left _ hstep
      _ = ∑ x ∈ Finset.Icc 1 B, k.factorial * #(SubLe k (B - x)) := Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ Finset.Icc 1 B, (B - x).choose k := Finset.sum_le_sum fun x _ => ih (B - x)
      _ = ∑ y ∈ Finset.range B, y.choose k := by
          refine Finset.sum_bij (fun x _ => B - x) ?_ ?_ ?_ ?_
          · intro x hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
          · intro x1 h1 x2 h2 heq
            rcases Finset.mem_Icc.mp h1 with ⟨_, _⟩
            rcases Finset.mem_Icc.mp h2 with ⟨_, _⟩; omega
          · intro y hy; rw [Finset.mem_range] at hy
            exact ⟨B - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
      _ = B.choose (k + 1) := sum_range_choose_eq k B

lemma factorial_sq_mul_card_SubLe_le (k B : ℕ) :
    k.factorial * k.factorial * #(SubLe k B) ≤ B ^ k := by
  calc k.factorial * k.factorial * #(SubLe k B)
      = k.factorial * (k.factorial * #(SubLe k B)) := by ring
    _ ≤ k.factorial * B.choose k := Nat.mul_le_mul_left _ (factorial_mul_card_SubLe_le k B)
    _ = B.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose B k).symm
    _ ≤ B ^ k := Nat.descFactorial_le_pow B k

/-! ### Section 2: Weighted `Φ₁` Merge Injection on `U10Set m` (`m ≥ 32`) -/

def maxPartOf {m : ℕ} (p : Nat.Partition m) : ℕ :=
  if h : p.parts.toFinset.Nonempty then p.parts.toFinset.max' h else 0

lemma maxPartOf_spec {m : ℕ} (hm : 1 ≤ m) (p : Nat.Partition m) :
    maxPartOf p ∈ p.parts ∧ ∀ y ∈ p.parts, y ≤ maxPartOf p := by
  have hne : p.parts.toFinset.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := Multiset.toFinset_eq_empty.mp hemp
    have hs := p.parts_sum; rw [h0] at hs; simp at hs; omega
  simp only [maxPartOf, dif_pos hne]
  exact ⟨Multiset.mem_toFinset.mp (Finset.max'_mem _ hne),
    fun y hy => Finset.le_max' _ y (Multiset.mem_toFinset.mpr hy)⟩

lemma maxPartOf_ge_14_of_U10 {m : ℕ} (hm : 32 ≤ m) {p : Nat.Partition m} (hp : p ∈ U10Set m) :
    14 ≤ maxPartOf p := by
  have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hp).1
  have hno := (Finset.mem_filter.mp hp).2
  have ⟨_, hmax⟩ := maxPartOf_spec (by omega) p
  by_contra hlt
  push Not at hlt
  have hsub : p.parts.toFinset ⊆ ({7, 11, 13} : Finset ℕ) := by
    intro y hy
    have hyp := Multiset.mem_toFinset.mp hy
    have hypos := p.parts_pos hyp
    have hyle := hmax y hyp
    have hynot := hno y hyp
    simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or] at hynot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hval : p.parts.toFinset.val = p.parts := by
    ext z
    by_cases hz : z ∈ p.parts
    · rw [Multiset.count_eq_one_of_mem hnd hz,
        Multiset.count_eq_one_of_mem p.parts.toFinset.nodup (Multiset.mem_toFinset.mpr hz)]
    · rw [Multiset.count_eq_zero.mpr hz,
        Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hz)]
  have hsum_le : p.parts.sum ≤ 31 := by
    rw [← hval, ← fsum_eq_val_sum p.parts.toFinset]
    calc fsum p.parts.toFinset ≤ ({7, 11, 13} : Finset ℕ).sum id := Finset.sum_le_sum_of_subset hsub
      _ = 31 := by decide
  rw [p.parts_sum] at hsum_le; omega

/-- Partitions in `U10Set m` whose largest part `M` has `M - 1` also present. -/
def CSet (m : ℕ) : Finset (Nat.Partition m) :=
  (U10Set m).filter (fun p => maxPartOf p - 1 ∈ p.parts)

lemma U10_sub_le_card_CSet {m : ℕ} (hm : 32 ≤ m) :
    U10 m - U10 (m - 1) ≤ #(CSet m) := by
  have hsplit : U10 m = #(CSet m) + #((U10Set m).filter (fun p => maxPartOf p - 1 ∉ p.parts)) :=
    (Finset.card_filter_add_card_filter_not (s := U10Set m) (p := fun p => maxPartOf p - 1 ∈ p.parts)).symm
  let NonC := (U10Set m).filter (fun p => maxPartOf p - 1 ∉ p.parts)
  -- Inject `NonC` into `U10Set (m - 1)` by decrementing `maxPartOf p` by 1!
  let decMax : Nat.Partition m → Nat.Partition (m - 1) := fun p =>
    if h : p ∈ NonC then
      ⟨(maxPartOf p - 1) ::ₘ p.parts.erase (maxPartOf p),
        by
          have hU := (Finset.mem_filter.mp h).1
          have h14 := maxPartOf_ge_14_of_U10 hm hU
          intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'
          · omega
          · exact p.parts_pos (Multiset.mem_of_mem_erase hy'),
        by
          have hU := (Finset.mem_filter.mp h).1
          have h14 := maxPartOf_ge_14_of_U10 hm hU
          have hmem := (maxPartOf_spec (by omega) p).1
          rw [Multiset.sum_cons]
          have hs := congr_arg Multiset.sum (Multiset.cons_erase hmem)
          rw [Multiset.sum_cons, p.parts_sum] at hs; omega⟩
    else ⟨(m - 1) ::ₘ 0, by intro y hy; simp at hy; omega, by simp⟩
  have hNonC_le : #NonC ≤ U10 (m - 1) := by
    unfold U10
    refine Finset.card_le_card_of_injOn decMax ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      simp only [decMax, dif_pos hp]
      have hU := (Finset.mem_filter.mp hp).1
      have hnot := (Finset.mem_filter.mp hp).2
      have h14 := maxPartOf_ge_14_of_U10 hm hU
      have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hU).1
      have hno := (Finset.mem_filter.mp hU).2
      refine Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr ?_, ?_⟩
      · rw [Multiset.nodup_cons]
        exact ⟨fun hm' => hnot (Multiset.mem_of_mem_erase hm'), Multiset.Nodup.erase _ hnd⟩
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or]; omega
        · exact hno y (Multiset.mem_of_mem_erase hy')
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe] at hp1 hp2
      simp only [decMax, dif_pos hp1, dif_pos hp2] at heq
      have hparts : (maxPartOf p1 - 1) ::ₘ p1.parts.erase (maxPartOf p1) =
          (maxPartOf p2 - 1) ::ₘ p2.parts.erase (maxPartOf p2) :=
        congr_arg Nat.Partition.parts heq
      have hU1 := (Finset.mem_filter.mp hp1).1
      have hU2 := (Finset.mem_filter.mp hp2).1
      have h14_1 := maxPartOf_ge_14_of_U10 hm hU1
      have h14_2 := maxPartOf_ge_14_of_U10 hm hU2
      have ⟨hm1, hmax1⟩ := maxPartOf_spec (by omega) p1
      have ⟨hm2, hmax2⟩ := maxPartOf_spec (by omega) p2
      have hnd1 := mem_distincts_iff.mp (Finset.mem_filter.mp hU1).1
      have hnd2 := mem_distincts_iff.mp (Finset.mem_filter.mp hU2).1
      have hnot1 := (Finset.mem_filter.mp hp1).2
      have hnot2 := (Finset.mem_filter.mp hp2).2
      have hmax_le1 : ∀ y ∈ (maxPartOf p1 - 1) ::ₘ p1.parts.erase (maxPartOf p1), y ≤ maxPartOf p1 - 1 := by
        intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · have hyne : y ≠ maxPartOf p1 := fun h => by
            subst h
            have h0 : (p1.parts.erase (maxPartOf p1)).count (maxPartOf p1) = 0 := by
              rw [Multiset.count_erase_self]
              have := Multiset.nodup_iff_count_le_one.mp hnd1 (maxPartOf p1); omega
            exact (Multiset.count_pos.mpr hy').ne' h0
          have hyle := hmax1 y (Multiset.mem_of_mem_erase hy')
          omega
      have hmax_le2 : ∀ y ∈ (maxPartOf p2 - 1) ::ₘ p2.parts.erase (maxPartOf p2), y ≤ maxPartOf p2 - 1 := by
        intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · have hyne : y ≠ maxPartOf p2 := fun h => by
            subst h
            have h0 : (p2.parts.erase (maxPartOf p2)).count (maxPartOf p2) = 0 := by
              rw [Multiset.count_erase_self]
              have := Multiset.nodup_iff_count_le_one.mp hnd2 (maxPartOf p2); omega
            exact (Multiset.count_pos.mpr hy').ne' h0
          have hyle := hmax2 y (Multiset.mem_of_mem_erase hy')
          omega
      have hle12 : maxPartOf p1 - 1 ≤ maxPartOf p2 - 1 :=
        hmax_le2 (maxPartOf p1 - 1) (hparts ▸ Multiset.mem_cons_self _ _)
      have hle21 : maxPartOf p2 - 1 ≤ maxPartOf p1 - 1 :=
        hmax_le1 (maxPartOf p2 - 1) (hparts.symm ▸ Multiset.mem_cons_self _ _)
      have heqm : maxPartOf p1 = maxPartOf p2 := by omega
      rw [heqm] at hparts
      have her : p1.parts.erase (maxPartOf p2) = p2.parts.erase (maxPartOf p2) :=
        (Multiset.cons_inj_right _).mp hparts
      ext : 1
      rw [← Multiset.cons_erase hm1, ← Multiset.cons_erase hm2, heqm, her]
  change U10 m = #(CSet m) + #NonC at hsplit
  omega

/-- **Weighted `Φ₁` Inequality on `U10Set m` (`m ≥ 32`):**
`13 * (U10 m - U10 (m - 1)) ≤ U10 m + ∑ r ∈ Icc 2 14, (15 - r) * |C_r(m)|`. -/
theorem weighted_phi1_U10 {m : ℕ} (hm : 32 ≤ m) :
    13 * (U10 m - U10 (m - 1)) ≤
      U10 m + ∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) := by
  let Pairs := (CSet m).sigma (fun p => (p.parts.toFinset.erase (maxPartOf p)).erase (maxPartOf p - 1))
  let merge : (Σ _ : Nat.Partition m, ℕ) → Nat.Partition m := fun px =>
    if h : px ∈ Pairs then
      ⟨(maxPartOf px.1 + px.2) ::ₘ (px.1.parts.erase (maxPartOf px.1)).erase px.2,
        by
          have hpC := (Finset.mem_sigma.mp h).1
          have h14 := maxPartOf_ge_14_of_U10 hm (Finset.mem_filter.mp hpC).1
          intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'
          · omega
          · exact px.1.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy')),
        by
          have hpC := (Finset.mem_sigma.mp h).1
          have hx_in := (Finset.mem_sigma.mp h).2
          have hM_mem := (maxPartOf_spec (by omega) px.1).1
          have hx_mem : px.2 ∈ px.1.parts :=
            Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_in))
          have hx_neM : px.2 ≠ maxPartOf px.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_in)).1
          have hx_er : px.2 ∈ px.1.parts.erase (maxPartOf px.1) := (Multiset.mem_erase_of_ne hx_neM).mpr hx_mem
          have h1 := congr_arg Multiset.sum (Multiset.cons_erase hM_mem)
          have h2 := congr_arg Multiset.sum (Multiset.cons_erase hx_er)
          rw [Multiset.sum_cons, px.1.parts_sum] at h1
          rw [Multiset.sum_cons] at h2
          rw [Multiset.sum_cons]
          omega⟩
    else ⟨m ::ₘ 0, by intro y hy; simp at hy; omega, by simp⟩
  have hPairs_le : #Pairs ≤ U10 m := by
    unfold U10
    refine Finset.card_le_card_of_injOn merge ?_ ?_
    · intro px hpx
      simp only [Finset.mem_coe] at hpx ⊢
      simp only [merge, dif_pos hpx]
      rcases Finset.mem_sigma.mp hpx with ⟨hpC, hx_in⟩
      have hU := (Finset.mem_filter.mp hpC).1
      have h14 := maxPartOf_ge_14_of_U10 hm hU
      have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hU).1
      have hno := (Finset.mem_filter.mp hU).2
      have ⟨_, hmax⟩ := maxPartOf_spec (by omega) px.1
      have hx_mem : px.2 ∈ px.1.parts :=
        Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_in))
      have hx_pos := px.1.parts_pos hx_mem
      refine Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr ?_, ?_⟩
      · rw [Multiset.nodup_cons]
        refine ⟨fun hm' => ?_, Multiset.Nodup.erase _ (Multiset.Nodup.erase _ hnd)⟩
        have := hmax (maxPartOf px.1 + px.2) (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hm'))
        omega
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or]; omega
        · exact hno y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy'))
    · intro px1 h1 px2 h2 heq
      simp only [Finset.mem_coe] at h1 h2
      simp only [merge, dif_pos h1, dif_pos h2] at heq
      set p1 := px1.1; set x1 := px1.2; set M1 := maxPartOf p1
      set p2 := px2.1; set x2 := px2.2; set M2 := maxPartOf p2
      have hparts : (M1 + x1) ::ₘ (p1.parts.erase M1).erase x1 =
          (M2 + x2) ::ₘ (p2.parts.erase M2).erase x2 := congr_arg Nat.Partition.parts heq
      rcases Finset.mem_sigma.mp h1 with ⟨hpC1, hx1_in⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hpC2, hx2_in⟩
      have hU1 := (Finset.mem_filter.mp hpC1).1
      have hU2 := (Finset.mem_filter.mp hpC2).1
      have h14_1 : 14 ≤ M1 := maxPartOf_ge_14_of_U10 hm hU1
      have h14_2 : 14 ≤ M2 := maxPartOf_ge_14_of_U10 hm hU2
      have hnd1 : p1.parts.Nodup := mem_distincts_iff.mp (Finset.mem_filter.mp hU1).1
      have hnd2 : p2.parts.Nodup := mem_distincts_iff.mp (Finset.mem_filter.mp hU2).1
      have ⟨hM1m, hmax1⟩ := maxPartOf_spec (by omega) p1
      have ⟨hM2m, hmax2⟩ := maxPartOf_spec (by omega) p2
      have hM1_1m : M1 - 1 ∈ p1.parts := (Finset.mem_filter.mp hpC1).2
      have hM2_1m : M2 - 1 ∈ p2.parts := (Finset.mem_filter.mp hpC2).2
      have hx1_mem : x1 ∈ p1.parts := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx1_in))
      have hx2_mem : x2 ∈ p2.parts := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2_in))
      have hx1_ne1 : x1 ≠ M1 - 1 := (Finset.mem_erase.mp hx1_in).1
      have hx2_ne1 : x2 ≠ M2 - 1 := (Finset.mem_erase.mp hx2_in).1
      have hx1_neM : x1 ≠ M1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx1_in)).1
      have hx2_neM : x2 ≠ M2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx2_in)).1
      have hx1_pos : 0 < x1 := p1.parts_pos hx1_mem
      have hx2_pos : 0 < x2 := p2.parts_pos hx2_mem
      -- Step 1: Largest part `M1 + x1 = M2 + x2`!
      have htop_eq : M1 + x1 = M2 + x2 := by
        apply le_antisymm
        · have hm' : M1 + x1 ∈ (M2 + x2) ::ₘ (p2.parts.erase M2).erase x2 :=
            hparts ▸ Multiset.mem_cons_self _ _
          rcases Multiset.mem_cons.mp hm' with h | h
          · exact le_of_eq h
          · have := hmax2 _ (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h)); omega
        · have hm' : M2 + x2 ∈ (M1 + x1) ::ₘ (p1.parts.erase M1).erase x1 :=
            hparts.symm ▸ Multiset.mem_cons_self _ _
          rcases Multiset.mem_cons.mp hm' with h | h
          · exact le_of_eq h
          · have := hmax1 _ (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h)); omega
      -- Step 2: Remaining multisets are equal!
      rw [htop_eq] at hparts
      have hrem_eq : (p1.parts.erase M1).erase x1 = (p2.parts.erase M2).erase x2 :=
        (Multiset.cons_inj_right _).mp hparts
      -- Step 3: Max of remaining multiset is `M1 - 1 = M2 - 1`!
      have hM1_in_rem : M1 - 1 ∈ (p1.parts.erase M1).erase x1 :=
        (Multiset.mem_erase_of_ne (Ne.symm hx1_ne1)).mpr ((Multiset.mem_erase_of_ne (by omega)).mpr hM1_1m)
      have hM2_in_rem : M2 - 1 ∈ (p2.parts.erase M2).erase x2 :=
        (Multiset.mem_erase_of_ne (Ne.symm hx2_ne1)).mpr ((Multiset.mem_erase_of_ne (by omega)).mpr hM2_1m)
      have hrem1_le : ∀ y ∈ (p1.parts.erase M1).erase x1, y ≤ M1 - 1 := fun y hy => by
        have hy1 := Multiset.mem_of_mem_erase hy
        have hne : y ≠ M1 := fun h => by
          subst h
          have h0 : (p1.parts.erase M1).count M1 = 0 := by
            rw [Multiset.count_erase_self]
            have := Multiset.nodup_iff_count_le_one.mp hnd1 M1; omega
          exact (Multiset.count_pos.mpr hy1).ne' h0
        have hle : y ≤ M1 := hmax1 y (Multiset.mem_of_mem_erase hy1)
        omega
      have hrem2_le : ∀ y ∈ (p2.parts.erase M2).erase x2, y ≤ M2 - 1 := fun y hy => by
        have hy2 := Multiset.mem_of_mem_erase hy
        have hne : y ≠ M2 := fun h => by
          subst h
          have h0 : (p2.parts.erase M2).count M2 = 0 := by
            rw [Multiset.count_erase_self]
            have := Multiset.nodup_iff_count_le_one.mp hnd2 M2; omega
          exact (Multiset.count_pos.mpr hy2).ne' h0
        have hle : y ≤ M2 := hmax2 y (Multiset.mem_of_mem_erase hy2)
        omega
      have hM_eq : M1 = M2 := by
        have h12 := hrem2_le (M1 - 1) (hrem_eq ▸ hM1_in_rem)
        have h21 := hrem1_le (M2 - 1) (hrem_eq.symm ▸ hM2_in_rem)
        omega
      have hx_eq : x1 = x2 := by omega
      have hp_eq : p1 = p2 := by
        have hx1_er : x1 ∈ p1.parts.erase M1 := (Multiset.mem_erase_of_ne hx1_neM).mpr hx1_mem
        have hx2_er : x2 ∈ p2.parts.erase M2 := (Multiset.mem_erase_of_ne hx2_neM).mpr hx2_mem
        have hM1m' : M1 ∈ p1.parts := hM1m
        have hM2m' : M2 ∈ p2.parts := hM2m
        ext : 1
        rw [← Multiset.cons_erase hM1m', ← Multiset.cons_erase hM2m',
            ← Multiset.cons_erase hx1_er, ← Multiset.cons_erase hx2_er, hrem_eq, hM_eq, hx_eq]
      rcases px1 with ⟨a1, b1⟩; rcases px2 with ⟨a2, b2⟩
      dsimp only [p1, p2, x1, x2] at hp_eq hx_eq
      subst hp_eq; subst hx_eq; rfl
  -- Expand `#Pairs = ∑ p ∈ CSet m, (p.parts.card - 2)`!
  have hPairs_card : #Pairs = ∑ p ∈ CSet m, (p.parts.card - 2) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p hpC => ?_
    have hU := (Finset.mem_filter.mp hpC).1
    have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hU).1
    have h14 := maxPartOf_ge_14_of_U10 hm hU
    have hM_mem := (maxPartOf_spec (by omega) p).1
    have hM1_mem := (Finset.mem_filter.mp hpC).2
    have hM_in : maxPartOf p ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr hM_mem
    have hM1_in : maxPartOf p - 1 ∈ p.parts.toFinset.erase (maxPartOf p) :=
      Finset.mem_erase.mpr ⟨by omega, Multiset.mem_toFinset.mpr hM1_mem⟩
    rw [Finset.card_erase_of_mem hM1_in, Finset.card_erase_of_mem hM_in]
    have hcard_eq : p.parts.toFinset.card = p.parts.card := by
      have hval : p.parts.toFinset.val = p.parts := by
        ext z
        by_cases hz : z ∈ p.parts
        · rw [Multiset.count_eq_one_of_mem hnd hz,
            Multiset.count_eq_one_of_mem p.parts.toFinset.nodup (Multiset.mem_toFinset.mpr hz)]
        · rw [Multiset.count_eq_zero.mpr hz,
            Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hz)]
      change p.parts.toFinset.val.card = p.parts.card; rw [hval]
    rw [hcard_eq]; omega
  -- Compare `13 * #(CSet m)` with `#Pairs + ∑ r ∈ Icc 2 14, (15 - r) * |C_r(m)|`!
  have h13_le : 13 * #(CSet m) ≤
      #Pairs + ∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) := by
    rw [hPairs_card]
    have hdef : ∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) =
        ∑ p ∈ CSet m, if p.parts.card ≤ 14 then 15 - p.parts.card else 0 := by
      have hge2 : ∀ p ∈ CSet m, 2 ≤ p.parts.card := fun p hpC => by
        have hU := (Finset.mem_filter.mp hpC).1
        have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hU).1
        have h14 := maxPartOf_ge_14_of_U10 hm hU
        have hM := (maxPartOf_spec (by omega) p).1
        have hM1 := (Finset.mem_filter.mp hpC).2
        have hsub : ({maxPartOf p, maxPartOf p - 1} : Finset ℕ) ⊆ p.parts.toFinset := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Multiset.mem_toFinset.mpr ‹_›
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (by omega)] at hc
        have hle := Multiset.toFinset_card_le p.parts; omega
      have hsplit2 : ∑ p ∈ CSet m, (if p.parts.card ≤ 14 then 15 - p.parts.card else 0) =
          ∑ p ∈ (CSet m).filter (fun p => p.parts.card ≤ 14), (15 - p.parts.card) := by
        rw [Finset.sum_filter]
      rw [hsplit2]
      have hmaps : ∀ p ∈ (CSet m).filter (fun p => p.parts.card ≤ 14), p.parts.card ∈ Finset.Icc 2 14 := by
        intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpC, h14⟩
        exact Finset.mem_Icc.mpr ⟨hge2 p hpC, h14⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr14 : r ≤ 14 := (Finset.mem_Icc.mp hr).2
      have hfilt : ((CSet m).filter (fun p => p.parts.card ≤ 14)).filter (fun p => p.parts.card = r) =
          (CSet m).filter (fun p => p.parts.card = r) := by
        ext p; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      rw [hfilt, Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hdef, ← Finset.sum_add_distrib]
    calc 13 * #(CSet m) = ∑ _p ∈ CSet m, 13 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ CSet m, ((p.parts.card - 2) + if p.parts.card ≤ 14 then 15 - p.parts.card else 0) := by
          refine Finset.sum_le_sum fun p hpC => ?_
          have hge2 : 2 ≤ p.parts.card := by
            have hU := (Finset.mem_filter.mp hpC).1
            have h14 := maxPartOf_ge_14_of_U10 hm hU
            have hM := (maxPartOf_spec (by omega) p).1
            have hM1 := (Finset.mem_filter.mp hpC).2
            have hsub : ({maxPartOf p, maxPartOf p - 1} : Finset ℕ) ⊆ p.parts.toFinset := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Multiset.mem_toFinset.mpr ‹_›
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (by omega)] at hc
            have hle := Multiset.toFinset_card_le p.parts; omega
          split_ifs <;> omega
  have hsub := U10_sub_le_card_CSet hm
  omega

/-- `D m ≤ 1024 * U10 m` for all `m ≥ 79` (via `D_eq_sum_powerset_S10` and `U10_mono`). -/
lemma D_le_1024_mul_U10 {m : ℕ} (hm : 79 ≤ m) : D m ≤ 1024 * U10 m := by
  rw [D_eq_sum_powerset_S10]
  calc ∑ A ∈ S10.powerset, (if fsum A ≤ m then U10 (m - fsum A) else 0)
      ≤ ∑ _A ∈ S10.powerset, U10 m := by
        refine Finset.sum_le_sum fun A hA => ?_
        have hle60 : fsum A ≤ 60 := by
          have h1 : fsum A ≤ fsum S10 := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
          have h60 : fsum S10 = 60 := by decide
          omega
        split_ifs with hle
        · exact U10_mono (by omega) (by omega)
        · exact Nat.zero_le _
    _ = 1024 * U10 m := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset]
        have h10 : S10.card = 10 := by decide
        rw [h10]; norm_num

/-- Master sufficient condition: `12 * 1024 * S_short m ≤ D m ⟹ 12 * (U10 m - U10 (m - 1)) ≤ U10 m`. -/
lemma U10_ratio_of_short_le_D {m : ℕ} (hm : 79 ≤ m)
    (hshort : 12 * 1024 *
      (∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r))) ≤ D m) :
    12 * (U10 m - U10 (m - 1)) ≤ U10 m := by
  have hphi := weighted_phi1_U10 (by omega : 32 ≤ m)
  have hD := D_le_1024_mul_U10 hm
  have h12S : 12 * (∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r))) ≤ U10 m := by
    omega
  omega

/-! ### Section 3: 4-Case `{7, 11}` Shift-12 Upper Bound on `|C_r(m)|` -/

lemma card_CSet_len2_le_one (m : ℕ) : #((CSet m).filter (fun p => p.parts.card = 2)) ≤ 1 := by
  rw [Finset.card_le_one]
  intro p1 hp1 p2 hp2
  rcases Finset.mem_filter.mp hp1 with ⟨hC1, hc1⟩
  rcases Finset.mem_filter.mp hp2 with ⟨hC2, hc2⟩
  by_cases hm0 : m = 0
  · subst hm0; have := p1.parts_sum; obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc1
    have ha : 0 < a := p1.parts_pos (by rw [hab]; simp)
    rw [hab] at this; simp at this; omega
  have hnd1 := mem_distincts_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC1).1).1
  have hnd2 := mem_distincts_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC2).1).1
  have hM1 := (maxPartOf_spec (by omega) p1).1
  have hM2 := (maxPartOf_spec (by omega) p2).1
  have hM1' := (Finset.mem_filter.mp hC1).2
  have hM2' := (Finset.mem_filter.mp hC2).2
  have hM1_pos := p1.parts_pos hM1
  have hM2_pos := p2.parts_pos hM2
  have hEq1 : p1.parts = maxPartOf p1 ::ₘ (maxPartOf p1 - 1) ::ₘ 0 := by
    have hle : maxPartOf p1 ::ₘ (maxPartOf p1 - 1) ::ₘ 0 ≤ p1.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx1 : x = maxPartOf p1
      · subst hx1; rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega),
          Multiset.count_zero]; exact Multiset.one_le_count_iff_mem.mpr hM1
      · by_cases hx2 : x = maxPartOf p1 - 1
        · subst hx2; rw [Multiset.count_cons_of_ne hx1, Multiset.count_cons_self,
            Multiset.count_zero]; exact Multiset.one_le_count_iff_mem.mpr hM1'
        · simp [hx1, hx2]
    exact (Multiset.eq_of_le_of_card_le hle (by simp [hc1])).symm
  have hEq2 : p2.parts = maxPartOf p2 ::ₘ (maxPartOf p2 - 1) ::ₘ 0 := by
    have hle : maxPartOf p2 ::ₘ (maxPartOf p2 - 1) ::ₘ 0 ≤ p2.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx1 : x = maxPartOf p2
      · subst hx1; rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega),
          Multiset.count_zero]; exact Multiset.one_le_count_iff_mem.mpr hM2
      · by_cases hx2 : x = maxPartOf p2 - 1
        · subst hx2; rw [Multiset.count_cons_of_ne hx1, Multiset.count_cons_self,
            Multiset.count_zero]; exact Multiset.one_le_count_iff_mem.mpr hM2'
        · simp [hx1, hx2]
    exact (Multiset.eq_of_le_of_card_le hle (by simp [hc2])).symm
  have hs1 := p1.parts_sum; rw [hEq1] at hs1; simp at hs1
  have hs2 := p2.parts_sum; rw [hEq2] at hs2; simp at hs2
  have hMeq : maxPartOf p1 = maxPartOf p2 := by omega
  ext : 1; rw [hEq1, hEq2, hMeq]

/-- 4-case `{7, 11}` shift-12 bound on `#((CSet m).filter (fun p => p.parts.card = r))` (`3 ≤ r`, `m ≥ 32`). -/
lemma card_CSet_len_r_le_sum4 {m r : ℕ} (hm : 32 ≤ m) (hr : 3 ≤ r) :
    #((CSet m).filter (fun p => p.parts.card = r)) ≤
      ∑ A ∈ ({7, 11} : Finset ℕ).powerset,
        if A.card ≤ r - 2 ∧ fsum A + 12 * (r - 2 - A.card) ≤ (r - 2) * m / r then
          #(SubLe (r - 2 - A.card) ((r - 2) * m / r - fsum A - 12 * (r - 2 - A.card)))
        else 0 := by
  let Cr := (CSet m).filter (fun p => p.parts.card = r)
  let remOf : Nat.Partition m → Finset ℕ := fun p =>
    (p.parts.toFinset.erase (maxPartOf p)).erase (maxPartOf p - 1)
  have hfib : #Cr = ∑ A ∈ ({7, 11} : Finset ℕ).powerset,
      #(Cr.filter (fun p => remOf p ∩ {7, 11} = A)) :=
    Finset.card_eq_sum_card_fiberwise
      (f := fun p => remOf p ∩ {7, 11}) (t := ({7, 11} : Finset ℕ).powerset)
      (fun p _ => Finset.mem_powerset.mpr Finset.inter_subset_right)
  rw [hfib]
  refine Finset.sum_le_sum fun A hA => ?_
  have hrem_spec : ∀ p ∈ Cr,
      (remOf p).card = r - 2 ∧
      r * (remOf p).sum id ≤ (r - 2) * m ∧
      (∀ x ∈ remOf p, x ∉ S10) ∧
      (remOf p).sum id + maxPartOf p + (maxPartOf p - 1) = m ∧
      p.parts = maxPartOf p ::ₘ (maxPartOf p - 1) ::ₘ (remOf p).val := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpC, hrcard⟩
    have hU := (Finset.mem_filter.mp hpC).1
    have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hU).1
    have hno := (Finset.mem_filter.mp hU).2
    have h14 := maxPartOf_ge_14_of_U10 hm hU
    have ⟨hMm, hmax⟩ := maxPartOf_spec (by omega) p
    have hM1m := (Finset.mem_filter.mp hpC).2
    have hval : p.parts.toFinset.val = p.parts := by
      ext z
      by_cases hz : z ∈ p.parts
      · rw [Multiset.count_eq_one_of_mem hnd hz,
          Multiset.count_eq_one_of_mem p.parts.toFinset.nodup (Multiset.mem_toFinset.mpr hz)]
      · rw [Multiset.count_eq_zero.mpr hz,
          Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hz)]
    have hMin : maxPartOf p ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr hMm
    have hM1in : maxPartOf p - 1 ∈ p.parts.toFinset.erase (maxPartOf p) :=
      Finset.mem_erase.mpr ⟨by omega, Multiset.mem_toFinset.mpr hM1m⟩
    have hrc : (remOf p).card = r - 2 := by
      dsimp only [remOf]
      rw [Finset.card_erase_of_mem hM1in, Finset.card_erase_of_mem hMin]
      have : p.parts.toFinset.card = r := by change p.parts.toFinset.val.card = r; rw [hval, hrcard]
      omega
    have hsum_eq : (remOf p).sum id + maxPartOf p + (maxPartOf p - 1) = m := by
      have h1 := Finset.add_sum_erase p.parts.toFinset id hMin
      have h2 := Finset.add_sum_erase (p.parts.toFinset.erase (maxPartOf p)) id hM1in
      have htot : p.parts.toFinset.sum id = m := by
        rw [show p.parts.toFinset.sum id = fsum p.parts.toFinset from rfl, fsum_eq_val_sum, hval, p.parts_sum]
      simp only [id_eq] at h1 h2 htot ⊢
      dsimp only [remOf]; omega
    have hrem_le : ∀ x ∈ remOf p, x ≤ maxPartOf p - 2 := fun x hx => by
      have hne1 : x ≠ maxPartOf p - 1 := (Finset.mem_erase.mp hx).1
      have hx' := Finset.mem_of_mem_erase hx
      have hneM : x ≠ maxPartOf p := (Finset.mem_erase.mp hx').1
      have hle := hmax x (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hx'))
      omega
    have hsum_ub : (remOf p).sum id ≤ (r - 2) * (maxPartOf p - 2) := by
      calc (remOf p).sum id ≤ (remOf p).sum (fun _ => maxPartOf p - 2) :=
            Finset.sum_le_sum fun x hx => hrem_le x hx
        _ = (r - 2) * (maxPartOf p - 2) := by rw [Finset.sum_const, smul_eq_mul, hrc]
    have hmul_ub : r * (remOf p).sum id ≤ (r - 2) * m := by
      have h2 : 2 * (remOf p).sum id ≤ (r - 2) * (maxPartOf p + (maxPartOf p - 1)) := by
        have : 2 * (maxPartOf p - 2) ≤ maxPartOf p + (maxPartOf p - 1) := by omega
        nlinarith
      have hadd : (r - 2) + 2 = r := by omega
      calc r * (remOf p).sum id
          = (r - 2) * (remOf p).sum id + 2 * (remOf p).sum id := by rw [← add_mul, hadd]
        _ ≤ (r - 2) * (remOf p).sum id + (r - 2) * (maxPartOf p + (maxPartOf p - 1)) :=
            Nat.add_le_add_left h2 _
        _ = (r - 2) * m := by rw [← mul_add, ← add_assoc, hsum_eq]
    have hparts_eq : p.parts = maxPartOf p ::ₘ (maxPartOf p - 1) ::ₘ (remOf p).val := by
      have hfs : p.parts.toFinset = insert (maxPartOf p) (insert (maxPartOf p - 1) (remOf p)) := by
        dsimp only [remOf]
        rw [Finset.insert_erase hM1in, Finset.insert_erase hMin]
      have hnot1 : maxPartOf p - 1 ∉ remOf p := Finset.notMem_erase _ _
      have hnot2 : maxPartOf p ∉ insert (maxPartOf p - 1) (remOf p) := by
        simp [remOf]; omega
      rw [← hval, hfs, Finset.insert_val_of_notMem hnot2, Finset.insert_val_of_notMem hnot1]
    exact ⟨hrc, hmul_ub, fun x hx => hno x (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))),
      hsum_eq, hparts_eq⟩
  split_ifs with hcond
  · rcases hcond with ⟨hAc, hAsum⟩
    set jp := r - 2 - A.card
    set B := (r - 2) * m / r - fsum A - 12 * jp
    refine Finset.card_le_card_of_injOn (fun p => (remOf p \ {7, 11}).image (· - 12)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      rcases Finset.mem_filter.mp hp with ⟨hpCr, hAeq⟩
      obtain ⟨hrc, hmul, hno, _, _⟩ := hrem_spec p hpCr
      have hsum_div : (remOf p).sum id ≤ (r - 2) * m / r :=
        (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by rw [mul_comm]; exact hmul)
      have hge13 : ∀ x ∈ remOf p \ {7, 11}, 13 ≤ x := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨hxr, hx711⟩
        have hxno := hno x hxr
        have hxpos : 1 ≤ x := p.parts_pos (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxr)))
        simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or] at hxno hx711
        omega
      have hdisj : Disjoint (remOf p \ {7, 11}) A := by
        rw [← hAeq, Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hunion : (remOf p \ {7, 11}) ∪ A = remOf p := by
        rw [← hAeq]; exact Finset.sdiff_union_inter _ _
      have hcard_sdiff : (remOf p \ {7, 11}).card = jp := by
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, hrc] at hc; omega
      have hsum_sdiff : (remOf p \ {7, 11}).sum id + fsum A = (remOf p).sum id := by
        have hs := Finset.sum_union hdisj (f := id)
        rw [hunion] at hs; exact hs.symm
      have hinj12 : Set.InjOn (· - 12) ((remOf p \ {7, 11} : Finset ℕ) : Set ℕ) := fun x hx y hy hxy => by
        simp only [Finset.mem_coe] at hx hy
        dsimp only at hxy
        have hx13 := hge13 x hx; have hy13 := hge13 y hy; omega
      have himg_card : ((remOf p \ {7, 11}).image (· - 12)).card = jp := by
        rw [Finset.card_image_of_injOn hinj12, hcard_sdiff]
      have himg_sum : ((remOf p \ {7, 11}).image (· - 12)).sum id + 12 * jp = (remOf p \ {7, 11}).sum id := by
        rw [Finset.sum_image hinj12]
        have hadd : (remOf p \ {7, 11}).sum (fun x => (x - 12) + 12) = (remOf p \ {7, 11}).sum id :=
          Finset.sum_congr rfl fun x hx => by have := hge13 x hx; simp only [id_eq]; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_sdiff, mul_comm] at hadd
        exact hadd
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, himg_card⟩, by omega⟩
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx13 := hge13 x hx
      have hule : x - 12 ≤ ((remOf p \ {7, 11}).image (· - 12)).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem _ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      obtain ⟨_, _, hno1, hsum1, hparts1⟩ := hrem_spec p1 hp1.1
      obtain ⟨_, _, hno2, hsum2, hparts2⟩ := hrem_spec p2 hp2.1
      have hge13_1 : ∀ x ∈ remOf p1 \ {7, 11}, 13 ≤ x := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨hxr, hx711⟩
        have hxno := hno1 x hxr
        have hxpos := p1.parts_pos (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxr)))
        simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or] at hxno hx711; omega
      have hge13_2 : ∀ x ∈ remOf p2 \ {7, 11}, 13 ≤ x := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨hxr, hx711⟩
        have hxno := hno2 x hxr
        have hxpos := p2.parts_pos (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxr)))
        simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or] at hxno hx711; omega
      have hsdiff_eq : remOf p1 \ {7, 11} = remOf p2 \ {7, 11} := by
        dsimp only at heq
        ext x; constructor
        · intro hx
          have h13 := hge13_1 x hx
          have hin : x - 12 ∈ (remOf p2 \ {7, 11}).image (· - 12) :=
            heq ▸ Finset.mem_image_of_mem _ hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hin
          have h13y := hge13_2 y hy
          have : y = x := by omega
          rwa [← this]
        · intro hx
          have h13 := hge13_2 x hx
          have hin : x - 12 ∈ (remOf p1 \ {7, 11}).image (· - 12) :=
            heq.symm ▸ Finset.mem_image_of_mem _ hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hin
          have h13y := hge13_1 y hy
          have : y = x := by omega
          rwa [← this]
      have hrem_eq : remOf p1 = remOf p2 := by
        rw [← Finset.sdiff_union_inter (remOf p1) {7, 11},
            ← Finset.sdiff_union_inter (remOf p2) {7, 11}, hsdiff_eq, hp1.2, hp2.2]
      have h14_1 := maxPartOf_ge_14_of_U10 hm (Finset.mem_filter.mp (Finset.mem_filter.mp hp1.1).1).1
      have h14_2 := maxPartOf_ge_14_of_U10 hm (Finset.mem_filter.mp (Finset.mem_filter.mp hp2.1).1).1
      have hM_eq : maxPartOf p1 = maxPartOf p2 := by rw [hrem_eq] at hsum1; omega
      ext : 1; rw [hparts1, hparts2, hrem_eq, hM_eq]
  · -- Impossible case: filter is empty!
    refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
    intro p hpCr hAeq
    obtain ⟨hrc, hmul, hno, _, _⟩ := hrem_spec p hpCr
    have hsum_div : (remOf p).sum id ≤ (r - 2) * m / r :=
      (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by rw [mul_comm]; exact hmul)
    have hA_sub_rem : A ⊆ remOf p := hAeq ▸ Finset.inter_subset_left
    have hAc : A.card ≤ r - 2 := by rw [← hrc]; exact Finset.card_le_card hA_sub_rem
    have hdisj : Disjoint (remOf p \ {7, 11}) A := by
      rw [← hAeq, Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hunion : (remOf p \ {7, 11}) ∪ A = remOf p := by rw [← hAeq]; exact Finset.sdiff_union_inter _ _
    have hcard_s : (remOf p \ {7, 11}).card = r - 2 - A.card := by
      have hc := Finset.card_union_of_disjoint hdisj; rw [hunion, hrc] at hc; omega
    have hsum_s : (remOf p \ {7, 11}).sum id + fsum A = (remOf p).sum id := by
      have hs := Finset.sum_union hdisj (f := id); rw [hunion] at hs; exact hs.symm
    have hge12 : 12 * (r - 2 - A.card) ≤ (remOf p \ {7, 11}).sum id := by
      calc 12 * (r - 2 - A.card) = (remOf p \ {7, 11}).sum (fun _ => 12) := by
            rw [Finset.sum_const, smul_eq_mul, hcard_s, mul_comm]
        _ ≤ (remOf p \ {7, 11}).sum id := by
            refine Finset.sum_le_sum fun x hx => ?_
            rcases Finset.mem_sdiff.mp hx with ⟨hxr, hx711⟩
            have hxno := hno x hxr
            have hxpos := p.parts_pos (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxr)))
            simp only [S10, Finset.mem_insert, Finset.mem_singleton, not_or, id_eq] at hxno hx711 ⊢; omega
    exact hcond ⟨hAc, by omega⟩

/-! ### Section 4: Pure-Integer Ceiling Certificates for `S_short m` -/

def ceil1000 (r A_sz A_sum : ℕ) : ℕ :=
  match r, A_sz, A_sum with
  | 3, 0, 0 => 3870
  | 3, 1, 7 => 12
  | 3, 1, 11 => 12
  | 4, 0, 0 => 628810
  | 4, 1, 7 => 5310
  | 4, 1, 11 => 5270
  | 4, 2, 18 => 11
  | 5, 0, 0 => 50707619
  | 5, 1, 7 => 817441
  | 5, 1, 11 => 807077
  | 5, 2, 18 => 5728
  | 6, 0, 0 => 2354272382
  | 6, 1, 7 => 61792887
  | 6, 1, 11 => 60724959
  | 6, 2, 18 => 888735
  | 7, 0, 0 => 69437236856
  | 7, 1, 7 => 2704501055
  | 7, 1, 11 => 2645766745
  | 7, 2, 18 => 65408477
  | 8, 0, 0 => 1389462382409
  | 8, 1, 7 => 75529767928
  | 8, 1, 11 => 73557820290
  | 8, 2, 18 => 2754684844
  | 9, 0, 0 => 19729305625359
  | 9, 1, 7 => 1432733226678
  | 9, 1, 11 => 1389019895148
  | 9, 2, 18 => 73533032399
  | 10, 0, 0 => 204793410096346
  | 10, 1, 7 => 19226452431978
  | 10, 1, 11 => 18554434929231
  | 10, 2, 18 => 1323461915169
  | 11, 0, 0 => 1579524597551021
  | 11, 1, 7 => 186871914241390
  | 11, 1, 11 => 179499383672855
  | 11, 2, 18 => 16652151821076
  | 12, 0, 0 => 9045546273806717
  | 12, 1, 7 => 1321312234981887
  | 12, 1, 11 => 1263147356679448
  | 12, 2, 18 => 148327114944850
  | 13, 0, 0 => 37156399311521658
  | 13, 1, 7 => 6590082432626520
  | 13, 1, 11 => 6269371350997253
  | 13, 2, 18 => 912036110786146
  | 14, 0, 0 => 93808744293615124
  | 14, 1, 7 => 19922170551549969
  | 14, 1, 11 => 18858438485276613
  | 14, 2, 18 => 3339912652515192
  | _, _, _ => 0

def ceil1100 (r A_sz A_sum : ℕ) : ℕ :=
  match r, A_sz, A_sum with
  | 3, 0, 0 => 4291
  | 3, 1, 7 => 12
  | 3, 1, 11 => 12
  | 4, 0, 0 => 777711
  | 4, 1, 7 => 5892
  | 4, 1, 11 => 5859
  | 4, 2, 18 => 11
  | 5, 0, 0 => 70350907
  | 5, 1, 7 => 1012776
  | 5, 1, 11 => 1003142
  | 5, 2, 18 => 6373
  | 6, 0, 0 => 3685959778
  | 6, 1, 7 => 86012164
  | 6, 1, 11 => 84899552
  | 6, 2, 18 => 1107140
  | 7, 0, 0 => 123442363346
  | 7, 1, 7 => 4255359359
  | 7, 1, 11 => 4186358291
  | 7, 2, 18 => 91794544
  | 8, 0, 0 => 2822673923345
  | 8, 1, 7 => 135183600024
  | 8, 1, 11 => 132554927772
  | 8, 2, 18 => 4382559007
  | 9, 0, 0 => 46101948666242
  | 9, 1, 7 => 2935859141999
  | 9, 1, 11 => 2869312927867
  | 9, 2, 18 => 133474729300
  | 10, 0, 0 => 554190969259123
  | 10, 1, 7 => 45407296825117
  | 10, 1, 11 => 44231224882865
  | 10, 2, 18 => 2759025885659
  | 11, 0, 0 => 4984747712452309
  | 11, 1, 7 => 512165642392044
  | 11, 1, 11 => 497231540374413
  | 11, 2, 18 => 40141751298984
  | 12, 0, 0 => 33532144354679395
  | 12, 1, 7 => 4232438304594953
  | 12, 1, 11 => 4095099642562600
  | 12, 2, 18 => 416365460282599
  | 13, 0, 0 => 163008320475548107
  | 13, 1, 7 => 24852718325836943
  | 13, 1, 11 => 23963567850346730
  | 13, 2, 18 => 3002886057455443
  | 14, 0, 0 => 490814171186442462
  | 14, 1, 7 => 89125436656379888
  | 14, 1, 11 => 85636547849278375
  | 14, 2, 18 => 12995172258736304
  | _, _, _ => 0

def ceil1450 (r A_sz A_sum : ℕ) : ℕ :=
  match r, A_sz, A_sum with
  | 3, 0, 0 => 5800
  | 3, 1, 7 => 12
  | 3, 1, 11 => 12
  | 4, 0, 0 => 1445469
  | 4, 1, 7 => 7975
  | 4, 1, 11 => 7975
  | 4, 2, 18 => 11
  | 5, 0, 0 => 182917500
  | 5, 1, 7 => 1892250
  | 5, 1, 11 => 1892250
  | 5, 2, 18 => 8700
  | 6, 0, 0 => 13643537809
  | 6, 1, 7 => 225824075
  | 6, 1, 11 => 225824075
  | 6, 2, 18 => 2102500
  | 7, 0, 0 => 662105701504
  | 7, 1, 7 => 15981861761
  | 7, 1, 11 => 15981861761
  | 7, 2, 18 => 246892210
  | 8, 0, 0 => 22336166633964
  | 8, 1, 7 => 739404136849
  | 8, 1, 11 => 739404136849
  | 8, 2, 18 => 16997796250
  | 9, 0, 0 => 548093822428547
  | 9, 1, 7 => 23813731595172
  | 9, 1, 11 => 23813731595172
  | 9, 2, 18 => 760162466684
  | 10, 0, 0 => 10083072067745024
  | 10, 1, 7 => 556307424427312
  | 10, 1, 11 => 556307424427312
  | 10, 2, 18 => 23499192928396
  | 11, 0, 0 => 141414637376420517
  | 11, 1, 7 => 9655206276045263
  | 11, 1, 11 => 9655206276045263
  | 11, 2, 18 => 520863235121523
  | 12, 0, 0 => 1511690037111073081
  | 12, 1, 7 => 125105382381606049
  | 12, 1, 11 => 125105382381606049
  | 12, 2, 18 => 8386374598270420
  | 13, 0, 0 => 11904447540418824295
  | 13, 1, 7 => 1174024826399925431
  | 13, 1, 11 => 1174024826399925431
  | 13, 2, 18 => 95688543844508029
  | 14, 0, 0 => 59208031613325557246
  | 14, 1, 7 => 6859965042095650771
  | 14, 1, 11 => 6859965042095650771
  | 14, 2, 18 => 667860964443105311
  | _, _, _ => 0

def ceil2400 (r A_sz A_sum : ℕ) : ℕ :=
  match r, A_sz, A_sum with
  | 3, 0, 0 => 9600
  | 3, 1, 7 => 12
  | 3, 1, 11 => 12
  | 4, 0, 0 => 3960000
  | 4, 1, 7 => 13200
  | 4, 1, 11 => 13200
  | 4, 2, 18 => 11
  | 5, 0, 0 => 829440000
  | 5, 1, 7 => 5184000
  | 5, 1, 11 => 5184000
  | 5, 2, 18 => 14400
  | 6, 0, 0 => 102400000000
  | 6, 1, 7 => 1024000000
  | 6, 1, 11 => 1024000000
  | 6, 2, 18 => 5760000
  | 7, 0, 0 => 8225144285120
  | 7, 1, 7 => 119950020825
  | 7, 1, 11 => 119950020825
  | 7, 2, 18 => 1119533528
  | 8, 0, 0 => 459270000000000
  | 8, 1, 7 => 9185400000000
  | 8, 1, 11 => 9185400000000
  | 8, 2, 18 => 127575000000
  | 9, 0, 0 => 18653381970905520
  | 9, 1, 7 => 489651276736270
  | 9, 1, 11 => 489651276736270
  | 9, 2, 18 => 9443274622771
  | 10, 0, 0 => 567987511797551021
  | 10, 1, 7 => 18932917059918368
  | 10, 1, 11 => 18932917059918368
  | 10, 2, 18 => 483183820800000
  | 11, 0, 0 => 13185102779108569587
  | 11, 1, 7 => 543885489638228496
  | 11, 1, 11 => 543885489638228496
  | 11, 2, 18 => 17726638180801522
  | 12, 0, 0 => 233289474912049867959
  | 12, 1, 7 => 11664473745602493398
  | 12, 1, 11 => 11664473745602493398
  | 12, 2, 18 => 472411186696900983
  | 13, 0, 0 => 3040779157351457135302
  | 13, 1, 7 => 181179758125524320979
  | 13, 1, 11 => 181179758125524320979
  | 13, 2, 18 => 8921730513756879443
  | 14, 0, 0 => 25032227480335685861144
  | 14, 1, 7 => 1752255923623498010281
  | 14, 1, 11 => 1752255923623498010281
  | 14, 2, 18 => 103066719952021028800
  | _, _, _ => 0

def checkCeilsCapped (M_lo M_cap : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) : Bool :=
  (List.range 12).all fun i =>
    let r := i + 3
    let j := r - 2
    let w := 15 - r
    [(0, 0), (1, 7), (1, 11), (2, 18)].all fun (aSz, aSum) =>
      if j < aSz then true
      else
        let jp := j - aSz
        let c := cf r aSz aSum
        if jp == 0 then decide (w ≤ c)
        else
          let numC := (r - 2) * M_cap - r * (aSum + 12 * jp)
          if (r - 2) * M_cap ≤ r * (aSum + 12 * jp) then true
          else decide (w * numC ^ jp * M_lo ^ jp ≤ c * (r * M_cap) ^ jp * (jp.factorial * jp.factorial))

def checkCeilsHomog (M_lo : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) : Bool :=
  (List.range 12).all fun i =>
    let r := i + 3
    let j := r - 2
    let w := 15 - r
    [(0, 0), (1, 7), (1, 11), (2, 18)].all fun (aSz, aSum) =>
      if j < aSz then true
      else
        let jp := j - aSz
        let c := cf r aSz aSum
        if jp == 0 then decide (w ≤ c)
        else decide (w * (r - 2) ^ jp * M_lo ^ jp ≤ c * r ^ jp * (jp.factorial * jp.factorial))

def sumCeils (cf : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  13 + (List.range 12).foldl (fun acc i =>
    acc + (cf (i + 3) 0 0 + cf (i + 3) 1 7 + cf (i + 3) 1 11 + cf (i + 3) 2 18)) 0

private theorem chk_ceil1000 : checkCeilsCapped 1000 1100 ceil1000 = true := by decide
private theorem chk_ceil1100 : checkCeilsCapped 1100 1450 ceil1100 = true := by decide
private theorem chk_ceil1450 : checkCeilsHomog 1450 ceil1450 = true := by decide
private theorem chk_ceil2400 : checkCeilsHomog 2400 ceil2400 = true := by decide

private theorem chk_tot1000 : sumCeils ceil1000 = 200866177255968767 := by decide
private theorem chk_tot1100 : sumCeils ceil1100 = 942411014883011042 := by decide
private theorem chk_tot1450 : sumCeils ceil1450 = 89887381696791436643 := by decide
private theorem chk_tot2400 : sumCeils ceil2400 = 32323874350634856778382 := by decide

lemma card_SubLe_zero {jp : ℕ} (hjp : jp ≠ 0) : #(SubLe jp 0) = 0 := by
  unfold SubLe
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  have hsc := (Finset.mem_powersetCard.mp hS).2
  have hsub := (Finset.mem_powersetCard.mp hS).1
  have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hIcc0, Finset.subset_empty] at hsub
  rw [hsub] at hsc; simp at hsc; omega

lemma short_sum_le_capped {M_lo M_cap : ℕ} (hMlo : 32 ≤ M_lo) (hMcap : M_lo ≤ M_cap)
    (cf : ℕ → ℕ → ℕ → ℕ) (hchk : checkCeilsCapped M_lo M_cap cf = true)
    {m : ℕ} (hm1 : M_lo ≤ m) (hm2 : m ≤ M_cap) :
    ((∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤
      (sumCeils cf : ℚ) * ((m : ℚ) / M_lo) ^ 12 := by
  have hm_ge1 : (1 : ℚ) ≤ (m : ℚ) / M_lo := by
    rw [one_le_div (by exact_mod_cast (show 0 < M_lo by omega) : (0 : ℚ) < M_lo)]; exact_mod_cast hm1
  have hpow_le : ∀ jp ≤ 12, ((m : ℚ) / M_lo) ^ jp ≤ ((m : ℚ) / M_lo) ^ 12 := fun jp hjp =>
    pow_le_pow_right₀ hm_ge1 hjp
  -- Split `Icc 2 14` into `r = 2` and `r ∈ Icc 3 14`
  have hIcc : Finset.Icc 2 14 = insert 2 (Finset.Icc 3 14) := by decide
  have h2not : 2 ∉ Finset.Icc 3 14 := by decide
  have hsum_cf : sumCeils cf = 13 + ∑ r ∈ Finset.Icc 3 14,
      (cf r 0 0 + cf r 1 7 + cf r 1 11 + cf r 2 18) := by
    unfold sumCeils
    have hfold : ∀ (L : List ℕ) (f : ℕ → ℕ) (init : ℕ),
        L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := fun L f => by
      induction L with
      | nil => intro init; simp
      | cons a t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hfold, zero_add]
    rfl
  rw [hIcc, Finset.sum_insert h2not, hsum_cf]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ ?_
  · have hc2 := card_CSet_len2_le_one m
    have h1 : ((15 - 2 : ℕ) : ℚ) * (#((CSet m).filter (fun p => p.parts.card = 2)) : ℚ) ≤ (13 : ℕ) := by
      exact_mod_cast (show (15 - 2) * #((CSet m).filter (fun p => p.parts.card = 2)) ≤ 13 by omega)
    have h12 : (1 : ℚ) ≤ ((m : ℚ) / M_lo) ^ 12 := one_le_pow₀ hm_ge1
    calc ((15 - 2 : ℕ) : ℚ) * (#((CSet m).filter (fun p => p.parts.card = 2)) : ℚ)
        ≤ (13 : ℕ) := h1
      _ = ((13 : ℕ) : ℚ) * 1 := (mul_one _).symm
      _ ≤ ((13 : ℕ) : ℚ) * ((m : ℚ) / M_lo) ^ 12 := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
  · refine Finset.sum_le_sum fun r hr => ?_
    rcases Finset.mem_Icc.mp hr with ⟨hr3, hr14⟩
    have hcr := card_CSet_len_r_le_sum4 (by omega : 32 ≤ m) hr3
    have hmul_le : ((15 - r : ℕ) : ℚ) * (#((CSet m).filter (fun p => p.parts.card = r)) : ℚ) ≤
        ∑ A ∈ ({7, 11} : Finset ℕ).powerset,
          if A.card ≤ r - 2 ∧ fsum A + 12 * (r - 2 - A.card) ≤ (r - 2) * m / r then
            ((15 - r : ℕ) : ℚ) * (#(SubLe (r - 2 - A.card) ((r - 2) * m / r - fsum A - 12 * (r - 2 - A.card))) : ℚ)
          else 0 := by
      have hnat := Nat.mul_le_mul_left (15 - r) hcr
      rw [Finset.mul_sum] at hnat
      have hq : (((15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤
          ((∑ A ∈ ({7, 11} : Finset ℕ).powerset,
            (15 - r) * if A.card ≤ r - 2 ∧ fsum A + 12 * (r - 2 - A.card) ≤ (r - 2) * m / r then
              #(SubLe (r - 2 - A.card) ((r - 2) * m / r - fsum A - 12 * (r - 2 - A.card)))
            else 0 : ℕ) : ℚ) := by exact_mod_cast hnat
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero] at hq
      refine hq.trans (le_of_eq (Finset.sum_congr rfl fun A _ => by split_ifs <;> ring))
    refine hmul_le.trans ?_
    -- Expand `({7, 11} : Finset ℕ).powerset` into the 4 explicit subsets `∅, {7}, {11}, {7, 11}`!
    have hpow4 : ({7, 11} : Finset ℕ).powerset = {∅, {7}, {11}, {7, 11}} := by decide
    rw [hpow4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (∅ : Finset ℕ) ≠ {7} by decide, show (∅ : Finset ℕ) ≠ {11} by decide,
      show (∅ : Finset ℕ) ≠ {7, 11} by decide, show ({7} : Finset ℕ) ≠ {11} by decide,
      show ({7} : Finset ℕ) ≠ {7, 11} by decide, show ({11} : Finset ℕ) ≠ {7, 11} by decide,
      or_self, not_false_eq_true]
    have hterm : ∀ (A : Finset ℕ) (aSz aSum : ℕ),
        A.card = aSz → fsum A = aSum → (aSz, aSum) ∈ [(0, 0), (1, 7), (1, 11), (2, 18)] →
        (if A.card ≤ r - 2 ∧ fsum A + 12 * (r - 2 - A.card) ≤ (r - 2) * m / r then
          ((15 - r : ℕ) : ℚ) * (#(SubLe (r - 2 - A.card) ((r - 2) * m / r - fsum A - 12 * (r - 2 - A.card))) : ℚ)
        else 0) ≤ (cf r aSz aSum : ℚ) * ((m : ℚ) / M_lo) ^ 12 := by
      intro A aSz aSum hsz hsu hpair
      rw [hsz, hsu]
      split_ifs with hc
      · rcases hc with ⟨hsz_le, hsum_le⟩
        set jp := r - 2 - aSz
        have hjp12 : jp ≤ 12 := by omega
        -- Extract check from `hchk`!
        unfold checkCeilsCapped at hchk
        have hchk_i := (List.all_eq_true.mp hchk) (r - 3) (List.mem_range.mpr (by omega))
        have hchk_p := (List.all_eq_true.mp hchk_i) (aSz, aSum) hpair
        have hr_eq : r - 3 + 3 = r := by omega
        dsimp only at hchk_p
        rw [hr_eq, if_neg (by omega : ¬ r - 2 < aSz)] at hchk_p
        by_cases hjp0 : jp = 0
        · have hsub1 : #(SubLe jp ((r - 2) * m / r - aSum - 12 * jp)) ≤ 1 := by
            have := factorial_sq_mul_card_SubLe_le 0 ((r - 2) * m / r - aSum - 12 * jp)
            rw [hjp0] at this ⊢; simpa using this
          rw [if_pos (by simp [jp, hjp0]), decide_eq_true_eq] at hchk_p
          have hq1 : ((15 - r : ℕ) : ℚ) * (#(SubLe jp ((r - 2) * m / r - aSum - 12 * jp)) : ℚ) ≤
              (cf r aSz aSum : ℚ) := by
            exact_mod_cast (calc (15 - r) * #(SubLe jp ((r - 2) * m / r - aSum - 12 * jp))
                ≤ (15 - r) * 1 := Nat.mul_le_mul_left _ hsub1
              _ ≤ cf r aSz aSum := by omega)
          have h12 : (1 : ℚ) ≤ ((m : ℚ) / M_lo) ^ 12 := one_le_pow₀ hm_ge1
          nlinarith
        · set B := (r - 2) * m / r - aSum - 12 * jp
          have hrpos : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
          have hMpos : (0 : ℚ) < M_cap := by exact_mod_cast (show 0 < M_cap by omega)
          have hMlo_pos : (0 : ℚ) < M_lo := by exact_mod_cast (show 0 < M_lo by omega)
          have hdiv : ((r - 2) * m / r : ℕ) * r ≤ (r - 2) * m := Nat.div_mul_le_self _ _
          have hpos_num : r * (aSum + 12 * jp) ≤ (r - 2) * M_cap :=
            calc r * (aSum + 12 * jp)
                ≤ r * ((r - 2) * m / r) := Nat.mul_le_mul_left r hsum_le
              _ = ((r - 2) * m / r) * r := mul_comm _ _
              _ ≤ (r - 2) * m := hdiv
              _ ≤ (r - 2) * M_cap := Nat.mul_le_mul_left _ hm2
          have hB_le : (B : ℚ) ≤
              ((((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) / (r * M_cap : ℕ)) * m := by
            have hdivq : (((r - 2) * m / r : ℕ) : ℚ) ≤ ((r - 2 : ℕ) : ℚ) * m / r := by
              rw [le_div_iff₀ hrpos]; exact_mod_cast hdiv
            have hBq : (B : ℚ) = (((r - 2) * m / r : ℕ) : ℚ) - (aSum + 12 * jp : ℕ) := by
              have : B + (aSum + 12 * jp) = (r - 2) * m / r := by omega
              have hq : (B : ℚ) + (aSum + 12 * jp : ℕ) = (((r - 2) * m / r : ℕ) : ℚ) := by exact_mod_cast this
              exact eq_sub_of_add_eq hq
            have h1 : (B : ℚ) ≤ ((r - 2 : ℕ) : ℚ) * m / r - (aSum + 12 * jp : ℕ) :=
              hBq ▸ sub_le_sub_right hdivq _
            have h2 : (aSum + 12 * jp : ℕ) * (m : ℚ) / M_cap ≤ (aSum + 12 * jp : ℕ) := by
              rw [div_le_iff₀ hMpos]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm2) (Nat.cast_nonneg _)
            have hsub_cast : (((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) =
                ((r - 2 : ℕ) : ℚ) * M_cap - (r : ℚ) * (aSum + 12 * jp : ℕ) := by
              have hq : (((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) +
                  (r : ℚ) * (aSum + 12 * jp : ℕ) = ((r - 2 : ℕ) : ℚ) * M_cap := by
                exact_mod_cast Nat.sub_add_cancel hpos_num
              exact eq_sub_of_add_eq hq
            have hcomb : ((r - 2 : ℕ) : ℚ) * m / r - (aSum + 12 * jp : ℕ) * m / M_cap =
                ((((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) / (r * M_cap : ℕ)) * m := by
              rw [hsub_cast]; push_cast; field_simp
            rw [← hcomb]
            exact h1.trans (sub_le_sub_left h2 _)
          have hfact := factorial_sq_mul_card_SubLe_le jp B
          have hfact_q : (jp.factorial * jp.factorial : ℚ) * (#(SubLe jp B) : ℚ) ≤ (B : ℚ) ^ jp := by
            exact_mod_cast hfact
          by_cases hzero : (r - 2) * M_cap = r * (aSum + 12 * jp)
          · have hB0 : B = 0 := by
              have h0 : (B : ℚ) ≤ 0 := by
                have : (r - 2) * M_cap - r * (aSum + 12 * jp) = 0 := by omega
                rw [this] at hB_le; simpa using hB_le
              exact_mod_cast le_antisymm h0 (Nat.cast_nonneg B)
            have hcard0 : #(SubLe jp B) = 0 := hB0 ▸ card_SubLe_zero hjp0
            rw [hcard0]; simp; positivity
          · have hlt_num : r * (aSum + 12 * jp) < (r - 2) * M_cap := by omega
            rw [if_neg (by simp [jp, hjp0]), if_neg (not_le.mpr hlt_num), decide_eq_true_eq] at hchk_p
            have hchk_q : ((15 - r : ℕ) : ℚ) *
                ((((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) ^ jp) * (M_lo : ℚ) ^ jp ≤
                (cf r aSz aSum : ℚ) * ((r * M_cap : ℕ) : ℚ) ^ jp * (jp.factorial * jp.factorial : ℚ) := by
              exact_mod_cast hchk_p
            have hrM_pos : (0 : ℚ) < ((r * M_cap : ℕ) : ℚ) := by
              exact_mod_cast Nat.mul_pos (by omega) (by omega)
            have hfp : (0 : ℚ) < (jp.factorial * jp.factorial : ℚ) := by
              have := Nat.factorial_pos jp; positivity
            have hden_pos : (0 : ℚ) < ((r * M_cap : ℕ) : ℚ) ^ jp * (jp.factorial * jp.factorial : ℚ) :=
              mul_pos (pow_pos hrM_pos jp) hfp
            have hB_pow : (B : ℚ) ^ jp ≤
                (((((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) / (r * M_cap : ℕ)) * m) ^ jp :=
              pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le jp
            have hstep1 : ((15 - r : ℕ) : ℚ) * (#(SubLe jp B) : ℚ) ≤
                (cf r aSz aSum : ℚ) * ((m : ℚ) / M_lo) ^ jp := by
              have hcard_q : (#(SubLe jp B) : ℚ) ≤ (B : ℚ) ^ jp / (jp.factorial * jp.factorial : ℚ) :=
                (le_div_iff₀ hfp).mpr (by linarith)
              calc ((15 - r : ℕ) : ℚ) * (#(SubLe jp B) : ℚ)
                  ≤ ((15 - r : ℕ) : ℚ) * ((B : ℚ) ^ jp / (jp.factorial * jp.factorial : ℚ)) :=
                    mul_le_mul_of_nonneg_left hcard_q (by positivity)
                _ ≤ ((15 - r : ℕ) : ℚ) *
                    ((((((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) / (r * M_cap : ℕ)) * m) ^ jp /
                      (jp.factorial * jp.factorial : ℚ)) := by
                    gcongr
                _ = (((15 - r : ℕ) : ℚ) * ((((r - 2) * M_cap - r * (aSum + 12 * jp) : ℕ) : ℚ) ^ jp) *
                      (M_lo : ℚ) ^ jp /
                      (((r * M_cap : ℕ) : ℚ) ^ jp * (jp.factorial * jp.factorial : ℚ))) *
                    ((m : ℚ) / M_lo) ^ jp := by
                    have hMlo0 : (M_lo : ℚ) ≠ 0 := ne_of_gt hMlo_pos
                    have hrM0 : ((r * M_cap : ℕ) : ℚ) ≠ 0 := ne_of_gt hrM_pos
                    have hf0 : (jp.factorial * jp.factorial : ℚ) ≠ 0 := ne_of_gt hfp
                    rw [mul_pow, div_pow, div_pow]; field_simp
                _ ≤ (cf r aSz aSum : ℚ) * ((m : ℚ) / M_lo) ^ jp := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    rw [div_le_iff₀ hden_pos, ← mul_assoc]; exact hchk_q
            exact hstep1.trans (mul_le_mul_of_nonneg_left (hpow_le jp hjp12) (Nat.cast_nonneg _))
      · positivity
    have h0 := hterm ∅ 0 0 (by decide) (by decide) (by decide)
    have h7 := hterm {7} 1 7 (by decide) (by decide) (by decide)
    have h11 := hterm {11} 1 11 (by decide) (by decide) (by decide)
    have h711 := hterm {7, 11} 2 18 (by decide) (by decide) (by decide)
    linarith

lemma short_sum_le_homog {M_lo : ℕ} (hMlo : 32 ≤ M_lo)
    (cf : ℕ → ℕ → ℕ → ℕ) (hchk : checkCeilsHomog M_lo cf = true)
    {m : ℕ} (hm1 : M_lo ≤ m) :
    ((∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤
      (sumCeils cf : ℚ) * ((m : ℚ) / M_lo) ^ 12 := by
  have hm_ge1 : (1 : ℚ) ≤ (m : ℚ) / M_lo := by
    rw [one_le_div (by exact_mod_cast (show 0 < M_lo by omega) : (0 : ℚ) < M_lo)]; exact_mod_cast hm1
  have hpow_le : ∀ jp ≤ 12, ((m : ℚ) / M_lo) ^ jp ≤ ((m : ℚ) / M_lo) ^ 12 := fun jp hjp =>
    pow_le_pow_right₀ hm_ge1 hjp
  have hIcc : Finset.Icc 2 14 = insert 2 (Finset.Icc 3 14) := by decide
  have h2not : 2 ∉ Finset.Icc 3 14 := by decide
  have hsum_cf : sumCeils cf = 13 + ∑ r ∈ Finset.Icc 3 14,
      (cf r 0 0 + cf r 1 7 + cf r 1 11 + cf r 2 18) := by
    unfold sumCeils
    have hfold : ∀ (L : List ℕ) (f : ℕ → ℕ) (init : ℕ),
        L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := fun L f => by
      induction L with
      | nil => intro init; simp
      | cons a t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hfold, zero_add]
    rfl
  rw [hIcc, Finset.sum_insert h2not, hsum_cf]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ ?_
  · have hc2 := card_CSet_len2_le_one m
    have h1 : ((15 - 2 : ℕ) : ℚ) * (#((CSet m).filter (fun p => p.parts.card = 2)) : ℚ) ≤ (13 : ℕ) := by
      exact_mod_cast (show (15 - 2) * #((CSet m).filter (fun p => p.parts.card = 2)) ≤ 13 by omega)
    have h12 : (1 : ℚ) ≤ ((m : ℚ) / M_lo) ^ 12 := one_le_pow₀ hm_ge1
    calc ((15 - 2 : ℕ) : ℚ) * (#((CSet m).filter (fun p => p.parts.card = 2)) : ℚ)
        ≤ (13 : ℕ) := h1
      _ = ((13 : ℕ) : ℚ) * 1 := (mul_one _).symm
      _ ≤ ((13 : ℕ) : ℚ) * ((m : ℚ) / M_lo) ^ 12 := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
  · refine Finset.sum_le_sum fun r hr => ?_
    rcases Finset.mem_Icc.mp hr with ⟨hr3, hr14⟩
    have hcr := card_CSet_len_r_le_sum4 (by omega : 32 ≤ m) hr3
    have hmul_le : ((15 - r : ℕ) : ℚ) * (#((CSet m).filter (fun p => p.parts.card = r)) : ℚ) ≤
        ∑ A ∈ ({7, 11} : Finset ℕ).powerset,
          if A.card ≤ r - 2 ∧ fsum A + 12 * (r - 2 - A.card) ≤ (r - 2) * m / r then
            ((15 - r : ℕ) : ℚ) * (#(SubLe (r - 2 - A.card) ((r - 2) * m / r - fsum A - 12 * (r - 2 - A.card))) : ℚ)
          else 0 := by
      have hnat := Nat.mul_le_mul_left (15 - r) hcr
      rw [Finset.mul_sum] at hnat
      have hq : (((15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤
          ((∑ A ∈ ({7, 11} : Finset ℕ).powerset,
            (15 - r) * if A.card ≤ r - 2 ∧ fsum A + 12 * (r - 2 - A.card) ≤ (r - 2) * m / r then
              #(SubLe (r - 2 - A.card) ((r - 2) * m / r - fsum A - 12 * (r - 2 - A.card)))
            else 0 : ℕ) : ℚ) := by exact_mod_cast hnat
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero] at hq
      refine hq.trans (le_of_eq (Finset.sum_congr rfl fun A _ => by split_ifs <;> ring))
    refine hmul_le.trans ?_
    have hpow4 : ({7, 11} : Finset ℕ).powerset = {∅, {7}, {11}, {7, 11}} := by decide
    rw [hpow4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (∅ : Finset ℕ) ≠ {7} by decide, show (∅ : Finset ℕ) ≠ {11} by decide,
      show (∅ : Finset ℕ) ≠ {7, 11} by decide, show ({7} : Finset ℕ) ≠ {11} by decide,
      show ({7} : Finset ℕ) ≠ {7, 11} by decide, show ({11} : Finset ℕ) ≠ {7, 11} by decide,
      or_self, not_false_eq_true]
    have hterm : ∀ (A : Finset ℕ) (aSz aSum : ℕ),
        A.card = aSz → fsum A = aSum → (aSz, aSum) ∈ [(0, 0), (1, 7), (1, 11), (2, 18)] →
        (if A.card ≤ r - 2 ∧ fsum A + 12 * (r - 2 - A.card) ≤ (r - 2) * m / r then
          ((15 - r : ℕ) : ℚ) * (#(SubLe (r - 2 - A.card) ((r - 2) * m / r - fsum A - 12 * (r - 2 - A.card))) : ℚ)
        else 0) ≤ (cf r aSz aSum : ℚ) * ((m : ℚ) / M_lo) ^ 12 := by
      intro A aSz aSum hsz hsu hpair
      rw [hsz, hsu]
      split_ifs with hc
      · rcases hc with ⟨hsz_le, hsum_le⟩
        set jp := r - 2 - aSz
        have hjp12 : jp ≤ 12 := by omega
        unfold checkCeilsHomog at hchk
        have hchk_i := (List.all_eq_true.mp hchk) (r - 3) (List.mem_range.mpr (by omega))
        have hchk_p := (List.all_eq_true.mp hchk_i) (aSz, aSum) hpair
        have hr_eq : r - 3 + 3 = r := by omega
        dsimp only at hchk_p
        rw [hr_eq, if_neg (by omega : ¬ r - 2 < aSz)] at hchk_p
        by_cases hjp0 : jp = 0
        · have hsub1 : #(SubLe jp ((r - 2) * m / r - aSum - 12 * jp)) ≤ 1 := by
            have := factorial_sq_mul_card_SubLe_le 0 ((r - 2) * m / r - aSum - 12 * jp)
            rw [hjp0] at this ⊢; simpa using this
          rw [if_pos (by simp [jp, hjp0]), decide_eq_true_eq] at hchk_p
          have hq1 : ((15 - r : ℕ) : ℚ) * (#(SubLe jp ((r - 2) * m / r - aSum - 12 * jp)) : ℚ) ≤
              (cf r aSz aSum : ℚ) := by
            exact_mod_cast (calc (15 - r) * #(SubLe jp ((r - 2) * m / r - aSum - 12 * jp))
                ≤ (15 - r) * 1 := Nat.mul_le_mul_left _ hsub1
              _ ≤ cf r aSz aSum := by omega)
          have h12 : (1 : ℚ) ≤ ((m : ℚ) / M_lo) ^ 12 := one_le_pow₀ hm_ge1
          nlinarith
        · set B := (r - 2) * m / r - aSum - 12 * jp
          have hrpos : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
          have hMlo_pos : (0 : ℚ) < M_lo := by exact_mod_cast (show 0 < M_lo by omega)
          have hB_le : (B : ℚ) ≤ (((r - 2 : ℕ) : ℚ) / r) * m := by
            have hdiv : ((r - 2) * m / r : ℕ) * r ≤ (r - 2) * m := Nat.div_mul_le_self _ _
            have hle_div : B ≤ (r - 2) * m / r := by omega
            have h1 : (B : ℚ) * r ≤ ((r - 2 : ℕ) : ℚ) * m := by exact_mod_cast (by nlinarith : B * r ≤ (r - 2) * m)
            rw [div_mul_eq_mul_div, le_div_iff₀ hrpos]; exact h1
          have hfact := factorial_sq_mul_card_SubLe_le jp B
          have hfact_q : (jp.factorial * jp.factorial : ℚ) * (#(SubLe jp B) : ℚ) ≤ (B : ℚ) ^ jp := by
            exact_mod_cast hfact
          rw [if_neg (by simp [jp, hjp0]), decide_eq_true_eq] at hchk_p
          have hchk_q : ((15 - r : ℕ) : ℚ) * ((r - 2 : ℕ) : ℚ) ^ jp * (M_lo : ℚ) ^ jp ≤
              (cf r aSz aSum : ℚ) * (r : ℚ) ^ jp * (jp.factorial * jp.factorial : ℚ) := by
            exact_mod_cast hchk_p
          have hfp : (0 : ℚ) < (jp.factorial * jp.factorial : ℚ) := by
            have := Nat.factorial_pos jp; positivity
          have hden_pos : (0 : ℚ) < (r : ℚ) ^ jp * (jp.factorial * jp.factorial : ℚ) :=
            mul_pos (pow_pos hrpos jp) hfp
          have hB_pow : (B : ℚ) ^ jp ≤ ((((r - 2 : ℕ) : ℚ) / r) * m) ^ jp :=
            pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le jp
          have hstep1 : ((15 - r : ℕ) : ℚ) * (#(SubLe jp B) : ℚ) ≤
              (cf r aSz aSum : ℚ) * ((m : ℚ) / M_lo) ^ jp := by
            have hcard_q : (#(SubLe jp B) : ℚ) ≤ (B : ℚ) ^ jp / (jp.factorial * jp.factorial : ℚ) :=
              (le_div_iff₀ hfp).mpr (by linarith)
            calc ((15 - r : ℕ) : ℚ) * (#(SubLe jp B) : ℚ)
                ≤ ((15 - r : ℕ) : ℚ) * ((B : ℚ) ^ jp / (jp.factorial * jp.factorial : ℚ)) :=
                  mul_le_mul_of_nonneg_left hcard_q (by positivity)
              _ ≤ ((15 - r : ℕ) : ℚ) *
                  (((((r - 2 : ℕ) : ℚ) / r) * m) ^ jp / (jp.factorial * jp.factorial : ℚ)) := by
                  gcongr
              _ = (((15 - r : ℕ) : ℚ) * ((r - 2 : ℕ) : ℚ) ^ jp * (M_lo : ℚ) ^ jp /
                    ((r : ℚ) ^ jp * (jp.factorial * jp.factorial : ℚ))) *
                  ((m : ℚ) / M_lo) ^ jp := by
                  have hMlo0 : (M_lo : ℚ) ≠ 0 := ne_of_gt hMlo_pos
                  have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hrpos
                  have hf0 : (jp.factorial * jp.factorial : ℚ) ≠ 0 := ne_of_gt hfp
                  rw [mul_pow, div_pow, div_pow]; field_simp
              _ ≤ (cf r aSz aSum : ℚ) * ((m : ℚ) / M_lo) ^ jp := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  rw [div_le_iff₀ hden_pos, ← mul_assoc]; exact hchk_q
          exact hstep1.trans (mul_le_mul_of_nonneg_left (hpow_le jp hjp12) (Nat.cast_nonneg _))
      · positivity
    have h0 := hterm ∅ 0 0 (by decide) (by decide) (by decide)
    have h7 := hterm {7} 1 7 (by decide) (by decide) (by decide)
    have h11 := hterm {11} 1 11 (by decide) (by decide) (by decide)
    have h711 := hterm {7, 11} 2 18 (by decide) (by decide) (by decide)
    linarith

/-! ### Section 5: Two-Exponential Bridge (`1000 ≤ m ≤ 2400`) via `euler_divisor_sum_D` -/

lemma exp_lower_bound_of_divisor_sum {r L0 : ℚ} (hr : 0 < r) (hL0 : 0 ≤ L0)
    {B M0 M1 : ℕ} (hB : B ≤ M0)
    (hbase : ∀ k, M0 - B ≤ k → k ≤ M0 → L0 * r ^ (k - (M0 - B)) ≤ (D k : ℚ))
    (hdiv : (M1 : ℚ) ≤ ∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * r⁻¹ ^ s) :
    ∀ m, M0 - B ≤ m → m ≤ M1 → L0 * r ^ (m - (M0 - B)) ≤ (D m : ℚ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hm2
    by_cases hle : m ≤ M0
    · exact hbase m hm1 hle
    · push Not at hle
      have hm_pos : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
      have heul : (m : ℚ) * (D m : ℚ) = ∑ s ∈ Finset.Icc 1 m, (sigmaOdd s : ℚ) * (D (m - s) : ℚ) := by
        exact_mod_cast euler_divisor_sum_D m
      have hsub : Finset.Icc 1 B ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right (by omega)
      have hge_sum : ∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * (D (m - s) : ℚ) ≤ (m : ℚ) * (D m : ℚ) := by
        rw [heul]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => by positivity
      have hih_sum : ∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * (L0 * r ^ (m - s - (M0 - B))) ≤
          ∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * (D (m - s) : ℚ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hsB⟩
        exact mul_le_mul_of_nonneg_left (ih (m - s) (by omega) (by omega) (by omega)) (by positivity)
      have hfactor : ∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * (L0 * r ^ (m - s - (M0 - B))) =
          L0 * r ^ (m - (M0 - B)) * ∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * r⁻¹ ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hsB⟩
        have hexp : m - (M0 - B) = (m - s - (M0 - B)) + s := by omega
        have hrne : r ≠ 0 := ne_of_gt hr
        rw [hexp, pow_add, inv_pow]
        field_simp
      have hmul : (m : ℚ) * (L0 * r ^ (m - (M0 - B))) ≤ (m : ℚ) * (D m : ℚ) := by
        have hmM1 : (m : ℚ) ≤ M1 := by exact_mod_cast hm2
        calc (m : ℚ) * (L0 * r ^ (m - (M0 - B)))
            ≤ (M1 : ℚ) * (L0 * r ^ (m - (M0 - B))) := by
              exact mul_le_mul_of_nonneg_right hmM1 (by positivity)
          _ ≤ (∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * r⁻¹ ^ s) * (L0 * r ^ (m - (M0 - B))) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = L0 * r ^ (m - (M0 - B)) * ∑ s ∈ Finset.Icc 1 B, (sigmaOdd s : ℚ) * r⁻¹ ^ s := by ring
          _ ≤ (m : ℚ) * (D m : ℚ) := by linarith
      exact le_of_mul_le_mul_left hmul hm_pos

/-- Binary exponentiation (depth 10, zero `maxRecDepth` / `exponentiation.threshold`). -/
def bpowAux (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    let h := bpowAux a fuel (n / 2)
    if n % 2 = 0 then h * h else h * h * a

lemma bpowAux_eq (a : ℕ) : ∀ fuel n, n < 2 ^ fuel → bpowAux a fuel n = a ^ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn; have : n = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro n hn
    simp only [bpowAux]
    have hlt : n / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      omega
    rw [ih (n / 2) hlt]
    split_ifs with hev
    · have : n = n / 2 + n / 2 := by omega
      conv_rhs => rw [this, pow_add]
    · have : n = n / 2 + n / 2 + 1 := by omega
      conv_rhs => rw [this, pow_succ, pow_add]

def bpow10 (a n : ℕ) : ℕ := bpowAux a 10 n

lemma bpow10_eq (a : ℕ) {n : ℕ} (hn : n < 1024) : bpow10 a n = a ^ n :=
  bpowAux_eq a 10 n (by omega)

/-- Depth-`d` binary-tree range sum over `[lo, lo + 2^d)`. -/
def sumTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => sumTree f d lo + sumTree f d (lo + (1 <<< d))

lemma sumTree_eq (f : ℕ → ℕ) : ∀ d lo,
    sumTree f d lo = ∑ i ∈ Finset.range (1 <<< d), f (lo + i) := by
  intro d
  induction d with
  | zero => intro lo; simp [sumTree]
  | succ d ih =>
    intro lo
    simp only [sumTree, ih]
    have hsh : (1 <<< (d + 1) : ℕ) = (1 <<< d) + (1 <<< d) := by
      simp only [Nat.shiftLeft_eq, one_mul, pow_succ]; ring
    rw [hsh, Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun i _ => by congr 1; omega

/-- Depth-7 exact `sigmaOdd s` for all `1 ≤ s ≤ 256`. -/
def sigmaOddTree (s : ℕ) : ℕ :=
  sumTree (fun k =>
    let d := 2 * k + 1
    if d ≤ s && s % d == 0 then d else 0) 7 0

lemma sigmaOddTree_eq {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 256) :
    sigmaOddTree s = sigmaOdd s := by
  unfold sigmaOddTree sigmaOdd
  rw [sumTree_eq]
  have h128 : (1 <<< 7 : ℕ) = 128 := rfl
  rw [h128]
  simp only [zero_add]
  have hite : ∀ k : ℕ, (if (2 * k + 1 ≤ s && s % (2 * k + 1) == 0) = true then 2 * k + 1 else 0) =
      if 2 * k + 1 ≤ s ∧ (2 * k + 1) ∣ s then 2 * k + 1 else 0 := fun k => by
    have hiff : (2 * k + 1 ≤ s && s % (2 * k + 1) == 0) = true ↔ 2 * k + 1 ≤ s ∧ (2 * k + 1) ∣ s := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
    by_cases h : 2 * k + 1 ≤ s ∧ (2 * k + 1) ∣ s
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [Finset.sum_congr rfl fun k _ => hite k, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => 2 * k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hle, hdvd⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, ⟨k, rfl⟩⟩
  · intro k1 _ k2 _ heq; omega
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdv, k, rfl⟩
    rcases Nat.mem_divisors.mp hdv with ⟨hdvd, _⟩
    have hle : 2 * k + 1 ≤ s := Nat.le_of_dvd (by omega) hdvd
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle, hdvd⟩, rfl⟩
  · intro _ _; rfl

/-- Depth-18 exact `∑ s ∈ Icc 1 B, sigmaOdd s * num^s * den^(B - s)` for `B ≤ 255`. -/
def divSumTree (num den B : ℕ) : ℕ :=
  sumTree (fun s =>
    if 1 ≤ s && s ≤ B then sigmaOddTree s * bpow10 num s * bpow10 den (B - s) else 0) 8 0

lemma divSumTree_eq (num den : ℕ) {B : ℕ} (hB : B ≤ 255) :
    divSumTree num den B = ∑ s ∈ Finset.Icc 1 B, sigmaOdd s * num ^ s * den ^ (B - s) := by
  unfold divSumTree
  rw [sumTree_eq]
  have h256 : (1 <<< 8 : ℕ) = 256 := rfl
  rw [h256]
  simp only [zero_add, Bool.and_eq_true, decide_eq_true_eq]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range 256).filter (fun s => 1 ≤ s ∧ s ≤ B) = Finset.Icc 1 B := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt]
  refine Finset.sum_congr rfl fun s hs => ?_
  rcases Finset.mem_Icc.mp hs with ⟨hs1, hsB⟩
  rw [sigmaOddTree_eq hs1 (by omega), bpow10_eq num (by omega), bpow10_eq den (by omega)]

private def E280 : ℕ := 280
private def E410 : ℕ := 410
private def E630 : ℕ := 630

private theorem chk_divSum_180 : 1450 * bpow10 1023 180 ≤ divSumTree 1000 1023 180 := by decide
private theorem chk_divSum_220 : 2400 * bpow10 1016 220 ≤ divSumTree 1000 1016 220 := by decide

lemma exp1_lower_bound {m : ℕ} (hm1 : 820 ≤ m) (hm2 : m ≤ 1450) :
    (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ (m - 820) ≤ (D m : ℚ) := by
  have hbase_d : ∀ d, d ≤ 180 → (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ d ≤ (D (820 + d) : ℚ) := by
    intro d
    induction d with
    | zero => intro _; rw [pow_zero, mul_one, Nat.add_zero]
    | succ d ih =>
      intro hd
      have hg := D_growth_821_1000 (m := 820 + d + 1) (by omega) (by omega)
      have hsub1 : 820 + d + 1 - 1 = 820 + d := by omega
      rw [hsub1] at hg
      have hgq : (1023 / 1000 : ℚ) * (D (820 + d) : ℚ) ≤ (D (820 + d + 1) : ℚ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℚ) < 1000)]
        have : (1023 : ℚ) * (D (820 + d) : ℚ) ≤ (1000 : ℚ) * (D (820 + d + 1) : ℚ) := by exact_mod_cast hg
        linarith
      have hih := ih (by omega)
      calc (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ (d + 1)
          = (1023 / 1000 : ℚ) * ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ d) := by rw [pow_succ]; ring
        _ ≤ (1023 / 1000 : ℚ) * (D (820 + d) : ℚ) := mul_le_mul_of_nonneg_left hih (by norm_num)
        _ ≤ (D (820 + d + 1) : ℚ) := hgq
  have hbase : ∀ k, 820 ≤ k → k ≤ 1000 → (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ (k - 820) ≤ (D k : ℚ) := by
    intro k hk1 hk2
    have h := hbase_d (k - 820) (by omega)
    have hD : D (820 + (k - 820)) = D k := congr_arg D (by omega)
    rw [hD] at h
    exact h
  have hdiv : (1450 : ℚ) ≤ ∑ s ∈ Finset.Icc 1 180, (sigmaOdd s : ℚ) * (1023 / 1000 : ℚ)⁻¹ ^ s := by
    have hnat := chk_divSum_180
    rw [bpow10_eq 1023 (by omega), divSumTree_eq 1000 1023 (by omega)] at hnat
    have hq : (1450 : ℚ) * (1023 : ℚ) ^ 180 ≤
        ∑ s ∈ Finset.Icc 1 180, (sigmaOdd s : ℚ) * (1000 : ℚ) ^ s * (1023 : ℚ) ^ (180 - s) := by
      exact_mod_cast hnat
    have hden : (0 : ℚ) < (1023 : ℚ) ^ 180 := pow_pos (by norm_num) 180
    rw [← mul_le_mul_iff_left₀ hden, Finset.sum_mul]
    refine hq.trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))
    have hs180 : s ≤ 180 := (Finset.mem_Icc.mp hs).2
    have hexp : (1023 : ℚ) ^ 180 = (1023 : ℚ) ^ s * (1023 : ℚ) ^ (180 - s) := by
      rw [← pow_add]; congr 1; omega
    have hne : (1023 : ℚ) ^ s ≠ 0 := ne_of_gt (pow_pos (by norm_num) s)
    rw [inv_div, div_pow, hexp]; field_simp
  exact exp_lower_bound_of_divisor_sum (B := 180) (M0 := 1000) (M1 := 1450)
    (by norm_num) (Nat.cast_nonneg _) (by omega) hbase hdiv m hm1 hm2

lemma exp2_lower_bound {m : ℕ} (hm1 : 1230 ≤ m) (hm2 : m ≤ 2400) :
    ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1016 / 1000 : ℚ) ^ (m - 1230) ≤ (D m : ℚ) := by
  have hE410 : E410 = 410 := rfl
  have hL0_nonneg : 0 ≤ (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) E410)
  have hbase : ∀ k, 1230 ≤ k → k ≤ 1450 →
      ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1016 / 1000 : ℚ) ^ (k - 1230) ≤ (D k : ℚ) := by
    intro k hk1 hk2
    have h1 := exp1_lower_bound (m := k) (by omega) hk2
    have hpow : (1016 / 1000 : ℚ) ^ (k - 1230) ≤ (1023 / 1000 : ℚ) ^ (k - 1230) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hexp : k - 820 = E410 + (k - 1230) := by omega
    calc ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1016 / 1000 : ℚ) ^ (k - 1230)
        ≤ ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1023 / 1000 : ℚ) ^ (k - 1230) :=
          mul_le_mul_of_nonneg_left hpow hL0_nonneg
      _ = (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ (k - 820) := by rw [hexp, pow_add]; ring
      _ ≤ (D k : ℚ) := h1
  have hdiv : (2400 : ℚ) ≤ ∑ s ∈ Finset.Icc 1 220, (sigmaOdd s : ℚ) * (1016 / 1000 : ℚ)⁻¹ ^ s := by
    have hnat := chk_divSum_220
    rw [bpow10_eq 1016 (by omega), divSumTree_eq 1000 1016 (by omega)] at hnat
    have hq : (2400 : ℚ) * (1016 : ℚ) ^ 220 ≤
        ∑ s ∈ Finset.Icc 1 220, (sigmaOdd s : ℚ) * (1000 : ℚ) ^ s * (1016 : ℚ) ^ (220 - s) := by
      exact_mod_cast hnat
    have hden : (0 : ℚ) < (1016 : ℚ) ^ 220 := pow_pos (by norm_num) 220
    rw [← mul_le_mul_iff_left₀ hden, Finset.sum_mul]
    refine hq.trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))
    have hs220 : s ≤ 220 := (Finset.mem_Icc.mp hs).2
    have hexp : (1016 : ℚ) ^ 220 = (1016 : ℚ) ^ s * (1016 : ℚ) ^ (220 - s) := by
      rw [← pow_add]; congr 1; omega
    have hne : (1016 : ℚ) ^ s ≠ 0 := ne_of_gt (pow_pos (by norm_num) s)
    rw [inv_div, div_pow, hexp]; field_simp
  exact exp_lower_bound_of_divisor_sum (B := 220) (M0 := 1450) (M1 := 2400)
    (by norm_num) hL0_nonneg (by omega) hbase hdiv m hm1 hm2

lemma pow12_le_exp_of_step {M_lo : ℕ} (hM : 1 ≤ M_lo) {r : ℚ}
    (hstep : ((M_lo + 1 : ℚ) / M_lo) ^ 12 ≤ r) :
    ∀ m, M_lo ≤ m → ((m : ℚ) / M_lo) ^ 12 ≤ r ^ (m - M_lo) := by
  have hMpos : (0 : ℚ) < M_lo := by exact_mod_cast (show 0 < M_lo by omega)
  have hr0 : 0 ≤ r := le_trans (by positivity) hstep
  have hpow_d : ∀ d : ℕ, (((M_lo + d : ℕ) : ℚ) / M_lo) ^ 12 ≤ r ^ d := by
    intro d
    induction d with
    | zero =>
      have hM0 : (M_lo : ℚ) ≠ 0 := ne_of_gt hMpos
      simp [div_self hM0]
    | succ d ih =>
      have hMd_pos : (0 : ℚ) < (M_lo : ℚ) + d := by positivity
      have hle_ratio : ((M_lo + d + 1 : ℚ) / (M_lo + d)) ≤ (M_lo + 1 : ℚ) / M_lo := by
        rw [div_le_div_iff₀ hMd_pos hMpos]
        nlinarith
      have h12 : ((M_lo + d + 1 : ℚ) / (M_lo + d)) ^ 12 ≤ r :=
        (pow_le_pow_left₀ (by positivity) hle_ratio 12).trans hstep
      have hM0 : (M_lo : ℚ) ≠ 0 := ne_of_gt hMpos
      have hMd0 : (M_lo : ℚ) + d ≠ 0 := ne_of_gt hMd_pos
      have hsplit : (((M_lo + (d + 1) : ℕ) : ℚ) / M_lo) ^ 12 =
          (((M_lo + d : ℕ) : ℚ) / M_lo) ^ 12 * ((M_lo + d + 1 : ℚ) / (M_lo + d)) ^ 12 := by
        push_cast; rw [← mul_pow]; congr 1; field_simp; ring
      rw [hsplit, pow_succ r d]
      exact mul_le_mul ih h12 (by positivity) (pow_nonneg hr0 d)
  intro m hm
  have h := hpow_d (m - M_lo)
  have hadd : M_lo + (m - M_lo) = m := by omega
  rwa [hadd] at h

private theorem chk_end_1000 :
    12 * 1024 * 200866177255968767 * bpow10 1000 180 ≤ getD 820 * bpow10 1023 180 := by decide
private theorem chk_end_1100 :
    12 * 1024 * 942411014883011042 * bpow10 1000 280 ≤ getD 820 * bpow10 1023 280 := by decide
private theorem chk_end_1450 :
    12 * 1024 * 89887381696791436643 * bpow10 1000 630 ≤
      getD 820 * bpow10 1023 410 * bpow10 1016 220 := by decide

private theorem chk_step_1000 : 1001 ^ 12 * 1000 ≤ 1023 * 1000 ^ 12 := by decide
private theorem chk_step_1100 : 1101 ^ 12 * 1000 ≤ 1023 * 1100 ^ 12 := by decide
private theorem chk_step_1450 : 1451 ^ 12 * 1000 ≤ 1016 * 1450 ^ 12 := by decide

lemma U10_ratio_1000_1100 {m : ℕ} (hm1 : 1000 ≤ m) (hm2 : m ≤ 1100) :
    12 * (U10 m - U10 (m - 1)) ≤ U10 m := by
  refine U10_ratio_of_short_le_D (by omega) ?_
  suffices hq : (12 * 1024 : ℚ) *
      ((∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤ (D m : ℚ) by
    exact_mod_cast hq
  have hs := short_sum_le_capped (by omega) (by omega) ceil1000 chk_ceil1000 hm1 hm2
  rw [chk_tot1000] at hs
  have hstep : ((1000 + 1 : ℚ) / 1000) ^ 12 ≤ 1023 / 1000 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast chk_step_1000
  have hpow := pow12_le_exp_of_step (M_lo := 1000) (by omega) hstep m hm1
  have hend : (12 * 1024 : ℚ) * (200866177255968767 : ℚ) ≤ (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ 180 := by
    have hnat := chk_end_1000
    rw [getD_eq_D 820 (by omega), bpow10_eq 1000 (by omega), bpow10_eq 1023 (by omega)] at hnat
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 1000) 180)]
    exact_mod_cast hnat
  have hexp := exp1_lower_bound (m := m) (by omega) (by omega)
  have hsub : m - 820 = 180 + (m - 1000) := by omega
  calc (12 * 1024 : ℚ) * _
      ≤ (12 * 1024 : ℚ) * ((200866177255968767 : ℚ) * ((m : ℚ) / 1000) ^ 12) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = ((12 * 1024 : ℚ) * (200866177255968767 : ℚ)) * ((m : ℚ) / 1000) ^ 12 := by ring
    _ ≤ ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ 180) * (1023 / 1000 : ℚ) ^ (m - 1000) :=
        mul_le_mul hend hpow (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) 180))
    _ = (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ (m - 820) := by rw [hsub, pow_add]; ring
    _ ≤ (D m : ℚ) := hexp

lemma U10_ratio_1100_1450 {m : ℕ} (hm1 : 1100 ≤ m) (hm2 : m ≤ 1450) :
    12 * (U10 m - U10 (m - 1)) ≤ U10 m := by
  refine U10_ratio_of_short_le_D (by omega) ?_
  suffices hq : (12 * 1024 : ℚ) *
      ((∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤ (D m : ℚ) by
    exact_mod_cast hq
  have hE280 : E280 = 280 := rfl
  have hs := short_sum_le_capped (by omega) (by omega) ceil1100 chk_ceil1100 hm1 hm2
  rw [chk_tot1100] at hs
  have hstep : ((1100 + 1 : ℚ) / 1100) ^ 12 ≤ 1023 / 1000 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast chk_step_1100
  have hpow := pow12_le_exp_of_step (M_lo := 1100) (by omega) hstep m hm1
  have hend : (12 * 1024 : ℚ) * (942411014883011042 : ℚ) ≤ (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E280 := by
    have hnat := chk_end_1100
    rw [getD_eq_D 820 (by omega), bpow10_eq 1000 (by omega), bpow10_eq 1023 (by omega), ← hE280] at hnat
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 1000) E280)]
    exact_mod_cast hnat
  have hexp := exp1_lower_bound (m := m) (by omega) hm2
  have hsub : m - 820 = E280 + (m - 1100) := by omega
  calc (12 * 1024 : ℚ) * _
      ≤ (12 * 1024 : ℚ) * ((942411014883011042 : ℚ) * ((m : ℚ) / 1100) ^ 12) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = ((12 * 1024 : ℚ) * (942411014883011042 : ℚ)) * ((m : ℚ) / 1100) ^ 12 := by ring
    _ ≤ ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E280) * (1023 / 1000 : ℚ) ^ (m - 1100) :=
        mul_le_mul hend hpow (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) E280))
    _ = (D 820 : ℚ) * (1023 / 1000 : ℚ) ^ (m - 820) := by rw [hsub, pow_add]; ring
    _ ≤ (D m : ℚ) := hexp

lemma U10_ratio_1450_2400 {m : ℕ} (hm1 : 1450 ≤ m) (hm2 : m ≤ 2400) :
    12 * (U10 m - U10 (m - 1)) ≤ U10 m := by
  refine U10_ratio_of_short_le_D (by omega) ?_
  suffices hq : (12 * 1024 : ℚ) *
      ((∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤ (D m : ℚ) by
    exact_mod_cast hq
  have hE410 : E410 = 410 := rfl
  have hE630 : E630 = 630 := rfl
  have hs := short_sum_le_homog (by omega) ceil1450 chk_ceil1450 hm1
  rw [chk_tot1450] at hs
  have hstep : ((1450 + 1 : ℚ) / 1450) ^ 12 ≤ 1016 / 1000 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast chk_step_1450
  have hpow := pow12_le_exp_of_step (M_lo := 1450) (by omega) hstep m hm1
  have hend : (12 * 1024 : ℚ) * (89887381696791436643 : ℚ) ≤
      ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1016 / 1000 : ℚ) ^ 220 := by
    have hnat := chk_end_1450
    rw [getD_eq_D 820 (by omega), bpow10_eq 1000 (by omega), bpow10_eq 1023 (by omega),
      bpow10_eq 1016 (by omega), ← hE410, ← hE630] at hnat
    have hq : (12 * 1024 * 89887381696791436643 : ℚ) * (1000 : ℚ) ^ E630 ≤
        (D 820 : ℚ) * (1023 : ℚ) ^ E410 * (1016 : ℚ) ^ 220 := by exact_mod_cast hnat
    have h630 : (1000 : ℚ) ^ E630 = (1000 : ℚ) ^ E410 * (1000 : ℚ) ^ 220 := by
      rw [← pow_add, show E630 = E410 + 220 from rfl]
    have hp410 : (0 : ℚ) < (1000 : ℚ) ^ E410 := pow_pos (by norm_num) E410
    have hp220 : (0 : ℚ) < (1000 : ℚ) ^ 220 := pow_pos (by norm_num) 220
    have hden : (0 : ℚ) < (1000 : ℚ) ^ E410 * (1000 : ℚ) ^ 220 := mul_pos hp410 hp220
    rw [div_pow, div_pow, ← mul_le_mul_iff_left₀ hden]
    have hL : (12 * 1024 : ℚ) * (89887381696791436643 : ℚ) * ((1000 : ℚ) ^ E410 * (1000 : ℚ) ^ 220) =
        (12 * 1024 * 89887381696791436643 : ℚ) * (1000 : ℚ) ^ E630 := by rw [h630]
    have hR : ∀ x : ℚ,
        (x * ((1023 : ℚ) ^ E410 / (1000 : ℚ) ^ E410) * ((1016 : ℚ) ^ 220 / (1000 : ℚ) ^ 220)) *
          ((1000 : ℚ) ^ E410 * (1000 : ℚ) ^ 220) =
        x * (1023 : ℚ) ^ E410 * (1016 : ℚ) ^ 220 := by
      intro x
      have h1 : (1000 : ℚ) ^ E410 ≠ 0 := ne_of_gt hp410
      have h2 : (1000 : ℚ) ^ 220 ≠ 0 := ne_of_gt hp220
      field_simp
    rw [hL, hR (D 820 : ℚ)]
    exact hq
  have hexp := exp2_lower_bound (m := m) (by omega) hm2
  have hsub : m - 1230 = 220 + (m - 1450) := by omega
  have hL0_nn : 0 ≤ ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1016 / 1000 : ℚ) ^ 220 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) E410)) (pow_nonneg (by norm_num) 220)
  calc (12 * 1024 : ℚ) * _
      ≤ (12 * 1024 : ℚ) * ((89887381696791436643 : ℚ) * ((m : ℚ) / 1450) ^ 12) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = ((12 * 1024 : ℚ) * (89887381696791436643 : ℚ)) * ((m : ℚ) / 1450) ^ 12 := by ring
    _ ≤ (((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1016 / 1000 : ℚ) ^ 220) * (1016 / 1000 : ℚ) ^ (m - 1450) :=
        mul_le_mul hend hpow (by positivity) hL0_nn
    _ = ((D 820 : ℚ) * (1023 / 1000 : ℚ) ^ E410) * (1016 / 1000 : ℚ) ^ (m - 1230) := by rw [hsub, pow_add]; ring
    _ ≤ (D m : ℚ) := hexp

/-! ### Section 6: Simplex `k = 33` Tail (`m ≥ 2400`) -/

def OLe (k m : ℕ) : ℕ := #(Nat.Partition.restricted m (fun x => Odd x ∧ x ≤ 2 * k + 1))

lemma OLe_mono (k : ℕ) {a b : ℕ} (hab : a ≤ b) : OLe k a ≤ OLe k b := by
  unfold OLe
  refine Finset.card_le_card_of_injOn
    (fun p => ⟨p.parts + Multiset.replicate (b - a) 1,
      by intro x hx; rcases Multiset.mem_add.mp hx with h1 | h2
         · exact p.parts_pos h1
         · rw [Multiset.mem_replicate] at h2; omega,
      by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum]; omega⟩) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, mem_restricted_iff] at hp ⊢
    intro x hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · exact hp x h1
    · rw [Multiset.mem_replicate] at h2; rcases h2 with ⟨_, rfl⟩; exact ⟨odd_one, by omega⟩
  · intro p1 _ p2 _ heq
    have hp : p1.parts + Multiset.replicate (b - a) 1 = p2.parts + Multiset.replicate (b - a) 1 :=
      congr_arg Nat.Partition.parts heq
    ext : 1; exact add_right_cancel hp

lemma OLe_succ_eq (k m : ℕ) :
    OLe (k + 1) m = ∑ c ∈ Finset.range (m / (2 * k + 3) + 1), OLe k (m - c * (2 * k + 3)) := by
  set p := 2 * k + 3
  unfold OLe
  have hmaps : ∀ q ∈ Nat.Partition.restricted m (fun x => Odd x ∧ x ≤ 2 * (k + 1) + 1),
      q.parts.count p ∈ Finset.range (m / p + 1) := by
    intro q _
    rw [Finset.mem_range]
    have hle : q.parts.count p * p ≤ m := by
      have hrep : Multiset.replicate (q.parts.count p) p ≤ q.parts :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hrep
      have hs := congr_arg Multiset.sum hr
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum] at hs; omega
    have := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr hle
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc_le : c * p ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
  refine Finset.card_bij (fun q hq => ⟨q.parts - Multiset.replicate c p,
    by intro x hx; exact q.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
    by
      have hcnt : q.parts.count p = c := (Finset.mem_filter.mp hq).2
      have hle : Multiset.replicate c p ≤ q.parts :=
        Multiset.le_count_iff_replicate_le.mp (le_of_eq hcnt.symm)
      have hs := congr_arg Multiset.sum (Multiset.sub_add_cancel hle)
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum] at hs; omega⟩) ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqR, hcnt⟩
    rw [mem_restricted_iff]; intro x hx
    have hxR := mem_restricted_iff.mp hqR x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    have hnep : x ≠ p := by
      intro hxp; subst hxp
      have h0 : (q.parts - Multiset.replicate c p).count p = 0 := by
        rw [Multiset.count_sub, Multiset.count_replicate_self, hcnt]; omega
      exact (Multiset.count_pos.mpr hx).ne' h0
    rcases hxR.1 with ⟨t, ht⟩
    exact ⟨⟨t, ht⟩, by omega⟩
  · intro q1 h1 q2 h2 heq
    have hle1 : Multiset.replicate c p ≤ q1.parts :=
      Multiset.le_count_iff_replicate_le.mp (le_of_eq (Finset.mem_filter.mp h1).2.symm)
    have hle2 : Multiset.replicate c p ≤ q2.parts :=
      Multiset.le_count_iff_replicate_le.mp (le_of_eq (Finset.mem_filter.mp h2).2.symm)
    have hp : q1.parts - Multiset.replicate c p = q2.parts - Multiset.replicate c p :=
      congr_arg Nat.Partition.parts heq
    ext : 1; rw [← Multiset.sub_add_cancel hle1, ← Multiset.sub_add_cancel hle2, hp]
  · intro r hr
    refine ⟨⟨r.parts + Multiset.replicate c p,
      by intro x hx; rcases Multiset.mem_add.mp hx with h1 | h2
         · exact r.parts_pos h1
         · rw [Multiset.mem_replicate] at h2; omega,
      by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, r.parts_sum]; omega⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨mem_restricted_iff.mpr fun x hx => ?_, ?_⟩
      · rcases Multiset.mem_add.mp hx with h1 | h2
        · have := mem_restricted_iff.mp hr x h1; exact ⟨this.1, by omega⟩
        · rw [Multiset.mem_replicate] at h2; rcases h2 with ⟨_, rfl⟩; exact ⟨⟨k + 1, by omega⟩, by omega⟩
      · have h0 : r.parts.count p = 0 := Multiset.count_eq_zero.mpr fun hp => by
          have := (mem_restricted_iff.mp hr p hp).2; omega
        rw [Multiset.count_add, Multiset.count_replicate_self, h0, zero_add]
    · ext : 1; simp

def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 3) * oddDoubleFact k

lemma simplex_choose_le_OLe (k : ℕ) :
    ∀ m : ℕ, (m + k).choose k ≤ oddDoubleFact k * OLe k m := by
  induction k with
  | zero =>
    intro m
    simp only [Nat.add_zero, Nat.choose_zero_right, oddDoubleFact, one_mul]
    unfold OLe
    have h1 : ⟨Multiset.replicate m 1, by intro x hx; rw [Multiset.mem_replicate] at hx; omega,
        by rw [Multiset.sum_replicate, smul_eq_mul, mul_one]⟩ ∈
        Nat.Partition.restricted m (fun x => Odd x ∧ x ≤ 2 * 0 + 1) := by
      rw [mem_restricted_iff]; intro x hx; rw [Multiset.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩; exact ⟨odd_one, by omega⟩
    exact Finset.one_le_card.mpr ⟨_, h1⟩
  | succ k ih =>
    intro m
    set p := 2 * k + 3
    have hstep : ∑ y ∈ Finset.range (m + 1), OLe k y ≤ p * OLe (k + 1) m := by
      rw [OLe_succ_eq]
      have hmul : p * ∑ c ∈ Finset.range (m / p + 1), OLe k (m - c * p) =
          ∑ cr ∈ (Finset.range (m / p + 1)) ×ˢ (Finset.range p), OLe k (m - cr.1 * p) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by dsimp only; rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [hmul]
      let f : ℕ → ℕ × ℕ := fun y => ((m - y) / p, (m - y) % p)
      have h1 : ∑ y ∈ Finset.range (m + 1), OLe k y ≤
          ∑ y ∈ Finset.range (m + 1), OLe k (m - (f y).1 * p) := by
        refine Finset.sum_le_sum fun y hy => OLe_mono k ?_
        have hym : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
        have hdiv : ((m - y) / p) * p ≤ m - y := Nat.div_mul_le_self _ _
        dsimp only [f]; omega
      refine h1.trans ?_
      have hinj : Set.InjOn f (Finset.range (m + 1) : Set ℕ) := by
        intro y1 hy1 y2 hy2 heq
        have hm1 : y1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy1)
        have hm2 : y2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy2)
        have hq : (m - y1) / p = (m - y2) / p := congr_arg Prod.fst heq
        have hr : (m - y1) % p = (m - y2) % p := congr_arg Prod.snd heq
        have hd1 := Nat.div_add_mod (m - y1) p
        have hd2 := Nat.div_add_mod (m - y2) p
        rw [hq, hr] at hd1; omega
      have himg_sub : (Finset.range (m + 1)).image f ⊆ (Finset.range (m / p + 1)) ×ˢ (Finset.range p) := by
        intro cr hcr
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcr
        have hym : y ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
        have := Nat.div_le_div_right (c := p) (show m - y ≤ m by omega)
        dsimp only [f]; omega
      rw [← Finset.sum_image (f := fun cr : ℕ × ℕ => OLe k (m - cr.1 * p)) (g := f) (fun x hx y hy h => hinj hx hy h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.zero_le _)
    calc (m + (k + 1)).choose (k + 1)
        = ∑ y ∈ Finset.range (m + 1), (y + k).choose k := by
          have : m + (k + 1) = m + k + 1 := by omega
          rw [this, ← sum_range_add_choose_eq]
      _ ≤ ∑ y ∈ Finset.range (m + 1), oddDoubleFact k * OLe k y := Finset.sum_le_sum fun y _ => ih y
      _ = oddDoubleFact k * ∑ y ∈ Finset.range (m + 1), OLe k y := (Finset.mul_sum _ _ _).symm
      _ ≤ oddDoubleFact k * (p * OLe (k + 1) m) := Nat.mul_le_mul_left _ hstep
      _ = oddDoubleFact (k + 1) * OLe (k + 1) m := by rw [oddDoubleFact]; ring

lemma pow_le_descFactorial_add (m k : ℕ) : m ^ k ≤ (m + k).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (m + (k + 1)).descFactorial (k + 1) = (m + k + 1) * (m + k).descFactorial k := by
      have : m + (k + 1) = (m + k) + 1 := by omega
      rw [this, Nat.succ_descFactorial_succ]
    rw [h1, pow_succ]
    calc m ^ k * m ≤ (m + k).descFactorial k * m := Nat.mul_le_mul_right m ih
      _ ≤ (m + k).descFactorial k * (m + k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (m + k + 1) * (m + k).descFactorial k := by ring

lemma simplex_33_lower_bound (m : ℕ) :
    m ^ 33 ≤ (Nat.factorial 33 * oddDoubleFact 33) * D m := by
  have h1 := pow_le_descFactorial_add m 33
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 := simplex_choose_le_OLe 33 m
  have h3 : OLe 33 m ≤ D m := by
    rw [← O_eq_D]; unfold OLe O
    exact Finset.card_le_card fun p hp => mem_odds_iff.mpr fun x hx => (mem_restricted_iff.mp hp x hx).1
  calc m ^ 33 ≤ Nat.factorial 33 * (m + 33).choose 33 := h1
    _ ≤ Nat.factorial 33 * (oddDoubleFact 33 * OLe 33 m) := Nat.mul_le_mul_left _ h2
    _ = (Nat.factorial 33 * oddDoubleFact 33) * OLe 33 m := by ring
    _ ≤ (Nat.factorial 33 * oddDoubleFact 33) * D m := Nat.mul_le_mul_left _ h3

private theorem chk_end_2400 :
    12 * 1024 * 32323874350634856778382 * (Nat.factorial 33 * oddDoubleFact 33) ≤ 2400 ^ 33 := by decide

lemma U10_ratio_ge_2400 {m : ℕ} (hm : 2400 ≤ m) :
    12 * (U10 m - U10 (m - 1)) ≤ U10 m := by
  refine U10_ratio_of_short_le_D (by omega) ?_
  suffices hq : (12 * 1024 : ℚ) *
      ((∑ r ∈ Finset.Icc 2 14, (15 - r) * #((CSet m).filter (fun p => p.parts.card = r)) : ℕ) : ℚ) ≤ (D m : ℚ) by
    exact_mod_cast hq
  have hs := short_sum_le_homog (by omega) ceil2400 chk_ceil2400 hm
  rw [chk_tot2400] at hs
  have hm_ge1 : (1 : ℚ) ≤ (m : ℚ) / 2400 := by
    rw [one_le_div (by norm_num : (0 : ℚ) < 2400)]; exact_mod_cast hm
  have hpow : ((m : ℚ) / 2400) ^ 12 ≤ ((m : ℚ) / 2400) ^ 33 :=
    pow_le_pow_right₀ hm_ge1 (by omega)
  have hC : (0 : ℚ) < (Nat.factorial 33 * oddDoubleFact 33 : ℕ) := by
    have : 0 < Nat.factorial 33 * oddDoubleFact 33 := by decide
    exact_mod_cast this
  have hend : (12 * 1024 : ℚ) * (32323874350634856778382 : ℚ) ≤
      (2400 : ℚ) ^ 33 / ((Nat.factorial 33 * oddDoubleFact 33 : ℕ) : ℚ) := by
    rw [le_div_iff₀ hC]
    exact_mod_cast chk_end_2400
  have hsimp : (m : ℚ) ^ 33 / ((Nat.factorial 33 * oddDoubleFact 33 : ℕ) : ℚ) ≤ (D m : ℚ) := by
    rw [div_le_iff₀ hC]
    have := simplex_33_lower_bound m
    have hq : (m : ℚ) ^ 33 ≤ ((Nat.factorial 33 * oddDoubleFact 33 : ℕ) : ℚ) * (D m : ℚ) := by exact_mod_cast this
    linarith
  calc (12 * 1024 : ℚ) * _
      ≤ (12 * 1024 : ℚ) * ((32323874350634856778382 : ℚ) * ((m : ℚ) / 2400) ^ 12) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = ((12 * 1024 : ℚ) * (32323874350634856778382 : ℚ)) * ((m : ℚ) / 2400) ^ 12 := by ring
    _ ≤ ((2400 : ℚ) ^ 33 / ((Nat.factorial 33 * oddDoubleFact 33 : ℕ) : ℚ)) * ((m : ℚ) / 2400) ^ 33 :=
        mul_le_mul hend hpow (by positivity) (by positivity)
    _ = (m : ℚ) ^ 33 / ((Nat.factorial 33 * oddDoubleFact 33 : ℕ) : ℚ) := by
        rw [div_pow]; field_simp
    _ ≤ (D m : ℚ) := hsimp

/-! ### Section 7: Master Tail Theorems (`m ≥ 73` and `n ≥ 134`) -/

theorem U10_ratio_all_ge_73 {m : ℕ} (hm : 73 ≤ m) :
    12 * (U10 m - U10 (m - 1)) ≤ U10 m := by
  by_cases h1 : m ≤ 1000
  · exact U10_ratio_73_1000 hm h1
  by_cases h2 : m ≤ 1100
  · exact U10_ratio_1000_1100 (by omega) h2
  by_cases h3 : m ≤ 1450
  · exact U10_ratio_1100_1450 (by omega) h3
  by_cases h4 : m ≤ 2400
  · exact U10_ratio_1450_2400 (by omega) h4
  exact U10_ratio_ge_2400 (by omega)

/-- **Closes ALL `n ≥ 134` completely!** -/
theorem distinctCount_le_oddCount_ge_134 {n : ℕ} (hn : 134 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n :=
  pivot_reduction_ge_134 (fun _ hm => U10_ratio_all_ge_73 hm) hn

end Arxiv.«2408.13346»
