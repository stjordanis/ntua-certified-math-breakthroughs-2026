import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Written on the Wall II - Conjecture 100 (Pure-Kernel Lean 4.33.1 Proof)

Verbatim definitions from `formal-conjectures/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/`:
  - `Independence.lean`: `SimpleGraph.indepNeighborsCard`
  - `Degrees.lean`: `SimpleGraph.degreeL2Norm`
  - `WrittenOnTheWallII/GraphConjecture100.lean`: `conjecture100`

Attribution: Independent rediscovery & Pure-Kernel Lean 4.33.1 + Rust `nanoda_bin` formalization
(acknowledging prior/concurrent informal proof by Kias Henry on Zenodo).
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The length of a graph: the square root of the sum of the squares of degrees. -/
noncomputable def degreeL2Norm (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt (∑ v, (G.degree v : ℝ) ^ 2)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture100

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

private lemma isNIndepSet_le_indepNum {β : Type*} [Fintype β]
    (H : SimpleGraph β) {n : ℕ} {S : Finset β} (hS : H.IsNIndepSet n S) :
    n ≤ H.indepNum := by
  apply le_csSup
  · exact ⟨Fintype.card β, fun m ⟨T, hT⟩ => hT.card_eq ▸ T.card_le_univ⟩
  · exact ⟨S, hS⟩

omit [Fintype α] [DecidableEq α] in
private lemma exists_adj_of_connected (G : SimpleGraph α) (h : G.Connected) (v : α) :
    ∃ w : α, G.Adj v w := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := h.preconnected v u
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact ⟨_, hadj⟩

omit [DecidableEq α] in
private lemma one_le_indepNeighborsCard (G : SimpleGraph α) (h : G.Connected) (v : α) :
    1 ≤ indepNeighborsCard G v := by
  classical
  obtain ⟨w, hw⟩ := exists_adj_of_connected G h v
  let w' : G.neighborSet v := ⟨w, hw⟩
  have hind : (G.induce (G.neighborSet v)).IsNIndepSet 1 {w'} := by
    refine ⟨?_, by simp⟩
    intro x hx y hy hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hne
  exact isNIndepSet_le_indepNum (G.induce (G.neighborSet v)) hind

omit [DecidableEq α] [Nontrivial α] in
private lemma indepNeighborsCard_le_indepNum (G : SimpleGraph α) (v : α) :
    indepNeighborsCard G v ≤ G.indepNum := by
  classical
  obtain ⟨S, hS⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  have hsub : G.IsNIndepSet (indepNeighborsCard G v) (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      have hne' : x' ≠ y' := fun heq => hne (congrArg Subtype.val heq)
      exact hS.isIndepSet hx' hy' hne'
    · rw [Finset.card_map]
      exact hS.card_eq
  exact isNIndepSet_le_indepNum G hsub

omit [Nontrivial α] in
private lemma inter_neighborFinset_card_le_indepNeighborsCard
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (I : Finset α) (hI : G.IsIndepSet (I : Set α)) (w : α) :
    (G.neighborFinset w ∩ I).card ≤ indepNeighborsCard G w := by
  classical
  let f : {x // x ∈ G.neighborFinset w ∩ I} ↪ G.neighborSet w :=
    ⟨fun x => ⟨x.1, (G.mem_neighborFinset w x.1).mp (Finset.mem_inter.mp x.2).1⟩,
     fun x y hxy => Subtype.ext (congrArg (Subtype.val : G.neighborSet w → α) hxy)⟩
  let S : Finset (G.neighborSet w) := (G.neighborFinset w ∩ I).attach.map f
  have hS : (G.induce (G.neighborSet w)).IsNIndepSet (G.neighborFinset w ∩ I).card S := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      simp only [S, f, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hx hy
      obtain ⟨xv, hxv, rfl⟩ := hx
      obtain ⟨yv, hyv, rfl⟩ := hy
      have hne' : xv ≠ yv := fun heq => hne (Subtype.ext heq)
      exact hI (Finset.mem_inter.mp hxv).2 (Finset.mem_inter.mp hyv).2 hne'
    · simp [S]
  exact isNIndepSet_le_indepNum (G.induce (G.neighborSet w)) hS

omit [Nontrivial α] in
private lemma compl_degree_ge_on_rest
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (I : Finset α) (w : α) (hw : w ∉ I) :
    (I.card : ℝ) - ((G.neighborFinset w ∩ I).card : ℝ) ≤ ((Gᶜ).degree w : ℝ) := by
  have hsub : I \ (G.neighborFinset w ∩ I) ⊆ (Gᶜ).neighborFinset w := by
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_inter] at hu
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    refine ⟨fun heq => hw (heq ▸ hu.1), ?_⟩
    intro hadj
    exact hu.2 ⟨(G.mem_neighborFinset w u).mpr hadj, hu.1⟩
  have hcard : (I \ (G.neighborFinset w ∩ I)).card ≤ (Gᶜ).degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hdiff : (I \ (G.neighborFinset w ∩ I)).card = I.card - (G.neighborFinset w ∩ I).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
  have hle : (G.neighborFinset w ∩ I).card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
  have hnat : I.card - (G.neighborFinset w ∩ I).card ≤ (Gᶜ).degree w := hdiff ▸ hcard
  have hcast : ((I.card - (G.neighborFinset w ∩ I).card : ℕ) : ℝ) ≤ ((Gᶜ).degree w : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub hle] at hcast

omit [Nontrivial α] in
private lemma compl_degree_ge_on_indep
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (I : Finset α) (hI : G.IsIndepSet (I : Set α)) (u : α) (hu : u ∈ I) :
    ((I.card : ℝ) - 1) +
      (((Finset.univ \ I).card : ℝ) - ((G.neighborFinset u ∩ (Finset.univ \ I)).card : ℝ)) ≤
      ((Gᶜ).degree u : ℝ) := by
  let R := Finset.univ \ I
  have hsub1 : I.erase u ⊆ (Gᶜ).neighborFinset u := by
    intro v hv
    rw [Finset.mem_erase] at hv
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    exact ⟨Ne.symm hv.1, hI hu hv.2 (Ne.symm hv.1)⟩
  have hsub2 : R \ (G.neighborFinset u ∩ R) ⊆ (Gᶜ).neighborFinset u := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_inter] at hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    have hwni : w ∉ I := (Finset.mem_sdiff.mp hw.1).2
    refine ⟨fun heq => hwni (heq ▸ hu), ?_⟩
    intro hadj
    exact hw.2 ⟨(G.mem_neighborFinset u w).mpr hadj, hw.1⟩
  have hdisj : Disjoint (I.erase u) (R \ (G.neighborFinset u ∩ R)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxi : x ∈ I := Finset.mem_of_mem_erase hx1
    have hxni : x ∉ I := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2
    exact hxni hxi
  have hcard : (I.erase u).card + (R \ (G.neighborFinset u ∩ R)).card ≤ (Gᶜ).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hc1 : (I.erase u).card = I.card - 1 := Finset.card_erase_of_mem hu
  have hc2 : (R \ (G.neighborFinset u ∩ R)).card = R.card - (G.neighborFinset u ∩ R).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
  have hle1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hle2 : (G.neighborFinset u ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
  have hnat : (I.card - 1) + (R.card - (G.neighborFinset u ∩ R).card) ≤ (Gᶜ).degree u := by
    omega
  have hcast : (((I.card - 1) + (R.card - (G.neighborFinset u ∩ R).card) : ℕ) : ℝ) ≤
      ((Gᶜ).degree u : ℝ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2] at hcast
  exact hcast

omit [Nontrivial α] in
private lemma double_count_edges
    (G : SimpleGraph α) [DecidableRel G.Adj] (I R : Finset α) :
    ∑ u ∈ I, (G.neighborFinset u ∩ R).card = ∑ w ∈ R, (G.neighborFinset w ∩ I).card := by
  have h1 : ∀ u ∈ I, (G.neighborFinset u ∩ R).card = ∑ w ∈ R, if G.Adj u w then 1 else 0 := by
    intro u _
    rw [← Finset.card_filter]
    congr 1
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]
  have h2 : ∀ w ∈ R, (G.neighborFinset w ∩ I).card = ∑ u ∈ I, if G.Adj u w then 1 else 0 := by
    intro w _
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm,
      SimpleGraph.adj_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

private lemma algebraic_core_small
    {A M r S : ℝ}
    (hA_lo : 2 ≤ A) (hA_hi : A ≤ 15)
    (hM_lo : 1 ≤ M) (hM_hi : M ≤ A)
    (hrM : A ≤ r * M)
    (hCS : (A * (A - 1) + r * (A - M)) ^ 2 + A * r * (A - M) ^ 2 ≤ A * S) :
    4 * (A - 1) - 2 * M < Real.sqrt S := by
  by_cases hneg : 2 * (A - 1) - M < 0
  · linarith only [hneg, Real.sqrt_nonneg S]
  · push Not at hneg
    have hA_pos : 0 < A := by linarith only [hA_lo]
    have hM_pos : 0 < M := by linarith only [hM_lo]
    have hAM_nonneg : 0 ≤ A - M := by linarith only [hM_hi]
    have hgoal_sq : (4 * (A - 1) - 2 * M) ^ 2 < S := by
      suffices hmul : A * M ^ 2 * (4 * (A - 1) - 2 * M) ^ 2 < A * M ^ 2 * S by
        exact lt_of_mul_lt_mul_left hmul (by positivity)
      have h1 : A * (M * (A - 2) + A) ≤ M * (A * (A - 1) + r * (A - M)) := by
        have hdiff : M * (A * (A - 1) + r * (A - M)) - A * (M * (A - 2) + A) =
            (r * M - A) * (A - M) := by ring
        have hnn : 0 ≤ (r * M - A) * (A - M) :=
          mul_nonneg (by linarith only [hrM]) hAM_nonneg
        linarith only [hdiff, hnn]
      have hMA2_nonneg : 0 ≤ M * (A - 2) + A := by
        have hmul_nn : 0 ≤ M * (A - 2) := mul_nonneg (le_of_lt hM_pos) (by linarith only [hA_lo])
        linarith only [hmul_nn, hA_pos]
      have h1_nonneg : 0 ≤ A * (M * (A - 2) + A) := mul_nonneg (le_of_lt hA_pos) hMA2_nonneg
      have h1_sq : (A * (M * (A - 2) + A)) ^ 2 ≤ M ^ 2 * (A * (A - 1) + r * (A - M)) ^ 2 := by
        have hsq_eq : (M * (A * (A - 1) + r * (A - M))) ^ 2 =
            M ^ 2 * (A * (A - 1) + r * (A - M)) ^ 2 := by ring
        rw [← hsq_eq]
        exact pow_le_pow_left₀ h1_nonneg h1 2
      have h2_term : A ^ 2 * M * (A - M) ^ 2 ≤ A * r * M ^ 2 * (A - M) ^ 2 := by
        have hdiff : A * r * M ^ 2 * (A - M) ^ 2 - A ^ 2 * M * (A - M) ^ 2 =
            A * M * (r * M - A) * (A - M) ^ 2 := by ring
        have hfac : 0 ≤ A * M * (r * M - A) :=
          mul_nonneg (mul_nonneg (le_of_lt hA_pos) (le_of_lt hM_pos)) (by linarith only [hrM])
        have hnn : 0 ≤ A * M * (r * M - A) * (A - M) ^ 2 := mul_nonneg hfac (sq_nonneg _)
        linarith only [hdiff, hnn]
      have hCS_M : M ^ 2 * (A * (A - 1) + r * (A - M)) ^ 2 + A * r * M ^ 2 * (A - M) ^ 2 ≤
          A * M ^ 2 * S := by
        have hmul := mul_le_mul_of_nonneg_left hCS (sq_nonneg M)
        have hL : M ^ 2 * ((A * (A - 1) + r * (A - M)) ^ 2 + A * r * (A - M) ^ 2) =
            M ^ 2 * (A * (A - 1) + r * (A - M)) ^ 2 + A * r * M ^ 2 * (A - M) ^ 2 := by ring
        have hR : M ^ 2 * (A * S) = A * M ^ 2 * S := by ring
        linarith only [hmul, hL, hR]
      -- Core polynomial inequality via `s = Real.sqrt A`
      set s := Real.sqrt A
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hA_pos
      have hs_sq : s ^ 2 = A := Real.sq_sqrt (le_of_lt hA_pos)
      have hs_le4 : s ≤ 4 := by
        have h4 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← h4]
        exact Real.sqrt_le_sqrt (by linarith only [hA_hi])
      have hs_disc_neg : s ^ 2 * (s * (s - 4) - 8) + 4 ≤ -12 := by
        have h0 : s * (s - 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_pos) (by linarith only [hs_le4])
        have h1' : s * (s - 4) - 8 ≤ -8 := by linarith only [h0]
        have h2' : s ^ 2 * (s * (s - 4) - 8) ≤ s ^ 2 * (-8) :=
          mul_le_mul_of_nonneg_left h1' (sq_nonneg s)
        have h3' : s ^ 2 * (-8) ≤ 2 * (-8) := by linarith only [hs_sq, hA_lo]
        linarith only [h2', h3']
      set E := s * (M * (s ^ 2 - 2) + s ^ 2) - 2 * M * (2 * s ^ 2 - 2 - M)
      have hE_id : 8 * E = (4 * M + s ^ 3 - 4 * s ^ 2 - 2 * s + 4) ^ 2 -
          (s - 2) ^ 2 * (s ^ 2 * (s * (s - 4) - 8) + 4) := by
        dsimp only [E]
        ring
      have hE_nonneg : 0 ≤ E := by
        have hsq1 : 0 ≤ (4 * M + s ^ 3 - 4 * s ^ 2 - 2 * s + 4) ^ 2 := sq_nonneg _
        have hneg_prod : (s - 2) ^ 2 * (s ^ 2 * (s * (s - 4) - 8) + 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hs_disc_neg])
        linarith only [hE_id, hsq1, hneg_prod]
      have h2M_nonneg : 0 ≤ 2 * M * (2 * A - 2 - M) :=
        mul_nonneg (by linarith only [hM_pos]) (by linarith only [hneg])
      have h_lhs_eq : A * M ^ 2 * (4 * (A - 1) - 2 * M) ^ 2 =
          A * (4 * M ^ 2 * (2 * A - 2 - M) ^ 2) := by ring
      have h_first_eq : (A * (M * (A - 2) + A)) ^ 2 =
          A * (A * (M * (A - 2) + A) ^ 2) := by ring
      by_cases hcase : s = 2 ∧ M = 2
      · obtain ⟨hs2, hM2⟩ := hcase
        have hA4 : A = 4 := by rw [← hs_sq, hs2]; norm_num
        have hR_pos : 0 < A ^ 2 * M * (A - M) ^ 2 := by rw [hA4, hM2]; norm_num
        have hE_le : 2 * M * (2 * A - 2 - M) ≤ s * (M * (A - 2) + A) := by
          have : E = s * (M * (A - 2) + A) - 2 * M * (2 * A - 2 - M) := by
            dsimp only [E]; rw [hs_sq]
          linarith only [this, hE_nonneg]
        have hsq_le : 4 * M ^ 2 * (2 * A - 2 - M) ^ 2 ≤ A * (M * (A - 2) + A) ^ 2 := by
          have hL : (2 * M * (2 * A - 2 - M)) ^ 2 = 4 * M ^ 2 * (2 * A - 2 - M) ^ 2 := by ring
          have hR : (s * (M * (A - 2) + A)) ^ 2 = A * (M * (A - 2) + A) ^ 2 := by
            rw [mul_pow, hs_sq]
          rw [← hL, ← hR]
          exact pow_le_pow_left₀ h2M_nonneg hE_le 2
        have hA_mul_le : A * (4 * M ^ 2 * (2 * A - 2 - M) ^ 2) ≤
            A * (A * (M * (A - 2) + A) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (le_of_lt hA_pos)
        linarith only [h_lhs_eq, h_first_eq, hA_mul_le, hR_pos, h1_sq, h2_term, hCS_M]
      · have hE_pos : 0 < E := by
          by_contra hE_le0
          push Not at hE_le0
          have hE0 : E = 0 := le_antisymm hE_le0 hE_nonneg
          have hsq1 : 0 ≤ (4 * M + s ^ 3 - 4 * s ^ 2 - 2 * s + 4) ^ 2 := sq_nonneg _
          have hle12 : (s - 2) ^ 2 * (s ^ 2 * (s * (s - 4) - 8) + 4) ≤ (s - 2) ^ 2 * (-12) :=
            mul_le_mul_of_nonneg_left hs_disc_neg (sq_nonneg _)
          have hs2_sq0 : (s - 2) ^ 2 = 0 := by
            have hge0 : 0 ≤ (s - 2) ^ 2 := sq_nonneg _
            linarith only [hE_id, hE0, hsq1, hle12, hge0]
          have hs2 : s = 2 := by
            have := sq_eq_zero_iff.mp hs2_sq0
            linarith only [this]
          have hlin0 : (4 * M + s ^ 3 - 4 * s ^ 2 - 2 * s + 4) ^ 2 = 0 := by
            rw [hs2_sq0, zero_mul, sub_zero] at hE_id
            linarith only [hE_id, hE0]
          have hM2 : M = 2 := by
            have hlin := sq_eq_zero_iff.mp hlin0
            rw [hs2] at hlin
            linarith only [hlin]
          exact hcase ⟨hs2, hM2⟩
        have hE_lt : 2 * M * (2 * A - 2 - M) < s * (M * (A - 2) + A) := by
          have : E = s * (M * (A - 2) + A) - 2 * M * (2 * A - 2 - M) := by
            dsimp only [E]; rw [hs_sq]
          linarith only [this, hE_pos]
        have hsq_lt : 4 * M ^ 2 * (2 * A - 2 - M) ^ 2 < A * (M * (A - 2) + A) ^ 2 := by
          have hL : (2 * M * (2 * A - 2 - M)) ^ 2 = 4 * M ^ 2 * (2 * A - 2 - M) ^ 2 := by ring
          have hR : (s * (M * (A - 2) + A)) ^ 2 = A * (M * (A - 2) + A) ^ 2 := by
            rw [mul_pow, hs_sq]
          rw [← hL, ← hR]
          exact pow_lt_pow_left₀ hE_lt h2M_nonneg (by decide)
        have hA_mul_lt : A * (4 * M ^ 2 * (2 * A - 2 - M) ^ 2) <
            A * (A * (M * (A - 2) + A) ^ 2) :=
          mul_lt_mul_of_pos_left hsq_lt hA_pos
        have hR_nonneg : 0 ≤ A ^ 2 * M * (A - M) ^ 2 := by positivity
        linarith only [h_lhs_eq, h_first_eq, hA_mul_lt, hR_nonneg, h1_sq, h2_term, hCS_M]
    have hsqrt_eq : Real.sqrt ((4 * (A - 1) - 2 * M) ^ 2) = 4 * (A - 1) - 2 * M :=
      Real.sqrt_sq (by linarith only [hneg])
    rw [← hsqrt_eq]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgoal_sq

/--
WOWII Conjecture 100 (verbatim from `formal-conjectures`):
For a simple connected graph `G`,
`α(G) ≤ ⌈(max_v l(v) + 0.5 · degreeL2Norm(Gᶜ)) / 2⌉`.
-/
theorem conjecture100 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxL := (Finset.univ.image (indepNeighborsCard G)).max' (by simp)
    (G.indepNum : ℝ) ≤ ⌈((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉ := by
  intro maxL
  -- Reduce ceiling inequality to strict inequality `(A : ℝ) - 1 < ((maxL : ℝ) + 0.5 * √S) / 2`
  suffices hstrict :
      (G.indepNum : ℝ) - 1 < ((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2 by
    have hceil : ((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2 ≤
        (⌈((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉ : ℝ) := Int.le_ceil _
    have hlt_real : (((G.indepNum : ℤ) - 1 : ℤ) : ℝ) <
        (⌈((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉ : ℝ) := by
      push_cast
      linarith
    have hlt_int : (G.indepNum : ℤ) - 1 <
        ⌈((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉ := Int.cast_lt.mp hlt_real
    have hle_int : (G.indepNum : ℤ) ≤
        ⌈((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉ := by omega
    exact_mod_cast hle_int
  -- Basic bounds: `1 ≤ maxL ≤ G.indepNum`
  have hmaxL_ge : ∀ v : α, indepNeighborsCard G v ≤ maxL := fun v =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have h1_le_maxL : 1 ≤ maxL := by
    obtain ⟨v0⟩ := (inferInstance : Nonempty α)
    exact le_trans (one_le_indepNeighborsCard G h v0) (hmaxL_ge v0)
  have hmaxL_le_A : maxL ≤ G.indepNum := by
    have hmem : maxL ∈ Finset.univ.image (indepNeighborsCard G) := Finset.max'_mem _ _
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    rw [← hv]
    exact indepNeighborsCard_le_indepNum G v
  set S : ℝ := ∑ v : α, ((Gᶜ).degree v : ℝ) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm_eq : degreeL2Norm Gᶜ = Real.sqrt S := rfl
  rw [hnorm_eq]
  -- Small cases `G.indepNum ≤ 1`
  by_cases hA1 : G.indepNum ≤ 1
  · have hA1r : (G.indepNum : ℝ) ≤ 1 := by exact_mod_cast hA1
    have hM1r : (1 : ℝ) ≤ (maxL : ℝ) := by exact_mod_cast h1_le_maxL
    linarith [Real.sqrt_nonneg S]
  · push Not at hA1
    -- `G.indepNum ≥ 2`: pick a maximum independent set `I`
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hI_card : I.card = G.indepNum := hI.card_eq
    have hI_indep : G.IsIndepSet (I : Set α) := hI.isIndepSet
    let R : Finset α := Finset.univ \ I
    -- Every vertex of I has a neighbor in R
    have hdeg_R_pos : ∀ u ∈ I, 1 ≤ (G.neighborFinset u ∩ R).card := by
      intro u hu
      obtain ⟨w, hw⟩ := exists_adj_of_connected G h u
      have hw_not_I : w ∉ I := by
        intro hwI
        exact hI_indep hu hwI (G.ne_of_adj hw) hw
      exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u w).mpr hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not_I⟩⟩⟩
    -- Every vertex of R has at most `maxL` neighbors in I
    have hew_le_M : ∀ w ∈ R, (G.neighborFinset w ∩ I).card ≤ maxL := fun w _ =>
      le_trans (inter_neighborFinset_card_le_indepNeighborsCard G I hI_indep w) (hmaxL_ge w)
    -- Double count edges between I and R: `A ≤ r * M`
    have hA_le_rM_nat : G.indepNum ≤ R.card * maxL := by
      calc G.indepNum = I.card := hI_card.symm
        _ = ∑ _u ∈ I, 1 := by simp
        _ ≤ ∑ u ∈ I, (G.neighborFinset u ∩ R).card := Finset.sum_le_sum hdeg_R_pos
        _ = ∑ w ∈ R, (G.neighborFinset w ∩ I).card := double_count_edges G I R
        _ ≤ ∑ _w ∈ R, maxL := Finset.sum_le_sum hew_le_M
        _ = R.card * maxL := by simp
    have hr_pos_nat : 0 < R.card := by
      by_contra h0
      push Not at h0
      have hr0 : R.card = 0 := Nat.eq_zero_of_le_zero h0
      rw [hr0, zero_mul] at hA_le_rM_nat
      omega
    have _ := hr_pos_nat
    -- Sum of complement degrees on I
    have hsum_I_lb :
        (G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) + (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ)) ≤
          ∑ u ∈ I, ((Gᶜ).degree u : ℝ) := by
      have h1 := Finset.sum_le_sum fun u hu => compl_degree_ge_on_indep G I hI_indep u hu
      have hsum_edges_real :
          (∑ u ∈ I, ((G.neighborFinset u ∩ R).card : ℝ)) ≤ (R.card : ℝ) * (maxL : ℝ) := by
        have hnat : ∑ u ∈ I, (G.neighborFinset u ∩ R).card ≤ R.card * maxL := by
          rw [double_count_edges G I R]
          calc ∑ w ∈ R, (G.neighborFinset w ∩ I).card
              ≤ ∑ _w ∈ R, maxL := Finset.sum_le_sum hew_le_M
            _ = R.card * maxL := by simp
        have hcast : ((∑ u ∈ I, (G.neighborFinset u ∩ R).card : ℕ) : ℝ) ≤
            ((R.card * maxL : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_sum] using hcast
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hI_card] at h1
      linarith
    -- Sum of squared complement degrees on R
    have hsum_R_sq_lb :
        (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ)) ^ 2 ≤
          ∑ w ∈ R, ((Gᶜ).degree w : ℝ) ^ 2 := by
      have hM_le_Ar : (maxL : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hmaxL_le_A
      have hterm : ∀ w ∈ R, ((G.indepNum : ℝ) - (maxL : ℝ)) ^ 2 ≤ ((Gᶜ).degree w : ℝ) ^ 2 := by
        intro w hw
        have hw_not_I : w ∉ I := (Finset.mem_sdiff.mp hw).2
        have hdeg := compl_degree_ge_on_rest G I w hw_not_I
        have hew : ((G.neighborFinset w ∩ I).card : ℝ) ≤ (maxL : ℝ) := by
          exact_mod_cast hew_le_M w hw
        rw [hI_card] at hdeg
        have hlin : (G.indepNum : ℝ) - (maxL : ℝ) ≤ ((Gᶜ).degree w : ℝ) := by linarith
        nlinarith
      calc (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ)) ^ 2
          = ∑ _w ∈ R, ((G.indepNum : ℝ) - (maxL : ℝ)) ^ 2 := by simp
        _ ≤ ∑ w ∈ R, ((Gᶜ).degree w : ℝ) ^ 2 := Finset.sum_le_sum hterm
    -- Split `S = ∑_{u ∈ I} + ∑_{w ∈ R}` and apply Cauchy-Schwarz on `I`
    have hS_split : S = (∑ u ∈ I, ((Gᶜ).degree u : ℝ) ^ 2) + ∑ w ∈ R, ((Gᶜ).degree w : ℝ) ^ 2 := by
      have hunion : I ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
      have hdisj : Disjoint I R := Finset.disjoint_sdiff
      dsimp only [S]
      rw [← hunion, Finset.sum_union hdisj]
    have hCS_I :
        (∑ u ∈ I, ((Gᶜ).degree u : ℝ)) ^ 2 ≤
          (G.indepNum : ℝ) * ∑ u ∈ I, ((Gᶜ).degree u : ℝ) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := I) (f := fun u => ((Gᶜ).degree u : ℝ))
      simpa [hI_card] using h
    have hCS_full :
        ((G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) +
            (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ))) ^ 2 +
          (G.indepNum : ℝ) * (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ)) ^ 2 ≤
        (G.indepNum : ℝ) * S := by
      have hA_nonneg : (0 : ℝ) ≤ (G.indepNum : ℝ) := Nat.cast_nonneg _
      have hM_le_Ar : (maxL : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hmaxL_le_A
      have hA2r : (2 : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hA1
      have hlb_nonneg :
          0 ≤ (G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) +
            (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ)) := by nlinarith
      have hsq_mono :
          ((G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) +
              (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ))) ^ 2 ≤
            (∑ u ∈ I, ((Gᶜ).degree u : ℝ)) ^ 2 := by nlinarith
      rw [hS_split, mul_add]
      nlinarith
    -- Now conclude `4*(A - 1) - 2*M < Real.sqrt S` by splitting `A ≥ 16` vs `2 ≤ A ≤ 15`
    suffices h4 : 4 * ((G.indepNum : ℝ) - 1) - 2 * (maxL : ℝ) < Real.sqrt S by linarith
    by_cases hA16 : 16 ≤ G.indepNum
    · have hA16r : (16 : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hA16
      have hM1r : (1 : ℝ) ≤ (maxL : ℝ) := by exact_mod_cast h1_le_maxL
      have hM_le_Ar : (maxL : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hmaxL_le_A
      have hR_nonneg : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
      have hS_ge : (4 * ((G.indepNum : ℝ) - 1)) ^ 2 ≤ S := by
        have hAS : (G.indepNum : ℝ) * (4 * ((G.indepNum : ℝ) - 1)) ^ 2 ≤ (G.indepNum : ℝ) * S := by
          have h1 : (G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) ≤
              (G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) +
                (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ)) := by nlinarith
          have h2 : ((G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1)) ^ 2 ≤ (G.indepNum : ℝ) * S := by
            have hA1_nn : 0 ≤ (G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) :=
              mul_nonneg (by linarith only [hA16r]) (by linarith only [hA16r])
            have hsq1 : ((G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1)) ^ 2 ≤
                ((G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1) +
                  (R.card : ℝ) * ((G.indepNum : ℝ) - (maxL : ℝ))) ^ 2 :=
              pow_le_pow_left₀ hA1_nn h1 2
            have hterm2 : 0 ≤ (G.indepNum : ℝ) * (R.card : ℝ) *
                ((G.indepNum : ℝ) - (maxL : ℝ)) ^ 2 := by positivity
            linarith only [hsq1, hterm2, hCS_full]
          have h3 : (G.indepNum : ℝ) * (4 * ((G.indepNum : ℝ) - 1)) ^ 2 ≤
              ((G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1)) ^ 2 := by
            have hdiff : ((G.indepNum : ℝ) * ((G.indepNum : ℝ) - 1)) ^ 2 -
                (G.indepNum : ℝ) * (4 * ((G.indepNum : ℝ) - 1)) ^ 2 =
                (G.indepNum : ℝ) * ((G.indepNum : ℝ) - 16) * ((G.indepNum : ℝ) - 1) ^ 2 := by ring
            have h16nn : 0 ≤ (G.indepNum : ℝ) - 16 := by linarith
            have hfac : 0 ≤ (G.indepNum : ℝ) * ((G.indepNum : ℝ) - 16) *
                ((G.indepNum : ℝ) - 1) ^ 2 := by positivity
            linarith
          linarith
        exact le_of_mul_le_mul_left hAS (by linarith)
      have hsqrt_ge : 4 * ((G.indepNum : ℝ) - 1) ≤ Real.sqrt S := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * ((G.indepNum : ℝ) - 1))]
        exact Real.sqrt_le_sqrt hS_ge
      linarith
    · push Not at hA16
      exact algebraic_core_small
        (by exact_mod_cast hA1)
        (by exact_mod_cast Nat.le_of_lt_succ hA16)
        (by exact_mod_cast h1_le_maxL)
        (by exact_mod_cast hmaxL_le_A)
        (by exact_mod_cast hA_le_rM_nat)
        hCS_full

end WrittenOnTheWallII.GraphConjecture100
