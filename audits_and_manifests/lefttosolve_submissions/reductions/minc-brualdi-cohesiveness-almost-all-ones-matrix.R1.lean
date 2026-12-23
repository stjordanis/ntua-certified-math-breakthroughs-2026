import OMAStatements.S_minc_brualdi_cohesiveness_almost_all_ones_matrix
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1

open Finset Equiv Matrix Polynomial
open OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix

/-! ### 1. Basic definitions and derangement identities -/

private def DoublyStochastic {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)

private def ZeroMargins {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j, V i j = 0) ∧ (∀ j, ∑ i, V i j = 0)

private def InTangent {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ZeroMargins V ∧ ∀ i j, ¬ Allowed i j → V i j = 0

private noncomputable def uniformMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (n : ℝ)⁻¹

private noncomputable def alpha (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (n : ℝ) ^ n

private def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

private def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

lemma doublyStochastic_of_inFace {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : InFace X) :
    DoublyStochastic X :=
  ⟨hX.1, hX.2.1, hX.2.2.1⟩

lemma zeroMargins_sub {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : DoublyStochastic X) (hY : DoublyStochastic Y) :
    ZeroMargins (X - Y) := by
  constructor
  · intro i
    simp [Finset.sum_sub_distrib, hX.2.1 i, hY.2.1 i]
  · intro j
    simp [Finset.sum_sub_distrib, hX.2.2 j, hY.2.2 j]

lemma inTangent_sub {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : InFace X) (hY : InFace Y) :
    InTangent (X - Y) := by
  refine ⟨zeroMargins_sub (doublyStochastic_of_inFace hX) (doublyStochastic_of_inFace hY), ?_⟩
  intro i j hij
  simp [hX.2.2.2 i j hij, hY.2.2.2 i j hij]

lemma alpha_pos {n : ℕ} (hn : 0 < n) : 0 < alpha n := by
  unfold alpha
  positivity

lemma numDerangements_pos {j : ℕ} (hj : j ≠ 1) : 0 < numDerangements j := by
  induction j using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => exact absurd rfl hj
    | 2 => simp [numDerangements_add_two]
    | m + 3 =>
      rw [numDerangements_add_two]
      have h1 : 0 < numDerangements (m + 2) := ih (m + 2) (by omega) (by omega)
      positivity

lemma numDerangements_ge_mul_pred (m : ℕ) (hm : 3 ≤ m) :
    (m - 1) * numDerangements (m - 1) ≤ numDerangements m := by
  match m with
  | 0 | 1 | 2 => omega
  | k + 3 =>
    have h := numDerangements_succ (k + 2)
    have hpos : 1 ≤ numDerangements (k + 2) := numDerangements_pos (by omega)
    have hpow : (-1 : ℤ) ^ (k + 2) ≤ 1 := by
      rcases Nat.even_or_odd (k + 2) with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, ← two_mul, pow_mul]; norm_num
      · rw [hr, pow_succ, pow_mul]; norm_num
    have hle : ((k + 2 : ℕ) * numDerangements (k + 2) : ℤ) ≤ (numDerangements (k + 3) : ℤ) := by
      have : ((k + 2 : ℕ) : ℤ) = (k + 2 : ℤ) := by push_cast; ring
      have : ((k + 3 : ℕ) : ℤ) = (k + 2 : ℤ) + 1 := by push_cast; ring
      nlinarith
    exact_mod_cast hle

/-! ### 2. The stationary matrix `Xstar` -/

private def denomD (n : ℕ) : ℕ :=
  (n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2)

private noncomputable def tStar (n : ℕ) : ℝ :=
  (((n - 2) * numDerangements (n - 2) : ℕ) : ℝ) / (denomD n : ℝ)

private noncomputable def aStar (n : ℕ) : ℝ :=
  (numDerangements (n - 1) : ℝ) / (denomD n : ℝ)

private noncomputable def bStar (n : ℕ) : ℝ :=
  ((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) / (denomD n : ℝ)

private noncomputable def Xstar (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then tStar n else aStar n
    else
      if j.val = 0 then aStar n else if i = j then 0 else bStar n

private noncomputable def pStar (n : ℕ) : ℝ :=
  (numDerangements (n - 1) : ℝ) * (bStar n) ^ (n - 1)

lemma denomD_pos {n : ℕ} (hn : 4 ≤ n) : 0 < denomD n := by
  unfold denomD
  have h1 : 0 < numDerangements (n - 1) := numDerangements_pos (by omega)
  have h2 : 0 < n - 1 := by omega
  positivity

lemma denomD_pos_real {n : ℕ} (hn : 4 ≤ n) : (0 : ℝ) < (denomD n : ℝ) := by
  exact_mod_cast denomD_pos hn

lemma tStar_pos {n : ℕ} (hn : 4 ≤ n) : 0 < tStar n := by
  unfold tStar
  have h1 : 0 < numDerangements (n - 2) := numDerangements_pos (by omega)
  have h2 : 0 < n - 2 := by omega
  have h3 : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
  positivity

lemma aStar_pos {n : ℕ} (hn : 4 ≤ n) : 0 < aStar n := by
  unfold aStar
  have h1 : 0 < numDerangements (n - 1) := numDerangements_pos (by omega)
  have h3 : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
  positivity

lemma bStar_pos {n : ℕ} (hn : 4 ≤ n) : 0 < bStar n := by
  unfold bStar
  have h1 : 0 < numDerangements (n - 1) := numDerangements_pos (by omega)
  have h3 : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
  positivity

lemma tStar_le_aStar {n : ℕ} (hn : 4 ≤ n) : tStar n ≤ aStar n := by
  unfold tStar aStar
  have hD : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
  apply div_le_div_of_nonneg_right _ hD.le
  have h := numDerangements_ge_mul_pred (n - 1) (by omega)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at h
  exact_mod_cast h

lemma aStar_le_bStar {n : ℕ} (hn : 4 ≤ n) : aStar n ≤ bStar n := by
  unfold aStar bStar
  have hD : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
  apply div_le_div_of_nonneg_right _ hD.le
  exact_mod_cast Nat.le_add_right _ _

lemma pos_Xstar {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (h : Allowed i j) :
    0 < Xstar n i j := by
  unfold Xstar
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]; exact tStar_pos hn
    · simp only [hj, ↓reduceIte]; exact aStar_pos hn
  · simp only [hi, ↓reduceIte]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]; exact aStar_pos hn
    · have hij : i ≠ j := by
        rcases h with hne | hi0
        · exact hne
        · exact absurd hi0 hi
      simp only [hj, hij, ↓reduceIte]; exact bStar_pos hn

lemma Xstar_symm {n : ℕ} (i j : Fin n) : Xstar n i j = Xstar n j i := by
  unfold Xstar
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · have hji : j ≠ i := Ne.symm hij
      simp [hi, hj, hij, hji]

lemma tStar_add_mul_aStar {n : ℕ} (hn : 4 ≤ n) :
    tStar n + ((n - 1 : ℕ) : ℝ) * aStar n = 1 := by
  have hD : (denomD n : ℝ) ≠ 0 := (denomD_pos_real hn).ne'
  unfold tStar aStar
  rw [mul_div_assoc', ← add_div, div_eq_one_iff_eq hD]
  unfold denomD
  push_cast
  ring

lemma aStar_add_mul_bStar {n : ℕ} (hn : 4 ≤ n) :
    aStar n + ((n - 2 : ℕ) : ℝ) * bStar n = 1 := by
  have hD : (denomD n : ℝ) ≠ 0 := (denomD_pos_real hn).ne'
  have hnm : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this]; push_cast; ring
  unfold aStar bStar
  rw [mul_div_assoc', ← add_div, div_eq_one_iff_eq hD]
  unfold denomD
  push_cast
  rw [hnm]
  ring

lemma inFace_Xstar {n : ℕ} (hn : 4 ≤ n) : InFace (Xstar n) := by
  have hn0 : 0 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  have hrow : ∀ i : Fin n, ∑ j : Fin n, Xstar n i j = 1 := by
    intro i
    by_cases hi : i = z0
    · subst hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have h00 : Xstar n z0 z0 = tStar n := by simp [Xstar, z0]
      have hrest : ∑ j ∈ Finset.univ.erase z0, Xstar n z0 j =
          ((n - 1 : ℕ) : ℝ) * aStar n := by
        have hcongr : ∀ j ∈ Finset.univ.erase z0, Xstar n z0 j = aStar n := by
          intro j hj
          have hne : j.val ≠ 0 := by
            intro hval
            exact (Finset.mem_erase.mp hj).1 (Fin.ext hval)
          simp [Xstar, z0, hne]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h00, hrest]
      exact tStar_add_mul_aStar hn
    · have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hi_mem : i ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have h1 : Xstar n i z0 = aStar n := by simp [Xstar, hi0, z0]
      have h2 : Xstar n i i = 0 := by simp [Xstar, hi0]
      have h3 : ∑ j ∈ (Finset.univ.erase z0).erase i, Xstar n i j =
          ((n - 2 : ℕ) : ℝ) * bStar n := by
        have hcongr : ∀ j ∈ (Finset.univ.erase z0).erase i, Xstar n i j = bStar n := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjz : j ≠ z0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj0 : j.val ≠ 0 := fun h => hjz (Fin.ext h)
          simp [Xstar, hi0, hj0, Ne.symm hji]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
            Finset.card_erase_of_mem hi_mem,
            Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
      rw [h1, h2, h3, zero_add]
      exact aStar_add_mul_bStar hn
  refine ⟨?_, hrow, ?_, ?_⟩
  · intro i j
    by_cases h : Allowed i j
    · exact (pos_Xstar hn i j h).le
    · unfold Allowed at h; push Not at h
      rcases h with ⟨rfl, hi⟩
      simp [Xstar, hi]
  · intro j
    have : ∀ i, Xstar n i j = Xstar n j i := fun i => Xstar_symm i j
    simp_rw [this]
    exact hrow j
  · intro i j h
    unfold Allowed at h; push Not at h
    rcases h with ⟨rfl, hi⟩
    simp [Xstar, hi]

/-! ### 3. Permanent cofactors and exact permanent of `Xstar` -/

/-- The `(i, j)` permanent cofactor of `M`: sum over permutations sending column `j` to row `i`. -/
private def permCofactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => σ j = i),
    ∏ k ∈ Finset.univ.erase j, M (σ k) k

lemma permanent_eq_sum_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    M.permanent = ∑ i : Fin n, M i j * permCofactor M i j := by
  unfold Matrix.permanent permCofactor
  simp_rw [Finset.mul_sum]
  have hrew : ∀ i : Fin n,
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => σ j = i),
        M i j * ∏ k ∈ Finset.univ.erase j, M (σ k) k =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => σ j = i),
        ∏ k : Fin n, M (σ k) k := by
    intro i
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [← hσ]
    exact Finset.mul_prod_erase Finset.univ (fun k => M (σ k) k) (Finset.mem_univ j)
  rw [Finset.sum_congr rfl (fun i _ => hrew i), ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ; simp
  · intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσa hσb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσa hσb
    exact hab (hσa.symm.trans hσb)

lemma permCofactor_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    permCofactor Mᵀ j i = permCofactor M i j := by
  unfold permCofactor
  refine Finset.sum_bij (fun σ _ => σ.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact σ.symm_apply_eq.mpr hσ.symm
  · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.injective h
  · intro τ hτ
    refine ⟨τ.symm, ?_, τ.symm_symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact τ.symm_apply_eq.mpr hτ.symm
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine Finset.prod_bij (fun k _ => σ k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_erase] at hk ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro hEq
      exact hk.1 (σ.injective (hEq.trans hσ.symm))
    · intro k₁ _ k₂ _ h; exact σ.injective h
    · intro l hl
      refine ⟨σ.symm l, ?_, σ.apply_symm_apply l⟩
      rw [Finset.mem_erase] at hl ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro hEq
      have : l = σ i := by rw [← hEq, σ.apply_symm_apply]
      exact hl.1 (this.trans hσ)
    · intro k _
      simp [Matrix.transpose_apply]

lemma permanent_eq_sum_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    M.permanent = ∑ j : Fin n, M i j * permCofactor M i j := by
  rw [← Matrix.permanent_transpose, permanent_eq_sum_col Mᵀ i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, permCofactor_transpose]

lemma permCofactor_symm_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, M i j = M j i) (i j : Fin n) :
    permCofactor M j i = permCofactor M i j := by
  have hMT : Mᵀ = M := Matrix.ext fun a b => hM b a
  rw [← permCofactor_transpose, hMT]

/-- Permutations of `Fin n` fixing `z0` correspond bijectively to `Perm {x : Fin n // x ≠ z0}`. -/
private def permFixEquiv {n : ℕ} (z0 : Fin n) :
    {σ : Perm (Fin n) // σ z0 = z0} ≃ Perm {x : Fin n // x ≠ z0} where
  toFun := fun ⟨σ, hσ⟩ =>
    { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun h => hx (σ.injective (h.trans hσ.symm))⟩
      invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, fun h => hy (by have := congrArg σ h; simpa [hσ] using this)⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) }
  invFun := fun τ =>
    ⟨{ toFun := fun x => if hx : x = z0 then z0 else (τ ⟨x, hx⟩).1
       invFun := fun y => if hy : y = z0 then z0 else (τ.symm ⟨y, hy⟩).1
       left_inv := fun x => by
         by_cases hx : x = z0
         · simp [hx]
         · have hne : (τ ⟨x, hx⟩).1 ≠ z0 := (τ ⟨x, hx⟩).2
           simp [hx, hne]
       right_inv := fun y => by
         by_cases hy : y = z0
         · simp [hy]
         · have hne : (τ.symm ⟨y, hy⟩).1 ≠ z0 := (τ.symm ⟨y, hy⟩).2
           simp [hy, hne] },
     by simp⟩
  left_inv := fun ⟨σ, hσ⟩ => by
    apply Subtype.ext; ext x
    by_cases hx : x = z0
    · simp [hx, hσ]
    · simp [hx]
  right_inv := fun τ => by
    ext ⟨x, hx⟩; simp [hx]

lemma permCofactor_Xstar_zero_zero {n : ℕ} (hn : 4 ≤ n) :
    permCofactor (Xstar n) ⟨0, by omega⟩ ⟨0, by omega⟩ = pStar n := by
  let z0 : Fin n := ⟨0, by omega⟩
  unfold permCofactor pStar
  -- A permutation σ with σ z0 = z0 contributes bStar^(n-1) if it is a derangement on univ.erase z0, else 0.
  let S := Finset.univ.filter (fun σ : Perm (Fin n) => σ z0 = z0)
  let Dset := S.filter (fun σ => ∀ k ∈ Finset.univ.erase z0, σ k ≠ k)
  have hsum_eq : ∑ σ ∈ S, ∏ k ∈ Finset.univ.erase z0, Xstar n (σ k) k =
      ∑ σ ∈ Dset, (bStar n) ^ (n - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun σ => ∀ k ∈ Finset.univ.erase z0, σ k ≠ k)]
    have hzero : ∑ σ ∈ S.filter (fun σ => ¬ ∀ k ∈ Finset.univ.erase z0, σ k ≠ k),
        ∏ k ∈ Finset.univ.erase z0, Xstar n (σ k) k = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      simp only [Finset.mem_filter, not_forall, not_not] at hσ
      rcases hσ.2 with ⟨k, hk, hfix⟩
      refine Finset.prod_eq_zero hk ?_
      have hk0 : k.val ≠ 0 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
      rw [hfix]; simp [Xstar, hk0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Dset, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hcongr : ∀ k ∈ Finset.univ.erase z0, Xstar n (σ k) k = bStar n := by
      intro k hk
      have hk_ne : k ≠ z0 := (Finset.mem_erase.mp hk).1
      have hk0 : k.val ≠ 0 := fun hv => hk_ne (Fin.ext hv)
      have hsk_ne : σ k ≠ z0 := fun h => hk_ne (σ.injective (h.trans hσ.1.symm))
      have hsk0 : (σ k).val ≠ 0 := fun hv => hsk_ne (Fin.ext hv)
      have hne : σ k ≠ k := hσ.2 k hk
      simp [Xstar, hk0, hsk0, hne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Show Dset.card = numDerangements (n - 1)
  have hcard : Dset.card = Fintype.card (derangements {x : Fin n // x ≠ z0}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun σ hσ =>
        ⟨permFixEquiv z0 ⟨σ, (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2⟩, ?_⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ⟨x, hx⟩
      have hD := (Finset.mem_filter.mp hσ).2
      have hne := hD x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
      intro hEq
      exact hne (congrArg Subtype.val hEq)
    · intro σ₁ hσ₁ σ₂ hσ₂ hEq
      have h1 : permFixEquiv z0 ⟨σ₁, (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₁).1).2⟩ =
          permFixEquiv z0 ⟨σ₂, (Finset.mem_filter.mp (Finset.mem_filter.mp hσ₂).1).2⟩ :=
        congrArg Subtype.val hEq
      exact congrArg Subtype.val ((permFixEquiv z0).injective h1)
    · intro ⟨τ, hτ⟩ _
      let p := (permFixEquiv z0).symm τ
      refine ⟨p.1, ?_, ?_⟩
      · simp only [Dset, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨p.2, fun k hk => ?_⟩
        have hk' : k ≠ z0 := (Finset.mem_erase.mp hk).1
        have hτk := hτ ⟨k, hk'⟩
        intro hfix
        apply hτk
        apply Subtype.ext
        have : p.1 k = (τ ⟨k, hk'⟩).1 := by simp [p, permFixEquiv, hk']
        exact this.symm.trans hfix
      · apply Subtype.ext
        exact (permFixEquiv z0).apply_symm_apply τ
  rw [hcard, card_derangements_eq_numDerangements]
  have hsubcard : Fintype.card {x : Fin n // x ≠ z0} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hsubcard]

/-- Count permutations of `Fin n` with `σ j = z0` and no fixed points outside `z0`. -/
lemma permCofactor_Xstar_zero_tail {n : ℕ} (hn : 4 ≤ n) (j : Fin n) (hj : j.val ≠ 0) :
    permCofactor (Xstar n) ⟨0, by omega⟩ j = pStar n := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hjz : j ≠ z0 := fun h => hj (by rw [h])
  unfold permCofactor
  -- Note: for σ with σ j = z0, each k ∈ univ.erase j satisfies:
  -- if k = z0: σ z0 ≠ z0 (since σ j = z0 and j ≠ z0), so Xstar (σ z0) z0 = aStar n!
  -- if k ≠ z0: if σ k = k, Xstar k k = 0; else since σ k ≠ z0 (as σ j = z0, k ≠ j), Xstar (σ k) k = bStar n!
  let S := Finset.univ.filter (fun σ : Perm (Fin n) => σ j = z0)
  let Dset := S.filter (fun σ => ∀ k ∈ (Finset.univ.erase j).erase z0, σ k ≠ k)
  have hsum_eq : ∑ σ ∈ S, ∏ k ∈ Finset.univ.erase j, Xstar n (σ k) k =
      ∑ σ ∈ Dset, aStar n * (bStar n) ^ (n - 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun σ => ∀ k ∈ (Finset.univ.erase j).erase z0, σ k ≠ k)]
    have hzero : ∑ σ ∈ S.filter (fun σ => ¬ ∀ k ∈ (Finset.univ.erase j).erase z0, σ k ≠ k),
        ∏ k ∈ Finset.univ.erase j, Xstar n (σ k) k = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      simp only [Finset.mem_filter, not_forall, not_not] at hσ
      rcases hσ.2 with ⟨k, hk, hfix⟩
      have hk_mem : k ∈ Finset.univ.erase j := (Finset.mem_erase.mp hk).2
      have hk0 : k.val ≠ 0 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
      refine Finset.prod_eq_zero hk_mem ?_
      rw [hfix]; simp [Xstar, hk0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Dset, S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hz0_mem : z0 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjz.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hz0_mem]
    have hsz0 : (σ z0).val ≠ 0 := by
      intro hv
      have : σ z0 = z0 := Fin.ext hv
      exact hjz (σ.injective (hσ.1.trans this.symm))
    have hfirst : Xstar n (σ z0) z0 = aStar n := by simp [Xstar, hsz0, z0]
    have hrest : ∏ k ∈ (Finset.univ.erase j).erase z0, Xstar n (σ k) k = (bStar n) ^ (n - 2) := by
      have hcongr : ∀ k ∈ (Finset.univ.erase j).erase z0, Xstar n (σ k) k = bStar n := by
        intro k hk
        have hkz : k ≠ z0 := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk0 : k.val ≠ 0 := fun hv => hkz (Fin.ext hv)
        have hsk0 : (σ k).val ≠ 0 := by
          intro hv
          exact hkj (σ.injective ((Fin.ext hv).trans hσ.1.symm))
        have hne : σ k ≠ k := hσ.2 k hk
        simp [Xstar, hk0, hsk0, hne]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
          Finset.card_erase_of_mem hz0_mem,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hfirst, hrest]
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
  -- Count Dset via two direct explicit equivalences:
  let D1 := Finset.univ.filter (fun σ : Perm (Fin n) =>
    σ j = z0 ∧ σ z0 ≠ j ∧ ∀ k : Fin n, k ≠ z0 → k ≠ j → σ k ≠ k)
  let D2 := Finset.univ.filter (fun σ : Perm (Fin n) =>
    σ j = z0 ∧ σ z0 = j ∧ ∀ k : Fin n, k ≠ z0 → k ≠ j → σ k ≠ k)
  have hD_split : Dset.card = D1.card + D2.card := by
    have hdisj : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext σ
    simp only [Dset, S, D1, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : σ z0 = j
      · exact Or.inr ⟨h1, h, fun k hkz hkj => h2 k ⟨hkz, hkj, trivial⟩⟩
      · exact Or.inl ⟨h1, h, fun k hkz hkj => h2 k ⟨hkz, hkj, trivial⟩⟩
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, fun k hk => h2 k hk.1 hk.2.1⟩
  have hD1_card : D1.card = numDerangements (n - 1) := by
    have hbij : D1.card = Fintype.card (derangements {x : Fin n // x ≠ z0}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun σ hσ =>
          ⟨permFixEquiv z0 ⟨σ * Equiv.swap z0 j, by
            simp [Equiv.swap_apply_left, (Finset.mem_filter.mp hσ).2.1]⟩,
           fun ⟨x, hx⟩ hEq => by
             have hmem := (Finset.mem_filter.mp hσ).2
             have hv : (σ * Equiv.swap z0 j) x = x := congrArg Subtype.val hEq
             by_cases hxj : x = j
             · subst hxj; simp [Equiv.swap_apply_right] at hv; exact hmem.2.1 hv
             · simp [Equiv.swap_apply_of_ne_of_ne hx hxj] at hv; exact hmem.2.2 x hx hxj hv⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun σ₁ _ σ₂ _ hEq => mul_right_cancel (congrArg Subtype.val ((permFixEquiv z0).injective (congrArg Subtype.val hEq))))
        (fun ⟨τ, hτ⟩ _ => by
          let p := (permFixEquiv z0).symm τ
          refine ⟨p.1 * Equiv.swap z0 j, ?_, ?_⟩
          · simp only [D1, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [Equiv.swap_apply_right, p.2], ?_, ?_⟩
            · simp only [Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
              intro hfix
              exact hτ ⟨j, hjz⟩ (Subtype.ext (by
                have hpj : p.1 j = (τ ⟨j, hjz⟩).1 := by simp [p, permFixEquiv, hjz]
                exact hpj.symm.trans hfix))
            · intro k hkz hkj
              simp only [Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hkz hkj]
              intro hfix
              exact hτ ⟨k, hkz⟩ (Subtype.ext (by
                have hpk : p.1 k = (τ ⟨k, hkz⟩).1 := by simp [p, permFixEquiv, hkz]
                exact hpk.symm.trans hfix))
          · apply Subtype.ext
            have hmul : p.1 * Equiv.swap z0 j * Equiv.swap z0 j = p.1 := by
              rw [mul_assoc, Equiv.swap_mul_self, mul_one]
            have hsub : (⟨p.1 * Equiv.swap z0 j * Equiv.swap z0 j, by rw [hmul]; exact p.2⟩ :
                {σ : Perm (Fin n) // σ z0 = z0}) = p := Subtype.ext hmul
            exact (congrArg (permFixEquiv z0) hsub).trans ((permFixEquiv z0).apply_symm_apply τ))
    rw [hbij, card_derangements_eq_numDerangements, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
  have hD2_card : D2.card = numDerangements (n - 2) := by
    let T := {x : Fin n // x ≠ z0 ∧ x ≠ j}
    have hbij : D2.card = Fintype.card (derangements T) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun σ hσ =>
          let hm := (Finset.mem_filter.mp hσ).2
          ⟨{ toFun := fun ⟨x, hx⟩ =>
               ⟨σ x, ⟨fun h => hx.2 (σ.injective (h.trans hm.1.symm)),
                      fun h => hx.1 (σ.injective (h.trans hm.2.1.symm))⟩⟩
             invFun := fun ⟨y, hy⟩ =>
               ⟨σ.symm y, ⟨fun h => hy.2 (by have := congrArg σ h; simpa [hm.2.1] using this),
                           fun h => hy.1 (by have := congrArg σ h; simpa [hm.1] using this)⟩⟩
             left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
             right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) },
           fun ⟨x, hx⟩ hEq => hm.2.2 x hx.1 hx.2 (congrArg Subtype.val hEq)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun σ₁ hσ₁ σ₂ hσ₂ hEq => by
          have hm1 := (Finset.mem_filter.mp hσ₁).2
          have hm2 := (Finset.mem_filter.mp hσ₂).2
          refine Equiv.ext fun x => ?_
          by_cases hxz : x = z0
          · subst hxz; exact hm1.2.1.trans hm2.2.1.symm
          · by_cases hxj : x = j
            · subst hxj; exact hm1.1.trans hm2.1.symm
            · exact congrArg (fun τ : derangements T => (τ.1 ⟨x, ⟨hxz, hxj⟩⟩).1) hEq)
        (fun ⟨τ, hτ⟩ _ => by
          let σ : Perm (Fin n) :=
            { toFun := fun x =>
                if hxz : x = z0 then j
                else if hxj : x = j then z0
                else (τ ⟨x, ⟨hxz, hxj⟩⟩).1
              invFun := fun y =>
                if hyz : y = z0 then j
                else if hyj : y = j then z0
                else (τ.symm ⟨y, ⟨hyz, hyj⟩⟩).1
              left_inv := fun x => by
                by_cases hxz : x = z0
                · simp [hxz, hjz]
                · by_cases hxj : x = j
                  · simp [hxj]
                  · have hm := (τ ⟨x, ⟨hxz, hxj⟩⟩).2
                    simp [hxz, hxj, hm.1, hm.2]
              right_inv := fun y => by
                by_cases hyz : y = z0
                · simp [hyz, hjz]
                · by_cases hyj : y = j
                  · simp [hyj]
                  · have hm := (τ.symm ⟨y, ⟨hyz, hyj⟩⟩).2
                    simp [hyz, hyj, hm.1, hm.2] }
          refine ⟨σ, ?_, ?_⟩
          · simp only [D2, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [σ, hjz], by simp [σ], fun k hkz hkj hfix => ?_⟩
            simp only [σ, Equiv.coe_fn_mk, hkz, hkj, ↓reduceDIte] at hfix
            exact hτ ⟨k, ⟨hkz, hkj⟩⟩ (Subtype.ext hfix)
          · apply Subtype.ext; ext ⟨x, hx⟩; simp [σ, hx.1, hx.2])
    rw [hbij, card_derangements_eq_numDerangements]
    have hcardT : Fintype.card T = n - 2 := by
      have hEq : Fintype.card T = ((Finset.univ.erase j).erase z0).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp [and_comm]
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjz.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hcardT]
  have hcard : Dset.card = numDerangements (n - 1) + numDerangements (n - 2) := by
    rw [hD_split, hD1_card, hD2_card]
  rw [hcard]
  -- Algebra: (d(n-1) + d(n-2)) * aStar n * bStar n ^ (n - 2) = d(n-1) * bStar n ^ (n - 1) = pStar n!
  unfold pStar aStar bStar
  have hpow : (n - 1 : ℕ) = (n - 2) + 1 := by omega
  rw [hpow, pow_succ]
  push_cast
  ring

lemma permanent_Xstar {n : ℕ} (hn : 4 ≤ n) : (Xstar n).permanent = pStar n := by
  let z0 : Fin n := ⟨0, by omega⟩
  rw [permanent_eq_sum_row (Xstar n) z0]
  have hcongr : ∀ j : Fin n, Xstar n z0 j * permCofactor (Xstar n) z0 j = Xstar n z0 j * pStar n := by
    intro j
    by_cases hj : j.val = 0
    · have hjz : j = z0 := Fin.ext hj
      rw [hjz, permCofactor_Xstar_zero_zero hn]
    · rw [permCofactor_Xstar_zero_tail hn j hj]
  rw [Finset.sum_congr rfl (fun j _ => hcongr j), ← Finset.sum_mul,
      (inFace_Xstar hn).2.1 z0, one_mul]

/-- By symmetry of `Xstar` under tail permutations, all off-diagonal tail cofactors equal `pStar`. -/
lemma permCofactor_Xstar_tail_offdiag {n : ℕ} (hn : 4 ≤ n) (i j : Fin n)
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j) :
    permCofactor (Xstar n) i j = pStar n := by
  -- First show all off-diagonal tail cofactors in row i are equal!
  let z0 : Fin n := ⟨0, by omega⟩
  have hiz : i ≠ z0 := fun h => hi (by rw [h])
  have h_eq_all : ∀ j' : Fin n, j'.val ≠ 0 → i ≠ j' →
      permCofactor (Xstar n) i j' = permCofactor (Xstar n) i j := by
    intro j' hj' hij'
    by_cases hjj' : j' = j
    · rw [hjj']
    · let τ : Perm (Fin n) := Equiv.swap j j'
      have hτ0 : τ z0 = z0 := Equiv.swap_apply_of_ne_of_ne
        (fun h => hj (by rw [← h])) (fun h => hj' (by rw [← h]))
      have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hij hij'
      have hinv : ∀ a b, Xstar n (τ a) (τ b) = Xstar n a b := by
        intro a b
        have ha0 : (τ a).val = 0 ↔ a.val = 0 := by
          constructor
          · intro h; have : τ a = z0 := Fin.ext h
            have : a = z0 := τ.injective (this.trans hτ0.symm); simp [this, z0]
          · intro h; have : a = z0 := Fin.ext h; rw [this, hτ0]
        have hb0 : (τ b).val = 0 ↔ b.val = 0 := by
          constructor
          · intro h; have : τ b = z0 := Fin.ext h
            have : b = z0 := τ.injective (this.trans hτ0.symm); simp [this, z0]
          · intro h; have : b = z0 := Fin.ext h; rw [this, hτ0]
        unfold Xstar
        simp only [ha0, hb0, τ.injective.eq_iff]
      unfold permCofactor
      refine Finset.sum_bij (fun σ _ => τ * σ * τ) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [τ, Equiv.swap_apply_left, hσ, hτi]
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel (mul_right_cancel h)
      · intro σ hσ
        refine ⟨τ * σ * τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          simp [τ, Equiv.swap_apply_right, hσ, hτi]
        · simp [mul_assoc, τ]
      · intro σ _
        refine Finset.prod_bij (fun k _ => τ k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_erase] at hk ⊢
          refine ⟨?_, Finset.mem_univ _⟩
          intro hEq
          have : k = j' := τ.injective (hEq.trans (Equiv.swap_apply_right j j').symm)
          exact hk.1 this
        · intro k₁ _ k₂ _ h; exact τ.injective h
        · intro l hl
          refine ⟨τ l, ?_, by simp [τ]⟩
          rw [Finset.mem_erase] at hl ⊢
          refine ⟨?_, Finset.mem_univ _⟩
          intro hEq
          have : l = j := τ.injective (hEq.trans (Equiv.swap_apply_left j j').symm)
          exact hl.1 this
        · intro k _
          have h1 : (τ * σ * τ) (τ k) = τ (σ k) := by simp [τ]
          rw [h1, hinv]
  -- Now expand permanent_Xstar along row i!
  have hexp := permanent_eq_sum_row (Xstar n) i
  rw [permanent_Xstar hn] at hexp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at hexp
  have hi_mem : i ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr ⟨hiz, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hi_mem] at hexp
  have h1 : Xstar n i z0 = aStar n := by simp [Xstar, hi, z0]
  have h2 : permCofactor (Xstar n) i z0 = pStar n := by
    rw [permCofactor_symm_eq Xstar_symm]
    exact permCofactor_Xstar_zero_tail hn i hi
  have h3 : Xstar n i i = 0 := by simp [Xstar, hi]
  have h4 : ∑ k ∈ (Finset.univ.erase z0).erase i, Xstar n i k * permCofactor (Xstar n) i k =
      ((n - 2 : ℕ) : ℝ) * bStar n * permCofactor (Xstar n) i j := by
    have hcongr : ∀ k ∈ (Finset.univ.erase z0).erase i,
        Xstar n i k * permCofactor (Xstar n) i k = bStar n * permCofactor (Xstar n) i j := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkz : k ≠ z0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk0 : k.val ≠ 0 := fun hv => hkz (Fin.ext hv)
      rw [h_eq_all k hk0 (Ne.symm hki)]
      simp [Xstar, hi, hk0, Ne.symm hki]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem hi_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]
  rw [h1, h2, h3, zero_mul, zero_add, h4] at hexp
  have hsum := aStar_add_mul_bStar hn
  have hnb_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) * bStar n := by
    have : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    exact mul_pos this (bStar_pos hn)
  have hmul : ((n - 2 : ℕ) : ℝ) * bStar n * permCofactor (Xstar n) i j =
      ((n - 2 : ℕ) : ℝ) * bStar n * pStar n := by
    have h1a : 1 - aStar n = ((n - 2 : ℕ) : ℝ) * bStar n := by linarith
    have h2' : (1 - aStar n) * pStar n = ((n - 2 : ℕ) : ℝ) * bStar n * pStar n := by rw [h1a]
    linarith
  exact mul_left_cancel₀ hnb_pos.ne' hmul

lemma permCofactor_Xstar_allowed {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (h : Allowed i j) :
    permCofactor (Xstar n) i j = pStar n := by
  by_cases hi : i.val = 0
  · have hiz : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hiz]
    by_cases hj : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
      exact permCofactor_Xstar_zero_zero hn
    · exact permCofactor_Xstar_zero_tail hn j hj
  · by_cases hj : j.val = 0
    · rw [permCofactor_symm_eq Xstar_symm, show j = ⟨0, by omega⟩ from Fin.ext hj]
      exact permCofactor_Xstar_zero_tail hn i hi
    · have hij : i ≠ j := by
        rcases h with hne | hi0
        · exact hne
        · exact absurd hi0 hi
      exact permCofactor_Xstar_tail_offdiag hn i j hi hj hij

lemma first_variation_Xstar_eq_zero {n : ℕ} (hn : 4 ≤ n)
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : InTangent V) :
    ∑ i : Fin n, ∑ j : Fin n, V i j * permCofactor (Xstar n) i j = 0 := by
  have hcongr : ∀ i j : Fin n, V i j * permCofactor (Xstar n) i j = V i j * pStar n := by
    intro i j
    by_cases h : Allowed i j
    · rw [permCofactor_Xstar_allowed hn i j h]
    · rw [hV.2 i j h, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcongr i j]
  have hrow0 : ∀ i : Fin n, ∑ j : Fin n, V i j * pStar n = 0 := fun i => by
    rw [← Finset.sum_mul, hV.1.1 i, zero_mul]
  simp [hrow0]

/-! ### 4. Invariant line comparison `pStar n < d_n / (n - 1)^n` -/

lemma pStar_lt_zero_diag {n : ℕ} (hn : 4 ≤ n) :
    pStar n < (numDerangements n : ℝ) / ((n - 1 : ℝ) ^ n) := by
  -- Evaluate p(u) = u * b(u)^m * d_m + a(u)^2 * b(u)^(m-1) * d_n at u = 0 and u = tStar n,
  -- where a(u) = (1 - u)/m, b(u) = (m - 1 + u)/(m*(m - 1)), m = n - 1.
  let m : ℕ := n - 1
  have hm : 3 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1R : (0 : ℝ) < ((m : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let dm : ℝ := (numDerangements m : ℝ)
  let dm1 : ℝ := (numDerangements (m - 1) : ℝ)
  let dn : ℝ := (numDerangements n : ℝ)
  have hdn : dn = (m : ℝ) * (dm + dm1) := by
    have hnat : numDerangements n = m * (numDerangements (m - 1) + numDerangements m) := by
      have hn' : n = (m - 1) + 2 := by omega
      have hm' : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hn', numDerangements_add_two]
      rw [← hm']
    dsimp [dn, dm, dm1]
    rw [hnat]
    push_cast
    ring
  let bFun : ℝ → ℝ := fun u => ((m : ℝ) - 1 + u) / ((m : ℝ) * ((m : ℝ) - 1))
  let aFun : ℝ → ℝ := fun u => (1 - u) / (m : ℝ)
  let pFun : ℝ → ℝ := fun u =>
    u * (bFun u) ^ m * dm + (aFun u) ^ 2 * (bFun u) ^ (m - 1) * dn
  -- Show pFun 0 = d_n / m^n
  have hp0 : pFun 0 = (numDerangements n : ℝ) / ((n - 1 : ℝ) ^ n) := by
    have hmn : (m : ℝ) = (n : ℝ) - 1 := by
      have : m + 1 = n := by omega
      have : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    have hb0 : bFun 0 = 1 / (m : ℝ) := by
      dsimp [bFun]; field_simp [hmR.ne', hm1R.ne']; ring
    have ha0 : aFun 0 = 1 / (m : ℝ) := by dsimp [aFun]; ring
    dsimp [pFun]
    rw [hb0, ha0, zero_mul, zero_mul, zero_add]
    have hpow : (1 / (m : ℝ)) ^ 2 * (1 / (m : ℝ)) ^ (m - 1) = 1 / (m : ℝ) ^ n := by
      rw [← pow_add, one_div_pow]
      have : 2 + (m - 1) = n := by omega
      rw [this]
    rw [hpow, hmn]
    ring
  -- Show pFun (tStar n) = pStar n
  have hpt : pFun (tStar n) = pStar n := by
    have hD_pos : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
    have ha_eq : aFun (tStar n) = aStar n := by
      have h1 := tStar_add_mul_aStar hn
      dsimp [aFun]
      have : (m : ℝ) * aStar n = 1 - tStar n := by linarith
      rw [← this]; field_simp [hmR.ne']
    have hb_eq : bFun (tStar n) = bStar n := by
      have h1 := tStar_add_mul_aStar hn
      have h2 := aStar_add_mul_bStar hn
      have hm2 : ((n - 2 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : (n - 2) + 1 = m := by omega
        have : ((n - 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
        linarith
      rw [hm2] at h2
      dsimp [bFun]
      have hcomb : (m : ℝ) * ((m : ℝ) - 1) * bStar n = (m : ℝ) - 1 + tStar n := by
        nlinarith
      rw [← hcomb]; field_simp [hmR.ne', hm1R.ne']
    dsimp [pFun]; unfold pStar
    rw [ha_eq, hb_eq]
    have hpow : (bStar n) ^ m = (bStar n) ^ (m - 1) * bStar n := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hpow, hdn]
    have hkey : tStar n * bStar n * dm + (aStar n) ^ 2 * ((m : ℝ) * (dm + dm1)) =
        dm * bStar n := by
      have h1 := tStar_add_mul_aStar hn
      have h2 := aStar_add_mul_bStar hn
      -- Direct substitution in terms of dm, dm1, denomD n!
      unfold tStar aStar bStar denomD
      have hm_eq : n - 1 = m := rfl
      have hm2_eq : n - 2 = m - 1 := by omega
      rw [hm_eq, hm2_eq]
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : (m - 1) + 1 = m := by omega
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
        linarith
      push_cast
      rw [hm1_cast]
      change ((m : ℝ) - 1) * dm1 / ((m : ℝ) * dm + ((m : ℝ) - 1) * dm1) *
          ((dm + dm1) / ((m : ℝ) * dm + ((m : ℝ) - 1) * dm1)) * dm +
          (dm / ((m : ℝ) * dm + ((m : ℝ) - 1) * dm1)) ^ 2 * ((m : ℝ) * (dm + dm1)) =
          dm * ((dm + dm1) / ((m : ℝ) * dm + ((m : ℝ) - 1) * dm1))
      have hDne' : (m : ℝ) * dm + ((m : ℝ) - 1) * dm1 ≠ 0 := by
        have : (denomD n : ℝ) = (m : ℝ) * dm + ((m : ℝ) - 1) * dm1 := by
          unfold denomD; rw [hm_eq, hm2_eq]; push_cast; rw [hm1_cast]
        rw [← this]; exact hD_pos.ne'
      field_simp [hDne']
      ring
    calc
      tStar n * ((bStar n) ^ (m - 1) * bStar n) * dm +
          (aStar n) ^ 2 * (bStar n) ^ (m - 1) * ((m : ℝ) * (dm + dm1))
        = (bStar n) ^ (m - 1) * (tStar n * bStar n * dm + (aStar n) ^ 2 * ((m : ℝ) * (dm + dm1))) := by ring
      _ = (bStar n) ^ (m - 1) * (dm * bStar n) := by rw [hkey]
      _ = dm * ((bStar n) ^ (m - 1) * bStar n) := by ring
  -- Now prove pFun (tStar n) < pFun 0 by showing deriv pFun u < 0 for u ∈ (0, tStar n)!
  rw [← hpt, ← hp0]
  have ht_pos : 0 < tStar n := tStar_pos hn
  have hderiv : ∀ u : ℝ, HasDerivAt pFun
      ((bFun u) ^ (m - 2) *
        (dm * (bFun u) ^ 2 + u * dm * (m : ℝ) * (bFun u) / ((m : ℝ) * ((m : ℝ) - 1)) -
         2 * (aFun u) * (bFun u) * dn / (m : ℝ) +
         (aFun u) ^ 2 * ((m : ℝ) - 1) * dn / ((m : ℝ) * ((m : ℝ) - 1)))) u := by
    intro u
    have hdb : HasDerivAt bFun (1 / ((m : ℝ) * ((m : ℝ) - 1))) u := by
      have h1 : HasDerivAt (fun x : ℝ => (m : ℝ) - 1 + x) 1 u := (hasDerivAt_id u).const_add _
      exact h1.div_const ((m : ℝ) * ((m : ℝ) - 1))
    have hda : HasDerivAt aFun (-1 / (m : ℝ)) u := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        have h0 := (hasDerivAt_id u).const_sub (1 : ℝ)
        simpa using h0
      exact h1.div_const (m : ℝ)
    have hbm : HasDerivAt (fun x => (bFun x) ^ m)
        ((m : ℝ) * (bFun u) ^ (m - 1) * (1 / ((m : ℝ) * ((m : ℝ) - 1)))) u :=
      (hasDerivAt_pow m (bFun u)).comp u hdb
    have hbm1 : HasDerivAt (fun x => (bFun x) ^ (m - 1))
        (((m - 1 : ℕ) : ℝ) * (bFun u) ^ (m - 2) * (1 / ((m : ℝ) * ((m : ℝ) - 1)))) u := by
      have h := (hasDerivAt_pow (m - 1) (bFun u)).comp u hdb
      have hsub : m - 1 - 1 = m - 2 := by omega
      rwa [hsub] at h
    have ha2 : HasDerivAt (fun x => (aFun x) ^ 2)
        ((2 : ℕ) * (aFun u) ^ (2 - 1) * (-1 / (m : ℝ))) u :=
      (hasDerivAt_pow 2 (aFun u)).comp u hda
    have hterm1 : HasDerivAt (fun x => x * (bFun x) ^ m * dm)
        ((1 * (bFun u) ^ m + u * ((m : ℝ) * (bFun u) ^ (m - 1) * (1 / ((m : ℝ) * ((m : ℝ) - 1))))) * dm) u :=
      ((hasDerivAt_id u).mul hbm).mul_const dm
    have hterm2 : HasDerivAt (fun x => (aFun x) ^ 2 * (bFun x) ^ (m - 1) * dn)
        ((((2 : ℕ) * (aFun u) ^ (2 - 1) * (-1 / (m : ℝ))) * (bFun u) ^ (m - 1) +
          (aFun u) ^ 2 * (((m - 1 : ℕ) : ℝ) * (bFun u) ^ (m - 2) * (1 / ((m : ℝ) * ((m : ℝ) - 1))))) * dn) u :=
      (ha2.mul hbm1).mul_const dn
    have hsum : HasDerivAt pFun
        ((1 * (bFun u) ^ m + u * ((m : ℝ) * (bFun u) ^ (m - 1) * (1 / ((m : ℝ) * ((m : ℝ) - 1))))) * dm +
         (((2 : ℕ) * (aFun u) ^ (2 - 1) * (-1 / (m : ℝ))) * (bFun u) ^ (m - 1) +
          (aFun u) ^ 2 * (((m - 1 : ℕ) : ℝ) * (bFun u) ^ (m - 2) * (1 / ((m : ℝ) * ((m : ℝ) - 1))))) * dn) u :=
      hterm1.add hterm2
    refine hsum.congr_deriv ?_
    have hpm : (bFun u) ^ m = (bFun u) ^ (m - 2) * (bFun u) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hpm1 : (bFun u) ^ (m - 1) = (bFun u) ^ (m - 2) * bFun u := by
      have : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hm1c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : (m - 1) + 1 = m := by omega
      have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
      linarith
    rw [hpm, hpm1, hm1c]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hneg : ∀ u ∈ Set.Ioo 0 (tStar n), deriv pFun u < 0 := by
    intro u hu
    rw [(hderiv u).deriv]
    have hu0 : 0 < u := hu.1
    have hut : u < tStar n := hu.2
    have hb_pos : 0 < bFun u := by
      dsimp [bFun]; positivity
    have hfactor :
        dm * (bFun u) ^ 2 + u * dm * (m : ℝ) * (bFun u) / ((m : ℝ) * ((m : ℝ) - 1)) -
        2 * (aFun u) * (bFun u) * dn / (m : ℝ) +
        (aFun u) ^ 2 * ((m : ℝ) - 1) * dn / ((m : ℝ) * ((m : ℝ) - 1))
        = (bFun u + u / ((m : ℝ) - 1)) *
          (((m : ℝ) * dm + ((m : ℝ) - 1) * dm1) / ((m : ℝ) * ((m : ℝ) - 1))) * (u - tStar n) := by
      have hD_pos : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
      set D : ℝ := (m : ℝ) * dm + ((m : ℝ) - 1) * dm1
      have hD_eq : (denomD n : ℝ) = D := by
        unfold denomD
        have hm_eq : n - 1 = m := rfl
        have hm2_eq : n - 2 = m - 1 := by omega
        have hm1c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : (m - 1) + 1 = m := by omega
          have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
          linarith
        rw [hm_eq, hm2_eq]; push_cast; rw [hm1c]
      have ht_eq : tStar n = (((m : ℝ) - 1) * dm1) / D := by
        unfold tStar
        rw [hD_eq]
        have hm2_eq : n - 2 = m - 1 := by omega
        have hm1c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : (m - 1) + 1 = m := by omega
          have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
          linarith
        rw [hm2_eq]; push_cast; rw [hm1c]
      have hDne : D ≠ 0 := by rw [← hD_eq]; exact hD_pos.ne'
      change dm * (bFun u) ^ 2 + u * dm * (m : ℝ) * (bFun u) / ((m : ℝ) * ((m : ℝ) - 1)) -
        2 * (aFun u) * (bFun u) * dn / (m : ℝ) +
        (aFun u) ^ 2 * ((m : ℝ) - 1) * dn / ((m : ℝ) * ((m : ℝ) - 1))
        = (bFun u + u / ((m : ℝ) - 1)) * (D / ((m : ℝ) * ((m : ℝ) - 1))) * (u - tStar n)
      rw [hdn, ht_eq]
      dsimp [aFun, bFun]
      field_simp [hmR.ne', hm1R.ne', hDne]
      dsimp [D]
      ring
    rw [hfactor]
    have h1 : 0 < (bFun u) ^ (m - 2) := pow_pos hb_pos _
    have h2 : 0 < bFun u + u / ((m : ℝ) - 1) := by positivity
    have hdm_pos : 0 < dm := by dsimp [dm]; exact_mod_cast numDerangements_pos (j := m) (by omega)
    have hdm1_pos : 0 < dm1 := by dsimp [dm1]; exact_mod_cast numDerangements_pos (j := m - 1) (by omega)
    have h3 : 0 < ((m : ℝ) * dm + ((m : ℝ) - 1) * dm1) / ((m : ℝ) * ((m : ℝ) - 1)) := by positivity
    have h4 : u - tStar n < 0 := sub_neg.mpr hut
    nlinarith [mul_pos h1 (mul_pos h2 h3)]
  have hanti : StrictAntiOn pFun (Set.Icc 0 (tStar n)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · exact fun u _ => (hderiv u).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact hneg u hu
  exact hanti (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le) ht_pos

/-! ### 1. Permanent multilinearity and derivative along a direction -/

/-- Replacing row `i₀` by `u` and row `i₁` by `v` (with `i₀ ≠ i₁`). -/
private def twoRowMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i₀ i₁ : Fin n)
    (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  updateRow (updateRow M i₀ u) i₁ v

/-- The bilinear permanent form in rows `i₀, i₁`. -/
private def permBilin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i₀ i₁ : Fin n)
    (u v : Fin n → ℝ) : ℝ :=
  (twoRowMat M i₀ i₁ u v).permanent

lemma permanent_updateRow_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (u v : Fin n → ℝ) :
    (updateRow M i (u + v)).permanent =
      (updateRow M i u).permanent + (updateRow M i v).permanent := by
  rw [permanent_eq_sum_row (updateRow M i (u + v)) i,
      permanent_eq_sum_row (updateRow M i u) i,
      permanent_eq_sum_row (updateRow M i v) i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ∀ w : Fin n → ℝ, permCofactor (updateRow M i w) i j = permCofactor M i j := by
    intro w
    unfold permCofactor
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : σ k ≠ i := fun h => (Finset.mem_erase.mp hk).1 (σ.injective (h.trans hσ.symm))
    simp [Matrix.updateRow_ne hne]
  rw [hc (u + v), hc u, hc v]
  simp only [Matrix.updateRow_self, Pi.add_apply]
  ring

lemma permCofactor_updateRow_same {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (w : Fin n → ℝ) :
    permCofactor (updateRow M i w) i j = permCofactor M i j := by
  unfold permCofactor
  refine Finset.sum_congr rfl fun σ hσ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  refine Finset.prod_congr rfl fun k hk => ?_
  have hne : σ k ≠ i := fun h => (Finset.mem_erase.mp hk).1 (σ.injective (h.trans hσ.symm))
  simp [Matrix.updateRow_ne hne]

lemma permanent_updateRow_eq_sum_cofactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (w : Fin n → ℝ) :
    (updateRow M i w).permanent = ∑ j, w j * permCofactor M i j := by
  rw [permanent_eq_sum_row (updateRow M i w) i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.updateRow_self, permCofactor_updateRow_same]

lemma permBilin_self_row0 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (_h : i₀ ≠ i₁) :
    permBilin M i₀ i₁ (M i₀) (M i₀) = ∑ j, M i₀ j * permCofactor M i₁ j := by
  unfold permBilin twoRowMat
  have h1 : updateRow M i₀ (M i₀) = M := by
    ext a b; by_cases ha : a = i₀ <;> simp [ha]
  rw [h1, permanent_updateRow_eq_sum_cofactor]

lemma permBilin_self_row1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (h : i₀ ≠ i₁) :
    permBilin M i₀ i₁ (M i₁) (M i₁) = ∑ j, M i₁ j * permCofactor M i₀ j := by
  unfold permBilin twoRowMat
  have hcomm : updateRow (updateRow M i₀ (M i₁)) i₁ (M i₁) = updateRow M i₀ (M i₁) := by
    ext a b
    by_cases ha : a = i₁
    · subst ha; simp [h.symm]
    · simp [ha]
  rw [hcomm, permanent_updateRow_eq_sum_cofactor]

lemma permBilin_orig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (_h : i₀ ≠ i₁) :
    permBilin M i₀ i₁ (M i₀) (M i₁) = M.permanent := by
  unfold permBilin twoRowMat
  have h1 : updateRow (updateRow M i₀ (M i₀)) i₁ (M i₁) = M := by
    ext a b
    by_cases h1' : a = i₁
    · subst h1'; simp
    · by_cases h0' : a = i₀
      · subst h0'; simp [h1']
      · simp [h1']
  rw [h1]

lemma permBilin_symm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (h : i₀ ≠ i₁)
    (u v : Fin n → ℝ) :
    permBilin M i₀ i₁ u v = permBilin M i₀ i₁ v u := by
  unfold permBilin twoRowMat
  rw [← Matrix.permanent_permute_cols (Equiv.swap i₀ i₁)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases ha0 : a = i₀
  · subst ha0
    simp [Equiv.swap_apply_left, h]
  · by_cases ha1 : a = i₁
    · subst ha1
      simp [Equiv.swap_apply_right, h]
    · simp [Equiv.swap_apply_of_ne_of_ne ha0 ha1, ha0, ha1]

lemma permBilin_add_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (h : i₀ ≠ i₁)
    (u₁ u₂ v : Fin n → ℝ) :
    permBilin M i₀ i₁ (u₁ + u₂) v = permBilin M i₀ i₁ u₁ v + permBilin M i₀ i₁ u₂ v := by
  unfold permBilin twoRowMat
  have hcomm : ∀ w, updateRow (updateRow M i₀ w) i₁ v = updateRow (updateRow M i₁ v) i₀ w := by
    intro w; ext a b
    by_cases h1 : a = i₁
    · subst h1; simp [h.symm]
    · by_cases h0 : a = i₀
      · subst h0; simp [h1]
      · simp [h1, h0]
  rw [hcomm, hcomm, hcomm, permanent_updateRow_add]

lemma permBilin_smul_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (h : i₀ ≠ i₁)
    (c : ℝ) (u v : Fin n → ℝ) :
    permBilin M i₀ i₁ (c • u) v = c * permBilin M i₀ i₁ u v := by
  unfold permBilin twoRowMat
  have hcomm : ∀ w, updateRow (updateRow M i₀ w) i₁ v = updateRow (updateRow M i₁ v) i₀ w := by
    intro w; ext a b
    by_cases h1 : a = i₁
    · subst h1; simp [h.symm]
    · by_cases h0 : a = i₀
      · subst h0; simp [h1]
      · simp [h1, h0]
  rw [hcomm, hcomm, Matrix.permanent_updateRow_smul]

lemma permBilin_add_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (_h : i₀ ≠ i₁)
    (u v₁ v₂ : Fin n → ℝ) :
    permBilin M i₀ i₁ u (v₁ + v₂) = permBilin M i₀ i₁ u v₁ + permBilin M i₀ i₁ u v₂ := by
  unfold permBilin twoRowMat
  exact permanent_updateRow_add _ _ _ _

lemma permBilin_smul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (_h : i₀ ≠ i₁)
    (c : ℝ) (u v : Fin n → ℝ) :
    permBilin M i₀ i₁ u (c • v) = c * permBilin M i₀ i₁ u v := by
  unfold permBilin twoRowMat
  exact Matrix.permanent_updateRow_smul _ _ _ _

/-- Directional derivative of `Matrix.permanent` at `Y` along `V`. -/
lemma hasDerivAt_permanent_line {n : ℕ} (Y V : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (Y + t • V).permanent)
      (∑ i : Fin n, ∑ j : Fin n, V i j * permCofactor Y i j) 0 := by
  unfold Matrix.permanent
  have hterm : ∀ σ : Perm (Fin n),
      HasDerivAt (fun t : ℝ => ∏ j : Fin n, (Y + t • V) (σ j) j)
        (∑ j : Fin n, V (σ j) j * ∏ k ∈ Finset.univ.erase j, Y (σ k) k) 0 := by
    intro σ
    have hprod : HasDerivAt (fun t : ℝ => ∏ j : Fin n, (Y + t • V) (σ j) j)
        (∑ j : Fin n, (∏ k ∈ Finset.univ.erase j, (Y + (0 : ℝ) • V) (σ k) k) • V (σ j) j) 0 := by
      have h1 := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
        (f := fun j t => (Y + t • V) (σ j) j)
        (f' := fun j => V (σ j) j) (x := (0 : ℝ)) (fun j _ => by
          have h := ((hasDerivAt_id (0 : ℝ)).mul_const (V (σ j) j)).const_add (Y (σ j) j)
          rw [one_mul] at h
          exact h)
      have hfun : (∏ j : Fin n, fun t : ℝ => (Y + t • V) (σ j) j) =
          (fun t : ℝ => ∏ j : Fin n, (Y + t • V) (σ j) j) := by
        ext t; simp [Finset.prod_apply]
      rwa [hfun] at h1
    refine hprod.congr_deriv ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zero_smul, add_zero, smul_eq_mul, mul_comm]
  have hsum : HasDerivAt (fun t : ℝ => ∑ σ : Perm (Fin n), ∏ j : Fin n, (Y + t • V) (σ j) j)
      (∑ σ : Perm (Fin n), ∑ j : Fin n, V (σ j) j * ∏ k ∈ Finset.univ.erase j, Y (σ k) k) 0 :=
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Perm (Fin n)))) (fun σ _ => hterm σ)
  refine hsum.congr_deriv ?_
  -- Swap sum over σ and sum over (i, j)
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold permCofactor
  simp_rw [Finset.mul_sum]
  have hcongr : ∀ x : Fin n,
      (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => σ j = x),
        V x j * ∏ k ∈ Finset.univ.erase j, Y (σ k) k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => σ j = x),
        V (σ j) j * ∏ k ∈ Finset.univ.erase j, Y (σ k) k :=
    fun x => Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl fun x _ => hcongr x, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ; simp
  · intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (ha.symm.trans hb)

lemma continuous_permanent {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.permanent) := by
  unfold Matrix.permanent
  refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun j _ => ?_
  exact continuous_id.matrix_elem (σ j) j

/-! ### 2. Alexandrov–Fenchel two-row inequality via real stability -/

/-- Derivative of a finite product of linear polynomials evaluated at 0. -/
private lemma derivative_finset_prod_linear_eval_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ) :
    (∏ j ∈ s, (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).derivative.eval 0 =
      ∑ j ∈ s, (w j : ℂ) * ∏ i ∈ s.erase j, z i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod,
        ih, Finset.sum_insert ha, Finset.erase_insert ha]
    have hd : (Polynomial.C (z a) + Polynomial.C (w a : ℂ) * Polynomial.X).derivative.eval 0 =
        (w a : ℂ) := by
      simp [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
            Polynomial.derivative_X]
    have hev : (Polynomial.C (z a) + Polynomial.C (w a : ℂ) * Polynomial.X).eval 0 = z a := by
      simp
    have hpe : (∏ x ∈ s, (Polynomial.C (z x) + Polynomial.C (w x : ℂ) * Polynomial.X).eval 0) =
        ∏ x ∈ s, z x := by
      refine Finset.prod_congr rfl fun x _ => by simp
    rw [hd, hev, hpe, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- The multilinear polynomial `F_k(r; z)` over injections `Fin k ↪ Fin n`. -/
private noncomputable def mixedPermPoly {n k : ℕ} (r : Fin k → Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f),
    (∏ a : Fin k, (r a (f a) : ℂ)) *
      ∏ j ∈ Finset.univ \ (Finset.univ.image f), z j

/-- Univariate slice `u ↦ mixedPermPoly r (z + u • w)` as a polynomial in `ℂ[X]`. -/
private noncomputable def mixedSlicePoly {n k : ℕ} (r : Fin k → Fin n → ℝ)
    (z : Fin n → ℂ) (w : Fin n → ℝ) : ℂ[X] :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f),
    Polynomial.C (∏ a : Fin k, (r a (f a) : ℂ)) *
      ∏ j ∈ Finset.univ \ (Finset.univ.image f),
        (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)

private lemma mixedSlicePoly_eval {n k : ℕ} (r : Fin k → Fin n → ℝ)
    (z : Fin n → ℂ) (w : Fin n → ℝ) (u : ℂ) :
    (mixedSlicePoly r z w).eval u = mixedPermPoly r (fun j => z j + (w j : ℂ) * u) := by
  unfold mixedSlicePoly mixedPermPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => by simp

private lemma mixedSlicePoly_derivative_eval_zero {n k : ℕ} (r : Fin k → Fin n → ℝ)
    (z : Fin n → ℂ) (w : Fin n → ℝ) :
    (mixedSlicePoly r z w).derivative.eval 0 = mixedPermPoly (Fin.snoc r w) z := by
  unfold mixedSlicePoly
  rw [map_sum, Polynomial.eval_finsetSum]
  have h1 : ∀ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f),
      (Polynomial.C (∏ a : Fin k, (r a (f a) : ℂ)) *
        ∏ j ∈ Finset.univ \ (Finset.univ.image f),
          (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).derivative.eval 0 =
      ∑ j ∈ Finset.univ \ (Finset.univ.image f),
        (∏ a : Fin k, (r a (f a) : ℂ)) * (w j : ℂ) *
          ∏ i ∈ (Finset.univ \ (Finset.univ.image f)).erase j, z i := by
    intro f _
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        derivative_finset_prod_linear_eval_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
  unfold mixedPermPoly
  -- Bijection between Σ (f inj), (univ \ image f) and {g : Fin (k+1) → Fin n // Injective g} via Fin.snoc!
  refine Finset.sum_bij
    (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨f, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_sdiff, Finset.mem_image] at hp ⊢
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact (hp.2 ⟨b', hab.symm⟩).elim
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact (hp.2 ⟨a', hab⟩).elim
    · simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hp.1 hab)
  · rintro ⟨f₁, j₁⟩ _ ⟨f₂, j₂⟩ _ h
    have hj : j₁ = j₂ := by
      have := congrFun h (Fin.last k); simpa using this
    have hf : f₁ = f₂ := funext fun a => by
      have := congrFun h (Fin.castSucc a); simpa using this
    subst hj; subst hf; rfl
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨⟨Fin.init g, g (Fin.last k)⟩, ?_, Fin.snoc_init_self g⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_sdiff, Finset.mem_image]
    refine ⟨fun a b hab => ?_, ?_⟩
    · have := hg hab; exact Fin.castSucc_injective k this
    · rintro ⟨a, ha⟩
      have := hg ha
      exact Fin.castSucc_ne_last a this
  · rintro ⟨f, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_sdiff, Finset.mem_image] at hp
    rw [Fin.prod_univ_castSucc]
    have hprod1 : (∏ a : Fin k, ((Fin.snoc (α := fun _ => Fin n → ℝ) r w) (Fin.castSucc a)
        ((Fin.snoc (α := fun _ => Fin n) f j) (Fin.castSucc a)) : ℂ)) =
        ∏ a : Fin k, (r a (f a) : ℂ) := by
      refine Finset.prod_congr rfl fun a _ => by simp
    have hlast : ((Fin.snoc (α := fun _ => Fin n → ℝ) r w) (Fin.last k)
        ((Fin.snoc (α := fun _ => Fin n) f j) (Fin.last k)) : ℂ) = (w j : ℂ) := by
      simp
    have hset : Finset.univ \ Finset.univ.image (Fin.snoc f j) =
        (Finset.univ \ Finset.univ.image f).erase j := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
                 Finset.mem_erase, not_exists]
      constructor
      · intro hx
        refine ⟨fun hxj => hx (Fin.last k) (by simp [hxj]), fun a ha => hx (Fin.castSucc a) (by simp [ha])⟩
      · rintro ⟨hxj, hxf⟩ a ha
        refine Fin.lastCases ?_ (fun a' => ?_) a ha
        · simp only [Fin.snoc_last]; exact fun h => hxj h.symm
        · simp only [Fin.snoc_castSucc]; exact hxf a'
    rw [hprod1, hlast, hset]

private lemma mixedSlicePoly_coeff_top {n k : ℕ} (_hk : k ≤ n) (r : Fin k → Fin n → ℝ)
    (z : Fin n → ℂ) (w : Fin n → ℝ) :
    (mixedSlicePoly r z w).coeff (n - k) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f),
        (∏ a : Fin k, (r a (f a) : ℂ)) * ∏ j ∈ Finset.univ \ (Finset.univ.image f), (w j : ℂ) := by
  unfold mixedSlicePoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  rw [Polynomial.coeff_C_mul]
  congr 1
  have hcard : (Finset.univ \ Finset.univ.image f).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hgen : ∀ (s : Finset (Fin n)),
      (∏ j ∈ s, (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).coeff s.card =
        ∏ j ∈ s, (w j : ℂ) ∧
      (∏ j ∈ s, (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).natDegree ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      have hdeg1 : (Polynomial.C (z a) + Polynomial.C (w a : ℂ) * Polynomial.X).natDegree ≤ 1 := by
        calc _ ≤ max (Polynomial.C (z a)).natDegree (Polynomial.C (w a : ℂ) * Polynomial.X).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 0 (0 + 1) := by
              refine max_le (by simp) ?_
              calc _ ≤ (Polynomial.C (w a : ℂ)).natDegree + Polynomial.X.natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ 0 + 1 := by simp
          _ = 1 := by simp
      have hdeg_prod : ((Polynomial.C (z a) + Polynomial.C (w a : ℂ) * Polynomial.X) *
          ∏ j ∈ s, (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).natDegree ≤ s.card + 1 := by
        calc _ ≤ (Polynomial.C (z a) + Polynomial.C (w a : ℂ) * Polynomial.X).natDegree +
              (∏ j ∈ s, (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + s.card := Nat.add_le_add hdeg1 ih.2
          _ = s.card + 1 := by omega
      refine ⟨?_, hdeg_prod⟩
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      have hhi : (∏ j ∈ s, (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.2)
      rw [hhi, mul_zero, zero_add, ih.1]
  rw [← hcard]
  exact (hgen _).1

private lemma mixedSlicePoly_natDegree_le {n k : ℕ} (_hk : k ≤ n) (r : Fin k → Fin n → ℝ)
    (z : Fin n → ℂ) (w : Fin n → ℝ) :
    (mixedSlicePoly r z w).natDegree ≤ n - k := by
  unfold mixedSlicePoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun f hf => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  have hcard : (Finset.univ \ Finset.univ.image f).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  calc (Polynomial.C _ * ∏ j ∈ Finset.univ \ Finset.univ.image f,
          (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).natDegree
      ≤ (∏ j ∈ Finset.univ \ Finset.univ.image f,
          (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ j ∈ Finset.univ \ Finset.univ.image f,
          (Polynomial.C (z j) + Polynomial.C (w j : ℂ) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ \ Finset.univ.image f, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc _ ≤ max (Polynomial.C (z j)).natDegree (Polynomial.C (w j : ℂ) * Polynomial.X).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))
    _ = n - k := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]

/-- Logarithmic derivative identity for a monic product of linear factors over `ℂ`. -/
private lemma deriv_prod_linear_div_eval_zero (L : Multiset ℂ) (h0 : ∀ a ∈ L, a ≠ 0) :
    ((L.map (fun a => Polynomial.X - Polynomial.C a)).prod).derivative.eval 0 /
      ((L.map (fun a => Polynomial.X - Polynomial.C a)).prod).eval 0 =
    (L.map (fun a => (-a)⁻¹)).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons a L ih =>
    have ha : a ≠ 0 := h0 a (Multiset.mem_cons_self a L)
    have hL : ∀ b ∈ L, b ≠ 0 := fun b hb => h0 b (Multiset.mem_cons_of_mem hb)
    have hprod_ne : ((L.map (fun b => Polynomial.X - Polynomial.C b)).prod).eval 0 ≠ 0 := by
      rw [Polynomial.eval_multiset_prod]
      intro hzero
      rw [Multiset.prod_eq_zero_iff] at hzero
      simp only [Multiset.mem_map] at hzero
      rcases hzero with ⟨p, ⟨b, hb, rfl⟩, hpb⟩
      simp at hpb
      exact hL b hb hpb
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_one, one_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub, Multiset.map_cons, Multiset.sum_cons]
    have hna : (-a : ℂ) ≠ 0 := neg_ne_zero.mpr ha
    rw [← ih hL]
    field_simp [hna, hprod_ne]
    ring

/-- Core real-stability induction: for strictly positive rows `r`, `mixedPermPoly r z ≠ 0`
whenever every coordinate of `z` lies in the open upper half-plane. -/
private lemma mixedPermPoly_ne_zero_of_im_pos {n : ℕ} :
    ∀ k : ℕ, k ≤ n →
      ∀ (r : Fin k → Fin n → ℝ), (∀ a j, 0 < r a j) →
      ∀ (z : Fin n → ℂ), (∀ j, 0 < (z j).im) →
      mixedPermPoly r z ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _ r _ z hz
    unfold mixedPermPoly
    have huniq : Finset.univ.filter (fun f : Fin 0 → Fin n => Function.Injective f) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext a; exact Fin.elim0 a
      · intro hf a; exact Fin.elim0 a
    rw [huniq, Finset.sum_singleton]
    have himg : Finset.univ.image (Fin.elim0 : Fin 0 → Fin n) = ∅ := by
      ext x; simp
    rw [himg, Finset.sdiff_empty, Fin.prod_univ_zero, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun j _ hzj => by
      have := hz j; rw [hzj] at this; simp at this
  | succ k ih =>
    intro hk r hr z hz
    let r' : Fin k → Fin n → ℝ := Fin.init r
    let w : Fin n → ℝ := r (Fin.last k)
    have hr' : ∀ a j, 0 < r' a j := fun a j => hr (Fin.castSucc a) j
    have hw : ∀ j, 0 < w j := fun j => hr (Fin.last k) j
    have hsnoc : Fin.snoc r' w = r := Fin.snoc_init_self r
    rw [← hsnoc, ← mixedSlicePoly_derivative_eval_zero]
    set P : ℂ[X] := mixedSlicePoly r' z w
    -- 1. P.eval 0 ≠ 0 by IH
    have hP0 : P.eval 0 ≠ 0 := by
      rw [mixedSlicePoly_eval]
      have : (fun j => z j + (w j : ℂ) * 0) = z := by ext j; simp
      rw [this]
      exact ih (by omega) r' hr' z hz
    -- 2. P.natDegree = n - k ≥ 1
    have htop_ne : P.coeff (n - k) ≠ 0 := by
      rw [mixedSlicePoly_coeff_top (by omega)]
      have hre : (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f),
          (∏ a : Fin k, (r' a (f a) : ℂ)) * ∏ j ∈ Finset.univ \ (Finset.univ.image f), (w j : ℂ)).re > 0 := by
        have hcast : ∀ f, ((∏ a : Fin k, (r' a (f a) : ℂ)) *
            ∏ j ∈ Finset.univ \ (Finset.univ.image f), (w j : ℂ)) =
            (((∏ a : Fin k, r' a (f a)) * ∏ j ∈ Finset.univ \ (Finset.univ.image f), w j : ℝ) : ℂ) := by
          intro f; push_cast; rfl
        simp_rw [hcast, ← Complex.ofReal_sum, Complex.ofReal_re]
        refine Finset.sum_pos (fun f _ => mul_pos (Finset.prod_pos fun a _ => hr' a (f a))
          (Finset.prod_pos fun j _ => hw j)) ?_
        refine ⟨fun a => ⟨a.val, by omega⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      intro h0; rw [h0] at hre; simp at hre
    have hdeg : P.natDegree = n - k :=
      le_antisymm (mixedSlicePoly_natDegree_le (by omega) r' z w) (Polynomial.le_natDegree_of_ne_zero htop_ne)
    have hPne : P ≠ 0 := by intro h0; rw [h0] at hP0; simp at hP0
    -- 3. Every root λ of P has λ.im < 0
    have hroots_im : ∀ lam ∈ P.roots, lam.im < 0 := by
      intro lam hlam
      by_contra hge
      push Not at hge
      have hzero : P.eval lam = 0 := (Polynomial.mem_roots hPne).mp hlam
      rw [mixedSlicePoly_eval] at hzero
      refine ih (by omega) r' hr' (fun j => z j + (w j : ℂ) * lam) (fun j => ?_) hzero
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have := hz j; have := hw j; nlinarith
    have hroots_ne : ∀ lam ∈ P.roots, lam ≠ 0 := fun lam hlam h0 => by
      have := hroots_im lam hlam; rw [h0] at this; simp at this
    -- 4. Factor P over ℂ using IsAlgClosed.splits
    have hsplit : P.Splits := IsAlgClosed.splits P
    have hfac : P = Polynomial.C P.leadingCoeff * (P.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
      hsplit.eq_prod_roots
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hdiv : P.derivative.eval 0 / P.eval 0 = (P.roots.map (fun a => (-a)⁻¹)).sum := by
      conv_lhs => rw [hfac]
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, mul_div_mul_left _ _ hlc_ne]
      exact deriv_prod_linear_div_eval_zero P.roots hroots_ne
    -- 5. Imaginary part of RHS is strictly negative (nonempty sum of strictly negative reals)!
    have hcard_pos : 0 < P.roots.card := by
      rw [Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm, hdeg]; omega
    have him_neg : (P.derivative.eval 0 / P.eval 0).im < 0 := by
      rw [hdiv]
      have him_sum : ∀ M : Multiset ℂ, (∀ a ∈ M, a.im < 0) → M ≠ 0 →
          ((M.map (fun a => (-a)⁻¹)).sum).im < 0 := by
        intro M hM hMne
        induction M using Multiset.induction_on with
        | empty => exact (hMne rfl).elim
        | @cons a M ihM =>
          rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
          have ha_neg : ((-a)⁻¹).im < 0 := by
            have ha := hM a (Multiset.mem_cons_self a M)
            have ha_ne : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
            rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg]
            have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha_ne
            exact div_neg_of_neg_of_pos ha hns
          by_cases hMe : M = 0
          · subst hMe; simpa using ha_neg
          · have hrest := ihM (fun b hb => hM b (Multiset.mem_cons_of_mem hb)) hMe
            linarith
      exact him_sum P.roots hroots_im (Multiset.card_pos.mp hcard_pos)
    intro hder0
    rw [hder0, zero_div] at him_neg
    simp at him_neg

/-- Connect `2 * mixedPermPoly` for `n - 2` rows with `permBilin M i₀ i₁ z z`. -/
private lemma two_mul_mixedPermPoly_eq_permBilin {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁)
    (z : Fin n → ℂ) :
    let e : Fin (n - 2) ≃ {i : Fin n // i ≠ i₀ ∧ i ≠ i₁} :=
      Fintype.equivFinOfCardEq (by
        have hEq : Fintype.card {i : Fin n // i ≠ i₀ ∧ i ≠ i₁} = ((Finset.univ.erase i₀).erase i₁).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp [and_comm]
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega) |>.symm
    let r : Fin (n - 2) → Fin n → ℝ := fun a j => M (e a).1 j
    2 * mixedPermPoly r z =
      ∑ σ : Perm (Fin n), ∏ i : Fin n,
        (if i = i₀ then z (σ i) else if i = i₁ then z (σ i) else (M i (σ i) : ℂ)) := by
  intro e r
  -- For each injection f : Fin (n-2) → Fin n, the complement univ \ image f has cardinality 2,
  -- say {c₁, c₂}, so there are exactly 2 permutations extending f (on e a ↦ f a),
  -- assigning (i₀, i₁) to (c₁, c₂) or (c₂, c₁), and BOTH give the same product z c₁ * z c₂!
  let S_inj := Finset.univ.filter (fun f : Fin (n - 2) → Fin n => Function.Injective f)
  have hpart : ∀ f ∈ S_inj,
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => ∀ a : Fin (n - 2), σ (e a).1 = f a),
        (∏ i : Fin n, if i = i₀ then z (σ i) else if i = i₁ then z (σ i) else (M i (σ i) : ℂ)) =
      2 * ((∏ a : Fin (n - 2), (r a (f a) : ℂ)) * ∏ j ∈ Finset.univ \ Finset.univ.image f, z j) := by
    intro f hf
    simp only [S_inj, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hcard : (Finset.univ \ Finset.univ.image f).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.card_eq_two.mp hcard with ⟨c₁, c₂, hc12, hset⟩
    let mkPerm : ∀ (d₁ d₂ : Fin n), d₁ ≠ d₂ → ({d₁, d₂} : Finset (Fin n)) = Finset.univ \ Finset.univ.image f →
        Perm (Fin n) := fun d₁ d₂ hd12 hsd =>
      Equiv.ofBijective
        (fun i => if h0 : i = i₀ then d₁ else if h1 : i = i₁ then d₂ else f (e.symm ⟨i, ⟨h0, h1⟩⟩))
        (Finite.injective_iff_bijective.mp fun a b hab => by
          have hd1_not : d₁ ∉ Finset.univ.image f := by
            have : d₁ ∈ Finset.univ \ Finset.univ.image f := by rw [← hsd]; simp
            exact (Finset.mem_sdiff.mp this).2
          have hd2_not : d₂ ∉ Finset.univ.image f := by
            have : d₂ ∈ Finset.univ \ Finset.univ.image f := by rw [← hsd]; simp
            exact (Finset.mem_sdiff.mp this).2
          by_cases ha0 : a = i₀ <;> by_cases hb0 : b = i₀
          · exact ha0.trans hb0.symm
          · by_cases hb1 : b = i₁
            · simp only [ha0, hb1, h01.symm, ↓reduceDIte] at hab; exact (hd12 hab).elim
            · simp only [ha0, hb0, hb1, ↓reduceDIte] at hab
              exact (hd1_not (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)).elim
          · by_cases ha1 : a = i₁
            · simp only [ha1, hb0, h01.symm, ↓reduceDIte] at hab; exact (hd12 hab.symm).elim
            · simp only [ha0, ha1, hb0, ↓reduceDIte] at hab
              exact (hd1_not (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)).elim
          · by_cases ha1 : a = i₁ <;> by_cases hb1 : b = i₁
            · exact ha1.trans hb1.symm
            · simp only [ha1, hb0, hb1, h01.symm, ↓reduceDIte] at hab
              exact (hd2_not (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)).elim
            · simp only [ha0, ha1, hb1, h01.symm, ↓reduceDIte] at hab
              exact (hd2_not (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)).elim
            · simp only [ha0, ha1, hb0, hb1, ↓reduceDIte] at hab
              have := e.symm.injective (hf hab)
              exact congrArg Subtype.val this)
    let σ₁ := mkPerm c₁ c₂ hc12 hset.symm
    let σ₂ := mkPerm c₂ c₁ hc12.symm (by rw [Finset.pair_comm, ← hset])
    have hσ12 : σ₁ ≠ σ₂ := fun hEq => by
      have := congrFun (congrArg DFunLike.coe hEq) i₀
      simp [σ₁, σ₂, mkPerm] at this
      exact hc12 this
    have hfilt : Finset.univ.filter (fun σ : Perm (Fin n) => ∀ a : Fin (n - 2), σ (e a).1 = f a) = {σ₁, σ₂} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hσ
        have h0_mem : σ i₀ ∈ Finset.univ \ Finset.univ.image f := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.mem_image]; rintro ⟨a, _, ha⟩
          have := σ.injective ((hσ a).trans ha)
          exact (e a).2.1 this
        have h1_mem : σ i₁ ∈ Finset.univ \ Finset.univ.image f := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.mem_image]; rintro ⟨a, _, ha⟩
          have := σ.injective ((hσ a).trans ha)
          exact (e a).2.2 this
        rw [hset] at h0_mem h1_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
        have h01' : σ i₀ ≠ σ i₁ := fun h => h01 (σ.injective h)
        rcases h0_mem with h0c1 | h0c2
        · left
          have h1c2 : σ i₁ = c₂ := h1_mem.resolve_left (fun h => h01' (h0c1.trans h.symm))
          refine Equiv.ext fun x => ?_
          by_cases hx0 : x = i₀
          · subst hx0; simp [σ₁, mkPerm, h0c1]
          · by_cases hx1 : x = i₁
            · subst hx1; simp [σ₁, mkPerm, hx0, h1c2]
            · simp only [σ₁, mkPerm, Equiv.ofBijective_apply, hx0, hx1, ↓reduceDIte]
              have := hσ (e.symm ⟨x, ⟨hx0, hx1⟩⟩)
              simpa using this
        · right
          have h1c1 : σ i₁ = c₁ := h1_mem.resolve_right (fun h => h01' (h0c2.trans h.symm))
          refine Equiv.ext fun x => ?_
          by_cases hx0 : x = i₀
          · subst hx0; simp [σ₂, mkPerm, h0c2]
          · by_cases hx1 : x = i₁
            · subst hx1; simp [σ₂, mkPerm, hx0, h1c1]
            · simp only [σ₂, mkPerm, Equiv.ofBijective_apply, hx0, hx1, ↓reduceDIte]
              have := hσ (e.symm ⟨x, ⟨hx0, hx1⟩⟩)
              simpa using this
      · rintro (rfl | rfl) a
        · simp [σ₁, mkPerm, (e a).2.1, (e a).2.2]
        · simp [σ₂, mkPerm, (e a).2.1, (e a).2.2]
    rw [hfilt, Finset.sum_pair hσ12, hset, Finset.prod_pair hc12]
    have heval : ∀ (σ : Perm (Fin n)), (∀ a, σ (e a).1 = f a) →
        (σ i₀ = c₁ ∧ σ i₁ = c₂ ∨ σ i₀ = c₂ ∧ σ i₁ = c₁) →
        (∏ i : Fin n, if i = i₀ then z (σ i) else if i = i₁ then z (σ i) else (M i (σ i) : ℂ)) =
        (∏ a : Fin (n - 2), (r a (f a) : ℂ)) * (z c₁ * z c₂) := by
      intro σ hσ hpair
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hi1_mem]
      simp only [↓reduceIte, h01.symm]
      have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁,
          (if i = i₀ then z (σ i) else if i = i₁ then z (σ i) else (M i (σ i) : ℂ)) =
          ∏ a : Fin (n - 2), (r a (f a) : ℂ) := by
        refine Finset.prod_bij (fun i hi => e.symm ⟨i, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁' hi₁' i₂' hi₂' hEq
          exact congrArg Subtype.val (e.symm.injective hEq)
        · intro a _
          refine ⟨(e a).1, Finset.mem_erase.mpr ⟨(e a).2.2, Finset.mem_erase.mpr ⟨(e a).2.1, Finset.mem_univ _⟩⟩, by simp⟩
        · intro i hi
          have hi1' : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hi0' : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp only [hi0', hi1', ↓reduceIte, r]
          have hsub : (e (e.symm ⟨i, ⟨hi0', hi1'⟩⟩)).1 = i := by simp
          have hσi : σ i = f (e.symm ⟨i, ⟨hi0', hi1'⟩⟩) := by
            simpa [hsub] using hσ (e.symm ⟨i, ⟨hi0', hi1'⟩⟩)
          rw [hsub, hσi]
      rw [hrest]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
    rw [heval σ₁ (fun a => by simp [σ₁, mkPerm, (e a).2.1, (e a).2.2]) (Or.inl ⟨by simp [σ₁, mkPerm], by simp [σ₁, mkPerm, h01.symm]⟩),
        heval σ₂ (fun a => by simp [σ₂, mkPerm, (e a).2.1, (e a).2.2]) (Or.inr ⟨by simp [σ₂, mkPerm], by simp [σ₂, mkPerm, h01.symm]⟩)]
    ring
  unfold mixedPermPoly
  rw [Finset.mul_sum]
  rw [← Finset.sum_congr rfl hpart]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S_inj, iff_true]
    refine ⟨fun a => σ (e a).1, fun a b hab => e.injective (Subtype.ext (σ.injective hab)), fun _ => rfl⟩
  · intro f₁ _ f₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (funext fun a => (h1 a).symm.trans (h2 a))

/-- **Alexandrov–Fenchel two-row permanent inequality** (Lemma 2.1):
for nonnegative rows `r_k` (`k ≠ i₀, i₁`) and nonnegative `x, y`, `B(x, x) * B(y, y) ≤ B(x, y)^2`. -/
theorem alexandrov_fenchel_two_rows {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁)
    (hM : ∀ i j, i ≠ i₀ → i ≠ i₁ → 0 ≤ M i j)
    (x y : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    permBilin M i₀ i₁ x x * permBilin M i₀ i₁ y y ≤ (permBilin M i₀ i₁ x y) ^ 2 := by
  -- First prove the strictly positive case!
  have hpos_case : ∀ (M' : Matrix (Fin n) (Fin n) ℝ) (x' y' : Fin n → ℝ),
      (∀ i j, i ≠ i₀ → i ≠ i₁ → 0 < M' i j) → (∀ j, 0 < x' j) → (∀ j, 0 < y' j) →
      permBilin M' i₀ i₁ x' x' * permBilin M' i₀ i₁ y' y' ≤ (permBilin M' i₀ i₁ x' y') ^ 2 := by
    intro M' x' y' hM' hx' hy'
    by_contra hlt
    push Not at hlt
    set a := permBilin M' i₀ i₁ x' x'
    set b := permBilin M' i₀ i₁ x' y'
    set c := permBilin M' i₀ i₁ y' y'
    have hc_pos : 0 < c := by
      unfold c permBilin twoRowMat Matrix.permanent
      refine Finset.sum_pos (fun σ _ => Finset.prod_pos fun j _ => ?_) ⟨1, Finset.mem_univ _⟩
      by_cases h1 : σ j = i₁
      · rw [h1, Matrix.updateRow_self]; exact hy' j
      · by_cases h0 : σ j = i₀
        · rw [Matrix.updateRow_ne h1, h0, Matrix.updateRow_self]; exact hy' j
        · rw [Matrix.updateRow_ne h1, Matrix.updateRow_ne h0]; exact hM' (σ j) j h0 h1
    set Δ := a * c - b ^ 2
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    let u : ℂ := ⟨-b / c, Real.sqrt Δ / c⟩
    have hu_im : 0 < u.im := div_pos (Real.sqrt_pos.mpr hΔ) hc_pos
    have hquad : (a : ℂ) + 2 * (b : ℂ) * u + (c : ℂ) * u ^ 2 = 0 := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, ← Complex.ofReal_mul]
      apply Complex.ext
      · simp only [u, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                   sq, Complex.zero_re]
        have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ.le
        field_simp [hc_pos.ne']
        nlinarith [hsq]
      · simp only [u, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                   sq, Complex.zero_im]
        field_simp [hc_pos.ne']
        ring
    -- Show the complex quadratic equals 2 * mixedPermPoly r (x' + u * y') ≠ 0!
    let z : Fin n → ℂ := fun j => (x' j : ℂ) + (y' j : ℂ) * u
    have hz_im : ∀ j, 0 < (z j).im := fun j => by
      simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
      exact mul_pos (hy' j) hu_im
    have hne : ∑ σ : Perm (Fin n), ∏ i : Fin n,
        (if i = i₀ then z (σ i) else if i = i₁ then z (σ i) else (M' i (σ i) : ℂ)) ≠ 0 := by
      rw [← two_mul_mixedPermPoly_eq_permBilin hn M' h01 z]
      refine mul_ne_zero two_ne_zero ?_
      apply mixedPermPoly_ne_zero_of_im_pos (n - 2) (by omega) _ _ z hz_im
      have hM'_sub : ∀ (p : {i : Fin n // i ≠ i₀ ∧ i ≠ i₁}) (j : Fin n), 0 < M' p.1 j :=
        fun p j => hM' p.1 j p.2.1 p.2.2
      intro k j
      exact hM'_sub _ j
    -- Expand LHS in powers of u to match (a : ℂ) + 2 * b * u + c * u^2!
    have hexp : ∑ σ : Perm (Fin n), ∏ i : Fin n,
        (if i = i₀ then z (σ i) else if i = i₁ then z (σ i) else (M' i (σ i) : ℂ)) =
        (a : ℂ) + 2 * (b : ℂ) * u + (c : ℂ) * u ^ 2 := by
      have hperm_cast : ∀ (u' v' : Fin n → ℝ),
          ((permBilin M' i₀ i₁ u' v' : ℝ) : ℂ) =
            ∑ σ : Perm (Fin n), ∏ i : Fin n,
              (if i = i₀ then (u' (σ i) : ℂ) else if i = i₁ then (v' (σ i) : ℂ) else (M' i (σ i) : ℂ)) := by
        intro u' v'
        unfold permBilin twoRowMat
        rw [← Matrix.permanent_transpose]
        unfold Matrix.permanent
        push_cast
        refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
        simp only [Matrix.transpose_apply]
        by_cases h1 : i = i₁
        · subst h1; simp [h01.symm]
        · by_cases h0 : i = i₀
          · subst h0; simp [h1]
          · simp [h1, h0]
      have hba : ((b : ℝ) : ℂ) = ((permBilin M' i₀ i₁ y' x' : ℝ) : ℂ) := by
        dsimp [b]; rw [permBilin_symm M' h01]
      have hrhs_eq : (a : ℂ) + 2 * (b : ℂ) * u + (c : ℂ) * u ^ 2 =
          (∑ σ : Perm (Fin n), ∏ i : Fin n, (if i = i₀ then (x' (σ i) : ℂ) else if i = i₁ then (x' (σ i) : ℂ) else (M' i (σ i) : ℂ))) +
          ((∑ σ : Perm (Fin n), ∏ i : Fin n, (if i = i₀ then (x' (σ i) : ℂ) else if i = i₁ then (y' (σ i) : ℂ) else (M' i (σ i) : ℂ))) * u +
           (∑ σ : Perm (Fin n), ∏ i : Fin n, (if i = i₀ then (y' (σ i) : ℂ) else if i = i₁ then (x' (σ i) : ℂ) else (M' i (σ i) : ℂ))) * u) +
          (∑ σ : Perm (Fin n), ∏ i : Fin n, (if i = i₀ then (y' (σ i) : ℂ) else if i = i₁ then (y' (σ i) : ℂ) else (M' i (σ i) : ℂ))) * u ^ 2 := by
        have h1 := hperm_cast x' x'
        have h2' := hperm_cast x' y'
        have h3 := hba.trans (hperm_cast y' x')
        have h4 := hperm_cast y' y'
        change (permBilin M' i₀ i₁ x' x' : ℂ) + 2 * (b : ℂ) * u + (permBilin M' i₀ i₁ y' y' : ℂ) * u ^ 2 = _
        rw [h1, h4, show (2 : ℂ) * (b : ℂ) * u = (b : ℂ) * u + (b : ℂ) * u by ring]
        congr 2
        congr 1
        · rw [← h2']
        · rw [← h3]
      rw [hrhs_eq]
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      -- Split product at i₀ and i₁!
      have split2 : ∀ (f : Fin n → ℂ),
          ∏ i : Fin n, f i = f i₀ * f i₁ * ∏ i ∈ (Finset.univ.erase i₀).erase i₁, f i := by
        intro f
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩), mul_assoc]
      rw [split2, split2, split2, split2, split2]
      have hrest_eq : ∀ (u₁ v₁ : Fin n → ℂ),
          ∏ i ∈ (Finset.univ.erase i₀).erase i₁,
            (if i = i₀ then u₁ (σ i) else if i = i₁ then v₁ (σ i) else (M' i (σ i) : ℂ)) =
            ∏ i ∈ (Finset.univ.erase i₀).erase i₁, (M' i (σ i) : ℂ) := by
        intro u₁ v₁
        refine Finset.prod_congr rfl fun i hi => by
          have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hi0, hi1]
      rw [hrest_eq z z, hrest_eq (fun j => (x' j : ℂ)) (fun j => (x' j : ℂ)),
          hrest_eq (fun j => (x' j : ℂ)) (fun j => (y' j : ℂ)),
          hrest_eq (fun j => (y' j : ℂ)) (fun j => (x' j : ℂ)),
          hrest_eq (fun j => (y' j : ℂ)) (fun j => (y' j : ℂ))]
      simp only [↓reduceIte, h01.symm, z]
      ring
    exact hne (hexp.trans hquad)
  -- Pass from strictly positive (M + ε, x + ε, y + ε) to nonnegative via ε → 0⁺!
  let F : ℝ → ℝ := fun ε =>
    (permBilin (fun i j => M i j + ε) i₀ i₁ (fun j => x j + ε) (fun j => y j + ε)) ^ 2 -
    permBilin (fun i j => M i j + ε) i₀ i₁ (fun j => x j + ε) (fun j => x j + ε) *
    permBilin (fun i j => M i j + ε) i₀ i₁ (fun j => y j + ε) (fun j => y j + ε)
  have hF_cont : Continuous F := by
    have hc : ∀ (u v : ℝ → Fin n → ℝ), Continuous u → Continuous v →
        Continuous (fun ε => permBilin (fun i j => M i j + ε) i₀ i₁ (u ε) (v ε)) := by
      intro u v hu hv
      refine continuous_permanent.comp ?_
      refine continuous_matrix fun i j => ?_
      dsimp only [twoRowMat]
      by_cases h1 : i = i₁
      · subst i
        have hEq : (fun a => updateRow (updateRow (fun i j => M i j + a) i₀ (u a)) i₁ (v a) i₁ j) =
            (fun a => v a j) := funext fun a => by simp
        rw [hEq]; exact (continuous_apply j).comp hv
      · by_cases h0 : i = i₀
        · subst i
          have hEq : (fun a => updateRow (updateRow (fun i j => M i j + a) i₀ (u a)) i₁ (v a) i₀ j) =
              (fun a => u a j) := funext fun a => by
            dsimp [Matrix.updateRow, Function.update]; simp [h1]
          rw [hEq]; exact (continuous_apply j).comp hu
        · have hEq : (fun a => updateRow (updateRow (fun i j => M i j + a) i₀ (u a)) i₁ (v a) i j) =
              (fun a => M i j + a) := funext fun a => by
            dsimp [Matrix.updateRow, Function.update]; simp [h1, h0]
          rw [hEq]; exact continuous_const.add continuous_id
    have hx_c : Continuous (fun ε : ℝ => fun j : Fin n => x j + ε) :=
      continuous_pi fun j => continuous_const.add continuous_id
    have hy_c : Continuous (fun ε : ℝ => fun j : Fin n => y j + ε) :=
      continuous_pi fun j => continuous_const.add continuous_id
    exact ((hc _ _ hx_c hy_c).pow 2).sub ((hc _ _ hx_c hx_c).mul (hc _ _ hy_c hy_c))
  have hF_nonneg : ∀ ε > (0 : ℝ), 0 ≤ F ε := fun ε hε =>
    sub_nonneg.mpr (hpos_case _ _ _ (fun i j h0 h1 => by linarith [hM i j h0 h1])
      (fun j => by linarith [hx j]) (fun j => by linarith [hy j]))
  have hF0 : 0 ≤ F 0 := by
    by_contra hlt
    push Not at hlt
    have hev := hF_cont.continuousAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ, abs_two]
      linarith
    linarith [hball hmem, hF_nonneg (δ / 2) (half_pos hδ)]
  have hF0_eq : F 0 = (permBilin M i₀ i₁ x y) ^ 2 -
      permBilin M i₀ i₁ x x * permBilin M i₀ i₁ y y := by
    simp [F]
  linarith

/-! ### 3. Positivity of permanent on doubly stochastic matrices (via Hall's theorem) -/

lemma permanent_pos_of_doublyStochastic {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : DoublyStochastic Y) : 0 < Y.permanent := by
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => 0 < Y i j)
  have hHall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : (s.card : ℝ) = ∑ i ∈ s, ∑ j ∈ s.biUnion t, Y i j := by
      have hrow : ∀ i ∈ s, ∑ j ∈ s.biUnion t, Y i j = 1 := by
        intro i hi
        rw [← hY.2.1 i]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hle : ¬ 0 < Y i j := fun hpos =>
          hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
        linarith [hY.1 i j]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ s, ∑ j ∈ s.biUnion t, Y i j ≤ ((s.biUnion t).card : ℝ) := by
      have hcomm : ∑ i ∈ s, ∑ j ∈ s.biUnion t, Y i j = ∑ j ∈ s.biUnion t, ∑ i ∈ s, Y i j :=
        Finset.sum_comm
      rw [hcomm]
      calc ∑ j ∈ s.biUnion t, ∑ i ∈ s, Y i j
          ≤ ∑ j ∈ s.biUnion t, ∑ i : Fin n, Y i j :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_univ_sum_of_nonneg (fun i => hY.1 i j)
        _ = ((s.biUnion t).card : ℝ) := by
            simp_rw [hY.2.2]; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (h1.trans_le h2)
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall with ⟨f, hfinj, hfmem⟩
  let σ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  rw [← Matrix.permanent_transpose]
  unfold Matrix.permanent
  refine Finset.sum_pos' (fun τ _ => Finset.prod_nonneg fun i _ => hY.1 i (τ i))
    ⟨σ, Finset.mem_univ _, Finset.prod_pos fun i _ => ?_⟩
  have := hfmem i
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
  simpa [Matrix.transpose_apply, σ] using this

/-! ### 4. Row mixing and the Sphere-to-Exterior Lemma (Lemma 2.2) -/

/-- Mix rows `i₀` and `i₁` of `Y` with parameter `h`. -/
private def mixRow {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i₀ i₁ : Fin n) (h : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  twoRowMat Y i₀ i₁ ((1 - h) • Y i₀ + h • Y i₁) (h • Y i₀ + (1 - h) • Y i₁)

lemma doublyStochastic_mixRow {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : DoublyStochastic Y)
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    DoublyStochastic (mixRow Y i₀ i₁ h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold mixRow twoRowMat
    by_cases h1 : i = i₁
    · subst i; simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hY.1 i₀ j, hY.1 i₁ j]
    · by_cases h0 : i = i₀
      · subst i; simp only [Matrix.updateRow_ne h1, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hY.1 i₀ j, hY.1 i₁ j]
      · simp only [Matrix.updateRow_ne h1, Matrix.updateRow_ne h0]; exact hY.1 i j
  · intro i
    unfold mixRow twoRowMat
    by_cases h1 : i = i₁
    · subst i
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                 Finset.sum_add_distrib, ← Finset.mul_sum, hY.2.1 i₀, hY.2.1 i₁]
      ring
    · by_cases h0 : i = i₀
      · subst i
        simp only [Matrix.updateRow_ne h1, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                   Finset.sum_add_distrib, ← Finset.mul_sum, hY.2.1 i₀, hY.2.1 i₁]
        ring
      · simp only [Matrix.updateRow_ne h1, Matrix.updateRow_ne h0]; exact hY.2.1 i
  · intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, mixRow Y i₀ i₁ h i j =
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, Y i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := (Finset.mem_erase.mp hi).1
      have hi0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [mixRow, twoRowMat, hi0, hi1]
    rw [hrest]
    have h0' : mixRow Y i₀ i₁ h i₀ j = (1 - h) * Y i₀ j + h * Y i₁ j := by
      simp [mixRow, twoRowMat, h01]
    have h1' : mixRow Y i₀ i₁ h i₁ j = h * Y i₀ j + (1 - h) * Y i₁ j := by
      simp [mixRow, twoRowMat]
    rw [h0', h1']
    have horig := hY.2.2 j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)] at horig
    linarith

lemma permanent_mixRow {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁)
    (h : ℝ) :
    (mixRow Y i₀ i₁ h).permanent =
      Y.permanent + h * (1 - h) *
        (permBilin Y i₀ i₁ (Y i₀) (Y i₀) + permBilin Y i₀ i₁ (Y i₁) (Y i₁) - 2 * Y.permanent) := by
  change permBilin Y i₀ i₁ ((1 - h) • Y i₀ + h • Y i₁) (h • Y i₀ + (1 - h) • Y i₁) = _
  rw [permBilin_add_left Y h01, permBilin_add_right Y h01, permBilin_add_right Y h01,
      permBilin_smul_left Y h01, permBilin_smul_left Y h01,
      permBilin_smul_left Y h01, permBilin_smul_left Y h01,
      permBilin_smul_right Y h01, permBilin_smul_right Y h01,
      permBilin_smul_right Y h01, permBilin_smul_right Y h01,
      permBilin_symm Y h01 (Y i₁) (Y i₀), permBilin_orig Y h01]
  ring

lemma frobNormSq_mixRow_sub_uniform {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ)
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (h : ℝ) :
    frobNormSq (mixRow Y i₀ i₁ h - uniformMat n) =
      frobNormSq (Y - uniformMat n) - 2 * h * (1 - h) * ∑ j : Fin n, (Y i₀ j - Y i₁ j) ^ 2 := by
  unfold frobNormSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ∑ j : Fin n,
        ((mixRow Y i₀ i₁ h - uniformMat n) i j) ^ 2 =
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ∑ j : Fin n, ((Y - uniformMat n) i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hi1 := (Finset.mem_erase.mp hi).1
    have hi0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [mixRow, twoRowMat, hi0, hi1]
  rw [hrest]
  have hpair : (∑ j : Fin n, ((mixRow Y i₀ i₁ h - uniformMat n) i₀ j) ^ 2) +
      (∑ j : Fin n, ((mixRow Y i₀ i₁ h - uniformMat n) i₁ j) ^ 2) =
      (∑ j : Fin n, ((Y - uniformMat n) i₀ j) ^ 2) +
      (∑ j : Fin n, ((Y - uniformMat n) i₁ j) ^ 2) -
      2 * h * (1 - h) * ∑ j : Fin n, (Y i₀ j - Y i₁ j) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, mixRow, twoRowMat, Matrix.updateRow_ne h01,
               Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniformMat]
    ring
  linarith

/-- Bipartite support reachability relation on `Fin n ⊕ Fin n`. -/
private def suppAdj {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inr j => 0 < Y i j
  | Sum.inr j, Sum.inl i => 0 < Y i j
  | _, _ => False

private lemma suppAdj_symm {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    {u v : Fin n ⊕ Fin n} (h : suppAdj Y u v) : suppAdj Y v u := by
  cases u <;> cases v <;> simp [suppAdj] at h ⊢; all_goals exact h

/-- Shortest odd-length support path from `j₀` to `i₀` yields an alternating cycle perturbation. -/
private lemma exists_alt_cycle_of_reachable {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (i₀ j₀ : Fin n) (hreach : Relation.ReflTransGen (suppAdj Y) (Sum.inr j₀) (Sum.inl i₀)) :
    ∃ (m : ℕ) (rs cs : Fin (m + 1) → Fin n),
      Function.Injective rs ∧ Function.Injective cs ∧
      cs 0 = j₀ ∧ rs (Fin.last m) = i₀ ∧
      (∀ t : Fin (m + 1), 0 < Y (rs t) (cs t)) ∧
      (∀ t : Fin m, 0 < Y (rs (Fin.castSucc t)) (cs t.succ)) := by
  -- Define valid bipartite path predicate of length `m` (alternating col-row edges from j₀ to i₀)
  let GoodPath (m : ℕ) : Prop :=
    ∃ (rs cs : Fin (m + 1) → Fin n),
      cs 0 = j₀ ∧ rs (Fin.last m) = i₀ ∧
      (∀ t : Fin (m + 1), 0 < Y (rs t) (cs t)) ∧
      (∀ t : Fin m, 0 < Y (rs (Fin.castSucc t)) (cs t.succ))
  -- First show `∃ m, GoodPath m` by induction on `hreach`!
  have hex : ∃ m, GoodPath m := by
    -- Stronger induction: for any `v`, if `ReflTransGen (suppAdj Y) (Sum.inr j₀) v`,
    -- then if `v = Sum.inl i` there is a GoodPath to `i`, and if `v = Sum.inr j` either `j = j₀`
    -- or there is a GoodPath to some `i` with `0 < Y i j`!
    have hgen : ∀ v : Fin n ⊕ Fin n, Relation.ReflTransGen (suppAdj Y) (Sum.inr j₀) v →
        match v with
        | Sum.inl i =>
          ∃ (m : ℕ) (rs cs : Fin (m + 1) → Fin n),
            cs 0 = j₀ ∧ rs (Fin.last m) = i ∧
            (∀ t : Fin (m + 1), 0 < Y (rs t) (cs t)) ∧
            (∀ t : Fin m, 0 < Y (rs (Fin.castSucc t)) (cs t.succ))
        | Sum.inr j =>
          j = j₀ ∨ ∃ (i : Fin n) (m : ℕ) (rs cs : Fin (m + 1) → Fin n),
            cs 0 = j₀ ∧ rs (Fin.last m) = i ∧ 0 < Y i j ∧
            (∀ t : Fin (m + 1), 0 < Y (rs t) (cs t)) ∧
            (∀ t : Fin m, 0 < Y (rs (Fin.castSucc t)) (cs t.succ)) := by
      intro v hv
      induction hv with
      | refl => exact Or.inl rfl
      | @tail b c _ hbc ih =>
        cases b with
        | inl i =>
          cases c with
          | inl i' => exact False.elim hbc
          | inr j =>
            rcases ih with ⟨m, rs, cs, h0, hlast, h1, h2⟩
            exact Or.inr ⟨i, m, rs, cs, h0, hlast, hbc, h1, h2⟩
        | inr j =>
          cases c with
          | inr j' => exact False.elim hbc
          | inl i =>
            rcases ih with rfl | ⟨i', m, rs, cs, h0, hlast, hi'j, h1, h2⟩
            · exact ⟨0, fun _ => i, fun _ => j, rfl, rfl, fun _ => hbc, fun t => Fin.elim0 t⟩
            · refine ⟨m + 1, Fin.snoc rs i, Fin.snoc cs j, ?_, ?_, ?_, ?_⟩
              · change (Fin.snoc (α := fun _ => Fin n) cs j) (Fin.castSucc 0) = j₀
                rw [Fin.snoc_castSucc, h0]
              · simp
              · intro t
                refine Fin.lastCases ?_ (fun t' => ?_) t
                · simp only [Fin.snoc_last]; exact hbc
                · simpa using h1 t'
              · intro t
                refine Fin.lastCases ?_ (fun t' => ?_) t
                · have h1' : Fin.castSucc (Fin.last m) = Fin.castSucc (Fin.last m) := rfl
                  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
                  rwa [hlast]
                · simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
                  exact h2 t'
    exact hgen (Sum.inl i₀) hreach
  -- Take minimum `m` with `GoodPath m`!
  classical
  let m := Nat.find hex
  have hm : GoodPath m := Nat.find_spec hex
  have hmin : ∀ m' < m, ¬ GoodPath m' := fun m' hlt => Nat.find_min hex hlt
  rcases hm with ⟨rs, cs, hc0, hrlast, h1, h2⟩
  refine ⟨m, rs, cs, ?_, ?_, hc0, hrlast, h1, h2⟩
  · -- Injectivity of `rs`: if `rs a = rs b` with `a < b`, shortcut `0..a` directly to `b+1..m`!
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    -- Shortcut: drop indices `a+1..b`! New length `m' = m - (b.val - a.val) < m`!
    let d := b.val - a.val
    have hd : 0 < d := Nat.sub_pos_of_lt hlt
    have hdm : d ≤ m := by omega
    let m' := m - d
    have hm'_lt : m' < m := by omega
    let idx : Fin (m' + 1) → Fin (m + 1) := fun t =>
      if h : t.val ≤ a.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
    let rs' : Fin (m' + 1) → Fin n := fun t => rs (idx t)
    let cs' : Fin (m' + 1) → Fin n := fun t => cs (idx t)
    refine hmin m' hm'_lt ⟨rs', cs', ?_, ?_, ?_, ?_⟩
    · dsimp [rs', cs', idx]; simp [hc0]
    · dsimp [rs', cs', idx]
      by_cases hlast_le : m' ≤ a.val
      · have hbm : b.val = m := by omega
        have hma : m' = a.val := by omega
        simp only [hlast_le, ↓reduceDIte]
        have ha_eq : (⟨m', by omega⟩ : Fin (m + 1)) = a := Fin.ext hma
        have hb_eq : b = Fin.last m := Fin.ext hbm
        rw [ha_eq, hab, hb_eq, hrlast]
      · simp only [hlast_le, ↓reduceDIte]
        have hEq : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [m', d]; omega)
        rw [hEq, hrlast]
    · intro t; exact h1 (idx t)
    · intro t
      dsimp [rs', cs', idx]
      by_cases ht1 : t.val < a.val
      · have hle1 : t.val ≤ a.val := ht1.le
        have hle2 : t.val + 1 ≤ a.val := ht1
        simp only [hle1, hle2, ↓reduceDIte]
        exact h2 ⟨t.val, by omega⟩
      · by_cases ht2 : t.val = a.val
        · have hle1 : t.val ≤ a.val := ht2.le
          have hle2 : ¬ t.val + 1 ≤ a.val := by omega
          simp only [hle1, hle2, ↓reduceDIte]
          have hEqA : (⟨t.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext ht2
          have hEqB : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨b.val, by omega⟩ : Fin m).succ :=
            Fin.ext (by simp [d]; omega)
          have hb_cast : b = Fin.castSucc (⟨b.val, by omega⟩ : Fin m) := Fin.ext rfl
          rw [hEqA, hab, hEqB]
          have := h2 ⟨b.val, by omega⟩
          rwa [← hb_cast] at this
        · have hle1 : ¬ t.val ≤ a.val := by omega
          have hle2 : ¬ t.val + 1 ≤ a.val := by omega
          simp only [hle1, hle2, ↓reduceDIte]
          have hEq1 : (⟨t.val + d, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨t.val + d, by omega⟩ := Fin.ext rfl
          have hEq2 : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨t.val + d, by omega⟩ : Fin m).succ :=
            Fin.ext (by simp; omega)
          rw [hEq1, hEq2]
          exact h2 ⟨t.val + d, by omega⟩
  · -- Injectivity of `cs`: if `cs a = cs b` with `a < b`, shortcut `0..a-1` directly to `b..m`!
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let d := b.val - a.val
    have hd : 0 < d := Nat.sub_pos_of_lt hlt
    let m' := m - d
    have hm'_lt : m' < m := by omega
    let idx : Fin (m' + 1) → Fin (m + 1) := fun t =>
      if h : t.val < a.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
    let rs' : Fin (m' + 1) → Fin n := fun t => rs (idx t)
    let cs' : Fin (m' + 1) → Fin n := fun t => cs (idx t)
    refine hmin m' hm'_lt ⟨rs', cs', ?_, ?_, ?_, ?_⟩
    · dsimp [cs', idx]
      by_cases ha0 : 0 < a.val
      · simp only [ha0, ↓reduceDIte]; exact hc0
      · have ha' : a = 0 := Fin.ext (by change a.val = 0; omega)
        simp only [ha0, ↓reduceDIte]
        have hb' : (⟨0 + d, by omega⟩ : Fin (m + 1)) = b := Fin.ext (by simp [d]; omega)
        rw [hb', ← hab, ha', hc0]
    · dsimp [rs', idx]
      have hnotlt : ¬ m' < a.val := by omega
      simp only [hnotlt, ↓reduceDIte]
      have hEq : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [m', d]; omega)
      rw [hEq, hrlast]
    · intro t; exact h1 (idx t)
    · intro t
      dsimp [rs', cs', idx]
      by_cases ht1 : t.val + 1 < a.val
      · have h1' : t.val < a.val := by omega
        simp only [h1', ht1, ↓reduceDIte]
        exact h2 ⟨t.val, by omega⟩
      · by_cases ht2 : t.val < a.val
        · have hEqA : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) = b := Fin.ext (by simp [d]; omega)
          have hEqS : (⟨t.val, by omega⟩ : Fin m).succ = a := Fin.ext (by simp; omega)
          simp only [ht2, ht1, ↓reduceDIte]
          rw [hEqA, ← hab]
          have := h2 ⟨t.val, by omega⟩
          rwa [hEqS] at this
        · have h2' : ¬ t.val + 1 < a.val := by omega
          simp only [ht2, h2', ↓reduceDIte]
          have hEq1 : (⟨t.val + d, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨t.val + d, by omega⟩ := Fin.ext rfl
          have hEq2 : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨t.val + d, by omega⟩ : Fin m).succ :=
            Fin.ext (by simp; omega)
          rw [hEq1, hEq2]
          exact h2 ⟨t.val + d, by omega⟩

/-- **Sphere-to-Exterior Lemma** (Lemma 2.2):
if `per X > c` on the sphere `‖X - P‖_F = R` in `Ω_n`, then `per X > c` on the entire exterior `‖X - P‖_F ≥ R`. -/
theorem sphere_to_exterior {n : ℕ} (hn : 2 ≤ n) (R c : ℝ) (_hR : 0 ≤ R)
    (hsphere : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      DoublyStochastic X → frobNormSq (X - uniformMat n) = R ^ 2 → c < X.permanent) :
    ∀ X : Matrix (Fin n) (Fin n) ℝ,
      DoublyStochastic X → R ^ 2 ≤ frobNormSq (X - uniformMat n) → c < X.permanent := by
  intro X₀ hX₀ hX₀R
  by_contra hle
  push Not at hle
  have hcont_frob : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => frobNormSq (M - uniformMat n)) := by
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_id.matrix_elem i j).sub continuous_const).pow 2
  -- Compactness of Ω_n
  let Omega : Set (Matrix (Fin n) (Fin n) ℝ) := {M | DoublyStochastic M}
  have hOmega_compact : IsCompact Omega := by
    let Box : Set (Matrix (Fin n) (Fin n) ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Omega ⊆ Box := by
      intro M hM i _ j _
      refine ⟨hM.1 i j, ?_⟩
      calc M i j ≤ ∑ k : Fin n, M i k :=
            Finset.single_le_sum (fun k _ => hM.1 i k) (Finset.mem_univ j)
        _ = 1 := hM.2.1 i
    have hclosed : IsClosed Omega := by
      have h1 : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | ∀ i j, 0 ≤ M i j} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (continuous_id.matrix_elem i j)
      have h2 : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | ∀ i, ∑ j, M i j = 1} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i =>
          isClosed_eq (continuous_finsetSum _ fun j _ => continuous_id.matrix_elem i j)
            continuous_const
      have h3 : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | ∀ j, ∑ i, M i j = 1} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j =>
          isClosed_eq (continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i j)
            continuous_const
      exact h1.inter (h2.inter h3)
    exact hBox.of_isClosed_subset hclosed hsub
  -- Compact exterior K = {M ∈ Ω_n | R^2 ≤ frobNormSq (M - P)}
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := Omega ∩ {M | R ^ 2 ≤ frobNormSq (M - uniformMat n)}
  have hK_compact : IsCompact K :=
    hOmega_compact.inter_right (isClosed_le continuous_const hcont_frob)
  have hK_nonempty : K.Nonempty := ⟨X₀, hX₀, hX₀R⟩
  -- Minimize permanent on K
  rcases hK_compact.exists_isMinOn hK_nonempty continuous_permanent.continuousOn with ⟨Y₀, hY₀K, hY₀min⟩
  set p := Y₀.permanent
  have hp_le_c : p ≤ c := (hY₀min ⟨hX₀, hX₀R⟩).trans hle
  -- Minimize frobNormSq (· - P) among minimizers of permanent on K
  let Kmin : Set (Matrix (Fin n) (Fin n) ℝ) := K ∩ {M | M.permanent = p}
  have hKmin_compact : IsCompact Kmin :=
    hK_compact.inter_right (isClosed_eq continuous_permanent continuous_const)
  have hKmin_nonempty : Kmin.Nonempty := ⟨Y₀, hY₀K, rfl⟩
  rcases hKmin_compact.exists_isMinOn hKmin_nonempty hcont_frob.continuousOn with ⟨Y, hYKmin, hYminF⟩
  have hY_DS : DoublyStochastic Y := hYKmin.1.1
  have hY_Rge : R ^ 2 ≤ frobNormSq (Y - uniformMat n) := hYKmin.1.2
  have hY_perm : Y.permanent = p := hYKmin.2
  -- Strictly outside the sphere: R^2 < frobNormSq (Y - P)
  have hY_Rgt : R ^ 2 < frobNormSq (Y - uniformMat n) := by
    refine lt_of_le_of_ne hY_Rge fun hEq => ?_
    have hgt := hsphere Y hY_DS hEq.symm
    linarith
  have hp_pos : 0 < p := hY_perm ▸ permanent_pos_of_doublyStochastic hY_DS
  -- Local minimizer neighborhood: for any V, small t keeps Y + t • V outside sphere R
  have hlocal_line : ∀ (V : Matrix (Fin n) (Fin n) ℝ),
      (∃ δ > (0 : ℝ), ∀ t, 0 ≤ t → t < δ → DoublyStochastic (Y + t • V)) →
      ∃ δ' > (0 : ℝ), ∀ t, 0 ≤ t → t < δ' → p ≤ (Y + t • V).permanent := by
    intro V ⟨δ, hδ, hDS⟩
    have hcont_t : Continuous (fun t : ℝ => frobNormSq (Y + t • V - uniformMat n)) :=
      hcont_frob.comp (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : R ^ 2 < frobNormSq (Y + (0 : ℝ) • V - uniformMat n) := by simpa using hY_Rgt
    have hev := hcont_t.continuousAt.eventually (Ioi_mem_nhds h0)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ₁, hδ₁, hball⟩
    refine ⟨min δ δ₁, lt_min hδ hδ₁, fun t ht0 htlt => ?_⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
      simp [abs_of_nonneg ht0, lt_of_lt_of_le htlt (min_le_right _ _)]
    have hgt : R ^ 2 < frobNormSq (Y + t • V - uniformMat n) := hball ht_ball
    exact hY₀min ⟨hDS t ht0 (lt_of_lt_of_le htlt (min_le_left _ _)), hgt.le⟩
  -- Step 1: Bipartite support of Y is connected!
  have hconn : ∀ i j : Fin n, Relation.ReflTransGen (suppAdj Y) (Sum.inr j) (Sum.inl i) := by
    classical
    let z0 : Fin n := ⟨0, by omega⟩
    -- Show every vertex is reachable from `Sum.inl z0`
    let R₁ : Finset (Fin n) := Finset.univ.filter (fun i => Relation.ReflTransGen (suppAdj Y) (Sum.inl z0) (Sum.inl i))
    let C₁ : Finset (Fin n) := Finset.univ.filter (fun j => Relation.ReflTransGen (suppAdj Y) (Sum.inl z0) (Sum.inr j))
    have hR₁_zero : z0 ∈ R₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hno_cross1 : ∀ i ∈ R₁, ∀ j ∉ C₁, Y i j = 0 := by
      intro i hi j hj
      have hnotpos : ¬ 0 < Y i j := fun hpos => by
        apply hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hi).2 hpos⟩
      linarith [hY_DS.1 i j]
    have hno_cross2 : ∀ i ∉ R₁, ∀ j ∈ C₁, Y i j = 0 := by
      intro i hi j hj
      have hnotpos : ¬ 0 < Y i j := fun hpos => by
        apply hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hj).2 hpos⟩
      linarith [hY_DS.1 i j]
    have hcard_eq : R₁.card = C₁.card := by
      have h1 : (R₁.card : ℝ) = ∑ i ∈ R₁, ∑ j ∈ C₁, Y i j := by
        have hrow : ∀ i ∈ R₁, ∑ j ∈ C₁, Y i j = 1 := fun i hi => by
          rw [← hY_DS.2.1 i]
          exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hno_cross1 i hi j hj
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (C₁.card : ℝ) = ∑ j ∈ C₁, ∑ i ∈ R₁, Y i j := by
        have hcol : ∀ j ∈ C₁, ∑ i ∈ R₁, Y i j = 1 := fun j hj => by
          rw [← hY_DS.2.2 j]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hno_cross2 i hi j hj
        rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_comm] at h2
      exact_mod_cast (h1.trans h2.symm)
    have hR₁_univ : R₁ = Finset.univ := by
      by_contra hne
      have hne_sub : ∃ i₁ : Fin n, i₁ ∉ R₁ := by
        by_contra hall; push Not at hall
        exact hne (Finset.eq_univ_iff_forall.mpr hall)
      rcases hne_sub with ⟨i₁, hi₁⟩
      have h01 : z0 ≠ i₁ := fun h => hi₁ (h ▸ hR₁_zero)
      -- Both repeated-row permanents B(Y z0, Y z0) and B(Y i₁, Y i₁) vanish!
      have hB00 : permBilin Y z0 i₁ (Y z0) (Y z0) = 0 := by
        unfold permBilin twoRowMat
        rw [← Matrix.permanent_transpose]
        unfold Matrix.permanent
        refine Finset.sum_eq_zero fun σ _ => ?_
        -- Pigeonhole: R₁ ∪ {i₁} has card R₁.card + 1 > C₁.card, so some r ∈ R₁ ∪ {i₁} maps outside C₁!
        have hgt : C₁.card < (insert i₁ R₁).card := by
          rw [Finset.card_insert_of_notMem hi₁, hcard_eq]; omega
        have hex : ∃ r ∈ insert i₁ R₁, σ r ∉ C₁ := by
          by_contra hall; push Not at hall
          have hsub : (insert i₁ R₁).image σ ⊆ C₁ := by
            intro c hc; rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩; exact hall r hr
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ σ.injective] at this
          omega
        rcases hex with ⟨r, hr, hσr⟩
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp only [Matrix.transpose_apply]
        rcases Finset.mem_insert.mp hr with rfl | hrR₁
        · simp only [Matrix.updateRow_self]; exact hno_cross1 z0 hR₁_zero (σ r) hσr
        · have hr_ne : r ≠ i₁ := fun h => hi₁ (h ▸ hrR₁)
          by_cases hr0 : r = z0
          · rw [hr0]; simp only [Matrix.updateRow_ne (hr0 ▸ hr_ne), Matrix.updateRow_self]
            exact hno_cross1 z0 hR₁_zero (σ z0) (hr0 ▸ hσr)
          · simp only [Matrix.updateRow_ne hr_ne, Matrix.updateRow_ne hr0]
            exact hno_cross1 r hrR₁ (σ r) hσr
      have hB11 : permBilin Y z0 i₁ (Y i₁) (Y i₁) = 0 := by
        unfold permBilin twoRowMat
        rw [← Matrix.permanent_transpose]
        unfold Matrix.permanent
        refine Finset.sum_eq_zero fun σ _ => ?_
        -- C₁ has card R₁.card > (R₁.erase z0).card, so some c ∈ C₁ has σ.symm c ∉ R₁.erase z0!
        have hgt : (R₁.erase z0).card < C₁.card := by
          rw [Finset.card_erase_of_mem hR₁_zero, hcard_eq]
          have : 0 < R₁.card := Finset.card_pos.mpr ⟨z0, hR₁_zero⟩
          omega
        have hex : ∃ c ∈ C₁, σ.symm c ∉ R₁.erase z0 := by
          by_contra hall; push Not at hall
          have hsub : C₁.image σ.symm ⊆ R₁.erase z0 := by
            intro r hr; rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩; exact hall c hc
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ σ.symm.injective] at this
          omega
        rcases hex with ⟨c, hc, hrc⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm c)) ?_
        simp only [Matrix.transpose_apply, σ.apply_symm_apply]
        by_cases h1 : σ.symm c = i₁
        · rw [h1, Matrix.updateRow_self]; exact hno_cross2 i₁ hi₁ c hc
        · by_cases h0 : σ.symm c = z0
          · rw [Matrix.updateRow_ne h1, h0, Matrix.updateRow_self]; exact hno_cross2 i₁ hi₁ c hc
          · rw [Matrix.updateRow_ne h1, Matrix.updateRow_ne h0]
            have hnotR1 : σ.symm c ∉ R₁ := fun hmem => hrc (Finset.mem_erase.mpr ⟨h0, hmem⟩)
            exact hno_cross2 (σ.symm c) hnotR1 c hc
      -- Mixing rows z0 and i₁ strictly decreases permanent!
      have hmix_cont : Continuous (fun h : ℝ => frobNormSq (mixRow Y z0 i₁ h - uniformMat n)) := by
        have heq : (fun h : ℝ => frobNormSq (mixRow Y z0 i₁ h - uniformMat n)) =
            (fun h : ℝ => frobNormSq (Y - uniformMat n) - 2 * h * (1 - h) * ∑ j, (Y z0 j - Y i₁ j) ^ 2) :=
          funext fun h => frobNormSq_mixRow_sub_uniform Y h01 h
        rw [heq]; fun_prop
      have h0 : R ^ 2 < frobNormSq (mixRow Y z0 i₁ 0 - uniformMat n) := by
        rw [frobNormSq_mixRow_sub_uniform Y h01]; simpa using hY_Rgt
      have hev := hmix_cont.continuousAt.eventually (Ioi_mem_nhds h0)
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, hball⟩
      let h := min (δ / 2) (1 / 2 : ℝ)
      have hh0 : 0 < h := lt_min (half_pos hδ) (by norm_num)
      have hh1 : h < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hmem : h ∈ Metric.ball (0 : ℝ) δ := by
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have hmix_K : mixRow Y z0 i₁ h ∈ K :=
        ⟨doublyStochastic_mixRow hY_DS h01 hh0.le hh1.le, (hball hmem).le⟩
      have hmix_ge : p ≤ (mixRow Y z0 i₁ h).permanent := hY₀min hmix_K
      rw [permanent_mixRow Y h01 h, hB00, hB11, hY_perm] at hmix_ge
      nlinarith [mul_pos hh0 (sub_pos.mpr hh1)]
    have hC₁_univ : C₁ = Finset.univ := Finset.eq_univ_of_card C₁ (by rw [← hcard_eq, hR₁_univ, Finset.card_univ, Fintype.card_fin])
    intro i j
    have hj : Relation.ReflTransGen (suppAdj Y) (Sum.inl z0) (Sum.inr j) :=
      (Finset.mem_filter.mp (show j ∈ C₁ by rw [hC₁_univ]; exact Finset.mem_univ j)).2
    have hi : Relation.ReflTransGen (suppAdj Y) (Sum.inl z0) (Sum.inl i) :=
      (Finset.mem_filter.mp (show i ∈ R₁ by rw [hR₁_univ]; exact Finset.mem_univ i)).2
    have hsymm : ∀ u v, Relation.ReflTransGen (suppAdj Y) u v → Relation.ReflTransGen (suppAdj Y) v u := by
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact .head (suppAdj_symm hbc) ih
    have hj_rev : Relation.ReflTransGen (suppAdj Y) (Sum.inr j) (Sum.inl z0) := hsymm _ _ hj
    exact hj_rev.trans hi
  -- Step 2: All supported cofactors equal p!
  have hcof_eq : ∀ i j : Fin n, 0 < Y i j → permCofactor Y i j = p := by
    let V : Matrix (Fin n) (Fin n) ℝ := fun i j => Y i j * (permCofactor Y i j - p)
    have hV_zm : ZeroMargins V := by
      constructor
      · intro i
        dsimp [V]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [← permanent_eq_sum_row Y i, hY_perm, hY_DS.2.1 i, one_mul, sub_self]
      · intro j
        dsimp [V]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [← permanent_eq_sum_col Y j, hY_perm, hY_DS.2.2 j, one_mul, sub_self]
    let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |permCofactor Y i j - p|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |permCofactor Y i j - p| :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      linarith
    have hM_ge : ∀ i j, |permCofactor Y i j - p| ≤ M := fun i j => by
      have h1 : |permCofactor Y i j - p| ≤ ∑ k : Fin n, |permCofactor Y i k - p| :=
        Finset.single_le_sum (f := fun k => |permCofactor Y i k - p|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ k : Fin n, |permCofactor Y i k - p| ≤ ∑ r : Fin n, ∑ k : Fin n, |permCofactor Y r k - p| :=
        Finset.single_le_sum (f := fun r => ∑ k : Fin n, |permCofactor Y r k - p|)
          (fun r _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    have hboth : ∀ s : ℝ, |s| < 1 / M → DoublyStochastic (Y + s • V) := by
      intro s hs
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        dsimp only [V]
        have h1 : |s * (permCofactor Y i j - p)| ≤ 1 := by
          rw [abs_mul]
          calc |s| * |permCofactor Y i j - p| ≤ (1 / M) * M :=
                mul_le_mul hs.le (hM_ge i j) (abs_nonneg _) (by positivity)
            _ = 1 := one_div_mul_cancel hM_pos.ne'
        have h2 : -1 ≤ s * (permCofactor Y i j - p) := (abs_le.mp h1).1
        have hYnn := hY_DS.1 i j
        nlinarith
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hY_DS.2.1 i, hV_zm.1 i]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hY_DS.2.2 j, hV_zm.2 j]
    -- Both +V and -V are feasible for small t ≥ 0, so directional derivative is 0!
    have hpos_d := hlocal_line V ⟨1 / M, by positivity, fun t ht0 ht => hboth t (by rwa [abs_of_nonneg ht0])⟩
    have hneg_d := hlocal_line (-V) ⟨1 / M, by positivity, fun t ht0 ht => by
      have := hboth (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht)
      simpa [smul_neg, neg_smul] using this⟩
    rcases hpos_d with ⟨δ₁, hδ₁, h1⟩
    rcases hneg_d with ⟨δ₂, hδ₂, h2⟩
    have hloc_min : IsLocalMin (fun t : ℝ => (Y + t • V).permanent) 0 := by
      rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
      simp only [Real.dist_eq, sub_zero] at ht
      change (Y + (0 : ℝ) • V).permanent ≤ (Y + t • V).permanent
      rw [zero_smul, add_zero, hY_perm]
      by_cases ht0 : 0 ≤ t
      · exact h1 t ht0 (lt_of_lt_of_le (by rwa [abs_of_nonneg ht0] at ht) (min_le_left _ _))
      · push Not at ht0
        have hnt : 0 ≤ -t := by linarith
        have hnt_lt : -t < δ₂ := lt_of_lt_of_le (by rwa [abs_of_neg ht0] at ht) (min_le_right _ _)
        simpa [smul_neg, neg_smul] using h2 (-t) hnt hnt_lt
    have hder0 : ∑ i : Fin n, ∑ j : Fin n, V i j * permCofactor Y i j = 0 :=
      hloc_min.hasDerivAt_eq_zero (hasDerivAt_permanent_line Y V)
    have hsq0 : ∑ i : Fin n, ∑ j : Fin n, Y i j * (permCofactor Y i j - p) ^ 2 = 0 := by
      have hsub : ∑ i : Fin n, ∑ j : Fin n, V i j * p = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, hV_zm.1 i, zero_mul]
      have hrewrite : ∑ i : Fin n, ∑ j : Fin n, Y i j * (permCofactor Y i j - p) ^ 2 =
          (∑ i : Fin n, ∑ j : Fin n, V i j * permCofactor Y i j) -
          (∑ i : Fin n, ∑ j : Fin n, V i j * p) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [V]; ring
      rw [hrewrite, hder0, hsub, sub_self]
    intro i j hYpos
    have hrow0 : ∑ k : Fin n, Y i k * (permCofactor Y i k - p) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (hY_DS.1 r k) (sq_nonneg _)).mp hsq0 i (Finset.mem_univ i)
    have hterm0 : Y i j * (permCofactor Y i j - p) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hY_DS.1 i k) (sq_nonneg _)).mp hrow0 j (Finset.mem_univ j)
    have hsq := (mul_eq_zero.mp hterm0).resolve_left hYpos.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  -- Step 3: All cofactors ≥ p!
  have hcof_ge : ∀ i₀ j₀ : Fin n, p ≤ permCofactor Y i₀ j₀ := by
    intro i₀ j₀
    by_cases hpos : 0 < Y i₀ j₀
    · exact (hcof_eq i₀ j₀ hpos).ge
    · rcases exists_alt_cycle_of_reachable i₀ j₀ (hconn i₀ j₀) with
        ⟨m, rs, cs, hrs_inj, hcs_inj, hcs0, hrslast, hpos1, hpos2⟩
      -- Construct the alternating cycle perturbation V
      -- V(i, j) = +1 if (i,j) = (i₀, j₀), +1 if ∃ t : Fin m, (i,j) = (rs t.castSucc, cs t.succ),
      --         -1 if ∃ t : Fin (m+1), (i,j) = (rs t, cs t), 0 otherwise!
      -- Notice the three supports are pairwise disjoint because:
      -- (i₀, j₀) has Y i₀ j₀ = 0, while the others have Y > 0!
      -- And rs, cs are injective, so (rs t, cs t) ≠ (rs s.castSucc, cs s.succ)!
      let ePlus (i j : Fin n) : ℝ :=
        (if i = i₀ ∧ j = j₀ then 1 else 0) +
        ∑ t : Fin m, if i = rs (Fin.castSucc t) ∧ j = cs t.succ then 1 else 0
      let eMinus (i j : Fin n) : ℝ :=
        ∑ t : Fin (m + 1), if i = rs t ∧ j = cs t then 1 else 0
      let V : Matrix (Fin n) (Fin n) ℝ := fun i j => ePlus i j - eMinus i j
      have hV_row : ∀ i, ∑ j, V i j = 0 := by
        intro i
        simp only [V, ePlus, eMinus, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : (∑ j : Fin n, if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) = if i = i₀ then 1 else 0 := by
          by_cases hi : i = i₀ <;> simp [hi]
        have h2 : (∑ j : Fin n, ∑ t : Fin m, if i = rs (Fin.castSucc t) ∧ j = cs t.succ then (1 : ℝ) else 0) =
            ∑ t : Fin m, if i = rs (Fin.castSucc t) then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => by by_cases hi : i = rs (Fin.castSucc t) <;> simp [hi]
        have h3 : (∑ j : Fin n, ∑ t : Fin (m + 1), if i = rs t ∧ j = cs t then (1 : ℝ) else 0) =
            ∑ t : Fin (m + 1), if i = rs t then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => by by_cases hi : i = rs t <;> simp [hi]
        rw [h1, h2, h3, Fin.sum_univ_castSucc, hrslast]
        ring
      have hV_col : ∀ j, ∑ i, V i j = 0 := by
        intro j
        simp only [V, ePlus, eMinus, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin n, if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) = if j = j₀ then 1 else 0 := by
          by_cases hj : j = j₀ <;> simp [hj]
        have h2 : (∑ i : Fin n, ∑ t : Fin m, if i = rs (Fin.castSucc t) ∧ j = cs t.succ then (1 : ℝ) else 0) =
            ∑ t : Fin m, if j = cs t.succ then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => by by_cases hj : j = cs t.succ <;> simp [hj]
        have h3 : (∑ i : Fin n, ∑ t : Fin (m + 1), if i = rs t ∧ j = cs t then (1 : ℝ) else 0) =
            ∑ t : Fin (m + 1), if j = cs t then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => by by_cases hj : j = cs t <;> simp [hj]
        rw [h1, h2, h3, Fin.sum_univ_succ, hcs0]
        ring
      -- Feasibility of Y + t • V for small t > 0:
      have hmin_pos : ∃ ε > (0 : ℝ), ∀ t : Fin (m + 1), ε ≤ Y (rs t) (cs t) := by
        have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
        rcases Finset.exists_min_image Finset.univ (fun t => Y (rs t) (cs t)) hne with ⟨t₀, _, ht₀⟩
        exact ⟨Y (rs t₀) (cs t₀), hpos1 t₀, fun t => ht₀ t (Finset.mem_univ t)⟩
      rcases hmin_pos with ⟨ε, hε, hε_le⟩
      have hfeas : ∃ δ > (0 : ℝ), ∀ t, 0 ≤ t → t < δ → DoublyStochastic (Y + t • V) := by
        refine ⟨ε, hε, fun t ht0 htlt => ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩⟩
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          dsimp only [V]
          have hep : 0 ≤ ePlus i j := by
            dsimp [ePlus]
            refine add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num)
          by_cases hhit : ∃ s : Fin (m + 1), i = rs s ∧ j = cs s
          · rcases hhit with ⟨s, rfl, rfl⟩
            have hem : eMinus (rs s) (cs s) = 1 := by
              dsimp [eMinus]
              rw [Finset.sum_eq_single s]
              · simp
              · intro s' _ hs'
                have hne : ¬ (rs s = rs s' ∧ cs s = cs s') := fun h => hs' (hrs_inj h.1).symm
                simp [hne]
              · intro h; exact (h (Finset.mem_univ s)).elim
            rw [hem]
            have hle' := hε_le s
            nlinarith
          · have hem : eMinus i j = 0 := by
              dsimp [eMinus]
              refine Finset.sum_eq_zero fun s _ => ?_
              have hne : ¬ (i = rs s ∧ j = cs s) := fun h => hhit ⟨s, h⟩
              simp [hne]
            rw [hem]
            nlinarith [hY_DS.1 i j]
        · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hY_DS.2.1 i, hV_row i]
        · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hY_DS.2.2 j, hV_col j]
      rcases hlocal_line V hfeas with ⟨δ', hδ', hmin_line⟩
      -- Right derivative of g(t) = (Y + t • V).permanent at 0 is ≥ 0!
      have hd_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, V i j * permCofactor Y i j := by
        by_contra hlt
        push Not at hlt
        set L := ∑ i : Fin n, ∑ j : Fin n, V i j * permCofactor Y i j
        have hderiv := hasDerivAt_permanent_line Y V
        have htend := hderiv.tendsto_slope_zero_right
        have hev := htend.eventually (Iio_mem_nhds (show L < 0 from hlt))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨δ₂, hδ₂, hball⟩
        let t := min (δ' / 2) (δ₂ / 2)
        have ht_pos : 0 < t := lt_min (half_pos hδ') (half_pos hδ₂)
        have ht_ball : dist t (0 : ℝ) < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂)
        have hslope_neg : t⁻¹ * ((Y + t • V).permanent - (Y + (0 : ℝ) • V).permanent) < 0 := by
          simpa [slope_def_field, div_eq_inv_mul] using hball ht_ball ht_pos
        have hge : p ≤ (Y + t • V).permanent := hmin_line t ht_pos.le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'))
        have h0 : (Y + (0 : ℝ) • V).permanent = p := by simp [hY_perm]
        rw [h0] at hslope_neg
        have hnonneg : 0 ≤ t⁻¹ * ((Y + t • V).permanent - p) :=
          mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr hge)
        linarith
      -- Compute the exact directional derivative = permCofactor Y i₀ j₀ - p!
      have hd_eq : ∑ i : Fin n, ∑ j : Fin n, V i j * permCofactor Y i j = permCofactor Y i₀ j₀ - p := by
        simp only [V, ePlus, eMinus, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin n, ∑ j : Fin n, (if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) * permCofactor Y i j) =
            permCofactor Y i₀ j₀ := by
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : (∑ i : Fin n, ∑ j : Fin n,
              (∑ t : Fin m, if i = rs (Fin.castSucc t) ∧ j = cs t.succ then (1 : ℝ) else 0) * permCofactor Y i j) =
            (m : ℝ) * p := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          conv_lhs =>
            arg 2; ext j
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          have hterm : ∀ t : Fin m,
              (∑ i : Fin n, ∑ j : Fin n,
                (if i = rs (Fin.castSucc t) ∧ j = cs t.succ then (1 : ℝ) else 0) * permCofactor Y i j) = p := by
            intro t
            rw [Finset.sum_eq_single (rs (Fin.castSucc t))]
            · rw [Finset.sum_eq_single (cs t.succ)]
              · simp [hcof_eq _ _ (hpos2 t)]
              · intro j _ hj; simp [hj]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hswap : (∑ t : Fin m, ∑ j : Fin n, ∑ i : Fin n,
                (if i = rs (Fin.castSucc t) ∧ j = cs t.succ then (1 : ℝ) else 0) * permCofactor Y i j) =
              ∑ t : Fin m, ∑ i : Fin n, ∑ j : Fin n,
                (if i = rs (Fin.castSucc t) ∧ j = cs t.succ then (1 : ℝ) else 0) * permCofactor Y i j :=
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
          rw [hswap, Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h3 : (∑ i : Fin n, ∑ j : Fin n,
              (∑ t : Fin (m + 1), if i = rs t ∧ j = cs t then (1 : ℝ) else 0) * permCofactor Y i j) =
            ((m + 1 : ℕ) : ℝ) * p := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          conv_lhs =>
            arg 2; ext j
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          have hterm : ∀ t : Fin (m + 1),
              (∑ i : Fin n, ∑ j : Fin n,
                (if i = rs t ∧ j = cs t then (1 : ℝ) else 0) * permCofactor Y i j) = p := by
            intro t
            rw [Finset.sum_eq_single (rs t)]
            · rw [Finset.sum_eq_single (cs t)]
              · simp [hcof_eq _ _ (hpos1 t)]
              · intro j _ hj; simp [hj]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [hi]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hswap : (∑ t : Fin (m + 1), ∑ j : Fin n, ∑ i : Fin n,
                (if i = rs t ∧ j = cs t then (1 : ℝ) else 0) * permCofactor Y i j) =
              ∑ t : Fin (m + 1), ∑ i : Fin n, ∑ j : Fin n,
                (if i = rs t ∧ j = cs t then (1 : ℝ) else 0) * permCofactor Y i j :=
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
          rw [hswap, Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [h1, h2, h3]
        push_cast
        ring
      linarith
  -- Step 4: Since R^2 < frobNormSq (Y - P), Y ≠ uniformMat n, so some two rows differ!
  have hY_ne_P : Y ≠ uniformMat n := fun hEq => by
    rw [hEq, sub_self] at hY_Rgt
    have h0 : frobNormSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [frobNormSq]
    rw [h0] at hY_Rgt
    nlinarith [sq_nonneg R]
  have hex_diff : ∃ i₀ i₁ : Fin n, Y i₀ ≠ Y i₁ := by
    by_contra hall
    push Not at hall
    apply hY_ne_P
    ext i j
    have hcol := hY_DS.2.2 j
    have hcongr : ∀ r : Fin n, Y r j = Y i j := fun r => congrFun (hall r i) j
    rw [Finset.sum_congr rfl (fun r _ => hcongr r), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcol
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [uniformMat]
    field_simp [hn_ne]
    linarith
  rcases hex_diff with ⟨i₀, i₁, hrow_ne⟩
  have h01 : i₀ ≠ i₁ := fun h => hrow_ne (by rw [h])
  -- Step 5: Alexandrov-Fenchel forces B(Y i₀, Y i₀) = B(Y i₁, Y i₁) = p, so mixing preserves per = p
  -- while strictly decreasing frobNormSq (· - P)!
  have hB00_ge : p ≤ permBilin Y i₀ i₁ (Y i₀) (Y i₀) := by
    rw [permBilin_self_row0 Y h01]
    calc p = (∑ j : Fin n, Y i₀ j) * p := by rw [hY_DS.2.1 i₀, one_mul]
      _ = ∑ j : Fin n, Y i₀ j * p := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin n, Y i₀ j * permCofactor Y i₁ j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcof_ge i₁ j) (hY_DS.1 i₀ j)
  have hB11_ge : p ≤ permBilin Y i₀ i₁ (Y i₁) (Y i₁) := by
    rw [permBilin_self_row1 Y h01]
    calc p = (∑ j : Fin n, Y i₁ j) * p := by rw [hY_DS.2.1 i₁, one_mul]
      _ = ∑ j : Fin n, Y i₁ j * p := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin n, Y i₁ j * permCofactor Y i₀ j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcof_ge i₀ j) (hY_DS.1 i₁ j)
  have hAF := alexandrov_fenchel_two_rows hn Y h01 (fun i j _ _ => hY_DS.1 i j)
    (Y i₀) (Y i₁) (fun j => hY_DS.1 i₀ j) (fun j => hY_DS.1 i₁ j)
  rw [permBilin_orig Y h01, hY_perm] at hAF
  have hB00_eq : permBilin Y i₀ i₁ (Y i₀) (Y i₀) = p := by nlinarith
  have hB11_eq : permBilin Y i₀ i₁ (Y i₁) (Y i₁) = p := by nlinarith
  -- Choose small h ∈ (0, 1/2) keeping mixRow Y i₀ i₁ h outside sphere R
  have hdiff_pos : 0 < ∑ j : Fin n, (Y i₀ j - Y i₁ j) ^ 2 := by
    have hex_j : ∃ j : Fin n, Y i₀ j ≠ Y i₁ j := by
      by_contra hall; push Not at hall; exact hrow_ne (funext hall)
    rcases hex_j with ⟨j₀, hj₀⟩
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)⟩
  let Sdiff := ∑ j : Fin n, (Y i₀ j - Y i₁ j) ^ 2
  have hS_pos : 0 < Sdiff := hdiff_pos
  let h := min (1 / 2 : ℝ) ((frobNormSq (Y - uniformMat n) - R ^ 2) / (4 * Sdiff))
  have hh_pos : 0 < h := lt_min (by norm_num) (div_pos (sub_pos.mpr hY_Rgt) (by positivity))
  have hh_le_half : h ≤ 1 / 2 := min_le_left _ _
  have hh_le_gap : h ≤ (frobNormSq (Y - uniformMat n) - R ^ 2) / (4 * Sdiff) := min_le_right _ _
  have hmix_frob := frobNormSq_mixRow_sub_uniform Y h01 h
  have hmix_Rge : R ^ 2 ≤ frobNormSq (mixRow Y i₀ i₁ h - uniformMat n) := by
    rw [hmix_frob]
    have h1 : 2 * h * (1 - h) * Sdiff ≤ 2 * h * Sdiff := by
      have : 0 ≤ 2 * h * h * Sdiff := by positivity
      linarith
    have h2 : 2 * h * Sdiff ≤ (frobNormSq (Y - uniformMat n) - R ^ 2) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hh_le_gap (show 0 ≤ 2 * Sdiff by positivity)
      have hsimp : (frobNormSq (Y - uniformMat n) - R ^ 2) / (4 * Sdiff) * (2 * Sdiff) =
          (frobNormSq (Y - uniformMat n) - R ^ 2) / 2 := by field_simp [hS_pos.ne']; ring
      linarith
    linarith
  have hmix_perm : (mixRow Y i₀ i₁ h).permanent = p := by
    rw [permanent_mixRow Y h01 h, hB00_eq, hB11_eq, hY_perm]; ring
  have hmix_Kmin : mixRow Y i₀ i₁ h ∈ Kmin :=
    ⟨⟨doublyStochastic_mixRow hY_DS h01 hh_pos.le (by linarith), hmix_Rge⟩, hmix_perm⟩
  have hmin_contra : frobNormSq (Y - uniformMat n) ≤ frobNormSq (mixRow Y i₀ i₁ h - uniformMat n) :=
    hYminF hmix_Kmin
  rw [hmix_frob] at hmin_contra
  have hstrict : 0 < 2 * h * (1 - h) * Sdiff := by
    have : 0 < 1 - h := by linarith
    positivity
  linarith

/-! ### Reduction hypotheses `H1`..`H4` and reduction `main` -/

/-- Outer sphere comparison for `n ≥ 22` at squared radius `729 / (625 * (n - 1))`. -/
def H1 : Prop := ∀ n : ℕ, 22 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ,
  (∀ i j, 0 ≤ X i j) → (∀ i, ∑ j, X i j = 1) → (∀ j, ∑ i, X i j = 1) →
  (∑ i, ∑ j, (X i j - (n : ℝ)⁻¹) ^ 2) = (729 : ℝ) / (625 * ((n - 1 : ℕ) : ℝ)) →
  (numDerangements (n - 1) : ℝ) * (((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) /
    (((n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) : ℕ) : ℝ)) ^ (n - 1) < X.permanent

/-- Outer sphere comparison for `4 ≤ n ≤ 21` at an explicit squared radius `0 ≤ u ≤ innerRadius(n)^2`. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 21 →
  ∃ u : ℝ, 0 ≤ u ∧
    u ≤ (if n ≤ 11 then
          (((if n = 4 then 543 else if n = 5 then 510 else if n = 6 then 480 else if n = 7 then 450
             else if n = 8 then 430 else if n = 9 then 410 else if n = 10 then 400 else 390 : ℕ) : ℝ) / 1000) ^ 2
        else (729 : ℝ) / (625 * ((n - 1 : ℕ) : ℝ))) ∧
    ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ X i j) → (∀ i, ∑ j, X i j = 1) → (∀ j, ∑ i, X i j = 1) →
      (∑ i, ∑ j, (X i j - (n : ℝ)⁻¹) ^ 2) = u →
      (numDerangements (n - 1) : ℝ) * (((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) /
        (((n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) : ℕ) : ℝ)) ^ (n - 1) < X.permanent

/-- Inner ball optimality on the Brualdi face for `n ≥ 21` within squared radius `729 / (625 * (n - 1))`. -/
def H3 : Prop := ∀ n : ℕ, 21 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ,
  OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix.InFace X →
  (∑ i, ∑ j, (X i j - (n : ℝ)⁻¹) ^ 2) ≤ (729 : ℝ) / (625 * ((n - 1 : ℕ) : ℝ)) →
  (numDerangements (n - 1) : ℝ) * (((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) /
    (((n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) : ℕ) : ℝ)) ^ (n - 1) ≤ X.permanent

/-- Inner ball optimality on the Brualdi face for `4 ≤ n ≤ 20` within the certified squared radius. -/
def H4 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 20 → ∀ X : Matrix (Fin n) (Fin n) ℝ,
  OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix.InFace X →
  (∑ i, ∑ j, (X i j - (n : ℝ)⁻¹) ^ 2) ≤
    (if n ≤ 11 then
      (((if n = 4 then 543 else if n = 5 then 510 else if n = 6 then 480 else if n = 7 then 450
         else if n = 8 then 430 else if n = 9 then 410 else if n = 10 then 400 else 390 : ℕ) : ℝ) / 1000) ^ 2
    else (729 : ℝ) / (625 * ((n - 1 : ℕ) : ℝ))) →
  (numDerangements (n - 1) : ℝ) * (((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) /
    (((n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) : ℕ) : ℝ)) ^ (n - 1) ≤ X.permanent

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix.main := by
  intro h1 h2 h3 h4 n hn
  refine ⟨Xstar n, inFace_Xstar hn, pos_Xstar hn, ?_⟩
  intro X hX
  rw [permanent_Xstar hn]
  have hp_def : pStar n = (numDerangements (n - 1) : ℝ) *
      (((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) /
        (((n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) : ℕ) : ℝ)) ^ (n - 1) := rfl
  have hfrob_def : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      frobNormSq (M - uniformMat n) = ∑ i, ∑ j, (M i j - (n : ℝ)⁻¹) ^ 2 := fun _ => rfl
  by_cases h22 : 22 ≤ n
  · let u : ℝ := (729 : ℝ) / (625 * ((n - 1 : ℕ) : ℝ))
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    by_cases hball : frobNormSq (X - uniformMat n) ≤ u
    · rw [hfrob_def] at hball
      rw [hp_def]
      exact h3 n (by omega) X hX hball
    · push Not at hball
      have hsph : ∀ M : Matrix (Fin n) (Fin n) ℝ,
          DoublyStochastic M → frobNormSq (M - uniformMat n) = (Real.sqrt u) ^ 2 → pStar n < M.permanent := by
        intro M hM hM_sph
        rw [Real.sq_sqrt hu_nn, hfrob_def] at hM_sph
        rw [hp_def]
        exact h1 n h22 M hM.1 hM.2.1 hM.2.2 hM_sph
      have hext := sphere_to_exterior (by omega) (Real.sqrt u) (pStar n) (Real.sqrt_nonneg u) hsph
        X (doublyStochastic_of_inFace hX) (by rw [Real.sq_sqrt hu_nn]; exact hball.le)
      exact hext.le
  · have h21 : n ≤ 21 := by omega
    rcases h2 n hn h21 with ⟨u, hu_nn, hu_le, hsph_raw⟩
    by_cases hball : frobNormSq (X - uniformMat n) ≤ u
    · have hle_in := (hfrob_def X ▸ hball).trans hu_le
      rw [hp_def]
      by_cases h20 : n ≤ 20
      · exact h4 n hn h20 X hX hle_in
      · have hnot11 : ¬ n ≤ 11 := by omega
        rw [if_neg hnot11] at hle_in
        exact h3 n (by omega) X hX hle_in
    · push Not at hball
      have hsph : ∀ M : Matrix (Fin n) (Fin n) ℝ,
          DoublyStochastic M → frobNormSq (M - uniformMat n) = (Real.sqrt u) ^ 2 → pStar n < M.permanent := by
        intro M hM hM_sph
        rw [Real.sq_sqrt hu_nn, hfrob_def] at hM_sph
        rw [hp_def]
        exact hsph_raw M hM.1 hM.2.1 hM.2.2 hM_sph
      have hext := sphere_to_exterior (by omega) (Real.sqrt u) (pStar n) (Real.sqrt_nonneg u) hsph
        X (doublyStochastic_of_inFace hX) (by rw [Real.sq_sqrt hu_nn]; exact hball.le)
      exact hext.le

end OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1
