import OMAReductions.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

namespace BrualdiH3

open Finset Equiv Matrix Polynomial
open OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix

/-! ### 1. Basic definitions and derangement identities -/

def DoublyStochastic {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)

def ZeroMargins {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j, V i j = 0) ∧ (∀ j, ∑ i, V i j = 0)

def InTangent {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ZeroMargins V ∧ ∀ i j, ¬ Allowed i j → V i j = 0

noncomputable def uniformMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (n : ℝ)⁻¹

noncomputable def alpha (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (n : ℝ) ^ n

def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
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

def denomD (n : ℕ) : ℕ :=
  (n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2)

noncomputable def tStar (n : ℕ) : ℝ :=
  (((n - 2) * numDerangements (n - 2) : ℕ) : ℝ) / (denomD n : ℝ)

noncomputable def aStar (n : ℕ) : ℝ :=
  (numDerangements (n - 1) : ℝ) / (denomD n : ℝ)

noncomputable def bStar (n : ℕ) : ℝ :=
  ((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ℝ) / (denomD n : ℝ)

noncomputable def Xstar (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then tStar n else aStar n
    else
      if j.val = 0 then aStar n else if i = j then 0 else bStar n

noncomputable def pStar (n : ℕ) : ℝ :=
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
def permCofactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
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

/-! ### 1. Centered matching expansion `per(P + Y) / α_n = ∑ H_k(Y)` -/

noncomputable def Acoeff (n k : ℕ) : ℝ :=
  (n : ℝ) ^ k * ((n - k).factorial : ℝ) / (n.factorial : ℝ)

noncomputable def sigma (k : ℕ) {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
        ∏ t : Fin k, Y (r t) (c t)

noncomputable def Hterm (k : ℕ) {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Acoeff n k * sigma k Y

lemma Acoeff_pos {n k : ℕ} (hn : 0 < n) : 0 < Acoeff n k := by
  unfold Acoeff
  positivity

lemma Acoeff_zero (n : ℕ) : Acoeff n 0 = 1 := by
  unfold Acoeff
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp [hf]

lemma sigma_zero {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : sigma 0 Y = 1 := by
  unfold sigma
  have huniq : Finset.univ.filter (Function.Injective : (Fin 0 → Fin n) → Prop) = {Fin.elim0} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => funext fun a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩
  rw [huniq]
  simp

lemma Hterm_zero {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : Hterm 0 Y = 1 := by
  rw [Hterm, Acoeff_zero, sigma_zero, mul_one]

lemma sigma_one_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    sigma 1 Y = 0 := by
  unfold sigma
  have hinj : Finset.univ.filter (Function.Injective : (Fin 1 → Fin n) → Prop) = Finset.univ := by
    ext f; simp [Function.Injective]
  rw [hinj]
  have hsum : (∑ r : Fin 1 → Fin n, ∑ c : Fin 1 → Fin n, ∏ t : Fin 1, Y (r t) (c t)) =
      ∑ i : Fin n, ∑ j : Fin n, Y i j := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun r => ?_
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun c => ?_
    simp
  rw [hsum]
  simp [hY.1]

lemma Hterm_one_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Hterm 1 Y = 0 := by
  rw [Hterm, sigma_one_of_zeroMargins hY, mul_zero]

lemma sigma_smul (k : ℕ) {n : ℕ} (c : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    sigma k (c • Y) = c ^ k * sigma k Y := by
  unfold sigma
  have hprod : ∀ (r f : Fin k → Fin n),
      (∏ t : Fin k, (c • Y) (r t) (f t)) = c ^ k * ∏ t : Fin k, Y (r t) (f t) := by
    intro r f
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
               Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod, ← Finset.mul_sum]
  ring

lemma Hterm_smul (k : ℕ) {n : ℕ} (c : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Hterm k (c • Y) = c ^ k * Hterm k Y := by
  unfold Hterm
  rw [sigma_smul]
  ring

/-- Number of permutations of `Fin n` agreeing with a given pair of `k`-injections `(r, c)`. -/
private lemma card_perm_extending {n k : ℕ} (_hk : k ≤ n)
    {r c : Fin k → Fin n} (hr : Function.Injective r) (hc : Function.Injective c) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t)).card =
      (n - k).factorial := by
  let S_c := {j : Fin n // j ∉ Finset.univ.image c}
  let S_r := {i : Fin n // i ∉ Finset.univ.image r}
  have hcard_c : Fintype.card S_c = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  have hcard_r : Fintype.card S_r = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hbij : (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t)).card =
      Fintype.card (S_c ≃ S_r) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun σ hσ =>
        let hσ' := (Finset.mem_filter.mp hσ).2
        { toFun := fun ⟨j, hj⟩ => ⟨σ j, by
            rw [Finset.mem_image]; rintro ⟨t, _, ht⟩
            exact hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, σ.injective (hσ' t |>.trans ht)⟩)⟩
          invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, by
            rw [Finset.mem_image]; rintro ⟨t, _, ht⟩
            have := congrArg σ ht
            rw [hσ' t, σ.apply_symm_apply] at this
            exact hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, this⟩)⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i) })
      (fun _ _ => Finset.mem_univ _)
      (fun σ₁ hσ₁ σ₂ hσ₂ hEq => by
        have h1 := (Finset.mem_filter.mp hσ₁).2
        have h2 := (Finset.mem_filter.mp hσ₂).2
        refine Equiv.ext fun j => ?_
        by_cases hj : j ∈ Finset.univ.image c
        · rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
          exact (h1 t).trans (h2 t).symm
        · exact congrArg (fun e : S_c ≃ S_r => (e ⟨j, hj⟩).1) hEq)
      (fun e _ => by
        classical
        -- Construct σ : Perm (Fin n) sending c t ↦ r t and j ∉ im c ↦ (e ⟨j, hj⟩).1
        let f : Fin n → Fin n := fun j =>
          if hj : j ∈ Finset.univ.image c then
            r (Classical.choose (Finset.mem_image.mp hj))
          else (e ⟨j, hj⟩).1
        have hf_c : ∀ t : Fin k, f (c t) = r t := fun t => by
          have hmem : c t ∈ Finset.univ.image c := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
          simp only [f, hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hc hspec]
        have hf_inj : Function.Injective f := by
          intro j₁ j₂ hEq
          by_cases h1 : j₁ ∈ Finset.univ.image c <;> by_cases h2 : j₂ ∈ Finset.univ.image c
          · rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨t₂, _, rfl⟩
            rw [hf_c, hf_c] at hEq
            rw [hr hEq]
          · rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
            rw [hf_c] at hEq
            simp only [f, h2, ↓reduceDIte] at hEq
            exact ((e ⟨j₂, h2⟩).2 (Finset.mem_image.mpr ⟨t₁, Finset.mem_univ _, hEq⟩)).elim
          · rcases Finset.mem_image.mp h2 with ⟨t₂, _, rfl⟩
            rw [hf_c] at hEq
            simp only [f, h1, ↓reduceDIte] at hEq
            exact ((e ⟨j₁, h1⟩).2 (Finset.mem_image.mpr ⟨t₂, Finset.mem_univ _, hEq.symm⟩)).elim
          · simp only [f, h1, h2, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
        let σ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => hf_c t⟩, ?_⟩
        refine Equiv.ext fun ⟨j, hj⟩ => Subtype.ext ?_
        dsimp only [Equiv.coe_fn_mk]
        simp only [σ, Equiv.ofBijective_apply, f, hj, ↓reduceDIte])
  rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (hcard_c.trans hcard_r.symm)), hcard_c]

/-- Centered matching expansion: `per(P + Y) / α_n = ∑_{k=0}^n H_k(Y)`. -/
theorem permanent_add_uniform_div_alpha {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (uniformMat n + Y).permanent / alpha n = ∑ k ∈ Finset.range (n + 1), Hterm k Y := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have halpha_ne : alpha n ≠ 0 := (alpha_pos hn).ne'
  rw [div_eq_iff halpha_ne]
  -- Expand `(uniformMat n + Y).permanent` by `Finset.prod_add` over `S ⊆ Fin n`:
  have hexp : (uniformMat n + Y).permanent =
      ∑ k ∈ Finset.range (n + 1),
        ((n : ℝ)⁻¹) ^ (n - k) *
          ∑ S ∈ Finset.univ.powersetCard k,
            ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j := by
    unfold Matrix.permanent
    have h1 : ∀ σ : Perm (Fin n),
        (∏ j : Fin n, (uniformMat n + Y) (σ j) j) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            ((n : ℝ)⁻¹) ^ (n - S.card) * ∏ j ∈ S, Y (σ j) j := by
      intro σ
      have : (∏ j : Fin n, (uniformMat n + Y) (σ j) j) =
          ∏ j : Fin n, (Y (σ j) j + (n : ℝ)⁻¹) := by
        refine Finset.prod_congr rfl fun j _ => by simp [uniformMat, add_comm]
      rw [this, Finset.prod_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS),
          Finset.card_univ, Fintype.card_fin, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    -- Partition powerset by cardinality k ∈ range (n + 1)
    have hpart : (Finset.univ : Finset (Fin n)).powerset =
        (Finset.range (n + 1)).biUnion (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
                 Finset.mem_range, Finset.mem_powersetCard, true_and]
      exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2, ← Finset.mul_sum]
    · intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hexp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  -- Relate `∑ S (card k), ∑ σ, ∏ j ∈ S, Y (σ j) j` to `∑ r inj, ∑ c inj, ∏ t, Y (r t) (c t)`!
  -- Multiply both sides by `k!`: each `(S, σ)` has `k!` orderings `c : Fin k ↪ Fin n` of `S`,
  -- and each `(r, c)` has `(n - k)!` extensions `σ`!
  have hcount :
      (k.factorial : ℝ) * (∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j) =
      ((n - k).factorial : ℝ) *
        ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
            ∏ t : Fin k, Y (r t) (c t) := by
    -- Show BOTH sides equal `∑ c inj, ∑ σ : Perm (Fin n), ∏ t : Fin k, Y (σ (c t)) (c t)`!
    let Mid := ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      ∑ σ : Perm (Fin n), ∏ t : Fin k, Y (σ (c t)) (c t)
    have hL : (k.factorial : ℝ) * (∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j) = Mid := by
      unfold Mid
      -- Partition `c inj` by `Finset.univ.image c = S`!
      have hpart_c : Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop) =
          (Finset.univ.powersetCard k).biUnion (fun S =>
            (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
              (fun c => Finset.univ.image c = S)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                   Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro hc
          exact ⟨Finset.univ.image c, Finset.card_image_of_injective _ hc |>.trans (by simp), hc, rfl⟩
        · rintro ⟨_, _, hc, _⟩; exact hc
      rw [hpart_c, Finset.sum_biUnion]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hterm : ∀ c ∈ (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
            (fun c => Finset.univ.image c = S),
            (∑ σ : Perm (Fin n), ∏ t : Fin k, Y (σ (c t)) (c t)) =
            ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j := by
          intro c hc
          have hcinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          have hcimg := (Finset.mem_filter.mp hc).2
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← hcimg, Finset.prod_image (fun a _ b _ hab => hcinj hab)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        -- Number of injections c : Fin k → Fin n with image S equals k!
        have hbij_S : ((Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
            (fun c => Finset.univ.image c = S)).card = Fintype.card (Fin k ≃ S) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun c hc =>
              let h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
              let h2 := (Finset.mem_filter.mp hc).2
              Equiv.ofBijective
                (fun t => ⟨c t, h2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ t)⟩)
                ⟨fun a b hab => h1 (congrArg Subtype.val hab),
                 fun ⟨x, hx⟩ => by
                   rw [← h2] at hx
                   rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
                   exact ⟨t, rfl⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ _ c₂ _ hEq => funext fun t => congrArg (fun e : Fin k ≃ S => (e t).1) hEq)
            (fun e _ => ⟨fun t => (e t).1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun a b hab => e.injective (Subtype.ext hab), ?_⟩
              ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨t, ht⟩ => ht ▸ (e t).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩,
              by ext t; rfl⟩)
        rw [hbij_S, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
      · intro S₁ _ S₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro c h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hR : ((n - k).factorial : ℝ) *
        ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
            ∏ t : Fin k, Y (r t) (c t) = Mid := by
      unfold Mid
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcinj := (Finset.mem_filter.mp hc).2
      -- Partition `σ : Perm (Fin n)` by `r = σ ∘ c`!
      have hpart_σ : (Finset.univ : Finset (Perm (Fin n))) =
          (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).biUnion
            (fun r => Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t)) := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨fun t => σ (c t), σ.injective.comp hcinj, fun _ => rfl⟩
      conv_rhs => rw [hpart_σ, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => by
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro σ h1 h2
        exact hne (funext fun t => ((Finset.mem_filter.mp h1).2 t).symm.trans ((Finset.mem_filter.mp h2).2 t)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrinj := (Finset.mem_filter.mp hr).2
      have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => ∀ t : Fin k, σ (c t) = r t),
          (∏ t : Fin k, Y (σ (c t)) (c t)) = ∏ t : Fin k, Y (r t) (c t) := by
        intro σ hσ
        refine Finset.prod_congr rfl fun t _ => by rw [(Finset.mem_filter.mp hσ).2 t]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_perm_extending hkn hrinj hcinj,
          nsmul_eq_mul]
    exact hL.trans hR.symm
  -- Combine algebra: `((n:ℝ)⁻¹)^(n-k) * (S-sum) = Hterm k Y * alpha n`!
  unfold Hterm Acoeff sigma alpha
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnpow : (n : ℝ) ^ k / (n : ℝ) ^ n = ((n : ℝ)⁻¹) ^ (n - k) := by
    rw [inv_pow]
    have h1 : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [h1]
    have hnk_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_ne
    have hnmk_ne : (n : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hn_ne
    field_simp [hnk_ne, hnmk_ne]
  have hS_eq : ∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Perm (Fin n), ∏ j ∈ S, Y (σ j) j =
      (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ) *
        ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
            ∏ t : Fin k, Y (r t) (c t) := by
    have hmul := congrArg ((k.factorial : ℝ)⁻¹ * ·) hcount
    rw [← mul_assoc, inv_mul_cancel₀ hkf_ne, one_mul, ← mul_assoc] at hmul
    exact hmul
  rw [hS_eq, ← hnpow]
  field_simp [hnf_ne, hkf_ne, pow_ne_zero n hn_ne]

/-! ### 2. Signed permutation distinctness expansion -/

/-- Inclusion-exclusion on injectivity via alternating sum over `Perm (Fin k)`. -/
lemma sum_inj_eq_sum_perm_sign {n k : ℕ} (F : (Fin k → Fin n) → ℝ) :
    ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), F r =
    ∑ π : Perm (Fin k), ((Perm.sign π : ℤ) : ℝ) *
      ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t), F r := by
  have hstab : ∀ r : Fin k → Fin n,
      (∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t),
        ((Perm.sign π : ℤ) : ℝ)) = if Function.Injective r then 1 else 0 := by
    intro r
    by_cases hr : Function.Injective r
    · simp only [hr, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t) = {1} := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Equiv.ext fun t => hr (h t), fun h t => by rw [h]; rfl⟩
      rw [hfilt]; simp
    · simp only [hr, ↓reduceIte]
      unfold Function.Injective at hr
      push Not at hr
      rcases hr with ⟨a, b, hrab, hab⟩
      let τ : Perm (Fin k) := Equiv.swap a b
      have hτ_pres : ∀ t, r (τ t) = r t := fun t => by
        by_cases hta : t = a
        · subst hta; simp [τ, hrab]
        · by_cases htb : t = b
          · subst htb; simp [τ, hrab]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hta htb]
      let S := Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t)
      have hneg : ∑ π ∈ S, ((Perm.sign π : ℤ) : ℝ) = -(∑ π ∈ S, ((Perm.sign π : ℤ) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun π _ => τ * π) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          intro t; simp only [Perm.coe_mul, Function.comp_apply, hτ_pres, hπ t]
        · intro π₁ _ π₂ _ h; exact mul_left_cancel h
        · intro π hπ
          refine ⟨τ * π, ?_, by simp [τ, ← mul_assoc]⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          intro t; simp only [Perm.coe_mul, Function.comp_apply, hτ_pres, hπ t]
        · intro π _
          rw [map_mul, Perm.sign_swap hab]
          push_cast
          ring
      linarith
  have hlhs : ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), F r =
      ∑ r : Fin k → Fin n, (if Function.Injective r then (1 : ℝ) else 0) * F r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  rw [hlhs]
  simp_rw [← hstab, Finset.sum_mul]
  have h1 : ∀ r : Fin k → Fin n,
      (∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, r (π t) = r t),
        ((Perm.sign π : ℤ) : ℝ) * F r) =
      ∑ π : Perm (Fin k), if (∀ t, r (π t) = r t) then ((Perm.sign π : ℤ) : ℝ) * F r else 0 :=
    fun r => Finset.sum_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]

/-- If `π` has a fixed point `t₀` and `Z` has zero column sums, the fixed-point sum vanishes. -/
lemma sum_fix_vanish_of_fixedPoint {n k : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZcol : ∀ j, ∑ i, Z i j = 0) (π : Perm (Fin k)) {t₀ : Fin k} (hfix : π t₀ = t₀)
    (c : Fin k → Fin n) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
      ∏ t : Fin k, Z (r t) (c t) = 0 := by
  -- Split `r` into its value `i = r t₀` (completely unconstrained!) and its values on `univ.erase t₀`.
  let Rrest := Finset.univ.filter (fun f : {t : Fin k // t ≠ t₀} → Fin n =>
    ∀ t : {t : Fin k // t ≠ t₀}, f ⟨π t.1, fun h => t.2 (π.injective (h.trans hfix.symm))⟩ = f t)
  have hbij :
      ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
        ∏ t : Fin k, Z (r t) (c t) =
      ∑ f ∈ Rrest, ∑ i : Fin n,
        Z i (c t₀) * ∏ t : {t : Fin k // t ≠ t₀}, Z (f t) (c t.1) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun r _ => (fun t => r t.1, r t₀)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_product, Rrest, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hr ⊢
      intro t; exact hr t.1
    · intro r₁ _ r₂ _ hEq
      funext t
      by_cases ht : t = t₀
      · subst ht; exact congrArg Prod.snd hEq
      · exact congrFun (congrArg Prod.fst hEq) ⟨t, ht⟩
    · rintro ⟨f, i⟩ hfi
      simp only [Finset.mem_product, Rrest, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hfi
      let r : Fin k → Fin n := fun t => if ht : t = t₀ then i else f ⟨t, ht⟩
      refine ⟨r, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro t
        by_cases ht : t = t₀
        · subst ht; simp [r, hfix]
        · have hπt : π t ≠ t₀ := fun h => ht (π.injective (h.trans hfix.symm))
          simp only [r, ht, hπt, ↓reduceDIte]
          exact hfi ⟨t, ht⟩
      · ext t
        · simp [r, t.2]
        · simp [r]
    · intro r _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
      congr 1
      refine Finset.prod_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨t, ht⟩ _ => ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
  rw [hbij]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [← Finset.sum_mul, hZcol (c t₀), zero_mul]

/-- Exact derangement expansion of `k! * σ_k(Z)` for any zero-margin matrix `Z`. -/
theorem factorial_mul_sigma_eq_derangements {n k : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) :
    (k.factorial : ℝ) * sigma k Z =
    ∑ π₁ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, π t ≠ t),
      ∑ π₂ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, π t ≠ t),
        ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin k, Z (r t) (c t) := by
  unfold sigma
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul]
  rw [sum_inj_eq_sum_perm_sign]
  -- Swap sum over c and expand inner injectivity too
  have hinner : ∀ π₁ : Perm (Fin k),
      (∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
          ∏ t : Fin k, Z (r t) (c t)) =
      ∑ π₂ : Perm (Fin k), ((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t) := by
    intro π₁
    simp_rw [sum_inj_eq_sum_perm_sign]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π₂ _ => by rw [← Finset.mul_sum]
  have hmul_out : ∀ π₁ : Perm (Fin k),
      ((Perm.sign π₁ : ℤ) : ℝ) *
        (∑ π₂ : Perm (Fin k), ((Perm.sign π₂ : ℤ) : ℝ) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin k, Z (r t) (c t)) =
      ∑ π₂ : Perm (Fin k), ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) :=
    fun π₁ => Finset.mul_sum _ _ _
  simp_rw [hinner, hmul_out]
  -- Drop any π₁ or π₂ with a fixed point!
  have hdrop1 : ∀ π₁ : Perm (Fin k), (∃ t₀, π₁ t₀ = t₀) →
      (∑ π₂ : Perm (Fin k), ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t))) = 0 := by
    intro π₁ ⟨t₀, ht₀⟩
    refine Finset.sum_eq_zero fun π₂ _ => ?_
    rw [Finset.sum_comm]
    have h0 : ∀ c : Fin k → Fin n,
        (∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∏ t : Fin k, Z (r t) (c t)) = 0 :=
      fun c => sum_fix_vanish_of_fixedPoint hZ.2 π₁ ht₀ c
    simp [h0]
  have hdrop2 : ∀ π₁ π₂ : Perm (Fin k), (∃ t₀, π₂ t₀ = t₀) →
      ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) = 0 := by
    intro π₁ π₂ ⟨t₀, ht₀⟩
    have h0 : ∀ r : Fin k → Fin n,
        (∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin k, Z (r t) (c t)) = 0 := by
      intro r
      have := sum_fix_vanish_of_fixedPoint (Z := Zᵀ) (fun j => hZ.1 j) π₂ ht₀ r
      simpa [Matrix.transpose_apply] using this
    simp [h0]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Perm (Fin k) => ∀ t, π t ≠ t)]
  have hz1 : ∑ π₁ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ¬ ∀ t, π t ≠ t),
      ∑ π₂ : Perm (Fin k), ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) = 0 := by
    refine Finset.sum_eq_zero fun π₁ hπ₁ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hπ₁
    exact hdrop1 π₁ hπ₁
  rw [hz1, add_zero]
  refine Finset.sum_congr rfl fun π₁ _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Perm (Fin k) => ∀ t, π t ≠ t)]
  have hz2 : ∑ π₂ ∈ Finset.univ.filter (fun π : Perm (Fin k) => ¬ ∀ t, π t ≠ t),
      ((Perm.sign π₁ : ℤ) : ℝ) * (((Perm.sign π₂ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
            ∏ t : Fin k, Z (r t) (c t)) = 0 := by
    refine Finset.sum_eq_zero fun π₂ hπ₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hπ₂
    exact hdrop2 π₁ π₂ hπ₂
  rw [hz2, add_zero]
  refine Finset.sum_congr rfl fun π₂ _ => by ring

/-! ### 3. Low-degree formulas: `σ_2`, `σ_3`, and `σ_4 ≥ -3/8 + 3/4 * V` -/

lemma sigma_two {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : ZeroMargins Z) :
    sigma 2 Z = (1 / 2 : ℝ) * frobNormSq Z := by
  have h := factorial_mul_sigma_eq_derangements (k := 2) hZ
  have hder : Finset.univ.filter (fun π : Perm (Fin 2) => ∀ t, π t ≠ t) = {Equiv.swap 0 1} := by
    decide
  rw [hder, Finset.sum_singleton, Finset.sum_singleton, Perm.sign_swap (by decide)] at h
  have hconst : ∀ f : Fin 2 → Fin n, (∀ t, f (Equiv.swap 0 1 t) = f t) ↔ f 0 = f 1 := by
    intro f
    constructor
    · intro hf; simpa using hf 1
    · intro h01 t; fin_cases t <;> simp [h01]
  have hsum : (∑ r ∈ Finset.univ.filter (fun r : Fin 2 → Fin n => ∀ t, r (Equiv.swap 0 1 t) = r t),
      ∑ c ∈ Finset.univ.filter (fun c : Fin 2 → Fin n => ∀ t, c (Equiv.swap 0 1 t) = c t),
        ∏ t : Fin 2, Z (r t) (c t)) = frobNormSq Z := by
    unfold frobNormSq
    refine Finset.sum_bij (fun r _ => r 0) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq => by
        have h1 := (hconst r₁).mp (Finset.mem_filter.mp hr₁).2
        have h2 := (hconst r₂).mp (Finset.mem_filter.mp hr₂).2
        funext t; fin_cases t; exact hEq; exact h1.symm.trans (hEq.trans h2))
      (fun i _ => ⟨fun _ => i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      (fun r hr => by
        have hr01 := (hconst r).mp (Finset.mem_filter.mp hr).2
        refine Finset.sum_bij (fun c _ => c 0) (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ hEq => by
            have h1 := (hconst c₁).mp (Finset.mem_filter.mp hc₁).2
            have h2 := (hconst c₂).mp (Finset.mem_filter.mp hc₂).2
            funext t; fin_cases t; exact hEq; exact h1.symm.trans (hEq.trans h2))
          (fun j _ => ⟨fun _ => j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
          (fun c hc => by
            have hc01 := (hconst c).mp (Finset.mem_filter.mp hc).2
            rw [Fin.prod_univ_two, ← hr01, ← hc01, sq]))
  rw [hsum] at h
  norm_num [Nat.factorial] at h
  linarith

lemma sigma_three {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : ZeroMargins Z) :
    sigma 3 Z = (2 / 3 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 3 := by
  have h := factorial_mul_sigma_eq_derangements (k := 3) hZ
  -- The 2 derangements of Fin 3 are the two 3-cycles, both even (sign = 1), and both force f to be constant!
  let c1 : Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c2 : Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hder : Finset.univ.filter (fun π : Perm (Fin 3) => ∀ t, π t ≠ t) = {c1, c2} := by
    decide
  have hne : c1 ≠ c2 := by decide
  have hs1 : Perm.sign c1 = 1 := by decide
  have hs2 : Perm.sign c2 = 1 := by decide
  have hfix_const : ∀ π ∈ ({c1, c2} : Finset (Perm (Fin 3))), ∀ f : Fin 3 → Fin n,
      (∀ t, f (π t) = f t) ↔ (f 1 = f 0 ∧ f 2 = f 0) := by
    intro π hπ f
    rcases Finset.mem_insert.mp hπ with rfl | hπ2
    · have hc10 : c1 0 = 1 := by decide
      have hc11 : c1 1 = 2 := by decide
      have hc12 : c1 2 = 0 := by decide
      constructor
      · intro hf
        have h0 : f 1 = f 0 := by rw [← hc10]; exact hf 0
        have h1 : f 2 = f 1 := by rw [← hc11]; exact hf 1
        exact ⟨h0, h1.trans h0⟩
      · rintro ⟨h1, h2⟩ t
        fin_cases t
        · change f (c1 0) = f 0; rw [hc10, h1]
        · change f (c1 1) = f 1; rw [hc11, h2, h1]
        · change f (c1 2) = f 2; rw [hc12, h2]
    · rw [Finset.mem_singleton.mp hπ2]
      have hc20 : c2 0 = 2 := by decide
      have hc21 : c2 1 = 0 := by decide
      have hc22 : c2 2 = 1 := by decide
      constructor
      · intro hf
        have h0 : f 2 = f 0 := by rw [← hc20]; exact hf 0
        have h1 : f 0 = f 1 := by rw [← hc21]; exact hf 1
        exact ⟨h1.symm, h0⟩
      · rintro ⟨h1, h2⟩ t
        fin_cases t
        · change f (c2 0) = f 0; rw [hc20, h2]
        · change f (c2 1) = f 1; rw [hc21, h1]
        · change f (c2 2) = f 2; rw [hc22, h1, h2]
  have heval : ∀ π₁ ∈ ({c1, c2} : Finset (Perm (Fin 3))), ∀ π₂ ∈ ({c1, c2} : Finset (Perm (Fin 3))),
      (∑ r ∈ Finset.univ.filter (fun r : Fin 3 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 3 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 3, Z (r t) (c t)) = ∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 3 := by
    intro π₁ hπ₁ π₂ hπ₂
    refine Finset.sum_bij (fun r _ => r 0) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq => by
        have h1 := (hfix_const π₁ hπ₁ r₁).mp (Finset.mem_filter.mp hr₁).2
        have h2 := (hfix_const π₁ hπ₁ r₂).mp (Finset.mem_filter.mp hr₂).2
        funext t; fin_cases t
        · exact hEq
        · exact h1.1.trans (hEq.trans h2.1.symm)
        · exact h1.2.trans (hEq.trans h2.2.symm))
      (fun i _ => ⟨fun _ => i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      (fun r hr => by
        have hr' := (hfix_const π₁ hπ₁ r).mp (Finset.mem_filter.mp hr).2
        refine Finset.sum_bij (fun c _ => c 0) (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ hEq => by
            have h1 := (hfix_const π₂ hπ₂ c₁).mp (Finset.mem_filter.mp hc₁).2
            have h2 := (hfix_const π₂ hπ₂ c₂).mp (Finset.mem_filter.mp hc₂).2
            funext t; fin_cases t
            · exact hEq
            · exact h1.1.trans (hEq.trans h2.1.symm)
            · exact h1.2.trans (hEq.trans h2.2.symm))
          (fun j _ => ⟨fun _ => j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
          (fun c hc => by
            have hc' := (hfix_const π₂ hπ₂ c).mp (Finset.mem_filter.mp hc).2
            rw [Fin.prod_univ_three, hr'.1, hr'.2, hc'.1, hc'.2]; ring))
  rw [hder] at h
  rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne,
      heval c1 (by simp) c1 (by simp), heval c1 (by simp) c2 (by simp),
      heval c2 (by simp) c1 (by simp), heval c2 (by simp) c2 (by simp), hs1, hs2] at h
  norm_num [Nat.factorial] at h
  linarith

/-- Exact quartic identity (Eq. 4.4 of McBee / Lavi):
`σ_4(Z) = -3/8 + (3/4) * ∑ Z_{ij}^4 + (1/4) ∑_{i₁≠i₂, j₁≠j₂} (x^2 + xy + y^2) ≥ -3/8 + (3/4) * ∑ Z_{ij}^4`. -/
lemma sigma_four_exact {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    24 * sigma 4 Z =
      36 * (∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 4) -
      18 * ((∑ i : Fin n, (∑ j : Fin n, (Z i j) ^ 2) ^ 2) +
            (∑ j : Fin n, (∑ i : Fin n, (Z i j) ^ 2) ^ 2)) +
      3 + 6 * (∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2) := by
  have h := factorial_mul_sigma_eq_derangements (k := 4) hZ
  -- The 9 derangements of Fin 4 are: 6 four-cycles (sign -1, forcing all 4 coords equal)
  -- and 3 double transpositions (sign +1, pairing {0,1}&{2,3}, {0,2}&{1,3}, {0,3}&{1,2})!
  let D4 := Finset.univ.filter (fun π : Perm (Fin 4) => ∀ t, π t ≠ t)
  let C4 := D4.filter (fun π => Perm.sign π = -1)
  let P4 := D4.filter (fun π => Perm.sign π = 1)
  have hC4_card : C4.card = 6 := by decide
  have hP4_eq : P4 = {Equiv.swap 0 1 * Equiv.swap 2 3,
                      Equiv.swap 0 2 * Equiv.swap 1 3,
                      Equiv.swap 0 3 * Equiv.swap 1 2} := by decide
  have hD4_split : D4 = C4 ∪ P4 := by decide
  have hCP_disj : Disjoint C4 P4 := by decide
  -- For any 4-cycle π ∈ C4, ∀ t, f (π t) = f t ↔ f is constant!
  have hC4_const : ∀ π ∈ C4, ∀ f : Fin 4 → Fin n,
      (∀ t, f (π t) = f t) ↔ (f 1 = f 0 ∧ f 2 = f 0 ∧ f 3 = f 0) := by
    intro π hπ f
    have hlist : π ∈ ({Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
                       Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2,
                       Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3,
                       Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1,
                       Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2,
                       Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1} : Finset (Perm (Fin 4))) := by
      revert π hπ; decide
    have haux : ∀ (a b c : Fin 4), π 0 = a → π a = b → π b = c → π c = 0 →
        ({0, a, b, c} : Finset (Fin 4)) = Finset.univ →
        ((∀ t, f (π t) = f t) ↔ (f 1 = f 0 ∧ f 2 = f 0 ∧ f 3 = f 0)) := by
      intro a b c h0 ha hb hc huniv
      constructor
      · intro hf
        have fa : f a = f 0 := by rw [← h0]; exact hf 0
        have fb : f b = f 0 := by rw [← ha, hf a, fa]
        have fc : f c = f 0 := by rw [← hb, hf b, fb]
        have hall : ∀ x : Fin 4, f x = f 0 := fun x => by
          have hx : x ∈ ({0, a, b, c} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rfl
          · exact fa
          · exact fb
          · exact fc
        exact ⟨hall 1, hall 2, hall 3⟩
      · rintro ⟨h1, h2, h3⟩ t
        have hall : ∀ x : Fin 4, f x = f 0 := fun x => by fin_cases x <;> simp [h1, h2, h3]
        rw [hall (π t), hall t]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · exact haux 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haux 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haux 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haux 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haux 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haux 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Define the 4 invariant sums
  set V := ∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 4
  set Lr := ∑ i : Fin n, (∑ j : Fin n, (Z i j) ^ 2) ^ 2
  set Lc := ∑ j : Fin n, (∑ i : Fin n, (Z i j) ^ 2) ^ 2
  set K := ∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2
  -- Helper: evaluate the inner sum for each pair type!
  -- 1. C4 × C4 → V
  have hCC : ∀ π₁ ∈ C4, ∀ π₂ ∈ C4,
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = V := by
    intro π₁ hπ₁ π₂ hπ₂
    refine Finset.sum_bij (fun r _ => r 0) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq => by
        have h1 := (hC4_const π₁ hπ₁ r₁).mp (Finset.mem_filter.mp hr₁).2
        have h2 := (hC4_const π₁ hπ₁ r₂).mp (Finset.mem_filter.mp hr₂).2
        funext t; fin_cases t
        · exact hEq
        · exact h1.1.trans (hEq.trans h2.1.symm)
        · exact h1.2.1.trans (hEq.trans h2.2.1.symm)
        · exact h1.2.2.trans (hEq.trans h2.2.2.symm))
      (fun i _ => ⟨fun _ => i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      (fun r hr => by
        have hr' := (hC4_const π₁ hπ₁ r).mp (Finset.mem_filter.mp hr).2
        refine Finset.sum_bij (fun c _ => c 0) (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ hEq => by
            have h1 := (hC4_const π₂ hπ₂ c₁).mp (Finset.mem_filter.mp hc₁).2
            have h2 := (hC4_const π₂ hπ₂ c₂).mp (Finset.mem_filter.mp hc₂).2
            funext t; fin_cases t
            · exact hEq
            · exact h1.1.trans (hEq.trans h2.1.symm)
            · exact h1.2.1.trans (hEq.trans h2.2.1.symm)
            · exact h1.2.2.trans (hEq.trans h2.2.2.symm))
          (fun j _ => ⟨fun _ => j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
          (fun c hc => by
            have hc' := (hC4_const π₂ hπ₂ c).mp (Finset.mem_filter.mp hc).2
            rw [Fin.prod_univ_four, hr'.1, hr'.2.1, hr'.2.2, hc'.1, hc'.2.1, hc'.2.2]; ring))
  -- 2. For any pairing π ∈ P4, parameterize fixed functions by pairs (a, b) : Fin n × Fin n!
  let p1 : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let p2 : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let p3 : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hp_fix : ∀ (π : Perm (Fin 4)) (a b c : Fin 4),
      π 0 = a → π a = 0 → π b = c → π c = b →
      ({0, a, b, c} : Finset (Fin 4)) = Finset.univ →
      ∀ f : Fin 4 → Fin n, (∀ t, f (π t) = f t) ↔ (f a = f 0 ∧ f c = f b) := by
    intro π a b c h0 ha hb hc huniv f
    constructor
    · intro hf; exact ⟨by rw [← h0]; exact hf 0, by rw [← hb]; exact hf b⟩
    · rintro ⟨hfa, hfc⟩ t
      have ht : t ∈ ({0, a, b, c} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ t
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · rw [h0, hfa]
      · rw [ha, hfa]
      · rw [hb, hfc]
      · rw [hc, hfc]
  have hp1_fix : ∀ f : Fin 4 → Fin n, (∀ t, f (p1 t) = f t) ↔ (f 1 = f 0 ∧ f 3 = f 2) :=
    hp_fix p1 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp2_fix : ∀ f : Fin 4 → Fin n, (∀ t, f (p2 t) = f t) ↔ (f 2 = f 0 ∧ f 3 = f 1) :=
    hp_fix p2 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp3_fix : ∀ f : Fin 4 → Fin n, (∀ t, f (p3 t) = f t) ↔ (f 3 = f 0 ∧ f 2 = f 1) :=
    hp_fix p3 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Helper: sum over p1/p2/p3 fixed functions equals double sum over Fin n × Fin n
  have hsum_p1 : ∀ (g : Fin n → Fin n → ℝ),
      (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin n => ∀ t, f (p1 t) = f t), g (f 0) (f 2)) =
      ∑ a : Fin n, ∑ b : Fin n, g a b := fun g => by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => (f 0, f 2)) (fun _ _ => Finset.mem_univ _)
      (fun f₁ h1 f₂ h2 hEq => by
        have h1' := (hp1_fix f₁).mp (Finset.mem_filter.mp h1).2
        have h2' := (hp1_fix f₂).mp (Finset.mem_filter.mp h2).2
        funext t; fin_cases t
        · exact congrArg Prod.fst hEq
        · exact h1'.1.trans ((congrArg Prod.fst hEq).trans h2'.1.symm)
        · exact congrArg Prod.snd hEq
        · exact h1'.2.trans ((congrArg Prod.snd hEq).trans h2'.2.symm))
      (fun ⟨a, b⟩ _ => ⟨fun t => if t = 0 ∨ t = 1 then a else b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp1_fix (fun t => if t = 0 ∨ t = 1 then a else b)).mpr ⟨by simp, by simp⟩⟩, by simp⟩)
      (fun _ _ => rfl)
  have hsum_p2 : ∀ (g : Fin n → Fin n → ℝ),
      (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin n => ∀ t, f (p2 t) = f t), g (f 0) (f 1)) =
      ∑ a : Fin n, ∑ b : Fin n, g a b := fun g => by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => (f 0, f 1)) (fun _ _ => Finset.mem_univ _)
      (fun f₁ h1 f₂ h2 hEq => by
        have h1' := (hp2_fix f₁).mp (Finset.mem_filter.mp h1).2
        have h2' := (hp2_fix f₂).mp (Finset.mem_filter.mp h2).2
        funext t; fin_cases t
        · exact congrArg Prod.fst hEq
        · exact congrArg Prod.snd hEq
        · exact h1'.1.trans ((congrArg Prod.fst hEq).trans h2'.1.symm)
        · exact h1'.2.trans ((congrArg Prod.snd hEq).trans h2'.2.symm))
      (fun ⟨a, b⟩ _ => ⟨fun t => if t = 0 ∨ t = 2 then a else b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp2_fix (fun t => if t = 0 ∨ t = 2 then a else b)).mpr ⟨by simp, by simp⟩⟩, by simp⟩)
      (fun _ _ => rfl)
  have hsum_p3 : ∀ (g : Fin n → Fin n → ℝ),
      (∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin n => ∀ t, f (p3 t) = f t), g (f 0) (f 1)) =
      ∑ a : Fin n, ∑ b : Fin n, g a b := fun g => by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => (f 0, f 1)) (fun _ _ => Finset.mem_univ _)
      (fun f₁ h1 f₂ h2 hEq => by
        have h1' := (hp3_fix f₁).mp (Finset.mem_filter.mp h1).2
        have h2' := (hp3_fix f₂).mp (Finset.mem_filter.mp h2).2
        funext t; fin_cases t
        · exact congrArg Prod.fst hEq
        · exact congrArg Prod.snd hEq
        · exact h1'.2.trans ((congrArg Prod.snd hEq).trans h2'.2.symm)
        · exact h1'.1.trans ((congrArg Prod.fst hEq).trans h2'.1.symm))
      (fun ⟨a, b⟩ _ => ⟨fun t => if t = 0 ∨ t = 3 then a else b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp3_fix (fun t => if t = 0 ∨ t = 3 then a else b)).mpr ⟨by simp, by simp⟩⟩, by simp⟩)
      (fun _ _ => rfl)
  -- 3. C4 × P4 → Lr, and P4 × C4 → Lc
  have hCP : ∀ π₁ ∈ C4, ∀ π₂ ∈ P4,
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = Lr := by
    intro π₁ hπ₁ π₂ hπ₂
    refine Finset.sum_bij (fun r _ => r 0) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq => by
        have h1 := (hC4_const π₁ hπ₁ r₁).mp (Finset.mem_filter.mp hr₁).2
        have h2 := (hC4_const π₁ hπ₁ r₂).mp (Finset.mem_filter.mp hr₂).2
        funext t; fin_cases t
        · exact hEq
        · exact h1.1.trans (hEq.trans h2.1.symm)
        · exact h1.2.1.trans (hEq.trans h2.2.1.symm)
        · exact h1.2.2.trans (hEq.trans h2.2.2.symm))
      (fun i _ => ⟨fun _ => i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      (fun r hr => by
        have hr' := (hC4_const π₁ hπ₁ r).mp (Finset.mem_filter.mp hr).2
        rw [hP4_eq] at hπ₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hπ₂
        have hsq : (∑ j : Fin n, (Z (r 0) j) ^ 2) ^ 2 =
            ∑ a : Fin n, ∑ b : Fin n, (Z (r 0) a) ^ 2 * (Z (r 0) b) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        rw [hsq]
        rcases hπ₂ with rfl | rfl | rfl
        · rw [← hsum_p1 (fun a b => (Z (r 0) a) ^ 2 * (Z (r 0) b) ^ 2)]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc' := (hp1_fix c).mp (Finset.mem_filter.mp hc).2
          rw [Fin.prod_univ_four, hr'.1, hr'.2.1, hr'.2.2, hc'.1, hc'.2]; ring
        · rw [← hsum_p2 (fun a b => (Z (r 0) a) ^ 2 * (Z (r 0) b) ^ 2)]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc' := (hp2_fix c).mp (Finset.mem_filter.mp hc).2
          rw [Fin.prod_univ_four, hr'.1, hr'.2.1, hr'.2.2, hc'.1, hc'.2]; ring
        · rw [← hsum_p3 (fun a b => (Z (r 0) a) ^ 2 * (Z (r 0) b) ^ 2)]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc' := (hp3_fix c).mp (Finset.mem_filter.mp hc).2
          rw [Fin.prod_univ_four, hr'.1, hr'.2.1, hr'.2.2, hc'.1, hc'.2]; ring)
  have hPC : ∀ π₁ ∈ P4, ∀ π₂ ∈ C4,
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = Lc := by
    intro π₁ hπ₁ π₂ hπ₂
    rw [Finset.sum_comm]
    refine Finset.sum_bij (fun c _ => c 0) (fun _ _ => Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq => by
        have h1 := (hC4_const π₂ hπ₂ c₁).mp (Finset.mem_filter.mp hc₁).2
        have h2 := (hC4_const π₂ hπ₂ c₂).mp (Finset.mem_filter.mp hc₂).2
        funext t; fin_cases t
        · exact hEq
        · exact h1.1.trans (hEq.trans h2.1.symm)
        · exact h1.2.1.trans (hEq.trans h2.2.1.symm)
        · exact h1.2.2.trans (hEq.trans h2.2.2.symm))
      (fun j _ => ⟨fun _ => j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      (fun c hc => by
        have hc' := (hC4_const π₂ hπ₂ c).mp (Finset.mem_filter.mp hc).2
        rw [hP4_eq] at hπ₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hπ₁
        have hsq : (∑ i : Fin n, (Z i (c 0)) ^ 2) ^ 2 =
            ∑ a : Fin n, ∑ b : Fin n, (Z a (c 0)) ^ 2 * (Z b (c 0)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        rw [hsq]
        rcases hπ₁ with rfl | rfl | rfl
        · rw [← hsum_p1 (fun a b => (Z a (c 0)) ^ 2 * (Z b (c 0)) ^ 2)]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' := (hp1_fix r).mp (Finset.mem_filter.mp hr).2
          rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2.1, hc'.2.2]; ring
        · rw [← hsum_p2 (fun a b => (Z a (c 0)) ^ 2 * (Z b (c 0)) ^ 2)]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' := (hp2_fix r).mp (Finset.mem_filter.mp hr).2
          rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2.1, hc'.2.2]; ring
        · rw [← hsum_p3 (fun a b => (Z a (c 0)) ^ 2 * (Z b (c 0)) ^ 2)]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' := (hp3_fix r).mp (Finset.mem_filter.mp hr).2
          rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2.1, hc'.2.2]; ring)
  -- 4. P4 × P4: equal pairings give (frobNormSq Z)^2 = 1; unequal pairings give K!
  have hPP_eq : ∀ π ∈ P4,
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = 1 := by
    intro π hπ
    have hone : (1 : ℝ) = ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin n, ∑ y : Fin n, (Z a x) ^ 2 * (Z b y) ^ 2 := by
      have hf : frobNormSq Z * frobNormSq Z = 1 := by rw [hnorm, one_mul]
      rw [← hf]; unfold frobNormSq
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [hone]
    rw [hP4_eq] at hπ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
    rcases hπ with rfl | rfl | rfl
    · rw [← hsum_p1 (fun a b => ∑ x : Fin n, ∑ y : Fin n, (Z a x) ^ 2 * (Z b y) ^ 2)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp1_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p1 (fun x y => (Z (r 0) x) ^ 2 * (Z (r 2) y) ^ 2)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp1_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
    · rw [← hsum_p2 (fun a b => ∑ x : Fin n, ∑ y : Fin n, (Z a x) ^ 2 * (Z b y) ^ 2)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp2_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p2 (fun x y => (Z (r 0) x) ^ 2 * (Z (r 1) y) ^ 2)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp2_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
    · rw [← hsum_p3 (fun a b => ∑ x : Fin n, ∑ y : Fin n, (Z a x) ^ 2 * (Z b y) ^ 2)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp3_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p3 (fun x y => (Z (r 0) x) ^ 2 * (Z (r 1) y) ^ 2)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp3_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
  have hK_exp : K = ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin n, ∑ y : Fin n, Z a x * Z b x * Z a y * Z b y := by
    dsimp [K]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hPP_ne : ∀ π₁ ∈ P4, ∀ π₂ ∈ P4, π₁ ≠ π₂ →
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = K := by
    intro π₁ hπ₁ π₂ hπ₂ hne
    rw [hK_exp]
    rw [hP4_eq] at hπ₁ hπ₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ₁ hπ₂
    rcases hπ₁ with rfl | rfl | rfl <;> rcases hπ₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [← hsum_p1 (fun a b => ∑ x : Fin n, ∑ y : Fin n, Z a x * Z b x * Z a y * Z b y)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp1_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p2 (fun x y => Z (r 0) x * Z (r 2) x * Z (r 0) y * Z (r 2) y)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp2_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
    · rw [← hsum_p1 (fun a b => ∑ x : Fin n, ∑ y : Fin n, Z a x * Z b x * Z a y * Z b y)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp1_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p3 (fun x y => Z (r 0) x * Z (r 2) x * Z (r 0) y * Z (r 2) y)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp3_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
    · rw [← hsum_p2 (fun a b => ∑ x : Fin n, ∑ y : Fin n, Z a x * Z b x * Z a y * Z b y)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp2_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p1 (fun x y => Z (r 0) x * Z (r 1) x * Z (r 0) y * Z (r 1) y)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp1_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]
    · exact absurd rfl hne
    · rw [← hsum_p2 (fun a b => ∑ x : Fin n, ∑ y : Fin n, Z a x * Z b x * Z a y * Z b y)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp2_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p3 (fun x y => Z (r 0) x * Z (r 1) x * Z (r 0) y * Z (r 1) y)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp3_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
    · rw [← hsum_p3 (fun a b => ∑ x : Fin n, ∑ y : Fin n, Z a x * Z b x * Z a y * Z b y)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp3_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p1 (fun x y => Z (r 0) x * Z (r 1) x * Z (r 0) y * Z (r 1) y)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp1_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
    · rw [← hsum_p3 (fun a b => ∑ x : Fin n, ∑ y : Fin n, Z a x * Z b x * Z a y * Z b y)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (hp3_fix r).mp (Finset.mem_filter.mp hr).2
      rw [← hsum_p2 (fun x y => Z (r 0) x * Z (r 1) x * Z (r 0) y * Z (r 1) y)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (hp2_fix c).mp (Finset.mem_filter.mp hc).2
      rw [Fin.prod_univ_four, hr'.1, hr'.2, hc'.1, hc'.2]; ring
    · exact absurd rfl hne
  -- Assemble all four blocks of D4 × D4!
  change ((4 : ℕ).factorial : ℝ) * sigma 4 Z = _ at h
  have hf4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf4] at h
  rw [h]
  change ∑ π₁ ∈ D4, ∑ π₂ ∈ D4, _ = _
  rw [hD4_split, Finset.sum_union hCP_disj]
  simp_rw [Finset.sum_union hCP_disj]
  have hP4_card : P4.card = 3 := by decide
  have hsum_CC : ∑ π₁ ∈ C4, ∑ π₂ ∈ C4, ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = 36 * V := by
    have hcongr : ∀ π₁ ∈ C4, ∀ π₂ ∈ C4,
        ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin 4, Z (r t) (c t)) = V := fun π₁ h1 π₂ h2 => by
      rw [hCC π₁ h1 π₂ h2, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]; norm_num
    rw [Finset.sum_congr rfl fun π₁ h1 => Finset.sum_congr rfl fun π₂ h2 => hcongr π₁ h1 π₂ h2]
    simp [hC4_card]; ring
  have hsum_CP : ∑ π₁ ∈ C4, ∑ π₂ ∈ P4, ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = -18 * Lr := by
    have hcongr : ∀ π₁ ∈ C4, ∀ π₂ ∈ P4,
        ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin 4, Z (r t) (c t)) = -Lr := fun π₁ h1 π₂ h2 => by
      rw [hCP π₁ h1 π₂ h2, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]; norm_num
    rw [Finset.sum_congr rfl fun π₁ h1 => Finset.sum_congr rfl fun π₂ h2 => hcongr π₁ h1 π₂ h2]
    simp [hC4_card, hP4_card]; ring
  have hsum_PC : ∑ π₁ ∈ P4, ∑ π₂ ∈ C4, ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = -18 * Lc := by
    have hcongr : ∀ π₁ ∈ P4, ∀ π₂ ∈ C4,
        ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin 4, Z (r t) (c t)) = -Lc := fun π₁ h1 π₂ h2 => by
      rw [hPC π₁ h1 π₂ h2, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]; norm_num
    rw [Finset.sum_congr rfl fun π₁ h1 => Finset.sum_congr rfl fun π₂ h2 => hcongr π₁ h1 π₂ h2]
    simp [hC4_card, hP4_card]; ring
  have hsum_PP : ∑ π₁ ∈ P4, ∑ π₂ ∈ P4, ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
      (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
        ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
          ∏ t : Fin 4, Z (r t) (c t)) = 3 + 6 * K := by
    have hcongr : ∀ π₁ ∈ P4,
        (∑ π₂ ∈ P4, ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin 4, Z (r t) (c t))) = 1 + 2 * K := fun π₁ h1 => by
      rw [← Finset.add_sum_erase _ _ h1]
      have hdiag : ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₁ : ℤ) : ℝ) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₁ t) = c t),
              ∏ t : Fin 4, Z (r t) (c t)) = 1 := by
        rw [hPP_eq π₁ h1, (Finset.mem_filter.mp h1).2]; norm_num
      have hoff : ∑ π₂ ∈ P4.erase π₁, ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
            ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
              ∏ t : Fin 4, Z (r t) (c t)) = 2 * K := by
        have hterm : ∀ π₂ ∈ P4.erase π₁,
            ((Perm.sign π₁ : ℤ) : ℝ) * ((Perm.sign π₂ : ℤ) : ℝ) *
              (∑ r ∈ Finset.univ.filter (fun r : Fin 4 → Fin n => ∀ t, r (π₁ t) = r t),
                ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin n => ∀ t, c (π₂ t) = c t),
                  ∏ t : Fin 4, Z (r t) (c t)) = K := fun π₂ h2 => by
          have h2P := (Finset.mem_erase.mp h2).2
          have hne := (Finset.mem_erase.mp h2).1
          rw [hPP_ne π₁ h1 π₂ h2P hne.symm, (Finset.mem_filter.mp h1).2,
              (Finset.mem_filter.mp h2P).2]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem h1,
            hP4_card]; norm_num
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hP4_card]; norm_num; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_CC, hsum_CP, hsum_PC, hsum_PP]
  ring

lemma sigma_four_lower_bound {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    -(3 / 8 : ℝ) + (3 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 4) ≤ sigma 4 Z := by
  have hex := sigma_four_exact hZ hnorm
  set V := ∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 4
  set Lr := ∑ i : Fin n, (∑ j : Fin n, (Z i j) ^ 2) ^ 2
  set Lc := ∑ j : Fin n, (∑ i : Fin n, (Z i j) ^ 2) ^ 2
  set K := ∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2
  -- Prove: ∑_{i₁≠i₂, j₁≠j₂} ((Z i₁ j₁ * Z i₂ j₂)^2 + Z i₁ j₁ * Z i₂ j₂ * Z i₁ j₂ * Z i₂ j₁ + (Z i₁ j₂ * Z i₂ j₁)^2) ≥ 0
  -- and equals 2*(1 - Lr - Lc + V) + (K - Lr - Lc + V) = 2 - 3*(Lr + Lc) + 3*V + K!
  -- Wait: check constants!
  -- Let S1 = ∑_{i₁≠i₂, j₁≠j₂} (Z i₁ j₁ * Z i₂ j₂)^2 = 1 - Lr - Lc + V!
  -- Let S2 = ∑_{i₁≠i₂, j₁≠j₂} Z i₁ j₁ * Z i₂ j₂ * Z i₁ j₂ * Z i₂ j₁ = K - Lr - Lc + V!
  -- Then 2 * S1 + S2 = ∑_{i₁≠i₂, j₁≠j₂} (x^2 + x*y + y^2) ≥ 0 (since x^2 + xy + y^2 = (x + y/2)^2 + 3/4 y^2 ≥ 0)
  -- AND 6 * (2 * S1 + S2) = 12 - 18 * (Lr + Lc) + 18 * V + 6 * K!
  -- Compare with `24 * sigma 4 Z + 9 - 18 * V = 18 * V - 18 * (Lr + Lc) + 12 + 6 * K = 6 * (2 * S1 + S2) ≥ 0`!!
  let S1 := ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
    (Z i₁ j₁ * Z i₂ j₂) ^ 2
  let S2 := ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
    Z i₁ j₁ * Z i₂ j₂ * (Z i₁ j₂ * Z i₂ j₁)
  have hS1_eq : S1 = 1 - Lr - Lc + V := by
    -- Expand erase using `∑_{x ≠ y} f x = (∑ x, f x) - f y`!
    have hinner : ∀ i₁ i₂ : Fin n,
        (∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, (Z i₁ j₁ * Z i₂ j₂) ^ 2) =
        (∑ j₁ : Fin n, (Z i₁ j₁) ^ 2) * (∑ j₂ : Fin n, (Z i₂ j₂) ^ 2) -
        ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₂ j) ^ 2 := by
      intro i₁ i₂
      have h1 : ∀ j₁ : Fin n,
          (∑ j₂ ∈ Finset.univ.erase j₁, (Z i₁ j₁ * Z i₂ j₂) ^ 2) =
          (Z i₁ j₁) ^ 2 * (∑ j₂ : Fin n, (Z i₂ j₂) ^ 2) - (Z i₁ j₁) ^ 2 * (Z i₂ j₁) ^ 2 := fun j₁ => by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j₁)]
        simp_rw [mul_pow, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp [S1]
    simp_rw [hinner]
    have houter : ∀ i₁ : Fin n,
        (∑ i₂ ∈ Finset.univ.erase i₁,
          ((∑ j₁ : Fin n, (Z i₁ j₁) ^ 2) * (∑ j₂ : Fin n, (Z i₂ j₂) ^ 2) -
            ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₂ j) ^ 2)) =
        ((∑ j₁ : Fin n, (Z i₁ j₁) ^ 2) * frobNormSq Z - (∑ j₁ : Fin n, (Z i₁ j₁) ^ 2) ^ 2) -
        ((∑ j : Fin n, (Z i₁ j) ^ 2 * (∑ i₂ : Fin n, (Z i₂ j) ^ 2)) - ∑ j : Fin n, (Z i₁ j) ^ 4) := by
      intro i₁
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₁), Finset.sum_sub_distrib]
      have hA : ∑ i₂ : Fin n, (∑ j₁ : Fin n, (Z i₁ j₁) ^ 2) * (∑ j₂ : Fin n, (Z i₂ j₂) ^ 2) =
          (∑ j₁ : Fin n, (Z i₁ j₁) ^ 2) * frobNormSq Z := by
        rw [← Finset.mul_sum]; rfl
      have hB : ∑ i₂ : Fin n, ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₂ j) ^ 2 =
          ∑ j : Fin n, (Z i₁ j) ^ 2 * (∑ i₂ : Fin n, (Z i₂ j) ^ 2) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      have hC : ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₁ j) ^ 2 = ∑ j : Fin n, (Z i₁ j) ^ 4 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hA, hB, hC, ← sq]; ring
    simp_rw [houter, hnorm, mul_one, Finset.sum_sub_distrib]
    have hsum1 : ∑ i₁ : Fin n, ∑ j₁ : Fin n, (Z i₁ j₁) ^ 2 = 1 := hnorm
    have hsum2 : ∑ i₁ : Fin n, ∑ j : Fin n, (Z i₁ j) ^ 2 * (∑ i₂ : Fin n, (Z i₂ j) ^ 2) = Lc := by
      rw [Finset.sum_comm]; dsimp [Lc]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, sq]
    rw [hsum1, hsum2]; dsimp [Lr, V]; ring
  have hS2_eq : S2 = K - Lr - Lc + V := by
    have hinner : ∀ i₁ i₂ : Fin n,
        (∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, Z i₁ j₁ * Z i₂ j₂ * (Z i₁ j₂ * Z i₂ j₁)) =
        (∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2 - ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₂ j) ^ 2 := by
      intro i₁ i₂
      have h1 : ∀ j₁ : Fin n,
          (∑ j₂ ∈ Finset.univ.erase j₁, Z i₁ j₁ * Z i₂ j₂ * (Z i₁ j₂ * Z i₂ j₁)) =
          (Z i₁ j₁ * Z i₂ j₁) * (∑ j₂ : Fin n, Z i₁ j₂ * Z i₂ j₂) - (Z i₁ j₁) ^ 2 * (Z i₂ j₁) ^ 2 := fun j₁ => by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j₁), Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j₂ _ => by ring
        · ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
    dsimp [S2]
    simp_rw [hinner]
    have houter : ∀ i₁ : Fin n,
        (∑ i₂ ∈ Finset.univ.erase i₁,
          ((∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2 - ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₂ j) ^ 2)) =
        ((∑ i₂ : Fin n, (∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2) - (∑ j : Fin n, (Z i₁ j) ^ 2) ^ 2) -
        ((∑ j : Fin n, (Z i₁ j) ^ 2 * (∑ i₂ : Fin n, (Z i₂ j) ^ 2)) - ∑ j : Fin n, (Z i₁ j) ^ 4) := by
      intro i₁
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₁), Finset.sum_sub_distrib]
      have hB : ∑ i₂ : Fin n, ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₂ j) ^ 2 =
          ∑ j : Fin n, (Z i₁ j) ^ 2 * (∑ i₂ : Fin n, (Z i₂ j) ^ 2) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      have hC : ∑ j : Fin n, (Z i₁ j) ^ 2 * (Z i₁ j) ^ 2 = ∑ j : Fin n, (Z i₁ j) ^ 4 :=
        Finset.sum_congr rfl fun j _ => by ring
      have hD : ∑ j : Fin n, Z i₁ j * Z i₁ j = ∑ j : Fin n, (Z i₁ j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hB, hC, hD]; ring
    simp_rw [houter, Finset.sum_sub_distrib]
    have hsum2 : ∑ i₁ : Fin n, ∑ j : Fin n, (Z i₁ j) ^ 2 * (∑ i₂ : Fin n, (Z i₂ j) ^ 2) = Lc := by
      rw [Finset.sum_comm]; dsimp [Lc]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, sq]
    rw [hsum2]; dsimp [K, Lr, V]; ring
  -- Also `S1 = ∑ (Z i₁ j₂ * Z i₂ j₁)^2` by swapping j₁ ↔ j₂!
  have hS1_swap : S1 = ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, (Z i₁ j₂ * Z i₂ j₁) ^ 2 := by
    dsimp [S1]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    -- Swap (j₁, j₂) on off-diagonal pairs
    have hrew : ∀ (f : Fin n → Fin n → ℝ),
        (∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, f j₁ j₂) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2), f p.1 p.2 := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j₁)]
      have : (∑ j₂ : Fin n, if j₁ ≠ j₂ then f j₁ j₂ else 0) =
          (∑ j₂ : Fin n, f j₁ j₂) - f j₁ j₁ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        have hz : ∀ j₂ ∈ Finset.univ.erase j₁, (if j₁ ≠ j₂ then f j₁ j₂ else 0) = f j₁ j₂ :=
          fun j₂ hj₂ => if_pos (Finset.mem_erase.mp hj₂).1.symm
        rw [Finset.sum_congr rfl hz]; simp [Finset.sum_erase_eq_sub (Finset.mem_univ j₁)]
      exact this.symm
    rw [hrew, hrew]
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm)
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm, rfl⟩)
      (fun _ _ => rfl)
  have hnonneg : 0 ≤ 2 * S1 + S2 := by
    have hsum_nn : 0 ≤ ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
          ((Z i₁ j₁ * Z i₂ j₂) ^ 2 + Z i₁ j₁ * Z i₂ j₂ * (Z i₁ j₂ * Z i₂ j₁) + (Z i₁ j₂ * Z i₂ j₁) ^ 2) := by
      refine Finset.sum_nonneg fun i₁ _ => Finset.sum_nonneg fun i₂ _ =>
        Finset.sum_nonneg fun j₁ _ => Finset.sum_nonneg fun j₂ _ => ?_
      set x := Z i₁ j₁ * Z i₂ j₂
      set y := Z i₁ j₂ * Z i₂ j₁
      nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    have hsplit : ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
          ((Z i₁ j₁ * Z i₂ j₂) ^ 2 + Z i₁ j₁ * Z i₂ j₂ * (Z i₁ j₂ * Z i₂ j₁) + (Z i₁ j₂ * Z i₂ j₁) ^ 2) =
        2 * S1 + S2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [← hS1_swap]; dsimp [S1, S2]; ring
    linarith
  linarith

/-! ### 4. Bipartite multigraph moments & Lemma 4.1 (`|t_G(Z)| ≤ 1`) -/

/-- Bipartite multigraph moment `t_G(Z) = ∑_{ρ, κ} ∏_{(r,c) ∈ edges} Z_{ρ(r), κ(c)}`. -/
def graphMoment {n R C : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (edges : List (Fin R × Fin C)) : ℝ :=
  ∑ ρ : Fin R → Fin n, ∑ κ : Fin C → Fin n, (edges.map (fun e => Z (ρ e.1) (κ e.2))).prod

/-- Transpose-averaged moment `t̄_G(Z) = (t_G(Z) + t_G(Zᵀ)) / 2`. -/
noncomputable def avgGraphMoment {n R C : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (edges : List (Fin R × Fin C)) : ℝ :=
  (graphMoment Z edges + graphMoment Zᵀ edges) / 2

/-- Elementary 1-vertex AM-GM / Hölder bound: for any `d ≥ 2` columns `cols`,
`∑ i, ∏ c ∈ cols, |Z i c| ≤ ∏ c ∈ cols, √(∑ i, Z i c ^ 2)`. -/
private lemma sum_prod_abs_le_prod_colNorm {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (cols : List (Fin n)) (hd : 2 ≤ cols.length) :
    ∑ i : Fin n, (cols.map (fun j => |Z i j|)).prod ≤
      (cols.map (fun j => Real.sqrt (∑ i : Fin n, (Z i j) ^ 2))).prod := by
  let colN : Fin n → ℝ := fun j => Real.sqrt (∑ i : Fin n, (Z i j) ^ 2)
  have hcolN_nn : ∀ j, 0 ≤ colN j := fun j => Real.sqrt_nonneg _
  by_cases hzero : ∃ j ∈ cols, colN j = 0
  · rcases hzero with ⟨j₀, hj₀, hcol0⟩
    have hsq0 : ∑ i : Fin n, (Z i j₀) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ i : Fin n, (Z i j₀) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have := congrArg (· ^ 2) hcol0
      rwa [Real.sq_sqrt hnn, sq, zero_mul] at this
    have hZ0 : ∀ i : Fin n, Z i j₀ = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (Z a j₀)).mp hsq0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    have hlhs : ∑ i : Fin n, (cols.map (fun j => |Z i j|)).prod = 0 := by
      refine Finset.sum_eq_zero fun i _ => List.prod_eq_zero ?_
      exact List.mem_map.mpr ⟨j₀, hj₀, by simp [hZ0 i]⟩
    have hrhs : (cols.map colN).prod = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨j₀, hj₀, hcol0⟩)
    rw [hlhs, hrhs]
  · push Not at hzero
    have hcolN_pos : ∀ j ∈ cols, 0 < colN j := fun j hj =>
      lt_of_le_of_ne (hcolN_nn j) (Ne.symm (hzero j hj))
    have hprod_pos : 0 < (cols.map colN).prod :=
      List.prod_pos fun x hx => by rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩; exact hcolN_pos j hj
    -- Divide by `(cols.map colN).prod` and apply weighted AM-GM on `Fin cols.length`!
    rw [← div_le_one hprod_pos]
    set d := cols.length
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hterm : ∀ i : Fin n,
        (cols.map (fun j => |Z i j|)).prod / (cols.map colN).prod ≤
          (d : ℝ)⁻¹ * ∑ s : Fin d, (|Z i (cols.get s)| / colN (cols.get s)) ^ 2 := by
      intro i
      -- Rewrite LHS as product over `s : Fin d` of `|Z i (cols.get s)| / colN (cols.get s)`
      have hlist_prod : ∀ (f : Fin n → ℝ), (cols.map f).prod = ∏ s : Fin d, f (cols.get s) := by
        intro f
        rw [← List.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp [d]) (fun k h1 h2 => by simp)
      rw [hlist_prod, hlist_prod, ← Finset.prod_div_distrib]
      have ha_nn : ∀ s : Fin d, 0 ≤ |Z i (cols.get s)| / colN (cols.get s) := fun s =>
        div_nonneg (abs_nonneg _) (hcolN_nn _)
      have ha_le1 : ∀ s : Fin d, |Z i (cols.get s)| / colN (cols.get s) ≤ 1 := fun s => by
        have hpos := hcolN_pos (cols.get s) (List.get_mem cols s)
        rw [div_le_one hpos]
        calc |Z i (cols.get s)| = Real.sqrt ((Z i (cols.get s)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (∑ a : Fin n, (Z a (cols.get s)) ^ 2) :=
              Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => (Z a (cols.get s)) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i))
      -- AM-GM: `∏ s, (a_s ^ d) ^ (1/d) ≤ ∑ s, (1/d) * a_s ^ d`!
      have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin d))
        (fun _ => (d : ℝ)⁻¹)
        (fun s => (|Z i (cols.get s)| / colN (cols.get s)) ^ d)
        (fun _ _ => inv_nonneg.mpr hdR.le)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hdR.ne'])
        (fun s _ => pow_nonneg (ha_nn s) d)
      have hlhs_eq : (∏ s : Fin d, ((|Z i (cols.get s)| / colN (cols.get s)) ^ d) ^ ((d : ℝ)⁻¹)) =
          ∏ s : Fin d, (|Z i (cols.get s)| / colN (cols.get s)) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_nn s), mul_inv_cancel₀ hdR.ne', Real.rpow_one]
      rw [hlhs_eq, ← Finset.mul_sum] at hamgm
      refine hamgm.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (inv_nonneg.mpr hdR.le))
      exact pow_le_pow_of_le_one (ha_nn s) (ha_le1 s) hd
    calc (∑ i : Fin n, (cols.map (fun j => |Z i j|)).prod) / (cols.map colN).prod
        = ∑ i : Fin n, (cols.map (fun j => |Z i j|)).prod / (cols.map colN).prod := Finset.sum_div _ _ _
      _ ≤ ∑ i : Fin n, (d : ℝ)⁻¹ * ∑ s : Fin d, (|Z i (cols.get s)| / colN (cols.get s)) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ)⁻¹ * ∑ s : Fin d, ∑ i : Fin n, (|Z i (cols.get s)| / colN (cols.get s)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (d : ℝ)⁻¹ * ∑ _s : Fin d, (1 : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun s _ => ?_
          have hpos := hcolN_pos (cols.get s) (List.get_mem cols s)
          have hsq : (colN (cols.get s)) ^ 2 = ∑ i : Fin n, (Z i (cols.get s)) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
          have hsum_pos : 0 < ∑ i : Fin n, (Z i (cols.get s)) ^ 2 := by
            rw [← hsq]; positivity
          simp_rw [div_pow, sq_abs, ← Finset.sum_div, hsq, div_self hsum_pos.ne']
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hdR.ne']

/-- Helper: split a list product by a `Fin`-valued key. -/
private lemma list_map_prod_split {m : ℕ} {α : Type} (L : List α) (key : α → Fin m) (val : α → ℝ) :
    (L.map val).prod = ∏ k : Fin m, ((L.filter (fun a => decide (key a = k))).map val).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (key a))]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (key a))]
    have hself : ((a :: L).filter (fun x => decide (key x = key a))).map val =
        val a :: (L.filter (fun x => decide (key x = key a))).map val := by
      simp
    have hother : ∀ k ∈ Finset.univ.erase (key a),
        (((a :: L).filter (fun x => decide (key x = k))).map val).prod =
        ((L.filter (fun x => decide (key x = k))).map val).prod := by
      intro k hk
      have hne : key a ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [hne]
    rw [hself, List.prod_cons, Finset.prod_congr rfl hother]
    ring

/-- **Lemma 4.1 (`abs_graphMoment_le_one`)**:
if every row vertex and every column vertex of `edges` has degree at least 2, and `‖Z‖_F = 1`,
then `|graphMoment Z edges| ≤ 1`. -/
theorem abs_graphMoment_le_one {n R C : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hnorm : frobNormSq Z = 1) (edges : List (Fin R × Fin C))
    (hRdeg : ∀ r : Fin R, 2 ≤ (edges.filter (fun e => decide (e.1 = r))).length)
    (hCdeg : ∀ c : Fin C, 2 ≤ (edges.filter (fun e => decide (e.2 = c))).length) :
    |graphMoment Z edges| ≤ 1 := by
  let colN : Fin n → ℝ := fun j => Real.sqrt (∑ i : Fin n, (Z i j) ^ 2)
  have hcolN_nn : ∀ j, 0 ≤ colN j := fun j => Real.sqrt_nonneg _
  have hcolN_sq_sum : ∑ j : Fin n, (colN j) ^ 2 = 1 := by
    have h1 : ∀ j : Fin n, (colN j) ^ 2 = ∑ i : Fin n, (Z i j) ^ 2 :=
      fun j => Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact hnorm
  have hcolN_le1 : ∀ j : Fin n, colN j ≤ 1 := fun j => by
    have hsq : (colN j) ^ 2 ≤ 1 := by
      rw [← hcolN_sq_sum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (colN k)) (Finset.mem_univ j)
    nlinarith [hcolN_nn j]
  -- Step 1: pull `|·|` inside and swap sums (`κ` outer, `ρ` inner)
  calc |graphMoment Z edges|
      ≤ ∑ ρ : Fin R → Fin n, ∑ κ : Fin C → Fin n, |(edges.map (fun e => Z (ρ e.1) (κ e.2))).prod| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ κ : Fin C → Fin n, ∑ ρ : Fin R → Fin n, (edges.map (fun e => |Z (ρ e.1) (κ e.2)|)).prod := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ρ _ => ?_
        have habs_list : ∀ L : List (Fin R × Fin C),
            |(L.map (fun e => Z (ρ e.1) (κ e.2))).prod| = (L.map (fun e => |Z (ρ e.1) (κ e.2)|)).prod := by
          intro L
          induction L with
          | nil => simp
          | cons e es ih => simp [abs_mul, ih]
        exact habs_list edges
    _ ≤ ∑ κ : Fin C → Fin n, (edges.map (fun e => colN (κ e.2))).prod := by
        refine Finset.sum_le_sum fun κ _ => ?_
        -- Factor the sum over `ρ : Fin R → Fin n` across row vertices `r : Fin R`!
        have hfac : (∑ ρ : Fin R → Fin n, (edges.map (fun e => |Z (ρ e.1) (κ e.2)|)).prod) =
            ∏ r : Fin R, ∑ i : Fin n,
              (((edges.filter (fun e => decide (e.1 = r))).map (fun e => κ e.2)).map (fun j => |Z i j|)).prod := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [list_map_prod_split edges Prod.fst (fun e => |Z (ρ e.1) (κ e.2)|)]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun e he => ?_
          have her : e.1 = r := of_decide_eq_true (List.mem_filter.mp he).2
          simp [her]
        rw [hfac, list_map_prod_split edges Prod.fst (fun e => colN (κ e.2))]
        refine Finset.prod_le_prod (fun r _ => Finset.sum_nonneg fun i _ =>
          List.prod_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact abs_nonneg _) fun r _ => ?_
        have hd : 2 ≤ ((edges.filter (fun e => decide (e.1 = r))).map (fun e => κ e.2)).length := by
          rw [List.length_map]; exact hRdeg r
        have hle := sum_prod_abs_le_prod_colNorm Z
          ((edges.filter (fun e => decide (e.1 = r))).map (fun e => κ e.2)) hd
        simpa [List.map_map, Function.comp_def, colN] using hle
    _ = ∏ c : Fin C, ∑ j : Fin n, (colN j) ^ (edges.filter (fun e => decide (e.2 = c))).length := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [list_map_prod_split edges Prod.snd (fun e => colN (κ e.2))]
        refine Finset.prod_congr rfl fun c _ => ?_
        have hconst : ((edges.filter (fun e => decide (e.2 = c))).map (fun e => colN (κ e.2))) =
            List.replicate (edges.filter (fun e => decide (e.2 = c))).length (colN (κ c)) := by
          refine List.ext_getElem (by simp) fun k h1 h2 => ?_
          have hk : k < (edges.filter (fun e => decide (e.2 = c))).length := by simpa using h1
          have hec : ((edges.filter (fun e => decide (e.2 = c)))[k]'hk).2 = c :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hk)).2
          simp [hec]
        rw [hconst, List.prod_replicate]
    _ ≤ ∏ _c : Fin C, (1 : ℝ) := by
        refine Finset.prod_le_prod (fun c _ => Finset.sum_nonneg fun j _ => pow_nonneg (hcolN_nn j) _) fun c _ => ?_
        rw [← hcolN_sq_sum]
        refine Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one (hcolN_nn j) (hcolN_le1 j) (hCdeg c)
    _ = 1 := by simp

def outerRadiusQ (n : ℕ) : ℚ :=
  match n with
  | 4 => 543 / 1000
  | 5 => 510 / 1000
  | 6 => 480 / 1000
  | 7 => 450 / 1000
  | 8 => 430 / 1000
  | 9 => 410 / 1000
  | 10 => 400 / 1000
  | 11 => 390 / 1000
  | _ => (Nat.sqrt (10800 ^ 2 / (n - 1)) : ℚ) / 10000

noncomputable def outerRadius (n : ℕ) : ℝ :=
  if n ≤ 21 then (outerRadiusQ n : ℝ) else (27 : ℝ) / (25 * Real.sqrt ((n - 1 : ℕ) : ℝ))

noncomputable def innerRadius (n : ℕ) : ℝ :=
  if n ≤ 11 then (outerRadiusQ n : ℝ) else (27 : ℝ) / (25 * Real.sqrt ((n - 1 : ℕ) : ℝ))

/-- Kernel strictness combinators (force GMP evaluation before recursing in call-by-name `decide`). -/
def seqNat {α : Type} (m : ℕ) (k : ℕ → α) : α := if m == 0 then k 0 else k m
def seqInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat m => if m == 0 then k 0 else k (Int.ofNat m)
  | Int.negSucc m => if m == 0 then k (Int.negSucc 0) else k (Int.negSucc m)

lemma seqNat_eq {α : Type} (m : ℕ) (k : ℕ → α) : seqNat m k = k m := by
  unfold seqNat; split_ifs with h <;> simp_all

lemma seqInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : seqInt z k = k z := by
  cases z with
  | ofNat m => unfold seqInt; dsimp only; split_ifs with h <;> simp_all
  | negSucc m => unfold seqInt; dsimp only; split_ifs with h <;> simp_all

/-- Tail-recursive O(n) exact derangement evaluator (avoids call-by-name tuple blowup in `decide`). -/
def derLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, d0, _ => d0
  | rem + 1, r, d0, d1 => seqNat ((r + 1) * (d0 + d1)) fun d2 => derLoop rem (r + 1) d1 d2

def derFast (n : ℕ) : ℕ := derLoop n 0 1 0

lemma derLoop_eq (rem r : ℕ) :
    derLoop rem r (numDerangements r) (numDerangements (r + 1)) = numDerangements (r + rem) := by
  induction rem generalizing r with
  | zero => simp [derLoop]
  | succ rem ih =>
    simp only [derLoop, seqNat_eq]
    rw [← numDerangements_add_two, ih (r + 1)]
    congr 1; omega

lemma derFast_eq (n : ℕ) : derFast n = numDerangements n := by
  simpa [derFast] using derLoop_eq n 0


lemma Acoeff_two_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Acoeff n 2 := by
  unfold Acoeff
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hfac : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2]
    ring
  have hfacR : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by exact_mod_cast hfac
  have h2f : ((n - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 2)
  rw [hfacR, sq]
  have hsimp : (n : ℝ) * (n : ℝ) * ((n - 2).factorial : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ)) =
      (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by field_simp [hn_pos.ne', hm_pos.ne', h2f]
  rw [hsimp, one_le_div hm_pos]
  exact_mod_cast Nat.sub_le n 1


/-! ### 1. Elementary tensor calculus on `(Fin k → Fin n) → ℝ` -/

def tInner {n : ℕ} (k : ℕ) (u v : (Fin k → Fin n) → ℝ) : ℝ :=
  ∑ α : Fin k → Fin n, u α * v α

def tNormSq {n : ℕ} (k : ℕ) (u : (Fin k → Fin n) → ℝ) : ℝ :=
  tInner k u u

def tApply {n : ℕ} (k : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin k → Fin n) → ℝ) : (Fin k → Fin n) → ℝ :=
  fun α => ∑ β : Fin k → Fin n, (∏ t : Fin k, M t (α t) (β t)) * v β

def singleSlot {n : ℕ} {k : ℕ} (t₀ : Fin k) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin k → Matrix (Fin n) (Fin n) ℝ :=
  fun t => if t = t₀ then A else 1

def OpBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x : Fin n → ℝ, ∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2 ≤ L ^ 2 * ∑ j : Fin n, (x j) ^ 2

lemma tNormSq_nonneg {n : ℕ} (k : ℕ) (u : (Fin k → Fin n) → ℝ) : 0 ≤ tNormSq k u :=
  Finset.sum_nonneg fun α _ => mul_self_nonneg (u α)

lemma frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma abs_tInner_le {n : ℕ} (k : ℕ) (u v : (Fin k → Fin n) → ℝ) :
    |tInner k u v| ≤ Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu : 0 ≤ tNormSq k u := tNormSq_nonneg k u
  have hv : 0 ≤ tNormSq k v := tNormSq_nonneg k v
  have hsq : (tInner k u v) ^ 2 ≤ (Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    unfold tNormSq tInner
    simp only [← sq]
    exact hCS
  have hrhs : 0 ≤ Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((tInner k u v) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (tNormSq k u) * Real.sqrt (tNormSq k v) := Real.sqrt_sq hrhs

lemma tApply_one {n : ℕ} (k : ℕ) (v : (Fin k → Fin n) → ℝ) :
    tApply k (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) v = v := by
  funext α
  unfold tApply
  have hterm : ∀ β : Fin k → Fin n,
      (∏ t : Fin k, (1 : Matrix (Fin n) (Fin n) ℝ) (α t) (β t)) * v β =
        if β = α then v α else 0 := fun β => by
    by_cases h : β = α
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ t : Fin k, α t ≠ β t := by
        by_contra hall; push Not at hall; exact h (funext fun t => (hall t).symm)
      rcases hex with ⟨t₀, ht₀⟩
      have hp0 : ∏ t : Fin k, (1 : Matrix (Fin n) (Fin n) ℝ) (α t) (β t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])
      rw [hp0, zero_mul]
  rw [Finset.sum_congr rfl (fun β _ => hterm β), Finset.sum_ite_eq']
  simp

lemma tApply_mul {n : ℕ} (k : ℕ) (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin k → Fin n) → ℝ) :
    tApply k (fun t => A t * B t) v = tApply k A (tApply k B v) := by
  funext α
  unfold tApply
  have hprod : ∀ γ : Fin k → Fin n,
      (∏ t : Fin k, (A t * B t) (α t) (γ t)) =
      ∑ β : Fin k → Fin n, (∏ t : Fin k, A t (α t) (β t)) * (∏ t : Fin k, B t (β t) (γ t)) := fun γ => by
    have h1 : (∏ t : Fin k, (A t * B t) (α t) (γ t)) =
        ∏ t : Fin k, ∑ j : Fin n, A t (α t) j * B t j (γ t) :=
      Finset.prod_congr rfl fun t _ => by simp [Matrix.mul_apply]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => by ring

lemma tInner_tApply {n : ℕ} (k : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (u v : (Fin k → Fin n) → ℝ) :
    tInner k u (tApply k M v) = tInner k (tApply k (fun t => (M t)ᵀ) u) v := by
  unfold tInner tApply
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  have ht : ∀ t : Fin k, (M t)ᵀ (β t) (α t) = M t (α t) (β t) := fun _ => rfl
  simp_rw [ht]; ring

lemma tApply_singleSlot {n : ℕ} {k : ℕ} (t₀ : Fin k) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin k → Fin n) → ℝ) (α : Fin k → Fin n) :
    tApply k (singleSlot t₀ A) v α = ∑ j : Fin n, A (α t₀) j * v (Function.update α t₀ j) := by
  unfold tApply
  let S := Finset.univ.filter (fun β : Fin k → Fin n => ∀ t ≠ t₀, β t = α t)
  have hdrop : ∑ β : Fin k → Fin n, (∏ t : Fin k, singleSlot t₀ A t (α t) (β t)) * v β =
      ∑ β ∈ S, (∏ t : Fin k, singleSlot t₀ A t (α t) (β t)) * v β := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun β _ hβ => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hβ
    rcases hβ with ⟨t₁, ht₁, hne⟩
    have hp0 : ∏ t : Fin k, singleSlot t₀ A t (α t) (β t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₁) (by
        simp [singleSlot, ht₁, Ne.symm hne])
    rw [hp0, zero_mul]
  rw [hdrop]
  refine Finset.sum_bij (fun β _ => β t₀) (fun _ _ => Finset.mem_univ _)
    (fun β₁ h1 β₂ h2 hEq => by
      funext t
      by_cases ht : t = t₀
      · subst ht; exact hEq
      · exact ((Finset.mem_filter.mp h1).2 t ht).trans ((Finset.mem_filter.mp h2).2 t ht).symm)
    (fun j _ => ⟨Function.update α t₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => Function.update_of_ne ht _ _⟩,
      Function.update_self t₀ j α⟩)
    (fun β hβ => by
      have hupd : Function.update α t₀ (β t₀) = β := by
        funext t
        by_cases ht : t = t₀
        · subst ht; simp
        · rw [Function.update_of_ne ht]; exact ((Finset.mem_filter.mp hβ).2 t ht).symm
      rw [hupd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
      have hrest : ∏ t ∈ Finset.univ.erase t₀, singleSlot t₀ A t (α t) (β t) = 1 :=
        Finset.prod_eq_one fun t ht => by
          have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
          simp [singleSlot, hne, Matrix.one_apply, (Finset.mem_filter.mp hβ).2 t hne]
      rw [hrest, mul_one]; simp [singleSlot])

lemma tNormSq_singleSlot_le {n : ℕ} {k : ℕ} (t₀ : Fin k) {A : Matrix (Fin n) (Fin n) ℝ}
    {L : ℝ} (hL : OpBound A L) (v : (Fin k → Fin n) → ℝ) :
    tNormSq k (tApply k (singleSlot t₀ A) v) ≤ L ^ 2 * tNormSq k v := by
  let R := {t : Fin k // t ≠ t₀}
  let e : (Fin k → Fin n) ≃ Fin n × (R → Fin n) :=
    { toFun := fun α => (α t₀, fun t => α t.1)
      invFun := fun p t => if h : t = t₀ then p.1 else p.2 ⟨t, h⟩
      left_inv := fun α => funext fun t => by by_cases h : t = t₀ <;> simp [h]
      right_inv := fun ⟨i, γ⟩ => Prod.ext (by simp) (funext fun ⟨t, ht⟩ => by simp [ht]) }
  have hsum_split : ∀ f : (Fin k → Fin n) → ℝ,
      ∑ α : Fin k → Fin n, f α = ∑ γ : R → Fin n, ∑ i : Fin n, f (e.symm (i, γ)) := fun f => by
    rw [Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun α => by simp),
        Fintype.sum_prod_type_right]
  unfold tNormSq tInner
  simp_rw [← sq]
  rw [hsum_split, hsum_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  have hlhs : ∀ i : Fin n, tApply k (singleSlot t₀ A) v (e.symm (i, γ)) =
      ∑ j : Fin n, A i j * v (e.symm (j, γ)) := fun i => by
    rw [tApply_singleSlot]
    have h0 : e.symm (i, γ) t₀ = i := by simp [e]
    rw [h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hupd : Function.update (e.symm (i, γ)) t₀ j = e.symm (j, γ) := by
      funext t; by_cases h : t = t₀ <;> simp [e, h]
    rw [hupd]
  simp_rw [hlhs]
  exact hL.2 (fun j => v (e.symm (j, γ)))

lemma tNormSq_tApply_le {n : ℕ} (k : ℕ) {M : Fin k → Matrix (Fin n) (Fin n) ℝ}
    {L : Fin k → ℝ} (hL : ∀ t : Fin k, OpBound (M t) (L t)) (v : (Fin k → Fin n) → ℝ) :
    tNormSq k (tApply k M v) ≤ (∏ t : Fin k, (L t) ^ 2) * tNormSq k v := by
  have hind : ∀ s : Finset (Fin k),
      tNormSq k (tApply k (fun t => if t ∈ s then M t else 1) v) ≤
        (∏ t ∈ s, (L t) ^ 2) * tNormSq k v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tApply_one]
    | @insert a s ha ih =>
      have hfac : (fun t => if t ∈ insert a s then M t else (1 : Matrix (Fin n) (Fin n) ℝ)) =
          fun t => singleSlot a (M a) t * (if t ∈ s then M t else 1) := by
        funext t
        by_cases hta : t = a
        · subst hta; simp [singleSlot, ha]
        · simp [singleSlot, hta]
      rw [hfac, tApply_mul, Finset.prod_insert ha, mul_assoc]
      calc tNormSq k (tApply k (singleSlot a (M a)) (tApply k (fun t => if t ∈ s then M t else 1) v))
          ≤ (L a) ^ 2 * tNormSq k (tApply k (fun t => if t ∈ s then M t else 1) v) :=
            tNormSq_singleSlot_le a (hL a) _
        _ ≤ (L a) ^ 2 * ((∏ t ∈ s, (L t) ^ 2) * tNormSq k v) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
  simpa using hind Finset.univ

lemma opBound_one {n : ℕ} : OpBound (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
  refine ⟨by norm_num, fun x => ?_⟩
  simp [Matrix.one_apply]

lemma opBound_of_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    OpBound A (Real.sqrt (frobNormSq A)) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rw [Real.sq_sqrt (frobNormSq_nonneg A)]
  calc ∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (x j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
    _ = frobNormSq A * ∑ j : Fin n, (x j) ^ 2 := by rw [← Finset.sum_mul]; rfl

private lemma Xstar_00 {n : ℕ} {i j : Fin n} (hi : i.val = 0) (hj : j.val = 0) :
    Xstar n i j = tStar n := by unfold Xstar; simp [hi, hj]

private lemma Xstar_0j {n : ℕ} {i j : Fin n} (hi : i.val = 0) (hj : j.val ≠ 0) :
    Xstar n i j = aStar n := by unfold Xstar; simp [hi, hj]

private lemma Xstar_i0 {n : ℕ} {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val = 0) :
    Xstar n i j = aStar n := by unfold Xstar; simp [hi, hj]

private lemma Xstar_ii {n : ℕ} {i : Fin n} (hi : i.val ≠ 0) :
    Xstar n i i = 0 := by unfold Xstar; simp [hi]

private lemma Xstar_ij {n : ℕ} {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j) :
    Xstar n i j = bStar n := by unfold Xstar; simp [hi, hj, hij]

/-! ### 2. `B₀ = Xstar n - uniformMat n` satisfies `OpBound B₀ (bStar n)` -/

noncomputable def B0Mat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Xstar n - uniformMat n

lemma zeroMargins_B0Mat {n : ℕ} (hn : 4 ≤ n) : ZeroMargins (B0Mat n) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hP : DoublyStochastic (uniformMat n) :=
    ⟨fun _ _ => by dsimp [uniformMat]; positivity,
     fun _ => by dsimp [uniformMat]; simp [mul_inv_cancel₀ hnR],
     fun _ => by dsimp [uniformMat]; simp [mul_inv_cancel₀ hnR]⟩
  exact zeroMargins_sub (doublyStochastic_of_inFace (inFace_Xstar hn)) hP

lemma opBound_B0Mat {n : ℕ} (hn : 4 ≤ n) : OpBound (B0Mat n) (bStar n) := by
  have hb_pos : 0 < bStar n := by
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
    have := pos_Xstar hn ⟨1, by omega⟩ ⟨2, by omega⟩ (Or.inl h12)
    rwa [Xstar_ij (by simp) (by simp) h12] at this
  refine ⟨hb_pos.le, fun x => ?_⟩
  have hzm := zeroMargins_B0Mat hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  -- Project `x` to centered `y`: `y i = x i - (∑ x) / n`!
  let μ : ℝ := (∑ j : Fin n, x j) / (n : ℝ)
  let y : Fin n → ℝ := fun i => x i - μ
  have hy_sum : ∑ i : Fin n, y i = 0 := by
    dsimp [y, μ]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hy_norm : ∑ i : Fin n, (y i) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 := by
    have hdiff : ∑ i : Fin n, (x i) ^ 2 - ∑ i : Fin n, (y i) ^ 2 = (n : ℝ) * μ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin n, (x i) ^ 2 - (y i) ^ 2 = 2 * μ * x i - μ ^ 2 := fun i => by dsimp [y]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
               Fintype.card_fin, nsmul_eq_mul]
      have hsx : ∑ i : Fin n, x i = (n : ℝ) * μ := by dsimp [μ]; field_simp [hn_pos.ne']
      rw [hsx]; ring
    nlinarith [mul_nonneg hn_pos.le (sq_nonneg μ)]
  have hBy_eq : ∀ i : Fin n, ∑ j : Fin n, B0Mat n i j * x j = ∑ j : Fin n, B0Mat n i j * y j := fun i => by
    have hsub : ∑ j : Fin n, B0Mat n i j * y j =
        ∑ j : Fin n, B0Mat n i j * x j - μ * ∑ j : Fin n, B0Mat n i j := by
      dsimp [y]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]
    rw [hsub, hzm.1 i, mul_zero, sub_zero]
  simp_rw [hBy_eq]
  -- Evaluate `B0Mat n * y` using `y_0` and zero-sum tail `z i = y i + y 0 / m` for `i ≠ 0`!
  let z0 : Fin n := ⟨0, by omega⟩
  have hrow0 : tStar n + (m : ℝ) * aStar n = 1 := by
    have h := (inFace_Xstar hn).2.1 z0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h
    have h0 : Xstar n z0 z0 = tStar n := by simp [Xstar, z0]
    have hr : ∑ j ∈ Finset.univ.erase z0, Xstar n z0 j = (m : ℝ) * aStar n := by
      have ht : ∀ j ∈ Finset.univ.erase z0, Xstar n z0 j = aStar n := fun j hj => by
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        simp [Xstar, z0, hj0]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hrow1 : aStar n + ((m : ℝ) - 1) * bStar n = 1 := by
    let z1 : Fin n := ⟨1, by omega⟩
    have h := (inFace_Xstar hn).2.1 z1
    have h10 : z1 ≠ z0 := by intro hEq; have := congrArg Fin.val hEq; simp [z1, z0] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ z1⟩)] at h
    have h0 : Xstar n z1 z0 = aStar n := Xstar_i0 (by simp [z1]) (by simp [z0])
    have h1 : Xstar n z1 z1 = 0 := Xstar_ii (by simp [z1])
    have hr : ∑ j ∈ (Finset.univ.erase z0).erase z1, Xstar n z1 j = ((m : ℝ) - 1) * bStar n := by
      have ht : ∀ j ∈ (Finset.univ.erase z0).erase z1, Xstar n z1 j = bStar n := fun j hj => by
        have hj1 : j ≠ z1 := (Finset.mem_erase.mp hj).1
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
        exact Xstar_ij (by simp [z1]) hj0 hj1.symm
      rw [Finset.sum_congr rfl ht, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((n - 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : n - 1 - 1 + 1 = m := by dsimp [m]; omega
        have : ((n - 1 - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast]
    linarith
  have htail_sum : ∑ j ∈ Finset.univ.erase z0, y j = -y z0 := by
    have h := hy_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
  have hBy0 : ∑ j : Fin n, B0Mat n z0 j * y j = (tStar n - aStar n) * y z0 := by
    have h1 : ∑ j : Fin n, B0Mat n z0 j * y j = ∑ j : Fin n, Xstar n z0 j * y j := by
      have hU : ∑ j : Fin n, uniformMat n z0 j * y j = 0 := by
        dsimp [uniformMat]; rw [← Finset.mul_sum, hy_sum, mul_zero]
      change ∑ j : Fin n, (Xstar n z0 j - uniformMat n z0 j) * y j = _
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hU, sub_zero]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have h0 : Xstar n z0 z0 = tStar n := Xstar_00 (by simp [z0]) (by simp [z0])
    have hr : ∑ j ∈ Finset.univ.erase z0, Xstar n z0 j * y j = aStar n * ∑ j ∈ Finset.univ.erase z0, y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      rw [Xstar_0j (by simp [z0]) hj0]
    rw [h0, hr, htail_sum]; ring
  let z : Fin n → ℝ := fun i => y i + y z0 / (m : ℝ)
  have hz_sum : ∑ i ∈ Finset.univ.erase z0, z i = 0 := by
    dsimp [z]
    rw [Finset.sum_add_distrib, htail_sum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']; ring
  have hByi : ∀ i ∈ Finset.univ.erase z0,
      ∑ j : Fin n, B0Mat n i j * y j = (tStar n - aStar n) * (-y z0 / (m : ℝ)) - bStar n * z i := by
    intro i hi
    have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
    have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
    have h1 : ∑ j : Fin n, B0Mat n i j * y j = ∑ j : Fin n, Xstar n i j * y j := by
      have hU : ∑ j : Fin n, uniformMat n i j * y j = 0 := by
        dsimp [uniformMat]; rw [← Finset.mul_sum, hy_sum, mul_zero]
      change ∑ j : Fin n, (Xstar n i j - uniformMat n i j) * y j = _
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hU, sub_zero]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
    have h0 : Xstar n i z0 = aStar n := Xstar_i0 hi0v (by simp [z0])
    have hii : Xstar n i i = 0 := Xstar_ii hi0v
    have hr : ∑ j ∈ (Finset.univ.erase z0).erase i, Xstar n i j * y j =
        bStar n * ∑ j ∈ (Finset.univ.erase z0).erase i, y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
      rw [Xstar_ij hi0v hj0 hji.symm]
    have hrem : ∑ j ∈ (Finset.univ.erase z0).erase i, y j = -y z0 - y i := by
      have h := htail_sum
      rw [← Finset.add_sum_erase _ _ hi] at h; linarith
    rw [h0, hii, zero_mul, zero_add, hr, hrem]
    dsimp [z]
    have hrel : aStar n - bStar n + bStar n / (m : ℝ) = -(tStar n - aStar n) / (m : ℝ) := by
      field_simp [hm_pos.ne']; linarith [hrow0, hrow1]
    have hlin : aStar n * y z0 + bStar n * (-y z0 - y i) =
        (aStar n - bStar n + bStar n / (m : ℝ)) * y z0 - bStar n * (y i + y z0 / (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    rw [hlin, hrel]; ring
  -- Orthogonal norm decomposition:
  have hnorm_y : ∑ i : Fin n, (y i) ^ 2 =
      (y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2 + ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have h1 : ∀ i ∈ Finset.univ.erase z0, (y i) ^ 2 = (z i) ^ 2 - 2 * (y z0 / (m : ℝ)) * z i + (y z0 / (m : ℝ)) ^ 2 :=
      fun i _ => by dsimp [z]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hz_sum, mul_zero, sub_zero, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnorm_By : ∑ i : Fin n, (∑ j : Fin n, B0Mat n i j * y j) ^ 2 =
      (tStar n - aStar n) ^ 2 * ((y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2) +
      (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hBy0]
    have h1 : ∀ i ∈ Finset.univ.erase z0,
        (∑ j : Fin n, B0Mat n i j * y j) ^ 2 =
          (tStar n - aStar n) ^ 2 * (y z0 / (m : ℝ)) ^ 2 +
          2 * (tStar n - aStar n) * (y z0 / (m : ℝ)) * bStar n * z i +
          (bStar n) ^ 2 * (z i) ^ 2 := fun i hi => by rw [hByi i hi]; ring
    have hs1 : ∑ i ∈ Finset.univ.erase z0, 2 * (tStar n - aStar n) * (y z0 / (m : ℝ)) * bStar n * z i = 0 := by
      rw [← Finset.mul_sum, hz_sum, mul_zero]
    have hs2 : ∑ i ∈ Finset.univ.erase z0, (bStar n) ^ 2 * (z i) ^ 2 =
        (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hs1, add_zero, hs2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have ht_pos : 0 < tStar n := by
    have := pos_Xstar hn z0 z0 (Or.inr rfl); simpa [Xstar, z0] using this
  have hta : tStar n ≤ aStar n := tStar_le_aStar hn
  have hab : aStar n ≤ bStar n := aStar_le_bStar hn
  have hsq_le : (tStar n - aStar n) ^ 2 ≤ (bStar n) ^ 2 := by nlinarith
  have hcoef_nn : 0 ≤ (y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2 := by positivity
  rw [hnorm_By]
  calc (tStar n - aStar n) ^ 2 * ((y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2) +
        (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2
      ≤ (bStar n) ^ 2 * ((y z0) ^ 2 + (m : ℝ) * (y z0 / (m : ℝ)) ^ 2) +
        (bStar n) ^ 2 * ∑ i ∈ Finset.univ.erase z0, (z i) ^ 2 := by
        gcongr
    _ = (bStar n) ^ 2 * ∑ i : Fin n, (y i) ^ 2 := by rw [hnorm_y]; ring
    _ ≤ (bStar n) ^ 2 * ∑ i : Fin n, (x i) ^ 2 := mul_le_mul_of_nonneg_left hy_norm (sq_nonneg _)

/-! ### 3. Projected tensor `w_k`, 1-slot trace identity, and slot bound (Eq. 6.2) -/

noncomputable def Qmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - uniformMat n

lemma Qmat_transpose (n : ℕ) : (Qmat n)ᵀ = Qmat n := by
  ext i j; simp [Qmat, uniformMat, Matrix.one_apply, eq_comm]

lemma zeroMargins_Qmat {n : ℕ} (hn : 0 < n) : ZeroMargins (Qmat n) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro i; simp [Qmat, uniformMat, Finset.sum_sub_distrib, Matrix.one_apply, mul_inv_cancel₀ hnR]
  · intro j; simp [Qmat, uniformMat, Finset.sum_sub_distrib, Matrix.one_apply, mul_inv_cancel₀ hnR]

lemma Qmat_mul_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Qmat n * Y = Y := by
  ext i j
  rw [Qmat, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, Matrix.mul_apply, uniformMat]
  rw [← Finset.mul_sum, hY.2 j, mul_zero, sub_zero]

lemma mul_Qmat_of_zeroMargins {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Y * Qmat n = Y := by
  ext i j
  rw [Qmat, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, uniformMat]
  rw [← Finset.sum_mul, hY.1 i, zero_mul, sub_zero]

lemma Qmat_mul_Qmat {n : ℕ} (hn : 0 < n) : Qmat n * Qmat n = Qmat n :=
  Qmat_mul_of_zeroMargins (zeroMargins_Qmat hn)

noncomputable def vSum (n k : ℕ) : (Fin k → Fin n) → ℝ :=
  fun α => if Function.Injective α then Real.sqrt (Acoeff n k / (k.factorial : ℝ)) else 0

noncomputable def wVec (n k : ℕ) : (Fin k → Fin n) → ℝ :=
  tApply k (fun _ => Qmat n) (vSum n k)

noncomputable def ckVal (n k : ℕ) : ℝ :=
  tNormSq k (wVec n k)

lemma ckVal_nonneg (n k : ℕ) : 0 ≤ ckVal n k := tNormSq_nonneg k _

lemma Hterm_eq_tInner_wVec {n k : ℕ} (hn : 0 < n) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : ZeroMargins Y) :
    Hterm k Y = tInner k (wVec n k) (tApply k (fun _ => Y) (wVec n k)) := by
  unfold wVec
  rw [← tApply_mul,
      show (fun _ : Fin k => Y * Qmat n) = fun _ => Y from funext fun _ => mul_Qmat_of_zeroMargins hY,
      show (fun _ : Fin k => Qmat n) = fun _ => (Qmat n)ᵀ from funext fun _ => (Qmat_transpose n).symm,
      ← tInner_tApply, ← tApply_mul,
      show (fun _ : Fin k => Qmat n * Y) = fun _ => Y from funext fun _ => Qmat_mul_of_zeroMargins hY]
  unfold Hterm sigma tInner tApply vSum
  have hA : 0 ≤ Acoeff n k / (k.factorial : ℝ) := div_nonneg (Acoeff_pos hn).le (Nat.cast_nonneg _)
  have hsq : Real.sqrt (Acoeff n k / (k.factorial : ℝ)) * Real.sqrt (Acoeff n k / (k.factorial : ℝ)) =
      Acoeff n k / (k.factorial : ℝ) := Real.mul_self_sqrt hA
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hα : Function.Injective α
  · simp only [hα, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : Function.Injective β
    · simp only [hβ, ↓reduceIte]
      have : Real.sqrt (Acoeff n k / (k.factorial : ℝ)) *
          ((∏ t : Fin k, Y (α t) (β t)) * Real.sqrt (Acoeff n k / (k.factorial : ℝ))) =
          (Real.sqrt (Acoeff n k / (k.factorial : ℝ)) * Real.sqrt (Acoeff n k / (k.factorial : ℝ))) *
          (∏ t : Fin k, Y (α t) (β t)) := by ring
      rw [this, hsq]; ring
    · simp [hβ]
  · simp [hα]

lemma ckVal_eq_Hterm_Qmat {n k : ℕ} (hn : 0 < n) : ckVal n k = Hterm k (Qmat n) := by
  unfold ckVal tNormSq
  rw [Hterm_eq_tInner_wVec hn (zeroMargins_Qmat hn)]
  unfold wVec
  rw [← tApply_mul]
  have hQ : (fun _ : Fin k => Qmat n * Qmat n) = (fun _ : Fin k => Qmat n) := by
    funext _; exact Qmat_mul_Qmat hn
  rw [hQ]

lemma wVec_perm_inv {n k : ℕ} (π : Perm (Fin n)) (α : Fin k → Fin n) :
    wVec n k (π ∘ α) = wVec n k α := by
  unfold wVec tApply
  refine Finset.sum_bij (fun β _ => π.symm ∘ β) (fun _ _ => Finset.mem_univ _)
    (fun β₁ _ β₂ _ h => funext fun t => π.symm.injective (congrFun h t))
    (fun β _ => ⟨π ∘ β, Finset.mem_univ _, funext fun t => by simp⟩)
    (fun β _ => ?_)
  have hv : vSum n k β = vSum n k (π.symm ∘ β) := by
    unfold vSum
    have hiff : Function.Injective β ↔ Function.Injective (π.symm ∘ β) :=
      ⟨fun h => π.symm.injective.comp h, fun h x y hxy => h (by simp [hxy])⟩
    by_cases hβ : Function.Injective β
    · simp only [hβ, hiff.mp hβ, ↓reduceIte]
    · simp only [hβ, mt hiff.mpr hβ, ↓reduceIte]
  have hp : ∀ t : Fin k, Qmat n (π (α t)) (β t) = Qmat n (α t) (π.symm (β t)) := fun t => by
    simp only [Qmat, Matrix.sub_apply, Matrix.one_apply, uniformMat]
    have hiff : π (α t) = β t ↔ α t = π.symm (β t) := by
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [h, Equiv.apply_symm_apply]
    simp [hiff]
  simp_rw [Function.comp_apply, hp, hv]

lemma wVec_sum_slot_zero {n k : ℕ} (hn : 0 < n) (t₀ : Fin k) (α : Fin k → Fin n) :
    ∑ i : Fin n, wVec n k (Function.update α t₀ i) = 0 := by
  unfold wVec tApply
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [← Finset.sum_mul]
  have hzm := (zeroMargins_Qmat hn).2 (β t₀)
  have hprod : ∀ i : Fin n,
      ∏ t : Fin k, Qmat n (Function.update α t₀ i t) (β t) =
      Qmat n i (β t₀) * ∏ t ∈ Finset.univ.erase t₀, Qmat n (α t) (β t) := fun i => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  simp_rw [hprod, ← Finset.sum_mul, hzm, zero_mul]

/-- **1-slot trace identity (Section 6)**:
for `2 ≤ n` and any `ZeroMargins A`, `‖(A at slot t₀) w_k‖² = (c_k / (n - 1)) * ‖A‖_F²`. -/
lemma tNormSq_singleSlot_wVec {n k : ℕ} (hn : 2 ≤ n) (t₀ : Fin k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ZeroMargins A) :
    tNormSq k (tApply k (singleSlot t₀ A) (wVec n k)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * frobNormSq A := by
  let R := {t : Fin k // t ≠ t₀}
  let e : (Fin k → Fin n) ≃ Fin n × (R → Fin n) :=
    { toFun := fun α => (α t₀, fun t => α t.1)
      invFun := fun p t => if h : t = t₀ then p.1 else p.2 ⟨t, h⟩
      left_inv := fun α => funext fun t => by by_cases h : t = t₀ <;> simp [h]
      right_inv := fun ⟨i, γ⟩ => Prod.ext (by simp) (funext fun ⟨t, ht⟩ => by simp [ht]) }
  let G : Matrix (Fin n) (Fin n) ℝ := fun j r =>
    ∑ γ : R → Fin n, wVec n k (e.symm (j, γ)) * wVec n k (e.symm (r, γ))
  have hG_perm : ∀ (π : Perm (Fin n)) (j r : Fin n), G (π j) (π r) = G j r := fun π j r => by
    dsimp [G]
    refine Finset.sum_bij (fun γ _ => fun t => π.symm (γ t)) (fun _ _ => Finset.mem_univ _)
      (fun γ₁ _ γ₂ _ h => funext fun t => π.symm.injective (congrFun h t))
      (fun γ _ => ⟨fun t => π (γ t), Finset.mem_univ _, funext fun t => by simp⟩)
      (fun γ _ => ?_)
    have h1 : ∀ a : Fin n, e.symm (π a, γ) = π ∘ e.symm (a, fun t => π.symm (γ t)) := fun a => by
      funext t; by_cases h : t = t₀ <;> simp [e, h]
    rw [h1 j, h1 r, wVec_perm_inv, wVec_perm_inv]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  have hG_diag : ∀ j : Fin n, G j j = G z0 z0 := fun j => by
    have h := hG_perm (Equiv.swap z0 j) z0 z0
    simpa [Equiv.swap_apply_left] using h
  have hG_off : ∀ j r : Fin n, j ≠ r → G j r = G z0 z1 := fun j r hjr => by
    -- Build perm `π` with `π z0 = j` and `π z1 = r`!
    let σ1 : Perm (Fin n) := Equiv.swap z0 j
    let σ2 : Perm (Fin n) := Equiv.swap (σ1 z1) r
    have hσ2j : σ2 j = j := by
      have h1 : j ≠ σ1 z1 := fun h => hz01 (σ1.injective (by rw [← h]; simp [σ1]))
      exact Equiv.swap_apply_of_ne_of_ne h1 hjr
    have h := hG_perm (σ2 * σ1) z0 z1
    have h0' : (σ2 * σ1) z0 = j := by simp [σ1, hσ2j]
    have h1' : (σ2 * σ1) z1 = r := by simp [σ2]
    rwa [h0', h1'] at h
  have hG_trace : ∑ j : Fin n, G j j = ckVal n k := by
    unfold ckVal tNormSq tInner
    rw [Fintype.sum_equiv e _ (fun p => wVec n k (e.symm p) * wVec n k (e.symm p)) (fun α => by simp),
        Fintype.sum_prod_type]
  have hG_rowsum : ∀ j : Fin n, ∑ r : Fin n, G j r = 0 := fun j => by
    dsimp [G]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [← Finset.mul_sum]
    have hupd : ∀ r : Fin n, e.symm (r, γ) = Function.update (e.symm (j, γ)) t₀ r := fun r => by
      funext t; by_cases h : t = t₀ <;> simp [e, h]
    rw [Finset.sum_congr rfl (fun r _ => congrArg (wVec n k) (hupd r)), wVec_sum_slot_zero (by omega), mul_zero]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmR : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hdiag_val : G z0 z0 = ckVal n k / (n : ℝ) := by
    have h := hG_trace
    simp_rw [hG_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    field_simp [hnR]; linarith
  have hoff_val : G z0 z1 = -(ckVal n k / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
    have h := hG_rowsum z0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h
    have hrest : ∑ r ∈ Finset.univ.erase z0, G z0 r = ((n - 1 : ℕ) : ℝ) * G z0 z1 := by
      have ht : ∀ r ∈ Finset.univ.erase z0, G z0 r = G z0 z1 := fun r hr =>
        hG_off z0 r (Finset.mem_erase.mp hr).1.symm
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrest, hdiag_val] at h
    field_simp [hnR, hmR] at h ⊢; linarith
  have hG_formula : ∀ j r : Fin n,
      G j r = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹) := fun j r => by
    by_cases hjr : j = r
    · subst hjr; rw [hG_diag, hdiag_val]; simp only [↓reduceIte]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      rw [hcast]; field_simp [hnR, show (n : ℝ) - 1 ≠ 0 by rw [← hcast]; exact hmR]
    · rw [hG_off j r hjr, hoff_val]; simp only [hjr, ↓reduceIte]
      field_simp [hnR, hmR]; ring
  -- Now expand `tNormSq k (tApply k (singleSlot t₀ A) (wVec n k))` using `G`!
  unfold tNormSq tInner
  rw [Fintype.sum_equiv e _ (fun p =>
      tApply k (singleSlot t₀ A) (wVec n k) (e.symm p) * tApply k (singleSlot t₀ A) (wVec n k) (e.symm p))
      (fun α => by simp),
      Fintype.sum_prod_type]
  have hslice : ∀ i : Fin n, ∀ γ : R → Fin n,
      tApply k (singleSlot t₀ A) (wVec n k) (e.symm (i, γ)) =
      ∑ j : Fin n, A i j * wVec n k (e.symm (j, γ)) := fun i γ => by
    rw [tApply_singleSlot]
    have h0 : e.symm (i, γ) t₀ = i := by simp [e]
    rw [h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hupd : Function.update (e.symm (i, γ)) t₀ j = e.symm (j, γ) := by
      funext t; by_cases h : t = t₀ <;> simp [e, h]
    rw [hupd]
  simp_rw [hslice]
  have hrow_eval : ∀ i : Fin n,
      ∑ γ : R → Fin n, (∑ j : Fin n, A i j * wVec n k (e.symm (j, γ))) *
        (∑ r : Fin n, A i r * wVec n k (e.symm (r, γ))) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin n, (A i j) ^ 2 := fun i => by
    have h1 : ∑ γ : R → Fin n, (∑ j : Fin n, A i j * wVec n k (e.symm (j, γ))) *
          (∑ r : Fin n, A i r * wVec n k (e.symm (r, γ))) =
        ∑ j : Fin n, ∑ r : Fin n, A i j * A i r * G j r := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [G]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
    rw [h1]
    simp_rw [hG_formula]
    have h2 : ∑ j : Fin n, ∑ r : Fin n, A i j * A i r *
          ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) =
        (ckVal n k / ((n - 1 : ℕ) : ℝ)) *
          (∑ j : Fin n, (A i j) ^ 2 - (n : ℝ)⁻¹ * (∑ j : Fin n, A i j) ^ 2) := by
      have hterm : ∀ j : Fin n, ∑ r : Fin n, A i j * A i r *
            ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) =
          (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((A i j) ^ 2 - (n : ℝ)⁻¹ * A i j * ∑ r : Fin n, A i r) := fun j => by
        have ht : ∀ r : Fin n, A i j * A i r *
            ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) =
            (ckVal n k / ((n - 1 : ℕ) : ℝ)) * ((if j = r then (A i j) ^ 2 else 0) - (n : ℝ)⁻¹ * A i j * A i r) := fun r => by
          split_ifs with h
          · subst h; ring
          · ring
        rw [Finset.sum_congr rfl (fun r _ => ht r), ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_ite_eq, if_pos (Finset.mem_univ j), ← Finset.mul_sum]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      have : ∑ j : Fin n, (n : ℝ)⁻¹ * A i j * ∑ r : Fin n, A i r =
          (n : ℝ)⁻¹ * (∑ j : Fin n, A i j) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
      rw [this]
    rw [h2, hA.1 i, zero_pow two_ne_zero, mul_zero, sub_zero]
  simp_rw [hrow_eval, ← Finset.mul_sum]; rfl

/-- **General Tensor-Slot Bound (Eq. 6.2)**:
For `2 ≤ n`, `S ⊆ Fin k` with `2 ≤ S.card`, `ZeroMargins Δ`, and `OpBound B L`:
`|⟨w_k, (⊗_{t ∈ S} Δ ⊗_{t ∉ S} B) w_k⟩| ≤ (c_k / (n - 1)) * (√‖Δ‖_F²)^|S| * L^(k - |S|)`. -/
theorem abs_tInner_slot_bound {n k : ℕ} (hn : 2 ≤ n) (S : Finset (Fin k)) (hS2 : 2 ≤ S.card)
    {Δ B : Matrix (Fin n) (Fin n) ℝ} (hΔ : ZeroMargins Δ) {L : ℝ} (hB : OpBound B L) :
    |tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B) (wVec n k))| ≤
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * (Real.sqrt (frobNormSq Δ)) ^ S.card * L ^ (k - S.card) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hS_ne with ⟨t₁, ht₁⟩
  have hS1_ne : (S.erase t₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ht₁]; omega)
  rcases hS1_ne with ⟨t₂, ht₂_er⟩
  have ht₁₂ : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂_er).1
  have ht₂ : t₂ ∈ S := (Finset.mem_erase.mp ht₂_er).2
  set s := Real.sqrt (frobNormSq Δ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hcm_nn : 0 ≤ ckVal n k / ((n - 1 : ℕ) : ℝ) := div_nonneg (ckVal_nonneg n k) (Nat.cast_nonneg _)
  let M_mid : Fin k → Matrix (Fin n) (Fin n) ℝ := fun t =>
    if t = t₁ ∨ t = t₂ then 1 else if t ∈ S then Δ else B
  have hfac : (fun t => if t ∈ S then Δ else B) =
      fun t => singleSlot t₁ Δ t * (M_mid t * singleSlot t₂ Δ t) := by
    funext t
    by_cases h1 : t = t₁
    · subst h1; simp [singleSlot, M_mid, ht₁, ht₁₂.symm]
    · by_cases h2 : t = t₂
      · subst h2; simp [singleSlot, M_mid, ht₂, h1]
      · simp [singleSlot, M_mid, h1, h2]
  rw [hfac, tApply_mul, tApply_mul, tInner_tApply]
  have htr_single : (fun t => (singleSlot t₁ Δ t)ᵀ) = singleSlot t₁ Δᵀ := by
    funext t; unfold singleSlot; split_ifs <;> simp
  rw [htr_single]
  have hΔT : ZeroMargins Δᵀ := ⟨hΔ.2, hΔ.1⟩
  have hnorm_ΔT : frobNormSq Δᵀ = frobNormSq Δ := by
    unfold frobNormSq; rw [Finset.sum_comm]; rfl
  have hL_left : tNormSq k (tApply k (singleSlot t₁ Δᵀ) (wVec n k)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2 := by
    rw [tNormSq_singleSlot_wVec hn t₁ hΔT, hnorm_ΔT]
    dsimp [s]; rw [Real.sq_sqrt (frobNormSq_nonneg Δ)]
  have hL_right0 : tNormSq k (tApply k (singleSlot t₂ Δ) (wVec n k)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2 := by
    rw [tNormSq_singleSlot_wVec hn t₂ hΔ]
    dsimp [s]; rw [Real.sq_sqrt (frobNormSq_nonneg Δ)]
  let L_mid : Fin k → ℝ := fun t => if t = t₁ ∨ t = t₂ then 1 else if t ∈ S then s else L
  have hOp_mid : ∀ t : Fin k, OpBound (M_mid t) (L_mid t) := fun t => by
    dsimp [M_mid, L_mid]; split_ifs
    · exact opBound_one
    · exact opBound_of_frob Δ
    · exact hB
  have hR_le : tNormSq k (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k))) ≤
      (∏ t : Fin k, (L_mid t) ^ 2) * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2) := by
    rw [← hL_right0]; exact tNormSq_tApply_le k hOp_mid _
  have hprod_mid : ∏ t : Fin k, (L_mid t) ^ 2 = (s ^ (S.card - 2) * L ^ (k - S.card)) ^ 2 := by
    have hsplit : (Finset.univ : Finset (Fin k)) =
        ({t₁, t₂} : Finset (Fin k)) ∪ ((S.erase t₁).erase t₂) ∪ (Finset.univ \ S) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                        Finset.mem_erase, Finset.mem_sdiff, true_and, true_iff]
      tauto
    have hd1 : Disjoint ({t₁, t₂} : Finset (Fin k)) ((S.erase t₁).erase t₂) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; tauto
    have hd2 : Disjoint (({t₁, t₂} : Finset (Fin k)) ∪ ((S.erase t₁).erase t₂)) (Finset.univ \ S) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; rcases h1 with (rfl | rfl) | ⟨_, _, ht⟩ <;> tauto
    rw [hsplit, Finset.prod_union hd2, Finset.prod_union hd1]
    have hp1 : ∏ t ∈ ({t₁, t₂} : Finset (Fin k)), (L_mid t) ^ 2 = 1 :=
      Finset.prod_eq_one fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp [L_mid]
    have hp2 : ∏ t ∈ (S.erase t₁).erase t₂, (L_mid t) ^ 2 = (s ^ 2) ^ (S.card - 2) := by
      have hterm : ∀ t ∈ (S.erase t₁).erase t₂, (L_mid t) ^ 2 = s ^ 2 := fun t ht => by
        simp only [Finset.mem_erase] at ht; simp [L_mid, ht.1, ht.2.1, ht.2.2]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
          Finset.card_erase_of_mem ht₂_er, Finset.card_erase_of_mem ht₁, Nat.sub_sub]
    have hp3 : ∏ t ∈ Finset.univ \ S, (L_mid t) ^ 2 = (L ^ 2) ^ (k - S.card) := by
      have hterm : ∀ t ∈ Finset.univ \ S, (L_mid t) ^ 2 = L ^ 2 := fun t ht => by
        have hnot : t ∉ S := (Finset.mem_sdiff.mp ht).2
        have h1 : t ≠ t₁ := fun h => hnot (h ▸ ht₁)
        have h2 : t ≠ t₂ := fun h => hnot (h ▸ ht₂)
        simp [L_mid, h1, h2, hnot]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [hp1, hp2, hp3, one_mul, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm 2 (S.card - 2), mul_comm 2 (k - S.card)]
  have hCS := abs_tInner_le k (tApply k (singleSlot t₁ Δᵀ) (wVec n k))
    (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k)))
  have hsq1 : Real.sqrt ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2) *
      Real.sqrt ((s ^ (S.card - 2) * L ^ (k - S.card)) ^ 2 * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2)) =
      (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ S.card * L ^ (k - S.card) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (pow_nonneg hs_nn _) (pow_nonneg hB.1 _)),
        mul_left_comm, Real.mul_self_sqrt (mul_nonneg hcm_nn (sq_nonneg s))]
    have hs_pow : s ^ 2 * s ^ (S.card - 2) = s ^ S.card := by
      rw [← pow_add, Nat.add_sub_cancel' hS2]
    calc (s ^ (S.card - 2) * L ^ (k - S.card)) * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2)
        = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * (s ^ 2 * s ^ (S.card - 2)) * L ^ (k - S.card) := by ring
      _ = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ S.card * L ^ (k - S.card) := by rw [hs_pow]
  calc |tInner k (tApply k (singleSlot t₁ Δᵀ) (wVec n k)) (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k)))|
      ≤ Real.sqrt (tNormSq k (tApply k (singleSlot t₁ Δᵀ) (wVec n k))) *
        Real.sqrt (tNormSq k (tApply k M_mid (tApply k (singleSlot t₂ Δ) (wVec n k)))) := hCS
    _ ≤ Real.sqrt ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2) *
        Real.sqrt ((s ^ (S.card - 2) * L ^ (k - S.card)) ^ 2 * ((ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ 2)) := by
        rw [hL_left, ← hprod_mid]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR_le) (Real.sqrt_nonneg _)
    _ = (ckVal n k / ((n - 1 : ℕ) : ℝ)) * s ^ S.card * L ^ (k - S.card) := hsq1

/-! ### 4. Slot expansion of `per(Xstar + Δ) / alpha` and exported `taylorTerm` bound -/

noncomputable def taylorTerm (n j : ℕ) (Δ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc j n,
    ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
      tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r))

lemma Hterm_add_smul_expand {n r : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ZeroMargins Δ) (x : ℝ) :
    Hterm r (B0Mat n + x • Δ) =
      ∑ j ∈ Finset.range (r + 1), x ^ j *
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) := by
  have hB0 : ZeroMargins (B0Mat n) := zeroMargins_B0Mat hn
  have hzm : ZeroMargins (B0Mat n + x • Δ) :=
    ⟨fun i => by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hB0.1 i, hΔ.1 i],
     fun j => by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hB0.2 j, hΔ.2 j]⟩
  rw [Hterm_eq_tInner_wVec (by omega) hzm]
  have hpow_exp : ∀ α β : Fin r → Fin n,
      ∏ t : Fin r, (B0Mat n + x • Δ) (α t) (β t) =
      ∑ S : Finset (Fin r), x ^ S.card * ∏ t : Fin r, (if t ∈ S then Δ else B0Mat n) (α t) (β t) := fun α β => by
    have h1 : ∀ t : Fin r, (B0Mat n + x • Δ) (α t) (β t) = x * Δ (α t) (β t) + B0Mat n (α t) (β t) := fun t => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [h1]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_sdiff (Finset.subset_univ S), Finset.prod_mul_distrib, Finset.prod_const]
    have h2 : ∏ t ∈ Finset.univ \ S, (if t ∈ S then Δ else B0Mat n) (α t) (β t) =
        ∏ t ∈ Finset.univ \ S, B0Mat n (α t) (β t) :=
      Finset.prod_congr rfl fun t ht => by
        have hnot : t ∉ S := (Finset.mem_sdiff.mp ht).2
        rw [if_neg hnot]
    have h3 : ∏ t ∈ S, (if t ∈ S then Δ else B0Mat n) (α t) (β t) =
        ∏ t ∈ S, Δ (α t) (β t) :=
      Finset.prod_congr rfl fun t ht => by rw [if_pos ht]
    rw [h2, h3]; ring
  have hsum_all : tInner r (wVec n r) (tApply r (fun _ => B0Mat n + x • Δ) (wVec n r)) =
      ∑ S : Finset (Fin r), x ^ S.card *
        tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) := by
    unfold tInner tApply
    have hstepA : ∀ α : Fin r → Fin n,
        wVec n r α * ∑ β : Fin r → Fin n, (∏ t : Fin r, (B0Mat n + x • Δ) (α t) (β t)) * wVec n r β =
        ∑ S : Finset (Fin r), x ^ S.card *
          (wVec n r α * ∑ β : Fin r → Fin n, (∏ t : Fin r, (if t ∈ S then Δ else B0Mat n) (α t) (β t)) * wVec n r β) := by
      intro α
      rw [Finset.mul_sum]
      have h1 : ∀ β : Fin r → Fin n,
          wVec n r α * ((∏ t : Fin r, (B0Mat n + x • Δ) (α t) (β t)) * wVec n r β) =
          ∑ S : Finset (Fin r),
            wVec n r α * (x ^ S.card * (∏ t : Fin r, (if t ∈ S then Δ else B0Mat n) (α t) (β t)) * wVec n r β) := by
        intro β
        rw [hpow_exp α β, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun β _ => h1 β), Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [Finset.sum_congr rfl (fun α _ => hstepA α), Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]
  rw [hsum_all]
  -- Group `S : Finset (Fin r)` by `j = S.card ∈ range (r + 1)`!
  have hpart : (Finset.univ : Finset (Finset (Fin r))) =
      (Finset.range (r + 1)).biUnion (fun j => (Finset.univ : Finset (Fin r)).powersetCard j) := by
    ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
                      Finset.subset_univ, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  rw [hpart, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]

lemma permanent_Xstar_add_smul_div_alpha {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : ZeroMargins Δ) (x : ℝ) :
    (Xstar n + x • Δ).permanent / alpha n =
      ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ := by
  have hX : Xstar n + x • Δ = uniformMat n + (B0Mat n + x • Δ) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B0Mat, Matrix.sub_apply]; ring
  rw [hX, permanent_add_uniform_div_alpha (by omega)]
  have h1 : ∀ r ∈ Finset.range (n + 1),
      Hterm r (B0Mat n + x • Δ) =
      ∑ j ∈ Finset.range (n + 1), if j ≤ r then
        x ^ j * ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r))
      else 0 := fun r hr => by
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Hterm_add_smul_expand hn hΔ x, ← Finset.sum_filter]
    congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold taylorTerm
  rw [← Finset.sum_filter, Finset.mul_sum]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

lemma taylorTerm_zero {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : ZeroMargins Δ) :
    taylorTerm n 0 Δ = pStar n / alpha n := by
  have h := permanent_Xstar_add_smul_div_alpha hn hΔ 0
  rw [zero_smul, add_zero, permanent_Xstar hn] at h
  have hrhs : ∑ j ∈ Finset.range (n + 1), (0 : ℝ) ^ j * taylorTerm n j Δ = taylorTerm n 0 Δ := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  linarith

lemma taylorTerm_one_eq_zero {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : InTangent Δ) :
    taylorTerm n 1 Δ = 0 := by
  have hpoly : ∀ x : ℝ, (Xstar n + x • Δ).permanent / alpha n =
      ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ :=
    permanent_Xstar_add_smul_div_alpha hn hΔ.1
  have hd1 : HasDerivAt (fun x : ℝ => (Xstar n + x • Δ).permanent / alpha n)
      ((∑ i : Fin n, ∑ j : Fin n, Δ i j * permCofactor (Xstar n) i j) / alpha n) 0 :=
    (hasDerivAt_permanent_line (Xstar n) Δ).div_const (alpha n)
  have hd2 : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ)
      (taylorTerm n 1 Δ) 0 := by
    have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ)
        (∑ j ∈ Finset.range (n + 1), ((j : ℝ) * (0 : ℝ) ^ (j - 1)) * taylorTerm n j Δ) 0 :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j (0 : ℝ)).mul_const (taylorTerm n j Δ)
    refine hsum.congr_deriv ?_
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj
      cases j with
      | zero => simp
      | succ m =>
        have hm : m ≠ 0 := fun h => hj (by omega)
        simp [zero_pow hm]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hfun : (fun x : ℝ => (Xstar n + x • Δ).permanent / alpha n) =
      (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j Δ) := funext hpoly
  rw [hfun] at hd1
  have heq := hd1.unique hd2
  rw [first_variation_Xstar_eq_zero hn Δ hΔ, zero_div] at heq
  exact heq.symm

lemma permanent_Xstar_add_div_alpha {n : ℕ} (hn : 4 ≤ n) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : InTangent Δ) :
    (Xstar n + Δ).permanent / alpha n = pStar n / alpha n + ∑ j ∈ Finset.Icc 2 n, taylorTerm n j Δ := by
  have h := permanent_Xstar_add_smul_div_alpha hn hΔ.1 1
  simp only [one_smul, one_pow, one_mul] at h
  have hsplit : Finset.range (n + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 n := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [h, hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega)]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
             taylorTerm_zero hn hΔ.1, taylorTerm_one_eq_zero hn hΔ, add_zero]

/-- **Exported Degree-`j` Slot Bound (used by both `Sec5a` and `Sec5b`)**:
For `4 ≤ n`, `2 ≤ j ≤ n`, `ZeroMargins Δ`, `s = √(frobNormSq Δ)`:
`|taylorTerm n j Δ| ≤ s^j * ∑_{r=j}^n (c_r / (n - 1)) * C(r, j) * (bStar n)^(r - j)`. -/
theorem abs_taylorTerm_le_slot {n j : ℕ} (hn : 4 ≤ n) (hj2 : 2 ≤ j)
    {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : ZeroMargins Δ) :
    |taylorTerm n j Δ| ≤ (Real.sqrt (frobNormSq Δ)) ^ j *
      ∑ r ∈ Finset.Icc j n, (ckVal n r / ((n - 1 : ℕ) : ℝ)) * (r.choose j : ℝ) * (bStar n) ^ (r - j) := by
  unfold taylorTerm
  have hB := opBound_B0Mat hn
  calc |∑ r ∈ Finset.Icc j n, ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r))|
      ≤ ∑ r ∈ Finset.Icc j n, ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          |tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ r ∈ Finset.Icc j n, ∑ _S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          (ckVal n r / ((n - 1 : ℕ) : ℝ)) * (Real.sqrt (frobNormSq Δ)) ^ j * (bStar n) ^ (r - j) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun S hS => ?_
        have hSc : S.card = j := (Finset.mem_powersetCard.mp hS).2
        have hb := abs_tInner_slot_bound (by omega) S (by omega) hΔ hB
        rwa [hSc] at hb
    _ = (Real.sqrt (frobNormSq Δ)) ^ j *
          ∑ r ∈ Finset.Icc j n, (ckVal n r / ((n - 1 : ℕ) : ℝ)) * (r.choose j : ℝ) * (bStar n) ^ (r - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### 5. Exact closed formula & ODE recurrence for `c_k = H_k(Q)` -/

/-- Exact polynomial `P_n(X) = ∑_{j=0}^n (n^j / j!) X^j (1 - X)^{n - j}` generating `c_k = H_k(Q)`. -/
noncomputable def ckPoly (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)

lemma ckPoly_eval_eq_permanent {n : ℕ} (hn : 0 < n) (y : ℝ) :
    (ckPoly n).eval y = (uniformMat n + y • Qmat n).permanent / alpha n := by
  have hmat : uniformMat n + y • Qmat n = (1 - y) • uniformMat n + y • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [Qmat, uniformMat]; ring
  rw [hmat, Matrix.permanent]
  -- Expand `∏ i, ((1 - y)/n + y * δ_{i, σ i})` over the subset `S ⊆ Fix(σ)` choosing the diagonal `y`!
  have hexp : ∀ σ : Perm (Fin n),
      ∏ i : Fin n, (((1 - y) • uniformMat n + y • (1 : Matrix (Fin n) (Fin n) ℝ)) (σ i) i) =
      ∑ S ∈ Finset.univ.powerset,
        (∏ i ∈ S, if i = σ i then y else 0) * ((1 - y) / (n : ℝ)) ^ (n - S.card) := fun σ => by
    have h1 : ∀ i : Fin n, (((1 - y) • uniformMat n + y • (1 : Matrix (Fin n) (Fin n) ℝ)) (σ i) i) =
        (if i = σ i then y else 0) + (1 - y) / (n : ℝ) := fun i => by
      change (1 - y) * (n : ℝ)⁻¹ + y * (if σ i = i then (1 : ℝ) else 0) = _
      by_cases h : i = σ i
      · rw [if_pos h, if_pos h.symm]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun σ _ => hexp σ)]
  rw [Finset.sum_comm]
  -- For a fixed `S`, `∑ σ, ∏ i ∈ S, (if i = σ i then y else 0) = y^|S| * (n - |S|)!`!
  have hfix : ∀ S : Finset (Fin n),
      ∑ σ : Perm (Fin n), (∏ i ∈ S, if i = σ i then y else 0) * ((1 - y) / (n : ℝ)) ^ (n - S.card) =
      ((n - S.card).factorial : ℝ) * y ^ S.card * ((1 - y) / (n : ℝ)) ^ (n - S.card) := fun S => by
    rw [← Finset.sum_mul]
    have hdrop : ∑ σ : Perm (Fin n), (∏ i ∈ S, if i = σ i then y else 0) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i), y ^ S.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i)]
      have h0 : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => ¬ ∀ i ∈ S, σ i = i),
          (∏ i ∈ S, if i = σ i then y else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hσ
        rcases hσ with ⟨i₀, hi₀, hne⟩
        exact Finset.prod_eq_zero hi₀ (by simp [Ne.symm hne])
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hfixS := (Finset.mem_filter.mp hσ).2
      have hp1 : ∀ i ∈ S, (if i = σ i then y else 0) = y := fun i hi => if_pos (hfixS i hi).symm
      rw [Finset.prod_congr rfl hp1, Finset.prod_const]
    rw [hdrop, Finset.sum_const, nsmul_eq_mul]
    -- Count perms fixing `S`: bijection with `Perm {i // i ∉ S}`, card `(n - S.card)!`!
    have hcard : (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i)).card = (n - S.card).factorial := by
      let T := {i : Fin n // i ∉ S}
      have hT : Fintype.card T = n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      have hbij : (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ i ∈ S, σ i = i)).card = Fintype.card (Perm T) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun σ hσ =>
          let hf := (Finset.mem_filter.mp hσ).2
          { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun h => hi (by have := hf (σ i) h; exact (σ.injective this) ▸ h)⟩
            invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, fun h => hj (by have := hf (σ.symm j) h; rw [Equiv.apply_symm_apply] at this; exact this ▸ h)⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) })
          (fun _ _ => Finset.mem_univ _)
          (fun σ₁ h1 σ₂ h2 hEq => Equiv.ext fun i => by
            by_cases hi : i ∈ S
            · exact ((Finset.mem_filter.mp h1).2 i hi).trans ((Finset.mem_filter.mp h2).2 i hi).symm
            · exact congrArg (fun τ : Perm T => (τ ⟨i, hi⟩).1) hEq)
          (fun τ _ => ⟨Perm.ofSubtype τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi =>
              Perm.ofSubtype_apply_of_not_mem τ (by simpa using hi)⟩,
            Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (Perm.ofSubtype_apply_of_mem τ hi)⟩)
      rw [hbij, Fintype.card_perm, hT]
    rw [hcard]
  rw [Finset.sum_congr rfl (fun S _ => hfix S)]
  -- Group `S` by `j = S.card ∈ range (n + 1)` and divide by `alpha n = n! / n^n`!
  have hpart : (Finset.univ : Finset (Fin n)).powerset =
      (Finset.range (n + 1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext S; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
                      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  rw [hpart, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)),
      Finset.sum_div]
  unfold ckPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ((n - S.card).factorial : ℝ) * y ^ S.card * ((1 - y) / (n : ℝ)) ^ (n - S.card) =
      (n.choose j : ℝ) * ((n - j).factorial : ℝ) * y ^ j * ((1 - y) / (n : ℝ)) ^ (n - j) := by
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hconst]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
             Polynomial.eval_sub, Polynomial.eval_one]
  unfold alpha
  have hch : (n.choose j : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) / (j.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjn
    have hR : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hnat
    have hjf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp [hjf]; linarith
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ j * (n : ℝ) ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [hch, div_pow, hpow]
  field_simp [hnf, pow_ne_zero j hn_ne, pow_ne_zero (n - j) hn_ne]

lemma ckVal_eq_ckPoly_coeff {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ckVal n k = (ckPoly n).coeff k := by
  let Qp : ℝ[X] := ∑ r ∈ Finset.range (n + 1), Polynomial.C (ckVal n r) * Polynomial.X ^ r
  have heval : ∀ y : ℝ, Qp.eval y = (ckPoly n).eval y := fun y => by
    rw [ckPoly_eval_eq_permanent hn y, permanent_add_uniform_div_alpha hn]
    dsimp [Qp]; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Hterm_smul, ← ckVal_eq_Hterm_Qmat hn]; ring
  have hpoly : Qp = ckPoly n := Polynomial.funext heval
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff k) hpoly
  dsimp [Qp] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hlhs : ∑ r ∈ Finset.range (n + 1), (Polynomial.C (ckVal n r) * Polynomial.X ^ r).coeff k = ckVal n k := by
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))]
  linarith

/-- **Exact closed formula for `c_k`** (exported for `Sec5b` computable rational evaluation!). -/
lemma ckVal_eq_sum {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ckVal n k = ∑ j ∈ Finset.range (k + 1),
      ((n : ℝ) ^ j / (j.factorial : ℝ)) * ((n - j).choose (k - j) : ℝ) * (-1 : ℝ) ^ (k - j) := by
  rw [ckVal_eq_ckPoly_coeff hn hkn]
  unfold ckPoly
  rw [Polynomial.finsetSum_coeff]
  have h1 : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)).coeff k =
      if j ≤ k then ((n : ℝ) ^ j / (j.factorial : ℝ)) * ((n - j).choose (k - j) : ℝ) * (-1 : ℝ) ^ (k - j) else 0 := by
    intro j _
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hjk
    · have hbin : (1 - Polynomial.X : ℝ[X]) ^ (n - j) =
          ∑ r ∈ Finset.range (n - j + 1), Polynomial.C (((n - j).choose r : ℝ) * (-1 : ℝ) ^ r) * Polynomial.X ^ r := by
        rw [show (1 - Polynomial.X : ℝ[X]) = (-Polynomial.X) + 1 by ring, add_pow]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [one_pow, mul_one, show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
            mul_pow, ← map_pow, map_mul, Polynomial.C_eq_natCast]; ring
      rw [hbin, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases hle : k - j ≤ n - j
      · rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]; ring
      · rw [if_neg (by simp; omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- **Exact polynomial ODE for `ckPoly n`**: `(1 - X)^2 * P_n'(X) = n X P_n(X) - n (n^n / n!) X^n`. -/
private lemma ckPoly_deriv_eq (n : ℕ) :
    (1 - Polynomial.X) ^ 2 * (ckPoly n).derivative =
      Polynomial.C (n : ℝ) * Polynomial.X * ckPoly n -
      Polynomial.C ((n : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ))) * Polynomial.X ^ n := by
  unfold ckPoly
  rw [map_sum, Finset.mul_sum]
  -- Compute `(1 - X) * P_n'(X)` first, then multiply by `(1 - X)`!
  have hstep1 : (1 - Polynomial.X) * (∑ j ∈ Finset.range (n + 1),
        (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)).derivative) =
      ∑ j ∈ Finset.range n,
        Polynomial.C ((n : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ (j + 1) * (1 - Polynomial.X) ^ (n - 1 - j) -
      Polynomial.C ((n : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ))) * Polynomial.X ^ n := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)).derivative =
        (if j = 0 then 0 else Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) *
          Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (n + 1 - j)) -
        Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
          Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
      have hpart1 : (1 - Polynomial.X) *
          (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1)) * (1 - Polynomial.X) ^ (n - j)) =
          if j = 0 then 0 else Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) *
            Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (n + 1 - j) := by
        cases j with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hpow1 : ((1 : ℝ[X]) - Polynomial.X) * ((1 : ℝ[X]) - Polynomial.X) ^ (n - (m + 1)) = ((1 : ℝ[X]) - Polynomial.X) ^ (n - m) := by
            rw [← pow_succ', show n - (m + 1) + 1 = n - m by omega]
          have hfac : ((m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
              (n : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ)) := by
            rw [Nat.factorial_succ, pow_succ]; push_cast
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
            field_simp [hm1, hmf]
          calc (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
                (Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ m) * (1 - Polynomial.X) ^ (n - (m + 1)))
              = Polynomial.C (((m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
                Polynomial.X ^ m * ((1 - Polynomial.X) * (1 - Polynomial.X) ^ (n - (m + 1))) := by rw [map_mul]; ring
            _ = Polynomial.C ((n : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ))) *
                Polynomial.X ^ m * (1 - Polynomial.X) ^ (n + 1 - (m + 1)) := by
                rw [hfac, hpow1, Nat.succ_sub_succ]
      have hpart2 : (1 - Polynomial.X) *
          (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
            (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1)) =
          -Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
        by_cases hjn' : j = n
        · subst hjn'; simp
        · have hpow2 : ((1 : ℝ[X]) - Polynomial.X) * ((1 : ℝ[X]) - Polynomial.X) ^ (n - j - 1) = ((1 : ℝ[X]) - Polynomial.X) ^ (n - j) := by
            rw [← pow_succ', show n - j - 1 + 1 = n - j by omega]
          calc (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
                (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1))
              = -Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) *
                Polynomial.X ^ j * ((1 - Polynomial.X) * (1 - Polynomial.X) ^ (n - j - 1)) := by rw [map_mul]; ring
            _ = _ := by rw [hpow2]
      calc (1 - Polynomial.X) *
            (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1)) * (1 - Polynomial.X) ^ (n - j) +
             Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
               (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1))
          = (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1)) * (1 - Polynomial.X) ^ (n - j)) +
            (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) ^ j / (j.factorial : ℝ)) * Polynomial.X ^ j *
               (Polynomial.C ((n - j : ℕ) : ℝ) * (1 - Polynomial.X) ^ (n - j - 1) * -1)) := mul_add _ _ _
        _ = _ := by rw [hpart1, hpart2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hshift : ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then (0 : ℝ[X]) else Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) *
          Polynomial.X ^ (j - 1) * (1 - Polynomial.X) ^ (n + 1 - j)) =
        ∑ j ∈ Finset.range n,
          Polynomial.C ((n : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ]
    have hsub_end : ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) =
        ∑ j ∈ Finset.range n,
          Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      rw [Finset.sum_range_succ]; simp
    rw [hshift, hsub_end, ← Finset.sum_sub_distrib]
    have hcomb : ∀ j ∈ Finset.range n,
        Polynomial.C ((n : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) -
        Polynomial.C (((n - j : ℕ) : ℝ) * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) =
        if j = 0 then 0 else
          Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hnj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hfac : ((m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
            (n : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [Nat.factorial_succ, pow_succ]; push_cast
          have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
          field_simp [hm1, hmf]
        have hdiff : (n : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) -
            ((n - (m + 1) : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
            (n : ℝ) * ((n : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [hnj]; linarith
        calc Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) * Polynomial.X ^ (m + 1) * (1 - Polynomial.X) ^ (n - (m + 1)) -
              Polynomial.C (((n - (m + 1) : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) * Polynomial.X ^ (m + 1) * (1 - Polynomial.X) ^ (n - (m + 1))
            = Polynomial.C ((n : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) -
                ((n - (m + 1) : ℕ) : ℝ) * ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
                Polynomial.X ^ (m + 1) * (1 - Polynomial.X) ^ (n - (m + 1)) := by rw [map_sub]; ring
          _ = _ := by rw [hdiff]
    rw [Finset.sum_congr rfl hcomb]
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', if_pos rfl, add_zero]
      rw [Finset.sum_range_succ]
      have heq : ∑ x ∈ Finset.range m,
          (if x + 1 = 0 then (0 : ℝ[X]) else Polynomial.C ((m + 1 : ℝ) * ((m + 1 : ℝ) ^ (x + 1 - 1) / ((x + 1 - 1).factorial : ℝ))) *
            Polynomial.X ^ (x + 1) * (1 - Polynomial.X) ^ (m + 1 - (x + 1))) =
          ∑ x ∈ Finset.range m,
            Polynomial.C ((m + 1 : ℝ) * ((m + 1 : ℝ) ^ x / (x.factorial : ℝ))) * Polynomial.X ^ (x + 1) * (1 - Polynomial.X) ^ (m - x) := by
        refine Finset.sum_congr rfl fun x _ => by simp [Nat.succ_sub_succ]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at heq ⊢
      rw [heq, Nat.sub_self, pow_zero, mul_one]
      have htop : ((m : ℝ) + 1) ^ m / (m.factorial : ℝ) = ((m : ℝ) + 1) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        field_simp [hm1, hmf]
      rw [htop]; ring
  -- Multiply `hstep1` by `(1 - X)`!
  have hstep2 := congrArg ((1 - Polynomial.X) * ·) hstep1
  rw [← mul_assoc, ← sq, Finset.mul_sum] at hstep2
  rw [hstep2, mul_sub, Finset.mul_sum]
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hmain : ∑ x ∈ Finset.range n,
      (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) * ((n : ℝ) ^ x / (x.factorial : ℝ))) *
        Polynomial.X ^ (x + 1) * (1 - Polynomial.X) ^ (n - 1 - x)) =
      ∑ x ∈ Finset.range n,
        Polynomial.C (n : ℝ) * Polynomial.X *
          (Polynomial.C ((n : ℝ) ^ x / (x.factorial : ℝ)) * Polynomial.X ^ x * (1 - Polynomial.X) ^ (n - x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxn : x < n := Finset.mem_range.mp hx
    have hpow : ((1 : ℝ[X]) - Polynomial.X) * ((1 : ℝ[X]) - Polynomial.X) ^ (n - 1 - x) = ((1 : ℝ[X]) - Polynomial.X) ^ (n - x) := by
      rw [← pow_succ', show n - 1 - x + 1 = n - x by omega]
    rw [map_mul, pow_succ]
    calc (1 - Polynomial.X) * (Polynomial.C (n : ℝ) * Polynomial.C ((n : ℝ) ^ x / (x.factorial : ℝ)) *
            (Polynomial.X ^ x * Polynomial.X) * (1 - Polynomial.X) ^ (n - 1 - x))
        = Polynomial.C (n : ℝ) * Polynomial.X *
            (Polynomial.C ((n : ℝ) ^ x / (x.factorial : ℝ)) * Polynomial.X ^ x * ((1 - Polynomial.X) * (1 - Polynomial.X) ^ (n - 1 - x))) := by ring
      _ = _ := by rw [hpow]
  rw [hmain]
  simp only [Nat.sub_self, pow_zero, mul_one, map_mul]
  ring

/-- **Exact positive recurrence for `c_k`** (`1 ≤ k ≤ n`):
`k * c_k = n * ∑_{r=1}^{k-1} r * c_{k - 1 - r}`. -/
lemma ckVal_recurrence {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * ckVal n k = (n : ℝ) * ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * ckVal n (k - 1 - r) := by
  have hstep3 : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      (m : ℝ) * ckVal n m - 2 * ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) + ((m - 2 : ℕ) : ℝ) * ckVal n (m - 2) =
      (n : ℝ) * ckVal n (m - 2) := by
    intro m hm2 hmn
    have hde := congrArg (fun p : ℝ[X] => p.coeff (m - 1)) (ckPoly_deriv_eq n)
    have hX2 : (Polynomial.X ^ 2 * (ckPoly n).derivative).coeff (m - 1) =
        ((m - 2 : ℕ) : ℝ) * ckVal n (m - 2) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1, sq, mul_assoc, Polynomial.coeff_X_mul]
      cases hm2' : m - 2 with
      | zero => simp
      | succ s =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ← ckVal_eq_ckPoly_coeff hn (by omega)]
        push_cast; ring
    have hlhs : ((1 - Polynomial.X) ^ 2 * (ckPoly n).derivative).coeff (m - 1) =
        (m : ℝ) * ckVal n m - 2 * ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) + ((m - 2 : ℕ) : ℝ) * ckVal n (m - 2) := by
      have hexp : (1 - Polynomial.X) ^ 2 * (ckPoly n).derivative =
          (ckPoly n).derivative - Polynomial.C (2 : ℝ) * (Polynomial.X * (ckPoly n).derivative) +
          Polynomial.X ^ 2 * (ckPoly n).derivative := by
        rw [map_ofNat]; ring
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, hX2, Polynomial.coeff_C_mul,
          Polynomial.coeff_derivative, show m - 1 + 1 = m by omega, ← ckVal_eq_ckPoly_coeff hn hmn]
      conv_lhs => rw [hm1, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      rw [show m - 2 + 1 = m - 1 by omega, ← ckVal_eq_ckPoly_coeff hn (by omega)]
      have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
      have hm2R : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m - 2 + 1 = m - 1 by omega)
      linear_combination ckVal n m * hm1R - 2 * ckVal n (m - 1) * hm2R
    have hrhs : (Polynomial.C (n : ℝ) * Polynomial.X * ckPoly n -
        Polynomial.C ((n : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ))) * Polynomial.X ^ n).coeff (m - 1) =
        (n : ℝ) * ckVal n (m - 2) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      have hne : n ≠ m - 1 := by omega
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_neg hne.symm, sub_zero,
          mul_assoc, Polynomial.coeff_C_mul, hm1, Polynomial.coeff_X_mul, ← ckVal_eq_ckPoly_coeff hn (by omega)]
    rw [hlhs, hrhs] at hde
    exact hde
  have hc1 : ckVal n 1 = 0 := by
    rw [ckVal_eq_Hterm_Qmat hn, Hterm_one_of_zeroMargins (zeroMargins_Qmat hn)]
  -- Telescope 1: `m * c_m - (m - 1) * c_{m - 1} = n * ∑_{j=0}^{m-2} c_j` for `1 ≤ m ≤ n`!
  have htel1 : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (m : ℝ) * ckVal n m - ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) =
      (n : ℝ) * ∑ j ∈ Finset.range (m - 1), ckVal n j := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base => simp [hc1]
    | succ m hm1 ih =>
      have h1 := ih (by omega)
      have h2 := hstep3 (m + 1) (by omega) hmn
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 1 - 2 = m - 1 := by omega
      rw [hsub1, hsub2] at h2
      rw [hsub1]
      have hrange : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hrange, Finset.sum_insert (by simp), mul_add]
      linarith
  -- Telescope 2: `k * c_k = ∑_{m=1}^k (m c_m - (m-1) c_{m-1}) = n * ∑_{m=1}^k ∑_{j=0}^{m-2} c_j`!
  have htel2 : (k : ℝ) * ckVal n k =
      ∑ m ∈ Finset.Icc 1 k, ((m : ℝ) * ckVal n m - ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1)) := by
    induction k, hk1 using Nat.le_induction with
    | base => simp [hc1]
    | succ m hm1 ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih (by omega)]
      simp only [Nat.add_sub_cancel]; ring
  rw [htel2]
  have hsub : ∀ m ∈ Finset.Icc 1 k,
      (m : ℝ) * ckVal n m - ((m - 1 : ℕ) : ℝ) * ckVal n (m - 1) =
      (n : ℝ) * ∑ j ∈ Finset.range (m - 1), ckVal n j := fun m hm =>
    htel1 m (Finset.mem_Icc.mp hm).1 ((Finset.mem_Icc.mp hm).2.trans hkn)
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  congr 1
  -- Swap `∑_{m=1}^k ∑_{j=0}^{m-2} c_j = ∑_{j=0}^{k-2} (k - 1 - j) c_j = ∑_{r=1}^{k-1} r c_{k - 1 - r}`!
  have hswap : ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range (m - 1), ckVal n j =
      ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℝ) * ckVal n j := by
    have h1 : ∀ m ∈ Finset.Icc 1 k,
        ∑ j ∈ Finset.range (m - 1), ckVal n j =
        ∑ j ∈ Finset.range (k - 1), if j < m - 1 then ckVal n j else 0 := fun m hm => by
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k - 1 := Finset.mem_range.mp hj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.Icc 1 k).filter (fun m => j < m - 1) = Finset.Icc (j + 2) k := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; exact_mod_cast (show k + 1 - (j + 2) = k - 1 - j by omega)
  rw [hswap]
  refine Finset.sum_bij (fun j _ => k - 1 - j)
    (fun j hj => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
    (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
    (fun r hr => ⟨k - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun j hj => by have := Finset.mem_range.mp hj; rw [show k - 1 - (k - 1 - j) = j by omega])

/-! ### 6. Uniform analytic inner comparison for `n ≥ 21` (`inner_ge_21`) -/

noncomputable def Aconst : ℝ := 21 / 20
noncomputable def vConst : ℝ := 9 / 40
noncomputable def zConst : ℝ := 47 / 100

noncomputable def Cseq : ℕ → ℝ
  | 0 => 1
  | k + 1 => (Aconst / ((k + 1 : ℕ) : ℝ)) *
      ∑ r ∈ (Finset.Icc 1 k).attach, (r.1 : ℝ) * vConst ^ (r.1 - 1) * Cseq (k - r.1)
termination_by k => k
decreasing_by
  have h1 : 1 ≤ r.1 := (Finset.mem_Icc.mp r.2).1
  omega

lemma Cseq_zero : Cseq 0 = 1 := by simp [Cseq]

lemma Cseq_succ (k : ℕ) :
    Cseq (k + 1) = (Aconst / ((k + 1 : ℕ) : ℝ)) *
      ∑ r ∈ Finset.Icc 1 k, (r : ℝ) * vConst ^ (r - 1) * Cseq (k - r) := by
  rw [Cseq]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k) (fun r => (r : ℝ) * vConst ^ (r - 1) * Cseq (k - r))

lemma Cseq_nonneg (k : ℕ) : 0 ≤ Cseq k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [Cseq_zero]
    | m + 1 =>
      rw [Cseq_succ]
      refine mul_nonneg (by unfold Aconst; positivity) (Finset.sum_nonneg fun r hr => ?_)
      have h1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hC := ih (m - r) (by omega)
      unfold vConst; positivity

lemma Cseq_one : Cseq 1 = 0 := by rw [Cseq_succ]; simp
lemma Cseq_two : Cseq 2 = Aconst / 2 := by rw [Cseq_succ]; simp [Cseq_zero]
lemma Cseq_three : Cseq 3 = 2 * Aconst * vConst / 3 := by
  rw [Cseq_succ]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Cseq_one, Cseq_zero]; ring

lemma Cseq_four_ge : Aconst ^ 2 / 8 ≤ Cseq 4 := by
  rw [Cseq_succ]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_zero, pow_one, Cseq_two, Cseq_one, Cseq_zero]
  unfold Aconst vConst; norm_num

lemma ckVal_div_le_Cseq {n : ℕ} (hn : 21 ≤ n) :
    ∀ k ≤ n, ckVal n k / (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ k ≤ Cseq k := by
  let m : ℕ := n - 1
  have hm : 20 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hnm : (n : ℝ) / (m : ℝ) ≤ Aconst := by
    unfold Aconst
    rw [div_le_div_iff₀ hmR (by norm_num)]
    have h1 : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show m + 1 = n by omega)
    have h2 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hinv_sm : (Real.sqrt (m : ℝ))⁻¹ ≤ vConst := by
    unfold vConst
    rw [inv_le_comm₀ hsm_pos (by norm_num)]
    have hsq : ((40 / 9 : ℝ)) ^ 2 ≤ (m : ℝ) := by
      have h2 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [show ((40 / 9 : ℝ)) ^ 2 < 20 by norm_num]
    calc (9 / 40 : ℝ)⁻¹ = 40 / 9 := by norm_num
      _ ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hsq
  intro k hkn
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [Cseq_zero, pow_zero, div_one, ckVal_eq_Hterm_Qmat (by omega), Hterm_zero]
    | j + 1 =>
      rw [Cseq_succ]
      have hrec := ckVal_recurrence (n := n) (k := j + 1) (by omega) (by omega) hkn
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hck : ckVal n (j + 1) = ((n : ℝ) / ((j + 1 : ℕ) : ℝ)) *
          ∑ r ∈ Finset.Icc 1 j, (r : ℝ) * ckVal n (j - r) := by
        have h1 : ((j + 1 : ℕ) : ℝ) * ckVal n (j + 1) = (n : ℝ) * ∑ r ∈ Finset.Icc 1 j, (r : ℝ) * ckVal n (j - r) := by
          simpa using hrec
        field_simp [hj1]; linarith
      rw [hck, mul_div_assoc, Finset.sum_div]
      have hsplit_term : ∀ r ∈ Finset.Icc 1 j,
          (r : ℝ) * ckVal n (j - r) / (Real.sqrt (m : ℝ)) ^ (j + 1) =
          (m : ℝ)⁻¹ * ((r : ℝ) * ((Real.sqrt (m : ℝ))⁻¹) ^ (r - 1) *
            (ckVal n (j - r) / (Real.sqrt (m : ℝ)) ^ (j - r))) := fun r hr => by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
        have hpow : (Real.sqrt (m : ℝ)) ^ (j + 1) =
            (Real.sqrt (m : ℝ)) ^ 2 * (Real.sqrt (m : ℝ)) ^ (r - 1) * (Real.sqrt (m : ℝ)) ^ (j - r) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow, Real.sq_sqrt hmR.le, inv_pow]
        field_simp [hmR.ne', pow_ne_zero (r - 1) hsm_pos.ne', pow_ne_zero (j - r) hsm_pos.ne']
      rw [Finset.sum_congr rfl hsplit_term, ← Finset.mul_sum]
      have hcoef : (n : ℝ) / ((j + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ = ((n : ℝ) / (m : ℝ)) / ((j + 1 : ℕ) : ℝ) := by ring
      rw [← mul_assoc, hcoef]
      refine mul_le_mul (div_le_div_of_nonneg_right hnm (Nat.cast_nonneg _)) ?_
        (Finset.sum_nonneg fun r _ => by have := ckVal_nonneg n (j - r); positivity)
        (div_nonneg (by unfold Aconst; positivity) (Nat.cast_nonneg _))
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
      have hih := ih (j - r) (by omega) (by omega)
      have hpow_le : ((Real.sqrt (m : ℝ))⁻¹) ^ (r - 1) ≤ vConst ^ (r - 1) :=
        pow_le_pow_left₀ (by positivity) hinv_sm (r - 1)
      have hnn1 : 0 ≤ ckVal n (j - r) / (Real.sqrt (m : ℝ)) ^ (j - r) :=
        div_nonneg (ckVal_nonneg n (j - r)) (pow_nonneg hsm_pos.le _)
      have hnn2 : 0 ≤ (r : ℝ) * vConst ^ (r - 1) := by unfold vConst; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg r)) hih hnn1 hnn2

/-- Bound `∑_{k=0}^N Cseq k * x^k ≤ exp(φ x)` via `antitoneOn_of_deriv_nonpos`,
with `φ(x) = (A / v^2) * (1 / (1 - v x) + log(1 - v x) - 1)`. -/
private lemma sum_Cseq_pow_le_exp (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hvx : vConst * x < 1) :
    ∑ k ∈ Finset.range (N + 1), Cseq k * x ^ k ≤
      Real.exp ((Aconst / vConst ^ 2) * (1 / (1 - vConst * x) + Real.log (1 - vConst * x) - 1)) := by
  let G : ℝ → ℝ := fun y => ∑ k ∈ Finset.range (N + 1), Cseq k * y ^ k
  let φ : ℝ → ℝ := fun y => (Aconst / vConst ^ 2) * (1 / (1 - vConst * y) + Real.log (1 - vConst * y) - 1)
  let H : ℝ → ℝ := fun y => G y * Real.exp (-φ y)
  have hv_pos : 0 < vConst := by unfold vConst; norm_num
  have hA_pos : 0 < Aconst := by unfold Aconst; norm_num
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1)) y := fun y => by
    have h1 : HasDerivAt G (∑ k ∈ Finset.range (N + 1), Cseq k * ((k : ℝ) * y ^ (k - 1))) y :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k y).const_mul (Cseq k)
    refine h1.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_bij (fun m _ => m + 1)
      (fun m hm => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun m₁ _ m₂ _ h => by omega)
      (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun m _ => by simp only [Nat.add_sub_cancel]; ring)
  have hφ_deriv : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt φ (Aconst * y / (1 - vConst * y) ^ 2) y := fun y hy => by
    have h1vy : 0 < 1 - vConst * y := by nlinarith [hy.2]
    have hlin : HasDerivAt (fun t : ℝ => 1 - vConst * t) (-vConst) y := by
      have h0 := ((hasDerivAt_id y).const_mul vConst).const_sub (1 : ℝ)
      exact h0.congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℝ => 1 / (1 - vConst * t)) (vConst / (1 - vConst * y) ^ 2) y := by
      have h0 : HasDerivAt (fun t : ℝ => (1 - vConst * t)⁻¹) (-(-vConst) / (1 - vConst * y) ^ 2) y :=
        hlin.inv h1vy.ne'
      have h0' : HasDerivAt (fun t : ℝ => 1 / (1 - vConst * t)) (-(-vConst) / (1 - vConst * y) ^ 2) y := by
        simpa only [one_div] using h0
      exact h0'.congr_deriv (by ring)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - vConst * t)) (-vConst / (1 - vConst * y)) y := by
      simpa [div_eq_mul_inv] using hlin.log h1vy.ne'
    have hsub : HasDerivAt (fun t : ℝ => 1 / (1 - vConst * t) + Real.log (1 - vConst * t) - 1)
        (vConst / (1 - vConst * y) ^ 2 + (-vConst / (1 - vConst * y))) y :=
      (hinv.add hlog).sub_const 1
    have hmul := hsub.const_mul (Aconst / vConst ^ 2)
    refine hmul.congr_deriv ?_
    field_simp [hv_pos.ne', h1vy.ne']; ring
  have hH_deriv : ∀ y ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt H ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1) -
        (Aconst * y / (1 - vConst * y) ^ 2) * G y) * Real.exp (-φ y)) y := fun y hy => by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-φ t))
        (Real.exp (-φ y) * -(Aconst * y / (1 - vConst * y) ^ 2)) y :=
      ((hφ_deriv y hy).neg).exp
    have hm : HasDerivAt H
        ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1)) * Real.exp (-φ y) +
         G y * (Real.exp (-φ y) * -(Aconst * y / (1 - vConst * y) ^ 2))) y :=
      (hG_deriv y).mul he
    refine hm.congr_deriv ?_; ring
  -- Show `G'(y) ≤ (A * y / (1 - v y)^2) * G(y)` for `y ∈ [0, x]`!
  have hG'_le : ∀ y ∈ Set.Icc (0 : ℝ) x,
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Cseq k * y ^ (k - 1) ≤ (Aconst * y / (1 - vConst * y) ^ 2) * G y := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have h1vy : 0 < 1 - vConst * y := by nlinarith [hy.2]
    have hrec : ∀ k ∈ Finset.Icc 1 N,
        (k : ℝ) * Cseq k * y ^ (k - 1) =
        Aconst * ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      cases k with
      | zero => omega
      | succ m =>
        rw [Cseq_succ]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        set S := ∑ r ∈ Finset.Icc 1 m, (r : ℝ) * vConst ^ (r - 1) * Cseq (m - r)
        have hmul : ((m + 1 : ℕ) : ℝ) * (Aconst / ((m + 1 : ℕ) : ℝ) * S) = Aconst * S := by
          field_simp [hm1]
        rw [hmul, Nat.add_sub_cancel, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
        have hpow : y ^ r * y ^ (m - r) = y ^ m := by rw [← pow_add, Nat.add_sub_of_le hrm]
        calc (r : ℝ) * vConst ^ (r - 1) * Cseq (m - r) * y ^ m
            = (r : ℝ) * vConst ^ (r - 1) * Cseq (m - r) * (y ^ r * y ^ (m - r)) := by rw [hpow]
          _ = (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (m - r) * y ^ (m - r)) := by ring
    rw [Finset.sum_congr rfl hrec, ← Finset.mul_sum]
    -- Swap sums: `∑_{k=1}^N ∑_{r=1}^{k-1} f(r) * g(k-1-r) = ∑_{r=1}^{N-1} f(r) * (∑_{j=0}^{N-1-r} g(j))`!
    have hswap : ∑ k ∈ Finset.Icc 1 N,
          ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) ≤
        (∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r) * G y := by
      have h1 : ∀ k ∈ Finset.Icc 1 N,
          ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) =
          ∑ r ∈ Finset.Icc 1 N, if r ≤ k - 1 then
            (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r)) else 0 := fun k hk => by
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        rw [← Finset.sum_filter]; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub_sum : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => r ≤ k - 1), Cseq (k - 1 - r) * y ^ (k - 1 - r) =
          ∑ j ∈ Finset.range (N - r), Cseq j * y ^ j := by
        refine Finset.sum_bij (fun k _ => k - 1 - r)
          (fun k hk => Finset.mem_range.mpr (by
            have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
            have h2 := (Finset.mem_filter.mp hk).2; omega))
          (fun k₁ h1 k₂ h2 hEq => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
          (fun j hj => ⟨j + r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩, by omega⟩)
          (fun _ _ => rfl)
      rw [hsub_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j _ _ => mul_nonneg (Cseq_nonneg j) (pow_nonneg hy0 j))
    -- Bound finite geometric derivative sum `∑_{r=1}^N r * u^(r-1) ≤ 1 / (1 - u)^2` for `u = v * y ∈ [0, 1)`!
    have hgeom : ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r ≤ y / (1 - vConst * y) ^ 2 := by
      set u := vConst * y
      have hu0 : 0 ≤ u := mul_nonneg hv_pos.le hy0
      have hu1 : u < 1 := by linarith
      have hfactor : ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r =
          y * ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * u ^ (r - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hpy : y ^ r = y * y ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        dsimp [u]; rw [mul_pow, hpy]; ring
      -- Exact identity: `(1 - u)^2 * ∑_{r=1}^N r u^(r-1) = 1 - (N + 1) u^N + N u^(N + 1) ≤ 1`!
      have hid : ∀ M : ℕ, (1 - u) ^ 2 * ∑ r ∈ Finset.Icc 1 M, (r : ℝ) * u ^ (r - 1) =
          1 - ((M + 1 : ℕ) : ℝ) * u ^ M + (M : ℝ) * u ^ (M + 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, Nat.add_sub_cancel]
          push_cast; rw [pow_succ, pow_succ]; ring
      have hle1 : (1 - u) ^ 2 * ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * u ^ (r - 1) ≤ 1 := by
        rw [hid N]
        have hdiff : ((N + 1 : ℕ) : ℝ) * u ^ N - (N : ℝ) * u ^ (N + 1) =
            u ^ N * ((N : ℝ) * (1 - u) + 1) := by push_cast; rw [pow_succ]; ring
        have hnn : 0 ≤ u ^ N * ((N : ℝ) * (1 - u) + 1) := by positivity
        linarith
      rw [hfactor, show y / (1 - u) ^ 2 = y * (1 / (1 - u) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos h1vy 2)).mpr (by linarith)) hy0
    have hG_nn : 0 ≤ G y := Finset.sum_nonneg fun k _ => mul_nonneg (Cseq_nonneg k) (pow_nonneg hy0 k)
    calc Aconst * ∑ k ∈ Finset.Icc 1 N,
            ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) * vConst ^ (r - 1) * y ^ r * (Cseq (k - 1 - r) * y ^ (k - 1 - r))
        ≤ Aconst * ((∑ r ∈ Finset.Icc 1 N, (r : ℝ) * vConst ^ (r - 1) * y ^ r) * G y) :=
          mul_le_mul_of_nonneg_left hswap hA_pos.le
      _ ≤ Aconst * ((y / (1 - vConst * y) ^ 2) * G y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hG_nn) hA_pos.le
      _ = (Aconst * y / (1 - vConst * y) ^ 2) * G y := by ring
  have hanti : AntitoneOn H (Set.Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun y hy => (hH_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hH_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc 0 x := interior_subset hy
      rw [(hH_deriv y hy').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hG'_le y hy')) (Real.exp_pos _).le
  have hle : H x ≤ H 0 := hanti (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hH0 : H 0 = 1 := by
    dsimp [H, G, φ]
    have hG0 : ∑ k ∈ Finset.range (N + 1), Cseq k * (0 : ℝ) ^ k = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [Cseq_zero]
      · intro k _ hk; simp [zero_pow hk]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    simp [hG0]
  rw [hH0] at hle
  dsimp [H] at hle
  rw [Real.exp_neg] at hle
  have hexp_pos : 0 < Real.exp (φ x) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_right hle hexp_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at this
  exact this

private lemma log_one_sub_le_poly4 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / 4 := by
  let f : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4
  have hf0 : f 0 = 0 := by simp [f]
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (-(t ^ 4 / (1 - t))) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hl : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using hl.log h1t.ne'
    have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4) (1 + t + t ^ 2 + t ^ 3) t := by
      have d1 := hasDerivAt_id t
      have d2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 t).div_const (4 : ℝ)
      exact (((d1.add d2).add d3).add d4).congr_deriv (by ring)
    have hs : HasDerivAt f (-1 / (1 - t) + (1 + t + t ^ 2 + t ^ 3)) t := by
      have hadd := h1.fun_add h2
      have hfeq : (fun s : ℝ => Real.log (1 - s) + (s + s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4)) = f :=
        funext fun s => by dsimp [f]; ring
      rwa [hfeq] at hadd
    refine hs.congr_deriv ?_
    field_simp [h1t.ne']; ring
  have hanti : AntitoneOn f (Set.Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have h1t : 0 < 1 - t := by linarith [ht'.2]
      exact neg_nonpos.mpr (div_nonneg (pow_nonneg ht'.1 4) h1t.le)
  have hle := hanti (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  rw [hf0] at hle; dsimp [f] at hle; linarith

/-- **Orthogonal projection radius bound (Eq. 5.1–5.2)**:
For `4 ≤ n` and `InFace X` with `‖X - P‖_F ≤ R`:
`s = ‖X - Xstar n‖_F ≤ √(R^2 - q) + d`. -/
lemma frob_sub_Xstar_le_S {n : ℕ} (hn : 4 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ} (hX : InFace X)
    {R : ℝ} (hR : frobNormSq (X - uniformMat n) ≤ R ^ 2) :
    let m : ℝ := ((n - 1 : ℕ) : ℝ)
    let β : ℝ := (m ^ 2 + m - 1) / (m * (m - 1))
    let t0 : ℝ := (m - 1) / (m ^ 2 + m - 1)
    let q : ℝ := 1 / m - β * t0 ^ 2
    let d : ℝ := Real.sqrt β * |tStar n - t0|
    q ≤ R ^ 2 ∧ Real.sqrt (frobNormSq (X - Xstar n)) ≤ Real.sqrt (R ^ 2 - q) + d := by
  intro m β t0 q d
  have hm_ge3 : (3 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show 3 ≤ n - 1 by omega)
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hden_pos : 0 < m ^ 2 + m - 1 := by nlinarith
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm1_ne : m - 1 ≠ 0 := hm1_pos.ne'
  have hden_ne : m ^ 2 + m - 1 ≠ 0 := hden_pos.ne'
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  -- Define the extended line matrix `X0 = X(t0)`!
  let a0 : ℝ := (1 - t0) / m
  let b0 : ℝ := (m - 1 + t0) / (m * (m - 1))
  let X0 : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i.val = 0 then (if j.val = 0 then t0 else a0)
    else (if j.val = 0 then a0 else if i = j then 0 else b0)
  have hX0_00 : ∀ {i j : Fin n}, i.val = 0 → j.val = 0 → X0 i j = t0 := fun hi hj => by
    dsimp [X0]; simp [hi, hj]
  have hX0_0j : ∀ {i j : Fin n}, i.val = 0 → j.val ≠ 0 → X0 i j = a0 := fun hi hj => by
    dsimp [X0]; simp [hi, hj]
  have hX0_i0 : ∀ {i j : Fin n}, i.val ≠ 0 → j.val = 0 → X0 i j = a0 := fun hi hj => by
    dsimp [X0]; simp [hi, hj]
  have hX0_ii : ∀ {i : Fin n}, i.val ≠ 0 → X0 i i = 0 := fun hi => by
    dsimp [X0]; simp [hi]
  have hX0_ij : ∀ {i j : Fin n}, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → X0 i j = b0 := fun hi hj hij => by
    dsimp [X0]; simp [hi, hj, hij]
  have hcast_m1 : ((n - 1 - 1 : ℕ) : ℝ) = m - 1 := by
    have h1 : n - 1 - 1 + 1 = n - 1 := by omega
    have h2 : ((n - 1 - 1 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    change ((n - 1 - 1 : ℕ) : ℝ) + 1 = m at h2
    linarith
  have hnR : (n : ℝ) = m + 1 := by dsimp [m]; exact_mod_cast (show n = n - 1 + 1 by omega)
  -- Helper: Frobenius inner product of `X(u) - P` with any `V ∈ InTangent` is proportional to `u - t0`!
  -- Specifically, `frobInner (X0 - P) V = 0` for ALL `InTangent V`!
  have horth : ∀ V : Matrix (Fin n) (Fin n) ℝ, InTangent V → frobInner (X0 - uniformMat n) V = 0 := by
    intro V hV
    unfold frobInner
    have hV00 : ∀ i : Fin n, i.val ≠ 0 → V i i = 0 := fun i hi =>
      hV.2 i i (by intro h; rcases h with hne | h0; exact hne rfl; exact hi h0)
    let z0 : Fin n := ⟨0, by omega⟩
    have hP0 : ∑ i : Fin n, ∑ j : Fin n, uniformMat n i j * V i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      change ∑ j : Fin n, (n : ℝ)⁻¹ * V i j = 0
      rw [← Finset.mul_sum, hV.1.1 i, mul_zero]
    have hsub : ∑ i : Fin n, ∑ j : Fin n, (X0 - uniformMat n) i j * V i j =
        ∑ i : Fin n, ∑ j : Fin n, X0 i j * V i j := by
      change ∑ i : Fin n, ∑ j : Fin n, (X0 i j - uniformMat n i j) * V i j = _
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (X0 i j - uniformMat n i j) * V i j =
          (∑ j : Fin n, X0 i j * V i j) - ∑ j : Fin n, uniformMat n i j * V i j := fun i => by
        simp_rw [sub_mul]; exact Finset.sum_sub_distrib _ _
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, hP0, sub_zero]
    rw [hsub]
    have hrow0 : ∑ j : Fin n, X0 z0 j * V z0 j = (t0 - a0) * V z0 z0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have h0 : X0 z0 z0 = t0 := hX0_00 (by simp [z0]) (by simp [z0])
      have hr : ∑ j ∈ Finset.univ.erase z0, X0 z0 j * V z0 j = a0 * ∑ j ∈ Finset.univ.erase z0, V z0 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        rw [hX0_0j (by simp [z0]) hj0]
      have htail : ∑ j ∈ Finset.univ.erase z0, V z0 j = -V z0 z0 := by
        have h := hV.1.1 z0; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
      rw [h0, hr, htail]; ring
    have hcol0 : ∑ i ∈ Finset.univ.erase z0, V i z0 = -V z0 z0 := by
      have h := hV.1.2 z0; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
    have hrowi : ∀ i ∈ Finset.univ.erase z0,
        ∑ j : Fin n, X0 i j * V i j = (a0 - b0) * V i z0 := fun i hi => by
      have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
      have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
      have h0 : X0 i z0 = a0 := hX0_i0 hi0v (by simp [z0])
      have hii : V i i = 0 := hV00 i hi0v
      have hr : ∑ j ∈ (Finset.univ.erase z0).erase i, X0 i j * V i j =
          b0 * ∑ j ∈ (Finset.univ.erase z0).erase i, V i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
        rw [hX0_ij hi0v hj0 hji.symm]
      have hrem : ∑ j ∈ (Finset.univ.erase z0).erase i, V i j = -V i z0 := by
        have h := hV.1.1 i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩), hii, zero_add] at h
        linarith
      rw [h0, hii, mul_zero, zero_add, hr, hrem]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hrow0,
        Finset.sum_congr rfl hrowi, ← Finset.mul_sum, hcol0]
    have hcoef : (t0 - a0) - (a0 - b0) = 0 := by
      dsimp [a0, b0, t0]
      have hprod_ne : m * (m - 1) * (m ^ 2 + m - 1) ≠ 0 := mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hden_ne
      apply mul_left_cancel₀ hprod_ne
      rw [mul_zero]
      have hd_cancel : (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1)) = m - 1 :=
        mul_div_cancel₀ _ hden_ne
      have h1 : m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1)) = m * (m - 1) ^ 2 := by
        calc m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1))
            = m * (m - 1) * ((m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1))) := by ring
          _ = m * (m - 1) * (m - 1) := by rw [hd_cancel]
          _ = m * (m - 1) ^ 2 := by ring
      have h2 : m * (m - 1) * (m ^ 2 + m - 1) * ((1 - (m - 1) / (m ^ 2 + m - 1)) / m) =
          (m - 1) * (m ^ 2 + m - 1 - (m - 1)) := by
        calc m * (m - 1) * (m ^ 2 + m - 1) * ((1 - (m - 1) / (m ^ 2 + m - 1)) / m)
            = (m - 1) * (m ^ 2 + m - 1) * (m * ((1 - (m - 1) / (m ^ 2 + m - 1)) / m)) := by ring
          _ = (m - 1) * (m ^ 2 + m - 1) * (1 - (m - 1) / (m ^ 2 + m - 1)) := by rw [mul_div_cancel₀ _ hm_ne]
          _ = (m - 1) * (m ^ 2 + m - 1 - (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1))) := by ring
          _ = (m - 1) * (m ^ 2 + m - 1 - (m - 1)) := by rw [hd_cancel]
      have h3 : m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1 + (m - 1) / (m ^ 2 + m - 1)) / (m * (m - 1))) =
          (m - 1) * (m ^ 2 + m - 1) + (m - 1) := by
        calc m * (m - 1) * (m ^ 2 + m - 1) * ((m - 1 + (m - 1) / (m ^ 2 + m - 1)) / (m * (m - 1)))
            = (m ^ 2 + m - 1) * ((m * (m - 1)) * ((m - 1 + (m - 1) / (m ^ 2 + m - 1)) / (m * (m - 1)))) := by ring
          _ = (m ^ 2 + m - 1) * (m - 1 + (m - 1) / (m ^ 2 + m - 1)) := by
              rw [mul_div_cancel₀ _ (mul_ne_zero hm_ne hm1_ne)]
          _ = (m - 1) * (m ^ 2 + m - 1) + (m ^ 2 + m - 1) * ((m - 1) / (m ^ 2 + m - 1)) := by ring
          _ = (m - 1) * (m ^ 2 + m - 1) + (m - 1) := by rw [hd_cancel]
      linear_combination h1 - 2 * h2 + h3
    rw [show (t0 - a0) * V z0 z0 + (a0 - b0) * -V z0 z0 = ((t0 - a0) - (a0 - b0)) * V z0 z0 by ring, hcoef, zero_mul]
  have hX0_rowsum : ∀ i : Fin n, ∑ j : Fin n, X0 i j = 1 := fun i => by
    let z0 : Fin n := ⟨0, by omega⟩
    by_cases hi0 : i = z0
    · subst hi0; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have h1 : ∀ j ∈ Finset.univ.erase z0, X0 z0 j = a0 := fun j hj => by
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        exact hX0_0j (by simp [z0]) hj0
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hX0_00 (by simp [z0]) (by simp [z0])]
      change t0 + m * a0 = 1
      dsimp [a0]; field_simp; ring
    · have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
      have h1 : ∀ j ∈ (Finset.univ.erase z0).erase i, X0 i j = b0 := fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
        exact hX0_ij hi0v hj0 hji.symm
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hcast_m1, hX0_i0 hi0v (by simp [z0]), hX0_ii hi0v, zero_add]
      dsimp [a0, b0]; field_simp; ring
  -- Compute `frobNormSq (X0 - P) = q` and `frobNormSq (Xstar n - X0) = d^2`!
  have hnorm_X0 : frobNormSq (X0 - uniformMat n) = q := by
    unfold frobNormSq
    let z0 : Fin n := ⟨0, by omega⟩
    have hsum_X0 : ∑ i : Fin n, ∑ j : Fin n, (X0 i j) ^ 2 =
        t0 ^ 2 + 2 * m * a0 ^ 2 + m * (m - 1) * b0 ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hr0 : ∑ j : Fin n, (X0 z0 j) ^ 2 = t0 ^ 2 + m * a0 ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
        have h1 : ∀ j ∈ Finset.univ.erase z0, (X0 z0 j) ^ 2 = a0 ^ 2 := fun j hj => by
          have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
          rw [hX0_0j (by simp [z0]) hj0]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hX0_00 (by simp [z0]) (by simp [z0])]
      have hri : ∀ i ∈ Finset.univ.erase z0, ∑ j : Fin n, (X0 i j) ^ 2 = a0 ^ 2 + (m - 1) * b0 ^ 2 := fun i hi => by
        have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
        have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
        have h1 : ∀ j ∈ (Finset.univ.erase z0).erase i, (X0 i j) ^ 2 = b0 ^ 2 := fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
          rw [hX0_ij hi0v hj0 hji.symm]
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            hcast_m1, hX0_i0 hi0v (by simp [z0]), hX0_ii hi0v]
        ring
      rw [hr0, Finset.sum_congr rfl hri, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change t0 ^ 2 + m * a0 ^ 2 + m * (a0 ^ 2 + (m - 1) * b0 ^ 2) = _; ring
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (X0 i j - (n : ℝ)⁻¹) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, (X0 i j) ^ 2) - 1 := by
      have h1 : ∀ i j : Fin n, (X0 i j - (n : ℝ)⁻¹) ^ 2 =
          (X0 i j) ^ 2 - 2 * (n : ℝ)⁻¹ * X0 i j + ((n : ℝ)⁻¹) ^ 2 := fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hX0_rowsum,
               Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn_ne]; ring
    change ∑ i : Fin n, ∑ j : Fin n, (X0 i j - (n : ℝ)⁻¹) ^ 2 = q
    rw [hexp, hsum_X0]
    have hquad : t0 ^ 2 + 2 * m * a0 ^ 2 + m * (m - 1) * b0 ^ 2 - 1 =
        1 / m - 2 * t0 / m + β * t0 ^ 2 := by
      dsimp [a0, b0, β]; field_simp; ring
    rw [hquad]
    have hlin_t0 : β * t0 = 1 / m := by
      dsimp [β, t0]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hm_ne hm1_ne) hden_ne) hm_ne]
      ring
    dsimp [q]
    have hmul_t0 : β * t0 ^ 2 = t0 / m := by
      calc β * t0 ^ 2 = (β * t0) * t0 := by ring
        _ = (1 / m) * t0 := by rw [hlin_t0]
        _ = t0 / m := by ring
    rw [show 2 * t0 / m = 2 * (t0 / m) by ring, ← hmul_t0]; ring
  -- Compute `frobNormSq (Xstar n - X0) = d^2`!
  have hnorm_diff : frobNormSq (Xstar n - X0) = d ^ 2 := by
    let z0 : Fin n := ⟨0, by omega⟩
    have ha_star : aStar n = (1 - tStar n) / m := by
      have h := (inFace_Xstar hn).2.1 z0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h
      have hr : ∑ j ∈ Finset.univ.erase z0, Xstar n z0 j = m * aStar n := by
        have ht : ∀ j ∈ Finset.univ.erase z0, Xstar n z0 j = aStar n := fun j hj => by
          have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
          exact Xstar_0j (by simp [z0]) hj0
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Xstar_00 (by simp [z0]) (by simp [z0]), hr] at h
      field_simp; linarith
    have hb_star : bStar n = (m - 1 + tStar n) / (m * (m - 1)) := by
      let z1 : Fin n := ⟨1, by omega⟩
      have h10 : z1 ≠ z0 := by intro hEq; have := congrArg Fin.val hEq; simp [z1, z0] at this
      have h := (inFace_Xstar hn).2.1 z1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ z1⟩)] at h
      have hr : ∑ j ∈ (Finset.univ.erase z0).erase z1, Xstar n z1 j = (m - 1) * bStar n := by
        have ht : ∀ j ∈ (Finset.univ.erase z0).erase z1, Xstar n z1 j = bStar n := fun j hj => by
          have hj1 : j ≠ z1 := (Finset.mem_erase.mp hj).1
          have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
          exact Xstar_ij (by simp [z1]) hj0 hj1.symm
        rw [Finset.sum_congr rfl ht, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_m1]
      rw [Xstar_i0 (by simp [z1]) (by simp [z0]), Xstar_ii (by simp [z1]), zero_add, hr, ha_star] at h
      field_simp at h ⊢; linarith
    unfold frobNormSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hr0 : ∑ j : Fin n, ((Xstar n - X0) z0 j) ^ 2 = (tStar n - t0) ^ 2 + m * (aStar n - a0) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have h1 : ∀ j ∈ Finset.univ.erase z0, ((Xstar n - X0) z0 j) ^ 2 = (aStar n - a0) ^ 2 := fun j hj => by
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        rw [Matrix.sub_apply, Xstar_0j (by simp [z0]) hj0, hX0_0j (by simp [z0]) hj0]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Matrix.sub_apply, Xstar_00 (by simp [z0]) (by simp [z0]), hX0_00 (by simp [z0]) (by simp [z0])]
    have hri : ∀ i ∈ Finset.univ.erase z0,
        ∑ j : Fin n, ((Xstar n - X0) i j) ^ 2 = (aStar n - a0) ^ 2 + (m - 1) * (bStar n - b0) ^ 2 := fun i hi => by
      have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
      have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
      have h1 : ∀ j ∈ (Finset.univ.erase z0).erase i, ((Xstar n - X0) i j) ^ 2 = (bStar n - b0) ^ 2 := fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext hv)
        rw [Matrix.sub_apply, Xstar_ij hi0v hj0 hji.symm, hX0_ij hi0v hj0 hji.symm]
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hcast_m1, Matrix.sub_apply, Xstar_i0 hi0v (by simp [z0]), hX0_i0 hi0v (by simp [z0]),
          Matrix.sub_apply, Xstar_ii hi0v, hX0_ii hi0v]
      ring
    rw [hr0, Finset.sum_congr rfl hri, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (tStar n - t0) ^ 2 + m * (aStar n - a0) ^ 2 + m * ((aStar n - a0) ^ 2 + (m - 1) * (bStar n - b0) ^ 2) = d ^ 2
    dsimp [d]; rw [mul_pow, Real.sq_sqrt hβ_pos.le, sq_abs, ha_star, hb_star]
    dsimp [a0, b0, β]
    field_simp; ring
  -- Pythagoras on `X - P = (X0 - P) + (X - X0)` since `X - X0 ∈ InTangent`!
  have hX_X0 : InTangent (X - X0) := by
    have hX0_symm : ∀ i j, X0 i j = X0 j i := fun i j => by
      dsimp [X0]; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj, eq_comm]
    refine ⟨⟨fun i => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hX.2.1 i, hX0_rowsum i, sub_self],
             fun j => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hX.2.2.1 j, show ∑ i, X0 i j = 1 by
               simp_rw [hX0_symm _ j]; exact hX0_rowsum j, sub_self]⟩,
            fun i j hij => by
              have h1 : X i j = 0 := hX.2.2.2 i j hij
              have h2 : X0 i j = 0 := by
                have hne : i = j ∧ i.val ≠ 0 := by
                  by_contra hc; apply hij; by_cases h : i = j
                  · right; by_contra h0; exact hc ⟨h, h0⟩
                  · exact Or.inl h
                rw [hne.1]; exact hX0_ii (hne.1 ▸ hne.2)
              simp only [Matrix.sub_apply, h1, h2, sub_self]⟩
  have hpyth : frobNormSq (X - uniformMat n) = q + frobNormSq (X - X0) := by
    have hsplit : X - uniformMat n = (X0 - uniformMat n) + (X - X0) := by ext i j; simp
    rw [hsplit, ← hnorm_X0]
    unfold frobNormSq
    have h1 : ∀ i j, ((X0 - uniformMat n) i j + (X - X0) i j) ^ 2 =
        ((X0 - uniformMat n) i j) ^ 2 + 2 * ((X0 - uniformMat n) i j * (X - X0) i j) + ((X - X0) i j) ^ 2 :=
      fun _ _ => by ring
    simp_rw [Matrix.add_apply, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ho : ∑ i : Fin n, ∑ j : Fin n, (X0 - uniformMat n) i j * (X - X0) i j = 0 := horth (X - X0) hX_X0
    rw [ho, mul_zero, add_zero]
  have hq_le : q ≤ R ^ 2 := by
    have hnn : 0 ≤ frobNormSq (X - X0) := frobNormSq_nonneg _
    linarith
  have hXX0_le : Real.sqrt (frobNormSq (X - X0)) ≤ Real.sqrt (R ^ 2 - q) :=
    Real.sqrt_le_sqrt (by linarith)
  -- Triangle inequality: `√‖X - Xstar‖² ≤ √‖X - X0‖² + √‖Xstar - X0‖²`!
  have htri : Real.sqrt (frobNormSq (X - Xstar n)) ≤
      Real.sqrt (frobNormSq (X - X0)) + Real.sqrt (frobNormSq (Xstar n - X0)) := by
    have hsq : frobNormSq (X - Xstar n) ≤
        (Real.sqrt (frobNormSq (X - X0)) + Real.sqrt (frobNormSq (Xstar n - X0))) ^ 2 := by
      have hnn1 : 0 ≤ frobNormSq (X - X0) := frobNormSq_nonneg _
      have hnn2 : 0 ≤ frobNormSq (Xstar n - X0) := frobNormSq_nonneg _
      rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      have hdiff : X - Xstar n = (X - X0) - (Xstar n - X0) := by ext i j; simp
      have hexp : frobNormSq (X - Xstar n) =
          frobNormSq (X - X0) - 2 * frobInner (X - X0) (Xstar n - X0) + frobNormSq (Xstar n - X0) := by
        rw [hdiff]; unfold frobNormSq frobInner
        have hsqsub : ∀ i j, ((X - X0) i j - (Xstar n - X0) i j) ^ 2 =
            ((X - X0) i j) ^ 2 - 2 * ((X - X0) i j * (Xstar n - X0) i j) + ((Xstar n - X0) i j) ^ 2 :=
          fun _ _ => by ring
        simp_rw [Matrix.sub_apply]
        have h1 : ∀ i j, (X i j - X0 i j - (Xstar n i j - X0 i j)) ^ 2 =
            (X i j - X0 i j) ^ 2 - 2 * ((X i j - X0 i j) * (Xstar n i j - X0 i j)) + (Xstar n i j - X0 i j) ^ 2 :=
          fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hCS : |frobInner (X - X0) (Xstar n - X0)| ≤
          Real.sqrt (frobNormSq (X - X0)) * Real.sqrt (frobNormSq (Xstar n - X0)) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
          (fun p => (X - X0) p.1 p.2) (fun p => (Xstar n - X0) p.1 p.2)
        have h1 : (frobInner (X - X0) (Xstar n - X0)) ^ 2 ≤ frobNormSq (X - X0) * frobNormSq (Xstar n - X0) := by
          unfold frobInner frobNormSq
          simpa only [Fintype.sum_prod_type] using hcs
        have h2 : (frobInner (X - X0) (Xstar n - X0)) ^ 2 ≤
            (Real.sqrt (frobNormSq (X - X0)) * Real.sqrt (frobNormSq (Xstar n - X0))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]; exact h1
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      have hneg := (abs_le.mp hCS).1
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hd_nn : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [hnorm_diff, Real.sqrt_sq hd_nn] at htri
  exact ⟨hq_le, by linarith⟩

/-- Helper 1 for `inner_ge_21`: parameter bounds `√m * bStar n < vConst` and `√m * s < zConst`. -/
private lemma inner_ge_21_params {n : ℕ} (hn : 21 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : InFace X) (hball : frobNormSq (X - uniformMat n) ≤ (innerRadius n) ^ 2) :
    Real.sqrt ((n - 1 : ℕ) : ℝ) * bStar n < vConst ∧
    Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (frobNormSq (X - Xstar n)) < zConst := by
  let m : ℕ := n - 1
  have hm : 20 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hR_eq : innerRadius n = 27 / (25 * Real.sqrt (m : ℝ)) := by
    unfold innerRadius; simp [show ¬ n ≤ 11 by omega, m]
  have hR_sq : (innerRadius n) ^ 2 = (27 / 25 : ℝ) ^ 2 / (m : ℝ) := by
    rw [hR_eq, div_pow, mul_pow, Real.sq_sqrt hmR.le]; ring
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmb : Real.sqrt (m : ℝ) * bStar n < vConst := by
    have hrow : tStar n + (m : ℝ) * aStar n = 1 := by
      let z0 : Fin n := ⟨0, by omega⟩
      have h := (inFace_Xstar (by omega)).2.1 z0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h
      have hr : ∑ j ∈ Finset.univ.erase z0, Xstar n z0 j = (m : ℝ) * aStar n := by
        have ht : ∀ j ∈ Finset.univ.erase z0, Xstar n z0 j = aStar n := fun j hj => by
          have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
          exact Xstar_0j (by simp [z0]) hj0
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Xstar_00 (by simp [z0]) (by simp [z0]), hr] at h; exact h
    have ht_le : tStar n ≤ 1 / ((m : ℝ) + 1) := by
      have hta : tStar n ≤ aStar n := tStar_le_aStar (n := n) (by omega)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hb_eq : bStar n = ((m : ℝ) - 1 + tStar n) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hrow1 := aStar_add_mul_bStar (n := n) (by omega)
      have hcast : ((n - 2 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : n - 2 + 1 = m := by dsimp [m]; omega
        have : ((n - 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast] at hrow1
      field_simp [hmR.ne', hm1_pos.ne']
      nlinarith [hrow, hrow1]
    have hb_le : bStar n ≤ (1 + 1 / (((m : ℝ) - 1) * ((m : ℝ) + 1))) / (m : ℝ) := by
      rw [hb_eq]
      have h1 : (m : ℝ) - 1 + tStar n ≤ (m : ℝ) - 1 + 1 / ((m : ℝ) + 1) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (mul_nonneg hmR.le hm1_pos.le)
      refine h2.trans_eq ?_
      field_simp [hmR.ne', hm1_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
    have hnum_le : 1 + 1 / (((m : ℝ) - 1) * ((m : ℝ) + 1)) ≤ 1 + 1 / 399 := by
      have h399 : (399 : ℝ) ≤ ((m : ℝ) - 1) * ((m : ℝ) + 1) := by nlinarith
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 399) h399]
    have hsm_ge : Real.sqrt 20 ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm20
    have hmb_le : Real.sqrt (m : ℝ) * bStar n ≤ (1 + 1 / 399) / Real.sqrt 20 := by
      calc Real.sqrt (m : ℝ) * bStar n
          ≤ Real.sqrt (m : ℝ) * ((1 + 1 / 399) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (hb_le.trans (div_le_div_of_nonneg_right hnum_le hmR.le)) hsm_pos.le
        _ = (1 + 1 / 399) / Real.sqrt (m : ℝ) := by
            rw [show (1 + 1 / 399 : ℝ) / (m : ℝ) = (1 + 1 / 399) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) by
              rw [Real.mul_self_sqrt hmR.le]]
            field_simp [hsm_pos.ne']
        _ ≤ (1 + 1 / 399) / Real.sqrt 20 :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsm_ge
    have hlt_v : (1 + 1 / 399 : ℝ) / Real.sqrt 20 < vConst := by
      unfold vConst
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (1 + 1 / 399 : ℝ) ^ 2 < ((9 / 40 : ℝ) * Real.sqrt 20) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 20 by norm_num)]
    linarith
  have hms : Real.sqrt (m : ℝ) * Real.sqrt (frobNormSq (X - Xstar n)) < zConst := by
    rcases frob_sub_Xstar_le_S (by omega) hX hball with ⟨hq_le, hs_le⟩
    set β : ℝ := ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1))
    set t0 : ℝ := ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1)
    set q : ℝ := 1 / (m : ℝ) - β * t0 ^ 2
    set d : ℝ := Real.sqrt β * |tStar n - t0|
    have hden_ne : (m : ℝ) ^ 2 + (m : ℝ) - 1 ≠ 0 := by nlinarith
    have hmq : 1 - 1 / (m : ℝ) < (m : ℝ) * q := by
      have h1 : (m : ℝ) * q = 1 - ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
        dsimp [q, β, t0]
        have hbt : β * t0 = 1 / (m : ℝ) := by
          dsimp [β, t0]
          rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hmR.ne' hm1_pos.ne') hden_ne) hmR.ne']
          ring
        calc (m : ℝ) * (1 / (m : ℝ) - ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) *
                (((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1)) ^ 2)
            = (m : ℝ) * (1 / (m : ℝ) - (β * t0) * t0) := by dsimp [β, t0]; ring
          _ = (m : ℝ) * (1 / (m : ℝ) - (1 / (m : ℝ)) * t0) := by rw [hbt]
          _ = 1 - t0 := by field_simp [hmR.ne']
      rw [h1]
      have hlt : ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1) < 1 / (m : ℝ) := by
        rw [div_lt_div_iff₀ (by nlinarith) hmR]; nlinarith
      linarith
    have hsm_rad : Real.sqrt (m : ℝ) * Real.sqrt ((innerRadius n) ^ 2 - q) < Real.sqrt ((27 / 25 : ℝ) ^ 2 - 1 + 1 / 20) := by
      rw [← Real.sqrt_mul hmR.le]
      refine Real.sqrt_lt_sqrt (mul_nonneg hmR.le (sub_nonneg.mpr hq_le)) ?_
      rw [mul_sub, hR_sq, mul_div_cancel₀ _ hmR.ne']
      have h1m : 1 / (m : ℝ) ≤ 1 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm20
      linarith
    have hdiff_t : |tStar n - t0| = ((m : ℝ) * ((m : ℝ) - 1)) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) := by
      have hd_rec : (numDerangements m : ℝ) = (m : ℝ) * (numDerangements (m - 1) : ℝ) + (-1 : ℝ) ^ m := by
        have h := numDerangements_succ (m - 1)
        have hm' : m - 1 + 1 = m := by omega
        rw [hm'] at h
        have hR : (numDerangements m : ℝ) = ((m - 1 : ℕ) + 1 : ℝ) * (numDerangements (m - 1) : ℝ) - (-1 : ℝ) ^ (m - 1) := by
          exact_mod_cast h
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm'
        have hsign : -((-1 : ℝ) ^ (m - 1)) = (-1 : ℝ) ^ m := by
          conv_rhs => rw [← hm', pow_succ]
          ring
        rw [hcast] at hR; linarith
      have hD_pos : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real (by omega)
      have hsub_eq : tStar n - t0 = -((-1 : ℝ) ^ m * ((m : ℝ) * ((m : ℝ) - 1))) /
          ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) := by
        have hD_eq : (denomD n : ℝ) = (m : ℝ) * (numDerangements m : ℝ) + ((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ) := by
          unfold denomD
          have hcast : ((n - 2 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            have : n - 2 + 1 = m := by dsimp [m]; omega
            have : ((n - 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
            linarith
          have hm1_eq : n - 2 = m - 1 := by dsimp [m]; omega
          push_cast; rw [show n - 1 = m from rfl, ← hm1_eq, hcast]
        have ht_eq : tStar n = (((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ)) / (denomD n : ℝ) := by
          unfold tStar
          have hcast : ((n - 2 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            have : n - 2 + 1 = m := by dsimp [m]; omega
            have : ((n - 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
            linarith
          have hm1_eq : n - 2 = m - 1 := by dsimp [m]; omega
          push_cast; rw [← hm1_eq, hcast]
        rw [ht_eq, eq_div_iff (mul_ne_zero hD_pos.ne' hden_ne)]
        dsimp [t0]
        rw [sub_mul]
        have h1 : (((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ)) / (denomD n : ℝ) *
            ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) =
            (((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ)) * ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hD_pos.ne']
        have h2 : ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1) *
            ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) =
            ((m : ℝ) - 1) * (denomD n : ℝ) := by
          rw [mul_comm (denomD n : ℝ), ← mul_assoc, div_mul_cancel₀ _ hden_ne]
        rw [h1, h2, hD_eq, hd_rec]; ring
      rw [hsub_eq, abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by nlinarith : 0 < (m : ℝ) * ((m : ℝ) - 1)),
          abs_of_pos (by nlinarith : 0 < (denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1))]
    have hD_ge : (m : ℝ) * ((m : ℝ) - 1) * (numDerangements (m - 1) : ℝ) ≤ (denomD n : ℝ) := by
      have h1 : m * (m - 1) * numDerangements (m - 1) ≤ denomD n := by
        unfold denomD
        have h2 : (m - 1) * numDerangements (m - 1) ≤ numDerangements m := numDerangements_ge_mul_pred m (by omega)
        calc m * (m - 1) * numDerangements (m - 1) = m * ((m - 1) * numDerangements (m - 1)) := by ring
          _ ≤ m * numDerangements m := Nat.mul_le_mul_left m h2
          _ ≤ (n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) := Nat.le_add_right _ _
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have : m - 1 + 1 = m := by omega
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
        linarith
      rw [← hcast]; exact_mod_cast h1
    have hdm1_big : (100000 : ℝ) ≤ (numDerangements (m - 1) : ℝ) := by
      have h10 : 10 ≤ m - 1 := by omega
      have hmono : ∀ a b : ℕ, 2 ≤ a → a ≤ b → numDerangements a ≤ numDerangements b := by
        intro a b ha hab
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ k hak ih =>
          calc numDerangements a ≤ numDerangements k := ih
            _ ≤ k * numDerangements k := Nat.le_mul_of_pos_left _ (by omega)
            _ ≤ numDerangements (k + 1) := by
                have := numDerangements_ge_mul_pred (k + 1) (by omega)
                simpa using this
      have hd10 : 100000 ≤ numDerangements 10 := by
        rw [← derFast_eq]; decide
      exact_mod_cast (hd10.trans (hmono 10 (m - 1) (by omega) h10))
    have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith only [hm20]
    have hβ_pos : 0 < β := by dsimp [β]; exact div_pos hden_pos (mul_pos hmR hm1_pos)
    have hβ_lt2 : β < 2 := by
      dsimp [β]; rw [div_lt_iff₀ (mul_pos hmR hm1_pos)]; nlinarith only [hm20]
    have hsm_d : Real.sqrt (m : ℝ) * d < 1 / 10000 := by
      dsimp [d]; rw [hdiff_t]
      have hdm1_pos : (0 : ℝ) < (numDerangements (m - 1) : ℝ) := by linarith only [hdm1_big]
      have h1 : (m : ℝ) * ((m : ℝ) - 1) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) ≤
          1 / ((numDerangements (m - 1) : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)) := by
        rw [div_le_div_iff₀ (mul_pos (denomD_pos_real (by omega)) hden_pos) (mul_pos hdm1_pos hden_pos)]
        have hmul := mul_le_mul_of_nonneg_right hD_ge hden_pos.le
        linarith only [hmul]
      have h2 : Real.sqrt (m : ℝ) * Real.sqrt β * (1 / ((numDerangements (m - 1) : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1))) <
          1 / 10000 := by
        have hsq_m : Real.sqrt (m : ℝ) < (m : ℝ) := by
          have : (m : ℝ) < (m : ℝ) ^ 2 := by nlinarith only [hm20]
          exact (Real.sqrt_lt_sqrt hmR.le this).trans_eq (Real.sqrt_sq hmR.le)
        have hsq_β : Real.sqrt β < 2 :=
          (Real.sqrt_lt_sqrt hβ_pos.le (by linarith only [hβ_lt2] : β < 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
        have hm2 : (m : ℝ) < (m : ℝ) ^ 2 + (m : ℝ) - 1 := by nlinarith only [hm20]
        have hratio : Real.sqrt (m : ℝ) * Real.sqrt β / ((m : ℝ) ^ 2 + (m : ℝ) - 1) < 2 := by
          rw [div_lt_iff₀ hden_pos]
          have hpm := mul_lt_mul hsq_m hsq_β.le (Real.sqrt_pos.mpr hβ_pos) hmR.le
          linarith only [hpm, hm2]
        calc Real.sqrt (m : ℝ) * Real.sqrt β * (1 / ((numDerangements (m - 1) : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)))
            = (Real.sqrt (m : ℝ) * Real.sqrt β / ((m : ℝ) ^ 2 + (m : ℝ) - 1)) / (numDerangements (m - 1) : ℝ) := by
              rw [mul_one_div, mul_comm (numDerangements (m - 1) : ℝ), ← div_div]
          _ < 2 / (numDerangements (m - 1) : ℝ) := div_lt_div_of_pos_right hratio hdm1_pos
          _ ≤ 2 / 100000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdm1_big
          _ < 1 / 10000 := by norm_num
      have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hsm_pos.le (Real.sqrt_nonneg β))
      have hassoc : Real.sqrt (m : ℝ) * (Real.sqrt β *
          ((m : ℝ) * ((m : ℝ) - 1) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1)))) =
          Real.sqrt (m : ℝ) * Real.sqrt β *
          ((m : ℝ) * ((m : ℝ) - 1) / ((denomD n : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) - 1))) := by ring
      linarith only [h2, h3, hassoc]
    have hnum_z : Real.sqrt ((27 / 25 : ℝ) ^ 2 - 1 + 1 / 20) + 1 / 10000 < zConst := by
      unfold zConst
      have hsq : (27 / 25 : ℝ) ^ 2 - 1 + 1 / 20 < (47 / 100 - 1 / 10000 : ℝ) ^ 2 := by norm_num
      have hlt := (Real.sqrt_lt_sqrt (by norm_num) hsq).trans_eq (Real.sqrt_sq (by norm_num))
      linarith only [hlt]
    have hprod_le := mul_le_mul_of_nonneg_left hs_le hsm_pos.le
    rw [mul_add] at hprod_le
    linarith only [hprod_le, hsm_rad, hsm_d, hnum_z]
  exact ⟨hmb, hms⟩

/-- Helper 2 for `inner_ge_21`: numerical upper bound on the finite `Cseq` tail sum (`< 12 / 25`). -/
private lemma inner_ge_21_Csum_lt {n : ℕ} (hn : 21 ≤ n) :
    ∑ k ∈ Finset.Icc 3 n, Cseq k *
      (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2) < 12 / 25 := by
  set x := vConst + zConst
  have hx_val : x = 139 / 200 := by dsimp [x]; unfold vConst zConst; norm_num
  have h1 : ∑ k ∈ Finset.Icc 3 n, Cseq k * ((x ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2) =
      ((∑ k ∈ Finset.range (n + 1), Cseq k * x ^ k) - 1 - Cseq 2 * x ^ 2 -
        ∑ k ∈ Finset.Icc 3 n, Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1))) / zConst ^ 2 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    have hsplit : Finset.range (n + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 n := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega)]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
               Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
               Cseq_zero, Cseq_one, pow_zero, mul_one, zero_mul, zero_add]
    have h2 : (1 + Cseq 2 * x ^ 2 + ∑ k ∈ Finset.Icc 3 n, Cseq k * x ^ k) - 1 - Cseq 2 * x ^ 2 -
        ∑ k ∈ Finset.Icc 3 n, Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1)) =
        ∑ k ∈ Finset.Icc 3 n, (Cseq k * x ^ k - Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1))) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsub_ge : Cseq 3 * (vConst ^ 3 + 3 * zConst * vConst ^ 2) +
      Cseq 4 * (vConst ^ 4 + 4 * zConst * vConst ^ 3) ≤
      ∑ k ∈ Finset.Icc 3 n, Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1)) := by
    have hsub34 : ({3, 4} : Finset ℕ) ⊆ Finset.Icc 3 n := by
      intro k hk; simp at hk; rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub34
      (f := fun k => Cseq k * (vConst ^ k + (k : ℝ) * zConst * vConst ^ (k - 1))) fun k _ _ =>
      mul_nonneg (Cseq_nonneg k) (by unfold vConst zConst; positivity)
    simpa only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
                Nat.cast_ofNat, Nat.reduceSub] using hle
  have hF_lt : ∑ k ∈ Finset.range (n + 1), Cseq k * x ^ k < 11 / 8 := by
    have hux : vConst * x < 1 := by rw [hx_val]; unfold vConst; norm_num
    have hexp := sum_Cseq_pow_le_exp n (by rw [hx_val]; norm_num) hux
    set u := vConst * x
    have hu_val : u = 1251 / 8000 := by dsimp [u]; rw [hx_val]; unfold vConst; norm_num
    have hlog := log_one_sub_le_poly4 (u := u) (by rw [hu_val]; norm_num) (by rw [hu_val]; norm_num)
    have hφ_lt : (Aconst / vConst ^ 2) * (1 / (1 - u) + Real.log (1 - u) - 1) < 7 / 22 := by
      have hstep : 1 / (1 - u) + Real.log (1 - u) - 1 ≤
          1 / (1 - u) + (-u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / 4) - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (a := Aconst / vConst ^ 2) (by unfold Aconst vConst; positivity)
      have hnum : (Aconst / vConst ^ 2) * (1 / (1 - u) + (-u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / 4) - 1) < 7 / 22 := by
        rw [hu_val]; unfold Aconst vConst; norm_num
      linarith
    have hexp_lt : Real.exp (7 / 22 : ℝ) < 11 / 8 := by
      have hbd := Real.exp_bound (x := (7 / 22 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      have hle := (abs_le.mp hbd).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hle
      norm_num at hle
      linarith
    exact hexp.trans_lt ((Real.exp_lt_exp.mpr hφ_lt).trans hexp_lt)
  rw [h1, div_lt_iff₀ (by unfold zConst; positivity)]
  have hC4 := Cseq_four_ge
  have h4nn : 0 ≤ vConst ^ 4 + 4 * zConst * vConst ^ 3 := by unfold vConst zConst; positivity
  have hC4_mul := mul_le_mul_of_nonneg_right hC4 h4nn
  rw [Cseq_two]
  rw [Cseq_three] at hsub_ge
  rw [hx_val] at hF_lt ⊢
  unfold Aconst vConst zConst at hC4_mul hsub_ge ⊢
  linarith [show (11 / 8 : ℝ) - 1 - (21 / 20) / 2 * (139 / 200) ^ 2 -
      ((2 * (21 / 20) * (9 / 40) / 3) * ((9 / 40) ^ 3 + 3 * (47 / 100) * (9 / 40) ^ 2) +
       ((21 / 20) ^ 2 / 8) * ((9 / 40) ^ 4 + 4 * (47 / 100) * (9 / 40) ^ 3)) < (12 / 25) * (47 / 100) ^ 2 by norm_num]

/-- **Inner comparison for `n ≥ 21` (McBee Section 6)**:
For `21 ≤ n` and `InFace X` with `‖X - P‖_F ≤ 27 / (25 * √(n - 1))`, `pStar n ≤ X.permanent`. -/
theorem inner_ge_21 {n : ℕ} (hn : 21 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : InFace X) (hball : frobNormSq (X - uniformMat n) ≤ (innerRadius n) ^ 2) :
    pStar n ≤ X.permanent := by
  let Δ : Matrix (Fin n) (Fin n) ℝ := X - Xstar n
  have hΔ : InTangent Δ := inTangent_sub hX (inFace_Xstar (by omega))
  have hX_eq : X = Xstar n + Δ := by ext i j; simp [Δ]
  set s := Real.sqrt (frobNormSq Δ)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  by_cases hs0 : s = 0
  · have hΔ0 : Δ = 0 := by
      have hf0 : frobNormSq Δ = 0 := by
        have hsq := congrArg (· ^ 2) hs0
        dsimp [s] at hsq
        rw [Real.sq_sqrt (frobNormSq_nonneg Δ)] at hsq
        simpa using hsq
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun c _ => sq_nonneg (Δ r c)).mp hf0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (Δ i c)).mp hi j (Finset.mem_univ j))
    rw [hX_eq, hΔ0, add_zero, permanent_Xstar (by omega)]
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
  let m : ℕ := n - 1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  rcases inner_ge_21_params hn hX hball with ⟨hmb, hms⟩
  have hCsum_lt := inner_ge_21_Csum_lt hn
  -- Now expand `X.permanent / alpha n` and keep `H_2(Δ) ≥ s^2 / 2` minus all `k ≥ 3, j ≥ 2` losses!
  have hexp : X.permanent / alpha n = pStar n / alpha n + Hterm 2 Δ +
      ∑ k ∈ Finset.Icc 3 n, ∑ j ∈ Finset.Icc 2 k,
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k)) := by
    rw [hX_eq, permanent_Xstar_add_div_alpha (by omega) hΔ]
    unfold taylorTerm
    have hswap : ∑ j ∈ Finset.Icc 2 n, ∑ r ∈ Finset.Icc j n,
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
            tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) =
        ∑ r ∈ Finset.Icc 2 n, ∑ j ∈ Finset.Icc 2 r,
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
            tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) := by
      have h1 : ∀ j ∈ Finset.Icc 2 n,
          ∑ r ∈ Finset.Icc j n,
            ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
              tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) =
          ∑ r ∈ Finset.Icc 2 n, if j ≤ r then
            ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
              tInner r (wVec n r) (tApply r (fun t => if t ∈ S then Δ else B0Mat n) (wVec n r)) else 0 := fun j hj => by
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [← Finset.sum_filter]; congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
      rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hswap]
    have hsplit2 : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit2, Finset.sum_insert (by simp)]
    have h2eq : ∑ j ∈ Finset.Icc 2 2, ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard j,
        tInner 2 (wVec n 2) (tApply 2 (fun t => if t ∈ S then Δ else B0Mat n) (wVec n 2)) = Hterm 2 Δ := by
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hcard2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
        ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Finset.eq_univ_of_card S (by simpa using h), fun h => by subst h; simp⟩
      rw [hcard2, Finset.sum_singleton, Hterm_eq_tInner_wVec (by omega) hΔ.1]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [h2eq]; ring
  have hloss : |∑ k ∈ Finset.Icc 3 n, ∑ j ∈ Finset.Icc 2 k,
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| ≤
      s ^ 2 * (∑ k ∈ Finset.Icc 3 n, Cseq k *
        (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2)) := by
    have hB := opBound_B0Mat (n := n) (by omega)
    have hterm : ∀ k ∈ Finset.Icc 3 n,
        |∑ j ∈ Finset.Icc 2 k, ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| ≤
        s ^ 2 * (Cseq k * (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2)) := by
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have h1 : |∑ j ∈ Finset.Icc 2 k, ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
            tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| ≤
          s ^ 2 * ((ckVal n k / (Real.sqrt (m : ℝ)) ^ k) *
            ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
              (Real.sqrt (m : ℝ) * s) ^ (j - 2)) := by
        calc _ ≤ ∑ j ∈ Finset.Icc 2 k, ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
              |tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ j ∈ Finset.Icc 2 k, ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
              (ckVal n k / (m : ℝ)) * s ^ j * (bStar n) ^ (k - j) := by
              refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun S hS => ?_
              have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
              have hSc : S.card = j := (Finset.mem_powersetCard.mp hS).2
              have hb := abs_tInner_slot_bound (by omega) S (by omega) hΔ.1 hB
              rwa [hSc] at hb
          _ = s ^ 2 * ((ckVal n k / (Real.sqrt (m : ℝ)) ^ k) *
                ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
                  (Real.sqrt (m : ℝ) * s) ^ (j - 2)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [mul_pow, mul_pow]
              have hpm : (Real.sqrt (m : ℝ)) ^ k = (m : ℝ) * (Real.sqrt (m : ℝ)) ^ (k - j) * (Real.sqrt (m : ℝ)) ^ (j - 2) := by
                calc (Real.sqrt (m : ℝ)) ^ k
                    = (Real.sqrt (m : ℝ)) ^ 2 * (Real.sqrt (m : ℝ)) ^ (k - j) * (Real.sqrt (m : ℝ)) ^ (j - 2) := by
                      rw [← pow_add, ← pow_add]; congr 1; omega
                  _ = (m : ℝ) * (Real.sqrt (m : ℝ)) ^ (k - j) * (Real.sqrt (m : ℝ)) ^ (j - 2) := by
                      rw [Real.sq_sqrt hmR.le]
              have hps : s ^ j = s ^ 2 * s ^ (j - 2) := by rw [← pow_add, Nat.add_sub_cancel' hj2]
              rw [hpm, hps]
              field_simp [hmR.ne', pow_ne_zero (k - j) hsm_pos.ne', pow_ne_zero (j - 2) hsm_pos.ne']
      have hbin : ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) =
          ((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2 := by
        have hz_ne : zConst ≠ 0 := by unfold zConst; norm_num
        rw [eq_div_iff (pow_ne_zero 2 hz_ne), Finset.sum_mul]
        have hadd := add_pow zConst vConst k
        rw [add_comm zConst vConst] at hadd
        have hsplit : Finset.range (k + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 k := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
        rw [hadd, hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega)]
        simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
                   pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
                   pow_one, Nat.choose_one_right]
        have hterm' : ∀ j ∈ Finset.Icc 2 k,
            (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) * zConst ^ 2 =
            zConst ^ j * vConst ^ (k - j) * (k.choose j : ℝ) := fun j hj => by
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have : zConst ^ (j - 2) * zConst ^ 2 = zConst ^ j := by rw [← pow_add, Nat.sub_add_cancel hj2]
          calc (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) * zConst ^ 2
              = (zConst ^ (j - 2) * zConst ^ 2) * vConst ^ (k - j) * (k.choose j : ℝ) := by ring
            _ = zConst ^ j * vConst ^ (k - j) * (k.choose j : ℝ) := by rw [this]
        rw [Finset.sum_congr rfl hterm']; ring
      have hsum_le : ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
            (Real.sqrt (m : ℝ) * s) ^ (j - 2) ≤
          ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * vConst ^ (k - j) * zConst ^ (j - 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1' : (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) ≤ vConst ^ (k - j) :=
          pow_le_pow_left₀ (mul_nonneg hsm_pos.le hB.1) hmb.le _
        have h2' : (Real.sqrt (m : ℝ) * s) ^ (j - 2) ≤ zConst ^ (j - 2) :=
          pow_le_pow_left₀ (mul_nonneg hsm_pos.le hs_nn) hms.le _
        have hnn1 : 0 ≤ (Real.sqrt (m : ℝ) * s) ^ (j - 2) := pow_nonneg (mul_nonneg hsm_pos.le hs_nn) _
        have hnn2 : 0 ≤ (k.choose j : ℝ) * vConst ^ (k - j) := by unfold vConst; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2' hnn1 hnn2
      have hck_le := ckVal_div_le_Cseq hn k hkn
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 k, (k.choose j : ℝ) * (Real.sqrt (m : ℝ) * bStar n) ^ (k - j) *
          (Real.sqrt (m : ℝ) * s) ^ (j - 2) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hsm_pos.le hB.1) _))
          (pow_nonneg (mul_nonneg hsm_pos.le hs_nn) _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s))
      rw [← hbin]
      exact mul_le_mul hck_le hsum_le hsum_nn (Cseq_nonneg k)
    calc |∑ k ∈ Finset.Icc 3 n, _|
        ≤ ∑ k ∈ Finset.Icc 3 n, |∑ j ∈ Finset.Icc 2 k, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 3 n, s ^ 2 * (Cseq k *
            (((vConst + zConst) ^ k - vConst ^ k - (k : ℝ) * zConst * vConst ^ (k - 1)) / zConst ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = s ^ 2 * _ := (Finset.mul_sum _ _ _).symm
  have hH2 : (1 / 2 : ℝ) * s ^ 2 ≤ Hterm 2 Δ := by
    rw [Hterm, sigma_two hΔ.1]
    have hA2 := Acoeff_two_ge_one (show 2 ≤ n by omega)
    have hsq : frobNormSq Δ = s ^ 2 := (Real.sq_sqrt (frobNormSq_nonneg Δ)).symm
    rw [hsq]; nlinarith
  have hloss_strict : |∑ k ∈ Finset.Icc 3 n, ∑ j ∈ Finset.Icc 2 k,
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          tInner k (wVec n k) (tApply k (fun t => if t ∈ S then Δ else B0Mat n) (wVec n k))| < (12 / 25 : ℝ) * s ^ 2 := by
    have := mul_lt_mul_of_pos_left hCsum_lt (pow_pos hs_pos 2)
    linarith
  have hloss_neg := (abs_lt.mp hloss_strict).1
  have hdiv : pStar n / alpha n < X.permanent / alpha n := by
    rw [hexp]; linarith [pow_pos hs_pos 2]
  exact ((div_lt_div_iff_of_pos_right (alpha_pos (by omega))).mp hdiv).le

end BrualdiH3

theorem OMA.solution : OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1.H3 := by
  intro n hn X hX hball
  have hRsq : BrualdiH3.frobNormSq (X - BrualdiH3.uniformMat n) ≤ (BrualdiH3.innerRadius n) ^ 2 := by
    have hR : BrualdiH3.innerRadius n = (27 : ℝ) / (25 * Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
      unfold BrualdiH3.innerRadius; rw [if_neg (by omega)]
    have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    rw [hR, div_pow, mul_pow, Real.sq_sqrt hm.le]
    change (∑ i, ∑ j, (X i j - (n : ℝ)⁻¹) ^ 2) ≤ _
    linarith
  change BrualdiH3.pStar n ≤ X.permanent
  exact BrualdiH3.inner_ge_21 hn hX hRsq
