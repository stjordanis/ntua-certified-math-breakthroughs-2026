import OMAReductions.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace BrualdiH4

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

/-! ### 2. Kernel-reducible exact rationals `QPair`, `fastSqrt`, and fast combinatorics -/

/-- Pure `ℤ × ℕ` rational (`n / d`, `d > 0`), 100% kernel-reducible by `decide` (ZERO `fastGcd`!). -/
structure QPair where
  n : ℤ
  d : ℕ
  deriving DecidableEq

def bitLenAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, x, acc =>
    if x == 0 then acc
    else if x >= 18446744073709551616 then bitLenAux f (x / 18446744073709551616) (acc + 64)
    else if x >= 65536 then bitLenAux f (x / 65536) (acc + 16)
    else bitLenAux f (x / 2) (acc + 1)

def newtonStep : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, x, g =>
    if g == 0 then 0
    else
      let g' := (g + x / g) / 2
      if g' >= g then g else newtonStep f x g'

def fastSqrt (x : ℕ) : ℕ :=
  if x ≤ 1 then x
  else
    let bl := bitLenAux 40 x 0
    newtonStep 30 x (2 ^ ((bl + 1) / 2))

namespace QPair

def norm (n : ℤ) (d : ℕ) : QPair := ⟨n, d⟩
def ofNat (m : ℕ) : QPair := ⟨(m : ℤ), 1⟩
def ofInt (z : ℤ) : QPair := ⟨z, 1⟩
def zero : QPair := ⟨0, 1⟩
def one : QPair := ⟨1, 1⟩
def add (a b : QPair) : QPair := ⟨a.n * (b.d : ℤ) + b.n * (a.d : ℤ), a.d * b.d⟩
def sub (a b : QPair) : QPair := ⟨a.n * (b.d : ℤ) - b.n * (a.d : ℤ), a.d * b.d⟩
def neg (a : QPair) : QPair := ⟨-a.n, a.d⟩
def mul (a b : QPair) : QPair := ⟨a.n * b.n, a.d * b.d⟩
def div (a b : QPair) : QPair :=
  if b.n < 0 then ⟨-a.n * (b.d : ℤ), a.d * b.n.natAbs⟩
  else ⟨a.n * (b.d : ℤ), a.d * b.n.natAbs⟩
def pow (a : QPair) (k : ℕ) : QPair := ⟨a.n ^ k, a.d ^ k⟩
def abs (a : QPair) : QPair := ⟨(a.n.natAbs : ℤ), a.d⟩
def lt (a b : QPair) : Bool := decide (a.n * (b.d : ℤ) < b.n * (a.d : ℤ))
def le (a b : QPair) : Bool := decide (a.n * (b.d : ℤ) ≤ b.n * (a.d : ℤ))
def qmin (a b : QPair) : QPair := if a.le b then a else b
def qmax (a b : QPair) : QPair := if a.le b then b else a
noncomputable def toReal (q : QPair) : ℝ := (q.n : ℝ) / (q.d : ℝ)
def Pos (q : QPair) : Prop := 0 < q.d

lemma zero_pos : zero.Pos := Nat.zero_lt_one
lemma one_pos : one.Pos := Nat.zero_lt_one
lemma ofNat_pos (m : ℕ) : (ofNat m).Pos := Nat.zero_lt_one
lemma ofInt_pos (z : ℤ) : (ofInt z).Pos := Nat.zero_lt_one
@[simp] lemma zero_toReal : zero.toReal = 0 := by simp [zero, toReal]
@[simp] lemma one_toReal : one.toReal = 1 := by simp [one, toReal]
@[simp] lemma ofNat_toReal (m : ℕ) : (ofNat m).toReal = (m : ℝ) := by simp [ofNat, toReal]
@[simp] lemma ofInt_toReal (z : ℤ) : (ofInt z).toReal = (z : ℝ) := by simp [ofInt, toReal]

lemma norm_pos (n : ℤ) {d : ℕ} (hd : 0 < d) : (norm n d).Pos := hd
lemma norm_toReal (n : ℤ) {d : ℕ} (_hd : 0 < d) : (norm n d).toReal = (n : ℝ) / (d : ℝ) := rfl

lemma add_pos {a b : QPair} (ha : a.Pos) (hb : b.Pos) : (a.add b).Pos := Nat.mul_pos ha hb

lemma add_toReal {a b : QPair} (ha : a.Pos) (hb : b.Pos) :
    (a.add b).toReal = a.toReal + b.toReal := by
  unfold add toReal
  have ha' : (a.d : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.d : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast; field_simp [ha', hb']

lemma sub_pos {a b : QPair} (ha : a.Pos) (hb : b.Pos) : (a.sub b).Pos := Nat.mul_pos ha hb

lemma sub_toReal {a b : QPair} (ha : a.Pos) (hb : b.Pos) :
    (a.sub b).toReal = a.toReal - b.toReal := by
  unfold sub toReal
  have ha' : (a.d : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.d : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast; field_simp [ha', hb']

lemma mul_pos {a b : QPair} (ha : a.Pos) (hb : b.Pos) : (a.mul b).Pos := Nat.mul_pos ha hb

lemma mul_toReal {a b : QPair} (_ha : a.Pos) (_hb : b.Pos) :
    (a.mul b).toReal = a.toReal * b.toReal := by
  unfold mul toReal; push_cast; ring

lemma div_pos {a b : QPair} (ha : a.Pos) (hbn : b.n ≠ 0) : (a.div b).Pos := by
  unfold div; split_ifs <;> exact Nat.mul_pos ha (Int.natAbs_pos.mpr hbn)

lemma div_toReal {a b : QPair} (ha : a.Pos) (hb : b.Pos) (hbn : b.n ≠ 0) :
    (a.div b).toReal = a.toReal / b.toReal := by
  unfold div toReal
  have ha' : (a.d : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.d : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbnR : (b.n : ℝ) ≠ 0 := by exact_mod_cast hbn
  split_ifs with hneg
  · have hZ : (b.n.natAbs : ℤ) = -b.n := Int.ofNat_natAbs_of_nonpos hneg.le
    have habs : (b.n.natAbs : ℝ) = -(b.n : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hZ; simpa using this
    dsimp only; push_cast; rw [habs]; field_simp [ha', hb', hbnR]
  · have hZ : (b.n.natAbs : ℤ) = b.n := Int.natAbs_of_nonneg (not_lt.mp hneg)
    have habs : (b.n.natAbs : ℝ) = (b.n : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hZ; simpa using this
    dsimp only; push_cast; rw [habs]; field_simp [ha', hb', hbnR]

lemma pow_pos {a : QPair} (ha : a.Pos) (k : ℕ) : (a.pow k).Pos := _root_.pow_pos ha k

lemma pow_toReal (a : QPair) (k : ℕ) : (a.pow k).toReal = a.toReal ^ k := by
  unfold pow toReal; push_cast; rw [div_pow]

lemma abs_pos {a : QPair} (ha : a.Pos) : a.abs.Pos := ha

lemma abs_toReal {a : QPair} (ha : a.Pos) : a.abs.toReal = |a.toReal| := by
  unfold abs toReal
  have hd : (0 : ℝ) < (a.d : ℝ) := by exact_mod_cast ha
  rw [abs_div, abs_of_pos hd]
  congr 1; exact_mod_cast (Int.cast_abs (a := a.n)).symm

lemma lt_real {a b : QPair} (ha : a.Pos) (hb : b.Pos) (h : a.lt b = true) :
    a.toReal < b.toReal := by
  unfold lt at h
  have hZ : a.n * (b.d : ℤ) < b.n * (a.d : ℤ) := of_decide_eq_true h
  have hR : (a.n : ℝ) * (b.d : ℝ) < (b.n : ℝ) * (a.d : ℝ) := by exact_mod_cast hZ
  unfold toReal
  rwa [div_lt_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]

lemma le_iff_real {a b : QPair} (ha : a.Pos) (hb : b.Pos) :
    a.le b = true ↔ a.toReal ≤ b.toReal := by
  unfold le toReal
  rw [decide_eq_true_iff, div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

lemma qmin_pos {a b : QPair} (ha : a.Pos) (hb : b.Pos) : (a.qmin b).Pos := by
  unfold qmin; split_ifs <;> assumption

lemma qmin_toReal {a b : QPair} (ha : a.Pos) (hb : b.Pos) :
    (a.qmin b).toReal = min a.toReal b.toReal := by
  unfold qmin; split_ifs with h
  · exact (min_eq_left ((le_iff_real ha hb).mp h)).symm
  · have hgt : b.toReal ≤ a.toReal := le_of_not_ge (fun hle => h ((le_iff_real ha hb).mpr hle))
    exact (min_eq_right hgt).symm

lemma qmax_pos {a b : QPair} (ha : a.Pos) (hb : b.Pos) : (a.qmax b).Pos := by
  unfold qmax; split_ifs <;> assumption

lemma qmax_toReal {a b : QPair} (ha : a.Pos) (hb : b.Pos) :
    (a.qmax b).toReal = max a.toReal b.toReal := by
  unfold qmax; split_ifs with h
  · exact (max_eq_right ((le_iff_real ha hb).mp h)).symm
  · have hgt : b.toReal ≤ a.toReal := le_of_not_ge (fun hle => h ((le_iff_real ha hb).mpr hle))
    exact (max_eq_left hgt).symm

end QPair

/-- Exact integer numerator `t` such that `√(q.toReal) ≤ t / prec`. -/
def upperSqrtNum (q : QPair) (prec : ℕ) : ℕ :=
  if q.n ≤ 0 then 0
  else
    let num := q.n.natAbs * prec * prec
    let den := q.d
    let t0 := fastSqrt ((num + den - 1) / den)
    if num ≤ t0 * t0 * den then t0
    else if num ≤ (t0 + 1) * (t0 + 1) * den then t0 + 1
    else num + 1

def upperSqrtQP (q : QPair) (prec : ℕ) : QPair := ⟨(upperSqrtNum q prec : ℤ), prec⟩

lemma upperSqrtQP_pos (q : QPair) {prec : ℕ} (hprec : 0 < prec) : (upperSqrtQP q prec).Pos := hprec

lemma upperSqrtNum_spec {q : QPair} (hq_pos : q.Pos) (hq_nn : 0 ≤ q.toReal) {prec : ℕ} (hprec : 0 < prec) :
    Real.sqrt q.toReal ≤ (upperSqrtNum q prec : ℝ) / (prec : ℝ) := by
  unfold upperSqrtNum
  by_cases hqn : q.n ≤ 0
  · simp only [hqn, ↓reduceIte, Nat.cast_zero, zero_div]
    have hdR : (0 : ℝ) < (q.d : ℝ) := by exact_mod_cast hq_pos
    have hq0 : q.toReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hqn) hdR.le
    rw [le_antisymm hq0 hq_nn, Real.sqrt_zero]
  · simp only [hqn, ↓reduceIte]
    have hnum_pos : 0 < q.n := lt_of_not_ge hqn
    have hden_pos : 0 < q.d := hq_pos
    set num := q.n.natAbs * prec * prec
    set den := q.d
    set t0 := fastSqrt ((num + den - 1) / den)
    set t :=
      if num ≤ t0 * t0 * den then t0
      else if num ≤ (t0 + 1) * (t0 + 1) * den then t0 + 1
      else num + 1
    have ht_sq : num ≤ t * t * den := by
      dsimp [t]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · have hden1 : 1 ≤ den := hden_pos
        nlinarith
    have hq_cast : q.toReal = (q.n.natAbs : ℝ) / (den : ℝ) := by
      unfold QPair.toReal
      have hZ : (q.n.natAbs : ℤ) = q.n := Int.natAbs_of_nonneg hnum_pos.le
      have hR : (q.n.natAbs : ℝ) = (q.n : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hZ; simpa using this
      rw [hR]
    have hprecR : (0 : ℝ) < (prec : ℝ) := by exact_mod_cast hprec
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
    have hreal_sq : q.toReal ≤ ((t : ℝ) / (prec : ℝ)) ^ 2 := by
      rw [hq_cast, div_pow, div_le_div_iff₀ hdenR (pow_pos hprecR 2)]
      have htR : (num : ℝ) ≤ (t : ℝ) * (t : ℝ) * (den : ℝ) := by exact_mod_cast ht_sq
      dsimp [num] at htR; push_cast at htR; linarith
    calc Real.sqrt q.toReal ≤ Real.sqrt (((t : ℝ) / (prec : ℝ)) ^ 2) := Real.sqrt_le_sqrt hreal_sq
      _ = (t : ℝ) / (prec : ℝ) := Real.sqrt_sq (by positivity)

lemma upperSqrtQP_spec {q : QPair} (hq_pos : q.Pos) (hq_nn : 0 ≤ q.toReal) {prec : ℕ} (hprec : 0 < prec) :
    Real.sqrt q.toReal ≤ (upperSqrtQP q prec).toReal := by
  unfold upperSqrtQP QPair.toReal; push_cast; exact upperSqrtNum_spec hq_pos hq_nn hprec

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

/-- Falling factorial `n * (n - 1) * ... * (n - k + 1)` (avoids `n!` blowup in `AcoeffQ`). -/
def descFact : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => descFact n k * (n - k)

lemma descFact_mul_factorial {n k : ℕ} (hkn : k ≤ n) : descFact n k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp [descFact]
  | succ k ih =>
    have hk : k ≤ n := by omega
    rw [descFact, mul_assoc]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
      conv_rhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    rw [hfac, ih hk]

lemma descFact_pos {n k : ℕ} (hkn : k ≤ n) : 0 < descFact n k := by
  have h := descFact_mul_factorial hkn
  by_contra h0; have : descFact n k = 0 := by omega
  rw [this, zero_mul] at h
  exact (Nat.factorial_pos n).ne h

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

/-! ### 0. True-strict call-by-name WHNF sequencers & folds (`sNat`, `sInt`, `foldlInt`, `foldlNat`) -/

private def sNat {α : Type} (m : ℕ) (k : ℕ → α) : α :=
  match m with
  | 0 => k 0
  | n + 1 => k (n + 1)

private def sInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat 0 => k 0
  | Int.ofNat (n + 1) => k (Int.ofNat (n + 1))
  | Int.negSucc 0 => k (Int.negSucc 0)
  | Int.negSucc (n + 1) => k (Int.negSucc (n + 1))

private lemma sNat_eq {α : Type} (m : ℕ) (k : ℕ → α) : sNat m k = k m := by
  cases m <;> rfl

private lemma sInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : sInt z k = k z := by
  cases z with
  | ofNat m => cases m <;> rfl
  | negSucc m => cases m <;> rfl

private def foldlInt {α : Type} (f : ℤ → α → ℤ) : ℤ → List α → ℤ
  | acc, [] => acc
  | acc, x :: xs => sInt (f acc x) fun acc' => foldlInt f acc' xs

private lemma foldlInt_eq {α : Type} (f : ℤ → α → ℤ) (init : ℤ) (L : List α) :
    foldlInt f init L = L.foldl f init := by
  induction L generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [foldlInt, sInt_eq, List.foldl_cons, ih]

private def foldlNat {α : Type} (f : ℕ → α → ℕ) : ℕ → List α → ℕ
  | acc, [] => acc
  | acc, x :: xs => sNat (f acc x) fun acc' => foldlNat f acc' xs

private lemma foldlNat_eq {α : Type} (f : ℕ → α → ℕ) (init : ℕ) (L : List α) :
    foldlNat f init L = L.foldl f init := by
  induction L generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [foldlNat, sNat_eq, List.foldl_cons, ih]

/-! ### 1. Submatrix permanents and minor-permanent Taylor expansion -/

noncomputable def subPerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)) : ℝ :=
  ∑ e : J ≃ I, ∏ j : J, A (e j).1 j.1

lemma subPerm_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)) :
    subPerm Aᵀ I J = subPerm A J I := by
  unfold subPerm
  let eSym : (J ≃ I) ≃ (I ≃ J) :=
    { toFun := Equiv.symm, invFun := Equiv.symm, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine Fintype.sum_equiv eSym _ _ fun e => ?_
  change ∏ j : J, A j.1 (e j).1 = ∏ i : I, A (e.symm i).1 i.1
  rw [← Equiv.prod_comp e (fun i : I => A (e.symm i).1 i.1)]
  refine Finset.prod_congr rfl fun j _ => by simp

lemma subPerm_perm_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (π : Perm (Fin n))
    (I J : Finset (Fin n)) :
    subPerm (fun i j => A (π i) (π j)) I J = subPerm A (I.image π) (J.image π) := by
  unfold subPerm
  let eI : I ≃ (I.image π) :=
    { toFun := fun x => ⟨π x.1, Finset.mem_image_of_mem π x.2⟩
      invFun := fun y => ⟨π.symm y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hEq⟩
        have : π.symm y.1 = x := by rw [← hEq, Equiv.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
  let eJ : J ≃ (J.image π) :=
    { toFun := fun x => ⟨π x.1, Finset.mem_image_of_mem π x.2⟩
      invFun := fun y => ⟨π.symm y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hEq⟩
        have : π.symm y.1 = x := by rw [← hEq, Equiv.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
  let eBij : (J ≃ I) ≃ ((J.image π) ≃ (I.image π)) :=
    { toFun := fun e => (eJ.symm.trans e).trans eI
      invFun := fun f => (eJ.trans f).trans eI.symm
      left_inv := fun e => Equiv.ext fun j => by simp
      right_inv := fun f => Equiv.ext fun j => by simp }
  refine Fintype.sum_equiv eBij _ _ fun e => ?_
  rw [← Equiv.prod_comp eJ]
  refine Finset.prod_congr rfl fun j _ => by simp [eBij, eI, eJ]

lemma permanent_add_smul_eq_minor_sum {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    (A + x • V).permanent =
      ∑ k ∈ Finset.range (n + 1), x ^ k *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            subPerm A Iᶜ Jᶜ * subPerm V I J := by
  unfold Matrix.permanent
  have hexp : ∀ σ : Perm (Fin n),
      ∏ j : Fin n, (A + x • V) (σ j) j =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        x ^ J.card * (∏ j ∈ Jᶜ, A (σ j) j) * (∏ j ∈ J, V (σ j) j) := fun σ => by
    have h1 : ∀ j : Fin n, (A + x • V) (σ j) j = x * V (σ j) j + A (σ j) j := fun j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [h1]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.compl_eq_univ_sdiff]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hpart : (Finset.univ : Finset (Fin n)).powerset =
      (Finset.range (n + 1)).biUnion (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext J; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
                      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨J.card, Nat.lt_succ_of_le (by simpa using J.card_le_univ), rfl⟩
  rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro J h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJc : J.card = k := (Finset.mem_powersetCard.mp hJ).2
  rw [hJc]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  -- Partition `σ : Perm (Fin n)` by `I = J.image σ ∈ univ.powersetCard k`!
  have hpartσ : (Finset.univ : Finset (Perm (Fin n))) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
        (fun I => Finset.univ.filter (fun σ : Perm (Fin n) => J.image σ = I)) := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
                      Finset.subset_univ, true_and, true_iff]
    exact ⟨J.image σ, (Finset.card_image_of_injective J σ.injective).trans hJc, rfl⟩
  rw [hpartσ, Finset.sum_biUnion (fun I₁ _ I₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro σ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
  refine Finset.sum_congr rfl fun I _ => ?_
  -- Biject `{σ | J.image σ = I}` with `(Jᶜ ≃ Iᶜ) × (J ≃ I)`!
  unfold subPerm
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij
    (fun σ hσ =>
      let hIm := (Finset.mem_filter.mp hσ).2
      let e1 : J ≃ I :=
        { toFun := fun ⟨j, hj⟩ => ⟨σ j, hIm ▸ Finset.mem_image_of_mem σ hj⟩
          invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, by
            rw [← hIm] at hi; rcases Finset.mem_image.mp hi with ⟨j, hj, hEq⟩
            have : σ.symm i = j := by rw [← hEq, Equiv.symm_apply_apply]
            rwa [this]⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i) }
      let e2 : ↥Jᶜ ≃ ↥Iᶜ :=
        { toFun := fun ⟨j, hj⟩ => ⟨σ j, Finset.mem_compl.mpr fun hmem => by
            rw [← hIm] at hmem; rcases Finset.mem_image.mp hmem with ⟨j', hj', hEq⟩
            exact (Finset.mem_compl.mp hj) ((σ.injective hEq) ▸ hj')⟩
          invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, Finset.mem_compl.mpr fun hmem => by
            have h1 : i ∈ I := by
              rw [← hIm]; exact Finset.mem_image.mpr ⟨σ.symm i, hmem, σ.apply_symm_apply i⟩
            exact (Finset.mem_compl.mp hi) h1⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i) }
      (e2, e1))
    (fun _ _ => Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ hEq => Equiv.ext fun j => by
      by_cases hj : j ∈ J
      · exact congrArg (fun p : (↥Jᶜ ≃ ↥Iᶜ) × (↥J ≃ ↥I) => (p.2 ⟨j, hj⟩).1) hEq
      · exact congrArg (fun p : (↥Jᶜ ≃ ↥Iᶜ) × (↥J ≃ ↥I) => (p.1 ⟨j, Finset.mem_compl.mpr hj⟩).1) hEq)
    (fun ⟨e2, e1⟩ _ => by
      let σ : Perm (Fin n) :=
        { toFun := fun j => if hj : j ∈ J then (e1 ⟨j, hj⟩).1 else (e2 ⟨j, Finset.mem_compl.mpr hj⟩).1
          invFun := fun i => if hi : i ∈ I then (e1.symm ⟨i, hi⟩).1 else (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).1
          left_inv := fun j => by
            by_cases hj : j ∈ J
            · simp [hj, (e1 ⟨j, hj⟩).2]
            · have h2 : (e2 ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ I := Finset.mem_compl.mp (e2 ⟨j, _⟩).2
              simp [hj, h2]
          right_inv := fun i => by
            by_cases hi : i ∈ I
            · simp [hi, (e1.symm ⟨i, hi⟩).2]
            · have h2 : (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ J := Finset.mem_compl.mp (e2.symm ⟨i, _⟩).2
              simp [hi, h2] }
      have hIm : J.image σ = I := by
        ext i; simp only [Finset.mem_image]
        constructor
        · rintro ⟨j, hj, rfl⟩; simp [σ, hj, (e1 ⟨j, hj⟩).2]
        · intro hi; refine ⟨(e1.symm ⟨i, hi⟩).1, (e1.symm ⟨i, hi⟩).2, ?_⟩
          simp [σ, (e1.symm ⟨i, hi⟩).2]
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIm⟩, Prod.ext (Equiv.ext fun ⟨j, hj⟩ => Subtype.ext ?_) (Equiv.ext fun ⟨j, hj⟩ => Subtype.ext ?_)⟩
      · simp only [σ, Equiv.coe_fn_mk, Finset.mem_compl.mp hj, ↓reduceDIte]
      · simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte])
    (fun σ _ => by
      dsimp only
      rw [← Finset.prod_coe_sort Jᶜ (fun j => A (σ j) j), ← Finset.prod_coe_sort J (fun j => V (σ j) j)]
      rfl)

lemma taylorTerm_eq_minor_sum {n k : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : ZeroMargins V) :
    taylorTerm n k V = (alpha n)⁻¹ *
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          subPerm (Xstar n) Iᶜ Jᶜ * subPerm V I J := by
  let P1 : ℝ[X] := ∑ j ∈ Finset.range (n + 1), Polynomial.C (taylorTerm n j V) * Polynomial.X ^ j
  let P2 : ℝ[X] := ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((alpha n)⁻¹ *
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          subPerm (Xstar n) Iᶜ Jᶜ * subPerm V I J) * Polynomial.X ^ j
  have heval : ∀ x : ℝ, P1.eval x = P2.eval x := fun x => by
    have h1 := permanent_Xstar_add_smul_div_alpha hn hV x
    have h2 := congrArg (· / alpha n) (permanent_add_smul_eq_minor_sum (Xstar n) V x)
    dsimp [P1, P2]
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    have hl : (∑ j ∈ Finset.range (n + 1), (Polynomial.C (taylorTerm n j V) * Polynomial.X ^ j).eval x) =
        ∑ j ∈ Finset.range (n + 1), x ^ j * taylorTerm n j V := by
      refine Finset.sum_congr rfl fun j _ => by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    have hr : (∑ j ∈ Finset.range (n + 1),
        (Polynomial.C ((alpha n)⁻¹ * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard j, subPerm (Xstar n) Iᶜ Jᶜ * subPerm V I J) *
          Polynomial.X ^ j).eval x) =
        (∑ j ∈ Finset.range (n + 1), x ^ j * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard j, subPerm (Xstar n) Iᶜ Jᶜ * subPerm V I J) / alpha n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [div_eq_inv_mul]; ring
    rw [hl, hr, ← h1, ← h2]
  have hpoly : P1 = P2 := Polynomial.funext heval
  have hc := congrArg (fun p : ℝ[X] => p.coeff k) hpoly
  dsimp [P1, P2] at hc
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at hc
  simp_rw [Polynomial.coeff_C_mul_X_pow] at hc
  rwa [Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)),
       if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))] at hc

/-- Quadratic bilinear form `L_2(V, U)` from Eq. (5.5). -/
noncomputable def L2Form (n : ℕ) (V U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (2 * alpha n)⁻¹ *
    ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i,
      ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
        V i j * U r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ

lemma taylorTerm_two_eq_L2 {n : ℕ} (hn : 4 ≤ n) {V : Matrix (Fin n) (Fin n) ℝ} (hV : ZeroMargins V) :
    taylorTerm n 2 V = L2Form n V V := by
  rw [taylorTerm_eq_minor_sum hn (by omega) hV]
  unfold L2Form
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpair : ∀ (f : Finset (Fin n) → ℝ),
      ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, f {i, r} =
      2 * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, f I := by
    intro f
    have hpart : (Finset.univ.sigma fun i : Fin n => Finset.univ.erase i) =
        ((Finset.univ : Finset (Fin n)).powersetCard 2).biUnion
          (fun I => (Finset.univ.sigma fun i : Fin n => Finset.univ.erase i).filter fun p => ({p.1, p.2} : Finset (Fin n)) = I) := by
      ext ⟨i, r⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true, Finset.mem_biUnion,
                 Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_filter]
      constructor
      · intro hri; exact ⟨{i, r}, Finset.card_pair hri.symm, hri, rfl⟩
      · rintro ⟨_, _, hri, _⟩; exact hri
    rw [Finset.sum_sigma', hpart, Finset.sum_biUnion (fun I₁ _ I₂ _ hne => by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIc : I.card = 2 := (Finset.mem_powersetCard.mp hI).2
    rcases Finset.card_eq_two.mp hIc with ⟨a, b, hab, rfl⟩
    have hfilt : ((Finset.univ.sigma fun i : Fin n => Finset.univ.erase i).filter fun p => ({p.1, p.2} : Finset (Fin n)) = {a, b}) =
        ({⟨a, b⟩, ⟨b, a⟩} : Finset (Sigma fun _ : Fin n => Fin n)) := by
      ext ⟨i, r⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true,
                 Finset.mem_insert, Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq]
      constructor
      · rintro ⟨hri, hEq⟩
        have hi : i ∈ ({a, b} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self i {r}
        have hr : r ∈ ({a, b} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hr
        rcases hi with rfl | rfl <;> rcases hr with rfl | rfl
        · exact absurd rfl hri
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hri
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab.symm, rfl⟩
        · exact ⟨hab, Finset.pair_comm _ _⟩
    rw [hfilt, Finset.sum_pair (by intro h; have := congrArg Sigma.fst h; exact hab this)]
    simp [Finset.pair_comm]; ring
  -- Evaluate `subPerm V {a, b} {c, d}` explicitly:
  have hsub2 : ∀ {a b c d : Fin n}, a ≠ b → c ≠ d →
      subPerm V {a, b} {c, d} = V a c * V b d + V b c * V a d := by
    intro a b c d hab hcd
    let e1 : ({c, d} : Finset (Fin n)) ≃ ({a, b} : Finset (Fin n)) :=
      { toFun := fun x => if x.1 = c then ⟨a, by simp⟩ else ⟨b, by simp⟩
        invFun := fun y => if y.1 = a then ⟨c, by simp⟩ else ⟨d, by simp⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [Ne.symm hcd, Ne.symm hab])
        right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp
          · simp [Ne.symm hab, Ne.symm hcd]) }
    let e2 : ({c, d} : Finset (Fin n)) ≃ ({a, b} : Finset (Fin n)) :=
      { toFun := fun x => if x.1 = c then ⟨b, by simp⟩ else ⟨a, by simp⟩
        invFun := fun y => if y.1 = b then ⟨c, by simp⟩ else ⟨d, by simp⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [Ne.symm hcd, hab])
        right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp [hab, Ne.symm hcd]
          · simp) }
    have huniv : (Finset.univ : Finset (({c, d} : Finset (Fin n)) ≃ ({a, b} : Finset (Fin n)))) = {e1, e2} := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hc_mem : (e ⟨c, by simp⟩).1 ∈ ({a, b} : Finset (Fin n)) := (e ⟨c, by simp⟩).2
      have hd_mem : (e ⟨d, by simp⟩).1 ∈ ({a, b} : Finset (Fin n)) := (e ⟨d, by simp⟩).2
      have hne : (e ⟨c, by simp⟩).1 ≠ (e ⟨d, by simp⟩).1 := fun h => hcd (congrArg Subtype.val (e.injective (Subtype.ext h)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem
      rcases hc_mem with hc | hc <;> rcases hd_mem with hd | hd
      · exact absurd (hc.trans hd.symm) hne
      · left; refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simpa [e1] using hc
        · simpa [e1, Ne.symm hcd] using hd
      · right; refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simpa [e2] using hc
        · simpa [e2, Ne.symm hcd] using hd
      · exact absurd (hc.trans hd.symm) hne
    unfold subPerm
    rw [huniv, Finset.sum_pair (by intro h; have := congrArg (fun f => (f ⟨c, by simp⟩).1) h; simp [e1, e2] at this; exact hab this)]
    have hcdU : (Finset.univ : Finset ({c, d} : Finset (Fin n))) = {⟨c, by simp⟩, ⟨d, by simp⟩} := by
      ext ⟨x, hx⟩; simp at hx; rcases hx with rfl | rfl <;> simp
    rw [hcdU, Finset.prod_pair (by intro h; exact hcd (congrArg Subtype.val h)),
        Finset.prod_pair (by intro h; exact hcd (congrArg Subtype.val h))]
    simp [e1, e2, Ne.symm hcd]
  -- Now compare the two sums directly!
  have hsum_eq :
      ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
        V i j * V r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
      2 * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          subPerm (Xstar n) Iᶜ Jᶜ * subPerm V I J := by
    have hsym_J : ∀ i : Fin n, ∀ r ∈ Finset.univ.erase i,
        ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
          V i j * V r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ Jᶜ * subPerm V {i, r} J := by
      intro i r hr
      have hir : i ≠ r := (Finset.mem_erase.mp hr).1.symm
      have hhalf : ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
            V i j * V r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
          (1 / 2 : ℝ) * ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
            (V i j * V r c + V r j * V i c) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ := by
        have hswap : ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
              V r j * V i c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
            ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
              V i j * V r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
            (fun p hp => by
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hp ⊢
              exact Ne.symm hp)
            (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
            (fun q hq => ⟨⟨q.2, q.1⟩, by
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hq ⊢
              exact Ne.symm hq, rfl⟩)
            (fun p _ => by simp only [Finset.pair_comm]; ring)
        simp_rw [add_mul, Finset.sum_add_distrib, hswap]; ring
      rw [hhalf]
      have hEq : ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
            (V i j * V r c + V r j * V i c) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
          ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
            subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ * subPerm V {i, r} {j, c} := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c hc => ?_
        have hjc : j ≠ c := (Finset.mem_erase.mp hc).1.symm
        rw [hsub2 hir hjc]; ring
      rw [hEq, hpair (fun J => subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ Jᶜ * subPerm V {i, r} J)]; ring
    have hstep : ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i,
          ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
            V i j * V r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
        ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ Jᶜ * subPerm V {i, r} J :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r hr => hsym_J i r hr
    rw [hstep, hpair (fun I => ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      subPerm (Xstar n) Iᶜ Jᶜ * subPerm V I J)]
  rw [hsum_eq, mul_inv]; ring

/-- Distinguished-entry matrix `C_V(I, J)` from Eq. (5.6) for `|I| = |J| = k - 1`. -/
noncomputable def Cmat (n : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)) : ℝ :=
  (alpha n)⁻¹ *
    ∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ, V i j * subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ

lemma taylorTerm_eq_distinguished {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : ZeroMargins V) :
    (k : ℝ) * taylorTerm n k V =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          Cmat n V I J * subPerm V I J := by
  rw [taylorTerm_eq_minor_sum hn hkn hV]
  unfold Cmat
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm]
  congr 1
  -- Expand both sides as sums over `((I', J'), e : J' ≃ I', j₀ ∈ J')`!
  have hlhs : (k : ℝ) * ∑ I' ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ J' ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          subPerm (Xstar n) I'ᶜ J'ᶜ * subPerm V I' J' =
      ∑ I' ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ J' ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ e : J' ≃ I', ∑ j₀ : J',
            subPerm (Xstar n) I'ᶜ J'ᶜ * (V (e j₀).1 j₀.1 * ∏ j ∈ Finset.univ.erase j₀, V (e j).1 j.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J' hJ' => ?_
    have hJc : J'.card = k := (Finset.mem_powersetCard.mp hJ').2
    have hsubV : subPerm V I' J' = ∑ e : J' ≃ I', ∏ j : J', V (e j).1 j.1 := rfl
    rw [hsubV, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hconst : ∑ _j₀ : J', subPerm (Xstar n) I'ᶜ J'ᶜ * ∏ j : J', V (e j).1 j.1 =
        (k : ℝ) * (subPerm (Xstar n) I'ᶜ J'ᶜ * ∏ j : J', V (e j).1 j.1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hJc, nsmul_eq_mul]
    rw [← hconst]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [Finset.mul_prod_erase Finset.univ (fun j : J' => V (e j).1 j.1) (Finset.mem_univ j₀)]
  rw [hlhs]
  -- Rewrite RHS as sum over `I, J` (size `k-1`), `i ∈ Iᶜ`, `j ∈ Jᶜ`, `e₀ : J ≃ I`, then biject!
  have hrhs : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          (∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ, V i j * subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ) * subPerm V I J =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          ∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ, ∑ e₀ : J ≃ I,
            subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ * (V i j * ∏ t : J, V (e₀ t).1 t.1) := by
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    unfold subPerm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₀ _ => by ring
  rw [hrhs]
  -- Biject `(I', J', e : J' ≃ I', j₀ : J')` with `(I, J, i ∈ Iᶜ, j ∈ Jᶜ, e₀ : J ≃ I)`!
  -- First express both sides via `I'`, `J'`, `i ∈ I'`, `j ∈ J'`:
  have h1 : ∀ (I' J' : Finset (Fin n)),
      (∑ e : J' ≃ I', ∑ j₀ : J',
        subPerm (Xstar n) I'ᶜ J'ᶜ * (V (e j₀).1 j₀.1 * ∏ j ∈ Finset.univ.erase j₀, V (e j).1 j.1)) =
      ∑ i ∈ I', ∑ j ∈ J',
        subPerm (Xstar n) I'ᶜ J'ᶜ * (V i j * subPerm V (I'.erase i) (J'.erase j)) := by
    intro I' J'
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_coe_sort J' (fun j => ∑ i ∈ I', _)]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [← Finset.sum_coe_sort I' (fun i => _)]
    -- Partition `e : J' ≃ I'` by `i₀ = e j₀ ∈ I'`!
    have hpart : (Finset.univ : Finset (J' ≃ I')) =
        Finset.univ.biUnion (fun i₀ : I' => Finset.univ.filter fun e : J' ≃ I' => e j₀ = i₀) := by
      ext e; simp
    rw [hpart, Finset.sum_biUnion (fun a _ b _ hne => by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    unfold subPerm
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij
      (fun e he =>
        let heq : e j₀ = i₀ := (Finset.mem_filter.mp he).2
        { toFun := fun ⟨x, hx⟩ => ⟨(e ⟨x, (Finset.mem_erase.mp hx).2⟩).1,
            Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val (e.injective (Subtype.ext (hEq.trans (congrArg Subtype.val heq).symm)))),
              (e ⟨x, _⟩).2⟩⟩
          invFun := fun ⟨y, hy⟩ => ⟨(e.symm ⟨y, (Finset.mem_erase.mp hy).2⟩).1,
            Finset.mem_erase.mpr ⟨fun hEq => (Finset.mem_erase.mp hy).1 (by
              have : e.symm ⟨y, (Finset.mem_erase.mp hy).2⟩ = j₀ := Subtype.ext hEq
              have := congrArg (fun t => (e t).1) this
              simpa [heq] using this), (e.symm ⟨y, _⟩).2⟩⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by dsimp only; simp only [Subtype.coe_eta, e.symm_apply_apply])
          right_inv := fun ⟨y, _⟩ => Subtype.ext (by dsimp only; simp only [Subtype.coe_eta, e.apply_symm_apply]) })
      (fun _ _ => Finset.mem_univ _)
      (fun e₁ h1 e₂ h2 hEq => Equiv.ext fun x => Subtype.ext (by
        by_cases hx : x = j₀
        · subst hx; exact congrArg Subtype.val ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        · have hxm : x.1 ∈ J'.erase j₀.1 := Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩
          exact congrArg (fun f : (J'.erase j₀.1) ≃ (I'.erase i₀.1) => (f ⟨x.1, hxm⟩).1) hEq))
      (fun f _ => by
        let e : J' ≃ I' :=
          { toFun := fun x => if hx : x = j₀ then i₀ else
              let y := f ⟨x.1, Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩⟩
              ⟨y.1, (Finset.mem_erase.mp y.2).2⟩
            invFun := fun y => if hy : y = i₀ then j₀ else
              let x := f.symm ⟨y.1, Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.2⟩⟩
              ⟨x.1, (Finset.mem_erase.mp x.2).2⟩
            left_inv := fun x => by
              by_cases hx : x = j₀
              · subst hx; simp
              · simp only [hx, ↓reduceDIte]
                let hxm : x.1 ∈ J'.erase j₀.1 := Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩
                have hne : (⟨(f ⟨x.1, hxm⟩).1, (Finset.mem_erase.mp (f ⟨x.1, hxm⟩).2).2⟩ : I') ≠ i₀ := fun h =>
                  (Finset.mem_erase.mp (f ⟨x.1, hxm⟩).2).1 (congrArg Subtype.val h)
                simp only [hne, ↓reduceDIte]
                exact Subtype.ext (by simp only [Subtype.coe_eta, f.symm_apply_apply])
            right_inv := fun y => by
              by_cases hy : y = i₀
              · subst hy; simp
              · simp only [hy, ↓reduceDIte]
                let hym : y.1 ∈ I'.erase i₀.1 := Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.2⟩
                have hne : (⟨(f.symm ⟨y.1, hym⟩).1, (Finset.mem_erase.mp (f.symm ⟨y.1, hym⟩).2).2⟩ : J') ≠ j₀ := fun h =>
                  (Finset.mem_erase.mp (f.symm ⟨y.1, hym⟩).2).1 (congrArg Subtype.val h)
                simp only [hne, ↓reduceDIte]
                exact Subtype.ext (by simp only [Subtype.coe_eta, f.apply_symm_apply]) }
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_⟩
        have hne : (⟨x, (Finset.mem_erase.mp hx).2⟩ : J') ≠ j₀ := fun h => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h)
        simp [e, hne])
      (fun e he => by
        have heq : e j₀ = i₀ := (Finset.mem_filter.mp he).2
        conv_lhs => rw [heq]
        congr 2
        refine Finset.prod_bij (fun x hx => ⟨x.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(J'.erase j₀.1) → Fin n) h))
          (fun ⟨y, hy⟩ _ => ⟨⟨y, (Finset.mem_erase.mp hy).2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl))
  -- Now match `∑ I' ∈ powersetCard k, ∑ i ∈ I'` with `∑ I ∈ powersetCard (k-1), ∑ i ∈ Iᶜ`!
  have hreidx : ∀ (F : Finset (Fin n) → Fin n → ℝ),
      ∑ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ a ∈ S', F S' a =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1), ∑ a ∈ Sᶜ, F (insert a S) a := by
    intro F
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩)
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have hc : p.1.card = k := (Finset.mem_powersetCard.mp h1).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem h2, hc]⟩,
          Finset.mem_compl.mpr (Finset.notMem_erase p.2 p.1)⟩)
      (fun p₁ h1 p₂ h2 hEq => by
        rcases p₁ with ⟨S₁, a₁⟩; rcases p₂ with ⟨S₂, a₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        rcases hEq with ⟨hS, rfl⟩
        have ha1 : a₁ ∈ S₁ := (Finset.mem_sigma.mp h1).2
        have ha2 : a₁ ∈ S₂ := (Finset.mem_sigma.mp h2).2
        have : S₁ = S₂ := by rw [← Finset.insert_erase ha1, hS, Finset.insert_erase ha2]
        subst this; rfl)
      (fun ⟨S, a⟩ hq => by
        rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
        have hc : S.card = k - 1 := (Finset.mem_powersetCard.mp h1).2
        have ha : a ∉ S := Finset.mem_compl.mp h2
        refine ⟨⟨insert a S, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem ha, hc]; omega⟩, Finset.mem_insert_self a S⟩, ?_⟩
        simp [Finset.erase_insert ha])
      (fun ⟨S', a⟩ hp => by
        have ha : a ∈ S' := (Finset.mem_sigma.mp hp).2
        simp [Finset.insert_erase ha])
  simp_rw [h1]
  have hswap1 : ∀ I' ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ J' ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ I', ∑ j ∈ J',
        subPerm (Xstar n) I'ᶜ J'ᶜ * (V i j * subPerm V (I'.erase i) (J'.erase j)) =
      ∑ i ∈ I', ∑ J' ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ j ∈ J',
        subPerm (Xstar n) I'ᶜ J'ᶜ * (V i j * subPerm V (I'.erase i) (J'.erase j)) := fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap1]
  rw [hreidx (fun I' i => ∑ J' ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ j ∈ J',
    subPerm (Xstar n) I'ᶜ J'ᶜ * (V i j * subPerm V (I'.erase i) (J'.erase j)))]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hstep2 : ∀ i ∈ Iᶜ,
      ∑ J' ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ j ∈ J',
        subPerm (Xstar n) (insert i I)ᶜ J'ᶜ * (V i j * subPerm V ((insert i I).erase i) (J'.erase j)) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1), ∑ j ∈ Jᶜ,
        subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ * (V i j * subPerm V I J) := by
    intro i hi
    have hi' : i ∉ I := Finset.mem_compl.mp hi
    rw [Finset.erase_insert hi']
    rw [hreidx (fun J' j => subPerm (Xstar n) (insert i I)ᶜ J'ᶜ * (V i j * subPerm V I (J'.erase j)))]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun j hj => by
      rw [Finset.erase_insert (Finset.mem_compl.mp hj)]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold subPerm; rw [Finset.mul_sum, Finset.mul_sum]

/-! ### 2. Projected Gram matrix `G` and Cauchy-Schwarz bound `|F_k(Δ)| ≤ √(L_k(Δ,Δ)) s^(k-1)` -/

noncomputable def vCol (n h : ℕ) (I : Finset (Fin n)) : (Fin h → Fin n) → ℝ :=
  fun α => if Function.Injective α ∧ Finset.univ.image α = I then (Real.sqrt (h.factorial : ℝ))⁻¹ else 0

noncomputable def wCol (n h : ℕ) (I : Finset (Fin n)) : (Fin h → Fin n) → ℝ :=
  tApply h (fun _ => Qmat n) (vCol n h I)

noncomputable def gramG (n : ℕ) (I J : Finset (Fin n)) : ℝ := subPerm (Qmat n) I J

lemma gramG_symm {n : ℕ} (I J : Finset (Fin n)) : gramG n I J = gramG n J I := by
  unfold gramG; rw [← subPerm_transpose, Qmat_transpose]

lemma gramG_perm_conj {n : ℕ} (π : Perm (Fin n)) (I J : Finset (Fin n)) :
    gramG n (I.image π) (J.image π) = gramG n I J := by
  unfold gramG
  rw [← subPerm_perm_conj]
  congr 1; ext i j; simp [Qmat, uniformMat, Matrix.one_apply, π.injective.eq_iff]

lemma tInner_vCol_tApply {n h : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {I J : Finset (Fin n)} (_hI : I.card = h) (hJ : J.card = h) :
    tInner h (vCol n h I) (tApply h (fun _ => A) (vCol n h J)) = subPerm A I J := by
  unfold tInner tApply vCol
  let SI := Finset.univ.filter (fun α : Fin h → Fin n => Function.Injective α ∧ Finset.univ.image α = I)
  let SJ := Finset.univ.filter (fun β : Fin h → Fin n => Function.Injective β ∧ Finset.univ.image β = J)
  have hdrop : ∀ α : Fin h → Fin n,
      (if Function.Injective α ∧ Finset.univ.image α = I then (Real.sqrt (h.factorial : ℝ))⁻¹ else 0) *
        ∑ β : Fin h → Fin n, (∏ t : Fin h, A (α t) (β t)) *
          (if Function.Injective β ∧ Finset.univ.image β = J then (Real.sqrt (h.factorial : ℝ))⁻¹ else 0) =
      if α ∈ SI then (h.factorial : ℝ)⁻¹ * ∑ β ∈ SJ, ∏ t : Fin h, A (α t) (β t) else 0 := by
    intro α
    by_cases hα : α ∈ SI
    · have hα' := (Finset.mem_filter.mp hα).2
      rw [if_pos hα, if_pos hα']
      have hB : ∑ β : Fin h → Fin n, (∏ t : Fin h, A (α t) (β t)) *
            (if Function.Injective β ∧ Finset.univ.image β = J then (Real.sqrt (h.factorial : ℝ))⁻¹ else 0) =
          (Real.sqrt (h.factorial : ℝ))⁻¹ * ∑ β ∈ SJ, ∏ t : Fin h, A (α t) (β t) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun β _ => ?_
        by_cases hβ : Function.Injective β ∧ Finset.univ.image β = J
        · simp [hβ, mul_comm]
        · simp [hβ]
      rw [hB, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · have hα' : ¬ (Function.Injective α ∧ Finset.univ.image α = I) := fun h => hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hα, hα']
  rw [Finset.sum_congr rfl (fun α _ => hdrop α), ← Finset.sum_filter]
  have hSI_eq : Finset.univ.filter (fun α : Fin h → Fin n => α ∈ SI) = SI := by ext x; simp
  rw [hSI_eq, ← Finset.mul_sum, Finset.sum_comm]
  -- For each `β ∈ SJ`, biject `α ∈ SI` with `e : J ≃ I` via `e (β t) = α t`!
  have hforβ : ∀ β ∈ SJ, ∑ α ∈ SI, ∏ t : Fin h, A (α t) (β t) = subPerm A I J := by
    intro β hβ
    rcases (Finset.mem_filter.mp hβ).2 with ⟨hβinj, hβimg⟩
    let eβ : Fin h ≃ J :=
      Equiv.ofBijective (fun t => ⟨β t, hβimg ▸ Finset.mem_image_of_mem β (Finset.mem_univ t)⟩)
        ⟨fun a b h => hβinj (congrArg Subtype.val h),
         fun ⟨y, hy⟩ => by rw [← hβimg] at hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩⟩
    unfold subPerm
    refine Finset.sum_bij
      (fun α hα =>
        let hα' := (Finset.mem_filter.mp hα).2
        let eα : Fin h ≃ I :=
          Equiv.ofBijective (fun t => ⟨α t, hα'.2 ▸ Finset.mem_image_of_mem α (Finset.mem_univ t)⟩)
            ⟨fun a b h => hα'.1 (congrArg Subtype.val h),
             fun ⟨y, hy⟩ => by rw [← hα'.2] at hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩⟩
        eβ.symm.trans eα)
      (fun _ _ => Finset.mem_univ _)
      (fun α₁ _ α₂ _ hEq => funext fun t => by
        have := congrArg (fun f : J ≃ I => (f (eβ t)).1) hEq
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
        exact this)
      (fun e _ => ⟨fun t => (e (eβ t)).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun a b h => eβ.injective (e.injective (Subtype.ext h)), by
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht⟩ => ht ▸ (e (eβ t)).2,
                 fun hy => ⟨eβ.symm (e.symm ⟨y, hy⟩), by simp⟩⟩⟩⟩,
        Equiv.ext fun j => Subtype.ext (by simp)⟩)
      (fun α _ => by
        rw [← Equiv.prod_comp eβ]
        refine Finset.prod_congr rfl fun t _ => by
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl)
  rw [Finset.sum_congr rfl hforβ, Finset.sum_const, nsmul_eq_mul]
  have hSJ_card : SJ.card = h.factorial := by
    have hbij : SJ.card = Fintype.card (Fin h ≃ J) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun β hβ =>
          let hβ' := (Finset.mem_filter.mp hβ).2
          Equiv.ofBijective (fun t => ⟨β t, hβ'.2 ▸ Finset.mem_image_of_mem β (Finset.mem_univ t)⟩)
            ⟨fun a b h => hβ'.1 (congrArg Subtype.val h),
             fun ⟨y, hy⟩ => by rw [← hβ'.2] at hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => funext fun t => congrArg (fun f : Fin h ≃ J => (f t).1) hEq)
        (fun e _ => ⟨fun t => (e t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun a b h => e.injective (Subtype.ext h), by
            ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨t, ht⟩ => ht ▸ (e t).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩⟩⟩,
          Equiv.ext fun _ => rfl⟩)
    rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hJ])), Fintype.card_fin]
  have hhf : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
  rw [hSJ_card, ← mul_assoc, inv_mul_cancel₀ hhf, one_mul]

lemma tInner_wCol_tApply {n h : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : ZeroMargins V)
    {I J : Finset (Fin n)} (hI : I.card = h) (hJ : J.card = h) :
    tInner h (wCol n h I) (tApply h (fun _ => V) (wCol n h J)) = subPerm V I J := by
  have hsym : ∀ u v : (Fin h → Fin n) → ℝ, tInner h u v = tInner h v u := fun u v =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold wCol
  rw [hsym, tInner_tApply, hsym, ← tApply_mul, ← tApply_mul]
  have hQ : (fun _ : Fin h => (Qmat n)ᵀ * V * Qmat n) = fun _ => V := by
    funext _; rw [Qmat_transpose, Qmat_mul_of_zeroMargins hV, mul_Qmat_of_zeroMargins hV]
  rw [hQ]
  exact tInner_vCol_tApply V hI hJ

lemma tInner_wCol {n h : ℕ} (hn : 0 < n) {I J : Finset (Fin n)} (hI : I.card = h) (hJ : J.card = h) :
    tInner h (wCol n h I) (wCol n h J) = gramG n I J := by
  have hsym : ∀ u v : (Fin h → Fin n) → ℝ, tInner h u v = tInner h v u := fun u v =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold wCol gramG
  rw [hsym, tInner_tApply, hsym, ← tApply_mul]
  have hQ : (fun _ : Fin h => (Qmat n)ᵀ * Qmat n) = fun _ => Qmat n := by
    funext _; rw [Qmat_transpose, Qmat_mul_of_zeroMargins (zeroMargins_Qmat hn)]
  rw [hQ]
  exact tInner_vCol_tApply (Qmat n) hI hJ

/-- Number of bijections `e : T ≃ S` fixing every element of `A ⊆ T` (with `A ⊆ S`). -/
private lemma card_equiv_fixing {n qp : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = qp) (hT : T.card = qp) (A : Finset T) (hAS : ∀ x ∈ A, x.1 ∈ S) :
    (Finset.univ.filter (fun e : T ≃ S => ∀ x ∈ A, (e x).1 = x.1)).card = (qp - A.card).factorial := by
  let AV : Finset (Fin n) := A.image Subtype.val
  have hAV_card : AV.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
  have hAV_subT : AV ⊆ T := fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact x.2
  have hAV_subS : AV ⊆ S := fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hAS x hx
  have hcard_eq : (Finset.univ.filter (fun e : T ≃ S => ∀ x ∈ A, (e x).1 = x.1)).card =
      Fintype.card (↥(T \ AV) ≃ ↥(S \ AV)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun e he =>
        let hfix := (Finset.mem_filter.mp he).2
        { toFun := fun ⟨y, hy⟩ =>
            let hyT := (Finset.mem_sdiff.mp hy).1
            ⟨(e ⟨y, hyT⟩).1, Finset.mem_sdiff.mpr ⟨(e ⟨y, hyT⟩).2, fun hmem => by
              rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
              have : ⟨y, hyT⟩ = x := e.injective (Subtype.ext (hEq.symm.trans (hfix x hx).symm))
              exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨x, hx, congrArg Subtype.val this.symm⟩)⟩⟩
          invFun := fun ⟨z, hz⟩ =>
            let hzS := (Finset.mem_sdiff.mp hz).1
            ⟨(e.symm ⟨z, hzS⟩).1, Finset.mem_sdiff.mpr ⟨(e.symm ⟨z, hzS⟩).2, fun hmem => by
              rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
              have hx_eq : e.symm ⟨z, hzS⟩ = x := Subtype.ext hEq.symm
              have : z = x.1 := by have := congrArg (fun t => (e t).1) hx_eq; simpa [hfix x hx] using this
              exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨x, hx, this.symm⟩)⟩⟩
          left_inv := fun ⟨y, _⟩ => Subtype.ext (by dsimp only; simp only [Subtype.coe_eta, e.symm_apply_apply])
          right_inv := fun ⟨z, _⟩ => Subtype.ext (by dsimp only; simp only [Subtype.coe_eta, e.apply_symm_apply]) })
      (fun _ _ => Finset.mem_univ _)
      (fun e₁ h1 e₂ h2 hEq => Equiv.ext fun x => Subtype.ext (by
        by_cases hx : x ∈ A
        · exact ((Finset.mem_filter.mp h1).2 x hx).trans ((Finset.mem_filter.mp h2).2 x hx).symm
        · have hxm : x.1 ∈ T \ AV := Finset.mem_sdiff.mpr ⟨x.2, fun h => by
            rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩; exact hx ((Subtype.ext hyx) ▸ hy)⟩
          exact congrArg (fun f : ↥(T \ AV) ≃ ↥(S \ AV) => (f ⟨x.1, hxm⟩).1) hEq))
      (fun f _ => by
        let e : T ≃ S :=
          { toFun := fun x => if hx : x ∈ A then ⟨x.1, hAS x hx⟩
              else let y := f ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, fun h => by
                rcases Finset.mem_image.mp h with ⟨z, hz, hzx⟩; exact hx ((Subtype.ext hzx) ▸ hz)⟩⟩
                ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
            invFun := fun y => if hy : y.1 ∈ AV then ⟨y.1, hAV_subT hy⟩
              else let x := f.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩
                ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
            left_inv := fun x => by
              by_cases hx : x ∈ A
              · have hAVm : x.1 ∈ AV := Finset.mem_image.mpr ⟨x, hx, rfl⟩
                simp [hx, hAVm]
              · simp only [hx, ↓reduceDIte]
                let hxm : x.1 ∈ T \ AV := Finset.mem_sdiff.mpr ⟨x.2, fun h => by
                  rcases Finset.mem_image.mp h with ⟨z, hz, hzx⟩; exact hx ((Subtype.ext hzx) ▸ hz)⟩
                have hnot : (f ⟨x.1, hxm⟩).1 ∉ AV := (Finset.mem_sdiff.mp (f ⟨x.1, hxm⟩).2).2
                simp only [hnot, ↓reduceDIte]
                exact Subtype.ext (by simp only [Subtype.coe_eta, f.symm_apply_apply])
            right_inv := fun y => by
              by_cases hy : y.1 ∈ AV
              · simp only [hy, ↓reduceDIte]
                rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
                have hxm : (⟨y.1, hAV_subT hy⟩ : T) ∈ A := (show (⟨y.1, hAV_subT hy⟩ : T) = x from Subtype.ext hxy.symm) ▸ hx
                simp [hxm]
              · simp only [hy, ↓reduceDIte]
                let hym : y.1 ∈ S \ AV := Finset.mem_sdiff.mpr ⟨y.2, hy⟩
                have hnot : (⟨(f.symm ⟨y.1, hym⟩).1, (Finset.mem_sdiff.mp (f.symm ⟨y.1, hym⟩).2).1⟩ : T) ∉ A := fun h =>
                  (Finset.mem_sdiff.mp (f.symm ⟨y.1, hym⟩).2).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
                simp only [hnot, ↓reduceDIte]
                exact Subtype.ext (by simp only [Subtype.coe_eta, f.apply_symm_apply]) }
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [e, hx]⟩,
          Equiv.ext fun ⟨y, hy⟩ => Subtype.ext ?_⟩
        have hnot : (⟨y, (Finset.mem_sdiff.mp hy).1⟩ : T) ∉ A := fun h =>
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
        simp [e, hnot])
  have hcard_T : Fintype.card ↥(T \ AV) = qp - A.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hAV_subT, hT, hAV_card]
  have hcard_S : Fintype.card ↥(S \ AV) = qp - A.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hAV_subS, hS, hAV_card]
  rw [hcard_eq, Fintype.card_equiv (Fintype.equivOfCardEq (hcard_T.trans hcard_S.symm)), hcard_T]

lemma gramG_eq_sum {n h : ℕ} {I J : Finset (Fin n)} (hI : I.card = h) (hJ : J.card = h) :
    gramG n I J =
      ∑ j ∈ Finset.range ((I ∩ J).card + 1),
        (((I ∩ J).card.choose j : ℕ) : ℝ) * ((h - j).factorial : ℝ) * (-(n : ℝ)⁻¹) ^ (h - j) := by
  unfold gramG subPerm
  have hexp : ∀ e : J ≃ I,
      ∏ x : J, Qmat n (e x).1 x.1 =
      ∑ S ∈ (Finset.univ : Finset J).powerset,
        (∏ x ∈ S, if (e x).1 = x.1 then (1 : ℝ) else 0) * (-(n : ℝ)⁻¹) ^ (h - S.card) := fun e => by
    have h1 : ∀ x : J, Qmat n (e x).1 x.1 = (if (e x).1 = x.1 then (1 : ℝ) else 0) + (-(n : ℝ)⁻¹) := fun x => by
      simp [Qmat, uniformMat, Matrix.one_apply, sub_eq_add_neg]
    simp_rw [h1]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_coe, hJ]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  let IJ_J : Finset J := Finset.univ.filter fun x : J => x.1 ∈ I
  have hIJ_card : IJ_J.card = (I ∩ J).card := by
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_inter.mp hy).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hy).1⟩, rfl⟩)
  have hS_sum : ∀ S : Finset J,
      ∑ e : J ≃ I, (∏ x ∈ S, if (e x).1 = x.1 then (1 : ℝ) else 0) * (-(n : ℝ)⁻¹) ^ (h - S.card) =
      if S ⊆ IJ_J then ((h - S.card).factorial : ℝ) * (-(n : ℝ)⁻¹) ^ (h - S.card) else 0 := by
    intro S
    rw [← Finset.sum_mul]
    by_cases hsub : S ⊆ IJ_J
    · rw [if_pos hsub]; congr 1
      have hdrop : ∑ e : J ≃ I, (∏ x ∈ S, if (e x).1 = x.1 then (1 : ℝ) else 0) =
          ∑ _e ∈ Finset.univ.filter (fun e : J ≃ I => ∀ x ∈ S, (e x).1 = x.1), (1 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : J ≃ I => ∀ x ∈ S, (e x).1 = x.1)]
        have h0 : ∑ e ∈ Finset.univ.filter (fun e : J ≃ I => ¬ ∀ x ∈ S, (e x).1 = x.1),
            (∏ x ∈ S, if (e x).1 = x.1 then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at he
          rcases he with ⟨x₀, hx₀, hne⟩
          exact Finset.prod_eq_zero hx₀ (by simp [hne])
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun e he => Finset.prod_eq_one fun x hx => if_pos ((Finset.mem_filter.mp he).2 x hx)
      rw [hdrop, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_equiv_fixing hI hJ S (fun x hx => (Finset.mem_filter.mp (hsub hx)).2)
    · rw [if_neg hsub]
      have hex : ∃ x ∈ S, x.1 ∉ I := by
        by_contra hall; push Not at hall
        exact hsub fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x hx⟩
      rcases hex with ⟨x₀, hx₀, hx₀I⟩
      have hz : ∑ e : J ≃ I, (∏ x ∈ S, if (e x).1 = x.1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => Finset.prod_eq_zero hx₀ (by
          have hne : (e x₀).1 ≠ x₀.1 := fun h => hx₀I (h ▸ (e x₀).2)
          simp [hne])
      rw [hz, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => hS_sum S), ← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset J).powerset.filter (fun S => S ⊆ IJ_J) = IJ_J.powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  rw [hfilt]
  have hpart : IJ_J.powerset = (Finset.range ((I ∩ J).card + 1)).biUnion (fun j => IJ_J.powersetCard j) := by
    ext S; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨S.card, by have := Finset.card_le_card h; omega, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  rw [hpart, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]),
      Finset.sum_const, Finset.card_powersetCard, hIJ_card, nsmul_eq_mul, mul_assoc]

/-- Projected Gram bilinear form `L_k(V, U)` for `k ≥ 3` (`h = k - 1`), Eq. (5.8). -/
noncomputable def LkForm (n k : ℕ) (V U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((k : ℝ) ^ 2)⁻¹ *
    ∑ I₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
      ∑ J₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ I₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          ∑ J₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
            Cmat n V I₁ J₁ * Cmat n U I₂ J₂ * gramG n I₁ I₂ * gramG n J₁ J₂

/-- **Projected Gram Cauchy-Schwarz Bound (Eq. 5.4)**:
For `4 ≤ n`, `3 ≤ k ≤ n`, `ZeroMargins Δ`:
`0 ≤ LkForm n k Δ Δ` and `|taylorTerm n k Δ| ≤ √(LkForm n k Δ Δ) * (√(frobNormSq Δ))^(k - 1)`. -/
lemma abs_taylorTerm_le_Lk {n k : ℕ} (hn : 4 ≤ n) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : ZeroMargins Δ) :
    0 ≤ LkForm n k Δ Δ ∧
    |taylorTerm n k Δ| ≤ Real.sqrt (LkForm n k Δ Δ) * (Real.sqrt (frobNormSq Δ)) ^ (k - 1) := by
  set h := k - 1
  let Ph := (Finset.univ : Finset (Fin n)).powersetCard h
  let M : (Fin h → Fin n) → (Fin h → Fin n) → ℝ := fun α β =>
    (k : ℝ)⁻¹ * ∑ I ∈ Ph, ∑ J ∈ Ph, Cmat n Δ I J * wCol n h I α * wCol n h J β
  let T : (Fin h → Fin n) → (Fin h → Fin n) → ℝ := fun α β => ∏ t : Fin h, Δ (α t) (β t)
  -- Identity 1: `∑ α β, M α β * T α β = taylorTerm n k Δ`!
  have hMT : ∑ α : Fin h → Fin n, ∑ β : Fin h → Fin n, M α β * T α β = taylorTerm n k Δ := by
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h1 : ∑ α : Fin h → Fin n, ∑ β : Fin h → Fin n, M α β * T α β =
        (k : ℝ)⁻¹ * ∑ I ∈ Ph, ∑ J ∈ Ph,
          Cmat n Δ I J * tInner h (wCol n h I) (tApply h (fun _ => Δ) (wCol n h J)) := by
      dsimp [M, T]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hswap : ∀ α β : Fin h → Fin n,
          (∑ I ∈ Ph, ∑ J ∈ Ph, Cmat n Δ I J * (wCol n h I α * wCol n h J β)) * (∏ t : Fin h, Δ (α t) (β t)) =
          ∑ I ∈ Ph, ∑ J ∈ Ph, Cmat n Δ I J * (wCol n h I α * ((∏ t : Fin h, Δ (α t) (β t)) * wCol n h J β)) := by
        intro α β; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J _ => by ring
      rw [Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hswap α β]
      have hβ_comm : ∀ α : Fin h → Fin n,
          (∑ β : Fin h → Fin n, ∑ I ∈ Ph, ∑ J ∈ Ph,
            Cmat n Δ I J * (wCol n h I α * ((∏ t : Fin h, Δ (α t) (β t)) * wCol n h J β))) =
          ∑ I ∈ Ph, ∑ J ∈ Ph, Cmat n Δ I J * (wCol n h I α *
            ∑ β : Fin h → Fin n, (∏ t : Fin h, Δ (α t) (β t)) * wCol n h J β) := by
        intro α
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun α _ => hβ_comm α]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.mul_sum]; rfl
    rw [h1]
    have h2 : ∑ I ∈ Ph, ∑ J ∈ Ph,
          Cmat n Δ I J * tInner h (wCol n h I) (tApply h (fun _ => Δ) (wCol n h J)) =
        ∑ I ∈ Ph, ∑ J ∈ Ph, Cmat n Δ I J * subPerm Δ I J :=
      Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun J hJ => by
        rw [tInner_wCol_tApply hΔ (Finset.mem_powersetCard.mp hI).2 (Finset.mem_powersetCard.mp hJ).2]
    rw [h2, ← taylorTerm_eq_distinguished hn (by omega) hkn hΔ, inv_mul_cancel_left₀ hk_ne]
  -- Identity 2: `∑ α β, (M α β)^2 = LkForm n k Δ Δ`!
  have hM2 : ∑ α : Fin h → Fin n, ∑ β : Fin h → Fin n, (M α β) ^ 2 = LkForm n k Δ Δ := by
    dsimp [M]; unfold LkForm
    simp_rw [mul_pow, ← Finset.mul_sum, inv_pow]
    congr 1
    have hsq : ∀ α β : Fin h → Fin n,
        (∑ I ∈ Ph, ∑ J ∈ Ph, Cmat n Δ I J * wCol n h I α * wCol n h J β) ^ 2 =
        ∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph,
          Cmat n Δ I₁ J₁ * Cmat n Δ I₂ J₂ * (wCol n h I₁ α * wCol n h I₂ α) * (wCol n h J₁ β * wCol n h J₂ β) := by
      intro α β
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J₂ _ => by ring
    simp_rw [hsq]
    -- Swap `∑ α, ∑ β` inside the 4 sums over `Ph`:
    have hpull : ∀ {ι : Type} [Fintype ι] (F : ι → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ),
        (∑ x : ι, ∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, F x I₁ J₁ I₂ J₂) =
        ∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, ∑ x : ι, F x I₁ J₁ I₂ J₂ := by
      intro ι _ F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I₂ _ => Finset.sum_comm
    have hstep1 : ∀ α : Fin h → Fin n,
        (∑ β : Fin h → Fin n, ∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph,
          Cmat n Δ I₁ J₁ * Cmat n Δ I₂ J₂ * (wCol n h I₁ α * wCol n h I₂ α) * (wCol n h J₁ β * wCol n h J₂ β)) =
        ∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph,
          Cmat n Δ I₁ J₁ * Cmat n Δ I₂ J₂ * (wCol n h I₁ α * wCol n h I₂ α) * tInner h (wCol n h J₁) (wCol n h J₂) := by
      intro α; rw [hpull]
      refine Finset.sum_congr rfl fun I₁ _ => Finset.sum_congr rfl fun J₁ _ =>
        Finset.sum_congr rfl fun I₂ _ => Finset.sum_congr rfl fun J₂ _ => by rw [← Finset.mul_sum]; rfl
    simp_rw [hstep1]
    rw [hpull]
    refine Finset.sum_congr rfl fun I₁ hI₁ => Finset.sum_congr rfl fun J₁ hJ₁ =>
      Finset.sum_congr rfl fun I₂ hI₂ => Finset.sum_congr rfl fun J₂ hJ₂ => ?_
    have hfact : ∑ α : Fin h → Fin n,
          Cmat n Δ I₁ J₁ * Cmat n Δ I₂ J₂ * (wCol n h I₁ α * wCol n h I₂ α) * tInner h (wCol n h J₁) (wCol n h J₂) =
        Cmat n Δ I₁ J₁ * Cmat n Δ I₂ J₂ * tInner h (wCol n h I₁) (wCol n h I₂) * tInner h (wCol n h J₁) (wCol n h J₂) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
    rw [hfact, tInner_wCol (by omega) (Finset.mem_powersetCard.mp hI₁).2 (Finset.mem_powersetCard.mp hI₂).2,
        tInner_wCol (by omega) (Finset.mem_powersetCard.mp hJ₁).2 (Finset.mem_powersetCard.mp hJ₂).2]
  -- Identity 3: `∑ α β, (T α β)^2 = (frobNormSq Δ)^h`!
  have hT2 : ∑ α : Fin h → Fin n, ∑ β : Fin h → Fin n, (T α β) ^ 2 = (frobNormSq Δ) ^ h := by
    dsimp [T]
    have h1 : ∀ α β : Fin h → Fin n, (∏ t : Fin h, Δ (α t) (β t)) ^ 2 = ∏ t : Fin h, (Δ (α t) (β t)) ^ 2 :=
      fun α β => (Finset.prod_pow Finset.univ 2 (fun t : Fin h => Δ (α t) (β t))).symm
    simp_rw [h1]
    rw [← Fintype.sum_prod_type']
    let e : (Fin h → Fin n) × (Fin h → Fin n) ≃ (Fin h → Fin n × Fin n) :=
      { toFun := fun p t => (p.1 t, p.2 t)
        invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hbij : ∑ p : (Fin h → Fin n) × (Fin h → Fin n), ∏ t : Fin h, (Δ (p.1 t) (p.2 t)) ^ 2 =
        ∑ f : Fin h → Fin n × Fin n, ∏ t : Fin h, (Δ (f t).1 (f t).2) ^ 2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    let g : Fin n × Fin n → ℝ := fun p => (Δ p.1 p.2) ^ 2
    have hprod : ∑ f : Fin h → Fin n × Fin n, ∏ t : Fin h, g (f t) = (∑ p : Fin n × Fin n, g p) ^ h := by
      rw [← Fintype.prod_sum (fun (_ : Fin h) (p : Fin n × Fin n) => g p),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hbij]; change ∑ f : Fin h → Fin n × Fin n, ∏ t : Fin h, g (f t) = _
    rw [hprod]
    congr 1
    rw [Fintype.sum_prod_type]; rfl
  -- Cauchy-Schwarz on `Fin h → Fin n × Fin h → Fin n`!
  have hLk_nn : 0 ≤ LkForm n k Δ Δ := by
    rw [← hM2]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hLk_nn, ?_⟩
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin h → Fin n) × (Fin h → Fin n)))
    (fun p => M p.1 p.2) (fun p => T p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, hMT, hM2, hT2] at hCS
  have hrhs_nn : 0 ≤ Real.sqrt (LkForm n k Δ Δ) * (Real.sqrt (frobNormSq Δ)) ^ h :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) h)
  have hsq : (taylorTerm n k Δ) ^ 2 ≤ (Real.sqrt (LkForm n k Δ Δ) * (Real.sqrt (frobNormSq Δ)) ^ h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hLk_nn, ← pow_mul, mul_comm h 2, pow_mul, Real.sq_sqrt (frobNormSq_nonneg Δ)]
    exact hCS
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn)

/-! ### 3. Complementary permanents of `Xstar n` (Eq. 5.9) -/

def combFast (n k : ℕ) : ℕ := if k ≤ n then descFact n k / k.factorial else 0

lemma combFast_eq (n k : ℕ) : combFast n k = n.choose k := by
  unfold combFast
  split_ifs with hkn
  · have h1 : descFact n k * (n - k).factorial = n.factorial := descFact_mul_factorial hkn
    have h2 : n.choose k * k.factorial * (n - k).factorial = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn
    have h3 : descFact n k = n.choose k * k.factorial :=
      Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - k)) (h1.trans h2.symm)
    rw [h3, Nat.mul_div_cancel _ (Nat.factorial_pos k)]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def Ncount (qp rp : ℕ) : ℤ :=
  foldlInt (fun acc a =>
    let term : ℤ := (if a % 2 == 0 then 1 else -1) * ((combFast rp a * (qp - a).factorial : ℕ) : ℤ)
    acc + term) 0 (List.range (min qp rp + 1))

private lemma Ncount_eq_sum (qp rp : ℕ) (h : rp ≤ qp) :
    (Ncount qp rp : ℝ) = ∑ a ∈ Finset.range (rp + 1),
      (-1 : ℝ) ^ a * (rp.choose a : ℝ) * ((qp - a).factorial : ℝ) := by
  have hfold : ∀ (L : List ℕ) (s : ℤ),
      L.foldl (fun acc a =>
        let term : ℤ := (if a % 2 == 0 then 1 else -1) * ((combFast rp a * (qp - a).factorial : ℕ) : ℤ)
        acc + term) s =
      s + (L.map fun a => (if a % 2 == 0 then (1 : ℤ) else -1) * ((combFast rp a * (qp - a).factorial : ℕ) : ℤ)).sum := by
    intro L; induction L with
    | nil => intro s; simp
    | cons a as ih => intro s; simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  unfold Ncount
  rw [foldlInt_eq, min_eq_right h, hfold, zero_add]
  have hsum_range : ∀ (m : ℕ) (f : ℕ → ℤ), (((List.range m).map f).sum : ℝ) = ∑ a ∈ Finset.range m, (f a : ℝ) := by
    intro m f; induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                       Finset.sum_range_succ, Int.cast_add, ih]
  rw [hsum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [combFast_eq]; push_cast
  have hpow : (if a % 2 == 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ a := by
    rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : a % 2 = 0 := by omega
      rw [hm]; simp; rw [hr, ← two_mul, pow_mul]; norm_num
    · have hm : a % 2 = 1 := by omega
      rw [hm]; simp; rw [hr, pow_succ, pow_mul]; norm_num
  rw [hpow]; ring

/-- Inclusion-exclusion count of bijections `e : T ≃ S` avoiding `e x = x` on `F ⊆ S ∩ T`. -/
private lemma card_avoid_bijections {n qp : ℕ} {S T F : Finset (Fin n)}
    (hS : S.card = qp) (hT : T.card = qp) (hFS : F ⊆ S) (hFT : F ⊆ T) :
    ((Finset.univ.filter (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1)).card : ℝ) =
      (Ncount qp F.card : ℝ) := by
  have hF_le : F.card ≤ qp := by rw [← hS]; exact Finset.card_le_card hFS
  rw [Ncount_eq_sum qp F.card hF_le]
  let FT : Finset T := Finset.univ.filter fun x : T => x.1 ∈ F
  have hFT_card : FT.card = F.card := by
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, hFT hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
  have hcard_sum : ((Finset.univ.filter (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1)).card : ℝ) =
      ∑ e : T ≃ S, ∏ x ∈ FT, ((if (e x).1 = x.1 then (-1 : ℝ) else 0) + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1)]
    have h1 : ∑ e ∈ Finset.univ.filter (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1),
        ∏ x ∈ FT, ((if (e x).1 = x.1 then (-1 : ℝ) else 0) + 1) =
        ((Finset.univ.filter (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1)).card : ℝ) := by
      have ht : ∀ e ∈ Finset.univ.filter (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1),
          ∏ x ∈ FT, ((if (e x).1 = x.1 then (-1 : ℝ) else 0) + 1) = 1 := fun e he =>
        Finset.prod_eq_one fun x hx => by
          have hne := (Finset.mem_filter.mp he).2 x (Finset.mem_filter.mp hx).2
          simp [hne]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h0 : ∑ e ∈ Finset.univ.filter (fun e : T ≃ S => ¬ ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1),
        ∏ x ∈ FT, ((if (e x).1 = x.1 then (-1 : ℝ) else 0) + 1) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at he
      rcases he with ⟨x₀, hx₀, heq⟩
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩) (by simp [heq])
    rw [h1, h0, add_zero]
  rw [hcard_sum]
  have hexp : ∀ e : T ≃ S,
      ∏ x ∈ FT, ((if (e x).1 = x.1 then (-1 : ℝ) else 0) + 1) =
      ∑ A ∈ FT.powerset, (-1 : ℝ) ^ A.card * (∏ x ∈ A, if (e x).1 = x.1 then (1 : ℝ) else 0) := fun e => by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const_one, mul_one]
    have hpull : ∏ x ∈ A, (if (e x).1 = x.1 then (-1 : ℝ) else 0) =
        ∏ x ∈ A, ((-1 : ℝ) * (if (e x).1 = x.1 then (1 : ℝ) else 0)) :=
      Finset.prod_congr rfl fun x _ => by split_ifs <;> ring
    rw [hpull, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hA : ∀ A ∈ FT.powerset,
      ∑ e : T ≃ S, (-1 : ℝ) ^ A.card * (∏ x ∈ A, if (e x).1 = x.1 then (1 : ℝ) else 0) =
      (-1 : ℝ) ^ A.card * ((qp - A.card).factorial : ℝ) := by
    intro A hA
    rw [← Finset.mul_sum]; congr 1
    have hdrop : ∑ e : T ≃ S, (∏ x ∈ A, if (e x).1 = x.1 then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun e : T ≃ S => ∀ x ∈ A, (e x).1 = x.1)).card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : T ≃ S => ∀ x ∈ A, (e x).1 = x.1)]
      have h0 : ∑ e ∈ Finset.univ.filter (fun e : T ≃ S => ¬ ∀ x ∈ A, (e x).1 = x.1),
          (∏ x ∈ A, if (e x).1 = x.1 then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at he
        rcases he with ⟨x₀, hx₀, hne⟩
        exact Finset.prod_eq_zero hx₀ (by simp [hne])
      rw [h0, add_zero]
      have h1 : ∀ e ∈ Finset.univ.filter (fun e : T ≃ S => ∀ x ∈ A, (e x).1 = x.1),
          ∏ x ∈ A, (if (e x).1 = x.1 then (1 : ℝ) else 0) = 1 := fun e he =>
        Finset.prod_eq_one fun x hx => if_pos ((Finset.mem_filter.mp he).2 x hx)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdrop]
    have hAS : ∀ x ∈ A, x.1 ∈ S := fun x hx => hFS (Finset.mem_filter.mp (Finset.mem_powerset.mp hA hx)).2
    exact_mod_cast card_equiv_fixing hS hT A hAS
  rw [Finset.sum_congr rfl hA]
  have hpart : FT.powerset = (Finset.range (F.card + 1)).biUnion (fun a => FT.powersetCard a) := by
    ext A; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨A.card, by have := Finset.card_le_card h; omega, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  rw [hpart, Finset.sum_biUnion (fun a₁ _ a₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro A h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]),
      Finset.sum_const, Finset.card_powersetCard, hFT_card, nsmul_eq_mul]; ring

def compPermInt (n k r0 c0 lt : ℕ) : ℤ :=
  sNat (n - 1) fun m =>
  sNat (derFast m) fun dm =>
  sNat (derFast (m - 1)) fun dm1 =>
  sInt (((m - 1) * dm1 : ℕ) : ℤ) fun T =>
  sInt (dm : ℤ) fun U =>
  sInt ((dm + dm1 : ℕ) : ℤ) fun Bp =>
  sNat (n - k) fun qp =>
  sNat ((m + r0 + c0 + lt) - 2 * k) fun rp =>
  if r0 == 1 && c0 == 1 then
    Bp ^ qp * Ncount qp rp
  else if r0 + c0 == 1 then
    U * Bp ^ (qp - 1) * Ncount qp rp
  else
    sInt (Ncount (qp - 1) rp) fun nc1 =>
    sInt (T * Bp ^ (qp - 1) * nc1) fun base =>
    if 2 ≤ qp then base + U * U * Bp ^ (qp - 2) * (Ncount qp rp - nc1)
    else base

lemma Xstar_transpose (n : ℕ) : (Xstar n)ᵀ = Xstar n := by
  ext i j; simp only [Matrix.transpose_apply, Xstar]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj, eq_comm]

lemma subPerm_Xstar_eq {n k : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n) (I J : Finset (Fin n))
    (hI : I.card = k) (hJ : J.card = k) :
    let z0 : Fin n := ⟨0, by omega⟩
    let r0 := if z0 ∈ I then 1 else 0
    let c0 := if z0 ∈ J then 1 else 0
    let lt := ((I ∩ J).erase z0).card
    subPerm (Xstar n) Iᶜ Jᶜ = (compPermInt n k r0 c0 lt : ℝ) / ((denomD n : ℝ) ^ (n - k)) := by
  intro z0 r0 c0 lt
  set m := n - 1
  set qp := n - k
  set S := Iᶜ
  set T := Jᶜ
  have hS : S.card = qp := by simp [S, qp, Finset.card_compl, hI]
  have hT : T.card = qp := by simp [T, qp, Finset.card_compl, hJ]
  set F := (S ∩ T).erase z0
  have hFS : F ⊆ S := fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
  have hFT : F ⊆ T := fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
  have hFcard : F.card = (m + r0 + c0 + lt) - 2 * k := by
    have hI0 : (I.erase z0).card = k - r0 := by
      dsimp [r0]; by_cases h : z0 ∈ I <;> simp [h, Finset.card_erase_of_mem, Finset.erase_eq_of_notMem, hI]
    have hJ0 : (J.erase z0).card = k - c0 := by
      dsimp [c0]; by_cases h : z0 ∈ J <;> simp [h, Finset.card_erase_of_mem, Finset.erase_eq_of_notMem, hJ]
    have hInt : (I.erase z0 ∩ J.erase z0).card = lt := by
      dsimp [lt]; congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
    have hUn : (I.erase z0 ∪ J.erase z0).card + lt = (k - r0) + (k - c0) := by
      rw [← hInt, Finset.card_union_add_card_inter, hI0, hJ0]
    have hsub : I.erase z0 ∪ J.erase z0 ⊆ Finset.univ.erase z0 := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hFeq : F = (Finset.univ.erase z0) \ (I.erase z0 ∪ J.erase z0) := by
      ext x; simp only [F, S, T, Finset.mem_erase, Finset.mem_inter, Finset.mem_compl,
                        Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, and_true]
      tauto
    have hmcard : (Finset.univ.erase z0).card = m := by simp [m]
    have hle : (I.erase z0 ∪ J.erase z0).card ≤ m := by rw [← hmcard]; exact Finset.card_le_card hsub
    have hFc : F.card = m - (I.erase z0 ∪ J.erase z0).card := by
      rw [hFeq, Finset.card_sdiff_of_subset hsub, hmcard]
    have hr0k : r0 ≤ k := by dsimp [r0]; by_cases h : z0 ∈ I <;> simp [h]; rw [← hI]; exact Finset.card_pos.mpr ⟨z0, h⟩
    have hc0k : c0 ≤ k := by dsimp [c0]; by_cases h : z0 ∈ J <;> simp [h]; rw [← hJ]; exact Finset.card_pos.mpr ⟨z0, h⟩
    omega
  have hDpos : (0 : ℝ) < (denomD n : ℝ) := denomD_pos_real hn
  have hDne : (denomD n : ℝ) ≠ 0 := hDpos.ne'
  have hdm : derFast m = numDerangements m := derFast_eq m
  have hdm1 : derFast (m - 1) = numDerangements (m - 1) := derFast_eq (m - 1)
  have hm1_eq : n - 2 = m - 1 := by omega
  have htStar : tStar n = (((m - 1) * derFast (m - 1) : ℕ) : ℝ) / (denomD n : ℝ) := by
    unfold tStar; rw [hdm1, hm1_eq]
  have haStar : aStar n = (derFast m : ℝ) / (denomD n : ℝ) := by
    unfold aStar; rw [hdm]
  have hbStar : bStar n = ((derFast m + derFast (m - 1) : ℕ) : ℝ) / (denomD n : ℝ) := by
    unfold bStar; rw [hdm, hdm1, hm1_eq]
  -- Helper for Case 1 & 2a: when `z0 ∉ S` (`z0 ∈ I`)!
  have hcase_z0_in_I : ∀ (I' J' : Finset (Fin n)), I'.card = k → J'.card = k → z0 ∈ I' →
      subPerm (Xstar n) I'ᶜ J'ᶜ =
      (if z0 ∈ J' then (bStar n) ^ qp else aStar n * (bStar n) ^ (qp - 1)) *
        (Ncount qp ((I'ᶜ ∩ J'ᶜ).erase z0).card : ℝ) := by
    intro I' J' hI' hJ' hzI'
    set S' := I'ᶜ; set T' := J'ᶜ; set F' := (S' ∩ T').erase z0
    have hS' : S'.card = qp := by simp [S', qp, Finset.card_compl, hI']
    have hT' : T'.card = qp := by simp [T', qp, Finset.card_compl, hJ']
    have hFS' : F' ⊆ S' := fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
    have hFT' : F' ⊆ T' := fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
    have hnotS' : z0 ∉ S' := Finset.mem_compl.not.mpr (not_not.mpr hzI')
    have hprod_eq : ∀ e : T' ≃ S',
        ∏ j : T', Xstar n (e j).1 j.1 =
        if ∀ x : T', x.1 ∈ F' → (e x).1 ≠ x.1 then
          (if z0 ∈ J' then (bStar n) ^ qp else aStar n * (bStar n) ^ (qp - 1))
        else 0 := fun e => by
      by_cases hav : ∀ x : T', x.1 ∈ F' → (e x).1 ≠ x.1
      · rw [if_pos hav]
        have hne_all : ∀ j : T', j.1 ≠ z0 → (e j).1 ≠ j.1 := fun j hj0 => by
          by_cases hjS : j.1 ∈ S'
          · exact hav j (Finset.mem_erase.mpr ⟨hj0, Finset.mem_inter.mpr ⟨hjS, j.2⟩⟩)
          · intro hEq; exact hjS (hEq ▸ (e j).2)
        have he_nz : ∀ j : T', (e j).1.val ≠ 0 := fun j hv => hnotS' ((show (e j).1 = z0 from Fin.ext hv) ▸ (e j).2)
        by_cases hzJ' : z0 ∈ J'
        · rw [if_pos hzJ']
          have hnotT' : z0 ∉ T' := Finset.mem_compl.not.mpr (not_not.mpr hzJ')
          have ht : ∀ j : T', Xstar n (e j).1 j.1 = bStar n := fun j => by
            have hj0 : j.1 ≠ z0 := fun h => hnotT' (h ▸ j.2)
            have hj0v : j.1.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
            unfold Xstar; simp [he_nz j, hj0v, hne_all j hj0]
          rw [Finset.prod_congr rfl (fun j _ => ht j), Finset.prod_const, Finset.card_univ, Fintype.card_coe, hT']
        · rw [if_neg hzJ']
          have hzT' : z0 ∈ T' := Finset.mem_compl.mpr hzJ'
          let z0T : T' := ⟨z0, hzT'⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0T)]
          have h0 : Xstar n (e z0T).1 z0T.1 = aStar n := by
            unfold Xstar; simp [he_nz z0T, z0T, z0]
          have ht : ∀ j ∈ Finset.univ.erase z0T, Xstar n (e j).1 j.1 = bStar n := fun j hj => by
            have hj0 : j.1 ≠ z0 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
            have hj0v : j.1.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
            unfold Xstar; simp [he_nz j, hj0v, hne_all j hj0]
          rw [h0, Finset.prod_congr rfl ht, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ z0T),
              Finset.card_univ, Fintype.card_coe, hT']
      · rw [if_neg hav]
        push Not at hav; rcases hav with ⟨x₀, hx₀F, heq⟩
        have hx0_ne : x₀.1 ≠ z0 := (Finset.mem_erase.mp hx₀F).1
        have hx0v : x₀.1.val ≠ 0 := fun hv => hx0_ne (Fin.ext hv)
        exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by unfold Xstar; simp [heq, hx0v])
    unfold subPerm
    rw [Finset.sum_congr rfl (fun e _ => hprod_eq e), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_comm, card_avoid_bijections hS' hT' hFS' hFT']
  -- Split into the 4 `(z0 ∈ I, z0 ∈ J)` cases!
  by_cases hzI : z0 ∈ I
  · by_cases hzJ : z0 ∈ J
    · have hr0 : r0 = 1 := if_pos hzI
      have hc0 : c0 = 1 := if_pos hzJ
      have h1 := hcase_z0_in_I I J hI hJ hzI
      rw [if_pos hzJ] at h1
      rw [h1, hFcard, hbStar, div_pow]
      unfold compPermInt
      simp only [sNat_eq, sInt_eq, hr0, hc0, beq_self_eq_true, Bool.and_self, ↓reduceIte, m, qp]
      push_cast; ring
    · have hr0 : r0 = 1 := if_pos hzI
      have hc0 : c0 = 0 := if_neg hzJ
      have hqp1 : 1 ≤ qp := by
        have : z0 ∈ T := Finset.mem_compl.mpr hzJ
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨z0, this⟩
        omega
      have h1 := hcase_z0_in_I I J hI hJ hzI
      rw [if_neg hzJ] at h1
      rw [h1, hFcard, haStar, hbStar, div_pow]
      unfold compPermInt
      simp only [sNat_eq, sInt_eq, hr0, hc0, beq_self_eq_true, show (0 == 1) = false by decide, Bool.and_false, Bool.false_eq_true,
                 ↓reduceIte, Nat.add_zero, m, qp]
      have hDpow : (denomD n : ℝ) ^ (n - k) = (denomD n : ℝ) * (denomD n : ℝ) ^ (n - k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
      push_cast; rw [hDpow]; field_simp [hDne, pow_ne_zero (n - k - 1) hDne]
  · by_cases hzJ : z0 ∈ J
    · have hr0 : r0 = 0 := if_neg hzI
      have hc0 : c0 = 1 := if_pos hzJ
      have hqp1 : 1 ≤ qp := by
        have : z0 ∈ S := Finset.mem_compl.mpr hzI
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨z0, this⟩
        omega
      rw [← Xstar_transpose, subPerm_transpose]
      have h1 := hcase_z0_in_I J I hJ hI hzJ
      rw [if_neg hzI, show (Jᶜ ∩ Iᶜ).erase z0 = F by ext x; simp [F, S, T, and_comm]] at h1
      rw [h1, hFcard, haStar, hbStar, div_pow]
      unfold compPermInt
      simp only [sNat_eq, sInt_eq, hr0, hc0, show (0 == 1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                 Nat.zero_add, beq_self_eq_true, m, qp]
      have hDpow : (denomD n : ℝ) ^ (n - k) = (denomD n : ℝ) * (denomD n : ℝ) ^ (n - k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
      push_cast; rw [hDpow]; field_simp [hDne, pow_ne_zero (n - k - 1) hDne]
    · -- Case 3: `z0 ∉ I ∧ z0 ∉ J` (`r0 = 0, c0 = 0`)!
      have hr0 : r0 = 0 := if_neg hzI
      have hc0 : c0 = 0 := if_neg hzJ
      have hzS : z0 ∈ S := Finset.mem_compl.mpr hzI
      have hzT : z0 ∈ T := Finset.mem_compl.mpr hzJ
      have hqp1 : 1 ≤ qp := by have := Finset.card_pos.mpr ⟨z0, hzS⟩; omega
      let z0S : S := ⟨z0, hzS⟩
      let z0T : T := ⟨z0, hzT⟩
      let Av : Finset (T ≃ S) := Finset.univ.filter (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1)
      let AvFix : Finset (T ≃ S) := Av.filter (fun e : T ≃ S => e z0T = z0S)
      let AvMov : Finset (T ≃ S) := Av.filter (fun e : T ≃ S => e z0T ≠ z0S)
      have hAv_card : (Av.card : ℝ) = (Ncount qp F.card : ℝ) := card_avoid_bijections hS hT hFS hFT
      -- `AvFix` bijects with `(T.erase z0) ≃ (S.erase z0)` avoiding `F`, so `AvFix.card = Ncount (qp - 1) F.card`!
      have hFix_card : (AvFix.card : ℝ) = (Ncount (qp - 1) F.card : ℝ) := by
        have hSe : (S.erase z0).card = qp - 1 := by rw [Finset.card_erase_of_mem hzS, hS]
        have hTe : (T.erase z0).card = qp - 1 := by rw [Finset.card_erase_of_mem hzT, hT]
        have hFSe : F ⊆ S.erase z0 := fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hFS hx⟩
        have hFTe : F ⊆ T.erase z0 := fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hFT hx⟩
        have hbij : AvFix.card = (Finset.univ.filter (fun f : (T.erase z0) ≃ (S.erase z0) =>
            ∀ x : T.erase z0, x.1 ∈ F → (f x).1 ≠ x.1)).card := by
          refine Finset.card_bij
            (fun e he =>
              let hfix : e z0T = z0S := (Finset.mem_filter.mp he).2
              { toFun := fun ⟨y, hy⟩ => ⟨(e ⟨y, (Finset.mem_erase.mp hy).2⟩).1,
                  Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hy).1 (congrArg Subtype.val
                    (e.injective (Subtype.ext h0 |>.trans hfix.symm))), (e ⟨y, _⟩).2⟩⟩
                invFun := fun ⟨z, hz⟩ => ⟨(e.symm ⟨z, (Finset.mem_erase.mp hz).2⟩).1,
                  Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hz).1 (by
                    have : e.symm ⟨z, (Finset.mem_erase.mp hz).2⟩ = z0T := Subtype.ext h0
                    have := congrArg (fun t => (e t).1) this; simpa [hfix, z0S] using this), (e.symm ⟨z, _⟩).2⟩⟩
                left_inv := fun ⟨y, _⟩ => Subtype.ext (by dsimp only; simp only [Subtype.coe_eta, e.symm_apply_apply])
                right_inv := fun ⟨z, _⟩ => Subtype.ext (by dsimp only; simp only [Subtype.coe_eta, e.apply_symm_apply]) })
            (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨y, hy⟩ hyF =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 ⟨y, (Finset.mem_erase.mp hy).2⟩ hyF⟩)
            (fun e₁ h1 e₂ h2 hEq => Equiv.ext fun x => Subtype.ext (by
              by_cases hx : x = z0T
              · subst hx; exact congrArg Subtype.val ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
              · have hxm : x.1 ∈ T.erase z0 := Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩
                exact congrArg (fun f : (T.erase z0) ≃ (S.erase z0) => (f ⟨x.1, hxm⟩).1) hEq))
            (fun f hf => by
              let e : T ≃ S :=
                { toFun := fun x => if hx : x = z0T then z0S else
                    let y := f ⟨x.1, Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩⟩
                    ⟨y.1, (Finset.mem_erase.mp y.2).2⟩
                  invFun := fun y => if hy : y = z0S then z0T else
                    let x := f.symm ⟨y.1, Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.2⟩⟩
                    ⟨x.1, (Finset.mem_erase.mp x.2).2⟩
                  left_inv := fun x => by
                    by_cases hx : x = z0T
                    · subst hx; simp
                    · simp only [hx, ↓reduceDIte]
                      let hxm : x.1 ∈ T.erase z0 := Finset.mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.2⟩
                      have hne : (⟨(f ⟨x.1, hxm⟩).1, (Finset.mem_erase.mp (f ⟨x.1, hxm⟩).2).2⟩ : S) ≠ z0S := fun h =>
                        (Finset.mem_erase.mp (f ⟨x.1, hxm⟩).2).1 (congrArg Subtype.val h)
                      simp only [hne, ↓reduceDIte]
                      exact Subtype.ext (by simp only [Subtype.coe_eta, f.symm_apply_apply])
                  right_inv := fun y => by
                    by_cases hy : y = z0S
                    · subst hy; simp
                    · simp only [hy, ↓reduceDIte]
                      let hym : y.1 ∈ S.erase z0 := Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.2⟩
                      have hne : (⟨(f.symm ⟨y.1, hym⟩).1, (Finset.mem_erase.mp (f.symm ⟨y.1, hym⟩).2).2⟩ : T) ≠ z0T := fun h =>
                        (Finset.mem_erase.mp (f.symm ⟨y.1, hym⟩).2).1 (congrArg Subtype.val h)
                      simp only [hne, ↓reduceDIte]
                      exact Subtype.ext (by simp only [Subtype.coe_eta, f.apply_symm_apply]) }
              refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxF => ?_⟩, by simp [e]⟩,
                Equiv.ext fun ⟨y, hy⟩ => Subtype.ext ?_⟩
              · have hne : x ≠ z0T := fun h => (Finset.mem_erase.mp hxF).1 (congrArg Subtype.val h)
                simpa [e, hne] using (Finset.mem_filter.mp hf).2 ⟨x.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxF).1, x.2⟩⟩ hxF
              · have hne : (⟨y, (Finset.mem_erase.mp hy).2⟩ : T) ≠ z0T := fun h => (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h)
                simp [e, hne])
        rw [hbij]; exact card_avoid_bijections hSe hTe hFSe hFTe
      have hMov_card : (AvMov.card : ℝ) = (Ncount qp F.card : ℝ) - (Ncount (qp - 1) F.card : ℝ) := by
        have hadd : AvFix.card + AvMov.card = Av.card := by
          simpa [AvFix, AvMov] using Finset.sum_filter_add_sum_filter_not Av (fun e : T ≃ S => e z0T = z0S) (fun _ => (1 : ℕ))
        have hR : (AvFix.card : ℝ) + (AvMov.card : ℝ) = (Av.card : ℝ) := by exact_mod_cast hadd
        linarith [hAv_card, hFix_card]
      -- Evaluate `subPerm (Xstar n) S T` by splitting `e ∈ AvFix`, `e ∈ AvMov`, `e ∉ Av`!
      have hsum_split : subPerm (Xstar n) S T =
          (∑ e ∈ AvFix, ∏ j : T, Xstar n (e j).1 j.1) + ∑ e ∈ AvMov, ∏ j : T, Xstar n (e j).1 j.1 := by
        unfold subPerm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : T ≃ S => ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1)]
        have h0 : ∑ e ∈ Finset.univ.filter (fun e : T ≃ S => ¬ ∀ x : T, x.1 ∈ F → (e x).1 ≠ x.1),
            ∏ j : T, Xstar n (e j).1 j.1 = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at he
          rcases he with ⟨x₀, hx₀F, heq⟩
          have hx0v : x₀.1.val ≠ 0 := fun hv => (Finset.mem_erase.mp hx₀F).1 (Fin.ext hv)
          exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by unfold Xstar; simp [heq, hx0v])
        rw [h0, add_zero]
        exact (Finset.sum_filter_add_sum_filter_not Av (fun e : T ≃ S => e z0T = z0S) _).symm
      have hFix_val : ∑ e ∈ AvFix, ∏ j : T, Xstar n (e j).1 j.1 =
          tStar n * (bStar n) ^ (qp - 1) * (Ncount (qp - 1) F.card : ℝ) := by
        have ht : ∀ e ∈ AvFix, ∏ j : T, Xstar n (e j).1 j.1 = tStar n * (bStar n) ^ (qp - 1) := by
          intro e he
          have hfix : e z0T = z0S := (Finset.mem_filter.mp he).2
          have hav := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0T)]
          have h0 : Xstar n (e z0T).1 z0T.1 = tStar n := by rw [hfix]; unfold Xstar; simp [z0S, z0T, z0]
          have hrest : ∀ j ∈ Finset.univ.erase z0T, Xstar n (e j).1 j.1 = bStar n := fun j hj => by
            have hj0 : j.1 ≠ z0 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
            have hej0 : (e j).1 ≠ z0 := fun h => (Finset.mem_erase.mp hj).1 (e.injective (Subtype.ext h |>.trans hfix.symm))
            have hne : (e j).1 ≠ j.1 := by
              by_cases hjS : j.1 ∈ S
              · exact hav j (Finset.mem_erase.mpr ⟨hj0, Finset.mem_inter.mpr ⟨hjS, j.2⟩⟩)
              · intro hEq; exact hjS (hEq ▸ (e j).2)
            have hj0v : j.1.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
            have hej0v : (e j).1.val ≠ 0 := fun hv => hej0 (Fin.ext hv)
            unfold Xstar; simp [hej0v, hj0v, hne]
          rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ z0T),
              Finset.card_univ, Fintype.card_coe, hT]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_comm, hFix_card]
      have hMov_val : ∑ e ∈ AvMov, ∏ j : T, Xstar n (e j).1 j.1 =
          if 2 ≤ qp then (aStar n) ^ 2 * (bStar n) ^ (qp - 2) * ((Ncount qp F.card : ℝ) - (Ncount (qp - 1) F.card : ℝ)) else 0 := by
        by_cases hqp2 : 2 ≤ qp
        · rw [if_pos hqp2]
          have ht : ∀ e ∈ AvMov, ∏ j : T, Xstar n (e j).1 j.1 = (aStar n) ^ 2 * (bStar n) ^ (qp - 2) := by
            intro e he
            have hmov : e z0T ≠ z0S := (Finset.mem_filter.mp he).2
            have hav := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
            let j1 : T := e.symm z0S
            have hj1_ne : j1 ≠ z0T := fun h => hmov (by rw [← h]; simp [j1])
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0T),
                ← Finset.mul_prod_erase (Finset.univ.erase z0T) _ (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩)]
            have h0 : Xstar n (e z0T).1 z0T.1 = aStar n := by
              have hnez : (e z0T).1.val ≠ 0 := fun hv => hmov (Subtype.ext (Fin.ext hv))
              unfold Xstar; simp [hnez, z0T, z0]
            have h1 : Xstar n (e j1).1 j1.1 = aStar n := by
              have hej1 : (e j1).1 = z0 := by simp [j1, z0S]
              have hj1v : j1.1.val ≠ 0 := fun hv => hj1_ne (Subtype.ext (Fin.ext hv))
              unfold Xstar; simp [hej1, hj1v, z0]
            have hrest : ∀ j ∈ (Finset.univ.erase z0T).erase j1, Xstar n (e j).1 j.1 = bStar n := fun j hj => by
              have hjj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
              have hj0 : j.1 ≠ z0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Subtype.ext h)
              have hej0 : (e j).1 ≠ z0 := fun h => hjj1 (e.injective ((show e j = z0S from Subtype.ext h).trans (by simp [j1])))
              have hne : (e j).1 ≠ j.1 := by
                by_cases hjS : j.1 ∈ S
                · exact hav j (Finset.mem_erase.mpr ⟨hj0, Finset.mem_inter.mpr ⟨hjS, j.2⟩⟩)
                · intro hEq; exact hjS (hEq ▸ (e j).2)
              have hj0v : j.1.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
              have hej0v : (e j).1.val ≠ 0 := fun hv => hej0 (Fin.ext hv)
              unfold Xstar; simp [hej0v, hj0v, hne]
            rw [h0, h1, Finset.prod_congr rfl hrest, Finset.prod_const,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩),
                Finset.card_erase_of_mem (Finset.mem_univ z0T), Finset.card_univ, Fintype.card_coe, hT]
            have hsub2 : qp - 1 - 1 = qp - 2 := by omega
            rw [hsub2]; ring
          rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_comm, hMov_card]
        · rw [if_neg hqp2]
          have hqp_eq1 : qp = 1 := by omega
          have hempty : AvMov = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            have hmov : e z0T ≠ z0S := (Finset.mem_filter.mp he).2
            have hS1 : S = {z0} := (Finset.card_eq_one.mp (hS.trans hqp_eq1)).elim fun a ha => by
              have : z0 = a := Finset.mem_singleton.mp (ha ▸ hzS); rwa [this]
            exact hmov (Subtype.ext (Finset.mem_singleton.mp (hS1 ▸ (e z0T).2)))
          rw [hempty, Finset.sum_empty]
      rw [hsum_split, hFix_val, hMov_val, hFcard, htStar, haStar, hbStar]
      unfold compPermInt
      simp only [sNat_eq, sInt_eq, hr0, hc0, show (0 == 1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                 Nat.add_zero, m, qp]
      by_cases hqp2 : 2 ≤ qp
      · rw [if_pos hqp2, if_pos hqp2, div_pow, div_pow, div_pow]
        have hDpow1 : (denomD n : ℝ) ^ (n - k) = (denomD n : ℝ) * (denomD n : ℝ) ^ (n - k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
        have hDpow2 : (denomD n : ℝ) ^ (n - k) = (denomD n : ℝ) ^ 2 * (denomD n : ℝ) ^ (n - k - 2) := by
          rw [← pow_add, show 2 + (n - k - 2) = n - k by omega]
        push_cast
        rw [div_mul_div_comm, div_mul_div_comm, ← hDpow1, ← hDpow2,
            div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        congr 1; ring
      · rw [if_neg hqp2, if_neg hqp2, add_zero, div_pow]
        have hDpow1 : (denomD n : ℝ) ^ (n - k) = (denomD n : ℝ) * (denomD n : ℝ) ^ (n - k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
        push_cast; rw [div_mul_div_comm, ← hDpow1, div_mul_eq_mul_div]

/-! ### 4. Five-edge-type tangent basis and 5-mode elementary decomposition -/

def basisV (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0) +
    (if i = a ∧ j = b then 1 else 0) -
    (if i = a ∧ j.val = 0 then 1 else 0) -
    (if i.val = 0 ∧ j = b then 1 else 0)

lemma basisV_transpose {n : ℕ} (a b : Fin n) : (basisV n a b)ᵀ = basisV n b a := by
  ext i j
  simp only [Matrix.transpose_apply, basisV, and_comm (a := j.val = 0), and_comm (a := j = a)]
  ring

lemma basisV_perm_conj {n : ℕ} {hn : 0 < n} (π : Perm (Fin n)) (hπ0 : π ⟨0, hn⟩ = ⟨0, hn⟩)
    (a b : Fin n) :
    (fun i j => basisV n (π a) (π b) (π i) (π j)) = basisV n a b := by
  ext i j; simp only [basisV]
  have hz : ∀ x : Fin n, (π x).val = 0 ↔ x.val = 0 := fun x => by
    constructor
    · intro h; have : π x = π ⟨0, hn⟩ := (Fin.ext h).trans hπ0.symm
      exact congrArg Fin.val (π.injective this)
    · intro h; have : x = ⟨0, hn⟩ := Fin.ext h; rw [this, hπ0]
  simp only [hz, π.injective.eq_iff]

lemma InTangent_eq_sum_basisV {n : ℕ} (hn : 4 ≤ n) {V : Matrix (Fin n) (Fin n) ℝ} (hV : InTangent V) :
    let z0 : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := Finset.univ.erase z0
    V = ∑ a ∈ S, ∑ b ∈ S.erase a, V a b • basisV n a b := by
  intro z0 S
  have hVii : ∀ i : Fin n, i.val ≠ 0 → V i i = 0 := fun i hi =>
    hV.2 i i (by intro h; rcases h with hne | h0; exact hne rfl; exact hi h0)
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, basisV]
  have hrow : ∀ a ∈ S, ∑ b ∈ S.erase a, V a b = -V a z0 := fun a ha => by
    have ha0 : a ≠ z0 := (Finset.mem_erase.mp ha).1
    have ha0v : a.val ≠ 0 := fun hv => ha0 (Fin.ext hv)
    have h := hV.1.1 a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩),
        hVii a ha0v, zero_add] at h
    linarith
  have hcol : ∀ b ∈ S, ∑ a ∈ S.erase b, V a b = -V z0 b := fun b hb => by
    have hb0 : b ≠ z0 := (Finset.mem_erase.mp hb).1
    have hb0v : b.val ≠ 0 := fun hv => hb0 (Fin.ext hv)
    have h := hV.1.2 b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩),
        hVii b hb0v, zero_add] at h
    linarith
  have htot : ∑ a ∈ S, ∑ b ∈ S.erase a, V a b = V z0 z0 := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_neg_distrib]
    have h := hV.1.2 z0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
  by_cases hi0 : i.val = 0
  · have hi_eq : i = z0 := Fin.ext hi0
    subst hi_eq
    by_cases hj0 : j.val = 0
    · have hj_eq : j = z0 := Fin.ext hj0; subst hj_eq
      have hterm : ∀ a ∈ S, ∀ b ∈ S.erase a,
          V a b * ((if z0.val = 0 ∧ z0.val = 0 then (1 : ℝ) else 0) + (if z0 = a ∧ z0 = b then 1 else 0) -
            (if z0 = a ∧ z0.val = 0 then 1 else 0) - (if z0.val = 0 ∧ z0 = b then 1 else 0)) = V a b := by
        intro a ha b hb
        have ha0 : z0 ≠ a := (Finset.mem_erase.mp ha).1.symm
        have hb0 : z0 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1.symm
        simp [z0, ha0, hb0]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb, htot]
    · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨fun h => hj0 (congrArg Fin.val h), Finset.mem_univ j⟩
      have hterm : ∀ a ∈ S, ∀ b ∈ S.erase a,
          V a b * ((if z0.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0) + (if z0 = a ∧ j = b then 1 else 0) -
            (if z0 = a ∧ j.val = 0 then 1 else 0) - (if z0.val = 0 ∧ j = b then 1 else 0)) =
          if b = j then -V a b else 0 := by
        intro a ha b _
        have ha0 : z0 ≠ a := (Finset.mem_erase.mp ha).1.symm
        by_cases hbj : b = j
        · subst hbj; simp [z0, hj0, ha0]
        · simp [z0, hj0, ha0, hbj, Ne.symm hbj]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
      have hsumj : ∑ a ∈ S, ∑ b ∈ S.erase a, (if b = j then -V a b else 0) =
          ∑ a ∈ S.erase j, -V a j := by
        rw [← Finset.add_sum_erase S _ hjS]
        have h0 : ∑ b ∈ S.erase j, (if b = j then -V j b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hja : j ∈ S.erase a := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1.symm, hjS⟩
        rw [Finset.sum_ite_eq', if_pos hja]
      rw [hsumj, Finset.sum_neg_distrib, hcol j hjS, neg_neg]
  · have hiS : i ∈ S := Finset.mem_erase.mpr ⟨fun h => hi0 (congrArg Fin.val h), Finset.mem_univ i⟩
    by_cases hj0 : j.val = 0
    · have hj_eq : j = z0 := Fin.ext hj0; subst hj_eq
      have hterm : ∀ a ∈ S, ∀ b ∈ S.erase a,
          V a b * ((if i.val = 0 ∧ z0.val = 0 then (1 : ℝ) else 0) + (if i = a ∧ z0 = b then 1 else 0) -
            (if i = a ∧ z0.val = 0 then 1 else 0) - (if i.val = 0 ∧ z0 = b then 1 else 0)) =
          if a = i then -V a b else 0 := by
        intro a _ b hb
        have hb0 : z0 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1.symm
        by_cases hai : a = i
        · subst hai; simp [z0, hi0, hb0]
        · simp [z0, hi0, hb0, hai, Ne.symm hai]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
      rw [← Finset.add_sum_erase S _ hiS]
      have h0 : ∑ a ∈ S.erase i, ∑ b ∈ S.erase a, (if a = i then -V a b else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun _ _ => by simp [(Finset.mem_erase.mp ha).1]
      rw [h0, add_zero]
      simp only [↓reduceIte, Finset.sum_neg_distrib, hrow i hiS, neg_neg]
    · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨fun h => hj0 (congrArg Fin.val h), Finset.mem_univ j⟩
      have hterm : ∀ a ∈ S, ∀ b ∈ S.erase a,
          V a b * ((if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0) + (if i = a ∧ j = b then 1 else 0) -
            (if i = a ∧ j.val = 0 then 1 else 0) - (if i.val = 0 ∧ j = b then 1 else 0)) =
          if a = i ∧ b = j then V a b else 0 := by
        intro a _ b _
        by_cases hai : a = i
        · subst hai; by_cases hbj : b = j
          · subst hbj; simp [hi0, hj0]
          · simp [hi0, hj0, hbj, Ne.symm hbj]
        · by_cases hbj : b = j
          · subst hbj; simp [hi0, hj0, hai, Ne.symm hai]
          · simp [hi0, hj0, hai, Ne.symm hai, hbj, Ne.symm hbj]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
      rw [← Finset.add_sum_erase S _ hiS]
      have h0 : ∑ a ∈ S.erase i, ∑ b ∈ S.erase a, (if a = i ∧ b = j then V a b else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun _ _ => by simp [(Finset.mem_erase.mp ha).1]
      rw [h0, add_zero]
      simp only [true_and]
      by_cases hij : i = j
      · subst hij; rw [hVii i hi0]
        symm; exact Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_erase.mp hb).1]
      · have hji : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hjS⟩
        rw [Finset.sum_ite_eq', if_pos hji]

/-- A symmetric, transpose- and `S_{n-1}`-invariant bilinear form on `Matrix (Fin n) (Fin n) ℝ`. -/
structure SymBilin (n : ℕ) where
  fn : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ
  add_left : ∀ A B C, fn (A + B) C = fn A C + fn B C
  smul_left : ∀ (c : ℝ) A C, fn (c • A) C = c * fn A C
  symm : ∀ A B, fn A B = fn B A
  trans_inv : ∀ A B, fn Aᵀ Bᵀ = fn A B
  perm_inv : ∀ (π : Perm (Fin n)) (hn : 0 < n), π ⟨0, hn⟩ = ⟨0, hn⟩ →
    ∀ A B, fn (fun i j => A (π i) (π j)) (fun i j => B (π i) (π j)) = fn A B

lemma SymBilin.zero_left {n : ℕ} (B : SymBilin n) (C : Matrix (Fin n) (Fin n) ℝ) : B.fn 0 C = 0 := by
  have h := B.smul_left 0 0 C; simpa using h

lemma SymBilin.sum_left {n : ℕ} {ι : Type} (B : SymBilin n) (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    B.fn (∑ x ∈ s, f x) C = ∑ x ∈ s, B.fn (f x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B.zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, B.add_left, ih, Finset.sum_insert ha]

lemma SymBilin.sum_right {n : ℕ} {ι : Type} (B : SymBilin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset ι) (g : ι → Matrix (Fin n) (Fin n) ℝ) :
    B.fn A (∑ x ∈ s, g x) = ∑ x ∈ s, B.fn A (g x) := by
  rw [B.symm, B.sum_left]; exact Finset.sum_congr rfl fun _ _ => B.symm _ _

lemma SymBilin.smul_right {n : ℕ} (B : SymBilin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : B.fn A (c • C) = c * B.fn A C := by
  rw [B.symm, B.smul_left, B.symm]

private lemma exists_perm_fix0_2 {n : ℕ} (hn : 4 ≤ n) {a b : Fin n}
    (ha : a.val ≠ 0) (hb : b.val ≠ 0) (hab : a ≠ b) :
    ∃ π : Perm (Fin n), π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ π ⟨1, by omega⟩ = a ∧ π ⟨2, by omega⟩ = b := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let σ1 : Perm (Fin n) := Equiv.swap z1 a
  let σ2 : Perm (Fin n) := Equiv.swap (σ1 z2) b
  have hz01 : z0 ≠ z1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z0, z1])
  have hz02 : z0 ≠ z2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z0, z2])
  have hz12 : z1 ≠ z2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z1, z2])
  have ha0 : z0 ≠ a := fun h => ha (congrArg Fin.val h.symm)
  have hb0 : z0 ≠ b := fun h => hb (congrArg Fin.val h.symm)
  have hσ1_0 : σ1 z0 = z0 := Equiv.swap_apply_of_ne_of_ne hz01 ha0
  have hσ1_20 : σ1 z2 ≠ z0 := fun h => hz02 (σ1.injective (hσ1_0.trans h.symm))
  have hσ1_2a : σ1 z2 ≠ a := fun h => hz12 (σ1.injective (by rw [h]; simp [σ1]))
  refine ⟨σ2 * σ1, ?_, ?_, ?_⟩
  · show σ2 (σ1 z0) = z0
    rw [hσ1_0]
    exact Equiv.swap_apply_of_ne_of_ne hσ1_20.symm hb0
  · show σ2 (σ1 z1) = a
    rw [show σ1 z1 = a from Equiv.swap_apply_left z1 a]
    exact Equiv.swap_apply_of_ne_of_ne hσ1_2a.symm hab
  · show σ2 (σ1 z2) = b
    exact Equiv.swap_apply_left (σ1 z2) b

private lemma exists_perm_fix0_3 {n : ℕ} (hn : 4 ≤ n) {a b c : Fin n}
    (ha : a.val ≠ 0) (hb : b.val ≠ 0) (hc : c.val ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ π : Perm (Fin n), π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      π ⟨1, by omega⟩ = a ∧ π ⟨2, by omega⟩ = b ∧ π ⟨3, by omega⟩ = c := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  rcases exists_perm_fix0_2 hn ha hb hab with ⟨σ, h0, h1, h2⟩
  let τ : Perm (Fin n) := Equiv.swap (σ z3) c
  have h30 : σ z3 ≠ z0 := fun h => (by intro hh; exact absurd (congrArg Fin.val hh) (by simp [z3, z0]) : z3 ≠ z0) (σ.injective (h.trans h0.symm))
  have h3a : σ z3 ≠ a := fun h => (by intro hh; exact absurd (congrArg Fin.val hh) (by simp [z3, z1]) : z3 ≠ z1) (σ.injective (h.trans h1.symm))
  have h3b : σ z3 ≠ b := fun h => (by intro hh; exact absurd (congrArg Fin.val hh) (by simp [z3, z2]) : z3 ≠ z2) (σ.injective (h.trans h2.symm))
  have hc0 : z0 ≠ c := fun h => hc (congrArg Fin.val h.symm)
  refine ⟨τ * σ, ?_, ?_, ?_, ?_⟩
  · show τ (σ z0) = z0; rw [h0]; exact Equiv.swap_apply_of_ne_of_ne h30.symm hc0
  · show τ (σ z1) = a; rw [h1]; exact Equiv.swap_apply_of_ne_of_ne h3a.symm hac
  · show τ (σ z2) = b; rw [h2]; exact Equiv.swap_apply_of_ne_of_ne h3b.symm hbc
  · show τ (σ z3) = c; exact Equiv.swap_apply_left (σ z3) c

private lemma exists_perm_fix0_4 {n : ℕ} (hn : 5 ≤ n) {a b c d : Fin n}
    (ha : a.val ≠ 0) (hb : b.val ≠ 0) (hc : c.val ≠ 0) (hd : d.val ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ π : Perm (Fin n), π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      π ⟨1, by omega⟩ = a ∧ π ⟨2, by omega⟩ = b ∧ π ⟨3, by omega⟩ = c ∧ π ⟨4, by omega⟩ = d := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  let z4 : Fin n := ⟨4, by omega⟩
  rcases exists_perm_fix0_3 (by omega) ha hb hc hab hac hbc with ⟨σ, h0, h1, h2, h3⟩
  let τ : Perm (Fin n) := Equiv.swap (σ z4) d
  have h40 : σ z4 ≠ z0 := fun h => (by intro hh; exact absurd (congrArg Fin.val hh) (by simp [z4, z0]) : z4 ≠ z0) (σ.injective (h.trans h0.symm))
  have h4a : σ z4 ≠ a := fun h => (by intro hh; exact absurd (congrArg Fin.val hh) (by simp [z4, z1]) : z4 ≠ z1) (σ.injective (h.trans h1.symm))
  have h4b : σ z4 ≠ b := fun h => (by intro hh; exact absurd (congrArg Fin.val hh) (by simp [z4, z2]) : z4 ≠ z2) (σ.injective (h.trans h2.symm))
  have h4c : σ z4 ≠ c := fun h => (by intro hh; exact absurd (congrArg Fin.val hh) (by simp [z4, z3]) : z4 ≠ z3) (σ.injective (h.trans h3.symm))
  have hd0 : z0 ≠ d := fun h => hd (congrArg Fin.val h.symm)
  refine ⟨τ * σ, ?_, ?_, ?_, ?_, ?_⟩
  · show τ (σ z0) = z0; rw [h0]; exact Equiv.swap_apply_of_ne_of_ne h40.symm hd0
  · show τ (σ z1) = a; rw [h1]; exact Equiv.swap_apply_of_ne_of_ne h4a.symm had
  · show τ (σ z2) = b; rw [h2]; exact Equiv.swap_apply_of_ne_of_ne h4b.symm hbd
  · show τ (σ z3) = c; rw [h3]; exact Equiv.swap_apply_of_ne_of_ne h4c.symm hcd
  · show τ (σ z4) = d; exact Equiv.swap_apply_left (σ z4) d

/-- **5-Mode Quadratic Form Bounds (Table `tab:modes`, zero spectral theory!)**:
For any `SymBilin n` (`4 ≤ n`, `m = n - 1`), let `(A, Bv, C, D, E)` be its 5 edge-type pair values,
and let `modeVal B k` (`k = 0..4`) be its 5 mode eigenvalues (mode `4` only active for `5 ≤ n`).
Then for every `V ∈ InTangent`:
- If `∀ k < (if 5 ≤ n then 5 else 4), g ≤ modeVal B k`, then `g * frobNormSq V ≤ B.fn V V`
  (and at `n = 4`, `B.fn V V ≥ g * frobNormSq V + (modeVal B 0 - g) * ((11 / 6 : ℝ) * (V ⟨0, _⟩ ⟨0, _⟩)^2)`).
- If `∀ k < (if 5 ≤ n then 5 else 4), modeVal B k ≤ M`, then `B.fn V V ≤ M * frobNormSq V`. -/
noncomputable def fiveEdgeVals {n : ℕ} (hn : 4 ≤ n) (B : SymBilin n) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  let A := B.fn (basisV n z1 z2) (basisV n z1 z2)
  let Bv := B.fn (basisV n z1 z2) (basisV n z2 z1)
  let C := B.fn (basisV n z1 z2) (basisV n z1 z3)
  let D := B.fn (basisV n z1 z2) (basisV n z2 z3)
  let E := if h5 : 5 ≤ n then B.fn (basisV n z1 z2) (basisV n z3 ⟨4, h5⟩) else 0
  (A, Bv, C, D, E)

noncomputable def modeEigen (n : ℕ) (vals : ℝ × ℝ × ℝ × ℝ × ℝ) (k : ℕ) : ℝ :=
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let r : ℝ := m * (m - 1)
  let (A, Bv, C, D, E) := vals
  let (w, tau, ell, jv, z) : ℝ × ℝ × ℝ × ℝ × ℝ :=
    match k with
    | 0 => (r, r, 2 * r * (m - 1), r * (m - 1), r ^ 2)
    | 1 => (2 * (m - 2), 2 * (m - 2), 2 * (m - 2) ^ 2, (m - 2) ^ 2, 0)
    | 2 => (2 * m, -(2 * m), 2 * m ^ 2, -(m ^ 2), 0)
    | 3 => (1, -1, 0, 0, 0)
    | _ => (1, 1, 0, 0, 0)
  (A * w + Bv * tau + C * (ell - 2 * w) + 2 * D * (jv - tau) + E * (z + w + tau - ell - 2 * jv)) / (w + ell + z)

lemma SymBilin.eval_five_invariants {n : ℕ} (hn : 4 ≤ n) (B : SymBilin n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : InTangent V) :
    let z0 : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := Finset.univ.erase z0
    let w := ∑ i ∈ S, ∑ j ∈ S.erase i, (V i j) ^ 2
    let tau := ∑ i ∈ S, ∑ j ∈ S.erase i, V i j * V j i
    let ell := (∑ i ∈ S, (∑ j ∈ S.erase i, V i j) ^ 2) + (∑ j ∈ S, (∑ i ∈ S.erase j, V i j) ^ 2)
    let jv := ∑ i ∈ S, (∑ j ∈ S.erase i, V i j) * (∑ k ∈ S.erase i, V k i)
    let z := (∑ i ∈ S, ∑ j ∈ S.erase i, V i j) ^ 2
    let (A, Bv, C, D, E) := fiveEdgeVals hn B
    frobNormSq V = w + ell + z ∧
    B.fn V V = A * w + Bv * tau + C * (ell - 2 * w) + 2 * D * (jv - tau) + E * (z + w + tau - ell - 2 * jv) := by
  intro z0 S w tau ell jv z
  rcases hvals : fiveEdgeVals hn B with ⟨A, Bv, C, D, E⟩
  have hA : A = B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) := by
    unfold fiveEdgeVals at hvals; exact (Prod.mk.inj hvals).1.symm
  have hBv : Bv = B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨1, by omega⟩) := by
    unfold fiveEdgeVals at hvals; exact (Prod.mk.inj (Prod.mk.inj hvals).2).1.symm
  have hC : C = B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨3, by omega⟩) := by
    unfold fiveEdgeVals at hvals; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hvals).2).2).1.symm
  have hD : D = B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨3, by omega⟩) := by
    unfold fiveEdgeVals at hvals; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hvals).2).2).2).1.symm
  have hE : E = if h5 : 5 ≤ n then B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨3, by omega⟩ ⟨4, h5⟩) else 0 := by
    unfold fiveEdgeVals at hvals; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hvals).2).2).2).2.symm
  have hVii : ∀ i : Fin n, i.val ≠ 0 → V i i = 0 := fun i hi =>
    hV.2 i i (by intro h; rcases h with hne | h0; exact hne rfl; exact hi h0)
  -- Part 1: `frobNormSq V = w + ell + z`!
  have hfrob : frobNormSq V = w + ell + z := by
    have hrow : ∀ a ∈ S, V a z0 = -(∑ b ∈ S.erase a, V a b) := fun a ha => by
      have ha0 : a ≠ z0 := (Finset.mem_erase.mp ha).1
      have ha0v : a.val ≠ 0 := fun hv => ha0 (Fin.ext hv)
      have h := hV.1.1 a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩),
          hVii a ha0v, zero_add] at h; linarith
    have hcol : ∀ b ∈ S, V z0 b = -(∑ a ∈ S.erase b, V a b) := fun b hb => by
      have hb0 : b ≠ z0 := (Finset.mem_erase.mp hb).1
      have hb0v : b.val ≠ 0 := fun hv => hb0 (Fin.ext hv)
      have h := hV.1.2 b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩),
          hVii b hb0v, zero_add] at h; linarith
    have h00 : V z0 z0 = ∑ a ∈ S, ∑ b ∈ S.erase a, V a b := by
      have h := hV.1.2 z0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h
      have h1 : ∑ a ∈ S, V a z0 = -(∑ a ∈ S, ∑ b ∈ S.erase a, V a b) := by
        rw [Finset.sum_congr rfl hrow, Finset.sum_neg_distrib]
      linarith
    unfold frobNormSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ z0), h00]
    have hr0 : ∑ j ∈ S, (V z0 j) ^ 2 = ∑ j ∈ S, (∑ a ∈ S.erase j, V a j) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [hcol j hj, neg_sq]
    have hrest : ∑ i ∈ S, ∑ j : Fin n, (V i j) ^ 2 =
        (∑ i ∈ S, (∑ b ∈ S.erase i, V i b) ^ 2) + w := by
      have h1 : ∀ i ∈ S, ∑ j : Fin n, (V i j) ^ 2 = (∑ b ∈ S.erase i, V i b) ^ 2 + ∑ j ∈ S.erase i, (V i j) ^ 2 := fun i hi => by
        have hi0 : i ≠ z0 := (Finset.mem_erase.mp hi).1
        have hi0v : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩),
            hVii i hi0v, zero_pow two_ne_zero, zero_add, hrow i hi, neg_sq]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [hr0, hrest]; dsimp [ell, z]; ring
  -- Part 2: Evaluate `B.fn (basisV n a b) (basisV n c d)` for any valid edges `(a, b)` and `(c, d)`!
  have hpair_eval : ∀ a ∈ S, ∀ b ∈ S.erase a, ∀ c ∈ S, ∀ d ∈ S.erase c,
      B.fn (basisV n a b) (basisV n c d) =
        if a = c ∧ b = d then A
        else if a = d ∧ b = c then Bv
        else if (a = c ∧ b ≠ d) ∨ (b = d ∧ a ≠ c) then C
        else if (b = c ∧ a ≠ d) ∨ (a = d ∧ b ≠ c) then D
        else E := by
    intro a ha b hb c hc d hd
    have ha0 : a.val ≠ 0 := fun hv => (Finset.mem_erase.mp ha).1 (Fin.ext hv)
    have hb0 : b.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext hv)
    have hc0 : c.val ≠ 0 := fun hv => (Finset.mem_erase.mp hc).1 (Fin.ext hv)
    have hd0 : d.val ≠ 0 := fun hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 (Fin.ext hv)
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    have hconj : ∀ (π : Perm (Fin n)), π z0 = z0 → ∀ x y u v : Fin n,
        B.fn (basisV n (π x) (π y)) (basisV n (π u) (π v)) = B.fn (basisV n x y) (basisV n u v) := fun π hπ0 x y u v => by
      have h := B.perm_inv π (by omega) hπ0 (basisV n (π x) (π y)) (basisV n (π u) (π v))
      rw [basisV_perm_conj (hn := by omega) π hπ0 x y, basisV_perm_conj (hn := by omega) π hπ0 u v] at h
      exact h.symm
    by_cases h1 : a = c ∧ b = d
    · rw [if_pos h1, hA]; rcases h1 with ⟨rfl, rfl⟩
      rcases exists_perm_fix0_2 hn ha0 hb0 hab with ⟨π, hπ0, hπ1, hπ2⟩
      rw [← hπ1, ← hπ2]; exact hconj π hπ0 _ _ _ _
    · rw [if_neg h1]
      by_cases h2 : a = d ∧ b = c
      · rw [if_pos h2, hBv]; rcases h2 with ⟨rfl, rfl⟩
        rcases exists_perm_fix0_2 hn ha0 hb0 hab with ⟨π, hπ0, hπ1, hπ2⟩
        rw [← hπ1, ← hπ2]; exact hconj π hπ0 _ _ _ _
      · rw [if_neg h2]
        by_cases h3 : (a = c ∧ b ≠ d) ∨ (b = d ∧ a ≠ c)
        · rw [if_pos h3, hC]
          rcases h3 with ⟨rfl, hbd⟩ | ⟨rfl, hac⟩
          · rcases exists_perm_fix0_3 hn ha0 hb0 hd0 hab hcd hbd with ⟨π, hπ0, hπ1, hπ2, hπ3⟩
            rw [← hπ1, ← hπ2, ← hπ3]; exact hconj π hπ0 _ _ _ _
          · rw [← B.trans_inv, basisV_transpose, basisV_transpose]
            rcases exists_perm_fix0_3 hn hb0 ha0 hc0 hab.symm hcd.symm hac with ⟨π, hπ0, hπ1, hπ2, hπ3⟩
            rw [← hπ1, ← hπ2, ← hπ3]; exact hconj π hπ0 _ _ _ _
        · rw [if_neg h3]
          by_cases h4 : (b = c ∧ a ≠ d) ∨ (a = d ∧ b ≠ c)
          · rw [if_pos h4, hD]
            rcases h4 with ⟨rfl, had⟩ | ⟨rfl, hbc⟩
            · rcases exists_perm_fix0_3 hn ha0 hb0 hd0 hab had hcd with ⟨π, hπ0, hπ1, hπ2, hπ3⟩
              rw [← hπ1, ← hπ2, ← hπ3]; exact hconj π hπ0 _ _ _ _
            · rw [B.symm]
              rcases exists_perm_fix0_3 hn hc0 ha0 hb0 hcd hbc.symm hab with ⟨π, hπ0, hπ1, hπ2, hπ3⟩
              rw [← hπ1, ← hπ2, ← hπ3]; exact hconj π hπ0 _ _ _ _
          · rw [if_neg h4, hE]
            have hac : a ≠ c := fun h => by
              by_cases hbd : b = d; exact h1 ⟨h, hbd⟩; exact h3 (Or.inl ⟨h, hbd⟩)
            have hbd : b ≠ d := fun h => by
              exact h3 (Or.inr ⟨h, hac⟩)
            have had : a ≠ d := fun h => by
              by_cases hbc : b = c; exact h2 ⟨h, hbc⟩; exact h4 (Or.inr ⟨h, hbc⟩)
            have hbc : b ≠ c := fun h => by
              exact h4 (Or.inl ⟨h, had⟩)
            have h5 : 5 ≤ n := by
              have hcard : ({z0, a, b, c, d} : Finset (Fin n)).card = 5 := by
                have hz_a : z0 ≠ a := fun h => ha0 (congrArg Fin.val h.symm)
                have hz_b : z0 ≠ b := fun h => hb0 (congrArg Fin.val h.symm)
                have hz_c : z0 ≠ c := fun h => hc0 (congrArg Fin.val h.symm)
                have hz_d : z0 ≠ d := fun h => hd0 (congrArg Fin.val h.symm)
                simp [Finset.card_insert_of_notMem, hz_a, hz_b, hz_c, hz_d, hab, hac, had, hbc, hbd, hcd]
              have hle := Finset.card_le_univ ({z0, a, b, c, d} : Finset (Fin n))
              rw [hcard, Fintype.card_fin] at hle; exact hle
            rw [dif_pos h5]
            rcases exists_perm_fix0_4 h5 ha0 hb0 hc0 hd0 hab hac had hbc hbd hcd with ⟨π, hπ0, hπ1, hπ2, hπ3, hπ4⟩
            rw [← hπ1, ← hπ2, ← hπ3, ← hπ4]; exact hconj π hπ0 _ _ _ _
  -- Expand `B.fn V V` via `InTangent_eq_sum_basisV` and group the 5 indicator sums!
  refine ⟨hfrob, ?_⟩
  have hexp : B.fn V V =
      ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c,
        V a b * V c d * B.fn (basisV n a b) (basisV n c d) := by
    conv_lhs => rw [InTangent_eq_sum_basisV hn hV]
    rw [B.sum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [B.sum_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [B.smul_left, B.sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [B.sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by rw [B.smul_right]; ring
  rw [hexp]
  -- Rewrite each term as a linear combination of the 5 disjoint indicators (summing to 1)!
  let I1 (a b c d : Fin n) : ℝ := if a = c ∧ b = d then 1 else 0
  let I2 (a b c d : Fin n) : ℝ := if a = d ∧ b = c then 1 else 0
  let I3 (a b c d : Fin n) : ℝ := if a = c ∧ b ≠ d then 1 else 0
  let I4 (a b c d : Fin n) : ℝ := if b = d ∧ a ≠ c then 1 else 0
  let I5 (a b c d : Fin n) : ℝ := if b = c ∧ a ≠ d then 1 else 0
  let I6 (a b c d : Fin n) : ℝ := if a = d ∧ b ≠ c then 1 else 0
  have hdecom : ∀ a ∈ S, ∀ b ∈ S.erase a, ∀ c ∈ S, ∀ d ∈ S.erase c,
      V a b * V c d * B.fn (basisV n a b) (basisV n c d) =
      A * (V a b * V c d * I1 a b c d) +
      Bv * (V a b * V c d * I2 a b c d) +
      C * (V a b * V c d * I3 a b c d + V a b * V c d * I4 a b c d) +
      D * (V a b * V c d * I5 a b c d + V a b * V c d * I6 a b c d) +
      E * (V a b * V c d - V a b * V c d * I1 a b c d - V a b * V c d * I2 a b c d -
           V a b * V c d * I3 a b c d - V a b * V c d * I4 a b c d -
           V a b * V c d * I5 a b c d - V a b * V c d * I6 a b c d) := by
    intro a ha b hb c hc d hd
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    rw [hpair_eval a ha b hb c hc d hd]
    dsimp [I1, I2, I3, I4, I5, I6]
    by_cases hac : a = c <;> by_cases hbd : b = d <;> by_cases had : a = d <;> by_cases hbc : b = c
    all_goals try (subst_vars; exact absurd rfl hab)
    all_goals try (subst_vars; exact absurd rfl hcd)
    all_goals simp only [hac, hbd, had, hbc, hcd, Ne.symm hcd, not_true_eq_false, not_false_eq_true,
                         and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
        Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => hdecom a ha b hb c hc d hd]
  -- Evaluate the 7 quadruple sums cleanly!
  have hS0 : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d = z := by
    dsimp [z]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  have hS1 : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * I1 a b c d = w := by
    dsimp [w, I1]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have h1 : ∀ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if a = c ∧ b = d then 1 else 0) =
        if c = a then (V a b) ^ 2 else 0 := fun c _ => by
      by_cases hca : c = a
      · subst hca
        have ht : ∀ d ∈ S.erase c, V c b * V c d * (if c = c ∧ b = d then 1 else 0) = if d = b then (V c b) ^ 2 else 0 :=
          fun d _ => by
            by_cases hdb : d = b
            · subst hdb; simp [sq]
            · simp [hdb, Ne.symm hdb]
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', if_pos hb, if_pos rfl]
      · rw [if_neg hca]; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos ha]
  have hS2 : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * I2 a b c d = tau := by
    dsimp [tau, I2]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
    have haeb : a ∈ S.erase b := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, ha⟩
    have h1 : ∀ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if a = d ∧ b = c then 1 else 0) =
        if c = b then V a b * V b a else 0 := fun c _ => by
      by_cases hcb : c = b
      · subst hcb
        have ht : ∀ d ∈ S.erase c, V a c * V c d * (if a = d ∧ c = c then 1 else 0) = if d = a then V a c * V c a else 0 :=
          fun d _ => by
            by_cases hda : d = a
            · subst hda; simp
            · simp [hda, Ne.symm hda]
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', if_pos haeb, if_pos rfl]
      · rw [if_neg hcb]; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hcb]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos hbS]
  have hS3 : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * I3 a b c d =
      (∑ a ∈ S, (∑ b ∈ S.erase a, V a b) ^ 2) - w := by
    dsimp [w, I3]
    have h1 : ∀ a ∈ S, ∀ b ∈ S.erase a,
        ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if a = c ∧ b ≠ d then 1 else 0) =
        V a b * (∑ d ∈ S.erase a, V a d) - (V a b) ^ 2 := fun a ha b hb => by
      have hc : ∀ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if a = c ∧ b ≠ d then 1 else 0) =
          if c = a then V a b * (∑ d ∈ S.erase a, V a d) - (V a b) ^ 2 else 0 := fun c _ => by
        by_cases hca : c = a
        · subst hca; rw [if_pos rfl]
          rw [← Finset.add_sum_erase (S.erase c) _ hb]
          have h0 : V c b * V c b * (if c = c ∧ b ≠ b then (1 : ℝ) else 0) = 0 := by simp
          have ht : ∀ d ∈ (S.erase c).erase b, V c b * V c d * (if c = c ∧ b ≠ d then 1 else 0) = V c b * V c d :=
            fun d hd => by simp [(Finset.mem_erase.mp hd).1.symm]
          rw [h0, zero_add, Finset.sum_congr rfl ht, ← Finset.mul_sum,
              ← Finset.add_sum_erase (S.erase c) (fun d => V c d) hb]; ring
        · rw [if_neg hca]; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
      rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq', if_pos ha]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb]
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]
  have hS4 : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * I4 a b c d =
      (∑ b ∈ S, (∑ a ∈ S.erase b, V a b) ^ 2) - w := by
    dsimp [w, I4]
    have h1 : ∀ a ∈ S, ∀ b ∈ S.erase a,
        ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if b = d ∧ a ≠ c then 1 else 0) =
        V a b * (∑ c ∈ S.erase b, V c b) - (V a b) ^ 2 := fun a ha b hb => by
      have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
      have haeb : a ∈ S.erase b := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, ha⟩
      have hc : ∀ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if b = d ∧ a ≠ c then 1 else 0) =
          if c ∈ S.erase b ∧ c ≠ a then V a b * V c b else 0 := fun c hcS => by
        by_cases hcb : c = b
        · subst hcb; rw [if_neg (by simp)]
          exact Finset.sum_eq_zero fun d hd => by simp [(Finset.mem_erase.mp hd).1.symm]
        · have hbc : b ∈ S.erase c := Finset.mem_erase.mpr ⟨Ne.symm hcb, hbS⟩
          by_cases hca : c = a
          · subst hca; rw [if_neg (by simp)]
            exact Finset.sum_eq_zero fun d _ => by simp
          · rw [if_pos ⟨Finset.mem_erase.mpr ⟨hcb, hcS⟩, hca⟩]
            have ht : ∀ d ∈ S.erase c, V a b * V c d * (if b = d ∧ a ≠ c then 1 else 0) = if d = b then V a b * V c b else 0 :=
              fun d _ => by
                by_cases hdb : d = b
                · subst hdb; simp [Ne.symm hca]
                · simp [hdb, Ne.symm hdb]
            rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', if_pos hbc]
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter]
      have hfilt : S.filter (fun c => c ∈ S.erase b ∧ c ≠ a) = (S.erase b).erase a := by
        ext c; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hfilt, ← Finset.mul_sum, ← Finset.add_sum_erase (S.erase b) (fun c => V c b) haeb]; ring
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb]
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    have hswap : ∑ a ∈ S, ∑ b ∈ S.erase a, V a b * ∑ c ∈ S.erase b, V c b =
        ∑ b ∈ S, ∑ a ∈ S.erase b, V a b * ∑ c ∈ S.erase b, V c b := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by
          rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
          rcases Finset.mem_erase.mp h2 with ⟨hne, hbS⟩
          exact Finset.mem_sigma.mpr ⟨hbS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩)
        (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun q hq => by
          rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
          rcases Finset.mem_erase.mp h2 with ⟨hne, haS⟩
          exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨haS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hswap]; refine Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, sq]
  have hS5 : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * I5 a b c d = jv - tau := by
    dsimp [jv, tau, I5]
    have h1 : ∀ a ∈ S, ∀ b ∈ S.erase a,
        ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if b = c ∧ a ≠ d then 1 else 0) =
        V a b * (∑ d ∈ S.erase b, V b d) - V a b * V b a := fun a ha b hb => by
      have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
      have haeb : a ∈ S.erase b := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, ha⟩
      have hc : ∀ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * (if b = c ∧ a ≠ d then 1 else 0) =
          if c = b then V a b * (∑ d ∈ S.erase b, V b d) - V a b * V b a else 0 := fun c _ => by
        by_cases hcb : c = b
        · subst hcb; rw [if_pos rfl, ← Finset.add_sum_erase (S.erase c) _ haeb]
          have h0 : V a c * V c a * (if c = c ∧ a ≠ a then (1 : ℝ) else 0) = 0 := by simp
          have ht : ∀ d ∈ (S.erase c).erase a, V a c * V c d * (if c = c ∧ a ≠ d then 1 else 0) = V a c * V c d :=
            fun d hd => by simp [(Finset.mem_erase.mp hd).1.symm]
          rw [h0, zero_add, Finset.sum_congr rfl ht, ← Finset.mul_sum,
              ← Finset.add_sum_erase (S.erase c) (fun d => V c d) haeb]; ring
        · rw [if_neg hcb]; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hcb]
      rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq', if_pos hbS]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb]
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    have hswap : ∑ a ∈ S, ∑ b ∈ S.erase a, V a b * ∑ d ∈ S.erase b, V b d =
        ∑ b ∈ S, ∑ a ∈ S.erase b, V a b * ∑ d ∈ S.erase b, V b d := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by
          rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
          rcases Finset.mem_erase.mp h2 with ⟨hne, hbS⟩
          exact Finset.mem_sigma.mpr ⟨hbS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩)
        (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun q hq => by
          rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
          rcases Finset.mem_erase.mp h2 with ⟨hne, haS⟩
          exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨haS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hswap]; refine Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, mul_comm]
  have hS6 : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, V a b * V c d * I6 a b c d = jv - tau := by
    let P := S.sigma (fun a => S.erase a)
    let F6 : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c d => V a b * V c d * I6 a b c d
    let F5 : Fin n → Fin n → Fin n → Fin n → ℝ := fun c d a b => V c d * V a b * I5 c d a b
    have hsym : ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, F6 a b c d =
        ∑ c ∈ S, ∑ d ∈ S.erase c, ∑ a ∈ S, ∑ b ∈ S.erase a, F5 c d a b := by
      calc ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, F6 a b c d
          = ∑ p ∈ P, ∑ q ∈ P, F6 p.1 p.2 q.1 q.2 := by
            rw [Finset.sum_sigma' (s := S) (t := fun a => S.erase a) (f := fun a b => ∑ c ∈ S, ∑ d ∈ S.erase c, F6 a b c d)]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_sigma' _ _ _
        _ = ∑ q ∈ P, ∑ p ∈ P, F5 q.1 q.2 p.1 p.2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
              dsimp [F5, F6, I5, I6]; simp only [eq_comm]; ring
        _ = ∑ c ∈ S, ∑ d ∈ S.erase c, ∑ a ∈ S, ∑ b ∈ S.erase a, F5 c d a b := by
            symm
            rw [Finset.sum_sigma' (s := S) (t := fun c => S.erase c) (f := fun c d => ∑ a ∈ S, ∑ b ∈ S.erase a, F5 c d a b)]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_sigma' _ _ _
    exact hsym.trans hS5
  -- Push all 4 sums through linear combinations!
  have hpush : ∀ (f1 f2 f3 f4 f5 f6 f7 : Fin n → Fin n → Fin n → Fin n → ℝ),
      (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c,
        (A * f1 a b c d + Bv * f2 a b c d + C * (f3 a b c d + f4 a b c d) +
         D * (f5 a b c d + f6 a b c d) +
         E * (f7 a b c d - f1 a b c d - f2 a b c d - f3 a b c d - f4 a b c d - f5 a b c d - f6 a b c d))) =
      A * (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f1 a b c d) +
      Bv * (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f2 a b c d) +
      C * ((∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f3 a b c d) +
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f4 a b c d)) +
      D * ((∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f5 a b c d) +
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f6 a b c d)) +
      E * ((∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f7 a b c d) -
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f1 a b c d) -
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f2 a b c d) -
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f3 a b c d) -
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f4 a b c d) -
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f5 a b c d) -
           (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ S, ∑ d ∈ S.erase c, f6 a b c d)) := by
    intro f1 f2 f3 f4 f5 f6 f7
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hpush (fun a b c d => V a b * V c d * I1 a b c d) (fun a b c d => V a b * V c d * I2 a b c d)
            (fun a b c d => V a b * V c d * I3 a b c d) (fun a b c d => V a b * V c d * I4 a b c d)
            (fun a b c d => V a b * V c d * I5 a b c d) (fun a b c d => V a b * V c d * I6 a b c d)
            (fun a b c d => V a b * V c d),
      hS0, hS1, hS2, hS3, hS4, hS5, hS6]
  dsimp [ell]; ring

/-- **Elementary 5-Mode Orthogonal Decomposition** (`H = H₁ + H₂ + H₃ + H₄ + H₅`):
Expresses `(w, τ, ℓ, jv, z)` as exact non-negative linear combinations of the 5 mode rows,
with `α₁ = (V z0 z0 / (m*(m-1)))^2` and `α₅ = 0` identically when `n = 4`. -/
lemma five_mode_decomp {n : ℕ} (hn : 4 ≤ n) {V : Matrix (Fin n) (Fin n) ℝ} (hV : InTangent V) :
    let z0 : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := Finset.univ.erase z0
    let m : ℝ := ((n - 1 : ℕ) : ℝ)
    let r : ℝ := m * (m - 1)
    let w := ∑ i ∈ S, ∑ j ∈ S.erase i, (V i j) ^ 2
    let tau := ∑ i ∈ S, ∑ j ∈ S.erase i, V i j * V j i
    let ell := (∑ i ∈ S, (∑ j ∈ S.erase i, V i j) ^ 2) + (∑ j ∈ S, (∑ i ∈ S.erase j, V i j) ^ 2)
    let jv := ∑ i ∈ S, (∑ j ∈ S.erase i, V i j) * (∑ k ∈ S.erase i, V k i)
    let z := (∑ i ∈ S, ∑ j ∈ S.erase i, V i j) ^ 2
    ∃ α₁ α₂ α₃ α₄ α₅ : ℝ,
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ 0 ≤ α₄ ∧ 0 ≤ α₅ ∧
      (n = 4 → α₅ = 0) ∧
      α₁ = (V z0 z0 / r) ^ 2 ∧
      w   = r * α₁ + 2 * (m - 2) * α₂ + 2 * m * α₃ + α₄ + α₅ ∧
      tau = r * α₁ + 2 * (m - 2) * α₂ - 2 * m * α₃ - α₄ + α₅ ∧
      ell = 2 * r * (m - 1) * α₁ + 2 * (m - 2) ^ 2 * α₂ + 2 * m ^ 2 * α₃ ∧
      jv  = r * (m - 1) * α₁ + (m - 2) ^ 2 * α₂ - m ^ 2 * α₃ ∧
      z   = r ^ 2 * α₁ := by
  intro z0 S m r w tau ell jv z
  have hScard : S.card = n - 1 := by simp [S]
  have hScardR : (S.card : ℝ) = m := by rw [hScard]
  have hcard1 : ((n - 1 - 1 : ℕ) : ℝ) = m - 1 := by
    have : n - 1 - 1 + 1 = n - 1 := by omega
    have hR : ((n - 1 - 1 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    dsimp [m]; linarith
  have hm_ge3 : (3 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show 3 ≤ n - 1 by omega)
  have hm_ne : m ≠ 0 := by linarith
  have hm1_ne : m - 1 ≠ 0 := by linarith
  have hm2_ne : m - 2 ≠ 0 := by linarith
  have hr_ne : r ≠ 0 := mul_ne_zero hm_ne hm1_ne
  let rowS : Fin n → ℝ := fun i => ∑ j ∈ S.erase i, V i j
  let colS : Fin n → ℝ := fun i => ∑ j ∈ S.erase i, V j i
  let h0 : ℝ := ∑ i ∈ S, rowS i
  have hh0_col : ∑ i ∈ S, colS i = h0 := by
    dsimp [h0, rowS, colS]
    rw [Finset.sum_sigma' (s := S) (t := fun i => S.erase i) (f := fun i j => V j i),
        Finset.sum_sigma' (s := S) (t := fun i => S.erase i) (f := fun i j => V i j)]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_erase.mp h2 with ⟨hne, hbS⟩
        exact Finset.mem_sigma.mpr ⟨hbS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩)
      (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
      (fun q hq => by
        rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
        rcases Finset.mem_erase.mp h2 with ⟨hne, haS⟩
        exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨haS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩, rfl⟩)
      (fun _ _ => rfl)
  have hh0_eq_V00 : h0 = V z0 z0 := by
    have hVii : ∀ i : Fin n, i.val ≠ 0 → V i i = 0 := fun i hi =>
      hV.2 i i (by intro h; rcases h with hne | h0; exact hne rfl; exact hi h0)
    have hrow : ∀ a ∈ S, rowS a = -V a z0 := fun a ha => by
      have ha0 : a ≠ z0 := (Finset.mem_erase.mp ha).1
      have ha0v : a.val ≠ 0 := fun hv => ha0 (Fin.ext hv)
      have h := hV.1.1 a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩),
          hVii a ha0v, zero_add] at h; dsimp [rowS]; linarith
    dsimp [h0]; rw [Finset.sum_congr rfl hrow, Finset.sum_neg_distrib]
    have h := hV.1.2 z0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at h; linarith
  let μ : ℝ := h0 / r
  let u : Fin n → ℝ := fun i => ((rowS i + colS i) / 2 - h0 / m) / (m - 2)
  let v : Fin n → ℝ := fun i => (rowS i - colS i) / (2 * m)
  let H4 : Fin n → Fin n → ℝ := fun i j => (V i j - V j i) / 2 - (v i - v j)
  let H5 : Fin n → Fin n → ℝ := fun i j => (V i j + V j i) / 2 - μ - (u i + u j)
  have hsum_u : ∑ i ∈ S, u i = 0 := by
    dsimp [u]; rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, hh0_col, Finset.sum_const, nsmul_eq_mul, hScardR]
    field_simp [hm_ne, hm2_ne]; ring
  have hsum_v : ∑ i ∈ S, v i = 0 := by
    dsimp [v]; rw [← Finset.sum_div, Finset.sum_sub_distrib, hh0_col, sub_self, zero_div]
  have hrowS_eq : ∀ i, rowS i = (m - 1) * μ + (m - 2) * u i + m * v i := fun i => by
    dsimp [μ, u, v, r]; field_simp [hm_ne, hm1_ne, hm2_ne]; ring
  have hcolS_eq : ∀ i, colS i = (m - 1) * μ + (m - 2) * u i - m * v i := fun i => by
    dsimp [μ, u, v, r]; field_simp [hm_ne, hm1_ne, hm2_ne]; ring
  have hH4_row : ∀ i ∈ S, ∑ j ∈ S.erase i, H4 i j = 0 := fun i hi => by
    dsimp [H4]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hi, hScard]
    have hsv : ∑ j ∈ S.erase i, v j = -v i := by
      have h := hsum_v; rw [← Finset.add_sum_erase S v hi] at h; linarith
    rw [nsmul_eq_mul, hcard1, hsv]; change (rowS i - colS i) / 2 - ((m - 1) * v i - -v i) = 0
    dsimp [v]; field_simp [hm_ne]; ring
  have hH5_row : ∀ i ∈ S, ∑ j ∈ S.erase i, H5 i j = 0 := fun i hi => by
    dsimp [H5]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem hi, hScard]
    have hsu : ∑ j ∈ S.erase i, u j = -u i := by
      have h := hsum_u; rw [← Finset.add_sum_erase S u hi] at h; linarith
    rw [nsmul_eq_mul, nsmul_eq_mul, hcard1, hsu]
    change (rowS i + colS i) / 2 - (m - 1) * μ - ((m - 1) * u i + -u i) = 0
    dsimp [μ, u, r]; field_simp [hm_ne, hm1_ne, hm2_ne]; ring
  -- Helper identities for `‖Smat‖^2` and `‖Kmat‖^2` (proved ONCE, not inside `all_goals`!)
  have hSmat_sq : ∑ i ∈ S, ∑ j ∈ S.erase i, ((V i j + V j i) / 2) ^ 2 =
      r * μ ^ 2 + 2 * (m - 2) * (∑ i ∈ S, (u i) ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, (H5 i j) ^ 2 := by
    have hdeq : ∀ i j, ((V i j + V j i) / 2) ^ 2 =
        μ ^ 2 + (u i + u j) ^ 2 + (H5 i j) ^ 2 + 2 * μ * (u i + u j) + 2 * μ * H5 i j + 2 * (u i + u j) * H5 i j :=
      fun i j => by dsimp [H5]; ring
    simp_rw [hdeq, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ S, ∑ _j ∈ S.erase i, μ ^ 2 = r * μ ^ 2 := by
      have ht : ∀ i ∈ S, ∑ _j ∈ S.erase i, μ ^ 2 = (m - 1) * μ ^ 2 := fun i hi => by
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, hScard, nsmul_eq_mul, hcard1]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, hScardR]; dsimp [r]; ring
    have h2 : ∑ i ∈ S, ∑ j ∈ S.erase i, (u i + u j) ^ 2 = 2 * (m - 2) * ∑ i ∈ S, (u i) ^ 2 := by
      have ht : ∀ i ∈ S, ∑ j ∈ S.erase i, (u i + u j) ^ 2 =
          (m - 1) * (u i) ^ 2 + 2 * u i * (-u i) + ((∑ j ∈ S, (u j) ^ 2) - (u i) ^ 2) := fun i hi => by
        have hex : ∀ j, (u i + u j) ^ 2 = (u i) ^ 2 + 2 * u i * u j + (u j) ^ 2 := fun j => by ring
        simp_rw [hex, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hi, hScard,
                 nsmul_eq_mul, hcard1, ← Finset.mul_sum]
        have hsu : ∑ j ∈ S.erase i, u j = -u i := by have h := hsum_u; rw [← Finset.add_sum_erase S u hi] at h; linarith
        have hsq : ∑ j ∈ S.erase i, (u j) ^ 2 = (∑ j ∈ S, (u j) ^ 2) - (u i) ^ 2 := by
          have := Finset.add_sum_erase S (fun j => (u j) ^ 2) hi; linarith
        rw [hsu, hsq]
      rw [Finset.sum_congr rfl ht]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, nsmul_eq_mul, hScardR]
      have hneg : ∑ i ∈ S, 2 * u i * -u i = -(2 * ∑ i ∈ S, (u i) ^ 2) := by
        have : ∀ i, 2 * u i * -u i = -(2 * (u i) ^ 2) := fun i => by ring
        simp_rw [this, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hneg]; ring
    have h3 : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * μ * (u i + u j) = 0 := by
      have ht : ∀ i ∈ S, ∑ j ∈ S.erase i, 2 * μ * (u i + u j) = 2 * μ * ((m - 2) * u i) := fun i hi => by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hi,
            hScard, nsmul_eq_mul, hcard1]
        have hsu : ∑ j ∈ S.erase i, u j = -u i := by have h := hsum_u; rw [← Finset.add_sum_erase S u hi] at h; linarith
        rw [hsu]; ring
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← Finset.mul_sum, hsum_u, mul_zero, mul_zero]
    have h4 : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * μ * H5 i j = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [← Finset.mul_sum, hH5_row i hi, mul_zero]
    have h5 : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * (u i + u j) * H5 i j = 0 := by
      have hsp : ∀ i j, 2 * (u i + u j) * H5 i j = 2 * u i * H5 i j + 2 * u j * H5 i j := fun _ _ => by ring
      simp_rw [hsp, Finset.sum_add_distrib]
      have ha : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * u i * H5 i j = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [← Finset.mul_sum, hH5_row i hi, mul_zero]
      have hb : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * u j * H5 i j = ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * u i * H5 i j := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => by
            rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
            rcases Finset.mem_erase.mp h2 with ⟨hne, hbS⟩
            exact Finset.mem_sigma.mpr ⟨hbS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩)
          (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
          (fun q hq => by
            rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
            rcases Finset.mem_erase.mp h2 with ⟨hne, haS⟩
            exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨haS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩, rfl⟩)
          (fun p _ => by dsimp [H5]; ring)
      rw [hb, ha, add_zero]
    rw [h1, h2, h3, h4, h5]; ring
  have hKmat_sq : ∑ i ∈ S, ∑ j ∈ S.erase i, ((V i j - V j i) / 2) ^ 2 =
      2 * m * (∑ i ∈ S, (v i) ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, (H4 i j) ^ 2 := by
    have hdeq : ∀ i j, ((V i j - V j i) / 2) ^ 2 =
        (v i - v j) ^ 2 + (H4 i j) ^ 2 + 2 * (v i - v j) * H4 i j := fun i j => by dsimp [H4]; ring
    simp_rw [hdeq, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ S, ∑ j ∈ S.erase i, (v i - v j) ^ 2 = 2 * m * ∑ i ∈ S, (v i) ^ 2 := by
      have ht : ∀ i ∈ S, ∑ j ∈ S.erase i, (v i - v j) ^ 2 =
          (m - 1) * (v i) ^ 2 - 2 * v i * (-v i) + ((∑ j ∈ S, (v j) ^ 2) - (v i) ^ 2) := fun i hi => by
        have hex : ∀ j, (v i - v j) ^ 2 = (v i) ^ 2 - 2 * v i * v j + (v j) ^ 2 := fun j => by ring
        simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                 Finset.card_erase_of_mem hi, hScard, nsmul_eq_mul, hcard1, ← Finset.mul_sum]
        have hsv : ∑ j ∈ S.erase i, v j = -v i := by have h := hsum_v; rw [← Finset.add_sum_erase S v hi] at h; linarith
        have hsq : ∑ j ∈ S.erase i, (v j) ^ 2 = (∑ j ∈ S, (v j) ^ 2) - (v i) ^ 2 := by
          have := Finset.add_sum_erase S (fun j => (v j) ^ 2) hi; linarith
        rw [hsv, hsq]
      rw [Finset.sum_congr rfl ht]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               Finset.sum_const, nsmul_eq_mul, hScardR]
      have hpos : ∑ i ∈ S, 2 * v i * -v i = -(2 * ∑ i ∈ S, (v i) ^ 2) := by
        have : ∀ i, 2 * v i * -v i = -(2 * (v i) ^ 2) := fun i => by ring
        simp_rw [this, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hpos]; ring
    have h2 : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * (v i - v j) * H4 i j = 0 := by
      have hsp : ∀ i j, 2 * (v i - v j) * H4 i j = 2 * v i * H4 i j - 2 * v j * H4 i j := fun _ _ => by ring
      simp_rw [hsp, Finset.sum_sub_distrib]
      have ha : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * v i * H4 i j = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [← Finset.mul_sum, hH4_row i hi, mul_zero]
      have hb : ∑ i ∈ S, ∑ j ∈ S.erase i, 2 * v j * H4 i j = -(∑ i ∈ S, ∑ j ∈ S.erase i, 2 * v i * H4 i j) := by
        rw [← Finset.sum_neg_distrib]
        simp_rw [← Finset.sum_neg_distrib]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => by
            rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
            rcases Finset.mem_erase.mp h2 with ⟨hne, hbS⟩
            exact Finset.mem_sigma.mpr ⟨hbS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩)
          (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
          (fun q hq => by
            rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
            rcases Finset.mem_erase.mp h2 with ⟨hne, haS⟩
            exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨haS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩, rfl⟩)
          (fun p _ => by dsimp [H4]; ring)
      rw [hb, ha, neg_zero, sub_self]
    rw [h1, h2, add_zero]
  refine ⟨μ ^ 2, ∑ i ∈ S, (u i) ^ 2, ∑ i ∈ S, (v i) ^ 2,
          ∑ i ∈ S, ∑ j ∈ S.erase i, (H4 i j) ^ 2, ∑ i ∈ S, ∑ j ∈ S.erase i, (H5 i j) ^ 2,
          sq_nonneg _, Finset.sum_nonneg fun _ _ => sq_nonneg _, Finset.sum_nonneg fun _ _ => sq_nonneg _,
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `n = 4 → α₅ = 0`!
    intro hn4
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hcard3 : S.card = 3 := by omega
    have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    have hrem_card : ((S.erase i).erase j).card = 1 := by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, hcard3]
    rcases Finset.card_eq_one.mp hrem_card with ⟨k, hk⟩
    have hkS : k ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (hk ▸ Finset.mem_singleton_self k)).2).2
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (hk ▸ Finset.mem_singleton_self k)).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp (hk ▸ Finset.mem_singleton_self k)).1
    have hS_i : S.erase i = {j, k} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxj : x = j
      · subst hxj; simp [hj]
      · have : x ∈ (S.erase i).erase j ↔ x = k := by rw [hk, Finset.mem_singleton]
        rw [← this, Finset.mem_erase]; simp [hxj]
    have hS_j : S.erase j = {i, k} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hxj, hxS⟩
        by_cases hxi : x = i
        · exact Or.inl hxi
        · right; have hx1 : x ∈ (S.erase i).erase j := Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩
          exact Finset.mem_singleton.mp (hk ▸ hx1)
      · rintro (rfl | rfl)
        · exact ⟨hij.symm, hi⟩
        · exact ⟨hkj, hkS⟩
    have hS_k : S.erase k = {i, j} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hxk, hxS⟩
        by_cases hxi : x = i
        · exact Or.inl hxi
        · right; by_contra hxj
          have hx1 : x ∈ (S.erase i).erase j := Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩
          exact hxk (Finset.mem_singleton.mp (hk ▸ hx1))
      · rintro (rfl | rfl)
        · exact ⟨hki.symm, hi⟩
        · exact ⟨hkj.symm, hjS⟩
    have hi_sum := hH5_row i hi; rw [hS_i, Finset.sum_pair hkj.symm] at hi_sum
    have hj_sum := hH5_row j hjS; rw [hS_j, Finset.sum_pair hki.symm] at hj_sum
    have hk_sum := hH5_row k hkS; rw [hS_k, Finset.sum_pair hij.symm] at hk_sum
    have hsym : ∀ a b, H5 a b = H5 b a := fun a b => by dsimp [H5]; ring
    rw [hsym j i] at hj_sum
    rw [hsym k i, hsym k j] at hk_sum
    have h0 : H5 i j = 0 := by linarith
    rw [h0, zero_pow two_ne_zero]
  · -- `α₁ = (V z0 z0 / r)^2`
    dsimp [μ]; rw [hh0_eq_V00]
  · -- `w`
    have hsw : ∑ i ∈ S, ∑ j ∈ S.erase i, (V j i) ^ 2 = w := by
      dsimp [w]; rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by
          rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
          rcases Finset.mem_erase.mp h2 with ⟨hne, hbS⟩
          exact Finset.mem_sigma.mpr ⟨hbS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩)
        (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun q hq => by
          rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
          rcases Finset.mem_erase.mp h2 with ⟨hne, haS⟩
          exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨haS, Finset.mem_erase.mpr ⟨hne.symm, h1⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    have hsum : ∑ i ∈ S, ∑ j ∈ S.erase i, (((V i j + V j i) / 2) ^ 2 + ((V i j - V j i) / 2) ^ 2) = w := by
      have h1 : ∀ i j, ((V i j + V j i) / 2) ^ 2 + ((V i j - V j i) / 2) ^ 2 = ((V i j) ^ 2 + (V j i) ^ 2) / 2 := fun _ _ => by ring
      simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hsw]; dsimp [w]; ring
    simp_rw [Finset.sum_add_distrib] at hsum
    rw [hSmat_sq, hKmat_sq] at hsum; linarith
  · -- `tau`
    have hsub : ∑ i ∈ S, ∑ j ∈ S.erase i, (((V i j + V j i) / 2) ^ 2 - ((V i j - V j i) / 2) ^ 2) = tau := by
      have h1 : ∀ i j, ((V i j + V j i) / 2) ^ 2 - ((V i j - V j i) / 2) ^ 2 = V i j * V j i := fun _ _ => by ring
      simp_rw [h1]; rfl
    simp_rw [Finset.sum_sub_distrib] at hsub
    rw [hSmat_sq, hKmat_sq] at hsub; linarith
  · -- `ell`
    have h1 : ell = ∑ i ∈ S, ((rowS i) ^ 2 + (colS i) ^ 2) := by
      dsimp [ell, rowS, colS]; rw [Finset.sum_add_distrib]
    rw [h1]
    have ht : ∀ i, (rowS i) ^ 2 + (colS i) ^ 2 =
        2 * (m - 1) ^ 2 * μ ^ 2 + 4 * (m - 1) * (m - 2) * μ * u i +
        2 * (m - 2) ^ 2 * (u i) ^ 2 + 2 * m ^ 2 * (v i) ^ 2 := fun i => by
      rw [hrowS_eq i, hcolS_eq i]; ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScardR,
             ← Finset.mul_sum, hsum_u, mul_zero, add_zero]
    dsimp [r]; ring
  · -- `jv`
    have h1 : jv = ∑ i ∈ S, rowS i * colS i := rfl
    rw [h1]
    have ht : ∀ i, rowS i * colS i =
        (m - 1) ^ 2 * μ ^ 2 + 2 * (m - 1) * (m - 2) * μ * u i +
        (m - 2) ^ 2 * (u i) ^ 2 - m ^ 2 * (v i) ^ 2 := fun i => by
      rw [hrowS_eq i, hcolS_eq i]; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScardR,
             ← Finset.mul_sum, hsum_u, mul_zero, add_zero]
    dsimp [r]; ring
  · -- `z`
    dsimp [z, μ, h0, rowS]; field_simp [hr_ne]

lemma SymBilin.fiveMode_lower {n : ℕ} (hn : 4 ≤ n) (B : SymBilin n) {g : ℝ}
    (hg : ∀ k < (if 5 ≤ n then 5 else 4), g ≤ modeEigen n (fiveEdgeVals hn B) k)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : InTangent V) :
    g * frobNormSq V ≤ B.fn V V ∧
    (n = 4 → g * frobNormSq V + (modeEigen n (fiveEdgeVals hn B) 0 - g) *
      ((11 / 6 : ℝ) * (V ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2) ≤ B.fn V V) := by
  rcases SymBilin.eval_five_invariants hn B hV with ⟨hfrob, heval⟩
  rcases five_mode_decomp hn hV with ⟨α₁, α₂, α₃, α₄, α₅, hα1, hα2, hα3, hα4, hα5, hα5_4, hα1_eq, hw, htau, hell, hjv, hz⟩
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  set r : ℝ := m * (m - 1)
  have hm_ge3 : (3 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show 3 ≤ n - 1 by omega)
  set vals := fiveEdgeVals hn B
  have hvals : vals =
      (B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩),
       B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨1, by omega⟩),
       B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨3, by omega⟩),
       B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨3, by omega⟩),
       if h5 : 5 ≤ n then B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨3, by omega⟩ ⟨4, h5⟩) else 0) := rfl
  generalize B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) = A at heval hvals
  generalize B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨1, by omega⟩) = Bv at heval hvals
  generalize B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨3, by omega⟩) = C at heval hvals
  generalize B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨3, by omega⟩) = D at heval hvals
  generalize (if h5 : 5 ≤ n then B.fn (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨3, by omega⟩ ⟨4, h5⟩) else 0) = E at heval hvals
  -- Denominators of the 5 modes are strictly positive!
  let N0 : ℝ := r + 2 * r * (m - 1) + r ^ 2
  let N1 : ℝ := 2 * (m - 2) + 2 * (m - 2) ^ 2
  let N2 : ℝ := 2 * m + 2 * m ^ 2
  let N3 : ℝ := 1
  let N4 : ℝ := 1
  have hN0 : 0 < N0 := by dsimp [N0, r]; nlinarith
  have hN1 : 0 < N1 := by dsimp [N1]; nlinarith
  have hN2 : 0 < N2 := by dsimp [N2]; nlinarith
  have hN3 : 0 < N3 := by norm_num [N3]
  have hN4 : 0 < N4 := by norm_num [N4]
  have hE0 : modeEigen n vals 0 * N0 =
      A * r + Bv * r + C * (2 * r * (m - 1) - 2 * r) + 2 * D * (r * (m - 1) - r) +
      E * (r ^ 2 + r + r - 2 * r * (m - 1) - 2 * (r * (m - 1))) := by
    rw [hvals]; dsimp only [modeEigen, N0, r, m]; exact div_mul_cancel₀ _ hN0.ne'
  have hE1 : modeEigen n vals 1 * N1 =
      A * (2 * (m - 2)) + Bv * (2 * (m - 2)) + C * (2 * (m - 2) ^ 2 - 2 * (2 * (m - 2))) +
      2 * D * ((m - 2) ^ 2 - 2 * (m - 2)) +
      E * (0 + 2 * (m - 2) + 2 * (m - 2) - 2 * (m - 2) ^ 2 - 2 * (m - 2) ^ 2) := by
    rw [hvals]
    change (_ / (N1 + 0)) * N1 = _
    rw [add_zero]; exact div_mul_cancel₀ _ hN1.ne'
  have hE2 : modeEigen n vals 2 * N2 =
      A * (2 * m) + Bv * (-(2 * m)) + C * (2 * m ^ 2 - 2 * (2 * m)) +
      2 * D * (-(m ^ 2) - (-(2 * m))) +
      E * (0 + 2 * m + (-(2 * m)) - 2 * m ^ 2 - 2 * (-(m ^ 2))) := by
    rw [hvals]
    change (_ / (N2 + 0)) * N2 = _
    rw [add_zero]; exact div_mul_cancel₀ _ hN2.ne'
  have hE3 : modeEigen n vals 3 * N3 =
      A * 1 + Bv * (-1) + C * (0 - 2 * 1) + 2 * D * (0 - (-1)) + E * (0 + 1 + (-1) - 0 - 2 * 0) := by
    rw [hvals]
    change (_ / (1 + 0 + 0)) * 1 = _
    norm_num
  have hE4 : modeEigen n vals 4 * N4 =
      A * 1 + Bv * 1 + C * (0 - 2 * 1) + 2 * D * (0 - 1) + E * (0 + 1 + 1 - 0 - 2 * 0) := by
    rw [hvals]
    change (_ / (1 + 0 + 0)) * 1 = _
    norm_num
  have hfrob_eq : frobNormSq V = N0 * α₁ + N1 * α₂ + N2 * α₃ + N3 * α₄ + N4 * α₅ := by
    rw [hfrob, hw, hell, hz]; dsimp [N0, N1, N2, N3, N4]; ring
  have heval_eq : B.fn V V =
      modeEigen n vals 0 * (N0 * α₁) + modeEigen n vals 1 * (N1 * α₂) +
      modeEigen n vals 2 * (N2 * α₃) + modeEigen n vals 3 * (N3 * α₄) +
      modeEigen n vals 4 * (N4 * α₅) := by
    rw [heval, hw, htau, hell, hjv, hz]
    linear_combination -α₁ * hE0 - α₂ * hE1 - α₃ * hE2 - α₄ * hE3 - α₅ * hE4
  have hg0 : g ≤ modeEigen n vals 0 := hg 0 (by split_ifs <;> omega)
  have hg1 : g ≤ modeEigen n vals 1 := hg 1 (by split_ifs <;> omega)
  have hg2 : g ≤ modeEigen n vals 2 := hg 2 (by split_ifs <;> omega)
  have hg3 : g ≤ modeEigen n vals 3 := hg 3 (by split_ifs <;> omega)
  have h0term : g * (N0 * α₁) ≤ modeEigen n vals 0 * (N0 * α₁) :=
    mul_le_mul_of_nonneg_right hg0 (mul_nonneg hN0.le hα1)
  have h1term : g * (N1 * α₂) ≤ modeEigen n vals 1 * (N1 * α₂) :=
    mul_le_mul_of_nonneg_right hg1 (mul_nonneg hN1.le hα2)
  have h2term : g * (N2 * α₃) ≤ modeEigen n vals 2 * (N2 * α₃) :=
    mul_le_mul_of_nonneg_right hg2 (mul_nonneg hN2.le hα3)
  have h3term : g * (N3 * α₄) ≤ modeEigen n vals 3 * (N3 * α₄) :=
    mul_le_mul_of_nonneg_right hg3 (mul_nonneg hN3.le hα4)
  have h5term : g * (N4 * α₅) ≤ modeEigen n vals 4 * (N4 * α₅) := by
    by_cases h5 : 5 ≤ n
    · exact mul_le_mul_of_nonneg_right (hg 4 (by rw [if_pos h5]; omega)) (mul_nonneg hN4.le hα5)
    · have hn4 : n = 4 := by omega
      rw [hα5_4 hn4]; simp
  constructor
  · rw [hfrob_eq, heval_eq]; linarith
  · intro hn4
    have hN0_4 : N0 * α₁ = (11 / 6 : ℝ) * (V ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 := by
      rw [hα1_eq]; dsimp [N0, r, m]; subst hn4; norm_num; ring
    rw [hfrob_eq, heval_eq, ← hN0_4]; linarith

lemma SymBilin.fiveMode_upper {n : ℕ} (hn : 4 ≤ n) (B : SymBilin n) {M : ℝ}
    (hM : ∀ k < (if 5 ≤ n then 5 else 4), modeEigen n (fiveEdgeVals hn B) k ≤ M)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : InTangent V) :
    B.fn V V ≤ M * frobNormSq V := by
  let negB : SymBilin n :=
    { fn := fun A C => -B.fn A C
      add_left := fun A C D => by rw [B.add_left]; ring
      smul_left := fun c A C => by rw [B.smul_left]; ring
      symm := fun A C => by rw [B.symm]
      trans_inv := fun A C => by rw [B.trans_inv]
      perm_inv := fun π h0 hfix A C => by rw [B.perm_inv π h0 hfix] }
  have hneg_vals : ∀ k, modeEigen n (fiveEdgeVals hn negB) k = -modeEigen n (fiveEdgeVals hn B) k := fun k => by
    unfold modeEigen fiveEdgeVals
    dsimp [negB]
    by_cases h5 : 5 ≤ n <;> simp only [h5, ↓reduceDIte] <;> cases k <;> ring
  have hlo := (SymBilin.fiveMode_lower hn negB (g := -M)
    (fun k hk => by rw [hneg_vals k]; linarith [hM k hk]) hV).1
  dsimp [negB] at hlo; linarith

/-- `L2Form n` is a `SymBilin n`. -/
noncomputable def L2SymBilin (n : ℕ) : SymBilin n where
  fn := L2Form n
  add_left := fun A B C => by
    unfold L2Form
    simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  smul_left := fun c A C => by
    unfold L2Form
    simp_rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  symm := fun A B => by
    unfold L2Form; congr 1
    have hswap2 : ∀ (g : Fin n → Fin n → ℝ),
        (∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, g i r) =
        ∑ r : Fin n, ∑ i ∈ Finset.univ.erase r, g i r := fun g => by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hp ⊢; exact Ne.symm hp)
        (fun a _ b _ h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun q hq => ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hq ⊢; exact Ne.symm hq, rfl⟩)
        (fun _ _ => rfl)
    have hsw : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
        (∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j, f i r j c) =
        ∑ r : Fin n, ∑ i ∈ Finset.univ.erase r, ∑ c : Fin n, ∑ j ∈ Finset.univ.erase c, f i r j c := fun f => by
      have h1 : ∀ i r, (∑ j : Fin n, ∑ c ∈ Finset.univ.erase j, f i r j c) =
          ∑ c : Fin n, ∑ j ∈ Finset.univ.erase c, f i r j c := fun i r => hswap2 (fun j c => f i r j c)
      simp_rw [h1]
      exact hswap2 (fun i r => ∑ c : Fin n, ∑ j ∈ Finset.univ.erase c, f i r j c)
    rw [hsw (fun i r j c => A i j * B r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by
      simp only [Finset.pair_comm i r, Finset.pair_comm j c]; ring
  trans_inv := fun A B => by
    unfold L2Form; congr 1
    simp_rw [Matrix.transpose_apply]
    have hswap4 : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
        (∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j, f i r j c) =
        ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j, ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, f i r j c := by
      intro f
      let P := (Finset.univ : Finset (Fin n)).sigma (fun i => Finset.univ.erase i)
      calc ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j, f i r j c
          = ∑ p ∈ P, ∑ q ∈ P, f p.1 p.2 q.1 q.2 := by
            rw [Finset.sum_sigma' (s := Finset.univ) (t := fun i => Finset.univ.erase i) (f := fun i r => ∑ j, ∑ c ∈ Finset.univ.erase j, f i r j c)]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_sigma' _ _ _
        _ = ∑ q ∈ P, ∑ p ∈ P, f p.1 p.2 q.1 q.2 := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j, ∑ i : Fin n, ∑ r ∈ Finset.univ.erase i, f i r j c := by
            symm
            rw [Finset.sum_sigma' (s := Finset.univ) (t := fun j => Finset.univ.erase j) (f := fun j c => ∑ i, ∑ r ∈ Finset.univ.erase i, f i r j c)]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_sigma' _ _ _
    rw [hswap4 (fun i r j c => A j i * B c r * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
      rw [← subPerm_transpose, Xstar_transpose]
  perm_inv := fun π hn hπ0 A B => by
    unfold L2Form; congr 1
    have hX : ∀ i j : Fin n, Xstar n (π i) (π j) = Xstar n i j := fun i j => by
      have hz : ∀ x : Fin n, (π x).val = 0 ↔ x.val = 0 := fun x => by
        constructor
        · intro h; exact congrArg Fin.val (π.injective ((Fin.ext h).trans hπ0.symm))
        · intro h; rw [show x = ⟨0, hn⟩ from Fin.ext h, hπ0]
      unfold Xstar; simp [hz, π.injective.eq_iff]
    have hsub : ∀ i r j c : Fin n,
        subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
        subPerm (Xstar n) ({π i, π r} : Finset (Fin n))ᶜ ({π j, π c} : Finset (Fin n))ᶜ := fun i r j c => by
      have h1 : subPerm (fun a b => Xstar n (π a) (π b)) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
          subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ := by
        congr 1; ext a b; exact hX a b
      rw [← h1, subPerm_perm_conj]
      congr 1
      · ext x; simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ fun h => ha (by rcases h with h | h <;> [left; right] <;> exact π.injective h),
               fun hx => ⟨π.symm x, fun h => hx (by rcases h with h | h <;> [left; right] <;> (rw [← h, π.apply_symm_apply])), π.apply_symm_apply x⟩⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ fun h => ha (by rcases h with h | h <;> [left; right] <;> exact π.injective h),
               fun hx => ⟨π.symm x, fun h => hx (by rcases h with h | h <;> [left; right] <;> (rw [← h, π.apply_symm_apply])), π.apply_symm_apply x⟩⟩
    refine Fintype.sum_equiv π _ _ fun i => ?_
    refine Finset.sum_bij (fun r _ => π r)
      (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (π.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => π.injective h)
      (fun r' hr' => ⟨π.symm r', Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr').1 (by rw [← h, π.apply_symm_apply]), Finset.mem_univ _⟩, π.apply_symm_apply r'⟩)
      (fun r _ => ?_)
    refine Fintype.sum_equiv π _ _ fun j => ?_
    refine Finset.sum_bij (fun c _ => π c)
      (fun c hc => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hc).1 (π.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => π.injective h)
      (fun c' hc' => ⟨π.symm c', Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hc').1 (by rw [← h, π.apply_symm_apply]), Finset.mem_univ _⟩, π.apply_symm_apply c'⟩)
      (fun c _ => by rw [hsub])

/-- `LkForm n k` is a `SymBilin n`. -/
noncomputable def LkSymBilin (n k : ℕ) : SymBilin n where
  fn := LkForm n k
  add_left := fun A B C => by
    unfold LkForm
    have hC : ∀ I J, Cmat n (A + B) I J = Cmat n A I J + Cmat n B I J := fun I J => by
      unfold Cmat; simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    simp_rw [hC, add_mul, Finset.sum_add_distrib, mul_add]
  smul_left := fun c A C => by
    unfold LkForm
    have hC : ∀ I J, Cmat n (c • A) I J = c * Cmat n A I J := fun I J => by
      unfold Cmat; simp_rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
    simp_rw [hC, mul_assoc, ← Finset.mul_sum]; ring
  symm := fun A B => by
    unfold LkForm; apply congrArg (((k : ℝ) ^ 2)⁻¹ * ·)
    let Ph := (Finset.univ : Finset (Fin n)).powersetCard (k - 1)
    have hswap4 : ∀ (F : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ),
        (∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, F I₁ J₁ I₂ J₂) =
        ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, ∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, F I₁ J₁ I₂ J₂ := fun F => by
      have h1 : ∀ I₁, (∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, F I₁ J₁ I₂ J₂) =
          ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, ∑ J₁ ∈ Ph, F I₁ J₁ I₂ J₂ := fun I₁ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I₂ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl fun I₁ _ => h1 I₁, Finset.sum_comm]
      refine Finset.sum_congr rfl fun I₂ _ => Finset.sum_comm
    refine (hswap4 fun I₁ J₁ I₂ J₂ => Cmat n A I₁ J₁ * Cmat n B I₂ J₂ * gramG n I₁ I₂ * gramG n J₁ J₂).trans ?_
    refine Finset.sum_congr rfl fun I₂ _ => Finset.sum_congr rfl fun J₂ _ =>
      Finset.sum_congr rfl fun I₁ _ => Finset.sum_congr rfl fun J₁ _ => by
      rw [gramG_symm I₁ I₂, gramG_symm J₁ J₂]; ring
  trans_inv := fun A B => by
    unfold LkForm; apply congrArg (((k : ℝ) ^ 2)⁻¹ * ·)
    have hCt : ∀ M I J, Cmat n Mᵀ I J = Cmat n M J I := fun M I J => by
      unfold Cmat; apply congrArg ((alpha n)⁻¹ * ·); rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [Matrix.transpose_apply, ← subPerm_transpose, Xstar_transpose]
    let Ph := (Finset.univ : Finset (Fin n)).powersetCard (k - 1)
    have hswap : ∀ (F : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ),
        (∑ I₁ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, F I₁ J₁ I₂ J₂) =
        ∑ J₁ ∈ Ph, ∑ I₁ ∈ Ph, ∑ J₂ ∈ Ph, ∑ I₂ ∈ Ph, F I₁ J₁ I₂ J₂ := fun F => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun I₁ _ => Finset.sum_comm
    refine (hswap fun I₁ J₁ I₂ J₂ => Cmat n Aᵀ I₁ J₁ * Cmat n Bᵀ I₂ J₂ * gramG n I₁ I₂ * gramG n J₁ J₂).trans ?_
    refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun I₁ _ =>
      Finset.sum_congr rfl fun J₂ _ => Finset.sum_congr rfl fun I₂ _ => by
      rw [hCt A I₁ J₁, hCt B I₂ J₂]; ring
  perm_inv := fun π hn hπ0 A B => by
    unfold LkForm; apply congrArg (((k : ℝ) ^ 2)⁻¹ * ·)
    have hX : ∀ i j : Fin n, Xstar n (π i) (π j) = Xstar n i j := fun i j => by
      have hz : ∀ x : Fin n, (π x).val = 0 ↔ x.val = 0 := fun x => by
        constructor
        · intro h; exact congrArg Fin.val (π.injective ((Fin.ext h).trans hπ0.symm))
        · intro h; rw [show x = ⟨0, hn⟩ from Fin.ext h, hπ0]
      unfold Xstar; simp [hz, π.injective.eq_iff]
    have hCp : ∀ M (I J : Finset (Fin n)),
        Cmat n (fun i j => M (π i) (π j)) I J = Cmat n M (I.image π) (J.image π) := fun M I J => by
      unfold Cmat; congr 1
      have him_compl : ∀ S : Finset (Fin n), (S.image π)ᶜ = Sᶜ.image π := fun S => by
        ext x; simp only [Finset.mem_compl, Finset.mem_image]
        exact ⟨fun hx => ⟨π.symm x, fun h => hx ⟨π.symm x, h, π.apply_symm_apply x⟩, π.apply_symm_apply x⟩,
               fun ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ => ha ((π.injective (hax.trans hbx.symm)) ▸ hb)⟩
      rw [him_compl I, him_compl J, Finset.sum_image (fun _ _ _ _ h => π.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => π.injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ =
          subPerm (Xstar n) (insert (π i) (I.image π))ᶜ (insert (π j) (J.image π))ᶜ := by
        have h1 : subPerm (fun a b => Xstar n (π a) (π b)) (insert i I)ᶜ (insert j J)ᶜ =
            subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ := by congr 1; ext a b; exact hX a b
        rw [← h1, subPerm_perm_conj, ← him_compl (insert i I), ← him_compl (insert j J),
            Finset.image_insert, Finset.image_insert]
      rw [hsub]
    let Ph := (Finset.univ : Finset (Fin n)).powersetCard (k - 1)
    have hbij : ∀ (F : Finset (Fin n) → ℝ), ∑ S ∈ Ph, F (S.image π) = ∑ S ∈ Ph, F S := fun F =>
      Finset.sum_bij (fun S _ => S.image π)
        (fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective S π.injective).trans (Finset.mem_powersetCard.mp hS).2⟩)
        (fun S₁ _ S₂ _ hEq => by
          ext x; have := congrArg (fun T => π x ∈ T) hEq
          simp only [Finset.mem_image, π.injective.eq_iff, exists_eq_right] at this; exact iff_of_eq this)
        (fun T hT => ⟨T.image π.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective T π.symm.injective).trans (Finset.mem_powersetCard.mp hT).2⟩, by
          ext y; simp only [Finset.mem_image]
          exact ⟨fun ⟨a, ⟨b, hb, hba⟩, hy⟩ => by rw [← hba, π.apply_symm_apply] at hy; rwa [← hy],
            fun hy => ⟨π.symm y, ⟨y, hy, rfl⟩, π.apply_symm_apply y⟩⟩⟩)
        (fun _ _ => rfl)
    have h1 : ∀ I₁ J₁ I₂ J₂ : Finset (Fin n),
        Cmat n (fun i j => A (π i) (π j)) I₁ J₁ * Cmat n (fun i j => B (π i) (π j)) I₂ J₂ *
          gramG n I₁ I₂ * gramG n J₁ J₂ =
        Cmat n A (I₁.image π) (J₁.image π) * Cmat n B (I₂.image π) (J₂.image π) *
          gramG n (I₁.image π) (I₂.image π) * gramG n (J₁.image π) (J₂.image π) := fun I₁ J₁ I₂ J₂ => by
      rw [hCp A I₁ J₁, hCp B I₂ J₂, gramG_perm_conj π I₁ I₂, gramG_perm_conj π J₁ J₂]
    simp_rw [h1]
    rw [hbij (fun I₁ => ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph,
      Cmat n A I₁ (J₁.image π) * Cmat n B (I₂.image π) (J₂.image π) *
        gramG n I₁ (I₂.image π) * gramG n (J₁.image π) (J₂.image π))]
    refine Finset.sum_congr rfl fun I₁ _ => ?_
    rw [hbij (fun J₁ => ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph,
      Cmat n A I₁ J₁ * Cmat n B (I₂.image π) (J₂.image π) *
        gramG n I₁ (I₂.image π) * gramG n J₁ (J₂.image π))]
    refine Finset.sum_congr rfl fun J₁ _ => ?_
    rw [hbij (fun I₂ => ∑ J₂ ∈ Ph,
      Cmat n A I₁ J₁ * Cmat n B I₂ (J₂.image π) *
        gramG n I₁ I₂ * gramG n J₁ (J₂.image π))]
    refine Finset.sum_congr rfl fun I₂ _ => ?_
    exact hbij (fun J₂ => Cmat n A I₁ J₁ * Cmat n B I₂ J₂ * gramG n I₁ I₂ * gramG n J₁ J₂)

/-- **`n = 4` Constant-Mode Lower Bound Boost**:
When `n = 4`, `InFace X`, `frobNormSq (X - uniformMat 4) ≤ (543/1000)^2`, and
`s = √(frobNormSq (X - Xstar 4)) > 1/5`, we have `(11/6) * (Δ 0 0)^2 ≥ (49/100) * s^2`. -/
lemma n4_const_mode_boost {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : InFace X)
    (hR : frobNormSq (X - uniformMat 4) ≤ (543 / 1000 : ℝ) ^ 2)
    (hs_gt : (1 / 5 : ℝ) < Real.sqrt (frobNormSq (X - Xstar 4))) :
    (49 / 100 : ℝ) * frobNormSq (X - Xstar 4) ≤ (11 / 6 : ℝ) * ((X - Xstar 4) ⟨0, by decide⟩ ⟨0, by decide⟩) ^ 2 := by
  set Δ := X - Xstar 4
  set s := Real.sqrt (frobNormSq Δ)
  have hΔ : InTangent Δ := inTangent_sub hX (inFace_Xstar (by decide))
  have hs_sq : s ^ 2 = frobNormSq Δ := Real.sq_sqrt (frobNormSq_nonneg Δ)
  -- Explicit orthogonal projection matrix `X0` at `t0 = 2/11`, `a0 = 3/11`, `b0 = 7/22`!
  let X0 : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if i.val = 0 then (if j.val = 0 then (2 / 11 : ℝ) else 3 / 11)
    else (if j.val = 0 then 3 / 11 else if i = j then 0 else 7 / 22)
  have hXstar4 : ∀ i j : Fin 4, Xstar 4 i j =
      if i.val = 0 then (if j.val = 0 then (1 / 4 : ℝ) else 1 / 4)
      else (if j.val = 0 then 1 / 4 else if i = j then 0 else 3 / 8) := by
    have hd3 : numDerangements 3 = 2 := by decide
    have hd2 : numDerangements 2 = 1 := by decide
    have hD4 : denomD 4 = 8 := by unfold denomD; norm_num [hd3, hd2]
    have ht4 : tStar 4 = 1 / 4 := by unfold tStar; rw [hD4, hd2]; norm_num
    have ha4 : aStar 4 = 1 / 4 := by unfold aStar; rw [hD4, hd3]; norm_num
    have hb4 : bStar 4 = 3 / 8 := by unfold bStar; rw [hD4, hd3, hd2]; norm_num
    intro i j; unfold Xstar; rw [ht4, ha4, hb4]
  -- Expand `frobNormSq (X - uniformMat 4) = frobNormSq Δ + (1/4) * Δ 0 0 + 9/32`!
  have hP_eq : frobNormSq (X - uniformMat 4) = frobNormSq Δ + (1 / 4 : ℝ) * Δ ⟨0, by decide⟩ ⟨0, by decide⟩ + 9 / 32 := by
    have hX_split : X - uniformMat 4 = Δ + (Xstar 4 - uniformMat 4) := by ext i j; simp [Δ]
    have hfrob_add : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
        frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := fun A B => by
      unfold frobNormSq frobInner
      have h1 : ∀ i j, ((A + B) i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2 := fun i j => by
        simp only [Matrix.add_apply]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hX_split, hfrob_add]
    have hXP_norm : frobNormSq (Xstar 4 - uniformMat 4) = 9 / 32 := by
      unfold frobNormSq
      simp only [Fin.sum_univ_four, Matrix.sub_apply, hXstar4, uniformMat, Fin.isValue,
                 Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by decide,
                 show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
                 show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
                 show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
                 ↓reduceIte]
      norm_num
    have hXP_inn : frobInner Δ (Xstar 4 - uniformMat 4) = (1 / 8 : ℝ) * Δ ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      unfold frobInner
      have hr0 := hΔ.1.1 0; have hr1 := hΔ.1.1 1
      have hr2 := hΔ.1.1 2; have hr3 := hΔ.1.1 3
      have hc0 := hΔ.1.2 0; have hc1 := hΔ.1.2 1
      have hc2 := hΔ.1.2 2; have hc3 := hΔ.1.2 3
      have hd1 : Δ 1 1 = 0 := hΔ.2 1 1 (by unfold Allowed; simp)
      have hd2 : Δ 2 2 = 0 := hΔ.2 2 2 (by unfold Allowed; simp)
      have hd3 : Δ 3 3 = 0 := hΔ.2 3 3 (by unfold Allowed; simp)
      simp only [Fin.sum_univ_four, Matrix.sub_apply, hXstar4, uniformMat, Fin.isValue,
                 Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by decide,
                 show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
                 show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
                 show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
                 ↓reduceIte] at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3 ⊢
      norm_num at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3 ⊢
      change _ = (1 / 8 : ℝ) * Δ 0 0
      linarith
    rw [hXP_norm, hXP_inn]; ring
  rw [hP_eq, ← hs_sq] at hR
  have hlin : (132 / 1000 : ℝ) * s ≤ -(1 / 4 : ℝ) * Δ ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    nlinarith [hs_gt]
  have hsq : ((132 / 1000 : ℝ) * s) ^ 2 ≤ (-(1 / 4 : ℝ) * Δ ⟨0, by decide⟩ ⟨0, by decide⟩) ^ 2 := by
    have hnn : 0 ≤ (132 / 1000 : ℝ) * s := by linarith
    nlinarith
  rw [← hs_sq]
  nlinarith

/-! ### 5. Fast integer-ceiling evaluators for `L_2`, `L_k`, and slot bounds (`n = 4..20`) -/

structure Vec8 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α

def Vec8.get {α : Type} (v : Vec8 α) : ℕ → α
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | _ => v.v7

def Vec8.ofFn {α : Type} (f : ℕ → α) : Vec8 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

lemma Vec8.get_ofFn {α : Type} (f : ℕ → α) {i : ℕ} (hi : i < 8) :
    (Vec8.ofFn f).get i = f i := by
  interval_cases i <;> rfl

structure Vec10 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α

def Vec10.get {α : Type} (v : Vec10 α) : ℕ → α
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4
  | 5 => v.v5 | 6 => v.v6 | 7 => v.v7 | 8 => v.v8 | _ => v.v9

def Vec10.ofFn {α : Type} (f : ℕ → α) : Vec10 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9⟩

lemma Vec10.get_ofFn {α : Type} (f : ℕ → α) {i : ℕ} (hi : i < 10) :
    (Vec10.ofFn f).get i = f i := by
  interval_cases i <;> rfl

private def seqVec8 {α β : Type} (s : α → (α → β) → β) (v : Vec8 α) (k : Vec8 α → β) : β :=
  match v with
  | ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ =>
    s v0 fun a0 => s v1 fun a1 => s v2 fun a2 => s v3 fun a3 =>
    s v4 fun a4 => s v5 fun a5 => s v6 fun a6 => s v7 fun a7 =>
    k ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩

private lemma seqVec8_eq {α β : Type} (s : α → (α → β) → β) (hs : ∀ x f, s x f = f x)
    (v : Vec8 α) (k : Vec8 α → β) : seqVec8 s v k = k v := by
  rcases v with ⟨_, _, _, _, _, _, _, _⟩; simp only [seqVec8, hs]

private def seqVec10 {α β : Type} (s : α → (α → β) → β) (v : Vec10 α) (k : Vec10 α → β) : β :=
  match v with
  | ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ =>
    s v0 fun a0 => s v1 fun a1 => s v2 fun a2 => s v3 fun a3 => s v4 fun a4 =>
    s v5 fun a5 => s v6 fun a6 => s v7 fun a7 => s v8 fun a8 => s v9 fun a9 =>
    k ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

private lemma seqVec10_eq {α β : Type} (s : α → (α → β) → β) (hs : ∀ x f, s x f = f x)
    (v : Vec10 α) (k : Vec10 α → β) : seqVec10 s v k = k v := by
  rcases v with ⟨_, _, _, _, _, _, _, _, _, _⟩; simp only [seqVec10, hs]

private def seqQPair {α : Type} (q : QPair) (k : QPair → α) : α :=
  match q with
  | ⟨n, d⟩ => sInt n fun n' => sNat d fun d' => k ⟨n', d'⟩

private lemma seqQPair_eq {α : Type} (q : QPair) (k : QPair → α) : seqQPair q k = k q := by
  rcases q with ⟨_, _⟩; simp only [seqQPair, sInt_eq, sNat_eq]

private def sumIccZLoop (f : ℕ → ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    sNat i fun i => sInt (acc + f i) fun acc' => sumIccZLoop f rem (i + 1) acc'

def sumIccZ (lo hi : ℕ) (f : ℕ → ℤ) : ℤ :=
  if lo ≤ hi then sumIccZLoop f (hi - lo + 1) lo 0 else 0

private lemma sumIccZ_eq (lo hi : ℕ) (f : ℕ → ℤ) :
    (sumIccZ lo hi f : ℝ) = ∑ k ∈ Finset.Icc lo hi, (f k : ℝ) := by
  have hloop : ∀ (rem i : ℕ) (acc : ℤ),
      (sumIccZLoop f rem i acc : ℝ) = (acc : ℝ) + ∑ k ∈ Finset.Ico i (i + rem), (f k : ℝ) := by
    intro rem; induction rem with
    | zero => intro i acc; simp [sumIccZLoop]
    | succ rem ih =>
      intro i acc
      simp only [sumIccZLoop, sNat_eq, sInt_eq, ih, Int.cast_add]
      have hIco : Finset.Ico i (i + (rem + 1)) = insert i (Finset.Ico (i + 1) (i + 1 + rem)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), add_assoc]
  unfold sumIccZ
  split_ifs with hle
  · rw [hloop, Int.cast_zero, zero_add]
    congr 1; ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  · have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hle
    rw [hempty]; simp

/-- Reusable powerset-cardinality splitting lemma over a disjoint union `A ∪ B`. -/
private lemma sum_powersetCard_split {α : Type} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) (r : ℕ) (F : Finset α → Finset α → ℝ) :
    ∑ S ∈ (A ∪ B).powersetCard r, F (S ∩ A) (S ∩ B) =
    ∑ a ∈ Finset.Icc 0 r,
      ∑ S₁ ∈ A.powersetCard a, ∑ S₂ ∈ B.powersetCard (r - a), F S₁ S₂ := by
  have h1 : ∑ a ∈ Finset.Icc 0 r, ∑ S₁ ∈ A.powersetCard a, ∑ S₂ ∈ B.powersetCard (r - a), F S₁ S₂ =
      ∑ p ∈ ((Finset.Icc 0 r).sigma fun a => (A.powersetCard a) ×ˢ (B.powersetCard (r - a))),
        F p.2.1 p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    exact (Finset.sum_product (A.powersetCard a) (B.powersetCard (r - a)) (fun p => F p.1 p.2)).symm
  rw [h1]
  refine Finset.sum_bij (fun S _ => ⟨(S ∩ A).card, (S ∩ A, S ∩ B)⟩)
    (fun S hS => by
      rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
      have hunion : S ∩ A ∪ S ∩ B = S := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
      have hd : Disjoint (S ∩ A) (S ∩ B) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      have hadd : (S ∩ A).card + (S ∩ B).card = r := by
        rw [← Finset.card_union_of_disjoint hd, hunion, hcard]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by dsimp only; omega⟩, ?_⟩
      dsimp only
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; omega⟩⟩)
    (fun S₁ h1 S₂ h2 hEq => by
      have hsub1 : S₁ ⊆ A ∪ B := (Finset.mem_powersetCard.mp h1).1
      have hsub2 : S₂ ⊆ A ∪ B := (Finset.mem_powersetCard.mp h2).1
      have hpair : (S₁ ∩ A, S₁ ∩ B) = (S₂ ∩ A, S₂ ∩ B) := by
        have h := congrArg Sigma.snd hEq
        simpa only [heq_eq_eq] using h
      have hA : S₁ ∩ A = S₂ ∩ A := congrArg Prod.fst hpair
      have hB : S₁ ∩ B = S₂ ∩ B := congrArg Prod.snd hpair
      calc S₁ = S₁ ∩ (A ∪ B) := (Finset.inter_eq_left.mpr hsub1).symm
        _ = S₁ ∩ A ∪ S₁ ∩ B := Finset.inter_union_distrib_left _ _ _
        _ = S₂ ∩ A ∪ S₂ ∩ B := by rw [hA, hB]
        _ = S₂ ∩ (A ∪ B) := (Finset.inter_union_distrib_left _ _ _).symm
        _ = S₂ := Finset.inter_eq_left.mpr hsub2)
    (fun ⟨a, (S₁, S₂)⟩ hp => by
      rcases Finset.mem_sigma.mp hp with ⟨ha, hpr⟩
      dsimp only at ha hpr
      rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
      rcases Finset.mem_powersetCard.mp h1 with ⟨hsub1, hc1⟩
      rcases Finset.mem_powersetCard.mp h2 with ⟨hsub2, hc2⟩
      have ha_le : a ≤ r := (Finset.mem_Icc.mp ha).2
      have hd : Disjoint S₁ S₂ := Disjoint.mono hsub1 hsub2 hdisj
      have hiA : (S₁ ∪ S₂) ∩ A = S₁ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hsub1,
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hsub2 hdisj.symm), Finset.union_empty]
      have hiB : (S₁ ∪ S₂) ∩ B = S₂ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hsub2,
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hsub1 hdisj), Finset.empty_union]
      refine ⟨S₁ ∪ S₂, Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union hsub1 hsub2, by
        rw [Finset.card_union_of_disjoint hd, hc1, hc2]; omega⟩, ?_⟩
      ext
      · simp [hiA, hc1]
      · simp [hiA, hiB])
    (fun _ _ => rfl)

/-- Pure `Nat.div`/`Nat.mod` 5-bit mask helpers (zero bitwise lemma overhead, instant in `by decide` & `omega`!). -/
def hasBit (m r : ℕ) : Bool := (m / 2 ^ r) % 2 == 1

def pop5 (m : ℕ) : ℕ :=
  m % 2 + (m / 2) % 2 + (m / 4) % 2 + (m / 8) % 2 + (m / 16) % 2

def bitAnd5 (a b : ℕ) : ℕ :=
  (if a % 2 == 1 && b % 2 == 1 then 1 else 0) +
  (if (a / 2) % 2 == 1 && (b / 2) % 2 == 1 then 2 else 0) +
  (if (a / 4) % 2 == 1 && (b / 4) % 2 == 1 then 4 else 0) +
  (if (a / 8) % 2 == 1 && (b / 8) % 2 == 1 then 8 else 0) +
  (if (a / 16) % 2 == 1 && (b / 16) % 2 == 1 then 16 else 0)

def bitOr3 (m r : ℕ) : ℕ := if hasBit m r then m else m + 2 ^ r

def Dset (n dp : ℕ) : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.1 < dp

def maskOf {n : ℕ} (dp : ℕ) (hdp : dp ≤ n) (S : Finset (Fin n)) : ℕ :=
  ∑ t : Fin dp, if (⟨t.1, Nat.lt_of_lt_of_le t.2 hdp⟩ : Fin n) ∈ S then 2 ^ t.1 else 0

def setOfMask {n : ℕ} (dp : ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => x.1 < dp ∧ hasBit m x.1 = true

private def maskBit {n : ℕ} (dp : ℕ) (hdp : dp ≤ n) (S : Finset (Fin n)) (t : ℕ) : ℕ :=
  if ht : t < dp then (if (⟨t, Nat.lt_of_lt_of_le ht hdp⟩ : Fin n) ∈ S then 1 else 0) else 0

private lemma maskBit_le_one {n dp : ℕ} (hdp : dp ≤ n) (S : Finset (Fin n)) (t : ℕ) :
    maskBit dp hdp S t ≤ 1 := by
  unfold maskBit; split_ifs <;> omega

private lemma maskBit_of_ge {n dp : ℕ} (hdp : dp ≤ n) (S : Finset (Fin n)) {t : ℕ} (ht : dp ≤ t) :
    maskBit dp hdp S t = 0 := by
  unfold maskBit; rw [dif_neg (by omega)]

private lemma maskBit_of_lt {n dp : ℕ} (hdp : dp ≤ n) (S : Finset (Fin n)) {t : ℕ} (ht : t < dp) :
    maskBit dp hdp S t = if (⟨t, Nat.lt_of_lt_of_le ht hdp⟩ : Fin n) ∈ S then 1 else 0 := by
  unfold maskBit; exact dif_pos ht

private lemma maskOf_bit_form {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) (S : Finset (Fin n)) :
    maskOf dp hdp S =
      maskBit dp hdp S 0 + 2 * maskBit dp hdp S 1 + 4 * maskBit dp hdp S 2 +
      8 * maskBit dp hdp S 3 + 16 * maskBit dp hdp S 4 := by
  unfold maskOf maskBit
  have hmul : ∀ (P : Prop) [Decidable P] (c : ℕ), (if P then c else 0) = c * if P then 1 else 0 := by
    intro P _ c; by_cases hP : P <;> simp [hP]
  interval_cases dp
  · simp
  · simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, show 0 < 1 by decide,
               show ¬ 1 < 1 by decide, show ¬ 2 < 1 by decide, show ¬ 3 < 1 by decide, show ¬ 4 < 1 by decide,
               ↓reduceDIte]; omega
  · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
               show 0 < 2 by decide, show 1 < 2 by decide, show ¬ 2 < 2 by decide,
               show ¬ 3 < 2 by decide, show ¬ 4 < 2 by decide, ↓reduceDIte]
    rw [hmul _ 2]; omega
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
               show (2 : ℕ) ^ 2 = 4 by decide, show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide,
               show ¬ 3 < 3 by decide, show ¬ 4 < 3 by decide, ↓reduceDIte]
    rw [hmul _ 2, hmul _ 4]; omega
  · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by decide,
               pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 3 = 8 by decide,
               show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
               show ¬ 4 < 4 by decide, ↓reduceDIte]
    rw [hmul _ 2, hmul _ 4, hmul _ 8]; omega
  · simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
               show ((3 : Fin 5) : ℕ) = 3 by decide, show ((4 : Fin 5) : ℕ) = 4 by decide,
               pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 3 = 8 by decide,
               show (2 : ℕ) ^ 4 = 16 by decide, show 0 < 5 by decide, show 1 < 5 by decide,
               show 2 < 5 by decide, show 3 < 5 by decide, show 4 < 5 by decide, ↓reduceDIte]
    rw [hmul _ 2, hmul _ 4, hmul _ 8, hmul _ 16]

private lemma bit_val_of_hasBit {m t : ℕ} {P : Prop} [Decidable P] (h : hasBit m t = decide P) :
    (m / 2 ^ t) % 2 = if P then 1 else 0 := by
  unfold hasBit at h
  by_cases hP : P
  · simp only [hP, decide_true, beq_iff_eq, ↓reduceIte] at h ⊢; exact h
  · simp only [hP, decide_false, beq_eq_false_iff_ne, ↓reduceIte] at h ⊢; omega

private lemma hasBit_maskOf {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) (S : Finset (Fin n))
    {t : ℕ} (ht : t < dp) :
    hasBit (maskOf dp hdp S) t = decide ((⟨t, by omega⟩ : Fin n) ∈ S) := by
  have hm := maskOf_bit_form hdp hdp5 S
  have h0 := maskBit_le_one hdp S 0; have h1 := maskBit_le_one hdp S 1; have h2 := maskBit_le_one hdp S 2
  have h3 := maskBit_le_one hdp S 3; have h4 := maskBit_le_one hdp S 4
  have ht5 : t < 5 := by omega
  have hdiv : (maskOf dp hdp S / 2 ^ t) % 2 = maskBit dp hdp S t := by
    rw [hm]; interval_cases t <;> omega
  unfold hasBit; rw [hdiv, maskBit_of_lt hdp S ht]
  by_cases h : (⟨t, Nat.lt_of_lt_of_le ht hdp⟩ : Fin n) ∈ S <;> simp [h]

private lemma maskOf_lt {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) (S : Finset (Fin n)) :
    maskOf dp hdp S < 2 ^ dp := by
  have hm := maskOf_bit_form hdp hdp5 S
  have h0 := maskBit_le_one hdp S 0; have h1 := maskBit_le_one hdp S 1; have h2 := maskBit_le_one hdp S 2
  have h3 := maskBit_le_one hdp S 3; have h4 := maskBit_le_one hdp S 4
  rw [hm]
  clear hm
  interval_cases dp
  · rw [maskBit_of_ge hdp S (t := 0) (by omega), maskBit_of_ge hdp S (t := 1) (by omega),
        maskBit_of_ge hdp S (t := 2) (by omega), maskBit_of_ge hdp S (t := 3) (by omega),
        maskBit_of_ge hdp S (t := 4) (by omega)]; omega
  · rw [maskBit_of_ge hdp S (t := 1) (by omega), maskBit_of_ge hdp S (t := 2) (by omega),
        maskBit_of_ge hdp S (t := 3) (by omega), maskBit_of_ge hdp S (t := 4) (by omega)]; omega
  · rw [maskBit_of_ge hdp S (t := 2) (by omega), maskBit_of_ge hdp S (t := 3) (by omega),
        maskBit_of_ge hdp S (t := 4) (by omega)]; omega
  · rw [maskBit_of_ge hdp S (t := 3) (by omega), maskBit_of_ge hdp S (t := 4) (by omega)]; omega
  · rw [maskBit_of_ge hdp S (t := 4) (by omega)]; omega
  · omega

private lemma pop5_maskOf {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) (S : Finset (Fin n)) :
    pop5 (maskOf dp hdp S) = (S ∩ Dset n dp).card := by
  have hcard : (S ∩ Dset n dp).card = ∑ t : Fin dp, maskBit dp hdp S t.1 := by
    have h1 : (S ∩ Dset n dp).card = ∑ x ∈ Dset n dp, if x ∈ S then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
    rw [h1]
    refine Finset.sum_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin dp))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin dp => z.1) h))
      (fun t _ => ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 hdp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
      (fun x hx => (maskBit_of_lt hdp S (Finset.mem_filter.mp hx).2).symm)
  rw [hcard]
  have hm := maskOf_bit_form hdp hdp5 S
  have h0 := maskBit_le_one hdp S 0; have h1 := maskBit_le_one hdp S 1; have h2 := maskBit_le_one hdp S 2
  have h3 := maskBit_le_one hdp S 3; have h4 := maskBit_le_one hdp S 4
  have hsum5 : ∑ t : Fin dp, maskBit dp hdp S t.1 =
      maskBit dp hdp S 0 + maskBit dp hdp S 1 + maskBit dp hdp S 2 + maskBit dp hdp S 3 + maskBit dp hdp S 4 := by
    clear hcard hm h0 h1 h2 h3 h4
    interval_cases dp
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, maskBit_of_ge hdp S (t := 0) (by omega),
                 maskBit_of_ge hdp S (t := 1) (by omega), maskBit_of_ge hdp S (t := 2) (by omega),
                 maskBit_of_ge hdp S (t := 3) (by omega), maskBit_of_ge hdp S (t := 4) (by omega)]
      rfl
    · simp only [Fin.sum_univ_one, Fin.val_zero, maskBit_of_ge hdp S (t := 1) (by omega),
                 maskBit_of_ge hdp S (t := 2) (by omega), maskBit_of_ge hdp S (t := 3) (by omega),
                 maskBit_of_ge hdp S (t := 4) (by omega)]; omega
    · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, maskBit_of_ge hdp S (t := 2) (by omega),
                 maskBit_of_ge hdp S (t := 3) (by omega), maskBit_of_ge hdp S (t := 4) (by omega)]; omega
    · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
                 maskBit_of_ge hdp S (t := 3) (by omega), maskBit_of_ge hdp S (t := 4) (by omega)]; omega
    · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
                 show ((3 : Fin 4) : ℕ) = 3 by decide, maskBit_of_ge hdp S (t := 4) (by omega)]; omega
    · simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
                 show ((3 : Fin 5) : ℕ) = 3 by decide, show ((4 : Fin 5) : ℕ) = 4 by decide]
  unfold pop5; rw [hm, hsum5]
  have d0 : (maskBit dp hdp S 0 + 2 * maskBit dp hdp S 1 + 4 * maskBit dp hdp S 2 + 8 * maskBit dp hdp S 3 + 16 * maskBit dp hdp S 4) % 2 = maskBit dp hdp S 0 := by omega
  have d1 : (maskBit dp hdp S 0 + 2 * maskBit dp hdp S 1 + 4 * maskBit dp hdp S 2 + 8 * maskBit dp hdp S 3 + 16 * maskBit dp hdp S 4) / 2 % 2 = maskBit dp hdp S 1 := by clear d0; omega
  have d2 : (maskBit dp hdp S 0 + 2 * maskBit dp hdp S 1 + 4 * maskBit dp hdp S 2 + 8 * maskBit dp hdp S 3 + 16 * maskBit dp hdp S 4) / 4 % 2 = maskBit dp hdp S 2 := by clear d0 d1; omega
  have d3 : (maskBit dp hdp S 0 + 2 * maskBit dp hdp S 1 + 4 * maskBit dp hdp S 2 + 8 * maskBit dp hdp S 3 + 16 * maskBit dp hdp S 4) / 8 % 2 = maskBit dp hdp S 3 := by clear d0 d1 d2; omega
  have d4 : (maskBit dp hdp S 0 + 2 * maskBit dp hdp S 1 + 4 * maskBit dp hdp S 2 + 8 * maskBit dp hdp S 3 + 16 * maskBit dp hdp S 4) / 16 % 2 = maskBit dp hdp S 4 := by clear d0 d1 d2 d3; omega
  rw [d0, d1, d2, d3, d4]

private lemma maskOf_setOfMask {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) {m : ℕ} (hm : m < 2 ^ dp) :
    maskOf dp hdp (setOfMask dp m) = m := by
  have heq := maskOf_bit_form hdp hdp5 (setOfMask dp m)
  rw [heq]
  have hbit : ∀ (t : ℕ), maskBit dp hdp (setOfMask dp m) t = if t < dp then (m / 2 ^ t) % 2 else 0 := fun t => by
    by_cases ht : t < dp
    · rw [maskBit_of_lt hdp _ ht, if_pos ht]
      simp only [setOfMask, hasBit, Finset.mem_filter, Finset.mem_univ, true_and, ht, beq_iff_eq]
      split_ifs <;> omega
    · rw [maskBit_of_ge hdp _ (by omega), if_neg ht]
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4]
  clear heq hbit
  interval_cases dp <;> simp only [show ¬ 0 < 0 by decide, show 0 < 1 by decide, show ¬ 1 < 1 by decide,
    show 0 < 2 by decide, show 1 < 2 by decide, show ¬ 2 < 2 by decide,
    show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide, show ¬ 3 < 3 by decide,
    show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide, show ¬ 4 < 4 by decide,
    show 0 < 5 by decide, show 1 < 5 by decide, show 2 < 5 by decide, show 3 < 5 by decide, show 4 < 5 by decide,
    show ¬ 1 < 0 by decide, show ¬ 2 < 0 by decide, show ¬ 3 < 0 by decide, show ¬ 4 < 0 by decide,
    show ¬ 2 < 1 by decide, show ¬ 3 < 1 by decide, show ¬ 4 < 1 by decide,
    show ¬ 3 < 2 by decide, show ¬ 4 < 2 by decide, show ¬ 4 < 3 by decide, ↓reduceIte] at hm ⊢ <;> omega

private lemma setOfMask_maskOf {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) {S : Finset (Fin n)}
    (hsub : S ⊆ Dset n dp) : setOfMask dp (maskOf dp hdp S) = S := by
  ext x; simp only [setOfMask, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hb⟩
    rw [hasBit_maskOf hdp hdp5 S hx, decide_eq_true_eq] at hb; exact hb
  · intro hx
    have hxd : x.1 < dp := (Finset.mem_filter.mp (hsub hx)).2
    exact ⟨hxd, by rw [hasBit_maskOf hdp hdp5 S hxd, decide_eq_true_eq]; exact hx⟩

private lemma pop5_setOfMask {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) {m : ℕ} (hm : m < 2 ^ dp) :
    (setOfMask dp m : Finset (Fin n)).card = pop5 m := by
  have hsub : setOfMask (n := n) dp m ⊆ Dset n dp := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have h1 := pop5_maskOf hdp hdp5 (setOfMask (n := n) dp m)
  rw [maskOf_setOfMask hdp hdp5 hm, Finset.inter_eq_left.mpr hsub] at h1
  exact h1.symm

private lemma sum_powerset_Dset {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5)
    (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ (Dset n dp).powerset, F S = ∑ m ∈ Finset.Icc 0 (2 ^ dp - 1), F (setOfMask dp m) := by
  refine Finset.sum_bij (fun S _ => maskOf dp hdp S)
    (fun S _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (maskOf_lt hdp hdp5 S)⟩)
    (fun S₁ h1 S₂ h2 hEq => by
      rw [← setOfMask_maskOf hdp hdp5 (Finset.mem_powerset.mp h1),
          ← setOfMask_maskOf hdp hdp5 (Finset.mem_powerset.mp h2), hEq])
    (fun m hm => by
      have hm_lt : m < 2 ^ dp := by
        have h1 : 1 ≤ 2 ^ dp := Nat.one_le_pow dp 2 (by decide)
        have h2 := (Finset.mem_Icc.mp hm).2; omega
      have hsub : setOfMask (n := n) dp m ⊆ Dset n dp := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      exact ⟨setOfMask dp m, Finset.mem_powerset.mpr hsub, maskOf_setOfMask hdp hdp5 hm_lt⟩)
    (fun S hS => by rw [setOfMask_maskOf hdp hdp5 (Finset.mem_powerset.mp hS)])

private lemma bitAnd5_maskOf {n dp : ℕ} (hdp : dp ≤ n) (hdp5 : dp ≤ 5) (I J : Finset (Fin n)) :
    bitAnd5 (maskOf dp hdp I) (maskOf dp hdp J) = maskOf dp hdp (I ∩ J) := by
  have hI := maskOf_bit_form hdp hdp5 I
  have hJ := maskOf_bit_form hdp hdp5 J
  have hIJ := maskOf_bit_form hdp hdp5 (I ∩ J)
  have hI0 := maskBit_le_one hdp I 0; have hI1 := maskBit_le_one hdp I 1; have hI2 := maskBit_le_one hdp I 2
  have hI3 := maskBit_le_one hdp I 3; have hI4 := maskBit_le_one hdp I 4
  have hJ0 := maskBit_le_one hdp J 0; have hJ1 := maskBit_le_one hdp J 1; have hJ2 := maskBit_le_one hdp J 2
  have hJ3 := maskBit_le_one hdp J 3; have hJ4 := maskBit_le_one hdp J 4
  have hbit : ∀ t : ℕ, maskBit dp hdp (I ∩ J) t =
      if maskBit dp hdp I t = 1 ∧ maskBit dp hdp J t = 1 then 1 else 0 := fun t => by
    by_cases ht : t < dp
    · rw [maskBit_of_lt hdp _ ht, maskBit_of_lt hdp _ ht, maskBit_of_lt hdp _ ht]
      simp only [Finset.mem_inter]
      by_cases hi : (⟨t, Nat.lt_of_lt_of_le ht hdp⟩ : Fin n) ∈ I <;>
      by_cases hj : (⟨t, Nat.lt_of_lt_of_le ht hdp⟩ : Fin n) ∈ J <;> simp [hi, hj]
    · rw [maskBit_of_ge hdp _ (by omega), maskBit_of_ge hdp _ (by omega), maskBit_of_ge hdp _ (by omega)]; simp
  unfold bitAnd5
  rw [hI, hJ, hIJ, hbit 0, hbit 1, hbit 2, hbit 3, hbit 4]
  simp only [Bool.and_eq_true, beq_iff_eq]
  have ht0 : (if (maskBit dp hdp I 0 + 2 * maskBit dp hdp I 1 + 4 * maskBit dp hdp I 2 + 8 * maskBit dp hdp I 3 + 16 * maskBit dp hdp I 4) % 2 = 1 ∧
                  (maskBit dp hdp J 0 + 2 * maskBit dp hdp J 1 + 4 * maskBit dp hdp J 2 + 8 * maskBit dp hdp J 3 + 16 * maskBit dp hdp J 4) % 2 = 1
              then 1 else 0) = if maskBit dp hdp I 0 = 1 ∧ maskBit dp hdp J 0 = 1 then 1 else 0 := by split_ifs <;> omega
  have ht1 : (if (maskBit dp hdp I 0 + 2 * maskBit dp hdp I 1 + 4 * maskBit dp hdp I 2 + 8 * maskBit dp hdp I 3 + 16 * maskBit dp hdp I 4) / 2 % 2 = 1 ∧
                  (maskBit dp hdp J 0 + 2 * maskBit dp hdp J 1 + 4 * maskBit dp hdp J 2 + 8 * maskBit dp hdp J 3 + 16 * maskBit dp hdp J 4) / 2 % 2 = 1
              then 2 else 0) = 2 * if maskBit dp hdp I 1 = 1 ∧ maskBit dp hdp J 1 = 1 then 1 else 0 := by split_ifs <;> omega
  have ht2 : (if (maskBit dp hdp I 0 + 2 * maskBit dp hdp I 1 + 4 * maskBit dp hdp I 2 + 8 * maskBit dp hdp I 3 + 16 * maskBit dp hdp I 4) / 4 % 2 = 1 ∧
                  (maskBit dp hdp J 0 + 2 * maskBit dp hdp J 1 + 4 * maskBit dp hdp J 2 + 8 * maskBit dp hdp J 3 + 16 * maskBit dp hdp J 4) / 4 % 2 = 1
              then 4 else 0) = 4 * if maskBit dp hdp I 2 = 1 ∧ maskBit dp hdp J 2 = 1 then 1 else 0 := by split_ifs <;> omega
  have ht3 : (if (maskBit dp hdp I 0 + 2 * maskBit dp hdp I 1 + 4 * maskBit dp hdp I 2 + 8 * maskBit dp hdp I 3 + 16 * maskBit dp hdp I 4) / 8 % 2 = 1 ∧
                  (maskBit dp hdp J 0 + 2 * maskBit dp hdp J 1 + 4 * maskBit dp hdp J 2 + 8 * maskBit dp hdp J 3 + 16 * maskBit dp hdp J 4) / 8 % 2 = 1
              then 8 else 0) = 8 * if maskBit dp hdp I 3 = 1 ∧ maskBit dp hdp J 3 = 1 then 1 else 0 := by split_ifs <;> omega
  have ht4 : (if (maskBit dp hdp I 0 + 2 * maskBit dp hdp I 1 + 4 * maskBit dp hdp I 2 + 8 * maskBit dp hdp I 3 + 16 * maskBit dp hdp I 4) / 16 % 2 = 1 ∧
                  (maskBit dp hdp J 0 + 2 * maskBit dp hdp J 1 + 4 * maskBit dp hdp J 2 + 8 * maskBit dp hdp J 3 + 16 * maskBit dp hdp J 4) / 16 % 2 = 1
              then 16 else 0) = 16 * if maskBit dp hdp I 4 = 1 ∧ maskBit dp hdp J 4 = 1 then 1 else 0 := by split_ifs <;> omega
  rw [ht0, ht1, ht2, ht3, ht4]

private lemma card_Dset {n dp : ℕ} (hdp : dp ≤ n) : (Dset n dp).card = dp := by
  have hbij : (Dset n dp).card = (Finset.range dp).card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
  rw [hbij, Finset.card_range]

private lemma card_Dset_compl {n dp : ℕ} (hdp : dp ≤ n) : (Dset n dp)ᶜ.card = n - dp := by
  rw [Finset.card_compl, card_Dset hdp, Fintype.card_fin]

/-- Fast integer `hatG(n, h, ov) = n^h * gramG n I J`. -/
def hatGInt (n h ov : ℕ) : ℤ :=
  sumIccZ 0 ov fun j =>
    ((combFast ov j * (h - j).factorial * n ^ j : ℕ) : ℤ) * (if (h - j) % 2 == 0 then 1 else -1)

private lemma hatGInt_eq {n h : ℕ} (hn : 0 < n) {I J : Finset (Fin n)} (hI : I.card = h) (hJ : J.card = h) :
    gramG n I J = (hatGInt n h (I ∩ J).card : ℝ) / ((n : ℝ) ^ h) := by
  rw [gramG_eq_sum hI hJ]
  unfold hatGInt
  rw [sumIccZ_eq, Finset.sum_div]
  have hIcc : Finset.Icc 0 (I ∩ J).card = Finset.range ((I ∩ J).card + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ h := by
    have h1 : j ≤ (I ∩ J).card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : (I ∩ J).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
    omega
  rw [combFast_eq]
  have hpow : (-(n : ℝ)⁻¹) ^ (h - j) = (-1 : ℝ) ^ (h - j) * ((n : ℝ) ^ (h - j))⁻¹ := by
    rw [show (-(n : ℝ)⁻¹) = (-1 : ℝ) * (n : ℝ)⁻¹ by ring, mul_pow, inv_pow]
  have hsgn : (if (h - j) % 2 == 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ (h - j) := by
    rcases Nat.even_or_odd (h - j) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : (h - j) % 2 = 0 := by omega
      rw [hm]; simp; rw [hr, ← two_mul, pow_mul]; norm_num
    · have hm : (h - j) % 2 = 1 := by omega
      rw [hm]; simp; rw [hr, pow_succ, pow_mul]; norm_num
  have hn_split : (n : ℝ) ^ h = (n : ℝ) ^ j * (n : ℝ) ^ (h - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj_le]
  push_cast; rw [hpow, hsgn, hn_split]
  field_simp [pow_ne_zero j hn_ne, pow_ne_zero (h - j) hn_ne]

/-- Fast integer `C_hat_12(mI, mJ, l_rest) = alpha n * D^(n - k) * Cmat n (basisV n 1 2) I J`. -/
def cHat12 (cp00 cp01 cp10 cp11 : Vec10 ℤ) (mI mJ l_rest : ℕ) : ℤ :=
  let getCP (r0 c0 lt : ℕ) : ℤ :=
    if r0 == 0 then (if c0 == 0 then cp00.get lt else cp01.get lt)
    else (if c0 == 0 then cp10.get lt else cp11.get lt)
  let term (r c : ℕ) (w : ℤ) : ℤ :=
    if hasBit mI r || hasBit mJ c then 0
    else
      sNat (bitOr3 mI r) fun mI2 =>
      sNat (bitOr3 mJ c) fun mJ2 =>
      sNat (mI2 % 2) fun r0 =>
      sNat (mJ2 % 2) fun c0 =>
      sNat (((mI2 / 2) % 2) * ((mJ2 / 2) % 2) + ((mI2 / 4) % 2) * ((mJ2 / 4) % 2) + l_rest) fun lt =>
      w * getCP r0 c0 lt
  term 0 0 1 + term 1 2 1 + term 1 0 (-1) + term 0 2 (-1)

private lemma cHat12_eq {n k : ℕ} (hn : 4 ≤ n) (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hkn : k ≤ n)
    {I J : Finset (Fin n)} (hI : I.card = k - 1) (hJ : J.card = k - 1) :
    let cp00 := Vec10.ofFn fun lt => compPermInt n k 0 0 lt
    let cp01 := Vec10.ofFn fun lt => compPermInt n k 0 1 lt
    let cp10 := Vec10.ofFn fun lt => compPermInt n k 1 0 lt
    let cp11 := Vec10.ofFn fun lt => compPermInt n k 1 1 lt
    let mI := maskOf 3 (by omega) I
    let mJ := maskOf 3 (by omega) J
    let l_rest := ((I ∩ J) ∩ (Dset n 3)ᶜ).card
    alpha n * (denomD n : ℝ) ^ (n - k) * Cmat n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I J =
      (cHat12 cp00 cp01 cp10 cp11 mI mJ l_rest : ℝ) := by
  intro cp00 cp01 cp10 cp11 mI mJ l_rest
  have hα_ne : alpha n ≠ 0 := (alpha_pos (by omega)).ne'
  have hD_ne : (denomD n : ℝ) ≠ 0 := (denomD_pos_real hn).ne'
  unfold Cmat
  rw [← mul_assoc, mul_assoc (alpha n) _ ((alpha n)⁻¹), mul_comm ((denomD n : ℝ) ^ (n - k)) _,
      ← mul_assoc (alpha n), mul_inv_cancel₀ hα_ne, one_mul, Finset.mul_sum]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z0, z1])
  have h02 : z0 ≠ z2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z0, z2])
  have h12 : z1 ≠ z2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z1, z2])
  -- Only `(0,0), (1,2), (1,0), (0,2)` have nonzero `basisV n z1 z2`!
  have hsum4 :
      ∑ i ∈ Iᶜ, (denomD n : ℝ) ^ (n - k) * ∑ j ∈ Jᶜ, basisV n z1 z2 i j * subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ =
      (if z0 ∈ Iᶜ ∧ z0 ∈ Jᶜ then (denomD n : ℝ) ^ (n - k) * subPerm (Xstar n) (insert z0 I)ᶜ (insert z0 J)ᶜ else 0) +
      (if z1 ∈ Iᶜ ∧ z2 ∈ Jᶜ then (denomD n : ℝ) ^ (n - k) * subPerm (Xstar n) (insert z1 I)ᶜ (insert z2 J)ᶜ else 0) +
      (if z1 ∈ Iᶜ ∧ z0 ∈ Jᶜ then -((denomD n : ℝ) ^ (n - k) * subPerm (Xstar n) (insert z1 I)ᶜ (insert z0 J)ᶜ) else 0) +
      (if z0 ∈ Iᶜ ∧ z2 ∈ Jᶜ then -((denomD n : ℝ) ^ (n - k) * subPerm (Xstar n) (insert z0 I)ᶜ (insert z2 J)ᶜ) else 0) := by
    simp_rw [Finset.mul_sum]
    have hsplit_i : ∀ F : Fin n → ℝ,
        (∀ i, i ≠ z0 → i ≠ z1 → F i = 0) →
        ∑ i ∈ Iᶜ, F i = (if z0 ∈ Iᶜ then F z0 else 0) + (if z1 ∈ Iᶜ then F z1 else 0) := by
      intro F hF
      have hsub : ∑ i ∈ Iᶜ, F i = ∑ i ∈ Iᶜ ∩ {z0, z1}, F i := by
        symm; refine Finset.sum_subset Finset.inter_subset_left fun i hi hnot => ?_
        apply hF i <;> intro h <;> exact hnot (Finset.mem_inter.mpr ⟨hi, by simp [h]⟩)
      rw [hsub]
      have h2 : ∑ i ∈ ({z0, z1} : Finset (Fin n)), (if i ∈ Iᶜ then F i else 0) =
          (if z0 ∈ Iᶜ then F z0 else 0) + (if z1 ∈ Iᶜ then F z1 else 0) := Finset.sum_pair h01
      rw [← h2, ← Finset.sum_filter]; congr 1; ext i; simp [and_comm]
    have hsplit_j : ∀ F : Fin n → ℝ,
        (∀ j, j ≠ z0 → j ≠ z2 → F j = 0) →
        ∑ j ∈ Jᶜ, F j = (if z0 ∈ Jᶜ then F z0 else 0) + (if z2 ∈ Jᶜ then F z2 else 0) := by
      intro F hF
      have hsub : ∑ j ∈ Jᶜ, F j = ∑ j ∈ Jᶜ ∩ {z0, z2}, F j := by
        symm; refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
        apply hF j <;> intro h <;> exact hnot (Finset.mem_inter.mpr ⟨hj, by simp [h]⟩)
      rw [hsub]
      have h2 : ∑ j ∈ ({z0, z2} : Finset (Fin n)), (if j ∈ Jᶜ then F j else 0) =
          (if z0 ∈ Jᶜ then F z0 else 0) + (if z2 ∈ Jᶜ then F z2 else 0) := Finset.sum_pair h02
      rw [← h2, ← Finset.sum_filter]; congr 1; ext j; simp [and_comm]
    have hzero_i : ∀ i : Fin n, i ≠ z0 → i ≠ z1 →
        ∑ j ∈ Jᶜ, (denomD n : ℝ) ^ (n - k) * (basisV n z1 z2 i j * subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ) = 0 := by
      intro i hi0 hi1; refine Finset.sum_eq_zero fun j _ => ?_
      have hiv : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp [basisV, hiv, hi1]
    have hzero_j : ∀ i j : Fin n, j ≠ z0 → j ≠ z2 →
        (denomD n : ℝ) ^ (n - k) * (basisV n z1 z2 i j * subPerm (Xstar n) (insert i I)ᶜ (insert j J)ᶜ) = 0 := by
      intro i j hj0 hj2
      have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      simp [basisV, hjv, hj2]
    rw [hsplit_i _ hzero_i, hsplit_j _ (hzero_j z0), hsplit_j _ (hzero_j z1)]
    have hv00 : basisV n z1 z2 z0 z0 = 1 := by unfold basisV; dsimp [z0, z1, z2]; simp
    have hv02 : basisV n z1 z2 z0 z2 = -1 := by unfold basisV; dsimp [z0, z1, z2]; simp
    have hv10 : basisV n z1 z2 z1 z0 = -1 := by unfold basisV; dsimp [z0, z1, z2]; simp
    have hv12 : basisV n z1 z2 z1 z2 = 1 := by unfold basisV; dsimp [z0, z1, z2]; simp
    rw [hv00, hv02, hv10, hv12]
    by_cases hI0 : z0 ∈ Iᶜ <;> by_cases hI1 : z1 ∈ Iᶜ <;> by_cases hJ0 : z0 ∈ Jᶜ <;> by_cases hJ2 : z2 ∈ Jᶜ <;>
      simp [hI0, hI1, hJ0, hJ2] <;> ring
  rw [hsum4]
  -- Match each of the 4 terms with `cHat12`!
  have hterm : ∀ (r c : ℕ) (hr : r < 3) (hc : c < 3) (w : ℤ),
      (if (⟨r, by omega⟩ : Fin n) ∈ Iᶜ ∧ (⟨c, by omega⟩ : Fin n) ∈ Jᶜ then
         (w : ℝ) * ((denomD n : ℝ) ^ (n - k) * subPerm (Xstar n) (insert ⟨r, by omega⟩ I)ᶜ (insert ⟨c, by omega⟩ J)ᶜ)
       else 0) =
      ((if hasBit mI r || hasBit mJ c then (0 : ℤ)
        else
          let mI2 := bitOr3 mI r
          let mJ2 := bitOr3 mJ c
          let r0 := mI2 % 2
          let c0 := mJ2 % 2
          let lt := ((mI2 / 2) % 2) * ((mJ2 / 2) % 2) + ((mI2 / 4) % 2) * ((mJ2 / 4) % 2) + l_rest
          w * (if r0 == 0 then (if c0 == 0 then cp00.get lt else cp01.get lt)
               else (if c0 == 0 then cp10.get lt else cp11.get lt)) : ℤ) : ℝ) := by
    intro r c hr hc w
    have hbI : hasBit mI r = decide ((⟨r, by omega⟩ : Fin n) ∈ I) := hasBit_maskOf (by omega) (by omega) I hr
    have hbJ : hasBit mJ c = decide ((⟨c, by omega⟩ : Fin n) ∈ J) := hasBit_maskOf (by omega) (by omega) J hc
    by_cases hmem : (⟨r, by omega⟩ : Fin n) ∈ Iᶜ ∧ (⟨c, by omega⟩ : Fin n) ∈ Jᶜ
    · rcases hmem with ⟨hrI, hcJ⟩
      have hrI' : (⟨r, by omega⟩ : Fin n) ∉ I := Finset.mem_compl.mp hrI
      have hcJ' : (⟨c, by omega⟩ : Fin n) ∉ J := Finset.mem_compl.mp hcJ
      have horF : (hasBit mI r || hasBit mJ c) = false := by simp [hbI, hbJ, hrI', hcJ']
      rw [if_pos ⟨hrI, hcJ⟩, horF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIc : (insert (⟨r, by omega⟩ : Fin n) I).card = k := by
        rw [Finset.card_insert_of_notMem hrI', hI]; omega
      have hJc : (insert (⟨c, by omega⟩ : Fin n) J).card = k := by
        rw [Finset.card_insert_of_notMem hcJ', hJ]; omega
      have hsub := subPerm_Xstar_eq hn hkn (insert ⟨r, by omega⟩ I) (insert ⟨c, by omega⟩ J) hIc hJc
      dsimp only at hsub
      rw [hsub, mul_div_cancel₀ _ (pow_ne_zero (n - k) hD_ne)]
      -- Show `bitOr3 mI r = maskOf 3 (insert r I)` and `lt` matches!
      have hbitOr_ins : ∀ (S : Finset (Fin n)) (a : ℕ) (ha : a < 3),
          (⟨a, by omega⟩ : Fin n) ∉ S →
          bitOr3 (maskOf 3 (by omega) S) a = maskOf 3 (by omega) (insert ⟨a, by omega⟩ S) := by
        intro S a ha haS
        have hbF : hasBit (maskOf 3 (by omega) S) a = false := by
          rw [hasBit_maskOf (by omega) (by omega) S ha, decide_eq_false haS]
        unfold bitOr3; rw [hbF, if_neg Bool.false_ne_true]
        unfold maskOf
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.mem_insert]
        interval_cases a
        · simp only [Fin.mk.injEq, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
                     false_or, true_or, ↓reduceIte, if_neg haS]; omega
        · simp only [Fin.mk.injEq, show (0 : ℕ) ≠ 1 by decide,
                     show (2 : ℕ) ≠ 1 by decide, false_or, true_or, ↓reduceIte, if_neg haS]; omega
        · simp only [Fin.mk.injEq, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
                     false_or, true_or, ↓reduceIte, if_neg haS]; omega
      have hmI2 : bitOr3 mI r = maskOf 3 (by omega) (insert ⟨r, by omega⟩ I) := hbitOr_ins I r hr hrI'
      have hmJ2 : bitOr3 mJ c = maskOf 3 (by omega) (insert ⟨c, by omega⟩ J) := hbitOr_ins J c hc hcJ'
      set I2 := insert (⟨r, by omega⟩ : Fin n) I
      set J2 := insert (⟨c, by omega⟩ : Fin n) J
      have hr0_eq : (bitOr3 mI r) % 2 = if z0 ∈ I2 then 1 else 0 := by
        rw [hmI2, maskOf_bit_form (by omega : 3 ≤ n) (by omega) I2]
        have h0 := maskBit_le_one (by omega : 3 ≤ n) I2 0
        have hb0 := maskBit_of_lt (by omega : 3 ≤ n) I2 (t := 0) (by decide)
        rw [← hb0]; omega
      have hc0_eq : (bitOr3 mJ c) % 2 = if z0 ∈ J2 then 1 else 0 := by
        rw [hmJ2, maskOf_bit_form (by omega : 3 ≤ n) (by omega) J2]
        have h0 := maskBit_le_one (by omega : 3 ≤ n) J2 0
        have hb0 := maskBit_of_lt (by omega : 3 ≤ n) J2 (t := 0) (by decide)
        rw [← hb0]; omega
      have hlt_eq :
          ((bitOr3 mI r / 2) % 2) * ((bitOr3 mJ c / 2) % 2) +
          ((bitOr3 mI r / 4) % 2) * ((bitOr3 mJ c / 4) % 2) + l_rest =
          ((I2 ∩ J2).erase z0).card := by
        have hpart : (I2 ∩ J2).erase z0 = ((I2 ∩ J2) ∩ {z1, z2}) ∪ ((I ∩ J) ∩ (Dset n 3)ᶜ) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
                     Finset.mem_singleton, Finset.mem_compl, Dset, Finset.mem_filter, Finset.mem_univ,
                     true_and, not_lt, I2, J2]
          constructor
          · rintro ⟨hx0, hxI, hxJ⟩
            by_cases hx3 : x.1 < 3
            · left
              have hx12 : x = z1 ∨ x = z2 := by
                have hxv : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
                have : x.1 = 1 ∨ x.1 = 2 := by omega
                rcases this with h | h <;> [left; right] <;> exact Fin.ext h
              exact ⟨⟨hxI, hxJ⟩, hx12⟩
            · right
              have hxr : x ≠ ⟨r, by omega⟩ := fun h => hx3 (by rw [h]; exact hr)
              have hxc : x ≠ ⟨c, by omega⟩ := fun h => hx3 (by rw [h]; exact hc)
              exact ⟨⟨hxI.resolve_left hxr, hxJ.resolve_left hxc⟩, by omega⟩
          · rintro (⟨⟨hxI, hxJ⟩, rfl | rfl⟩ | ⟨⟨hxI, hxJ⟩, hx3⟩)
            · exact ⟨h01.symm, hxI, hxJ⟩
            · exact ⟨h02.symm, hxI, hxJ⟩
            · exact ⟨fun h => by rw [h] at hx3; simp [z0] at hx3, Or.inr hxI, Or.inr hxJ⟩
        have hdisj : Disjoint ((I2 ∩ J2) ∩ {z1, z2}) ((I ∩ J) ∩ (Dset n 3)ᶜ) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have h1' := (Finset.mem_inter.mp h1).2
          have h2' := (Finset.mem_inter.mp h2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
          simp only [Finset.mem_compl, Dset, Finset.mem_filter, Finset.mem_univ, true_and] at h2'
          rcases h1' with rfl | rfl <;> exact h2' (by dsimp [z1, z2]; omega)
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        have h12_card : ((I2 ∩ J2) ∩ {z1, z2}).card =
            (if z1 ∈ I2 ∧ z1 ∈ J2 then 1 else 0) + (if z2 ∈ I2 ∧ z2 ∈ J2 then 1 else 0) := by
          have h := Finset.card_filter (fun x => x ∈ I2 ∩ J2) ({z1, z2} : Finset (Fin n))
          have hf : ({z1, z2} : Finset (Fin n)).filter (fun x => x ∈ I2 ∩ J2) = (I2 ∩ J2) ∩ {z1, z2} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [← hf, h, Finset.sum_pair h12]; simp
        rw [h12_card, hmI2, hmJ2]; dsimp only [l_rest]
        have hdiv : ∀ (S : Finset (Fin n)) (t : ℕ) (ht : t < 3),
            (maskOf 3 (by omega) S / 2 ^ t) % 2 = if (⟨t, by omega⟩ : Fin n) ∈ S then 1 else 0 := by
          intro S t ht
          have hb := hasBit_maskOf (by omega : 3 ≤ n) (by omega) S ht
          unfold hasBit at hb
          by_cases hm : (⟨t, by omega⟩ : Fin n) ∈ S <;> simp [hm] at hb ⊢ <;> omega
        have hI1 := hdiv I2 1 (by decide); have hI2 := hdiv I2 2 (by decide)
        have hJ1 := hdiv J2 1 (by decide); have hJ2 := hdiv J2 2 (by decide)
        simp only [pow_one, show (2 : ℕ) ^ 2 = 4 by decide] at hI1 hI2 hJ1 hJ2
        rw [hI1, hI2, hJ1, hJ2]
        have hmul_if : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
            (if P then (1 : ℕ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
          intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        rw [hmul_if, hmul_if]
      have hlt_10 : ((I2 ∩ J2).erase z0).card < 10 := by
        have h1 : ((I2 ∩ J2).erase z0).card ≤ I2.card :=
          (Finset.card_le_card (Finset.erase_subset _ _)).trans (Finset.card_le_card Finset.inter_subset_left)
        omega
      rw [hr0_eq, hc0_eq, hlt_eq]
      have h00_g : cp00.get ((I2 ∩ J2).erase z0).card = compPermInt n k 0 0 ((I2 ∩ J2).erase z0).card := Vec10.get_ofFn _ hlt_10
      have h01_g : cp01.get ((I2 ∩ J2).erase z0).card = compPermInt n k 0 1 ((I2 ∩ J2).erase z0).card := Vec10.get_ofFn _ hlt_10
      have h10_g : cp10.get ((I2 ∩ J2).erase z0).card = compPermInt n k 1 0 ((I2 ∩ J2).erase z0).card := Vec10.get_ofFn _ hlt_10
      have h11_g : cp11.get ((I2 ∩ J2).erase z0).card = compPermInt n k 1 1 ((I2 ∩ J2).erase z0).card := Vec10.get_ofFn _ hlt_10
      rw [h00_g, h01_g, h10_g, h11_g]
      dsimp only [z0]
      by_cases h1 : (⟨0, by omega⟩ : Fin n) ∈ I2 <;> by_cases h2 : (⟨0, by omega⟩ : Fin n) ∈ J2 <;>
        simp only [h1, h2, ↓reduceIte, beq_self_eq_true, show ((1 : ℕ) == 0) = false by decide, Bool.false_eq_true, Int.cast_mul]
    · have horT : (hasBit mI r || hasBit mJ c) = true := by
        rw [hbI, hbJ]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_contra h; push Not at h
        exact hmem ⟨Finset.mem_compl.mpr h.1, Finset.mem_compl.mpr h.2⟩
      rw [if_neg hmem, horT]; simp
  unfold cHat12
  simp only [sNat_eq, Int.cast_add]
  have h00 := hterm 0 0 (by decide) (by decide) 1
  have h12' := hterm 1 2 (by decide) (by decide) 1
  have h10 := hterm 1 0 (by decide) (by decide) (-1)
  have h02' := hterm 0 2 (by decide) (by decide) (-1)
  conv_lhs at h00 => simp only [Int.cast_one, one_mul]
  conv_lhs at h12' => simp only [Int.cast_one, one_mul]
  conv_lhs at h10 => simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  conv_lhs at h02' => simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  rw [← h00, ← h12', ← h10, ← h02']

/-- Projected `H`-matrix `Hmat n k V I J = ∑ K ∈ Ph, Cmat n V I K * gramG n K J`. -/
noncomputable def Hmat (n k : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)) : ℝ :=
  ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1), Cmat n V I K * gramG n K J

private lemma Hmat_perm_conj {n k : ℕ} (hn : 0 < n) (π : Perm (Fin n)) (hπ0 : π ⟨0, hn⟩ = ⟨0, hn⟩)
    (V : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)) :
    Hmat n k (fun i j => V (π i) (π j)) I J = Hmat n k V (I.image π) (J.image π) := by
  unfold Hmat
  have hX : ∀ i j : Fin n, Xstar n (π i) (π j) = Xstar n i j := fun i j => by
    have hz : ∀ x : Fin n, (π x).val = 0 ↔ x.val = 0 := fun x => by
      constructor
      · intro h; exact congrArg Fin.val (π.injective ((Fin.ext h).trans hπ0.symm))
      · intro h; rw [show x = ⟨0, hn⟩ from Fin.ext h, hπ0]
    unfold Xstar; simp [hz, π.injective.eq_iff]
  have hCp : ∀ A B : Finset (Fin n),
      Cmat n (fun i j => V (π i) (π j)) A B = Cmat n V (A.image π) (B.image π) := fun A B => by
    unfold Cmat; congr 1
    have him_compl : ∀ S : Finset (Fin n), (S.image π)ᶜ = Sᶜ.image π := fun S => by
      ext x; simp only [Finset.mem_compl, Finset.mem_image]
      exact ⟨fun hx => ⟨π.symm x, fun h => hx ⟨π.symm x, h, π.apply_symm_apply x⟩, π.apply_symm_apply x⟩,
             fun ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ => ha ((π.injective (hax.trans hbx.symm)) ▸ hb)⟩
    rw [him_compl A, him_compl B, Finset.sum_image (fun _ _ _ _ h => π.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => π.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : subPerm (fun a b => Xstar n (π a) (π b)) (insert i A)ᶜ (insert j B)ᶜ =
        subPerm (Xstar n) (insert i A)ᶜ (insert j B)ᶜ := by congr 1; ext a b; exact hX a b
    rw [← h1, subPerm_perm_conj, ← him_compl (insert i A), ← him_compl (insert j B),
        Finset.image_insert, Finset.image_insert]
  refine Finset.sum_bij (fun K _ => K.image π)
    (fun K hK => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective K π.injective).trans (Finset.mem_powersetCard.mp hK).2⟩)
    (fun K₁ _ K₂ _ hEq => by
      ext x; have := congrArg (fun T => π x ∈ T) hEq
      simp only [Finset.mem_image, π.injective.eq_iff, exists_eq_right] at this; exact iff_of_eq this)
    (fun T hT => ⟨T.image π.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective T π.symm.injective).trans (Finset.mem_powersetCard.mp hT).2⟩, by
      ext y; simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ⟨b, hb, hba⟩, hy⟩ => by rw [← hba, π.apply_symm_apply] at hy; rwa [← hy],
             fun hy => ⟨π.symm y, ⟨y, hy, rfl⟩, π.apply_symm_apply y⟩⟩⟩)
    (fun K _ => by rw [hCp, gramG_perm_conj])

private lemma LkForm_eq_sum_Hmat (n k : ℕ) (V U : Matrix (Fin n) (Fin n) ℝ) :
    LkForm n k V U = ((k : ℝ) ^ 2)⁻¹ *
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          Hmat n k V I J * Hmat n k Uᵀ J I := by
  unfold LkForm Hmat; apply congrArg (((k : ℝ) ^ 2)⁻¹ * ·)
  let Ph := (Finset.univ : Finset (Fin n)).powersetCard (k - 1)
  have hCt : ∀ A B, Cmat n Uᵀ A B = Cmat n U B A := fun A B => by
    unfold Cmat; apply congrArg ((alpha n)⁻¹ * ·); rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [Matrix.transpose_apply, ← subPerm_transpose, Xstar_transpose]
  have h1 : ∀ I ∈ Ph,
      ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph, Cmat n V I J₁ * Cmat n U I₂ J₂ * gramG n I I₂ * gramG n J₁ J₂ =
      ∑ J₂ ∈ Ph, (∑ J₁ ∈ Ph, Cmat n V I J₁ * gramG n J₁ J₂) * (∑ I₂ ∈ Ph, Cmat n Uᵀ J₂ I₂ * gramG n I₂ I) := by
    intro I _
    have hsw : (∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph,
          Cmat n V I J₁ * Cmat n U I₂ J₂ * gramG n I I₂ * gramG n J₁ J₂) =
        ∑ J₂ ∈ Ph, ∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph,
          (Cmat n V I J₁ * gramG n J₁ J₂) * (Cmat n Uᵀ J₂ I₂ * gramG n I₂ I) := by
      have ha : (∑ J₁ ∈ Ph, ∑ I₂ ∈ Ph, ∑ J₂ ∈ Ph,
            Cmat n V I J₁ * Cmat n U I₂ J₂ * gramG n I I₂ * gramG n J₁ J₂) =
          ∑ J₁ ∈ Ph, ∑ J₂ ∈ Ph, ∑ I₂ ∈ Ph,
            (Cmat n V I J₁ * gramG n J₁ J₂) * (Cmat n Uᵀ J₂ I₂ * gramG n I₂ I) := by
        refine Finset.sum_congr rfl fun J₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J₂ _ => Finset.sum_congr rfl fun I₂ _ => by
          rw [hCt, gramG_symm I I₂]; ring
      rw [ha, Finset.sum_comm]
    rw [hsw]
    refine Finset.sum_congr rfl fun J₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J₁ _ => by rw [Finset.mul_sum]
  exact Finset.sum_congr rfl h1

/-- Fast O(1)-lookup `Vec8 (Vec8 (Vec8 ℤ))` table for `H12(mI, mJ, l)` (for `n ≤ 12, 3 ≤ k ≤ 8`). -/
def buildH12 (n k : ℕ) : Vec8 (Vec8 (Vec8 ℤ)) :=
  let h := k - 1
  let N3 := n - 3
  seqVec8 sInt (Vec8.ofFn fun ov => hatGInt n h ov) fun hatGTab =>
  seqVec10 sInt (Vec10.ofFn fun lt => compPermInt n k 0 0 lt) fun cp00 =>
  seqVec10 sInt (Vec10.ofFn fun lt => compPermInt n k 0 1 lt) fun cp01 =>
  seqVec10 sInt (Vec10.ofFn fun lt => compPermInt n k 1 0 lt) fun cp10 =>
  seqVec10 sInt (Vec10.ofFn fun lt => compPermInt n k 1 1 lt) fun cp11 =>
  seqVec10 (seqVec10 sNat) (Vec10.ofFn fun a => Vec10.ofFn fun b => combFast a b) fun cTab =>
  Vec8.ofFn fun mI =>
    Vec8.ofFn fun mJ =>
      Vec8.ofFn fun l =>
        let pI := pop5 mI; let pJ := pop5 mJ
        if pI ≤ h && pJ ≤ h then
          let u := h - pI; let v := h - pJ
          if u ≤ N3 && v ≤ N3 && l ≤ u && l ≤ v && u + v ≤ N3 + l then
            let c1 := l; let c2 := u - l; let c3 := v - l; let c4 := N3 + l - u - v
            sumIccZ 0 7 fun mK =>
              let pK := pop5 mK
              if pK ≤ h && h - pK ≤ N3 then
                let rk := h - pK
                let ovD := pop5 (bitAnd5 mK mJ)
                sumIccZ 0 (min c1 rk) fun a1 =>
                  sumIccZ 0 (min c2 (rk - a1)) fun a2 =>
                    sInt (cHat12 cp00 cp01 cp10 cp11 mI mK (a1 + a2)) fun cv =>
                    if cv == 0 then 0
                    else
                      let b12 : ℤ := (((cTab.get c1).get a1 * (cTab.get c2).get a2 : ℕ) : ℤ)
                      let rem := rk - a1 - a2
                      let lo3 := if rem ≤ c4 then 0 else rem - c4
                      let hi3 := min c3 rem
                      b12 * cv * sumIccZ lo3 hi3 fun a3 =>
                        ((((cTab.get c3).get a3 * (cTab.get c4).get (rem - a3) : ℕ) : ℤ)) *
                          hatGTab.get (ovD + a1 + a3)
              else 0
          else 0
        else 0

private lemma powersetCard_split4 {α : Type} [DecidableEq α] {C1 C2 C3 C4 : Finset α}
    (hd1 : Disjoint C1 (C2 ∪ (C3 ∪ C4))) (hd2 : Disjoint C2 (C3 ∪ C4)) (hd3 : Disjoint C3 C4)
    (rk : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ KR ∈ (C1 ∪ (C2 ∪ (C3 ∪ C4))).powersetCard rk,
      F (KR ∩ C1).card ((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ C2).card (((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ (C3 ∪ C4)) ∩ C3).card =
    ∑ a1 ∈ Finset.Icc 0 (min C1.card rk),
      ∑ a2 ∈ Finset.Icc 0 (min C2.card (rk - a1)),
        ∑ a3 ∈ Finset.Icc (if rk - a1 - a2 ≤ C4.card then 0 else rk - a1 - a2 - C4.card) (min C3.card (rk - a1 - a2)),
          ((C1.card.choose a1 * C2.card.choose a2 * C3.card.choose a3 * C4.card.choose (rk - a1 - a2 - a3) : ℕ) : ℝ) *
            F a1 a2 a3 := by
  rw [sum_powersetCard_split hd1 rk (fun K1 K234 =>
        F K1.card (K234 ∩ C2).card ((K234 ∩ (C3 ∪ C4)) ∩ C3).card)]
  have hsplit : ∀ a1 ∈ Finset.Icc 0 rk,
      ∑ K1 ∈ C1.powersetCard a1, ∑ K234 ∈ (C2 ∪ (C3 ∪ C4)).powersetCard (rk - a1),
        F K1.card (K234 ∩ C2).card ((K234 ∩ (C3 ∪ C4)) ∩ C3).card =
      ∑ a2 ∈ Finset.Icc 0 (rk - a1), ∑ a3 ∈ Finset.Icc 0 (rk - a1 - a2),
        ((C1.card.choose a1 * C2.card.choose a2 * C3.card.choose a3 * C4.card.choose (rk - a1 - a2 - a3) : ℕ) : ℝ) *
          F a1 a2 a3 := by
    intro a1 _
    have h1 : ∀ K1 ∈ C1.powersetCard a1,
        ∑ K234 ∈ (C2 ∪ (C3 ∪ C4)).powersetCard (rk - a1),
          F K1.card (K234 ∩ C2).card ((K234 ∩ (C3 ∪ C4)) ∩ C3).card =
        ∑ a2 ∈ Finset.Icc 0 (rk - a1), ∑ a3 ∈ Finset.Icc 0 (rk - a1 - a2),
          ((C2.card.choose a2 * C3.card.choose a3 * C4.card.choose (rk - a1 - a2 - a3) : ℕ) : ℝ) *
            F a1 a2 a3 := by
      intro K1 hK1
      rw [(Finset.mem_powersetCard.mp hK1).2,
          sum_powersetCard_split hd2 (rk - a1) (fun K2 K34 => F a1 K2.card (K34 ∩ C3).card)]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      have h2 : ∀ K2 ∈ C2.powersetCard a2,
          ∑ K34 ∈ (C3 ∪ C4).powersetCard (rk - a1 - a2), F a1 K2.card (K34 ∩ C3).card =
          ∑ a3 ∈ Finset.Icc 0 (rk - a1 - a2),
            ((C3.card.choose a3 * C4.card.choose (rk - a1 - a2 - a3) : ℕ) : ℝ) * F a1 a2 a3 := by
        intro K2 hK2
        rw [(Finset.mem_powersetCard.mp hK2).2,
            sum_powersetCard_split hd3 (rk - a1 - a2) (fun A _ => F a1 a2 A.card)]
        refine Finset.sum_congr rfl fun a3 _ => ?_
        have h3 : ∀ K3 ∈ C3.powersetCard a3,
            ∑ _K4 ∈ C4.powersetCard (rk - a1 - a2 - a3), F a1 a2 K3.card =
            (C4.card.choose (rk - a1 - a2 - a3) : ℝ) * F a1 a2 a3 := fun K3 hK3 => by
          rw [(Finset.mem_powersetCard.mp hK3).2, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        push_cast; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a3 _ => by push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a3 _ => by push_cast; ring
  rw [Finset.sum_congr rfl hsplit]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right C1.card rk))]
  · refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right C2.card (rk - a1)))]
    · refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le _) (min_le_right C3.card (rk - a1 - a2)))]
      intro a3 ha3 hnot
      simp only [Finset.mem_Icc] at ha3 hnot
      have h0 : C3.card.choose a3 = 0 ∨ C4.card.choose (rk - a1 - a2 - a3) = 0 := by
        by_cases h3 : C3.card < a3
        · exact Or.inl (Nat.choose_eq_zero_of_lt h3)
        · right; apply Nat.choose_eq_zero_of_lt; split_ifs at hnot <;> omega
      rcases h0 with h0 | h0 <;> simp [h0]
    · intro a2 ha2 hnot; refine Finset.sum_eq_zero fun a3 _ => ?_
      simp only [Finset.mem_Icc] at ha2 hnot
      rw [Nat.choose_eq_zero_of_lt (show C2.card < a2 by omega)]; simp
  · intro a1 ha1 hnot; refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun a3 _ => ?_
    simp only [Finset.mem_Icc] at ha1 hnot
    rw [Nat.choose_eq_zero_of_lt (show C1.card < a1 by omega)]; simp

private lemma sub_le_of_le_ite {r c4 a3 : ℕ} (h : (if r ≤ c4 then 0 else r - c4) ≤ a3) : r - a3 ≤ c4 := by
  split_ifs at h <;> omega

private lemma pop5_bits {b0 b1 b2 b3 b4 : ℕ} (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) :
    pop5 (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) = b0 + b1 + b2 + b3 + b4 := by
  unfold pop5
  have q0 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) % 2 = b0 := by omega
  have q1 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) / 2 % 2 = b1 := by omega
  have q2 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) / 4 % 2 = b2 := by omega
  have q3 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) / 8 % 2 = b3 := by omega
  have q4 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) / 16 % 2 = b4 := by omega
  rw [q0, q1, q2, q3, q4]

private lemma pop5_bitAnd5_le (m1 m2 : ℕ) : pop5 (bitAnd5 m1 m2) ≤ pop5 m1 := by
  unfold bitAnd5
  simp only [Bool.and_eq_true, beq_iff_eq]
  set b0 := if m1 % 2 = 1 ∧ m2 % 2 = 1 then 1 else 0
  set b1 := if m1 / 2 % 2 = 1 ∧ m2 / 2 % 2 = 1 then 1 else 0
  set b2 := if m1 / 4 % 2 = 1 ∧ m2 / 4 % 2 = 1 then 1 else 0
  set b3 := if m1 / 8 % 2 = 1 ∧ m2 / 8 % 2 = 1 then 1 else 0
  set b4 := if m1 / 16 % 2 = 1 ∧ m2 / 16 % 2 = 1 then 1 else 0
  have h0 : b0 ≤ m1 % 2 := by dsimp [b0]; split_ifs <;> omega
  have h1 : b1 ≤ m1 / 2 % 2 := by dsimp [b1]; split_ifs <;> omega
  have h2 : b2 ≤ m1 / 4 % 2 := by dsimp [b2]; split_ifs <;> omega
  have h3 : b3 ≤ m1 / 8 % 2 := by dsimp [b3]; split_ifs <;> omega
  have h4 : b4 ≤ m1 / 16 % 2 := by dsimp [b4]; split_ifs <;> omega
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have hsum : (if m1 % 2 = 1 ∧ m2 % 2 = 1 then 1 else 0) +
      (if m1 / 2 % 2 = 1 ∧ m2 / 2 % 2 = 1 then 2 else 0) +
      (if m1 / 4 % 2 = 1 ∧ m2 / 4 % 2 = 1 then 4 else 0) +
      (if m1 / 8 % 2 = 1 ∧ m2 / 8 % 2 = 1 then 8 else 0) +
      (if m1 / 16 % 2 = 1 ∧ m2 / 16 % 2 = 1 then 16 else 0) =
      b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 := by
    dsimp only [b0, b1, b2, b3, b4]
    have c1 : (if m1 / 2 % 2 = 1 ∧ m2 / 2 % 2 = 1 then 2 else 0) = 2 * if m1 / 2 % 2 = 1 ∧ m2 / 2 % 2 = 1 then 1 else 0 := by split_ifs <;> rfl
    have c2 : (if m1 / 4 % 2 = 1 ∧ m2 / 4 % 2 = 1 then 4 else 0) = 4 * if m1 / 4 % 2 = 1 ∧ m2 / 4 % 2 = 1 then 1 else 0 := by split_ifs <;> rfl
    have c3 : (if m1 / 8 % 2 = 1 ∧ m2 / 8 % 2 = 1 then 8 else 0) = 8 * if m1 / 8 % 2 = 1 ∧ m2 / 8 % 2 = 1 then 1 else 0 := by split_ifs <;> rfl
    have c4 : (if m1 / 16 % 2 = 1 ∧ m2 / 16 % 2 = 1 then 16 else 0) = 16 * if m1 / 16 % 2 = 1 ∧ m2 / 16 % 2 = 1 then 1 else 0 := by split_ifs <;> rfl
    rw [c1, c2, c3, c4]
  rw [hsum, pop5_bits hb0 hb1 hb2 hb3 hb4]
  unfold pop5
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4

private lemma sum_powersetCard_Dset_split {n dp h : ℕ} (hdpn : dp ≤ n) (hdp5 : dp ≤ 5)
    (F : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h, F (S ∩ Dset n dp) (S ∩ (Dset n dp)ᶜ) =
    ∑ M ∈ Finset.Icc 0 (2 ^ dp - 1),
      if pop5 M ≤ h ∧ h - pop5 M ≤ n - dp then
        ∑ SR ∈ (Dset n dp)ᶜ.powersetCard (h - pop5 M), F (setOfMask dp M) SR
      else 0 := by
  have huniv : (Finset.univ : Finset (Fin n)) = Dset n dp ∪ (Dset n dp)ᶜ := (Finset.union_compl _).symm
  have hRc : (Dset n dp)ᶜ.card = n - dp := card_Dset_compl hdpn
  rw [huniv, sum_powersetCard_split disjoint_compl_right h]
  have hpart : (Dset n dp).powerset.filter (fun S0 => S0.card ≤ h) =
      (Finset.Icc 0 h).biUnion (fun a => (Dset n dp).powersetCard a) := by
    ext S0; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun ⟨hsub, hc⟩ => ⟨S0.card, ⟨Nat.zero_le _, hc⟩, hsub, rfl⟩, fun ⟨_, ⟨_, ha⟩, hsub, hc⟩ => ⟨hsub, hc ▸ ha⟩⟩
  have ha_eq : ∑ a ∈ Finset.Icc 0 h, ∑ S0 ∈ (Dset n dp).powersetCard a, ∑ SR ∈ (Dset n dp)ᶜ.powersetCard (h - a), F S0 SR =
      ∑ a ∈ Finset.Icc 0 h, ∑ S0 ∈ (Dset n dp).powersetCard a, ∑ SR ∈ (Dset n dp)ᶜ.powersetCard (h - S0.card), F S0 SR :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun S0 hS0 => by rw [(Finset.mem_powersetCard.mp hS0).2]
  have h1 : ∑ a ∈ Finset.Icc 0 h, ∑ S0 ∈ (Dset n dp).powersetCard a, ∑ SR ∈ (Dset n dp)ᶜ.powersetCard (h - a), F S0 SR =
      ∑ S0 ∈ (Dset n dp).powerset, if S0.card ≤ h ∧ h - S0.card ≤ n - dp then ∑ SR ∈ (Dset n dp)ᶜ.powersetCard (h - S0.card), F S0 SR else 0 := by
    rw [ha_eq, ← Finset.sum_biUnion (fun a₁ _ a₂ _ hne => by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)),
      ← hpart, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S0 _ => ?_
    by_cases hc : S0.card ≤ h
    · by_cases hN : h - S0.card ≤ n - dp
      · simp [hc, hN]
      · simp only [hc, hN, and_false, ↓reduceIte]
        rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]
    · simp [hc]
  rw [h1, sum_powerset_Dset hdpn hdp5]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMlt : M < 2 ^ dp := by
    have := (Finset.mem_Icc.mp hM).2; have : 1 ≤ 2 ^ dp := Nat.one_le_pow dp 2 (by decide); omega
  rw [pop5_setOfMask hdpn hdp5 hMlt]

private lemma hov_lt_eight {mK mJ h a1 a2 a3 : ℕ} (hh : h < 8) (hpK : pop5 mK ≤ h)
    (ha3 : a3 ≤ h - pop5 mK - a1 - a2) (ha2 : a2 ≤ h - pop5 mK - a1) (ha1 : a1 ≤ h - pop5 mK) :
    pop5 (bitAnd5 mK mJ) + a1 + a3 < 8 := by
  have := pop5_bitAnd5_le mK mJ; omega

private lemma buildH12_sound {n k : ℕ} (hn4 : 4 ≤ n) (hn12 : n ≤ 12) (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hkn : k ≤ n)
    {I J : Finset (Fin n)} (hI : I.card = k - 1) (hJ : J.card = k - 1) :
    let mI := maskOf 3 (by omega) I
    let mJ := maskOf 3 (by omega) J
    let l := ((I ∩ J) ∩ (Dset n 3)ᶜ).card
    alpha n * (denomD n : ℝ) ^ (n - k) * (n : ℝ) ^ (k - 1) *
      Hmat n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I J =
    ((((buildH12 n k).get mI).get mJ).get l : ℝ) := by
  intro mI mJ l
  set h := k - 1
  set D3 := Dset n 3
  set R3 := D3ᶜ
  set N3 := n - 3
  have hD3c : D3.card = 3 := card_Dset (by omega)
  have hR3c : R3.card = N3 := card_Dset_compl (by omega)
  have hmI_lt : mI < 8 := maskOf_lt (by omega) (by omega) I
  have hmJ_lt : mJ < 8 := maskOf_lt (by omega) (by omega) J
  have hl_lt : l < 8 := by
    have : l ≤ I.card := (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_le_card Finset.inter_subset_left)
    omega
  set I0 := I ∩ D3; set J0 := J ∩ D3
  set IR := I ∩ R3; set JR := J ∩ R3
  have hpI : pop5 mI = I0.card := pop5_maskOf (by omega) (by omega) I
  have hpJ : pop5 mJ = J0.card := pop5_maskOf (by omega) (by omega) J
  have hIRc : IR.card = h - pop5 mI := by
    have hsp : I = I0 ∪ IR := by ext x; simp only [I0, IR, R3, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; by_cases hD : x ∈ D3 <;> simp [hD]
    have hd : Disjoint I0 IR := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hc : I0.card + IR.card = h := by rw [← Finset.card_union_of_disjoint hd, ← hsp, hI]
    omega
  have hJRc : JR.card = h - pop5 mJ := by
    have hsp : J = J0 ∪ JR := by ext x; simp only [J0, JR, R3, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; by_cases hD : x ∈ D3 <;> simp [hD]
    have hd : Disjoint J0 JR := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hc : J0.card + JR.card = h := by rw [← Finset.card_union_of_disjoint hd, ← hsp, hJ]
    omega
  set u := h - pop5 mI; set v := h - pop5 mJ
  set C1 := IR ∩ JR
  set C2 := IR \ JR
  set C3 := JR \ IR
  set C4 := R3 \ (IR ∪ JR)
  have hC1c : C1.card = l := by
    dsimp [C1, IR, JR, l, R3, D3]; congr 1; ext x; simp
  have hC2c : C2.card = u - l := by
    have h1 : C1 ∪ C2 = IR := by ext x; simp only [C1, C2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases hJ : x ∈ JR <;> simp [hJ]
    have hd : Disjoint C1 C2 := Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
    have hc : C1.card + C2.card = IR.card := by rw [← Finset.card_union_of_disjoint hd, h1]
    omega
  have hC3c : C3.card = v - l := by
    have h1 : C1 ∪ C3 = JR := by ext x; simp only [C1, C3, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases hI : x ∈ IR <;> simp [hI]
    have hd : Disjoint C1 C3 := Finset.disjoint_sdiff.mono_left Finset.inter_subset_left
    have hc : C1.card + C3.card = JR.card := by rw [← Finset.card_union_of_disjoint hd, h1]
    omega
  have hlu : l ≤ u := by rw [← hC1c, ← hIRc]; exact Finset.card_le_card Finset.inter_subset_left
  have hlv : l ≤ v := by rw [← hC1c, ← hJRc]; exact Finset.card_le_card Finset.inter_subset_right
  have hUsub : IR ∪ JR ⊆ R3 := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hUcard : (IR ∪ JR).card = u + v - l := by
    have := Finset.card_union_add_card_inter IR JR; rw [hIRc, hJRc, hC1c] at this; omega
  have hC4c : C4.card = N3 + l - u - v := by
    have hle : (IR ∪ JR).card ≤ R3.card := Finset.card_le_card hUsub
    rw [Finset.card_sdiff_of_subset hUsub, hR3c, hUcard]; omega
  have hbounds : pop5 mI ≤ h ∧ pop5 mJ ≤ h ∧ u ≤ N3 ∧ v ≤ N3 ∧ l ≤ u ∧ l ≤ v ∧ u + v ≤ N3 + l := by
    have huN : u ≤ N3 := by rw [← hIRc, ← hR3c]; exact Finset.card_le_card Finset.inter_subset_right
    have hvN : v ≤ N3 := by rw [← hJRc, ← hR3c]; exact Finset.card_le_card Finset.inter_subset_right
    have hUN : (IR ∪ JR).card ≤ N3 := by rw [← hR3c]; exact Finset.card_le_card hUsub
    have hpI_le : pop5 mI ≤ h := by rw [hpI, ← hI]; exact Finset.card_le_card Finset.inter_subset_left
    have hpJ_le : pop5 mJ ≤ h := by rw [hpJ, ← hJ]; exact Finset.card_le_card Finset.inter_subset_left
    omega
  have hh8 : h < 8 := by omega
  have h10 : l < 10 ∧ u - l < 10 ∧ v - l < 10 ∧ N3 + l - u - v < 10 := by omega
  -- Rewrite LHS `Hmat` using `cHat12_eq` and `hatGInt_eq` (before unfolding `buildH12` to keep `whnf` tiny!):
  unfold Hmat
  rw [Finset.mul_sum]
  have hterm_eq : ∀ K ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
      alpha n * (denomD n : ℝ) ^ (n - k) * (n : ℝ) ^ h * (Cmat n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I K * gramG n K J) =
      (cHat12 (Vec10.ofFn fun lt => compPermInt n k 0 0 lt) (Vec10.ofFn fun lt => compPermInt n k 0 1 lt)
        (Vec10.ofFn fun lt => compPermInt n k 1 0 lt) (Vec10.ofFn fun lt => compPermInt n k 1 1 lt)
        mI (maskOf 3 (by omega) K) ((I ∩ K) ∩ R3).card : ℝ) *
      (hatGInt n h (K ∩ J).card : ℝ) := by
    intro K hK
    have hKc : K.card = h := (Finset.mem_powersetCard.mp hK).2
    have hC := cHat12_eq hn4 hk3 hk8 hkn hI hKc
    dsimp only at hC
    have hG := hatGInt_eq (by omega) hKc hJ
    have hnpow : (n : ℝ) ^ h ≠ 0 := pow_ne_zero h (by exact_mod_cast (show n ≠ 0 by omega))
    calc alpha n * (denomD n : ℝ) ^ (n - k) * (n : ℝ) ^ h * (Cmat n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I K * gramG n K J)
        = (alpha n * (denomD n : ℝ) ^ (n - k) * Cmat n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I K) * ((n : ℝ) ^ h * gramG n K J) := by ring
      _ = _ := by rw [hC, hG, mul_div_cancel₀ _ hnpow]
  rw [Finset.sum_congr rfl hterm_eq]
  -- Split `univ = D3 ∪ R3`, and `R3 = C1 ∪ (C2 ∪ (C3 ∪ C4))` via `sum_powersetCard_split`!
  have hR3_sp : R3 = C1 ∪ (C2 ∪ (C3 ∪ C4)) := by
    ext x; simp only [C1, C2, C3, C4, IR, JR, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hI : x ∈ I <;> by_cases hJ : x ∈ J <;> by_cases hR : x ∈ R3 <;> simp [hI, hJ, hR]
  have hd1234 : Disjoint C1 (C2 ∪ (C3 ∪ C4)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [C1, C2, C3, C4, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1 h2
    rcases h2 with h2 | h2 | h2
    · exact h2.2 h1.2
    · exact h2.2 h1.1
    · exact h2.2 (Or.inl h1.1)
  have hd234 : Disjoint C2 (C3 ∪ C4) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [C2, C3, C4, Finset.mem_union, Finset.mem_sdiff] at h1 h2
    rcases h2 with h2 | h2
    · exact h2.2 h1.1
    · exact h2.2 (Or.inl h1.1)
  have hd34 : Disjoint C3 C4 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [C3, C4, Finset.mem_union, Finset.mem_sdiff] at h1 h2
    exact h2.2 (Or.inr h1.1)
  let cp00 := Vec10.ofFn fun lt => compPermInt n k 0 0 lt
  let cp01 := Vec10.ofFn fun lt => compPermInt n k 0 1 lt
  let cp10 := Vec10.ofFn fun lt => compPermInt n k 1 0 lt
  let cp11 := Vec10.ofFn fun lt => compPermInt n k 1 1 lt
  have hK_dep : ∀ K : Finset (Fin n),
      (cHat12 cp00 cp01 cp10 cp11 mI (maskOf 3 (by omega) K) ((I ∩ K) ∩ R3).card : ℝ) * (hatGInt n h (K ∩ J).card : ℝ) =
      (cHat12 cp00 cp01 cp10 cp11 mI (maskOf 3 (by omega) (K ∩ D3)) ((K ∩ R3) ∩ IR).card : ℝ) *
      (hatGInt n h ((K ∩ D3 ∩ J0).card + ((K ∩ R3) ∩ JR).card) : ℝ) := by
    intro K
    have hmK : maskOf 3 (by omega) K = maskOf 3 (by omega) (K ∩ D3) := by
      unfold maskOf; refine Finset.sum_congr rfl fun t _ => ?_
      have hmem : (⟨t.1, Nat.lt_of_lt_of_le t.2 (by omega)⟩ : Fin n) ∈ D3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      simp [hmem]
    have hIK : (I ∩ K) ∩ R3 = (K ∩ R3) ∩ IR := by
      ext x; simp only [IR, Finset.mem_inter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h2, h3⟩, ⟨h1, _⟩⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hKJ : (K ∩ J).card = (K ∩ D3 ∩ J0).card + ((K ∩ R3) ∩ JR).card := by
      have hsp : K ∩ J = (K ∩ D3 ∩ J0) ∪ ((K ∩ R3) ∩ JR) := by
        ext x; simp only [J0, JR, R3, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        by_cases hD : x ∈ D3 <;> simp [hD]
      have hd : Disjoint (K ∩ D3 ∩ J0) ((K ∩ R3) ∩ JR) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_inter, J0, JR, R3, Finset.mem_compl] at h1 h2; exact h2.1.2 h1.1.2
      rw [hsp, Finset.card_union_of_disjoint hd]
    rw [hmK, hIK, hKJ]
  rw [Finset.sum_congr rfl (fun K _ => hK_dep K),
      sum_powersetCard_Dset_split (by omega : 3 ≤ n) (by omega) (fun K0 KR =>
        (cHat12 cp00 cp01 cp10 cp11 mI (maskOf 3 (by omega) K0) (KR ∩ IR).card : ℝ) *
        (hatGInt n h ((K0 ∩ J0).card + (KR ∩ JR).card) : ℝ))]
  -- Now unfold RHS `buildH12` and evaluate `Vec8.get_ofFn` and guard conditions!
  unfold buildH12
  simp only [seqVec8_eq _ sInt_eq, seqVec10_eq _ sInt_eq, seqVec10_eq _ (seqVec10_eq _ sNat_eq)]
  rw [Vec8.get_ofFn _ hmI_lt, Vec8.get_ofFn _ hmJ_lt, Vec8.get_ofFn _ hl_lt]
  rw [if_pos (by simp; omega), if_pos (by simp; omega), sumIccZ_eq]
  refine Finset.sum_congr rfl fun mK hmK => ?_
  have hmK_lt : mK < 8 := by have := (Finset.mem_Icc.mp hmK).2; omega
  have hmaskK : maskOf 3 (by omega) (setOfMask (n := n) 3 mK) = mK := maskOf_setOfMask (by omega) (by omega) hmK_lt
  rw [hmaskK]
  by_cases hcond : pop5 mK ≤ h ∧ h - pop5 mK ≤ N3
  · rw [if_pos hcond, if_pos (by simp; omega)]
    set rk := h - pop5 mK
    have hovD : (setOfMask (n := n) 3 mK ∩ J0).card = pop5 (bitAnd5 mK mJ) := by
      have hsubK : setOfMask (n := n) 3 mK ⊆ D3 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      have h1 : setOfMask (n := n) 3 mK ∩ J0 = (setOfMask (n := n) 3 mK ∩ J) ∩ D3 := by
        ext x; simp only [J0, Finset.mem_inter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [h1, ← pop5_maskOf (by omega) (by omega), ← bitAnd5_maskOf (by omega) (by omega), hmaskK]
    rw [hovD]
    -- Split `R3 = C1 ∪ (C2 ∪ (C3 ∪ C4))` via 3 applications of `sum_powersetCard_split`!
    have hKR_sum : ∀ KR ∈ R3.powersetCard rk,
        (cHat12 cp00 cp01 cp10 cp11 mI mK (KR ∩ IR).card : ℝ) *
        (hatGInt n h (pop5 (bitAnd5 mK mJ) + (KR ∩ JR).card) : ℝ) =
        (cHat12 cp00 cp01 cp10 cp11 mI mK ((KR ∩ C1).card + ((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ C2).card) : ℝ) *
        (hatGInt n h (pop5 (bitAnd5 mK mJ) + (KR ∩ C1).card + (((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ (C3 ∪ C4)) ∩ C3).card) : ℝ) := by
      intro KR hKR
      have hKRsub : KR ⊆ R3 := (Finset.mem_powersetCard.mp hKR).1
      have hIeq : (KR ∩ IR).card = (KR ∩ C1).card + ((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ C2).card := by
        have hsp : KR ∩ IR = (KR ∩ C1) ∪ ((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ C2) := by
          ext x; simp only [C1, C2, C3, C4, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          by_cases hJ : x ∈ JR <;> simp [hJ]
          exact fun h _ => Or.inl h
        have hd : Disjoint (KR ∩ C1) ((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ C2) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right)
        rw [hsp, Finset.card_union_of_disjoint hd]
      have hJeq : (KR ∩ JR).card = (KR ∩ C1).card + (((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ (C3 ∪ C4)) ∩ C3).card := by
        have hsp : KR ∩ JR = (KR ∩ C1) ∪ (((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ (C3 ∪ C4)) ∩ C3) := by
          ext x; simp only [C1, C2, C3, C4, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          by_cases hI : x ∈ IR <;> simp [hI]
          exact fun h _ => Or.inl h
        have hd : Disjoint (KR ∩ C1) (((KR ∩ (C2 ∪ (C3 ∪ C4))) ∩ (C3 ∪ C4)) ∩ C3) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (Finset.disjoint_sdiff.mono_left Finset.inter_subset_left)
        rw [hsp, Finset.card_union_of_disjoint hd]
      rw [hIeq, hJeq, add_assoc]
    rw [Finset.sum_congr rfl hKR_sum, hR3_sp,
        powersetCard_split4 hd1234 hd234 hd34 rk (fun a1 a2 a3 =>
          (cHat12 cp00 cp01 cp10 cp11 mI mK (a1 + a2) : ℝ) *
          (hatGInt n h (pop5 (bitAnd5 mK mJ) + a1 + a3) : ℝ)),
        hC1c, hC2c, hC3c, hC4c, sumIccZ_eq]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    rw [sumIccZ_eq]
    refine Finset.sum_congr rfl fun a2 ha2 => ?_
    have ha1_le : a1 ≤ l := (Finset.mem_Icc.mp ha1).2.trans (min_le_left _ _)
    have ha1_rk : a1 ≤ rk := (Finset.mem_Icc.mp ha1).2.trans (min_le_right _ _)
    have ha2_le : a2 ≤ u - l := (Finset.mem_Icc.mp ha2).2.trans (min_le_left _ _)
    have ha2_rk : a2 ≤ rk - a1 := (Finset.mem_Icc.mp ha2).2.trans (min_le_right _ _)
    dsimp only [cp00, cp01, cp10, cp11]
    rw [sInt_eq]
    by_cases hcv : cHat12 (Vec10.ofFn fun lt => compPermInt n k 0 0 lt)
        (Vec10.ofFn fun lt => compPermInt n k 0 1 lt)
        (Vec10.ofFn fun lt => compPermInt n k 1 0 lt)
        (Vec10.ofFn fun lt => compPermInt n k 1 1 lt) mI mK (a1 + a2) = 0
    · simp only [hcv, beq_self_eq_true, ↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    · have hbeq : (cHat12 (Vec10.ofFn fun lt => compPermInt n k 0 0 lt)
          (Vec10.ofFn fun lt => compPermInt n k 0 1 lt)
          (Vec10.ofFn fun lt => compPermInt n k 1 0 lt)
          (Vec10.ofFn fun lt => compPermInt n k 1 1 lt) mI mK (a1 + a2) == 0) = false := beq_false_of_ne hcv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_natCast, sumIccZ_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a3 ha3 => ?_
      have ha3_le : a3 ≤ v - l := (Finset.mem_Icc.mp ha3).2.trans (min_le_left _ _)
      have ha3_rk : a3 ≤ rk - a1 - a2 := (Finset.mem_Icc.mp ha3).2.trans (min_le_right _ _)
      have ha4_le : rk - a1 - a2 - a3 ≤ N3 + l - u - v := sub_le_of_le_ite (Finset.mem_Icc.mp ha3).1
      have hov_lt : pop5 (bitAnd5 mK mJ) + a1 + a3 < 8 :=
        hov_lt_eight hh8 hcond.1 ha3_rk ha2_rk ha1_rk
      rw [Vec10.get_ofFn _ h10.1, Vec10.get_ofFn _ (lt_of_le_of_lt ha1_le h10.1),
          Vec10.get_ofFn _ h10.2.1, Vec10.get_ofFn _ (lt_of_le_of_lt ha2_le h10.2.1),
          Vec10.get_ofFn _ h10.2.2.1, Vec10.get_ofFn _ (lt_of_le_of_lt ha3_le h10.2.2.1),
          Vec10.get_ofFn _ h10.2.2.2, Vec10.get_ofFn _ (lt_of_le_of_lt ha4_le h10.2.2.2),
          Vec8.get_ofFn _ hov_lt, combFast_eq, combFast_eq, combFast_eq, combFast_eq]
      push_cast; ring
  · rw [if_neg hcond, if_neg (by simp; omega)]; simp

/-- Fast integer evaluator `evalPairDP` for `(alpha n * D^(n-k) * n^(k-1) * k)^2 * LkForm n k (basisV 1 2) (basisV ia ib)`. -/
def evalPairDP (n k dp ia ib : ℕ) (H12 : Vec8 (Vec8 (Vec8 ℤ))) : ℤ :=
  let h := k - 1
  let Np := n - dp
  let lim := 2 ^ dp - 1
  seqVec10 (seqVec10 sNat) (Vec10.ofFn fun a => Vec10.ofFn fun b => combFast a b) fun cTab =>
  sumIccZ 0 lim fun MI =>
    let pI := pop5 MI
    if pI ≤ h && h - pI ≤ Np then
      let u := h - pI
      sInt ((cTab.get Np).get u : ℤ) fun cNu =>
      cNu * sumIccZ 0 lim fun MJ =>
        let pJ := pop5 MJ
        if pJ ≤ h && h - pJ ≤ Np then
          let v := h - pJ
          let mI1 := MI % 8; let mJ1 := MJ % 8
          sNat (bitAnd5 MI MJ) fun ov =>
          let ex1 := (ov / 8) % 2 + (ov / 16) % 2
          let mJ2 := (MJ % 2) + 2 * ((MJ / 2 ^ ib) % 2) + 4 * ((MJ / 2 ^ ia) % 2)
          let mI2 := (MI % 2) + 2 * ((MI / 2 ^ ib) % 2) + 4 * ((MI / 2 ^ ia) % 2)
          let ex2 := pop5 ov - ((ov % 2) + ((ov / 2 ^ ib) % 2) + ((ov / 2 ^ ia) % 2))
          let lo := if u + v ≤ Np then 0 else u + v - Np
          let hi := min u v
          sumIccZ lo hi fun l =>
            (((cTab.get u).get l * (cTab.get (Np - u)).get (v - l) : ℕ) : ℤ) *
              (((H12.get mI1).get mJ1).get (l + ex1)) *
              (((H12.get mJ2).get mI2).get (l + ex2))
        else 0
    else 0

private lemma evalPairDP_sound {n k dp ia ib : ℕ} (hn4 : 4 ≤ n) (hn12 : n ≤ 12)
    (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hkn : k ≤ n)
    (hdp3 : 3 ≤ dp) (hdp5 : dp ≤ 5) (hdpn : dp ≤ n)
    (hia0 : 0 < ia) (hib0 : 0 < ib) (hia : ia < dp) (hib : ib < dp) (hiab : ia ≠ ib) :
    (alpha n * (denomD n : ℝ) ^ (n - k) * (n : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 *
      LkForm n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨ia, by omega⟩ ⟨ib, by omega⟩) =
    (evalPairDP n k dp ia ib (buildH12 n k) : ℝ) := by
  set h := k - 1
  set Dp := Dset n dp
  set Rp := Dpᶜ
  set Np := n - dp
  set S_sc : ℝ := alpha n * (denomD n : ℝ) ^ (n - k) * (n : ℝ) ^ h
  have hDpc : Dp.card = dp := card_Dset hdpn
  have hRpc : Rp.card = Np := card_Dset_compl hdpn
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  -- Pick `π : Perm (Fin n)` with `π 0 = 0, π 1 = ib, π 2 = ia`, so `(basisV n ia ib)ᵀ = basisV n ib ia` conjugates to `basisV n 1 2`!
  rcases exists_perm_fix0_2 hn4 (a := ⟨ib, by omega⟩) (b := ⟨ia, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    (fun hEq => hiab (congrArg Fin.val hEq).symm) with ⟨π, hπ0, hπ1, hπ2⟩
  have hH2_eq : ∀ I J : Finset (Fin n), I.card = h → J.card = h →
      S_sc * Hmat n k (basisV n ⟨ia, by omega⟩ ⟨ib, by omega⟩)ᵀ J I =
      ((((buildH12 n k).get (maskOf 3 (by omega) (J.image π.symm))).get (maskOf 3 (by omega) (I.image π.symm))).get
        (((J.image π.symm ∩ I.image π.symm) ∩ (Dset n 3)ᶜ).card) : ℝ) := by
    intro I J hI hJ
    rw [basisV_transpose]
    have hconj : (fun i j => basisV n ⟨ib, by omega⟩ ⟨ia, by omega⟩ (π i) (π j)) =
        basisV n ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      rw [← hπ1, ← hπ2]; exact basisV_perm_conj π hπ0 (hn := by omega) ⟨1, by omega⟩ ⟨2, by omega⟩
    have hHm : Hmat n k (basisV n ⟨ib, by omega⟩ ⟨ia, by omega⟩) J I =
        Hmat n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (J.image π.symm) (I.image π.symm) := by
      have h1 := Hmat_perm_conj (k := k) (by omega) π hπ0 (basisV n ⟨ib, by omega⟩ ⟨ia, by omega⟩) (J.image π.symm) (I.image π.symm)
      rw [hconj] at h1
      have himJ : (J.image π.symm).image π = J := by
        ext x; simp only [Finset.mem_image]
        exact ⟨fun ⟨a, ⟨b, hb, hba⟩, hx⟩ => by rw [← hba, π.apply_symm_apply] at hx; rwa [← hx],
               fun hx => ⟨π.symm x, ⟨x, hx, rfl⟩, π.apply_symm_apply x⟩⟩
      have himI : (I.image π.symm).image π = I := by
        ext x; simp only [Finset.mem_image]
        exact ⟨fun ⟨a, ⟨b, hb, hba⟩, hx⟩ => by rw [← hba, π.apply_symm_apply] at hx; rwa [← hx],
               fun hx => ⟨π.symm x, ⟨x, hx, rfl⟩, π.apply_symm_apply x⟩⟩
      rw [himJ, himI] at h1; exact h1.symm
    rw [hHm]
    exact buildH12_sound hn4 hn12 hk3 hk8 hkn
      ((Finset.card_image_of_injective J π.symm.injective).trans hJ)
      ((Finset.card_image_of_injective I π.symm.injective).trans hI)
  rw [LkForm_eq_sum_Hmat]
  have hsc_eq : (S_sc * (k : ℝ)) ^ 2 * ((k : ℝ) ^ 2)⁻¹ = S_sc * S_sc := by field_simp [hk_ne]
  rw [← mul_assoc, hsc_eq, Finset.mul_sum]
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
      S_sc * S_sc * ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        Hmat n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I J *
        Hmat n k (basisV n ⟨ia, by omega⟩ ⟨ib, by omega⟩)ᵀ J I =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        ((((buildH12 n k).get (maskOf 3 (by omega) I)).get (maskOf 3 (by omega) J)).get
          (((I ∩ J) ∩ (Dset n 3)ᶜ).card) : ℝ) *
        ((((buildH12 n k).get (maskOf 3 (by omega) (J.image π.symm))).get (maskOf 3 (by omega) (I.image π.symm))).get
          (((J.image π.symm ∩ I.image π.symm) ∩ (Dset n 3)ᶜ).card) : ℝ) := by
    intro I hI
    have hIc : I.card = h := (Finset.mem_powersetCard.mp hI).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJc : J.card = h := (Finset.mem_powersetCard.mp hJ).2
    have h1 := buildH12_sound hn4 hn12 hk3 hk8 hkn hIc hJc
    have h2 := hH2_eq I J hIc hJc
    calc S_sc * S_sc * (Hmat n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I J * Hmat n k (basisV n ⟨ia, by omega⟩ ⟨ib, by omega⟩)ᵀ J I)
        = (S_sc * Hmat n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) I J) *
          (S_sc * Hmat n k (basisV n ⟨ia, by omega⟩ ⟨ib, by omega⟩)ᵀ J I) := by ring
      _ = _ := by rw [h1, h2]
  rw [Finset.sum_congr rfl hterm]
  -- Express every mask & overlap as a function of `(I_D, I_R, J_D, J_R)` via `univ = Dp ∪ Rp`!
  have hmask_rel : ∀ (S : Finset (Fin n)),
      maskOf 3 (by omega) S = maskOf dp hdpn (S ∩ Dp) % 8 ∧
      maskOf 3 (by omega) (S.image π.symm) =
        (maskOf dp hdpn (S ∩ Dp) % 2) +
        2 * ((maskOf dp hdpn (S ∩ Dp) / 2 ^ ib) % 2) +
        4 * ((maskOf dp hdpn (S ∩ Dp) / 2 ^ ia) % 2) := by
    intro S
    have hmem_im : ∀ t (ht : t < 3), (⟨t, by omega⟩ : Fin n) ∈ S.image π.symm ↔ π ⟨t, by omega⟩ ∈ S := fun t _ => by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ha, hEq⟩ => by
               have : π ⟨t, by omega⟩ = a := by rw [← hEq, π.apply_symm_apply]
               rw [this]; exact ha,
             fun hx => ⟨π ⟨t, by omega⟩, hx, π.symm_apply_apply _⟩⟩
    have hmDp_eq : maskOf dp hdpn (S ∩ Dp) = maskOf dp hdpn S := by
      unfold maskOf; refine Finset.sum_congr rfl fun t _ => ?_
      have hmem : (⟨t.1, Nat.lt_of_lt_of_le t.2 hdpn⟩ : Fin n) ∈ Dp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      simp [hmem]
    rw [hmDp_eq]
    constructor
    · rw [maskOf_bit_form (by omega : 3 ≤ n) (by omega) S, maskOf_bit_form hdpn hdp5 S]
      have h30 := maskBit_of_lt (by omega : 3 ≤ n) S (t := 0) (by decide)
      have h31 := maskBit_of_lt (by omega : 3 ≤ n) S (t := 1) (by decide)
      have h32 := maskBit_of_lt (by omega : 3 ≤ n) S (t := 2) (by decide)
      have h33 := maskBit_of_ge (by omega : 3 ≤ n) S (t := 3) (by omega)
      have h34 := maskBit_of_ge (by omega : 3 ≤ n) S (t := 4) (by omega)
      have hd0 := maskBit_of_lt hdpn S (t := 0) (by omega)
      have hd1 := maskBit_of_lt hdpn S (t := 1) (by omega)
      have hd2 := maskBit_of_lt hdpn S (t := 2) (by omega)
      have hb0 := maskBit_le_one hdpn S 0; have hb1 := maskBit_le_one hdpn S 1; have hb2 := maskBit_le_one hdpn S 2
      rw [h30, h31, h32, h33, h34, ← hd0, ← hd1, ← hd2]; omega
    · have h0 : ((⟨0, by omega⟩ : Fin n) ∈ S.image π.symm) ↔ (⟨0, by omega⟩ : Fin n) ∈ S := by
        rw [hmem_im 0 (by decide), hπ0]
      have h1 : ((⟨1, by omega⟩ : Fin n) ∈ S.image π.symm) ↔ (⟨ib, by omega⟩ : Fin n) ∈ S := by
        rw [hmem_im 1 (by decide), hπ1]
      have h2 : ((⟨2, by omega⟩ : Fin n) ∈ S.image π.symm) ↔ (⟨ia, by omega⟩ : Fin n) ∈ S := by
        rw [hmem_im 2 (by decide), hπ2]
      have hq0 : maskOf dp hdpn S % 2 = if (⟨0, by omega⟩ : Fin n) ∈ S then 1 else 0 := by
        simpa only [pow_zero, Nat.div_one] using bit_val_of_hasBit (hasBit_maskOf hdpn hdp5 S (t := 0) (by omega))
      have hq1 : (maskOf dp hdpn S / 2 ^ ib) % 2 = if (⟨ib, by omega⟩ : Fin n) ∈ S then 1 else 0 :=
        bit_val_of_hasBit (hasBit_maskOf hdpn hdp5 S (t := ib) hib)
      have hq2 : (maskOf dp hdpn S / 2 ^ ia) % 2 = if (⟨ia, by omega⟩ : Fin n) ∈ S then 1 else 0 :=
        bit_val_of_hasBit (hasBit_maskOf hdpn hdp5 S (t := ia) hia)
      rw [hq0, hq1, hq2]
      unfold maskOf
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
                 show (2 : ℕ) ^ 2 = 4 by decide, h0, h1, h2]
      have hb : (if (⟨ib, by omega⟩ : Fin n) ∈ S then (2 : ℕ) else 0) = 2 * if (⟨ib, by omega⟩ : Fin n) ∈ S then 1 else 0 := by
        by_cases hm : (⟨ib, by omega⟩ : Fin n) ∈ S <;> simp [hm]
      have hc : (if (⟨ia, by omega⟩ : Fin n) ∈ S then (4 : ℕ) else 0) = 4 * if (⟨ia, by omega⟩ : Fin n) ∈ S then 1 else 0 := by
        by_cases hm : (⟨ia, by omega⟩ : Fin n) ∈ S <;> simp [hm]
      rw [hb, hc]
  have hov_rel : ∀ (I J : Finset (Fin n)),
      let ov := bitAnd5 (maskOf dp hdpn (I ∩ Dp)) (maskOf dp hdpn (J ∩ Dp))
      ((I ∩ J) ∩ (Dset n 3)ᶜ).card = ((I ∩ Rp) ∩ (J ∩ Rp)).card + ((ov / 8) % 2 + (ov / 16) % 2) ∧
      ((J.image π.symm ∩ I.image π.symm) ∩ (Dset n 3)ᶜ).card =
        ((I ∩ Rp) ∩ (J ∩ Rp)).card + (pop5 ov - ((ov % 2) + ((ov / 2 ^ ib) % 2) + ((ov / 2 ^ ia) % 2))) := by
    intro I J ov
    have hov_eq : ov = maskOf dp hdpn ((I ∩ J) ∩ Dp) := by
      dsimp [ov]; rw [bitAnd5_maskOf hdpn hdp5]; congr 1; ext x; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩⟩
    have hov_pop : pop5 ov = ((I ∩ J) ∩ Dp).card := by
      rw [hov_eq, pop5_maskOf hdpn hdp5]; congr 1; ext x; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h2⟩⟩
    constructor
    · have hsp : (I ∩ J) ∩ (Dset n 3)ᶜ = ((I ∩ Rp) ∩ (J ∩ Rp)) ∪ ((I ∩ J) ∩ (Dp \ Dset n 3)) := by
        ext x; simp only [Rp, Dp, Dset, Finset.mem_inter, Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff,
                          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : x.1 < dp
        · by_cases h2 : x.1 < 3 <;> simp [h1, h2]
        · have h2 : ¬ x.1 < 3 := by omega
          simp [h1, h2]
      have hd : Disjoint ((I ∩ Rp) ∩ (J ∩ Rp)) ((I ∩ J) ∩ (Dp \ Dset n 3)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Rp, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at h1 h2; exact h1.1.2 h2.2.1
      rw [hsp, Finset.card_union_of_disjoint hd]; congr 1
      have hspD : (I ∩ J) ∩ Dp = ((I ∩ J) ∩ Dset n 3) ∪ ((I ∩ J) ∩ (Dp \ Dset n 3)) := by
        ext x; simp only [Dp, Dset, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
                          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : x.1 < dp
        · by_cases h2 : x.1 < 3 <;> simp [h1, h2]
        · have h2 : ¬ x.1 < 3 := by omega
          simp [h1, h2]
      have hdD : Disjoint ((I ∩ J) ∩ Dset n 3) ((I ∩ J) ∩ (Dp \ Dset n 3)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; exact h2.2.2 h1.2
      have hcardD : ((I ∩ J) ∩ Dp).card = ((I ∩ J) ∩ Dset n 3).card + ((I ∩ J) ∩ (Dp \ Dset n 3)).card := by
        rw [hspD, Finset.card_union_of_disjoint hdD]
      have hcard3 : ((I ∩ J) ∩ Dset n 3).card = pop5 (ov % 8) := by
        have h3 := (hmask_rel (I ∩ J)).1
        rw [← hov_eq] at h3
        rw [← pop5_maskOf (by omega : 3 ≤ n) (by omega) (I ∩ J), h3]
      have hpop_diff : pop5 ov = pop5 (ov % 8) + ((ov / 8) % 2 + (ov / 16) % 2) := by
        unfold pop5; omega
      omega
    · -- Second overlap: image under `π.symm` sends `0 ↦ 0, ib ↦ 1, ia ↦ 2`!
      have hcard_im : ((J.image π.symm ∩ I.image π.symm) ∩ (Dset n 3)ᶜ).card =
          ((I ∩ J) \ {⟨0, by omega⟩, ⟨ib, by omega⟩, ⟨ia, by omega⟩}).card := by
        refine Finset.card_bij (fun y _ => π y)
          (fun y hy => by
            rcases Finset.mem_inter.mp hy with ⟨hJI, hnot3⟩
            rcases Finset.mem_inter.mp hJI with ⟨hyJ, hyI⟩
            rcases Finset.mem_image.mp hyJ with ⟨b, hb, hby⟩
            rcases Finset.mem_image.mp hyI with ⟨a, ha, hay⟩
            have hπy_eq_b : π y = b := by rw [← hby, π.apply_symm_apply]
            have hπy_eq_a : π y = a := by rw [← hay, π.apply_symm_apply]
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hπy_eq_a ▸ ha, hπy_eq_b ▸ hb⟩, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h0 | h1 | h2)
            · have : y = ⟨0, by omega⟩ := π.injective (h0.trans hπ0.symm)
              exact (Finset.mem_compl.mp hnot3) (by rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            · have : y = ⟨1, by omega⟩ := π.injective (h1.trans hπ1.symm)
              exact (Finset.mem_compl.mp hnot3) (by rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            · have : y = ⟨2, by omega⟩ := π.injective (h2.trans hπ2.symm)
              exact (Finset.mem_compl.mp hnot3) (by rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩))
          (fun _ _ _ _ h => π.injective h)
          (fun x hx => by
            rcases Finset.mem_sdiff.mp hx with ⟨hxIJ, hnot⟩
            rcases Finset.mem_inter.mp hxIJ with ⟨hxI, hxJ⟩
            refine ⟨π.symm x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hxJ, Finset.mem_image_of_mem _ hxI⟩,
              Finset.mem_compl.mpr fun h3 => ?_⟩, π.apply_symm_apply x⟩
            have hlt : (π.symm x).1 < 3 := (Finset.mem_filter.mp h3).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
            have : (π.symm x).1 = 0 ∨ (π.symm x).1 = 1 ∨ (π.symm x).1 = 2 := by omega
            rcases this with h | h | h
            · have he : π.symm x = ⟨0, by omega⟩ := Fin.ext h
              exact hnot (Or.inl (by rw [← hπ0, ← he]; exact (π.apply_symm_apply x).symm))
            · have he : π.symm x = ⟨1, by omega⟩ := Fin.ext h
              exact hnot (Or.inr (Or.inl (by rw [← hπ1, ← he]; exact (π.apply_symm_apply x).symm)))
            · have he : π.symm x = ⟨2, by omega⟩ := Fin.ext h
              exact hnot (Or.inr (Or.inr (by rw [← hπ2, ← he]; exact (π.apply_symm_apply x).symm))))
      rw [hcard_im]
      set T3 : Finset (Fin n) := {⟨0, by omega⟩, ⟨ib, by omega⟩, ⟨ia, by omega⟩}
      have hT3_sub : T3 ⊆ Dp := by
        intro x hx; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hsp : (I ∩ J) \ T3 = ((I ∩ Rp) ∩ (J ∩ Rp)) ∪ (((I ∩ J) ∩ Dp) \ T3) := by
        ext x; simp only [Rp, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        constructor
        · rintro ⟨⟨hxI, hxJ⟩, hxT⟩
          by_cases hD : x ∈ Dp
          · exact Or.inr ⟨⟨⟨hxI, hxJ⟩, hD⟩, hxT⟩
          · exact Or.inl ⟨⟨hxI, hD⟩, ⟨hxJ, hD⟩⟩
        · rintro (⟨⟨hxI, hD⟩, ⟨hxJ, _⟩⟩ | ⟨⟨⟨hxI, hxJ⟩, _⟩, hxT⟩)
          · exact ⟨⟨hxI, hxJ⟩, fun h => hD (hT3_sub h)⟩
          · exact ⟨⟨hxI, hxJ⟩, hxT⟩
      have hd : Disjoint ((I ∩ Rp) ∩ (J ∩ Rp)) (((I ∩ J) ∩ Dp) \ T3) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Rp, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at h1 h2; exact h1.1.2 h2.1.2
      rw [hsp, Finset.card_union_of_disjoint hd, hov_pop]
      congr 1
      have hsub_eq : (((I ∩ J) ∩ Dp) \ T3).card = ((I ∩ J) ∩ Dp).card - (((I ∩ J) ∩ Dp) ∩ T3).card := by
        have h := Finset.card_sdiff_add_card_inter ((I ∩ J) ∩ Dp) T3; omega
      rw [hsub_eq]; congr 1
      have hne0b : (⟨0, by omega⟩ : Fin n) ≠ ⟨ib, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne0a : (⟨0, by omega⟩ : Fin n) ≠ ⟨ia, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hneba : (⟨ib, by omega⟩ : Fin n) ≠ ⟨ia, by omega⟩ := fun h => hiab (congrArg Fin.val h).symm
      have hT3_card : (((I ∩ J) ∩ Dp) ∩ T3).card =
          (if (⟨0, by omega⟩ : Fin n) ∈ (I ∩ J) ∩ Dp then 1 else 0) +
          (if (⟨ib, by omega⟩ : Fin n) ∈ (I ∩ J) ∩ Dp then 1 else 0) +
          (if (⟨ia, by omega⟩ : Fin n) ∈ (I ∩ J) ∩ Dp then 1 else 0) := by
        have h1 := Finset.card_filter (fun x => x ∈ (I ∩ J) ∩ Dp) T3
        have h2 : T3.filter (fun x => x ∈ (I ∩ J) ∩ Dp) = ((I ∩ J) ∩ Dp) ∩ T3 := by
          ext x; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_comm
        rw [← h2, h1]; dsimp [T3]
        rw [Finset.sum_insert (by simp [hne0b, hne0a]), Finset.sum_insert (by simp [hneba]), Finset.sum_singleton]; ring
      rw [hT3_card]
      have hb0 := hasBit_maskOf hdpn hdp5 ((I ∩ J) ∩ Dp) (t := 0) (by omega)
      have hb1 := hasBit_maskOf hdpn hdp5 ((I ∩ J) ∩ Dp) (t := ib) hib
      have hb2 := hasBit_maskOf hdpn hdp5 ((I ∩ J) ∩ Dp) (t := ia) hia
      rw [← hov_eq] at hb0 hb1 hb2
      have hq0 : ov % 2 = if (⟨0, by omega⟩ : Fin n) ∈ (I ∩ J) ∩ Dp then 1 else 0 := by
        simpa only [pow_zero, Nat.div_one] using bit_val_of_hasBit hb0
      have hq1 : (ov / 2 ^ ib) % 2 = if (⟨ib, by omega⟩ : Fin n) ∈ (I ∩ J) ∩ Dp then 1 else 0 := bit_val_of_hasBit hb1
      have hq2 : (ov / 2 ^ ia) % 2 = if (⟨ia, by omega⟩ : Fin n) ∈ (I ∩ J) ∩ Dp then 1 else 0 := bit_val_of_hasBit hb2
      rw [hq0, hq1, hq2]
  -- Rewrite every `(I, J)` term using `hmask_rel` and `hov_rel`, then apply `sum_powersetCard_Dset_split`!
  let Htab := buildH12 n k
  let G (I0 IR J0 JR : Finset (Fin n)) : ℝ :=
    let MI := maskOf dp hdpn I0; let MJ := maskOf dp hdpn J0
    let ov := bitAnd5 MI MJ
    let ex1 := (ov / 8) % 2 + (ov / 16) % 2
    let ex2 := pop5 ov - ((ov % 2) + ((ov / 2 ^ ib) % 2) + ((ov / 2 ^ ia) % 2))
    let mJ2 := (MJ % 2) + 2 * ((MJ / 2 ^ ib) % 2) + 4 * ((MJ / 2 ^ ia) % 2)
    let mI2 := (MI % 2) + 2 * ((MI / 2 ^ ib) % 2) + 4 * ((MI / 2 ^ ia) % 2)
    let l := (IR ∩ JR).card
    (((Htab.get (MI % 8)).get (MJ % 8)).get (l + ex1) : ℝ) *
    (((Htab.get mJ2).get mI2).get (l + ex2) : ℝ)
  have hrewrite : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
      ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
      ((((Htab.get (maskOf 3 (by omega) I)).get (maskOf 3 (by omega) J)).get
        (((I ∩ J) ∩ (Dset n 3)ᶜ).card) : ℝ) *
       (((Htab.get (maskOf 3 (by omega) (J.image π.symm))).get (maskOf 3 (by omega) (I.image π.symm))).get
        (((J.image π.symm ∩ I.image π.symm) ∩ (Dset n 3)ᶜ).card) : ℝ)) =
      G (I ∩ Dp) (I ∩ Rp) (J ∩ Dp) (J ∩ Rp) := fun I _ J _ => by
    dsimp only [G]
    rcases hmask_rel I with ⟨hI1, hI2⟩
    rcases hmask_rel J with ⟨hJ1, hJ2⟩
    rcases hov_rel I J with ⟨ho1, ho2⟩
    rw [hI1, hJ1, hI2, hJ2, ho1, ho2]
  rw [Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun J hJ => hrewrite I hI J hJ]
  have hsplit_pow := sum_powersetCard_Dset_split (h := h) hdpn hdp5
  -- Apply `hsplit_pow` to `I`, then to `J`, then count `(IR, JR)` by `l = |IR ∩ JR|`!
  rw [hsplit_pow (fun I0 IR => ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard h, G I0 IR (J ∩ Dp) (J ∩ Rp))]
  unfold evalPairDP
  simp only [seqVec10_eq _ (seqVec10_eq _ sNat_eq)]
  rw [sumIccZ_eq]
  refine Finset.sum_congr rfl fun MI hMI => ?_
  have hMI_lt : MI < 2 ^ dp := by
    have := (Finset.mem_Icc.mp hMI).2; have : 1 ≤ 2 ^ dp := Nat.one_le_pow dp 2 (by decide); omega
  by_cases hcI : pop5 MI ≤ h ∧ h - pop5 MI ≤ Np
  · rw [if_pos hcI, if_pos (by simp; omega)]
    set u := h - pop5 MI
    have hmaskI : maskOf dp hdpn (setOfMask (n := n) dp MI) = MI := maskOf_setOfMask hdpn hdp5 hMI_lt
    have hinner : ∀ IR ∈ Rp.powersetCard u,
        (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard h, G (setOfMask dp MI) IR (J ∩ Dp) (J ∩ Rp)) =
        ∑ MJ ∈ Finset.Icc 0 (2 ^ dp - 1),
          if pop5 MJ ≤ h ∧ h - pop5 MJ ≤ Np then
            let v := h - pop5 MJ
            let ov := bitAnd5 MI MJ
            let ex1 := (ov / 8) % 2 + (ov / 16) % 2
            let ex2 := pop5 ov - ((ov % 2) + ((ov / 2 ^ ib) % 2) + ((ov / 2 ^ ia) % 2))
            let mJ2 := (MJ % 2) + 2 * ((MJ / 2 ^ ib) % 2) + 4 * ((MJ / 2 ^ ia) % 2)
            let mI2 := (MI % 2) + 2 * ((MI / 2 ^ ib) % 2) + 4 * ((MI / 2 ^ ia) % 2)
            ∑ l ∈ Finset.Icc (if u + v ≤ Np then 0 else u + v - Np) (min u v),
              ((u.choose l * (Np - u).choose (v - l) : ℕ) : ℝ) *
              (((Htab.get (MI % 8)).get (MJ % 8)).get (l + ex1) : ℝ) *
              (((Htab.get mJ2).get mI2).get (l + ex2) : ℝ)
          else 0 := by
      intro IR hIR
      rcases Finset.mem_powersetCard.mp hIR with ⟨hIRsub, hIRc⟩
      rw [hsplit_pow (fun J0 JR => G (setOfMask dp MI) IR J0 JR)]
      refine Finset.sum_congr rfl fun MJ hMJ => ?_
      have hMJ_lt : MJ < 2 ^ dp := by
        have := (Finset.mem_Icc.mp hMJ).2; have : 1 ≤ 2 ^ dp := Nat.one_le_pow dp 2 (by decide); omega
      by_cases hcJ : pop5 MJ ≤ h ∧ h - pop5 MJ ≤ Np
      · rw [if_pos hcJ, if_pos hcJ]
        have hmaskJ : maskOf dp hdpn (setOfMask (n := n) dp MJ) = MJ := maskOf_setOfMask hdpn hdp5 hMJ_lt
        set v := h - pop5 MJ
        set ov := bitAnd5 MI MJ
        set ex1 := (ov / 8) % 2 + (ov / 16) % 2
        set ex2 := pop5 ov - ((ov % 2) + ((ov / 2 ^ ib) % 2) + ((ov / 2 ^ ia) % 2))
        set mJ2 := (MJ % 2) + 2 * ((MJ / 2 ^ ib) % 2) + 4 * ((MJ / 2 ^ ia) % 2)
        set mI2 := (MI % 2) + 2 * ((MI / 2 ^ ib) % 2) + 4 * ((MI / 2 ^ ia) % 2)
        -- Split `Rp = IR ∪ (Rp \ IR)` via `sum_powersetCard_split`!
        have hRp_sp : (Dset n dp)ᶜ = IR ∪ (Rp \ IR) := (Finset.union_sdiff_of_subset hIRsub).symm
        have hdIR : Disjoint IR (Rp \ IR) := Finset.disjoint_sdiff
        have hRdiff_c : (Rp \ IR).card = Np - u := by rw [Finset.card_sdiff_of_subset hIRsub, hRpc, hIRc]
        have hG_JR : ∀ JR : Finset (Fin n),
            G (setOfMask dp MI) IR (setOfMask dp MJ) JR =
            (((Htab.get (MI % 8)).get (MJ % 8)).get ((JR ∩ IR).card + ex1) : ℝ) *
            (((Htab.get mJ2).get mI2).get ((JR ∩ IR).card + ex2) : ℝ) := fun JR => by
          dsimp only [G]; rw [hmaskI, hmaskJ, Finset.inter_comm]
        rw [Finset.sum_congr rfl fun JR _ => hG_JR JR, hRp_sp,
            sum_powersetCard_split hdIR v (fun A _ =>
              (((Htab.get (MI % 8)).get (MJ % 8)).get (A.card + ex1) : ℝ) *
              (((Htab.get mJ2).get mI2).get (A.card + ex2) : ℝ))]
        have hcard_l : ∀ l ∈ Finset.Icc 0 v,
            ∑ J1 ∈ IR.powersetCard l, ∑ _J2 ∈ (Rp \ IR).powersetCard (v - l),
              (((Htab.get (MI % 8)).get (MJ % 8)).get (J1.card + ex1) : ℝ) *
              (((Htab.get mJ2).get mI2).get (J1.card + ex2) : ℝ) =
            ((u.choose l * (Np - u).choose (v - l) : ℕ) : ℝ) *
            (((Htab.get (MI % 8)).get (MJ % 8)).get (l + ex1) : ℝ) *
            (((Htab.get mJ2).get mI2).get (l + ex2) : ℝ) := by
          intro l _
          have h1 : ∀ J1 ∈ IR.powersetCard l,
              ∑ _J2 ∈ (Rp \ IR).powersetCard (v - l),
                (((Htab.get (MI % 8)).get (MJ % 8)).get (J1.card + ex1) : ℝ) *
                (((Htab.get mJ2).get mI2).get (J1.card + ex2) : ℝ) =
              ((Np - u).choose (v - l) : ℝ) *
              ((((Htab.get (MI % 8)).get (MJ % 8)).get (l + ex1) : ℝ) *
               (((Htab.get mJ2).get mI2).get (l + ex2) : ℝ)) := fun J1 hJ1 => by
            rw [(Finset.mem_powersetCard.mp hJ1).2, Finset.sum_const, Finset.card_powersetCard, hRdiff_c, nsmul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, hIRc, nsmul_eq_mul]
          push_cast; ring
        rw [Finset.sum_congr rfl hcard_l]
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le _) (min_le_right u v)) fun l hl hnot => ?_
        simp only [Finset.mem_Icc] at hl hnot
        have h0 : u.choose l = 0 ∨ (Np - u).choose (v - l) = 0 := by
          by_cases hlu : u < l
          · exact Or.inl (Nat.choose_eq_zero_of_lt hlu)
          · right; apply Nat.choose_eq_zero_of_lt; split_ifs at hnot <;> omega
        rcases h0 with h0 | h0 <;> simp [h0]
      · rw [if_neg hcJ, if_neg hcJ]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hRpc, nsmul_eq_mul]
    have hNp10 : Np < 10 := by omega
    have hu10 : u < 10 := by omega
    simp only [sInt_eq, Int.cast_mul, Int.cast_natCast, sumIccZ_eq]
    rw [Vec10.get_ofFn _ hNp10, Vec10.get_ofFn _ hu10, combFast_eq]
    congr 1
    refine Finset.sum_congr rfl fun MJ _ => ?_
    by_cases hcJ : pop5 MJ ≤ h ∧ h - pop5 MJ ≤ Np
    · rw [if_pos hcJ]
      conv_rhs => rw [if_pos (by simp; omega)]
      rw [sNat_eq, sumIccZ_eq]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl_le : l ≤ u := (Finset.mem_Icc.mp hl).2.trans (min_le_left _ _)
      have hvl_le : h - pop5 MJ - l ≤ Np - u := by
        have := (Finset.mem_Icc.mp hl).1; split_ifs at this <;> omega
      rw [Vec10.get_ofFn _ hu10, Vec10.get_ofFn _ (by omega : l < 10),
          Vec10.get_ofFn _ (by omega : Np - u < 10), Vec10.get_ofFn _ (by omega : h - pop5 MJ - l < 10),
          combFast_eq, combFast_eq]
      push_cast; ring
    · rw [if_neg hcJ]
      conv_rhs => rw [if_neg (by simp; omega)]
      simp
  · rw [if_neg hcI]
    conv_rhs => rw [if_neg (by simp; omega)]
    simp

/-- Fast integer evaluator for `2 * alpha n * (denomD n)^(n-2) * L2Form n (basisV 1 2) (basisV a b)`. -/
def L2PairInt (n a b : ℕ) : ℤ :=
  let e1 : List (ℕ × ℕ × ℤ) := [(0, 0, 1), (1, 2, 1), (1, 0, -1), (0, 2, -1)]
  let e2 : List (ℕ × ℕ × ℤ) := [(0, 0, 1), (a, b, 1), (a, 0, -1), (0, b, -1)]
  foldlInt (fun acc1 p1 =>
    foldlInt (fun acc2 p2 =>
      let i := p1.1; let j := p1.2.1; let w1 := p1.2.2
      let r := p2.1; let c := p2.2.1; let w2 := p2.2.2
      if i == r || j == c then acc2
      else
        let r0 := if i == 0 || r == 0 then 1 else 0
        let c0 := if j == 0 || c == 0 then 1 else 0
        let lt := (if i != 0 && (i == j || i == c) then 1 else 0) +
                  (if r != 0 && (r == j || r == c) then 1 else 0)
        acc2 + w1 * w2 * compPermInt n 2 r0 c0 lt) acc1 e2) 0 e1

private lemma L2PairInt_eq {n a b : ℕ} (hn : 4 ≤ n) (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    2 * alpha n * (denomD n : ℝ) ^ (n - 2) *
      L2Form n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨a, ha⟩ ⟨b, hb⟩) =
    (L2PairInt n a b : ℝ) := by
  have hα_ne : alpha n ≠ 0 := (alpha_pos (by omega)).ne'
  have hD_ne : (denomD n : ℝ) ≠ 0 := (denomD_pos_real hn).ne'
  unfold L2Form
  have hsc : 2 * alpha n * (denomD n : ℝ) ^ (n - 2) * (2 * alpha n)⁻¹ = (denomD n : ℝ) ^ (n - 2) := by
    field_simp [hα_ne]
  rw [← mul_assoc, hsc, Finset.mul_sum]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let za : Fin n := ⟨a, ha⟩
  let zb : Fin n := ⟨b, hb⟩
  have h01 : z0 ≠ z1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z0, z1])
  have h02 : z0 ≠ z2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [z0, z2])
  have h0a : z0 ≠ za := fun h => by have := congrArg Fin.val h; dsimp [z0, za] at this; omega
  have h0b : z0 ≠ zb := fun h => by have := congrArg Fin.val h; dsimp [z0, zb] at this; omega
  have hab' : za ≠ zb := fun h => hab (congrArg Fin.val h)
  -- Helper: restrict a sum over `Fin n` to `{x, y}` when vanishing outside!
  have hsum2 : ∀ (x y : Fin n) (hxy : x ≠ y) (F : Fin n → ℝ),
      (∀ t, t ≠ x → t ≠ y → F t = 0) → ∑ t : Fin n, F t = F x + F y := by
    intro x y hxy F hF
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Fin n))) (fun t _ hnot => by
      apply hF t <;> intro h <;> exact hnot (by simp [h])), Finset.sum_pair hxy]
  -- Helper: evaluate a single nonzero `(i, j, r, c)` term!
  have hterm : ∀ (i j r c : ℕ) (hi : i < n) (hj : j < n) (hr : r < n) (hc : c < n),
      let fi : Fin n := ⟨i, hi⟩; let fj : Fin n := ⟨j, hj⟩
      let fr : Fin n := ⟨r, hr⟩; let fc : Fin n := ⟨c, hc⟩
      (if fi ≠ fr ∧ fj ≠ fc then
         (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({fi, fr} : Finset (Fin n))ᶜ ({fj, fc} : Finset (Fin n))ᶜ
       else 0) =
      ((if i == r || j == c then (0 : ℤ)
        else compPermInt n 2 (if i == 0 || r == 0 then 1 else 0) (if j == 0 || c == 0 then 1 else 0)
          ((if i != 0 && (i == j || i == c) then 1 else 0) + (if r != 0 && (r == j || r == c) then 1 else 0)) : ℤ) : ℝ) := by
    intro i j r c hi hj hr hc fi fj fr fc
    by_cases hne : fi ≠ fr ∧ fj ≠ fc
    · have hir : i ≠ r := fun h => hne.1 (Fin.ext h)
      have hjc : j ≠ c := fun h => hne.2 (Fin.ext h)
      have horF : (i == r || j == c) = false := by simp [beq_false_of_ne hir, beq_false_of_ne hjc]
      rw [if_pos hne, horF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hIc : ({fi, fr} : Finset (Fin n)).card = 2 := Finset.card_pair hne.1
      have hJc : ({fj, fc} : Finset (Fin n)).card = 2 := Finset.card_pair hne.2
      have hsub := subPerm_Xstar_eq hn (by omega : 2 ≤ n) {fi, fr} {fj, fc} hIc hJc
      dsimp only at hsub
      rw [hsub, mul_div_cancel₀ _ (pow_ne_zero (n - 2) hD_ne)]
      have hr0 : (if z0 ∈ ({fi, fr} : Finset (Fin n)) then 1 else 0) = if i == 0 || r == 0 then 1 else 0 := by
        have hmem : z0 ∈ ({fi, fr} : Finset (Fin n)) ↔ i = 0 ∨ r = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, fi, fr]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> exact h.symm
        by_cases h1 : i = 0 <;> by_cases h2 : r = 0 <;> simp [hmem, h1, h2]
      have hc0 : (if z0 ∈ ({fj, fc} : Finset (Fin n)) then 1 else 0) = if j == 0 || c == 0 then 1 else 0 := by
        have hmem : z0 ∈ ({fj, fc} : Finset (Fin n)) ↔ j = 0 ∨ c = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z0, fj, fc]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> exact h.symm
        by_cases h1 : j = 0 <;> by_cases h2 : c = 0 <;> simp [hmem, h1, h2]
      have hlt : ((({fi, fr} : Finset (Fin n)) ∩ ({fj, fc} : Finset (Fin n))).erase z0).card =
          (if i != 0 && (i == j || i == c) then 1 else 0) + (if r != 0 && (r == j || r == c) then 1 else 0) := by
        have h1 := Finset.card_filter (fun x : Fin n => x ≠ z0 ∧ x ∈ ({fj, fc} : Finset (Fin n))) ({fi, fr} : Finset (Fin n))
        have h2 : ({fi, fr} : Finset (Fin n)).filter (fun x => x ≠ z0 ∧ x ∈ ({fj, fc} : Finset (Fin n))) =
            ((({fi, fr} : Finset (Fin n)) ∩ ({fj, fc} : Finset (Fin n))).erase z0) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]; tauto
        rw [← h2, h1, Finset.sum_pair hne.1]
        have heq_b : ∀ (u : ℕ) (hu : u < n),
            ((⟨u, hu⟩ : Fin n) ≠ z0 ∧ (⟨u, hu⟩ : Fin n) ∈ ({fj, fc} : Finset (Fin n))) ↔
            (u != 0 && (u == j || u == c)) = true := fun u hu => by
          simp only [ne_eq, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton, z0, fj, fc,
                     Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
        have hi_eq := heq_b i hi
        have hr_eq := heq_b r hr
        dsimp only [fi, fr]
        simp only [hi_eq, hr_eq]
      rw [hr0, hc0, hlt]
    · have horT : (i == r || j == c) = true := by
        by_contra h; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
        exact hne ⟨fun e => h.1 (congrArg Fin.val e), fun e => h.2 (congrArg Fin.val e)⟩
      rw [if_neg hne, horT]; simp
  -- Convert erased sums to full sums with `if fi ≠ fr ∧ fj ≠ fc` and collapse via `hsum2`!
  have hfull :
      ∑ i : Fin n, (denomD n : ℝ) ^ (n - 2) * ∑ r ∈ Finset.univ.erase i, ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
        basisV n z1 z2 i j * basisV n za zb r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ c : Fin n,
        basisV n z1 z2 i j * basisV n za zb r c *
          (if i ≠ r ∧ j ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have h1 : ∀ r ∈ Finset.univ.erase i,
        (denomD n : ℝ) ^ (n - 2) * ∑ j : Fin n, ∑ c ∈ Finset.univ.erase j,
          basisV n z1 z2 i j * basisV n za zb r c * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ =
        ∑ j : Fin n, ∑ c : Fin n,
          basisV n z1 z2 i j * basisV n za zb r c *
            (if i ≠ r ∧ j ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ else 0) := by
      intro r hr
      have hir : i ≠ r := (Finset.mem_erase.mp hr).1.symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun c hc => by
        have hjc : j ≠ c := (Finset.mem_erase.mp hc).1.symm
        rw [if_pos ⟨hir, hjc⟩]; ring
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ r ∈ Finset.univ.erase i, ∑ j : Fin n, ∑ c : Fin n,
          basisV n z1 z2 i j * basisV n za zb r c *
            (if i ≠ r ∧ j ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ else 0) =
        ∑ r : Fin n, ∑ j : Fin n, ∑ c : Fin n,
          basisV n z1 z2 i j * basisV n za zb r c *
            (if i ≠ r ∧ j ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hz : ∑ j : Fin n, ∑ c : Fin n, basisV n z1 z2 i j * basisV n za zb i c *
          (if i ≠ i ∧ j ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, i} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
      rw [hz, zero_add]
    rw [h2, Finset.sum_comm]
  rw [hfull]
  -- Collapse all 4 sums to `{z0, z1}`, `{z0, z2}`, `{z0, za}`, `{z0, zb}`!
  rw [hsum2 z0 z1 h01 _ (fun i hi0 hi1 => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => by
        have hv : i.val ≠ 0 := fun h => hi0 (Fin.ext h); simp [basisV, hv, hi1])]
  have collapseJ : ∀ i : Fin n,
      (∑ j : Fin n, ∑ r : Fin n, ∑ c : Fin n, basisV n z1 z2 i j * basisV n za zb r c *
        (if i ≠ r ∧ j ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ else 0)) =
      (∑ r : Fin n, ∑ c : Fin n, basisV n z1 z2 i z0 * basisV n za zb r c *
        (if i ≠ r ∧ z0 ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({z0, c} : Finset (Fin n))ᶜ else 0)) +
      (∑ r : Fin n, ∑ c : Fin n, basisV n z1 z2 i z2 * basisV n za zb r c *
        (if i ≠ r ∧ z2 ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({z2, c} : Finset (Fin n))ᶜ else 0)) :=
    fun i => hsum2 z0 z2 h02 _ (fun j hj0 hj2 => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => by
      have hv : j.val ≠ 0 := fun h => hj0 (Fin.ext h); simp [basisV, hv, hj2])
  have collapseRC : ∀ i j : Fin n,
      (∑ r : Fin n, ∑ c : Fin n, basisV n z1 z2 i j * basisV n za zb r c *
        (if i ≠ r ∧ j ≠ c then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, r} : Finset (Fin n))ᶜ ({j, c} : Finset (Fin n))ᶜ else 0)) =
      basisV n z1 z2 i j *
      ((if i ≠ z0 ∧ j ≠ z0 then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, z0} : Finset (Fin n))ᶜ ({j, z0} : Finset (Fin n))ᶜ else 0) +
       (if i ≠ za ∧ j ≠ zb then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, za} : Finset (Fin n))ᶜ ({j, zb} : Finset (Fin n))ᶜ else 0) -
       (if i ≠ za ∧ j ≠ z0 then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, za} : Finset (Fin n))ᶜ ({j, z0} : Finset (Fin n))ᶜ else 0) -
       (if i ≠ z0 ∧ j ≠ zb then (denomD n : ℝ) ^ (n - 2) * subPerm (Xstar n) ({i, z0} : Finset (Fin n))ᶜ ({j, zb} : Finset (Fin n))ᶜ else 0)) := by
    intro i j
    rw [hsum2 z0 za h0a _ (fun r hr0 hra => Finset.sum_eq_zero fun c _ => by
          have hv : r.val ≠ 0 := fun h => hr0 (Fin.ext h); simp [basisV, hv, hra])]
    rw [hsum2 z0 zb h0b _ (fun c hc0 hcb => by have hv : c.val ≠ 0 := fun h => hc0 (Fin.ext h); simp [basisV, hv, hcb]),
        hsum2 z0 zb h0b _ (fun c hc0 hcb => by have hv : c.val ≠ 0 := fun h => hc0 (Fin.ext h); simp [basisV, hv, hcb])]
    have ha0' : a ≠ 0 := by omega
    have hb0' : b ≠ 0 := by omega
    have h00 : basisV n za zb z0 z0 = 1 := by unfold basisV; dsimp [z0, za, zb]; simp [Fin.ext_iff, ha0'.symm, hb0'.symm]
    have h0b' : basisV n za zb z0 zb = -1 := by unfold basisV; dsimp [z0, za, zb]; simp [Fin.ext_iff, ha0'.symm, hb0']
    have ha0_v : basisV n za zb za z0 = -1 := by unfold basisV; dsimp [z0, za, zb]; simp [Fin.ext_iff, ha0', hb0'.symm]
    have hab'' : basisV n za zb za zb = 1 := by unfold basisV; dsimp [z0, za, zb]; simp [ha0', hb0']
    rw [h00, h0b', ha0_v, hab'']; ring
  rw [collapseJ z0, collapseJ z1, collapseRC z0 z0, collapseRC z0 z2, collapseRC z1 z0, collapseRC z1 z2]
  have hv00 : basisV n z1 z2 z0 z0 = 1 := by unfold basisV; dsimp [z0, z1, z2]; simp
  have hv02 : basisV n z1 z2 z0 z2 = -1 := by unfold basisV; dsimp [z0, z1, z2]; simp
  have hv10 : basisV n z1 z2 z1 z0 = -1 := by unfold basisV; dsimp [z0, z1, z2]; simp
  have hv12 : basisV n z1 z2 z1 z2 = 1 := by unfold basisV; dsimp [z0, z1, z2]; simp
  rw [hv00, hv02, hv10, hv12]
  dsimp only [z0, z1, z2, za, zb]
  simp only [hterm 0 0 0 0 (by omega) (by omega) (by omega) (by omega),
             hterm 0 0 a b (by omega) (by omega) ha hb,
             hterm 0 0 a 0 (by omega) (by omega) ha (by omega),
             hterm 0 0 0 b (by omega) (by omega) (by omega) hb,
             hterm 0 2 0 0 (by omega) (by omega) (by omega) (by omega),
             hterm 0 2 a b (by omega) (by omega) ha hb,
             hterm 0 2 a 0 (by omega) (by omega) ha (by omega),
             hterm 0 2 0 b (by omega) (by omega) (by omega) hb,
             hterm 1 0 0 0 (by omega) (by omega) (by omega) (by omega),
             hterm 1 0 a b (by omega) (by omega) ha hb,
             hterm 1 0 a 0 (by omega) (by omega) ha (by omega),
             hterm 1 0 0 b (by omega) (by omega) (by omega) hb,
             hterm 1 2 0 0 (by omega) (by omega) (by omega) (by omega),
             hterm 1 2 a b (by omega) (by omega) ha hb,
             hterm 1 2 a 0 (by omega) (by omega) ha (by omega),
             hterm 1 2 0 b (by omega) (by omega) (by omega) hb]
  unfold L2PairInt
  have hstep : ∀ (acc : ℤ) (c : Bool) (w1 w2 t : ℤ),
      (if c = true then acc else acc + w1 * w2 * t) = acc + w1 * w2 * (if c = true then 0 else t) := by
    intro acc c w1 w2 t; cases c <;> simp
  simp only [foldlInt_eq, List.foldl_cons, List.foldl_nil, hstep]
  push_cast
  ring

/-- Exact integer 5-mode combination matching `modeEigen`. -/
def modeComb (m : ℕ) (A Bv C D E : ℤ) (idx : ℕ) : ℤ × ℕ :=
  let r : ℕ := m * (m - 1)
  match idx with
  | 0 =>
    let w : ℤ := r; let tau : ℤ := r; let ell : ℤ := 2 * r * (m - 1)
    let jv : ℤ := r * (m - 1); let z : ℤ := r * r
    (A * w + Bv * tau + C * (ell - 2 * w) + 2 * D * (jv - tau) + E * (z + w + tau - ell - 2 * jv),
     r + 2 * r * (m - 1) + r * r)
  | 1 =>
    let w : ℤ := 2 * (m - 2); let ell : ℤ := 2 * (m - 2) * (m - 2); let jv : ℤ := (m - 2) * (m - 2)
    (A * w + Bv * w + C * (ell - 2 * w) + 2 * D * (jv - w) + E * (w + w - ell - 2 * jv),
     2 * (m - 2) + 2 * (m - 2) * (m - 2))
  | 2 =>
    let w : ℤ := 2 * m; let tau : ℤ := -(2 * m); let ell : ℤ := 2 * m * m; let jv : ℤ := -(m * m)
    (A * w + Bv * tau + C * (ell - 2 * w) + 2 * D * (jv - tau) + E * (w + tau - ell - 2 * jv),
     2 * m + 2 * m * m)
  | 3 => (A - Bv - 2 * C + 2 * D, 1)
  | _ => (A + Bv - 2 * C - 2 * D + 2 * E, 1)

private lemma modeComb_pos {m : ℕ} (hm : 3 ≤ m) (A Bv C D E : ℤ) (idx : ℕ) :
    0 < (modeComb m A Bv C D E idx).2 := by
  match idx with
  | 0 =>
    change 0 < m * (m - 1) + 2 * (m * (m - 1)) * (m - 1) + m * (m - 1) * (m * (m - 1))
    have : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  | 1 =>
    change 0 < 2 * (m - 2) + 2 * (m - 2) * (m - 2)
    have : 0 < m - 2 := by omega
    nlinarith
  | 2 =>
    change 0 < 2 * m + 2 * m * m
    nlinarith
  | 3 => exact Nat.zero_lt_one
  | _ + 4 => exact Nat.zero_lt_one

private lemma modeComb_eq {n : ℕ} (hn : 4 ≤ n) (vals : ℝ × ℝ × ℝ × ℝ × ℝ)
    (A Bv C D E : ℤ) (sc : ℝ) (hsc : sc ≠ 0)
    (hvals : vals = ((A : ℝ) / sc, (Bv : ℝ) / sc, (C : ℝ) / sc, (D : ℝ) / sc, (E : ℝ) / sc))
    (idx : ℕ) :
    modeEigen n vals idx = ((modeComb (n - 1) A Bv C D E idx).1 : ℝ) / (sc * ((modeComb (n - 1) A Bv C D E idx).2 : ℝ)) := by
  set m := n - 1
  have hm3 : 3 ≤ m := by omega
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hvals]
  match idx with
  | 0 =>
    dsimp only [modeEigen, modeComb]; push_cast; rw [hm1_cast]
    have hd1 : ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) +
        2 * (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1)) * (((n - 1 : ℕ) : ℝ) - 1) +
        (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1)) ^ 2 ≠ 0 := by dsimp [m] at hmR; nlinarith
    have hd2 : sc * (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1) +
        2 * (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1)) * (((n - 1 : ℕ) : ℝ) - 1) +
        (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1)) * (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1))) ≠ 0 := by
      refine mul_ne_zero hsc ?_; dsimp [m] at hmR; nlinarith
    rw [div_eq_div_iff hd1 hd2]; field_simp [hsc]; ring
  | 1 =>
    dsimp only [modeEigen, modeComb]; push_cast; rw [hm2_cast]
    have hd1 : 2 * (((n - 1 : ℕ) : ℝ) - 2) + 2 * (((n - 1 : ℕ) : ℝ) - 2) ^ 2 + 0 ≠ 0 := by dsimp [m] at hmR; nlinarith
    have hd2 : sc * (2 * (((n - 1 : ℕ) : ℝ) - 2) + 2 * (((n - 1 : ℕ) : ℝ) - 2) * (((n - 1 : ℕ) : ℝ) - 2)) ≠ 0 := by
      refine mul_ne_zero hsc ?_; dsimp [m] at hmR; nlinarith
    rw [div_eq_div_iff hd1 hd2]; field_simp [hsc]; ring
  | 2 =>
    dsimp only [modeEigen, modeComb]; push_cast
    have hd1 : 2 * ((n - 1 : ℕ) : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 0 ≠ 0 := by dsimp [m] at hmR; nlinarith
    have hd2 : sc * (2 * ((n - 1 : ℕ) : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) ≠ 0 := by
      refine mul_ne_zero hsc ?_; dsimp [m] at hmR; nlinarith
    rw [div_eq_div_iff hd1 hd2]; field_simp [hsc]; ring
  | 3 =>
    dsimp only [modeEigen, modeComb]; push_cast; field_simp [hsc]; ring
  | _ + 4 =>
    dsimp only [modeEigen, modeComb]; push_cast; field_simp [hsc]; ring

def L2ModesQ (n : ℕ) : QPair × QPair :=
  let m := n - 1
  sNat (m * derFast m + (m - 1) * derFast (m - 1)) fun D =>
  sInt (L2PairInt n 1 2) fun A =>
  sInt (L2PairInt n 2 1) fun Bv =>
  sInt (L2PairInt n 1 3) fun C =>
  sInt (L2PairInt n 2 3) fun Dp =>
  sInt (if 5 ≤ n then L2PairInt n 3 4 else 0) fun E =>
  sNat (2 * n.factorial * D ^ (n - 2)) fun denBase =>
  sInt (n ^ n : ℕ) fun numSc =>
  let mkQ (idx : ℕ) : QPair :=
    let p := modeComb m A Bv C Dp E idx
    QPair.norm (p.1 * numSc) (denBase * p.2)
  seqQPair (mkQ 0) fun q0 => seqQPair (mkQ 1) fun q1 =>
  seqQPair (mkQ 2) fun q2 => seqQPair (mkQ 3) fun q3 =>
  seqQPair (((q0.qmin q1).qmin q2).qmin q3) fun qMin4 =>
  let qMin := if 5 ≤ n then seqQPair (mkQ 4) fun q4 => qMin4.qmin q4 else qMin4
  (qMin, q0)

def LkMaxQ (n k : ℕ) : QPair :=
  let m := n - 1
  let h := k - 1
  sNat (m * derFast m + (m - 1) * derFast (m - 1)) fun D =>
  seqVec8 (seqVec8 (seqVec8 sInt)) (buildH12 n k) fun H12 =>
  sInt (evalPairDP n k 3 1 2 H12) fun A =>
  sInt (evalPairDP n k 3 2 1 H12) fun Bv =>
  sInt (evalPairDP n k 4 1 3 H12) fun C =>
  sInt (evalPairDP n k 4 2 3 H12) fun Dp =>
  sInt (if 5 ≤ n then evalPairDP n k 5 3 4 H12 else 0) fun E =>
  sNat ((n.factorial * D ^ (n - k) * n ^ h * k) ^ 2) fun denBase =>
  sInt (n ^ (2 * n) : ℕ) fun numSc =>
  let mkQ (idx : ℕ) : QPair :=
    let p := modeComb m A Bv C Dp E idx
    QPair.norm (p.1 * numSc) (denBase * p.2)
  seqQPair (mkQ 0) fun q0 => seqQPair (mkQ 1) fun q1 =>
  seqQPair (mkQ 2) fun q2 => seqQPair (mkQ 3) fun q3 =>
  seqQPair (((q0.qmax q1).qmax q2).qmax q3) fun qMax4 =>
  if 5 ≤ n then seqQPair (mkQ 4) fun q4 => qMax4.qmax q4 else qMax4

private lemma L2ModesQ_sound {n : ℕ} (hn : 4 ≤ n) :
    let (gQ, c0Q) := L2ModesQ n
    gQ.Pos ∧ c0Q.Pos ∧
    c0Q.toReal = modeEigen n (fiveEdgeVals hn (L2SymBilin n)) 0 ∧
    ∀ idx < (if 5 ≤ n then 5 else 4), gQ.toReal ≤ modeEigen n (fiveEdgeVals hn (L2SymBilin n)) idx := by
  set m := n - 1
  have hD_eq : m * derFast m + (m - 1) * derFast (m - 1) = denomD n := by
    unfold denomD; rw [derFast_eq, derFast_eq, show m - 1 = n - 2 by omega]
  have hDpos : 0 < denomD n := denomD_pos hn
  have hdenB_pos : 0 < 2 * n.factorial * (denomD n) ^ (n - 2) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos n)) (pow_pos hDpos _)
  set A := L2PairInt n 1 2; set Bv := L2PairInt n 2 1
  set C := L2PairInt n 1 3; set Dp := L2PairInt n 2 3
  set E := if 5 ≤ n then L2PairInt n 3 4 else 0
  let sc : ℝ := 2 * alpha n * (denomD n : ℝ) ^ (n - 2)
  have hsc_ne : sc ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (alpha_pos (by omega)).ne') (pow_ne_zero _ (denomD_pos_real hn).ne')
  have hvals : fiveEdgeVals hn (L2SymBilin n) = ((A : ℝ) / sc, (Bv : ℝ) / sc, (C : ℝ) / sc, (Dp : ℝ) / sc, (E : ℝ) / sc) := by
    unfold fiveEdgeVals L2SymBilin; dsimp only
    have hA : L2Form n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) = (A : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact L2PairInt_eq hn (by decide) (by decide) (by omega) (by omega) (by decide)
    have hB : L2Form n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨1, by omega⟩) = (Bv : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact L2PairInt_eq hn (by decide) (by decide) (by omega) (by omega) (by decide)
    have hC : L2Form n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨3, by omega⟩) = (C : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact L2PairInt_eq hn (by decide) (by decide) (by omega) (by omega) (by decide)
    have hD : L2Form n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨3, by omega⟩) = (Dp : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact L2PairInt_eq hn (by decide) (by decide) (by omega) (by omega) (by decide)
    have hE : (if h5 : 5 ≤ n then L2Form n (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨3, by omega⟩ ⟨4, h5⟩) else 0) = (E : ℝ) / sc := by
      by_cases h5 : 5 ≤ n
      · rw [dif_pos h5]; dsimp only [E]; rw [if_pos h5]
        rw [eq_div_iff hsc_ne, mul_comm]; exact L2PairInt_eq hn (by decide) (by decide) (by omega) h5 (by decide)
      · rw [dif_neg h5]; dsimp only [E]; rw [if_neg h5]; simp
    rw [hA, hB, hC, hD, hE]
  let mkQ (idx : ℕ) : QPair :=
    let p := modeComb m A Bv C Dp E idx
    QPair.norm (p.1 * (n ^ n : ℕ)) (2 * n.factorial * (denomD n) ^ (n - 2) * p.2)
  have hmk_pos : ∀ idx, (mkQ idx).Pos := fun idx =>
    Nat.mul_pos hdenB_pos (modeComb_pos (by omega) A Bv C Dp E idx)
  have hmk_eq : ∀ idx, (mkQ idx).toReal = modeEigen n (fiveEdgeVals hn (L2SymBilin n)) idx := fun idx => by
    rw [modeComb_eq hn _ A Bv C Dp E sc hsc_ne hvals idx]
    dsimp only [mkQ, QPair.norm, QPair.toReal, sc, alpha]
    have hnn : ((n : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by exact_mod_cast (show n ≠ 0 by omega))
    have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hDp : (denomD n : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (denomD_pos_real hn).ne'
    have hmp : ((modeComb m A Bv C Dp E idx).2 : ℝ) ≠ 0 := by exact_mod_cast (modeComb_pos (by omega) A Bv C Dp E idx).ne'
    dsimp only [m] at hmp ⊢
    push_cast; field_simp [hnn, hnf, hDp, hmp]
  unfold L2ModesQ; simp only [sNat_eq, sInt_eq, seqQPair_eq]; rw [hD_eq]
  change (if 5 ≤ n then (((mkQ 0).qmin (mkQ 1)).qmin (mkQ 2)).qmin (mkQ 3) |>.qmin (mkQ 4)
          else (((mkQ 0).qmin (mkQ 1)).qmin (mkQ 2)).qmin (mkQ 3)).Pos ∧ (mkQ 0).Pos ∧ _ ∧ _
  have hq4_pos : ((((mkQ 0).qmin (mkQ 1)).qmin (mkQ 2)).qmin (mkQ 3)).Pos :=
    QPair.qmin_pos (QPair.qmin_pos (QPair.qmin_pos (hmk_pos 0) (hmk_pos 1)) (hmk_pos 2)) (hmk_pos 3)
  have hq4_le : ∀ idx < 4, ((((mkQ 0).qmin (mkQ 1)).qmin (mkQ 2)).qmin (mkQ 3)).toReal ≤ (mkQ idx).toReal := by
    intro idx hi
    rw [QPair.qmin_toReal (QPair.qmin_pos (QPair.qmin_pos (hmk_pos 0) (hmk_pos 1)) (hmk_pos 2)) (hmk_pos 3),
        QPair.qmin_toReal (QPair.qmin_pos (hmk_pos 0) (hmk_pos 1)) (hmk_pos 2),
        QPair.qmin_toReal (hmk_pos 0) (hmk_pos 1)]
    interval_cases idx <;> simp
  refine ⟨by split_ifs; exact QPair.qmin_pos hq4_pos (hmk_pos 4); exact hq4_pos, hmk_pos 0, hmk_eq 0, ?_⟩
  intro idx hidx
  rw [← hmk_eq idx]
  by_cases h5 : 5 ≤ n
  · rw [if_pos h5] at hidx ⊢
    rw [QPair.qmin_toReal hq4_pos (hmk_pos 4)]
    by_cases h4 : idx < 4
    · exact (min_le_left _ _).trans (hq4_le idx h4)
    · have : idx = 4 := by omega
      subst this; exact min_le_right _ _
  · rw [if_neg h5] at hidx ⊢; exact hq4_le idx hidx

private lemma LkMaxQ_sound {n k : ℕ} (hn4 : 4 ≤ n) (hn12 : n ≤ 12) (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hkn : k ≤ n) :
    (LkMaxQ n k).Pos ∧
    ∀ idx < (if 5 ≤ n then 5 else 4), modeEigen n (fiveEdgeVals hn4 (LkSymBilin n k)) idx ≤ (LkMaxQ n k).toReal := by
  set m := n - 1; set h := k - 1
  have hD_eq : m * derFast m + (m - 1) * derFast (m - 1) = denomD n := by
    unfold denomD; rw [derFast_eq, derFast_eq, show m - 1 = n - 2 by omega]
  have hDpos : 0 < denomD n := denomD_pos hn4
  have hdenB_pos : 0 < (n.factorial * (denomD n) ^ (n - k) * n ^ h * k) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos n) (pow_pos hDpos _))
      (pow_pos (by omega) h)) (by omega)) 2
  set H12 := buildH12 n k
  set A := evalPairDP n k 3 1 2 H12; set Bv := evalPairDP n k 3 2 1 H12
  set C := evalPairDP n k 4 1 3 H12; set Dp := evalPairDP n k 4 2 3 H12
  set E := if 5 ≤ n then evalPairDP n k 5 3 4 H12 else 0
  let sc : ℝ := (alpha n * (denomD n : ℝ) ^ (n - k) * (n : ℝ) ^ h * (k : ℝ)) ^ 2
  have hsc_ne : sc ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (alpha_pos (by omega)).ne'
    (pow_ne_zero _ (denomD_pos_real hn4).ne')) (pow_ne_zero _ (by exact_mod_cast (show n ≠ 0 by omega))))
    (by exact_mod_cast (show k ≠ 0 by omega)))
  have hvals : fiveEdgeVals hn4 (LkSymBilin n k) = ((A : ℝ) / sc, (Bv : ℝ) / sc, (C : ℝ) / sc, (Dp : ℝ) / sc, (E : ℝ) / sc) := by
    unfold fiveEdgeVals LkSymBilin; dsimp only
    have hA : LkForm n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) = (A : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact evalPairDP_sound hn4 hn12 hk3 hk8 hkn (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hB : LkForm n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨1, by omega⟩) = (Bv : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact evalPairDP_sound hn4 hn12 hk3 hk8 hkn (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hC : LkForm n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨1, by omega⟩ ⟨3, by omega⟩) = (C : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact evalPairDP_sound hn4 hn12 hk3 hk8 hkn (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hD : LkForm n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨2, by omega⟩ ⟨3, by omega⟩) = (Dp : ℝ) / sc := by
      rw [eq_div_iff hsc_ne, mul_comm]; exact evalPairDP_sound hn4 hn12 hk3 hk8 hkn (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hE : (if h5 : 5 ≤ n then LkForm n k (basisV n ⟨1, by omega⟩ ⟨2, by omega⟩) (basisV n ⟨3, by omega⟩ ⟨4, h5⟩) else 0) = (E : ℝ) / sc := by
      by_cases h5 : 5 ≤ n
      · rw [dif_pos h5]; dsimp only [E]; rw [if_pos h5]
        rw [eq_div_iff hsc_ne, mul_comm]; exact evalPairDP_sound hn4 hn12 hk3 hk8 hkn (by decide) (by decide) h5 (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [dif_neg h5]; dsimp only [E]; rw [if_neg h5]; simp
    rw [hA, hB, hC, hD, hE]
  let mkQ (idx : ℕ) : QPair :=
    let p := modeComb m A Bv C Dp E idx
    QPair.norm (p.1 * (n ^ (2 * n) : ℕ)) ((n.factorial * (denomD n) ^ (n - k) * n ^ h * k) ^ 2 * p.2)
  have hmk_pos : ∀ idx, (mkQ idx).Pos := fun idx =>
    Nat.mul_pos hdenB_pos (modeComb_pos (by omega) A Bv C Dp E idx)
  have hmk_eq : ∀ idx, (mkQ idx).toReal = modeEigen n (fiveEdgeVals hn4 (LkSymBilin n k)) idx := fun idx => by
    rw [modeComb_eq hn4 _ A Bv C Dp E sc hsc_ne hvals idx]
    dsimp only [mkQ, QPair.norm, QPair.toReal, sc, alpha]
    have hnn : ((n : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by exact_mod_cast (show n ≠ 0 by omega))
    have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hDp : (denomD n : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (denomD_pos_real hn4).ne'
    have hnh : (n : ℝ) ^ h ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show n ≠ 0 by omega))
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hmp : ((modeComb m A Bv C Dp E idx).2 : ℝ) ≠ 0 := by exact_mod_cast (modeComb_pos (by omega) A Bv C Dp E idx).ne'
    have hpow2 : ((n : ℝ) ^ (2 * n)) = ((n : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    dsimp only [m] at hmp ⊢
    push_cast; rw [hpow2]; field_simp [hnn, hnf, hDp, hnh, hkR, hmp]
  unfold LkMaxQ; simp only [seqVec8_eq _ (seqVec8_eq _ (seqVec8_eq _ sInt_eq)), sNat_eq, sInt_eq, seqQPair_eq]; rw [hD_eq]
  change (if 5 ≤ n then ((((mkQ 0).qmax (mkQ 1)).qmax (mkQ 2)).qmax (mkQ 3)).qmax (mkQ 4)
          else (((mkQ 0).qmax (mkQ 1)).qmax (mkQ 2)).qmax (mkQ 3)).Pos ∧ _
  have hq4_pos : ((((mkQ 0).qmax (mkQ 1)).qmax (mkQ 2)).qmax (mkQ 3)).Pos :=
    QPair.qmax_pos (QPair.qmax_pos (QPair.qmax_pos (hmk_pos 0) (hmk_pos 1)) (hmk_pos 2)) (hmk_pos 3)
  have hq4_ge : ∀ idx < 4, (mkQ idx).toReal ≤ ((((mkQ 0).qmax (mkQ 1)).qmax (mkQ 2)).qmax (mkQ 3)).toReal := by
    intro idx hi
    rw [QPair.qmax_toReal (QPair.qmax_pos (QPair.qmax_pos (hmk_pos 0) (hmk_pos 1)) (hmk_pos 2)) (hmk_pos 3),
        QPair.qmax_toReal (QPair.qmax_pos (hmk_pos 0) (hmk_pos 1)) (hmk_pos 2),
        QPair.qmax_toReal (hmk_pos 0) (hmk_pos 1)]
    interval_cases idx <;> simp
  refine ⟨by split_ifs; exact QPair.qmax_pos hq4_pos (hmk_pos 4); exact hq4_pos, ?_⟩
  intro idx hidx
  rw [← hmk_eq idx]
  by_cases h5 : 5 ≤ n
  · rw [if_pos h5] at hidx ⊢
    rw [QPair.qmax_toReal hq4_pos (hmk_pos 4)]
    by_cases h4 : idx < 4
    · exact (hq4_ge idx h4).trans (le_max_left _ _)
    · have : idx = 4 := by omega
      subst this; exact le_max_right _ _
  · rw [if_neg h5] at hidx ⊢; exact hq4_ge idx hidx

/-- Exact integer `r! * ckVal n r`. -/
def ckInt (n r : ℕ) : ℤ :=
  sumIccZ 0 r fun t =>
    ((n ^ t * descFact r (r - t) * combFast (n - t) (r - t) : ℕ) : ℤ) * (if (r - t) % 2 == 0 then 1 else -1)

private lemma ckInt_eq {n r : ℕ} (hn : 0 < n) (hrn : r ≤ n) :
    ckVal n r = (ckInt n r : ℝ) / (r.factorial : ℝ) := by
  rw [ckVal_eq_sum hn hrn]
  unfold ckInt; rw [sumIccZ_eq, Finset.sum_div]
  have hIcc : Finset.Icc 0 r = Finset.range (r + 1) := by ext t; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc]
  have hrf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  refine Finset.sum_congr rfl fun t ht => ?_
  have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have htf : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hdf : descFact r (r - t) * t.factorial = r.factorial := by
    have h := descFact_mul_factorial (Nat.sub_le r t)
    rwa [Nat.sub_sub_self htr] at h
  have hdfR : (descFact r (r - t) : ℝ) * (t.factorial : ℝ) = (r.factorial : ℝ) := by exact_mod_cast hdf
  have hsgn : ((if (r - t) % 2 == 0 then (1 : ℤ) else -1 : ℤ) : ℝ) = (-1 : ℝ) ^ (r - t) := by
    rcases Nat.even_or_odd (r - t) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hm : (r - t) % 2 = 0 := by omega
      rw [hm]; simp; rw [hq, ← two_mul, pow_mul]; norm_num
    · have hm : (r - t) % 2 = 1 := by omega
      rw [hm]; simp; rw [hq, pow_succ, pow_mul]; norm_num
  rw [combFast_eq, Int.cast_mul, hsgn]; push_cast
  rw [eq_div_iff hrf, ← hdfR]
  field_simp [htf]

/-- Integer upper bound `slotNum n j` at precision `10^6` for the degree-`j` slot coefficient. -/
def slotNum (n j : ℕ) : ℕ :=
  let m := n - 1
  sNat (m * derFast m + (m - 1) * derFast (m - 1)) fun D =>
  sNat (derFast m + derFast (m - 1)) fun Bp =>
  foldlNat (fun acc d =>
    sNat (j + d) fun r =>
    sNat ((ckInt n r).toNat * combFast r j * Bp ^ d * 1000000) fun num =>
    sNat (m * r.factorial * D ^ d) fun den =>
    acc + (num + den - 1) / den) 0 (List.range (n - j + 1))

private lemma slotNum_spec {n j : ℕ} (hn : 4 ≤ n) (hj : j ≤ n) :
    ∑ r ∈ Finset.Icc j n, (ckVal n r / ((n - 1 : ℕ) : ℝ)) * (r.choose j : ℝ) * (bStar n) ^ (r - j) ≤
      (slotNum n j : ℝ) / 1000000 := by
  set m := n - 1
  have hD_eq : m * derFast m + (m - 1) * derFast (m - 1) = denomD n := by
    unfold denomD; rw [derFast_eq, derFast_eq, show m - 1 = n - 2 by omega]
  have hBp_eq : derFast m + derFast (m - 1) = numDerangements (n - 1) + numDerangements (n - 2) := by
    rw [derFast_eq, derFast_eq, show m - 1 = n - 2 by omega]
  have hfold : ∀ (L : List ℕ) (s : ℕ) (f : ℕ → ℕ),
      L.foldl (fun acc d => acc + f d) s = s + (L.map f).sum := by
    intro L; induction L with
    | nil => intro s _; simp
    | cons d ds ih => intro s f; simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
  unfold slotNum; simp only [sNat_eq]; rw [foldlNat_eq, hD_eq, hBp_eq]
  rw [hfold (List.range (n - j + 1)) 0]
  rw [zero_add]
  have hrange : ∀ len : ℕ, ∀ f : ℕ → ℕ, (((List.range len).map f).sum : ℝ) = ∑ d ∈ Finset.range len, (f d : ℝ) := by
    intro len f; induction len with
    | zero => simp
    | succ len ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                         Finset.sum_range_succ, Nat.cast_add, ih]
  rw [hrange, Finset.sum_div]
  have hbij : ∑ r ∈ Finset.Icc j n, (ckVal n r / (m : ℝ)) * (r.choose j : ℝ) * (bStar n) ^ (r - j) =
      ∑ d ∈ Finset.range (n - j + 1), (ckVal n (j + d) / (m : ℝ)) * ((j + d).choose j : ℝ) * (bStar n) ^ d := by
    refine Finset.sum_bij (fun r _ => r - j)
      (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ h1 r₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
      (fun d hd => ⟨j + d, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hd; omega), Nat.add_sub_cancel_left j d⟩)
      (fun r hr => by have := Finset.mem_Icc.mp hr; rw [Nat.add_sub_cancel' this.1])
  rw [hbij]
  refine Finset.sum_le_sum fun d hd => ?_
  have hrn : j + d ≤ n := by have := Finset.mem_range.mp hd; omega
  have hck_nn : 0 ≤ ckVal n (j + d) := ckVal_nonneg n (j + d)
  have hck_eq := ckInt_eq (by omega) hrn
  have hci_nn : 0 ≤ ckInt n (j + d) := by
    have hrf : (0 : ℝ) < ((j + d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + d)
    have h1 : (0 : ℝ) ≤ (ckInt n (j + d) : ℝ) := by rw [hck_eq, div_nonneg_iff] at hck_nn; rcases hck_nn with ⟨h, _⟩ | ⟨_, h⟩; exact h; linarith
    exact_mod_cast h1
  have htoNat : (((ckInt n (j + d)).toNat : ℕ) : ℝ) = (ckInt n (j + d) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hci_nn
  set num := (ckInt n (j + d)).toNat * combFast (j + d) j * (numDerangements (n - 1) + numDerangements (n - 2)) ^ d * 1000000
  set den := m * (j + d).factorial * (denomD n) ^ d
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (pow_pos (denomD_pos hn) d)
  have hceil : (num : ℝ) / (den : ℝ) ≤ (((num + den - 1) / den : ℕ) : ℝ) := by
    have hnat : num ≤ ((num + den - 1) / den) * den := by
      have hdiv := Nat.div_add_mod (num + den - 1) den
      have hmod := Nat.mod_lt (num + den - 1) hden_pos
      rw [mul_comm] at hdiv; omega
    rw [div_le_iff₀ (by exact_mod_cast hden_pos)]; exact_mod_cast hnat
  have hle : (num : ℝ) / ((den : ℝ) * 1000000) ≤ (((num + den - 1) / den : ℕ) : ℝ) / 1000000 := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hceil (by norm_num)
  refine le_trans (le_of_eq ?_) hle
  rw [hck_eq]; unfold bStar; rw [div_pow]
  dsimp only [num, den]; rw [combFast_eq]; push_cast; rw [htoNat]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hrf : ((j + d).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j + d)
  have hDp : (denomD n : ℝ) ^ d ≠ 0 := pow_ne_zero d (denomD_pos_real hn).ne'
  field_simp [hmR, hrf, hDp]

/-- Exact rational `(innerRadius n)^2` for `4 ≤ n ≤ 20`. -/
def innerRadSqQ (n : ℕ) : QPair :=
  match n with
  | 4 => QPair.norm (543 * 543) (1000 * 1000)
  | 5 => QPair.norm (51 * 51) (100 * 100)
  | 6 => QPair.norm (48 * 48) (100 * 100)
  | 7 => QPair.norm (45 * 45) (100 * 100)
  | 8 => QPair.norm (43 * 43) (100 * 100)
  | 9 => QPair.norm (41 * 41) (100 * 100)
  | 10 => QPair.norm (40 * 40) (100 * 100)
  | 11 => QPair.norm (39 * 39) (100 * 100)
  | _ => QPair.norm (27 * 27) (25 * 25 * (n - 1))

private lemma innerRadSqQ_eq {n : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20) :
    (innerRadSqQ n).Pos ∧ (innerRadSqQ n).toReal = (innerRadius n) ^ 2 := by
  by_cases h11 : n ≤ 11
  · unfold innerRadius innerRadSqQ; rw [if_pos h11]
    interval_cases n <;> exact ⟨by dsimp [QPair.Pos, QPair.norm]; decide, by unfold outerRadiusQ QPair.norm QPair.toReal; norm_num⟩
  · have hmatch : innerRadSqQ n = QPair.norm (27 * 27) (25 * 25 * (n - 1)) := by
      unfold innerRadSqQ; interval_cases n <;> first | omega | rfl
    rw [hmatch]; unfold innerRadius; rw [if_neg h11]
    have hm_pos : 0 < n - 1 := by omega
    refine ⟨Nat.mul_pos (by decide) hm_pos, ?_⟩
    unfold QPair.norm QPair.toReal
    have hmR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm_pos
    rw [div_pow, mul_pow, Real.sq_sqrt hmR.le]; push_cast; ring

private def bitLenAuxFast : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, x, acc =>
    sNat x fun x => sNat acc fun acc =>
    if x == 0 then acc
    else if x >= 18446744073709551616 then bitLenAuxFast f (x / 18446744073709551616) (acc + 64)
    else if x >= 65536 then bitLenAuxFast f (x / 65536) (acc + 16)
    else bitLenAuxFast f (x / 2) (acc + 1)

private lemma bitLenAuxFast_eq (f x acc : ℕ) : bitLenAuxFast f x acc = bitLenAux f x acc := by
  induction f generalizing x acc with
  | zero => rfl
  | succ f ih =>
    unfold bitLenAuxFast bitLenAux
    simp only [sNat_eq]
    split_ifs <;> first | rfl | exact ih _ _

private def newtonStepFast : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, x, g =>
    if g == 0 then 0
    else
      sNat ((g + x / g) / 2) fun g' =>
      if g' >= g then g else newtonStepFast f x g'

private lemma newtonStepFast_eq (f x g : ℕ) : newtonStepFast f x g = newtonStep f x g := by
  induction f generalizing g with
  | zero => rfl
  | succ f ih =>
    unfold newtonStepFast newtonStep
    split_ifs
    · rfl
    · simp only [sNat_eq]
      split_ifs
      · rfl
      · exact ih _

private def fastSqrtFast (x : ℕ) : ℕ :=
  sNat x fun x =>
  if x ≤ 1 then x
  else
    sNat (bitLenAuxFast 40 x 0) fun bl =>
    sNat (2 ^ ((bl + 1) / 2)) fun g0 =>
    newtonStepFast 30 x g0

private lemma fastSqrtFast_eq (x : ℕ) : fastSqrtFast x = fastSqrt x := by
  unfold fastSqrtFast fastSqrt; simp only [sNat_eq, bitLenAuxFast_eq, newtonStepFast_eq]

private def upperSqrtNumFast (q : QPair) (prec : ℕ) : ℕ :=
  seqQPair q fun q' =>
  if q'.n ≤ 0 then 0
  else
    sNat (q'.n.natAbs * prec * prec) fun num =>
    sNat q'.d fun den =>
    sNat (fastSqrtFast ((num + den - 1) / den)) fun t0 =>
    if num ≤ t0 * t0 * den then t0
    else if num ≤ (t0 + 1) * (t0 + 1) * den then t0 + 1
    else num + 1

private lemma upperSqrtNumFast_eq (q : QPair) (prec : ℕ) :
    upperSqrtNumFast q prec = upperSqrtNum q prec := by
  unfold upperSqrtNumFast upperSqrtNum; simp only [seqQPair_eq, sNat_eq, fastSqrtFast_eq]

private lemma upperSqrtNumFast_spec {q : QPair} (hq : q.Pos) (hnn : 0 ≤ q.toReal) {prec : ℕ} (hp : 0 < prec) :
    Real.sqrt q.toReal ≤ (upperSqrtNumFast q prec : ℝ) / (prec : ℝ) := by
  rw [upperSqrtNumFast_eq]; exact upperSqrtNum_spec hq hnn hp

/-- Precision-`10^6` integer upper bound `sNum n` on `s = √(frobNormSq (X - Xstar n))`. -/
def sNumOf (n : ℕ) : ℕ :=
  let m := n - 1
  sNat (m * derFast m + (m - 1) * derFast (m - 1)) fun D =>
  seqQPair (QPair.norm (((m - 1) * derFast (m - 1) : ℕ) : ℤ) D) fun tQ =>
  seqQPair (QPair.norm ((m * m + m - 1 : ℕ) : ℤ) (m * (m - 1))) fun betaQ =>
  seqQPair (QPair.norm ((m - 1 : ℕ) : ℤ) (m * m + m - 1)) fun t0Q =>
  seqQPair ((QPair.norm 1 m).sub (betaQ.mul (t0Q.pow 2))) fun qQ =>
  seqQPair (betaQ.mul ((tQ.sub t0Q).pow 2)) fun dSqQ =>
  upperSqrtNumFast ((innerRadSqQ n).sub qQ) 1000000 + upperSqrtNumFast dSqQ 1000000

def kmaxOf (n : ℕ) : ℕ :=
  match n with
  | 4 => 4 | 5 => 4 | 6 => 5 | 7 => 5 | 8 => 6 | 9 => 6 | 10 => 7 | 11 => 8 | 12 => 3 | _ => 2

def termBoundNum (n j : ℕ) : ℕ :=
  if j ≤ kmaxOf n then upperSqrtNumFast (LkMaxQ n j) 1000000
  else slotNum n j

def innerLossNum (n : ℕ) : ℕ :=
  sNat (sNumOf n) fun sN =>
  foldlNat (fun acc d =>
    let j := d + 3
    sNat (termBoundNum n j) fun bN =>
    sNat (1000000 ^ (j - 2)) fun pp =>
    acc + (bN * sN ^ (j - 2) + pp - 1) / pp) 0 (List.range (n - 2))

def checkInner (n : ℕ) : Bool :=
  let (gQ, c0Q) := L2ModesQ n
  seqQPair gQ fun gQ => seqQPair c0Q fun c0Q =>
  seqQPair (QPair.norm (innerLossNum n : ℤ) 1000000) fun lossQ =>
  if n == 4 then
    sNat (upperSqrtNumFast (LkMaxQ 4 3) 1000000) fun M3n =>
    sNat (upperSqrtNumFast (LkMaxQ 4 4) 1000000) fun M4n =>
    let lSmall := (M3n + 4) / 5 + (M4n + 24) / 25
    let lSmallQ := QPair.norm (lSmall : ℤ) 1000000
    let boostQ := gQ.add ((c0Q.sub gQ).mul (QPair.norm 49 100))
    lSmallQ.lt gQ && lossQ.lt boostQ
  else
    lossQ.lt gQ

private lemma checkInner_4_7 : (checkInner 4 && checkInner 5 && checkInner 6 && checkInner 7) = true := by decide +kernel
private lemma checkInner_8 : checkInner 8 = true := by decide +kernel
private lemma checkInner_9 : checkInner 9 = true := by decide +kernel
private lemma checkInner_10 : checkInner 10 = true := by decide +kernel
private lemma checkInner_11 : checkInner 11 = true := by decide +kernel
private lemma checkInner_12_20 : (List.range 9).all (fun i => checkInner (12 + i)) = true := by decide +kernel

private lemma checkInner_all_4_20 {n : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20) : checkInner n = true := by
  by_cases h7 : n ≤ 7
  · have h := checkInner_4_7; simp only [Bool.and_eq_true] at h
    rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · by_cases h11 : n ≤ 11
    · rcases (by omega : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11) with rfl | rfl | rfl | rfl
      · exact checkInner_8
      · exact checkInner_9
      · exact checkInner_10
      · exact checkInner_11
    · have h := List.all_eq_true.mp checkInner_12_20 (n - 12) (List.mem_range.mpr (by omega))
      rwa [show 12 + (n - 12) = n by omega] at h

/-! ### 6. Inner comparison for `4 ≤ n ≤ 20` and unified `inner_comparison` (`n ≥ 4`) -/

private lemma kmaxOf_eq_two {n : ℕ} (h13 : 13 ≤ n) (h20 : n ≤ 20) : kmaxOf n = 2 := by
  interval_cases n <;> rfl

private lemma kmaxOf_le_eight {n : ℕ} (h4 : 4 ≤ n) (h20 : n ≤ 20) : kmaxOf n ≤ 8 := by
  interval_cases n <;> decide

private lemma inner_s_bound {n : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : InFace X) (hR : frobNormSq (X - uniformMat n) ≤ (innerRadius n) ^ 2) :
    Real.sqrt (frobNormSq (X - Xstar n)) ≤ (sNumOf n : ℝ) / 1000000 := by
  have hproj := frob_sub_Xstar_le_S hn4 hX hR
  dsimp only at hproj
  rcases hproj with ⟨hq_le, hs_le⟩
  rcases innerRadSqQ_eq hn4 hn20 with ⟨hRsq_pos, hRsq_eq⟩
  set m := n - 1
  have hm3 : 3 ≤ m := by omega
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hD_eq : m * derFast m + (m - 1) * derFast (m - 1) = denomD n := by
    unfold denomD; rw [derFast_eq, derFast_eq, show m - 1 = n - 2 by omega]
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden_cast : ((m * m + m - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 + (m : ℝ) - 1 := by
    have h1 : 1 ≤ m * m + m := by nlinarith [hm3]
    rw [Nat.cast_sub h1]; push_cast; ring
  let tQ := QPair.norm (((m - 1) * derFast (m - 1) : ℕ) : ℤ) (denomD n)
  let betaQ := QPair.norm ((m * m + m - 1 : ℕ) : ℤ) (m * (m - 1))
  let t0Q := QPair.norm ((m - 1 : ℕ) : ℤ) (m * m + m - 1)
  let qQ := (QPair.norm 1 m).sub (betaQ.mul (t0Q.pow 2))
  let dSqQ := betaQ.mul ((tQ.sub t0Q).pow 2)
  have hm_pos : (QPair.norm 1 m).Pos := by dsimp [QPair.norm, QPair.Pos]; omega
  have htQ_pos : tQ.Pos := denomD_pos hn4
  have hbetaQ_pos : betaQ.Pos := Nat.mul_pos (by omega) (by omega)
  have ht0Q_pos : t0Q.Pos := by
    dsimp [t0Q, QPair.norm, QPair.Pos]
    have : 2 ≤ m * m + m := by nlinarith [hm3]
    omega
  have hqQ_pos : qQ.Pos := QPair.sub_pos hm_pos (QPair.mul_pos hbetaQ_pos (QPair.pow_pos ht0Q_pos 2))
  have hdSqQ_pos : dSqQ.Pos := QPair.mul_pos hbetaQ_pos (QPair.pow_pos (QPair.sub_pos htQ_pos ht0Q_pos) 2)
  have htQ_eq : tQ.toReal = tStar n := by
    dsimp [tQ, QPair.norm, QPair.toReal]; unfold tStar
    rw [derFast_eq, show n - 2 = m - 1 by omega]; push_cast; rfl
  have hbetaQ_eq : betaQ.toReal = ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    dsimp [betaQ, QPair.norm, QPair.toReal]; push_cast; rw [hden_cast, hm1_cast]
  have ht0Q_eq : t0Q.toReal = ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
    dsimp [t0Q, QPair.norm, QPair.toReal]; push_cast; rw [hden_cast, hm1_cast]
  have hqQ_eq : qQ.toReal = 1 / (m : ℝ) - (((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1))) *
      (((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1)) ^ 2 := by
    dsimp [qQ]
    rw [QPair.sub_toReal hm_pos (QPair.mul_pos hbetaQ_pos (QPair.pow_pos ht0Q_pos 2)),
        QPair.mul_toReal hbetaQ_pos (QPair.pow_pos ht0Q_pos 2), QPair.pow_toReal, hbetaQ_eq, ht0Q_eq]
    simp [QPair.norm, QPair.toReal]
  have hdSqQ_eq : dSqQ.toReal = (((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1))) *
      (tStar n - ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1)) ^ 2 := by
    dsimp [dSqQ]
    rw [QPair.mul_toReal hbetaQ_pos (QPair.pow_pos (QPair.sub_pos htQ_pos ht0Q_pos) 2),
        QPair.pow_toReal, QPair.sub_toReal htQ_pos ht0Q_pos, hbetaQ_eq, htQ_eq, ht0Q_eq]
  have hbeta_nn : 0 ≤ ((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) :=
    div_nonneg (by nlinarith [hmR]) (by nlinarith [hmR])
  have h1 := upperSqrtNumFast_spec (QPair.sub_pos hRsq_pos hqQ_pos) (by
    rw [QPair.sub_toReal hRsq_pos hqQ_pos, hRsq_eq, hqQ_eq]; linarith) (prec := 1000000) (by decide)
  have h2 := upperSqrtNumFast_spec hdSqQ_pos (by
    rw [hdSqQ_eq]; exact mul_nonneg hbeta_nn (sq_nonneg _)) (prec := 1000000) (by decide)
  rw [QPair.sub_toReal hRsq_pos hqQ_pos, hRsq_eq, hqQ_eq] at h1
  have h2' : Real.sqrt (((m : ℝ) ^ 2 + (m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1))) *
      |tStar n - ((m : ℝ) - 1) / ((m : ℝ) ^ 2 + (m : ℝ) - 1)| = Real.sqrt dSqQ.toReal := by
    rw [hdSqQ_eq, Real.sqrt_mul hbeta_nn, Real.sqrt_sq_eq_abs]
  have hsN_eq : (sNumOf n : ℝ) / 1000000 =
      (upperSqrtNumFast ((innerRadSqQ n).sub qQ) 1000000 : ℝ) / 1000000 +
      (upperSqrtNumFast dSqQ 1000000 : ℝ) / 1000000 := by
    unfold sNumOf; simp only [sNat_eq, seqQPair_eq]
    rw [show (n - 1) * derFast (n - 1) + (n - 1 - 1) * derFast (n - 1 - 1) = denomD n from hD_eq,
        Nat.cast_add, add_div]
  rw [hsN_eq]; linarith [hs_le, h1, h2, h2']

private lemma inner_term_bound {n : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : InTangent Δ) (hs_pos : 0 < Real.sqrt (frobNormSq Δ)) {j : ℕ} (hj : j ∈ Finset.Icc 3 n) :
    |taylorTerm n j Δ| ≤ ((termBoundNum n j : ℝ) / 1000000) * (Real.sqrt (frobNormSq Δ)) ^ j := by
  set s := Real.sqrt (frobNormSq Δ)
  have hs_sq : s ^ 2 = frobNormSq Δ := Real.sq_sqrt (frobNormSq_nonneg Δ)
  have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  unfold termBoundNum
  by_cases hkm : j ≤ kmaxOf n
  · rw [if_pos hkm]
    have hn12 : n ≤ 12 := by
      by_contra h; push Not at h
      have hkm2 : kmaxOf n = 2 := kmaxOf_eq_two (by omega) hn20
      omega
    have hj8 : j ≤ 8 := hkm.trans (kmaxOf_le_eight hn4 hn20)
    rcases abs_taylorTerm_le_Lk hn4 hj3 hjn hΔ.1 with ⟨hLk_nn, hLk_cs⟩
    rcases LkMaxQ_sound hn4 hn12 hj3 hj8 hjn with ⟨hQpos, hQge⟩
    have hLk_ub : LkForm n j Δ Δ ≤ (LkMaxQ n j).toReal * s ^ 2 := by
      rw [hs_sq]; exact SymBilin.fiveMode_upper hn4 (LkSymBilin n j) hQge hΔ
    have hQnn : 0 ≤ (LkMaxQ n j).toReal := by
      have : 0 ≤ (LkMaxQ n j).toReal * s ^ 2 := hLk_nn.trans hLk_ub
      exact nonneg_of_mul_nonneg_left this (pow_pos hs_pos 2)
    have hsqrt_le : Real.sqrt (LkForm n j Δ Δ) ≤ ((upperSqrtNumFast (LkMaxQ n j) 1000000 : ℝ) / 1000000) * s := by
      calc Real.sqrt (LkForm n j Δ Δ)
          ≤ Real.sqrt ((LkMaxQ n j).toReal * s ^ 2) := Real.sqrt_le_sqrt hLk_ub
        _ = Real.sqrt (LkMaxQ n j).toReal * s := by rw [Real.sqrt_mul hQnn, Real.sqrt_sq hs_pos.le]
        _ ≤ ((upperSqrtNumFast (LkMaxQ n j) 1000000 : ℝ) / 1000000) * s :=
            mul_le_mul_of_nonneg_right (upperSqrtNumFast_spec hQpos hQnn (by decide)) hs_pos.le
    calc |taylorTerm n j Δ|
        ≤ Real.sqrt (LkForm n j Δ Δ) * s ^ (j - 1) := hLk_cs
      _ ≤ (((upperSqrtNumFast (LkMaxQ n j) 1000000 : ℝ) / 1000000) * s) * s ^ (j - 1) :=
          mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg hs_pos.le _)
      _ = ((upperSqrtNumFast (LkMaxQ n j) 1000000 : ℝ) / 1000000) * s ^ j := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · rw [if_neg hkm]
    have hslot := abs_taylorTerm_le_slot hn4 (by omega : 2 ≤ j) hΔ.1
    have hnum := slotNum_spec hn4 hjn
    calc |taylorTerm n j Δ|
        ≤ s ^ j * ∑ r ∈ Finset.Icc j n, (ckVal n r / ((n - 1 : ℕ) : ℝ)) * (r.choose j : ℝ) * (bStar n) ^ (r - j) := hslot
      _ ≤ s ^ j * ((slotNum n j : ℝ) / 1000000) := mul_le_mul_of_nonneg_left hnum (pow_nonneg hs_pos.le j)
      _ = ((slotNum n j : ℝ) / 1000000) * s ^ j := mul_comm _ _

private lemma inner_loss_bound {n : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20) {Δ : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : InTangent Δ) (hs_pos : 0 < Real.sqrt (frobNormSq Δ))
    (hs_bound : Real.sqrt (frobNormSq Δ) ≤ (sNumOf n : ℝ) / 1000000) :
    |∑ j ∈ Finset.Icc 3 n, taylorTerm n j Δ| ≤ ((innerLossNum n : ℝ) / 1000000) * (Real.sqrt (frobNormSq Δ)) ^ 2 := by
  set s := Real.sqrt (frobNormSq Δ)
  have hfold : ∀ (L : List ℕ) (acc0 : ℕ) (f : ℕ → ℕ),
      L.foldl (fun acc d => acc + f d) acc0 = acc0 + (L.map f).sum := by
    intro L; induction L with
    | nil => intro a _; simp
    | cons d ds ih => intro a f; simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
  have hrange : ∀ len : ℕ, ∀ f : ℕ → ℕ, (((List.range len).map f).sum : ℝ) = ∑ d ∈ Finset.range len, (f d : ℝ) := by
    intro len f; induction len with
    | zero => simp
    | succ len ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                         Finset.sum_range_succ, Nat.cast_add, ih]
  unfold innerLossNum; simp only [sNat_eq]
  rw [foldlNat_eq, hfold, zero_add, hrange, Finset.sum_div, Finset.sum_mul]
  have hbij : ∑ j ∈ Finset.Icc 3 n, |taylorTerm n j Δ| =
      ∑ d ∈ Finset.range (n - 2), |taylorTerm n (d + 3) Δ| := by
    refine Finset.sum_bij (fun j _ => j - 3)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
      (fun d hd => ⟨d + 3, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hd; omega), Nat.add_sub_cancel d 3⟩)
      (fun j hj => by have := Finset.mem_Icc.mp hj; rw [Nat.sub_add_cancel this.1])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [hbij]
  refine Finset.sum_le_sum fun d hd => ?_
  have hj_mem : d + 3 ∈ Finset.Icc 3 n := Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hd; omega)
  have h1 := inner_term_bound hn4 hn20 hΔ hs_pos hj_mem
  have hspow : s ^ (d + 3) = s ^ (d + 3 - 2) * s ^ 2 := by rw [← pow_add, show d + 3 - 2 + 2 = d + 3 by omega]
  have hs_pow_le : s ^ (d + 3 - 2) ≤ ((sNumOf n : ℝ) / 1000000) ^ (d + 3 - 2) :=
    pow_le_pow_left₀ hs_pos.le hs_bound _
  set pp : ℕ := 1000000 ^ (d + 3 - 2)
  have hpp_pos : 0 < pp := pow_pos (by decide) _
  have hceil : ((termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) : ℕ) : ℝ) / (pp : ℝ) ≤
      (((termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) + pp - 1) / pp : ℕ) : ℝ) := by
    have hnat : termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) ≤
        ((termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) + pp - 1) / pp) * pp := by
      have hdiv := Nat.div_add_mod (termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) + pp - 1) pp
      have hmod := Nat.mod_lt (termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) + pp - 1) hpp_pos
      rw [mul_comm] at hdiv; omega
    rw [div_le_iff₀ (by exact_mod_cast hpp_pos)]; exact_mod_cast hnat
  calc |taylorTerm n (d + 3) Δ|
      ≤ ((termBoundNum n (d + 3) : ℝ) / 1000000) * (s ^ (d + 3 - 2) * s ^ 2) := by rwa [← hspow]
    _ ≤ ((termBoundNum n (d + 3) : ℝ) / 1000000) * (((sNumOf n : ℝ) / 1000000) ^ (d + 3 - 2) * s ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_pow_le (sq_nonneg s)) (by positivity)
    _ = (((termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) : ℕ) : ℝ) / (pp : ℝ) / 1000000) * s ^ 2 := by
        dsimp [pp]; rw [div_pow]; push_cast; ring
    _ ≤ (((termBoundNum n (d + 3) * (sNumOf n) ^ (d + 3 - 2) + pp - 1) / pp : ℕ) : ℝ) / 1000000 * s ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hceil (by norm_num)) (sq_nonneg s)

private lemma n4_small_tail_bound (M3n M4n : ℕ) {s t3 t4 : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 5)
    (h3 : |t3| ≤ ((M3n : ℝ) / 1000000) * s ^ 3) (h4 : |t4| ≤ ((M4n : ℝ) / 1000000) * s ^ 4) :
    |t3 + t4| ≤ ((((M3n + 4) / 5 + (M4n + 24) / 25 : ℕ) : ℝ) / 1000000) * s ^ 2 := by
  have hc3 : (M3n : ℝ) / 5 ≤ (((M3n + 4) / 5 : ℕ) : ℝ) := by
    have hnat : M3n ≤ ((M3n + 4) / 5) * 5 := by
      have hdiv := Nat.div_add_mod (M3n + 4) 5; have hmod := Nat.mod_lt (M3n + 4) (by decide : 0 < 5); omega
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hnat
  have hc4 : (M4n : ℝ) / 25 ≤ (((M4n + 24) / 25 : ℕ) : ℝ) := by
    have hnat : M4n ≤ ((M4n + 24) / 25) * 25 := by
      have hdiv := Nat.div_add_mod (M4n + 24) 25; have hmod := Nat.mod_lt (M4n + 24) (by decide : 0 < 25); omega
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hnat
  calc |t3 + t4|
      ≤ |t3| + |t4| := abs_add_le _ _
    _ ≤ ((M3n : ℝ) / 1000000) * s ^ 3 + ((M4n : ℝ) / 1000000) * s ^ 4 := add_le_add h3 h4
    _ ≤ ((M3n : ℝ) / 1000000) * ((1 / 5 : ℝ) * s ^ 2) + ((M4n : ℝ) / 1000000) * ((1 / 25 : ℝ) * s ^ 2) := by
        have hs3 : s ^ 3 ≤ (1 / 5 : ℝ) * s ^ 2 := by nlinarith [hs_pos, hs_le]
        have hs4 : s ^ 4 ≤ (1 / 25 : ℝ) * s ^ 2 := by
          have hsq' : s ^ 2 ≤ 1 / 25 := by nlinarith [hs_pos, hs_le]
          nlinarith [sq_nonneg s]
        exact add_le_add (mul_le_mul_of_nonneg_left hs3 (div_nonneg (Nat.cast_nonneg M3n) (by norm_num)))
          (mul_le_mul_of_nonneg_left hs4 (div_nonneg (Nat.cast_nonneg M4n) (by norm_num)))
    _ = (((M3n : ℝ) / 5 + (M4n : ℝ) / 25) / 1000000) * s ^ 2 := by ring
    _ ≤ ((((M3n + 4) / 5 + (M4n + 24) / 25 : ℕ) : ℝ) / 1000000) * s ^ 2 := by
        push_cast; nlinarith [sq_nonneg s, hc3, hc4]

/-- **Inner comparison for `4 ≤ n ≤ 20`**: 5-mode quadratic lower bound + hybrid `L_k`/slot tail! -/
theorem inner_4_20 {n : ℕ} (hn4 : 4 ≤ n) (hn20 : n ≤ 20) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : InFace X) (hR : frobNormSq (X - uniformMat n) ≤ (innerRadius n) ^ 2) :
    pStar n ≤ X.permanent := by
  set Δ := X - Xstar n
  set s := Real.sqrt (frobNormSq Δ)
  have hΔ : InTangent Δ := inTangent_sub hX (inFace_Xstar hn4)
  have hX_eq : X = Xstar n + Δ := by ext i j; simp [Δ]
  by_cases hs0 : frobNormSq Δ = 0
  · have hΔ0 : Δ = 0 := by
      ext i j
      have hle : (Δ i j) ^ 2 ≤ frobNormSq Δ := by
        unfold frobNormSq
        have h1 : (Δ i j) ^ 2 ≤ ∑ c : Fin n, (Δ i c) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : (∑ c : Fin n, (Δ i c) ^ 2) ≤ ∑ r : Fin n, ∑ c : Fin n, (Δ r c) ^ 2 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact h1.trans h2
      rw [hs0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hXe : X = Xstar n := by rw [hX_eq, hΔ0, add_zero]
    rw [hXe, permanent_Xstar hn4]
  have hs_sq_pos : 0 < frobNormSq Δ := lt_of_le_of_ne (frobNormSq_nonneg Δ) (Ne.symm hs0)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_sq_pos
  have hs_sq : s ^ 2 = frobNormSq Δ := Real.sq_sqrt hs_sq_pos.le
  have hs_bound : s ≤ (sNumOf n : ℝ) / 1000000 := inner_s_bound hn4 hn20 hX hR
  have hloss_all : |∑ j ∈ Finset.Icc 3 n, taylorTerm n j Δ| ≤ ((innerLossNum n : ℝ) / 1000000) * s ^ 2 :=
    inner_loss_bound hn4 hn20 hΔ hs_pos hs_bound
  have hchk := checkInner_all_4_20 hn4 hn20
  rcases hL2 : L2ModesQ n with ⟨gQ, c0Q⟩
  have hL2s := L2ModesQ_sound hn4
  rw [hL2] at hL2s
  rcases hL2s with ⟨hgQ_pos, hc0Q_pos, hc0Q_eq, hgQ_le⟩
  rcases SymBilin.fiveMode_lower hn4 (L2SymBilin n) hgQ_le hΔ with ⟨hL2_lo, hL2_boost⟩
  have hT2_eq : taylorTerm n 2 Δ = (L2SymBilin n).fn Δ Δ := taylorTerm_two_eq_L2 hn4 hΔ.1
  have hexp : X.permanent / alpha n = pStar n / alpha n + taylorTerm n 2 Δ + ∑ j ∈ Finset.Icc 3 n, taylorTerm n j Δ := by
    rw [hX_eq, permanent_Xstar_add_div_alpha hn4 hΔ]
    have hsp : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), add_assoc]
  have hstrict : 0 < taylorTerm n 2 Δ + ∑ j ∈ Finset.Icc 3 n, taylorTerm n j Δ := by
    unfold checkInner at hchk; rw [hL2] at hchk; simp only [seqQPair_eq, sNat_eq] at hchk
    by_cases hn4_eq : n = 4
    · subst hn4_eq
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      have h100_pos : (QPair.norm 49 100).Pos := QPair.norm_pos 49 (by decide)
      have hsmall_lt := QPair.lt_real (QPair.norm_pos _ (by decide : 0 < 1000000)) hgQ_pos hchk.1
      have hboost_pos : (gQ.add ((c0Q.sub gQ).mul (QPair.norm 49 100))).Pos :=
        QPair.add_pos hgQ_pos (QPair.mul_pos (QPair.sub_pos hc0Q_pos hgQ_pos) h100_pos)
      have hbig_lt := QPair.lt_real (QPair.norm_pos _ (by decide : 0 < 1000000)) hboost_pos hchk.2
      rw [QPair.norm_toReal _ (by decide : 0 < 1000000)] at hsmall_lt
      rw [QPair.norm_toReal _ (by decide : 0 < 1000000),
          QPair.add_toReal hgQ_pos (QPair.mul_pos (QPair.sub_pos hc0Q_pos hgQ_pos) h100_pos),
          QPair.mul_toReal (QPair.sub_pos hc0Q_pos hgQ_pos) h100_pos,
          QPair.sub_toReal hc0Q_pos hgQ_pos,
          QPair.norm_toReal 49 (by decide : 0 < 100)] at hbig_lt
      have h1e6 : ((1000000 : ℕ) : ℝ) = 1000000 := by norm_num
      have h49 : ((49 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) = 49 / 100 := by norm_num
      rw [Int.cast_natCast, h1e6] at hsmall_lt
      rw [Int.cast_natCast, h1e6, h49] at hbig_lt
      by_cases hs_le : s ≤ 1 / 5
      · -- Small-radius regime `s ≤ 1/5` at `n = 4`!
        have h3 := inner_term_bound hn4 hn20 hΔ hs_pos (j := 3) (by decide)
        have h4 := inner_term_bound hn4 hn20 hΔ hs_pos (j := 4) (by decide)
        unfold termBoundNum kmaxOf at h3 h4
        simp only [show (3 : ℕ) ≤ 4 by decide, show (4 : ℕ) ≤ 4 by decide, ↓reduceIte] at h3 h4
        have hsum_eq : ∑ j ∈ Finset.Icc 3 4, taylorTerm 4 j Δ = taylorTerm 4 3 Δ + taylorTerm 4 4 Δ := by
          rw [show Finset.Icc 3 4 = ({3, 4} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
        have htail_small := n4_small_tail_bound
          (upperSqrtNumFast (LkMaxQ 4 3) 1000000) (upperSqrtNumFast (LkMaxQ 4 4) 1000000) hs_pos hs_le h3 h4
        rw [← hsum_eq] at htail_small
        have hneg := (abs_le.mp htail_small).1
        rw [hT2_eq]; rw [← hs_sq] at hL2_lo
        nlinarith [pow_pos hs_pos 2, hsmall_lt, hL2_lo, hneg]
      · -- Large-radius regime `s > 1/5` at `n = 4` (boosted via `n4_const_mode_boost`)!
        push Not at hs_le
        have hR4 : frobNormSq (X - uniformMat 4) ≤ (543 / 1000 : ℝ) ^ 2 := by
          have : innerRadius 4 = 543 / 1000 := by unfold innerRadius outerRadiusQ; norm_num
          rwa [this] at hR
        have hbst := n4_const_mode_boost hX hR4 hs_le
        have hL2b := hL2_boost rfl
        rw [← hc0Q_eq, ← hs_sq] at hL2b
        have hc0_ge : gQ.toReal ≤ c0Q.toReal := by rw [hc0Q_eq]; exact hgQ_le 0 (by decide)
        have hL2_strict : (gQ.toReal + (c0Q.toReal - gQ.toReal) * (49 / 100 : ℝ)) * s ^ 2 ≤ (L2SymBilin 4).fn Δ Δ := by
          rw [← hs_sq] at hbst
          nlinarith [hL2b, hbst, hc0_ge]
        have hneg := (abs_le.mp hloss_all).1
        rw [hT2_eq]
        nlinarith [pow_pos hs_pos 2, hbig_lt, hL2_strict, hneg]
    · have hne4 : (n == 4) = false := beq_false_of_ne hn4_eq
      rw [hne4] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hlt := QPair.lt_real (QPair.norm_pos _ (by decide : 0 < 1000000)) hgQ_pos hchk
      rw [QPair.norm_toReal _ (by decide : 0 < 1000000), Int.cast_natCast] at hlt
      have h1e6 : ((1000000 : ℕ) : ℝ) = 1000000 := by norm_num
      rw [h1e6] at hlt
      have hneg := (abs_le.mp hloss_all).1
      rw [hT2_eq]; rw [← hs_sq] at hL2_lo
      nlinarith [pow_pos hs_pos 2, hlt, hL2_lo, hneg]
  have hdiv : pStar n / alpha n < X.permanent / alpha n := by rw [hexp]; linarith
  exact ((div_lt_div_iff_of_pos_right (alpha_pos (by omega))).mp hdiv).le

end BrualdiH4

theorem OMA.solution : OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1.H4 := by
  intro n hn4 hn20 X hX hball
  have hRsq : BrualdiH4.frobNormSq (X - BrualdiH4.uniformMat n) ≤ (BrualdiH4.innerRadius n) ^ 2 := by
    change (∑ i, ∑ j, (X i j - (n : ℝ)⁻¹) ^ 2) ≤ _
    refine hball.trans_eq ?_
    unfold BrualdiH4.innerRadius
    by_cases h11 : n ≤ 11
    · rw [if_pos h11, if_pos h11]
      interval_cases n <;> norm_num [BrualdiH4.outerRadiusQ]
    · rw [if_neg h11, if_neg h11]
      have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      rw [div_pow, mul_pow, Real.sq_sqrt hm.le]; ring
  change BrualdiH4.pStar n ≤ X.permanent
  exact BrualdiH4.inner_4_20 hn4 hn20 hX hRsq
