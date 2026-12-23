import OMAReductions.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1_H2_R1
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

namespace BrualdiH2H1

open Finset Equiv Matrix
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

lemma outerRadius_pos {n : ℕ} (hn : 4 ≤ n) : 0 < outerRadius n := by
  unfold outerRadius
  split_ifs with hle
  · interval_cases n <;> norm_num [outerRadiusQ]
  · have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity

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

/-- Exact computable `A_k(n) = n^k / (n * (n - 1) * ... * (n - k + 1))`. -/
def AcoeffQ (n k : ℕ) : QPair := ⟨(n ^ k : ℤ), descFact n k⟩

lemma AcoeffQ_pos {n k : ℕ} (hkn : k ≤ n) : (AcoeffQ n k).Pos := descFact_pos hkn

lemma AcoeffQ_eq {n k : ℕ} (hkn : k ≤ n) : (AcoeffQ n k).toReal = Acoeff n k := by
  unfold AcoeffQ Acoeff QPair.toReal
  have hfac : (descFact n k : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast descFact_mul_factorial hkn
  have hd : (descFact n k : ℝ) ≠ 0 := by exact_mod_cast (descFact_pos hkn).ne'
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  push_cast
  rw [div_eq_div_iff hd hnf, ← hfac]; ring

/-- Exact rational `pStar n / alpha n`. -/
def pStarDivAlphaQ (n : ℕ) : QPair :=
  let d1 := derFast (n - 1)
  let d2 := derFast (n - 2)
  let D := (n - 1) * d1 + (n - 2) * d2
  QPair.norm ((d1 * (d1 + d2) ^ (n - 1) * n ^ n : ℕ) : ℤ) (D ^ (n - 1) * n.factorial)

lemma pStarDivAlphaQ_pos {n : ℕ} (hn : 4 ≤ n) : (pStarDivAlphaQ n).Pos := by
  unfold pStarDivAlphaQ
  have hD : 0 < (n - 1) * derFast (n - 1) + (n - 2) * derFast (n - 2) := by
    rw [derFast_eq, derFast_eq]; exact denomD_pos hn
  exact QPair.norm_pos _ (Nat.mul_pos (pow_pos hD _) (Nat.factorial_pos n))

lemma pStarDivAlphaQ_eq {n : ℕ} (hn : 4 ≤ n) :
    (pStarDivAlphaQ n).toReal = pStar n / alpha n := by
  unfold pStarDivAlphaQ pStar bStar denomD alpha
  have hDnat : 0 < (n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) := denomD_pos hn
  have hden : 0 < ((n - 1) * derFast (n - 1) + (n - 2) * derFast (n - 2)) ^ (n - 1) * n.factorial := by
    rw [derFast_eq, derFast_eq]; exact Nat.mul_pos (pow_pos hDnat _) (Nat.factorial_pos n)
  rw [QPair.norm_toReal _ hden, derFast_eq, derFast_eq]
  have hD : (0 : ℝ) < (((n - 1) * numDerangements (n - 1) + (n - 2) * numDerangements (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast hDnat
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnn : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (show n ≠ 0 by omega))
  push_cast
  rw [div_pow]
  field_simp [hD.ne', hnf, hnn]

lemma foldl_nat_add_range (a m : ℕ) (f : ℕ → ℕ) :
    (List.range m).foldl (fun acc j => acc + f (j + a)) 0 = ∑ k ∈ Finset.Ico a (a + m), f k := by
  have hfold : ∀ (L : List ℕ) (s : ℕ),
      L.foldl (fun acc x => acc + f (x + a)) s = s + (L.map (fun x => f (x + a))).sum := by
    intro L s; induction L generalizing s with
    | nil => simp
    | cons x xs ih => simp [List.foldl, ih, add_assoc]
  rw [hfold, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    have hIco : Finset.Ico a (a + (m + 1)) = insert (m + a) (Finset.Ico a (a + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp; omega), add_comm]

/-! ### 0. True-strict call-by-name WHNF sequencers (`sNat`, `sInt`) -/

def sNat {α : Type} (m : ℕ) (k : ℕ → α) : α :=
  match m with
  | 0 => k 0
  | n + 1 => k (n + 1)

def sInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat 0 => k 0
  | Int.ofNat (n + 1) => k (Int.ofNat (n + 1))
  | Int.negSucc 0 => k (Int.negSucc 0)
  | Int.negSucc (n + 1) => k (Int.negSucc (n + 1))

def sBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

lemma sBool_eq {α : Type} (b : Bool) (k : Bool → α) : sBool b k = k b := by
  cases b <;> rfl

lemma sNat_eq {α : Type} (m : ℕ) (k : ℕ → α) : sNat m k = k m := by
  cases m <;> rfl

lemma sInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : sInt z k = k z := by
  cases z with
  | ofNat m => cases m <;> rfl
  | negSucc m => cases m <;> rfl

/-! ### 1. Active-vertex graph moments `evalM`, `evalActive`, `avgActive` -/

def activeRows {r c : ℕ} (E : Fin r → Fin c → ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun i => ∃ j, 0 < E i j

def activeCols {r c : ℕ} (E : Fin r → Fin c → ℕ) : Finset (Fin c) :=
  Finset.univ.filter fun j => ∃ i, 0 < E i j

noncomputable def evalM {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin r → Fin c → ℕ) : ℝ :=
  ∑ u : Fin r → Fin n, ∑ v : Fin c → Fin n,
    ∏ i : Fin r, ∏ j : Fin c, (Z (u i) (v j)) ^ (E i j)

noncomputable def avgM {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin r → Fin c → ℕ) : ℝ :=
  (evalM Z E + evalM Zᵀ E) / 2

noncomputable def evalActive {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin r → Fin c → ℕ) : ℝ :=
  ∑ u : {i : Fin r // i ∈ activeRows E} → Fin n,
    ∑ v : {j : Fin c // j ∈ activeCols E} → Fin n,
      ∏ i : {i : Fin r // i ∈ activeRows E}, ∏ j : {j : Fin c // j ∈ activeCols E},
        (Z (u i) (v j)) ^ (E i.1 j.1)

noncomputable def avgActive {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin r → Fin c → ℕ) : ℝ :=
  (evalActive Z E + evalActive Zᵀ E) / 2

lemma evalActive_zero {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    evalActive Z (fun (_ : Fin r) (_ : Fin c) => (0 : ℕ)) = 1 := by
  unfold evalActive
  have : IsEmpty {i : Fin r // i ∈ activeRows (fun (_ : Fin r) (_ : Fin c) => (0 : ℕ))} :=
    ⟨fun ⟨i, hi⟩ => by simp [activeRows] at hi⟩
  have : IsEmpty {j : Fin c // j ∈ activeCols (fun (_ : Fin r) (_ : Fin c) => (0 : ℕ))} :=
    ⟨fun ⟨j, hj⟩ => by simp [activeCols] at hj⟩
  simp

lemma avgActive_zero {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    avgActive Z (fun (_ : Fin r) (_ : Fin c) => (0 : ℕ)) = 1 := by
  unfold avgActive; rw [evalActive_zero, evalActive_zero]; norm_num

lemma evalM_eq_pow_mul_evalActive {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin r → Fin c → ℕ) :
    evalM Z E = (n : ℝ) ^ ((r - (activeRows E).card) + (c - (activeCols E).card)) * evalActive Z E := by
  let AR := {i : Fin r // i ∈ activeRows E}
  let IR := {i : Fin r // i ∉ activeRows E}
  let AC := {j : Fin c // j ∈ activeCols E}
  let IC := {j : Fin c // j ∉ activeCols E}
  let eR : (Fin r → Fin n) ≃ (AR → Fin n) × (IR → Fin n) :=
    { toFun := fun u => (fun i => u i.1, fun i => u i.1)
      invFun := fun p i => if h : i ∈ activeRows E then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun u => funext fun i => by by_cases h : i ∈ activeRows E <;> simp [h]
      right_inv := fun ⟨u1, u2⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [hi]) }
  let eC : (Fin c → Fin n) ≃ (AC → Fin n) × (IC → Fin n) :=
    { toFun := fun v => (fun j => v j.1, fun j => v j.1)
      invFun := fun p j => if h : j ∈ activeCols E then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
      left_inv := fun v => funext fun j => by by_cases h : j ∈ activeCols E <;> simp [h]
      right_inv := fun ⟨v1, v2⟩ => Prod.ext (funext fun ⟨j, hj⟩ => by simp [hj])
        (funext fun ⟨j, hj⟩ => by simp [hj]) }
  have hprod : ∀ (u : Fin r → Fin n) (v : Fin c → Fin n),
      ∏ i : Fin r, ∏ j : Fin c, (Z (u i) (v j)) ^ (E i j) =
      ∏ i : AR, ∏ j : AC, (Z (u i.1) (v j.1)) ^ (E i.1 j.1) := fun u v => by
    have hr1 : ∏ i : Fin r, ∏ j : Fin c, (Z (u i) (v j)) ^ (E i j) =
        ∏ i ∈ activeRows E, ∏ j : Fin c, (Z (u i) (v j)) ^ (E i j) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      refine Finset.prod_eq_one fun j _ => ?_
      have h0 : E i j = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Nat.pos_of_ne_zero hne⟩⟩)
      simp [h0]
    rw [hr1, ← Finset.prod_coe_sort (activeRows E)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc1 : ∏ j : Fin c, (Z (u i.1) (v j)) ^ (E i.1 j) =
        ∏ j ∈ activeCols E, (Z (u i.1) (v j)) ^ (E i.1 j) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
      have h0 : E i.1 j = 0 := by
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.1, Nat.pos_of_ne_zero hne⟩⟩)
      simp [h0]
    rw [hc1, ← Finset.prod_coe_sort (activeCols E)]
  unfold evalM evalActive
  simp_rw [hprod]
  rw [Fintype.sum_equiv eR _ (fun p => ∑ v : Fin c → Fin n,
      ∏ i : AR, ∏ j : AC, (Z (p.1 i) (v j.1)) ^ (E i.1 j.1)) (fun u => by simp [eR])]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u1 : AR → Fin n,
      ∑ _u2 : IR → Fin n, ∑ v : Fin c → Fin n, ∏ i : AR, ∏ j : AC, (Z (u1 i) (v j.1)) ^ (E i.1 j.1) =
      ((n : ℝ) ^ (r - (activeRows E).card)) * ((n : ℝ) ^ (c - (activeCols E).card)) *
        ∑ v1 : AC → Fin n, ∏ i : AR, ∏ j : AC, (Z (u1 i) (v1 j)) ^ (E i.1 j.1) := fun u1 => by
    have hv : ∑ v : Fin c → Fin n, ∏ i : AR, ∏ j : AC, (Z (u1 i) (v j.1)) ^ (E i.1 j.1) =
        ((n : ℝ) ^ (c - (activeCols E).card)) *
          ∑ v1 : AC → Fin n, ∏ i : AR, ∏ j : AC, (Z (u1 i) (v1 j)) ^ (E i.1 j.1) := by
      rw [Fintype.sum_equiv eC _ (fun p => ∏ i : AR, ∏ j : AC, (Z (u1 i) (p.1 j)) ^ (E i.1 j.1))
            (fun v => by simp [eC]), Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      have hcardC : Fintype.card IC = c - (activeCols E).card := by
        dsimp [IC]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rw [hcardC, ← Finset.mul_sum]; push_cast; ring
    rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have hcardR : Fintype.card IR = r - (activeRows E).card := by
      dsimp [IR]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hcardR]; push_cast; ring
  simp_rw [hinner, ← Finset.mul_sum, pow_add]; rfl

lemma evalActive_eq_zero_of_row_deg_one {n r c : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) {E : Fin r → Fin c → ℕ} (i₀ : Fin r) (hdeg : ∑ j : Fin c, E i₀ j = 1) :
    evalActive Z E = 0 := by
  have hex : ∃ j₀ : Fin c, E i₀ j₀ = 1 ∧ ∀ j ≠ j₀, E i₀ j = 0 := by
    have hpos : ∃ j₀ : Fin c, 0 < E i₀ j₀ := by
      by_contra h; push Not at h
      have h0 : ∑ j : Fin c, E i₀ j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (h j)
      omega
    rcases hpos with ⟨j₀, hj₀⟩
    refine ⟨j₀, ?_, ?_⟩
    · have hle : E i₀ j₀ ≤ ∑ j : Fin c, E i₀ j :=
        Finset.single_le_sum (f := fun j => E i₀ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
      omega
    · intro j hjne
      have hsum2 : E i₀ j₀ + E i₀ j ≤ ∑ k : Fin c, E i₀ k := by
        have hsub : ({j₀, j} : Finset (Fin c)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun k => E i₀ k) hsub
        rw [Finset.sum_pair hjne.symm] at hle; exact hle
      omega
  rcases hex with ⟨j₀, hj₀_eq, hj₀_other⟩
  have hi₀_act : i₀ ∈ activeRows E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₀, by omega⟩⟩
  have hj₀_act : j₀ ∈ activeCols E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, by omega⟩⟩
  let AR := {i : Fin r // i ∈ activeRows E}
  let AC := {j : Fin c // j ∈ activeCols E}
  let i₀' : AR := ⟨i₀, hi₀_act⟩
  let j₀' : AC := ⟨j₀, hj₀_act⟩
  let R := {i : AR // i ≠ i₀'}
  let e : (AR → Fin n) ≃ Fin n × (R → Fin n) :=
    { toFun := fun u => (u i₀', fun i => u i.1)
      invFun := fun p i => if h : i = i₀' then p.1 else p.2 ⟨i, h⟩
      left_inv := fun u => funext fun i => by by_cases h : i = i₀' <;> simp [h]
      right_inv := fun ⟨a, u'⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
  unfold evalActive
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Fintype.sum_equiv e _ (fun p => ∏ i : AR, ∏ j : AC, (Z (e.symm p i) (v j)) ^ (E i.1 j.1))
        (fun u => by simp only [Equiv.symm_apply_apply]; rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun u' _ => ?_
  have hfac : ∀ a : Fin n,
      (∏ i : AR, ∏ j : AC, (Z (e.symm (a, u') i) (v j)) ^ (E i.1 j.1)) =
      Z a (v j₀') * ∏ i ∈ Finset.univ.erase i₀', ∏ j : AC, (Z (e.symm (a, u') i) (v j)) ^ (E i.1 j.1) := fun a => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀')]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀')]
    have hrest : ∏ j ∈ Finset.univ.erase j₀', (Z (e.symm (a, u') i₀') (v j)) ^ (E i₀'.1 j.1) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have hne : j.1 ≠ j₀ := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
        rw [hj₀_other j.1 hne, pow_zero]
    rw [hrest, mul_one]; simp [e, i₀', j₀', hj₀_eq]
  have hindep : ∀ a : Fin n,
      (∏ i ∈ Finset.univ.erase i₀', ∏ j : AC, (Z (e.symm (a, u') i) (v j)) ^ (E i.1 j.1)) =
      (∏ i ∈ Finset.univ.erase i₀', ∏ j : AC, (Z (e.symm (v j₀', u') i) (v j)) ^ (E i.1 j.1)) := fun a =>
    Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j _ => by
      have hne : i ≠ i₀' := (Finset.mem_erase.mp hi).1
      simp [e, hne]
  have hall : ∀ a : Fin n,
      (∏ i : AR, ∏ j : AC, (Z (e.symm (a, u') i) (v j)) ^ (E i.1 j.1)) =
      Z a (v j₀') * (∏ i ∈ Finset.univ.erase i₀', ∏ j : AC, (Z (e.symm (v j₀', u') i) (v j)) ^ (E i.1 j.1)) :=
    fun a => by rw [hfac a, hindep a]
  simp_rw [hall, ← Finset.sum_mul, hZ.2 (v j₀'), zero_mul]

lemma evalActive_transpose {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (E : Fin r → Fin c → ℕ) :
    evalActive Zᵀ E = evalActive Z (fun j i => E i j) := by
  have hAR : activeRows (fun j i => E i j) = activeCols E := rfl
  have hAC : activeCols (fun j i => E i j) = activeRows E := rfl
  unfold evalActive
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_comm]
  rfl

lemma avgActive_transpose {n r c : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (E : Fin r → Fin c → ℕ) :
    avgActive Z (fun j i => E i j) = avgActive Z E := by
  unfold avgActive
  rw [← evalActive_transpose Z E, ← evalActive_transpose Zᵀ E, Matrix.transpose_transpose, add_comm]

lemma evalActive_eq_zero_of_col_deg_one {n r c : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) {E : Fin r → Fin c → ℕ} (j₀ : Fin c) (hdeg : ∑ i : Fin r, E i j₀ = 1) :
    evalActive Z E = 0 := by
  have hZT : ZeroMargins Zᵀ := ⟨hZ.2, hZ.1⟩
  have h := evalActive_eq_zero_of_row_deg_one hZT (E := fun j i => E i j) j₀ hdeg
  rw [evalActive_transpose] at h
  exact h

lemma evalActive_perm {n r r' c c' : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin r → Fin c → ℕ) (πr : Fin r' ≃ Fin r) (πc : Fin c' ≃ Fin c) :
    evalActive Z (fun i j => E (πr i) (πc j)) = evalActive Z E := by
  let E' : Fin r' → Fin c' → ℕ := fun i j => E (πr i) (πc j)
  have hr_iff : ∀ i : Fin r', i ∈ activeRows E' ↔ πr i ∈ activeRows E := fun i => by
    simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and, E']
    exact ⟨fun ⟨j, hj⟩ => ⟨πc j, hj⟩, fun ⟨j, hj⟩ => ⟨πc.symm j, by simp [hj]⟩⟩
  have hc_iff : ∀ j : Fin c', j ∈ activeCols E' ↔ πc j ∈ activeCols E := fun j => by
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, E']
    exact ⟨fun ⟨i, hi⟩ => ⟨πr i, hi⟩, fun ⟨i, hi⟩ => ⟨πr.symm i, by simp [hi]⟩⟩
  let eR : {i : Fin r' // i ∈ activeRows E'} ≃ {i : Fin r // i ∈ activeRows E} :=
    { toFun := fun i => ⟨πr i.1, (hr_iff i.1).mp i.2⟩
      invFun := fun i => ⟨πr.symm i.1, (hr_iff _).mpr (by simp [i.2])⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (πr.symm_apply_apply i)
      right_inv := fun ⟨i, _⟩ => Subtype.ext (πr.apply_symm_apply i) }
  let eC : {j : Fin c' // j ∈ activeCols E'} ≃ {j : Fin c // j ∈ activeCols E} :=
    { toFun := fun j => ⟨πc j.1, (hc_iff j.1).mp j.2⟩
      invFun := fun j => ⟨πc.symm j.1, (hc_iff _).mpr (by simp [j.2])⟩
      left_inv := fun ⟨j, _⟩ => Subtype.ext (πc.symm_apply_apply j)
      right_inv := fun ⟨j, _⟩ => Subtype.ext (πc.apply_symm_apply j) }
  unfold evalActive
  refine Fintype.sum_equiv (Equiv.arrowCongr eR (Equiv.refl (Fin n))) _ _ fun u => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr eC (Equiv.refl (Fin n))) _ _ fun v => ?_
  refine Fintype.prod_equiv eR _ _ fun i => ?_
  refine Fintype.prod_equiv eC _ _ fun j => ?_
  simp [eR, eC, E']

lemma avgActive_perm {n r r' c c' : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin r → Fin c → ℕ) (πr : Fin r' ≃ Fin r) (πc : Fin c' ≃ Fin c) :
    avgActive Z (fun i j => E (πr i) (πc j)) = avgActive Z E := by
  unfold avgActive; rw [evalActive_perm, evalActive_perm]

lemma evalActive_emb {n r r' c c' : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    {E : Fin r → Fin c → ℕ} {E' : Fin r' → Fin c' → ℕ}
    (ιr : Fin r → Fin r') (ιc : Fin c → Fin c')
    (hιr : Function.Injective ιr) (hιc : Function.Injective ιc)
    (hval : ∀ i j, E' (ιr i) (ιc j) = E i j)
    (hzero : ∀ i' j', (∀ i, ιr i ≠ i') ∨ (∀ j, ιc j ≠ j') → E' i' j' = 0) :
    evalActive Z E' = evalActive Z E := by
  have hR_mem : ∀ i : Fin r, i ∈ activeRows E ↔ ιr i ∈ activeRows E' := fun i => by
    simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨ιc j, by rwa [hval]⟩
    · rintro ⟨j', hj'⟩
      by_cases hex : ∃ j, ιc j = j'
      · rcases hex with ⟨j, rfl⟩; exact ⟨j, by rwa [← hval]⟩
      · push Not at hex; rw [hzero (ιr i) j' (Or.inr hex)] at hj'; omega
  have hC_mem : ∀ j : Fin c, j ∈ activeCols E ↔ ιc j ∈ activeCols E' := fun j => by
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨ιr i, by rwa [hval]⟩
    · rintro ⟨i', hi'⟩
      by_cases hex : ∃ i, ιr i = i'
      · rcases hex with ⟨i, rfl⟩; exact ⟨i, by rwa [← hval]⟩
      · push Not at hex; rw [hzero i' (ιc j) (Or.inl hex)] at hi'; omega
  have hR_surj : ∀ i' ∈ activeRows E', ∃ i, ιr i = i' := fun i' hi' => by
    rcases (Finset.mem_filter.mp hi').2 with ⟨j', hj'⟩
    by_contra h; push Not at h; rw [hzero i' j' (Or.inl h)] at hj'; omega
  have hC_surj : ∀ j' ∈ activeCols E', ∃ j, ιc j = j' := fun j' hj' => by
    rcases (Finset.mem_filter.mp hj').2 with ⟨i', hi'⟩
    by_contra h; push Not at h; rw [hzero i' j' (Or.inr h)] at hi'; omega
  let fR : {i : Fin r // i ∈ activeRows E} → {i' : Fin r' // i' ∈ activeRows E'} :=
    fun i => ⟨ιr i.1, (hR_mem i.1).mp i.2⟩
  let fC : {j : Fin c // j ∈ activeCols E} → {j' : Fin c' // j' ∈ activeCols E'} :=
    fun j => ⟨ιc j.1, (hC_mem j.1).mp j.2⟩
  have hfR : Function.Bijective fR :=
    ⟨fun a b h => Subtype.ext (hιr (congrArg Subtype.val h)),
     fun ⟨i', hi'⟩ => by
       rcases hR_surj i' hi' with ⟨i, rfl⟩
       exact ⟨⟨i, (hR_mem i).mpr hi'⟩, rfl⟩⟩
  have hfC : Function.Bijective fC :=
    ⟨fun a b h => Subtype.ext (hιc (congrArg Subtype.val h)),
     fun ⟨j', hj'⟩ => by
       rcases hC_surj j' hj' with ⟨j, rfl⟩
       exact ⟨⟨j, (hC_mem j).mpr hj'⟩, rfl⟩⟩
  let eR := Equiv.ofBijective fR hfR
  let eC := Equiv.ofBijective fC hfC
  unfold evalActive
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr eR (Equiv.refl (Fin n))) _ _ fun u => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr eC (Equiv.refl (Fin n))) _ _ fun v => ?_
  refine Fintype.prod_equiv eR _ _ fun i => ?_
  refine Fintype.prod_equiv eC _ _ fun j => ?_
  change (Z (u i) (v j)) ^ E i.1 j.1 = (Z (u (eR.symm (eR i))) (v (eC.symm (eC j)))) ^ E' (ιr i.1) (ιc j.1)
  rw [eR.symm_apply_apply, eC.symm_apply_apply, hval]

/-- Dropping a single isolated double edge `(i₀, j₀)` preserves `evalActive` when `‖Z‖_F = 1`. -/
lemma evalActive_drop_iso2 {n r c : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hnorm : frobNormSq Z = 1)
    {E : Fin r → Fin c → ℕ} (i₀ : Fin r) (j₀ : Fin c)
    (h2 : E i₀ j₀ = 2) (hrow : ∀ j ≠ j₀, E i₀ j = 0) (hcol : ∀ i ≠ i₀, E i j₀ = 0) :
    evalActive Z E = evalActive Z (fun i j => if i = i₀ ∧ j = j₀ then 0 else E i j) := by
  let E' : Fin r → Fin c → ℕ := fun i j => if i = i₀ ∧ j = j₀ then 0 else E i j
  have hi₀_in : i₀ ∈ activeRows E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₀, by omega⟩⟩
  have hj₀_in : j₀ ∈ activeCols E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, by omega⟩⟩
  have hi₀_out : i₀ ∉ activeRows E' := by
    intro h; rcases (Finset.mem_filter.mp h).2 with ⟨j, hj⟩
    dsimp [E'] at hj; by_cases hj0 : j = j₀
    · subst hj0; simp at hj
    · simp [hj0, hrow j hj0] at hj
  have hj₀_out : j₀ ∉ activeCols E' := by
    intro h; rcases (Finset.mem_filter.mp h).2 with ⟨i, hi⟩
    dsimp [E'] at hi; by_cases hi0 : i = i₀
    · subst hi0; simp at hi
    · simp [hi0, hcol i hi0] at hi
  have hR_eq : ∀ i : Fin r, i ∈ activeRows E ↔ i = i₀ ∨ i ∈ activeRows E' := fun i => by
    simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and, E']
    by_cases hi : i = i₀
    · subst hi; simp only [true_or, iff_true]; exact ⟨j₀, by omega⟩
    · simp [hi]
  have hC_eq : ∀ j : Fin c, j ∈ activeCols E ↔ j = j₀ ∨ j ∈ activeCols E' := fun j => by
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, E']
    by_cases hj : j = j₀
    · subst hj; simp only [true_or, iff_true]; exact ⟨i₀, by omega⟩
    · simp [hj]
  let AR := {i : Fin r // i ∈ activeRows E}
  let AC := {j : Fin c // j ∈ activeCols E}
  let AR' := {i : Fin r // i ∈ activeRows E'}
  let AC' := {j : Fin c // j ∈ activeCols E'}
  let eR : (AR → Fin n) ≃ Fin n × (AR' → Fin n) :=
    { toFun := fun u => (u ⟨i₀, hi₀_in⟩, fun i => u ⟨i.1, (hR_eq i.1).mpr (Or.inr i.2)⟩)
      invFun := fun p i => if h : i.1 = i₀ then p.1 else p.2 ⟨i.1, ((hR_eq i.1).mp i.2).resolve_left h⟩
      left_inv := fun u => funext fun ⟨i, hi⟩ => by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨a, u'⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by
        have hne : i ≠ i₀ := fun h => hi₀_out (h ▸ hi)
        simp [hne]) }
  let eC : (AC → Fin n) ≃ Fin n × (AC' → Fin n) :=
    { toFun := fun v => (v ⟨j₀, hj₀_in⟩, fun j => v ⟨j.1, (hC_eq j.1).mpr (Or.inr j.2)⟩)
      invFun := fun p j => if h : j.1 = j₀ then p.1 else p.2 ⟨j.1, ((hC_eq j.1).mp j.2).resolve_left h⟩
      left_inv := fun v => funext fun ⟨j, hj⟩ => by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨b, v'⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by
        have hne : j ≠ j₀ := fun h => hj₀_out (h ▸ hj)
        simp [hne]) }
  let eAR : Option AR' ≃ AR :=
    { toFun := fun o => match o with | none => ⟨i₀, hi₀_in⟩ | some i => ⟨i.1, (hR_eq i.1).mpr (Or.inr i.2)⟩
      invFun := fun i => if h : i.1 = i₀ then none else some ⟨i.1, ((hR_eq i.1).mp i.2).resolve_left h⟩
      left_inv := fun o => by cases o with | none => simp | some i => have hne : i.1 ≠ i₀ := fun h => hi₀_out (h ▸ i.2); simp [hne]
      right_inv := fun ⟨i, hi⟩ => by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl }
  let eAC : Option AC' ≃ AC :=
    { toFun := fun o => match o with | none => ⟨j₀, hj₀_in⟩ | some j => ⟨j.1, (hC_eq j.1).mpr (Or.inr j.2)⟩
      invFun := fun j => if h : j.1 = j₀ then none else some ⟨j.1, ((hC_eq j.1).mp j.2).resolve_left h⟩
      left_inv := fun o => by cases o with | none => simp | some j => have hne : j.1 ≠ j₀ := fun h => hj₀_out (h ▸ j.2); simp [hne]
      right_inv := fun ⟨j, hj⟩ => by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl }
  unfold evalActive
  rw [Fintype.sum_equiv eR _ (fun p => ∑ v : AC → Fin n,
      ∏ i : AR, ∏ j : AC, (Z (eR.symm p i) (v j)) ^ (E i.1 j.1)) (fun u => by simp only [Equiv.symm_apply_apply]; rfl),
      Fintype.sum_prod_type]
  have hinner : ∀ (a : Fin n) (u' : AR' → Fin n),
      (∑ v : AC → Fin n, ∏ i : AR, ∏ j : AC, (Z (eR.symm (a, u') i) (v j)) ^ (E i.1 j.1)) =
      (∑ b : Fin n, (Z a b) ^ 2) *
        ∑ v' : AC' → Fin n, ∏ i : AR', ∏ j : AC', (Z (u' i) (v' j)) ^ (E' i.1 j.1) := fun a u' => by
    rw [Fintype.sum_equiv eC _ (fun q => ∏ i : AR, ∏ j : AC,
          (Z (eR.symm (a, u') i) (eC.symm q j)) ^ (E i.1 j.1)) (fun v => by simp only [Equiv.symm_apply_apply]),
        Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [← Fintype.prod_equiv eAR _ _ (fun _ => rfl), Fintype.prod_option]
    have hnone : ∏ j : AC, (Z (eR.symm (a, u') (eAR none)) (eC.symm (b, v') j)) ^ (E (eAR none).1 j.1) = (Z a b) ^ 2 := by
      rw [← Fintype.prod_equiv eAC _ _ (fun _ => rfl), Fintype.prod_option]
      have hrest : ∏ j : AC', (Z (eR.symm (a, u') (eAR none)) (eC.symm (b, v') (eAC (some j)))) ^ (E (eAR none).1 (eAC (some j)).1) = 1 :=
        Finset.prod_eq_one fun j _ => by
          have hne : j.1 ≠ j₀ := fun h => hj₀_out (h ▸ j.2)
          change (Z _ _) ^ (E i₀ j.1) = 1
          rw [hrow j.1 hne, pow_zero]
      rw [hrest, mul_one]; simp [eAR, eAC, eR, eC, h2]
    have hsome : ∏ i : AR', ∏ j : AC, (Z (eR.symm (a, u') (eAR (some i))) (eC.symm (b, v') j)) ^ (E (eAR (some i)).1 j.1) =
        ∏ i : AR', ∏ j : AC', (Z (u' i) (v' j)) ^ (E' i.1 j.1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Fintype.prod_equiv eAC _ _ (fun _ => rfl), Fintype.prod_option]
      have hi_ne : i.1 ≠ i₀ := fun h => hi₀_out (h ▸ i.2)
      have hcol0 : (Z (eR.symm (a, u') (eAR (some i))) (eC.symm (b, v') (eAC none))) ^ (E (eAR (some i)).1 (eAC none).1) = 1 := by
        change (Z _ _) ^ (E i.1 j₀) = 1
        rw [hcol i.1 hi_ne, pow_zero]
      rw [hcol0, one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj_ne : j.1 ≠ j₀ := fun h => hj₀_out (h ▸ j.2)
      simp [eAR, eAC, eR, eC, hi_ne, hj_ne, E']
    rw [hnone, hsome]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u' _ => hinner a u']
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hf : ∑ a : Fin n, ∑ b : Fin n, (Z a b) ^ 2 = 1 := hnorm
  rw [hf, one_mul]

/-- Universal bound `|evalActive Z E| ≤ 1` when `‖Z‖_F = 1` and every active row/col has degree ≥ 2. -/
lemma abs_evalActive_le_one {n r c : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hnorm : frobNormSq Z = 1)
    {E : Fin r → Fin c → ℕ}
    (hRdeg : ∀ i ∈ activeRows E, 2 ≤ ∑ j : Fin c, E i j)
    (hCdeg : ∀ j ∈ activeCols E, 2 ≤ ∑ i : Fin r, E i j) :
    |evalActive Z E| ≤ 1 := by
  let AR := {i : Fin r // i ∈ activeRows E}
  let AC := {j : Fin c // j ∈ activeCols E}
  let R := Fintype.card AR
  let C := Fintype.card AC
  let eR : Fin R ≃ AR := (Fintype.equivFin AR).symm
  let eC : Fin C ≃ AC := (Fintype.equivFin AC).symm
  let edges : List (Fin R × Fin C) :=
    (List.finRange R).flatMap fun a =>
      (List.finRange C).flatMap fun b =>
        List.replicate (E (eR a).1 (eC b).1) (a, b)
  have hprod_eq : ∀ (ρ : Fin R → Fin n) (κ : Fin C → Fin n),
      (edges.map (fun e => Z (ρ e.1) (κ e.2))).prod =
      ∏ a : Fin R, ∏ b : Fin C, (Z (ρ a) (κ b)) ^ (E (eR a).1 (eC b).1) := by
    intro ρ κ
    have hmap_flat : ∀ {α β : Type} (L : List α) (f : α → List β) (g : β → ℝ),
        ((L.flatMap f).map g).prod = (L.map (fun x => ((f x).map g).prod)).prod := by
      intro α β L f g; induction L with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]
    have hfin_prod : ∀ {m : ℕ} (f : Fin m → ℝ), ((List.finRange m).map f).prod = ∏ x : Fin m, f x := by
      intro m f; rw [← Finset.prod_coe_sort, Finset.univ_eq_attach]
      have h1 : (List.finRange m).toFinset = Finset.univ := by ext x; simp
      rw [← List.prod_toFinset _ (List.nodup_finRange m), h1]
      -- Direct induction on `m` is cleaner; let's use `Fin.prod_univ_def`!
      simp [Fin.prod_univ_def]
    dsimp [edges]
    rw [hmap_flat]
    simp_rw [hmap_flat, List.map_replicate, List.prod_replicate]
    rw [hfin_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    exact hfin_prod (fun b => (Z (ρ a) (κ b)) ^ E (eR a).1 (eC b).1)
  have hmom_eq : graphMoment Z edges = evalActive Z E := by
    unfold graphMoment evalActive
    simp_rw [hprod_eq]
    refine Fintype.sum_equiv (Equiv.arrowCongr eR (Equiv.refl (Fin n))) _ _ fun ρ => ?_
    refine Fintype.sum_equiv (Equiv.arrowCongr eC (Equiv.refl (Fin n))) _ _ fun κ => ?_
    refine Fintype.prod_equiv eR _ _ fun a => ?_
    refine Fintype.prod_equiv eC _ _ fun b => ?_
    simp
  have hlen_flat : ∀ {α β : Type} (L : List α) (f : α → List β) (p : β → Bool),
      ((L.flatMap f).filter p).length = (L.map (fun x => ((f x).filter p).length)).sum := by
    intro α β L f p; induction L with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.filter_append, ih]
  have hfin_sum : ∀ {m : ℕ} (f : Fin m → ℕ), ((List.finRange m).map f).sum = ∑ x : Fin m, f x := by
    intro m f; simp [Fin.sum_univ_def]
  have hR_filt : ∀ a : Fin R, 2 ≤ (edges.filter (fun e => decide (e.1 = a))).length := by
    intro a; dsimp [edges]
    rw [hlen_flat]
    simp_rw [hlen_flat]
    rw [hfin_sum]
    have h1 : ∀ a' : Fin R, ((List.finRange C).map fun b =>
          ((List.replicate (E (eR a').1 (eC b).1) (a', b)).filter fun e => decide (e.1 = a)).length).sum =
        if a' = a then ∑ b : Fin C, E (eR a).1 (eC b).1 else 0 := fun a' => by
      by_cases ha : a' = a
      · subst ha; rw [if_pos rfl, hfin_sum]
        refine Finset.sum_congr rfl fun b _ => by simp
      · rw [if_neg ha]
        exact List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
          simp [ha]
    rw [Finset.sum_congr rfl (fun a' _ => h1 a'), Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
    have hfull : ∑ b : Fin C, E (eR a).1 (eC b).1 = ∑ j : Fin c, E (eR a).1 j := by
      rw [Fintype.sum_equiv eC _ (fun j : ↥(activeCols E) => E (eR a).1 j.1) (fun _ => rfl),
          Finset.sum_coe_sort (activeCols E)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(eR a).1, Nat.pos_of_ne_zero hne⟩⟩)
    rw [hfull]; exact hRdeg (eR a).1 (eR a).2
  have hC_filt : ∀ b : Fin C, 2 ≤ (edges.filter (fun e => decide (e.2 = b))).length := by
    intro b; dsimp [edges]
    rw [hlen_flat]
    simp_rw [hlen_flat]
    rw [hfin_sum]
    have h1 : ∀ a : Fin R, ((List.finRange C).map fun b' =>
          ((List.replicate (E (eR a).1 (eC b').1) (a, b')).filter fun e => decide (e.2 = b)).length).sum =
        E (eR a).1 (eC b).1 := fun a => by
      rw [hfin_sum]
      have h2 : ∀ b' : Fin C, ((List.replicate (E (eR a).1 (eC b').1) (a, b')).filter fun e => decide (e.2 = b)).length =
          if b' = b then E (eR a).1 (eC b).1 else 0 := fun b' => by
        by_cases hb : b' = b
        · subst hb; simp
        · simp [hb]
      rw [Finset.sum_congr rfl (fun b' _ => h2 b'), Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
    simp_rw [h1]
    have hfull : ∑ a : Fin R, E (eR a).1 (eC b).1 = ∑ i : Fin r, E i (eC b).1 := by
      have h1' : (∑ a : Fin R, E (eR a).1 (eC b).1) = ∑ x : ↥(activeRows E), E x.1 (eC b).1 :=
        Fintype.sum_equiv eR _ _ (fun _ => rfl)
      rw [h1', Finset.sum_coe_sort (activeRows E) (fun i => E i (eC b).1)]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(eC b).1, Nat.pos_of_ne_zero hne⟩⟩)
    rw [hfull]; exact hCdeg (eC b).1 (eC b).2
  rw [← hmom_eq]
  exact abs_graphMoment_le_one hnorm edges hR_filt hC_filt

lemma abs_avgActive_le_one {n r c : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hnorm : frobNormSq Z = 1)
    {E : Fin r → Fin c → ℕ}
    (hRdeg : ∀ i ∈ activeRows E, 2 ≤ ∑ j : Fin c, E i j)
    (hCdeg : ∀ j ∈ activeCols E, 2 ≤ ∑ i : Fin r, E i j) :
    |avgActive Z E| ≤ 1 := by
  have hnormT : frobNormSq Zᵀ = 1 := by
    have : frobNormSq Zᵀ = frobNormSq Z := by unfold frobNormSq; rw [Finset.sum_comm]; rfl
    rw [this, hnorm]
  have h1 := abs_evalActive_le_one hnorm hRdeg hCdeg
  have h2 := abs_evalActive_le_one hnormT hRdeg hCdeg
  unfold avgActive
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (evalActive Z E) (evalActive Zᵀ E)]

/-! ### 2. Packed 3×3 canonical graphs, `Mat4` fast reduction, and certificates -/

def get3 (m : ℕ) (i j : Fin 3) : ℕ :=
  (m / (8 ^ (3 * i.1 + j.1))) % 8

def pack3 (E : Fin 3 → Fin 3 → ℕ) : ℕ :=
  E 0 0 + 8 * (E 0 1 + 8 * (E 0 2 + 8 * (E 1 0 + 8 * (E 1 1 + 8 * (E 1 2 + 8 * (E 2 0 + 8 * (E 2 1 + 8 * E 2 2)))))))

lemma get3_pack3 {E : Fin 3 → Fin 3 → ℕ} (h : ∀ i j, E i j < 8) (i j : Fin 3) :
    get3 (pack3 E) i j = E i j := by
  have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
  have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
  have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
  fin_cases i <;> fin_cases j <;> simp [get3, pack3] <;> omega

def perm3Fn (p : ℕ) (x : Fin 3) : Fin 3 :=
  match p, x with
  | 0, x => x
  | 1, ⟨0, _⟩ => ⟨0, by omega⟩ | 1, ⟨1, _⟩ => ⟨2, by omega⟩ | 1, ⟨2, _⟩ => ⟨1, by omega⟩
  | 2, ⟨0, _⟩ => ⟨1, by omega⟩ | 2, ⟨1, _⟩ => ⟨0, by omega⟩ | 2, ⟨2, _⟩ => ⟨2, by omega⟩
  | 3, ⟨0, _⟩ => ⟨1, by omega⟩ | 3, ⟨1, _⟩ => ⟨2, by omega⟩ | 3, ⟨2, _⟩ => ⟨0, by omega⟩
  | 4, ⟨0, _⟩ => ⟨2, by omega⟩ | 4, ⟨1, _⟩ => ⟨0, by omega⟩ | 4, ⟨2, _⟩ => ⟨1, by omega⟩
  | 5, ⟨0, _⟩ => ⟨2, by omega⟩ | 5, ⟨1, _⟩ => ⟨1, by omega⟩ | 5, ⟨2, _⟩ => ⟨0, by omega⟩
  | _, x => x

def perm3InvIdx (p : ℕ) : ℕ :=
  match p with | 3 => 4 | 4 => 3 | k => k

def perm3Equiv (p : ℕ) : Fin 3 ≃ Fin 3 :=
  { toFun := perm3Fn p
    invFun := perm3Fn (perm3InvIdx p)
    left_inv := fun x => by
      match p with
      | 0 | 1 | 2 | 3 | 4 | 5 => fin_cases x <;> rfl
      | k + 6 => rfl
    right_inv := fun x => by
      match p with
      | 0 | 1 | 2 | 3 | 4 | 5 => fin_cases x <;> rfl
      | k + 6 => rfl }

def applyPerm3 (m : ℕ) (tr : Bool) (rp cp : ℕ) : ℕ :=
  pack3 fun i j =>
    if tr then get3 m (perm3Fn cp j) (perm3Fn rp i) else get3 m (perm3Fn rp i) (perm3Fn cp j)

lemma get3_applyPerm3 (m : ℕ) (tr : Bool) (rp cp : ℕ) (i j : Fin 3) :
    get3 (applyPerm3 m tr rp cp) i j =
      if tr then get3 m (perm3Fn cp j) (perm3Fn rp i) else get3 m (perm3Fn rp i) (perm3Fn cp j) := by
  unfold applyPerm3
  refine get3_pack3 (fun a b => ?_) i j
  split_ifs <;> exact Nat.mod_lt _ (by omega)

lemma avgActive_applyPerm3 {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (tr : Bool) (rp cp : ℕ) :
    avgActive Z (get3 (applyPerm3 m tr rp cp)) = avgActive Z (get3 m) := by
  have heq : get3 (applyPerm3 m tr rp cp) =
      fun i j => if tr then get3 m (perm3Equiv cp j) (perm3Equiv rp i)
                 else get3 m (perm3Equiv rp i) (perm3Equiv cp j) := by
    funext i j; exact get3_applyPerm3 m tr rp cp i j
  rw [heq]
  cases tr
  · exact avgActive_perm Z (get3 m) (perm3Equiv rp) (perm3Equiv cp)
  · simp only [↓reduceIte]
    rw [avgActive_transpose Z (fun j i => get3 m (perm3Equiv cp j) (perm3Equiv rp i))]
    exact avgActive_perm Z (get3 m) (perm3Equiv cp) (perm3Equiv rp)

structure CertData where
  n : ℕ
  R_num : ℕ
  R_den : ℕ
  isFull : Bool
  L : ℕ
  uRows : List (List (ℕ × ℤ))
  w11Rows : List (List (ℕ × ℤ))
  w01Rows : List (List (ℕ × ℤ))

def canon3Arr : Array Nat := #[0,2392648,37960,5256,5136,9232,5648,1560,4617,2363913,8713,12809,9225,5137,1026,525314,1538,2050,3,1539,4,5,6]
def canonWitArr : Array (Nat × Bool × Nat × Nat × Nat) := #[(0,false,0,0,0),(3,false,0,0,18),(4,false,0,0,20),(5,false,0,0,21),(6,false,0,0,22),(18,true,0,0,14),(19,true,2,0,16),(20,true,2,0,17),(26,true,0,0,16),(27,true,0,0,19),(34,true,0,0,17),(146,true,0,0,15),(1026,false,0,0,14),(1027,false,2,0,16),(1028,false,2,0,17),(1041,false,2,2,4),(1042,false,2,2,5),(1049,false,2,2,6),(1538,false,0,0,16),(1539,false,0,0,19),(1553,true,2,2,6),(1560,false,0,0,7),(2050,false,0,0,17),(4617,false,0,0,8),(4618,false,2,2,10),(4619,false,2,2,11),(4625,false,2,0,10),(4626,false,2,0,12),(4633,false,2,0,11),(4745,false,2,4,2),(5129,false,0,2,10),(5130,true,2,0,12),(5136,false,0,0,4),(5137,false,0,0,13),(5144,true,0,0,6),(5256,false,0,0,3),(5641,false,0,2,11),(5648,false,0,0,6),(8202,false,2,0,4),(8203,false,2,0,6),(8210,false,2,0,5),(8706,false,0,2,4),(8707,true,2,0,6),(8713,false,0,0,10),(8714,false,0,2,13),(8721,true,0,0,12),(8833,false,0,2,3),(9218,false,0,2,5),(9225,false,0,0,12),(9232,false,0,0,5),(12291,false,0,2,7),(12298,true,0,2,6),(12802,false,0,2,6),(12809,false,0,0,11),(33361,false,2,2,2),(33872,false,0,1,3),(36938,false,2,0,2),(37449,true,0,0,9),(37960,false,0,0,2),(41026,false,0,3,3),(41537,false,0,2,2),(66065,false,0,4,3),(69642,false,0,5,3),(70153,false,0,4,2),(525314,false,0,0,15),(528905,true,2,4,2),(528912,true,0,0,3),(532489,true,0,2,3),(2360329,true,2,2,2),(2360336,true,0,1,3),(2363906,true,2,0,2),(2363913,false,0,0,9),(2363920,true,0,0,2),(2367490,true,0,3,3),(2367497,true,0,2,2),(2392648,false,0,0,1),(2396225,false,0,2,1),(4195337,true,0,4,3),(4198914,true,0,5,3),(4198921,true,0,4,2),(17044040,false,0,1,1),(17076233,false,0,4,1),(18879041,false,0,3,1),(18907657,false,0,5,1)]
inductive CanonTree
  | leaf (key idx wi : ℕ)
  | branch (piv : ℕ) (lo hi : CanonTree)

def CanonTree.lookup : CanonTree → ℕ → ℕ
  | .leaf key idx _, m => if m == key then idx else 23
  | .branch piv lo hi, m => if m < piv then lo.lookup m else hi.lookup m

def CanonTree.valid : CanonTree → Bool
  | .leaf key idx wi =>
    if h : wi < canonWitArr.size then
      let e := canonWitArr[wi]
      e.1 == key && e.2.2.2.2 == idx && idx < 23
    else false
  | .branch _ lo hi => lo.valid && hi.valid

def canonTree : CanonTree :=
  (.branch 8707 (.branch 1560 (.branch 34 (.branch 18 (.branch 4 (.branch 3 (.leaf 0 0 0) (.leaf 3 18 1)) (.branch 5 (.leaf 4 20 2) (.branch 6 (.leaf 5 21 3) (.leaf 6 22 4)))) (.branch 20 (.branch 19 (.leaf 18 14 5) (.leaf 19 16 6)) (.branch 26 (.leaf 20 17 7) (.branch 27 (.leaf 26 16 8) (.leaf 27 19 9))))) (.branch 1041 (.branch 1026 (.branch 146 (.leaf 34 17 10) (.leaf 146 15 11)) (.branch 1027 (.leaf 1026 14 12) (.branch 1028 (.leaf 1027 16 13) (.leaf 1028 17 14)))) (.branch 1538 (.branch 1042 (.leaf 1041 4 15) (.branch 1049 (.leaf 1042 5 16) (.leaf 1049 6 17))) (.branch 1539 (.leaf 1538 16 18) (.branch 1553 (.leaf 1539 19 19) (.leaf 1553 6 20)))))) (.branch 5130 (.branch 4625 (.branch 4617 (.branch 2050 (.leaf 1560 7 21) (.leaf 2050 17 22)) (.branch 4618 (.leaf 4617 8 23) (.branch 4619 (.leaf 4618 10 24) (.leaf 4619 11 25)))) (.branch 4633 (.branch 4626 (.leaf 4625 10 26) (.leaf 4626 12 27)) (.branch 4745 (.leaf 4633 11 28) (.branch 5129 (.leaf 4745 2 29) (.leaf 5129 10 30))))) (.branch 5641 (.branch 5137 (.branch 5136 (.leaf 5130 12 31) (.leaf 5136 4 32)) (.branch 5144 (.leaf 5137 13 33) (.branch 5256 (.leaf 5144 6 34) (.leaf 5256 3 35)))) (.branch 8203 (.branch 5648 (.leaf 5641 11 36) (.branch 8202 (.leaf 5648 6 37) (.leaf 8202 4 38))) (.branch 8210 (.leaf 8203 6 39) (.branch 8706 (.leaf 8210 5 40) (.leaf 8706 4 41))))))) (.branch 70153 (.branch 12802 (.branch 9218 (.branch 8714 (.branch 8713 (.leaf 8707 6 42) (.leaf 8713 10 43)) (.branch 8721 (.leaf 8714 13 44) (.branch 8833 (.leaf 8721 12 45) (.leaf 8833 3 46)))) (.branch 9232 (.branch 9225 (.leaf 9218 5 47) (.leaf 9225 12 48)) (.branch 12291 (.leaf 9232 5 49) (.branch 12298 (.leaf 12291 7 50) (.leaf 12298 6 51))))) (.branch 37449 (.branch 33361 (.branch 12809 (.leaf 12802 6 52) (.leaf 12809 11 53)) (.branch 33872 (.leaf 33361 2 54) (.branch 36938 (.leaf 33872 3 55) (.leaf 36938 2 56)))) (.branch 41537 (.branch 37960 (.leaf 37449 9 57) (.branch 41026 (.leaf 37960 2 58) (.leaf 41026 3 59))) (.branch 66065 (.leaf 41537 2 60) (.branch 69642 (.leaf 66065 3 61) (.leaf 69642 3 62)))))) (.branch 2367490 (.branch 2360329 (.branch 528905 (.branch 525314 (.leaf 70153 2 63) (.leaf 525314 15 64)) (.branch 528912 (.leaf 528905 2 65) (.branch 532489 (.leaf 528912 3 66) (.leaf 532489 3 67)))) (.branch 2363906 (.branch 2360336 (.leaf 2360329 2 68) (.leaf 2360336 3 69)) (.branch 2363913 (.leaf 2363906 2 70) (.branch 2363920 (.leaf 2363913 9 71) (.leaf 2363920 2 72))))) (.branch 4198914 (.branch 2392648 (.branch 2367497 (.leaf 2367490 3 73) (.leaf 2367497 2 74)) (.branch 2396225 (.leaf 2392648 1 75) (.branch 4195337 (.leaf 2396225 1 76) (.leaf 4195337 3 77)))) (.branch 17076233 (.branch 4198921 (.leaf 4198914 3 78) (.branch 17044040 (.leaf 4198921 2 79) (.leaf 17044040 1 80))) (.branch 18879041 (.leaf 17076233 1 81) (.branch 18907657 (.leaf 18879041 1 82) (.leaf 18907657 1 83))))))))
def flagsDeg2 : Array (List Nat) := #[[],[0],[1],[3],[4],[0,0],[0,1],[0,3],[0,4],[1,1],[1,3],[1,4],[2,2],[2,5],[3,3],[3,4],[4,4],[5,5],[6,6],[6,7],[7,7]]
def flagsCore : Array (List Nat) := #[[],[0],[1],[3],[4],[0,0],[0,1],[0,3],[0,4],[1,1],[1,3],[1,4],[2,2],[2,5],[3,3],[3,4],[4,4],[5,5],[6,6],[6,7],[7,7],[0,0,0],[4,4,4],[0,0,4],[0,4,4],[0,1,3],[1,3,4],[0,0,1],[0,0,3],[0,2,2],[0,6,6],[4,2,2],[4,6,6],[0,2,5],[0,6,7],[1,2,5],[3,6,7],[2,2,2],[6,6,6],[2,8,6],[2,8,7]]
def flagsFull : Array (List Nat) := #[[],[0],[1],[3],[4],[0,0],[0,1],[0,3],[0,4],[1,1],[1,3],[1,4],[2,2],[2,5],[3,3],[3,4],[4,4],[5,5],[6,6],[6,7],[7,7],[0,0,0],[0,0,1],[0,0,3],[0,0,4],[0,1,1],[0,1,3],[0,1,4],[0,2,2],[0,2,5],[0,3,3],[0,3,4],[0,4,4],[0,5,5],[0,6,6],[0,6,7],[0,7,7],[1,1,1],[1,1,3],[1,1,4],[1,2,2],[1,2,5],[1,3,3],[1,3,4],[1,4,4],[1,5,5],[1,6,6],[1,6,7],[1,7,7],[2,2,2],[2,2,3],[2,2,4],[2,2,5],[2,3,5],[2,4,5],[2,5,5],[2,6,8],[2,7,8],[2,8,8],[3,3,3],[3,3,4],[3,4,4],[3,5,5],[3,6,6],[3,6,7],[3,7,7],[4,4,4],[4,5,5],[4,6,6],[4,6,7],[4,7,7],[5,5,5],[5,6,8],[5,7,8],[5,8,8],[6,6,6],[6,6,7],[6,7,7],[6,8,8],[7,7,7],[7,8,8],[8,8,8]]
def cert_4 : CertData := ⟨4,543,1000,true,1000000,[[(0,-3160),(1,-18964),(2,-18964),(3,-18964),(4,-18964),(5,-21218),(6,-136076),(7,-136076),(8,-244477),(9,-21218),(10,-244477),(11,-136076),(12,6172),(13,33472),(14,-21218),(15,-136076),(16,-21218),(17,6172),(18,6172),(19,33472),(20,6172),(21,115339),(22,50133),(23,50133),(24,-255812),(25,50133),(26,-1107),(27,-1107),(28,27669),(29,3928),(30,50133),(31,-1107),(32,-255812),(33,37109),(34,27669),(35,3928),(36,37109),(37,115339),(38,-255812),(39,50133),(40,27669),(41,3928),(42,-255812),(43,-1107),(44,50133),(45,37109),(46,37109),(47,3928),(48,27669),(49,-15293),(50,37109),(51,37109),(52,-52005),(53,3928),(54,3928),(55,-52005),(56,-28852),(57,-28852),(58,-20338),(59,115339),(60,50133),(61,50133),(62,27669),(63,27669),(64,3928),(65,37109),(66,115339),(67,27669),(68,37109),(69,3928),(70,27669),(71,-15293),(72,-28852),(73,-28852),(74,-20338),(75,-15293),(76,-52005),(77,-52005),(78,-20338),(79,-15293),(80,-20338),(81,-14988)],[(1,-9655),(2,9655),(3,9655),(4,-9655),(5,-1953),(8,-52979),(9,1953),(10,52979),(14,1953),(16,-1953),(21,15202),(22,138484),(23,138484),(24,196140),(25,-138484),(26,-267839),(27,267839),(28,22554),(29,-32601),(30,-138484),(31,267839),(32,196140),(33,3242),(34,22554),(35,-32601),(36,3242),(37,-15202),(38,-196140),(39,-138484),(40,-22554),(41,32601),(42,-196140),(43,-267839),(44,138484),(45,-3242),(46,-3242),(47,32601),(48,-22554),(50,-3242),(51,3242),(53,32601),(54,-32601),(56,2671),(57,-2671),(59,-15202),(60,-138484),(61,138484),(62,-22554),(63,-22554),(64,32601),(65,-3242),(66,15202),(67,22554),(68,3242),(69,-32601),(70,22554),(72,-2671),(73,2671)],[(0,-3393),(1,4516),(2,4516),(3,4516),(4,4516),(5,-42991),(6,-102552),(7,-102552),(8,-104585),(9,-42991),(10,-104585),(11,-102552),(12,10550),(13,21037),(14,-42991),(15,-102552),(16,-42991),(17,10550),(18,10550),(19,21037),(20,10550),(21,-54854),(22,-26284),(23,-26284),(24,10243),(25,-26284),(26,286511),(27,286511),(28,11844),(29,-21575),(30,-26284),(31,286511),(32,10243),(33,52247),(34,11844),(35,-21575),(36,52247),(37,-54854),(38,10243),(39,-26284),(40,11844),(41,-21575),(42,10243),(43,286511),(44,-26284),(45,52247),(46,52247),(47,-21575),(48,11844),(49,9623),(50,52247),(51,52247),(52,30090),(53,-21575),(54,-21575),(55,30090),(56,-14792),(57,-14792),(58,9693),(59,-54854),(60,-26284),(61,-26284),(62,11844),(63,11844),(64,-21575),(65,52247),(66,-54854),(67,11844),(68,52247),(69,-21575),(70,11844),(71,9623),(72,-14792),(73,-14792),(74,9693),(75,9623),(76,30090),(77,30090),(78,9693),(79,9623),(80,9693),(81,1475)],[(1,1948),(2,-5227),(3,5227),(4,-1948),(5,18),(6,1933),(7,-4229),(9,-49),(11,4229),(12,-8047),(14,49),(15,-1933),(16,-18),(17,8047),(18,17607),(20,-17607),(21,14552),(22,72841),(23,-56713),(24,-3481),(25,-45778),(26,-2798),(27,7508),(28,2861),(29,9506),(30,-2504),(31,-7508),(32,3481),(33,-2080),(34,-15817),(35,-12019),(36,13371),(37,-39048),(38,9341),(39,2504),(40,13901),(41,-639),(42,-9341),(43,2798),(44,56713),(45,-12269),(46,-18027),(47,7382),(48,20862),(49,-30662),(50,12269),(51,2080),(52,-9986),(53,639),(54,-9506),(55,9986),(56,430),(57,-1154),(58,3575),(59,39048),(60,45778),(61,-72841),(62,-13901),(63,-20862),(64,-7382),(65,18027),(66,-14552),(67,-2861),(68,-13371),(69,12019),(70,15817),(71,30662),(72,1154),(73,-430),(74,-3575),(75,67093),(76,21850),(77,-21850),(78,-7823),(79,-67093),(80,7823)],[(1,5227),(2,1948),(3,-1948),(4,-5227),(5,49),(6,-4229),(7,-1933),(9,18),(11,1933),(12,17607),(14,-18),(15,4229),(16,-49),(17,-17607),(18,8047),(20,-8047),(21,39048),(22,-2504),(23,45778),(24,-9341),(25,-56713),(26,-7508),(27,-2798),(28,-20862),(29,-7382),(30,-72841),(31,2798),(32,9341),(33,18027),(34,-13901),(35,639),(36,12269),(37,14552),(38,-3481),(39,72841),(40,-15817),(41,-12019),(42,3481),(43,7508),(44,-45778),(45,13371),(46,-2080),(47,9506),(48,2861),(49,67093),(50,-13371),(51,-18027),(52,21850),(53,12019),(54,7382),(55,-21850),(56,1154),(57,430),(58,-7823),(59,-14552),(60,56713),(61,2504),(62,15817),(63,-2861),(64,-9506),(65,2080),(66,-39048),(67,20862),(68,-12269),(69,-639),(70,13901),(71,-67093),(72,-430),(73,-1154),(74,7823),(75,30662),(76,9986),(77,-9986),(78,-3575),(79,-30662),(80,3575)],[(1,6630),(2,-6630),(3,-6630),(4,6630),(5,839),(8,-13121),(9,-839),(10,13121),(14,-839),(16,839),(21,-6788),(22,-57005),(23,-57005),(24,47656),(25,57005),(26,-65636),(27,65636),(28,-8854),(29,9241),(30,57005),(31,65636),(32,47656),(33,-22976),(34,-8854),(35,9241),(36,-22976),(37,6788),(38,-47656),(39,57005),(40,8854),(41,-9241),(42,-47656),(43,-65636),(44,-57005),(45,22976),(46,22976),(47,-9241),(48,8854),(50,22976),(51,-22976),(53,-9241),(54,9241),(56,7692),(57,-7692),(59,6788),(60,57005),(61,-57005),(62,8854),(63,8854),(64,-9241),(65,22976),(66,-6788),(67,-8854),(68,-22976),(69,9241),(70,-8854),(72,-7692),(73,7692)],[(22,-1651),(23,1651),(25,1651),(28,-410),(29,-373),(30,-1651),(33,418),(34,410),(35,373),(36,-418),(39,-1651),(40,410),(41,373),(44,1651),(45,-418),(46,418),(47,-373),(48,-410),(50,-418),(51,418),(53,373),(54,-373),(60,1651),(61,-1651),(62,410),(63,-410),(64,-373),(65,418),(67,-410),(68,-418),(69,373),(70,410)],[(1,14),(2,5),(3,-5),(4,-14),(5,-158),(6,-212),(7,-111),(9,-50),(11,111),(12,33),(14,50),(15,212),(16,158),(17,-33),(18,17),(20,-17),(21,-532),(22,-977),(23,-499),(24,-11),(25,-992),(26,-8),(27,-3),(28,83),(29,63),(30,-528),(31,3),(32,11),(33,130),(34,32),(35,130),(36,245),(37,-168),(38,-3),(39,528),(40,99),(41,-75),(42,3),(43,8),(44,499),(45,-125),(46,243),(47,136),(48,-63),(49,6),(50,125),(51,-130),(52,-62),(53,75),(54,-63),(55,62),(56,11),(57,4),(58,59),(59,168),(60,992),(61,977),(62,-99),(63,63),(64,-136),(65,-243),(66,532),(67,-83),(68,-245),(69,-130),(70,-32),(71,-6),(72,-4),(73,-11),(74,-59),(75,3),(76,-32),(77,32),(78,31),(79,-3),(80,-31)],[(1,-5),(2,14),(3,-14),(4,5),(5,50),(6,-111),(7,212),(9,-158),(11,-212),(12,17),(14,158),(15,111),(16,-50),(17,-17),(18,-33),(20,33),(21,168),(22,-528),(23,992),(24,3),(25,-499),(26,3),(27,-8),(28,63),(29,-136),(30,977),(31,8),(32,-3),(33,-243),(34,-99),(35,75),(36,125),(37,-532),(38,-11),(39,-977),(40,32),(41,130),(42,11),(43,-3),(44,-992),(45,245),(46,130),(47,63),(48,83),(49,3),(50,-245),(51,243),(52,-32),(53,-130),(54,136),(55,32),(56,-4),(57,11),(58,31),(59,532),(60,499),(61,528),(62,-32),(63,-83),(64,-63),(65,-130),(66,-168),(67,-63),(68,-125),(69,-75),(70,99),(71,-3),(72,-11),(73,4),(74,-31),(75,-6),(76,62),(77,-62),(78,-59),(79,6),(80,59)],[(6,-3),(7,3),(11,3),(12,-57),(13,107),(15,-3),(17,-57),(18,57),(19,-107),(20,57),(22,-25),(23,25),(25,-25),(28,1),(29,-6),(30,25),(33,-6),(34,-1),(35,6),(36,6),(39,25),(40,1),(41,-6),(44,25),(45,-6),(46,6),(47,6),(48,-1),(49,-255),(50,-6),(51,-6),(52,263),(53,-6),(54,-6),(55,263),(58,22),(60,-25),(61,-25),(62,1),(63,-1),(64,6),(65,6),(67,1),(68,6),(69,6),(70,-1),(71,-255),(74,22),(75,255),(76,-263),(77,-263),(78,-22),(79,255),(80,-22)]],[[(0,33734),(1,90870),(2,15229),(3,15229),(4,90870),(5,28154),(6,180592),(7,180592),(8,-326468),(9,309863),(10,93918),(11,180592),(12,-88507),(13,-6038),(14,309863),(15,180592),(16,28154),(17,-88507),(18,-88507),(19,-6038),(20,-88507)]],[]⟩
def cert_5 : CertData := ⟨5,51,100,true,100000,[[(0,751),(1,-961),(2,-961),(3,-961),(4,-961),(5,6205),(6,10139),(7,10139),(8,14351),(9,6205),(10,14351),(11,10139),(12,-2205),(13,-3468),(14,6205),(15,10139),(16,6205),(17,-2205),(18,-2205),(19,-3468),(20,-2205),(21,-6230),(22,-4769),(23,-4769),(24,27264),(25,-4769),(26,25556),(27,25556),(28,5182),(29,-13),(30,-4769),(31,25556),(32,27264),(33,-2269),(34,5182),(35,-13),(36,-2269),(37,-6230),(38,27264),(39,-4769),(40,5182),(41,-13),(42,27264),(43,25556),(44,-4769),(45,-2269),(46,-2269),(47,-13),(48,5182),(49,578),(50,-2269),(51,-2269),(52,4654),(53,-13),(54,-13),(55,4654),(56,-996),(57,-996),(58,-1488),(59,-6230),(60,-4769),(61,-4769),(62,5182),(63,5182),(64,-13),(65,-2269),(66,-6230),(67,5182),(68,-2269),(69,-13),(70,5182),(71,578),(72,-996),(73,-996),(74,-1488),(75,578),(76,4654),(77,4654),(78,-1488),(79,578),(80,-1488),(81,509)],[(1,337),(2,704),(3,-704),(4,-337),(5,1146),(6,512),(7,-180),(9,2390),(11,180),(12,-833),(14,-2390),(15,-512),(16,-1146),(17,833),(18,293),(20,-293),(21,-2579),(22,-10095),(23,-3810),(24,-12092),(25,-16005),(26,-3880),(27,-8091),(28,-533),(29,1849),(30,12991),(31,8091),(32,12092),(33,-3512),(34,1567),(35,925),(36,-123),(37,-5378),(38,-25217),(39,-12991),(40,574),(41,3114),(42,25217),(43,3880),(44,3810),(45,-4603),(46,-2978),(47,2671),(48,1581),(49,-1067),(50,4603),(51,3512),(52,-1683),(53,-3114),(54,-1849),(55,1683),(56,281),(57,585),(58,-765),(59,5378),(60,16005),(61,10095),(62,-574),(63,-1581),(64,-2671),(65,2978),(66,2579),(67,533),(68,123),(69,-925),(70,-1567),(71,1067),(72,-585),(73,-281),(74,765),(75,375),(76,592),(77,-592),(78,269),(79,-375),(80,-269)],[(1,704),(2,-337),(3,337),(4,-704),(5,2390),(6,180),(7,512),(9,-1146),(11,-512),(12,-293),(14,1146),(15,-180),(16,-2390),(17,293),(18,-833),(20,833),(21,-5378),(22,-12991),(23,-16005),(24,-25217),(25,3810),(26,-8091),(27,3880),(28,1581),(29,2671),(30,-10095),(31,-3880),(32,25217),(33,-2978),(34,574),(35,3114),(36,-4603),(37,2579),(38,12092),(39,10095),(40,-1567),(41,-925),(42,-12092),(43,8091),(44,16005),(45,123),(46,3512),(47,-1849),(48,533),(49,-375),(50,-123),(51,2978),(52,-592),(53,925),(54,-2671),(55,592),(56,585),(57,-281),(58,-269),(59,-2579),(60,-3810),(61,12991),(62,1567),(63,-533),(64,1849),(65,-3512),(66,5378),(67,-1581),(68,4603),(69,-3114),(70,-574),(71,375),(72,281),(73,-585),(74,269),(75,-1067),(76,-1683),(77,1683),(78,-765),(79,1067),(80,765)],[(1,1413),(2,-1413),(3,-1413),(4,1413),(5,2887),(8,5105),(9,-2887),(10,-5105),(14,-2887),(16,2887),(21,-1383),(22,679),(23,679),(24,-8759),(25,-679),(26,18352),(27,-18352),(28,-2555),(29,-1037),(30,-679),(31,-18352),(32,-8759),(33,-95),(34,-2555),(35,-1037),(36,-95),(37,1383),(38,8759),(39,-679),(40,2555),(41,1037),(42,8759),(43,18352),(44,679),(45,95),(46,95),(47,1037),(48,2555),(50,95),(51,-95),(53,1037),(54,-1037),(56,514),(57,-514),(59,1383),(60,-679),(61,679),(62,2555),(63,2555),(64,1037),(65,95),(66,-1383),(67,-2555),(68,-95),(69,-1037),(70,-2555),(72,-514),(73,514)],[(22,903),(23,-903),(25,-903),(28,-2586),(29,-70),(30,903),(33,-246),(34,2586),(35,70),(36,246),(39,903),(40,2586),(41,70),(44,-903),(45,246),(46,-246),(47,-70),(48,-2586),(50,246),(51,-246),(53,70),(54,-70),(60,-903),(61,903),(62,2586),(63,-2586),(64,-70),(65,-246),(67,-2586),(68,246),(69,70),(70,2586)],[(1,16),(2,-88),(3,88),(4,-16),(5,12),(6,12),(7,-18),(9,-67),(11,18),(12,63),(14,67),(15,-12),(16,-12),(17,-63),(18,-92),(20,92),(21,-80),(22,-879),(23,837),(24,525),(25,273),(26,159),(27,-858),(28,-341),(29,163),(30,45),(31,858),(32,-525),(33,234),(34,230),(35,-237),(36,-138),(37,434),(38,-2835),(39,-45),(40,351),(41,162),(42,2835),(43,-159),(44,-837),(45,-292),(46,-223),(47,236),(48,245),(49,349),(50,292),(51,-234),(52,1515),(53,-162),(54,-163),(55,-1515),(56,5),(57,-29),(58,135),(59,-434),(60,-273),(61,879),(62,-351),(63,-245),(64,-236),(65,223),(66,80),(67,341),(68,138),(69,237),(70,-230),(71,-349),(72,29),(73,-5),(74,-135),(75,-507),(76,-2203),(77,2203),(78,-196),(79,507),(80,196)],[(1,-88),(2,-16),(3,16),(4,88),(5,-67),(6,18),(7,12),(9,-12),(11,-12),(12,92),(14,12),(15,-18),(16,67),(17,-92),(18,63),(20,-63),(21,434),(22,-45),(23,273),(24,-2835),(25,-837),(26,-858),(27,-159),(28,245),(29,236),(30,-879),(31,159),(32,2835),(33,-223),(34,351),(35,162),(36,-292),(37,80),(38,-525),(39,879),(40,-230),(41,237),(42,525),(43,858),(44,-273),(45,138),(46,-234),(47,-163),(48,341),(49,507),(50,-138),(51,223),(52,2203),(53,-237),(54,-236),(55,-2203),(56,-29),(57,-5),(58,196),(59,-80),(60,837),(61,45),(62,230),(63,-341),(64,163),(65,234),(66,-434),(67,-245),(68,292),(69,-162),(70,-351),(71,-507),(72,5),(73,29),(74,-196),(75,349),(76,1515),(77,-1515),(78,135),(79,-349),(80,-135)],[(1,-8),(2,8),(3,8),(4,-8),(5,-26),(8,22),(9,26),(10,-22),(14,26),(16,-26),(21,13),(22,-9),(23,-9),(24,-38),(25,9),(26,80),(27,-80),(28,22),(29,5),(30,9),(31,-80),(32,-38),(33,1),(34,22),(35,5),(36,1),(37,-13),(38,38),(39,9),(40,-22),(41,-5),(42,38),(43,80),(44,-9),(45,-1),(46,-1),(47,-5),(48,-22),(50,-1),(51,1),(53,-5),(54,5),(56,-16),(57,16),(59,-13),(60,9),(61,-9),(62,-22),(63,-22),(64,-5),(65,-1),(66,13),(67,22),(68,1),(69,5),(70,22),(72,16),(73,-16)]],[[(0,2950),(1,14564),(2,-4995),(3,-4995),(4,14564),(5,4743),(6,33209),(7,33209),(8,-33590),(9,14235),(10,16422),(11,33209),(12,-8789),(13,-4500),(14,14235),(15,33209),(16,4743),(17,-8789),(18,-8789),(19,-4500),(20,-8789)]],[]⟩
def cert_6 : CertData := ⟨6,12,25,true,10000,[[(1,119),(2,119),(3,119),(4,119),(5,135),(6,129),(7,129),(8,-441),(9,135),(10,-441),(11,129),(12,-32),(13,-72),(14,135),(15,129),(16,135),(17,-32),(18,-32),(19,-72),(20,-32),(21,127),(22,-1664),(23,-1664),(24,-1655),(25,-1664),(26,-4672),(27,-4672),(28,87),(29,1220),(30,-1664),(31,-4672),(32,-1655),(33,34),(34,87),(35,1220),(36,34),(37,127),(38,-1655),(39,-1664),(40,87),(41,1220),(42,-1655),(43,-4672),(44,-1664),(45,34),(46,34),(47,1220),(48,87),(49,-48),(50,34),(51,34),(52,135),(53,1220),(54,1220),(55,135),(56,-251),(57,-251),(58,32),(59,127),(60,-1664),(61,-1664),(62,87),(63,87),(64,1220),(65,34),(66,127),(67,87),(68,34),(69,1220),(70,87),(71,-48),(72,-251),(73,-251),(74,32),(75,-48),(76,135),(77,135),(78,32),(79,-48),(80,32)],[(1,-95),(2,95),(3,95),(4,-95),(5,-190),(8,-19),(9,190),(10,19),(14,190),(16,-190),(21,-1538),(22,-757),(23,-757),(24,-45),(25,757),(26,-15),(27,15),(28,630),(29,243),(30,757),(31,15),(32,-45),(33,-183),(34,630),(35,243),(36,-183),(37,1538),(38,45),(39,757),(40,-630),(41,-243),(42,45),(43,-15),(44,-757),(45,183),(46,183),(47,-243),(48,-630),(50,183),(51,-183),(53,-243),(54,243),(56,-156),(57,156),(59,1538),(60,757),(61,-757),(62,-630),(63,-630),(64,-243),(65,183),(66,-1538),(67,630),(68,-183),(69,243),(70,630),(72,156),(73,-156)],[(1,-4),(2,5),(3,-5),(4,4),(5,18),(6,12),(7,-85),(9,-24),(11,85),(14,24),(15,-12),(16,-18),(18,-5),(20,5),(21,188),(22,400),(23,-404),(24,-826),(25,-297),(26,-646),(27,867),(28,-72),(29,-132),(30,-303),(31,-867),(32,826),(33,-83),(34,-84),(35,-47),(36,106),(37,-252),(38,1107),(39,303),(40,100),(41,152),(42,-1107),(43,646),(44,404),(45,55),(46,-86),(47,88),(48,109),(49,5),(50,-55),(51,83),(52,3),(53,-152),(54,132),(55,-3),(56,45),(57,-60),(58,-5),(59,252),(60,297),(61,-400),(62,-100),(63,-109),(64,-88),(65,86),(66,-188),(67,72),(68,-106),(69,47),(70,84),(71,-5),(72,60),(73,-45),(74,5),(75,-35),(76,-24),(77,24),(78,36),(79,35),(80,-36)],[(1,5),(2,4),(3,-4),(4,-5),(5,-24),(6,85),(7,12),(9,-18),(11,-12),(12,5),(14,18),(15,-85),(16,24),(17,-5),(21,-252),(22,303),(23,-297),(24,1107),(25,404),(26,867),(27,646),(28,109),(29,88),(30,400),(31,-646),(32,-1107),(33,-86),(34,100),(35,152),(36,55),(37,-188),(38,826),(39,-400),(40,84),(41,47),(42,-826),(43,-867),(44,297),(45,-106),(46,83),(47,132),(48,72),(49,35),(50,106),(51,86),(52,24),(53,-47),(54,-88),(55,-24),(56,-60),(57,-45),(58,-36),(59,188),(60,-404),(61,-303),(62,-84),(63,-72),(64,-132),(65,-83),(66,252),(67,-109),(68,-55),(69,-152),(70,-100),(71,-35),(72,45),(73,60),(74,36),(75,5),(76,3),(77,-3),(78,-5),(79,-5),(80,5)],[(1,-96),(2,96),(3,96),(4,-96),(5,-173),(8,-1),(9,173),(10,1),(14,173),(16,-173),(21,164),(22,-230),(23,-230),(24,-19),(25,230),(26,15),(27,-15),(28,115),(29,-244),(30,230),(31,-15),(32,-19),(33,-132),(34,115),(35,-244),(36,-132),(37,-164),(38,19),(39,230),(40,-115),(41,244),(42,19),(43,15),(44,-230),(45,132),(46,132),(47,244),(48,-115),(50,132),(51,-132),(53,244),(54,-244),(56,-58),(57,58),(59,-164),(60,230),(61,-230),(62,-115),(63,-115),(64,244),(65,132),(66,164),(67,115),(68,-132),(69,-244),(70,115),(72,58),(73,-58)],[(22,32),(23,-32),(25,-32),(28,5),(29,-188),(30,32),(33,-55),(34,-5),(35,188),(36,55),(39,32),(40,-5),(41,188),(44,-32),(45,55),(46,-55),(47,-188),(48,5),(50,55),(51,-55),(53,188),(54,-188),(60,-32),(61,32),(62,-5),(63,5),(64,-188),(65,-55),(67,5),(68,55),(69,188),(70,-5)]],[[(0,106),(1,1154),(2,-368),(3,-368),(4,1154),(5,-922),(6,1448),(7,1448),(8,-4376),(9,501),(10,196),(11,1448),(12,-391),(13,-15),(14,501),(15,1448),(16,-922),(17,-391),(18,-391),(19,-15),(20,-391)]],[]⟩
def cert_7 : CertData := ⟨7,9,20,true,10000,[[(1,16),(2,16),(3,16),(4,16),(5,48),(6,19),(7,19),(8,-356),(9,48),(10,-356),(11,19),(12,-10),(13,-23),(14,48),(15,19),(16,48),(17,-10),(18,-10),(19,-23),(20,-10),(21,68),(22,-728),(23,-728),(24,-1296),(25,-728),(26,-2220),(27,-2220),(28,19),(29,469),(30,-728),(31,-2220),(32,-1296),(33,81),(34,19),(35,469),(36,81),(37,68),(38,-1296),(39,-728),(40,19),(41,469),(42,-1296),(43,-2220),(44,-728),(45,81),(46,81),(47,469),(48,19),(49,-10),(50,81),(51,81),(52,40),(53,469),(54,469),(55,40),(56,-42),(57,-42),(58,10),(59,68),(60,-728),(61,-728),(62,19),(63,19),(64,469),(65,81),(66,68),(67,19),(68,81),(69,469),(70,19),(71,-10),(72,-42),(73,-42),(74,10),(75,-10),(76,40),(77,40),(78,10),(79,-10),(80,10),(81,-7)],[(1,6),(2,10),(3,-10),(4,-6),(5,34),(6,-111),(7,30),(9,59),(11,-30),(12,-9),(14,-59),(15,111),(16,-34),(17,9),(21,228),(22,-518),(23,341),(24,-544),(25,-400),(26,-234),(27,-411),(28,-93),(29,-78),(30,-90),(31,411),(32,544),(34,-96),(35,-38),(36,14),(37,401),(38,-956),(39,90),(40,-165),(41,-113),(42,956),(43,234),(44,-341),(45,7),(46,16),(47,-91),(48,-167),(49,-10),(50,-7),(52,35),(53,113),(54,78),(55,-35),(56,54),(57,95),(58,31),(59,-401),(60,400),(61,518),(62,165),(63,167),(64,91),(65,-16),(66,-228),(67,93),(68,-14),(69,38),(70,96),(71,10),(72,-95),(73,-54),(74,-31),(76,-9),(77,9),(78,-8),(80,8)],[(1,10),(2,-6),(3,6),(4,-10),(5,59),(6,-30),(7,-111),(9,-34),(11,111),(14,34),(15,30),(16,-59),(18,-9),(20,9),(21,401),(22,90),(23,-400),(24,-956),(25,-341),(26,-411),(27,234),(28,-167),(29,-91),(30,-518),(31,-234),(32,956),(33,16),(34,-165),(35,-113),(36,7),(37,-228),(38,544),(39,518),(40,96),(41,38),(42,-544),(43,411),(44,400),(45,-14),(47,78),(48,93),(50,14),(51,-16),(52,9),(53,-38),(54,91),(55,-9),(56,95),(57,-54),(58,8),(59,228),(60,341),(61,-90),(62,-96),(63,-93),(64,-78),(66,-401),(67,167),(68,-7),(69,113),(70,165),(72,54),(73,-95),(74,-8),(75,-10),(76,35),(77,-35),(78,31),(79,10),(80,-31)],[(1,-87),(2,87),(3,87),(4,-87),(5,-201),(8,-1),(9,201),(10,1),(14,201),(16,-201),(21,-243),(22,-214),(23,-214),(24,-5),(25,214),(28,216),(29,28),(30,214),(32,-5),(33,-56),(34,216),(35,28),(36,-56),(37,243),(38,5),(39,214),(40,-216),(41,-28),(42,5),(44,-214),(45,56),(46,56),(47,-28),(48,-216),(50,56),(51,-56),(53,-28),(54,28),(56,-50),(57,50),(59,243),(60,214),(61,-214),(62,-216),(63,-216),(64,-28),(65,56),(66,-243),(67,216),(68,-56),(69,28),(70,216),(72,50),(73,-50)],[(22,31),(23,-31),(25,-31),(28,3),(29,-267),(30,31),(33,-69),(34,-3),(35,267),(36,69),(39,31),(40,-3),(41,267),(44,-31),(45,69),(46,-69),(47,-267),(48,3),(50,69),(51,-69),(53,267),(54,-267),(60,-31),(61,31),(62,-3),(63,3),(64,-267),(65,-69),(67,3),(68,69),(69,267),(70,-3)]],[[(0,51),(1,538),(2,-58),(3,-58),(4,538),(5,-169),(6,567),(7,567),(8,-3746),(9,949),(10,13),(11,567),(12,-243),(13,94),(14,949),(15,567),(16,-169),(17,-243),(18,-243),(19,94),(20,-243)]],[[(1,743),(2,-743),(3,-6),(4,6),(5,-828),(7,80),(8,62),(9,828),(10,-62),(11,-80),(18,-322),(20,322)]]⟩
def cert_8 : CertData := ⟨8,43,100,false,1000,[[(1,-3),(2,1),(4,-4),(5,-5),(6,4),(7,3),(8,-20),(9,1),(10,25),(11,10),(13,-1),(15,6),(16,-5),(17,1),(19,-1),(20,1),(21,-54),(22,24),(23,-155),(24,14),(25,-161),(26,-60),(27,-12),(28,-26),(29,26),(30,26),(31,2),(32,11),(33,15),(34,17),(35,36),(36,25),(39,-12),(40,-2)],[(1,-1),(2,-1),(3,1),(6,-6),(7,-3),(8,2),(9,-2),(10,-7),(11,-4),(13,1),(14,2),(15,6),(16,-2),(21,6),(22,2),(23,-73),(24,86),(25,-50),(26,115),(27,-21),(28,21),(29,-2),(30,-3),(31,13),(32,-15),(33,-21),(34,-27),(35,-8),(36,27),(40,5)]],[[(0,-21),(1,-83),(2,12),(3,12),(4,-83),(5,-111),(6,-323),(7,-323),(8,-150),(9,-184),(10,-395),(11,-323),(12,82),(13,113),(14,-184),(15,-323),(16,-111),(17,82),(18,82),(19,113),(20,82)],[(0,-3),(1,-18),(2,-21),(3,-21),(4,-18),(5,-2),(6,85),(7,85),(8,396),(9,-104),(10,34),(11,85),(12,13),(13,-22),(14,-104),(15,85),(16,-2),(17,13),(18,13),(19,-22),(20,13)]],[[(0,6),(1,7),(2,7),(3,19),(4,19),(5,-10),(6,63),(7,-31),(8,299),(9,-10),(10,299),(11,-31),(12,-8),(13,-42),(14,171),(15,77),(16,171),(17,-50),(18,-22),(19,-12),(20,-22)],[(1,19),(2,-19),(5,-78),(7,2),(8,2),(9,78),(10,-2),(11,-2),(18,-1),(20,1)]]⟩
def cert_9 : CertData := ⟨9,41,100,false,10000,[[(1,-38),(4,-27),(5,-78),(6,59),(7,31),(8,-166),(9,23),(10,180),(11,73),(15,13),(16,-35),(21,-424),(22,174),(23,-1020),(24,-352),(25,-1010),(26,-943),(27,88),(28,-237),(29,219),(30,230),(31,-30),(32,169),(33,186),(34,261),(35,298),(36,25),(39,-93),(40,-32)],[(1,-15),(4,-9),(5,-10),(6,-45),(7,-18),(8,-17),(9,-9),(10,-21),(11,-21),(14,17),(15,38),(16,-26),(21,24),(22,53),(23,-915),(24,790),(25,-623),(26,831),(27,-239),(28,80),(31,130),(32,-66),(33,-125),(34,-199),(35,-37),(36,231),(40,32)]],[[(0,-111),(1,-713),(2,134),(3,134),(4,-713),(5,-488),(6,-2115),(7,-2115),(8,-732),(9,-958),(10,-2614),(11,-2115),(12,493),(13,621),(14,-958),(15,-2115),(16,-488),(17,493),(18,493),(19,621),(20,493)],[(1,-71),(2,-157),(3,-157),(4,-71),(5,-101),(6,653),(7,653),(8,3108),(9,-824),(10,327),(11,653),(12,79),(13,-180),(14,-824),(15,653),(16,-101),(17,79),(18,79),(19,-180),(20,79)]],[[(0,50),(3,180),(4,180),(5,128),(6,743),(7,-327),(8,3290),(9,128),(10,3290),(11,-327),(12,-61),(13,-435),(14,1684),(15,785),(16,1684),(17,-442),(18,-193),(19,-114),(20,-193)],[(1,-185),(2,185),(5,541),(7,-11),(8,-11),(9,-541),(10,11),(11,11),(18,34),(20,-34)]]⟩
def cert_10 : CertData := ⟨10,2,5,false,10000,[[(1,-42),(2,6),(3,-4),(4,-18),(5,-109),(6,49),(7,26),(8,-151),(9,21),(10,146),(11,49),(12,6),(13,-6),(14,-5),(15,8),(16,-30),(17,4),(18,8),(21,-278),(22,120),(23,-887),(24,-551),(25,-816),(26,-1003),(27,85),(28,-196),(29,177),(30,189),(31,-16),(32,138),(33,175),(34,276),(35,226),(37,-5),(38,-5),(39,-68),(40,-30)],[(1,-27),(3,6),(4,-12),(5,-48),(6,-27),(7,-13),(8,-49),(10,8),(12,4),(14,15),(15,23),(16,-29),(20,3),(21,127),(22,63),(23,-1117),(24,694),(25,-707),(26,561),(27,-188),(28,-11),(29,28),(30,21),(31,105),(32,7),(33,-67),(34,-131),(35,23),(36,166),(37,-15),(38,-15),(39,-13),(40,19)]],[[(0,-64),(1,-545),(2,137),(3,137),(4,-545),(5,-310),(6,-1556),(7,-1556),(8,-804),(9,-414),(10,-1929),(11,-1556),(12,317),(13,426),(14,-414),(15,-1556),(16,-310),(17,317),(18,317),(19,426),(20,317)],[(0,-13),(1,-89),(2,-115),(3,-115),(4,-89),(5,-45),(6,427),(7,427),(8,2631),(9,-732),(10,174),(11,427),(12,76),(13,-122),(14,-732),(15,427),(16,-45),(17,76),(18,76),(19,-122),(20,76)]],[[(0,20),(1,-180),(2,-180),(3,151),(4,151),(5,35),(6,184),(7,-354),(8,3190),(9,35),(10,3190),(11,-354),(12,139),(13,-414),(14,1518),(15,657),(16,1518),(17,-358),(18,-91),(19,-182),(20,-91)],[(1,269),(2,-269),(5,-651),(7,12),(8,12),(9,651),(10,-12),(11,-12),(14,3),(16,-3),(18,-63),(20,63)]]⟩
def cert_11 : CertData := ⟨11,39,100,false,10000,[[(1,-44),(2,5),(4,-15),(5,-132),(6,29),(7,17),(8,-146),(9,16),(10,122),(11,29),(12,8),(13,-4),(14,-7),(15,15),(16,-37),(17,4),(18,10),(21,-171),(22,101),(23,-1058),(24,-467),(25,-827),(26,-848),(27,17),(28,-158),(29,146),(30,156),(31,27),(32,94),(33,143),(34,235),(35,159),(36,54),(37,-10),(38,-10),(39,-52),(40,-21)],[(1,-19),(3,5),(4,-8),(5,-38),(6,-24),(7,-15),(8,-35),(10,-11),(12,3),(14,16),(15,9),(16,-24),(21,147),(22,40),(23,-990),(24,714),(25,-521),(26,617),(27,-155),(28,-17),(29,10),(31,77),(32,24),(33,-73),(34,-146),(35,20),(36,103),(37,-13),(38,-13),(39,-6),(40,17)]],[[(0,-34),(1,-369),(2,139),(3,139),(4,-369),(5,-215),(6,-1189),(7,-1189),(8,-1422),(9,66),(10,-1393),(11,-1189),(12,185),(13,337),(14,66),(15,-1189),(16,-215),(17,185),(18,185),(19,337),(20,185)],[(0,-14),(1,-129),(2,-61),(3,-61),(4,-129),(5,-47),(6,114),(7,114),(8,1902),(9,-558),(10,-134),(11,114),(12,85),(13,-30),(14,-558),(15,114),(16,-47),(17,85),(18,85),(19,-30),(20,85)]],[[(1,-270),(2,-270),(3,130),(4,130),(5,-25),(7,-397),(8,2969),(9,-25),(10,2969),(11,-397),(12,224),(13,-400),(14,1357),(15,515),(16,1357),(17,-291),(18,-34),(19,-225),(20,-34)],[(1,309),(2,-309),(5,-698),(7,13),(8,12),(9,698),(10,-12),(11,-13),(14,2),(16,-2),(18,-75),(20,75)]]⟩
def cert_12 : CertData := ⟨12,407,1250,false,10000,[[(1,-33),(2,3),(4,-11),(5,-106),(6,15),(7,9),(8,-105),(9,10),(10,72),(11,20),(12,7),(13,-3),(14,-9),(15,20),(16,-35),(17,4),(18,9),(19,-4),(20,2),(21,-65),(22,60),(23,-690),(24,-151),(25,-641),(26,-537),(27,-29),(28,-97),(29,75),(30,80),(31,27),(32,36),(33,86),(34,137),(35,91),(36,73),(37,-7),(38,-7),(39,-25),(40,-10)],[(1,-8),(3,4),(4,-5),(5,-5),(6,-14),(7,-9),(8,-53),(10,-17),(11,-7),(14,15),(15,-7),(16,-11),(21,86),(22,14),(23,-604),(24,369),(25,-161),(26,413),(27,-60),(28,-4),(30,-5),(31,42),(32,34),(33,-46),(34,-88),(35,11),(36,26),(37,-6),(38,-6),(40,8)]],[[(0,7),(1,90),(2,-90),(3,-90),(4,90),(5,129),(6,489),(7,489),(8,1844),(9,-287),(10,192),(11,489),(12,-35),(13,-169),(14,-287),(15,489),(16,129),(17,-35),(18,-35),(19,-169),(20,-35)]],[[(1,-264),(2,-264),(3,162),(4,162),(5,-76),(6,60),(7,-422),(8,1992),(9,-76),(10,1992),(11,-422),(12,173),(13,-358),(14,1043),(15,223),(16,1043),(17,-214),(18,-8),(19,-180),(20,-8)],[(1,340),(2,-340),(5,-484),(7,13),(8,10),(9,484),(10,-10),(11,-13),(14,-2),(16,2),(18,-97),(20,97)]]⟩
def cert_13 : CertData := ⟨13,3117,10000,false,10000,[[(1,-26),(2,3),(4,-8),(5,-94),(6,11),(7,7),(8,-86),(9,9),(10,54),(11,15),(12,6),(13,-3),(14,-7),(15,15),(16,-26),(17,3),(18,7),(19,-4),(21,-58),(22,42),(23,-507),(24,-133),(25,-527),(26,-485),(27,-15),(28,-70),(29,57),(30,61),(31,17),(32,23),(33,73),(34,119),(35,72),(36,60),(37,-4),(38,-4),(39,-18),(40,-8)],[(1,-7),(3,3),(4,-4),(5,-8),(6,-11),(7,-8),(8,-56),(10,-12),(11,-5),(14,11),(15,-5),(16,-8),(21,66),(22,13),(23,-551),(24,288),(25,-126),(26,321),(27,-44),(28,-8),(31,35),(32,32),(33,-32),(34,-63),(35,12),(36,19),(37,-4),(38,-4),(40,6)]],[[(0,6),(1,97),(2,-77),(3,-77),(4,97),(5,122),(6,414),(7,414),(8,1643),(9,-260),(10,138),(11,414),(12,-35),(13,-158),(14,-260),(15,414),(16,122),(17,-35),(18,-35),(19,-158),(20,-35)]],[[(1,249),(2,249),(3,-137),(4,-137),(5,96),(6,-95),(7,383),(8,-1716),(9,96),(10,-1716),(11,383),(12,-151),(13,338),(14,-858),(15,-123),(16,-858),(17,164),(19,171)],[(1,328),(2,-328),(5,-375),(7,13),(8,10),(9,375),(10,-10),(11,-13),(14,-4),(16,4),(18,-93),(20,93)]]⟩
def cert_14 : CertData := ⟨14,599,2000,false,10000,[[(1,-21),(2,2),(4,-5),(5,-81),(6,9),(7,5),(8,-76),(9,8),(10,40),(11,12),(12,5),(13,-3),(14,-5),(15,12),(16,-19),(17,2),(18,5),(19,-4),(21,-49),(22,29),(23,-402),(24,-110),(25,-452),(26,-433),(27,-8),(28,-53),(29,44),(30,48),(31,13),(32,16),(33,62),(34,102),(35,58),(36,50),(37,-2),(38,-2),(39,-14),(40,-7)],[(1,-6),(3,2),(4,-3),(5,-9),(6,-9),(7,-7),(8,-52),(10,-9),(11,-4),(14,8),(15,-4),(16,-6),(21,52),(22,10),(23,-486),(24,237),(25,-95),(26,269),(27,-34),(28,-8),(29,3),(31,29),(32,27),(33,-25),(34,-49),(35,10),(36,15),(37,-3),(38,-3),(40,4)]],[[(0,5),(1,88),(2,-65),(3,-65),(4,88),(5,103),(6,338),(7,338),(8,1482),(9,-236),(10,92),(11,338),(12,-30),(13,-142),(14,-236),(15,338),(16,103),(17,-30),(18,-30),(19,-142),(20,-30)]],[[(1,227),(2,227),(3,-116),(4,-116),(5,96),(6,-117),(7,348),(8,-1527),(9,96),(10,-1527),(11,348),(12,-127),(13,328),(14,-716),(15,-62),(16,-716),(17,130),(18,-9),(19,156),(20,-9)],[(1,-322),(2,322),(3,1),(4,-1),(5,290),(7,-14),(8,-10),(9,-290),(10,10),(11,14),(14,6),(16,-6),(18,90),(20,-90)],[(1,-54),(2,54),(5,-82),(7,1),(8,1),(9,82),(10,-1),(11,-1),(14,3),(16,-3),(18,20),(20,-20)]]⟩
def cert_15 : CertData := ⟨15,1443,5000,false,10000,[[(1,-17),(5,-70),(6,7),(8,-70),(9,7),(10,30),(11,9),(15,9),(16,-13),(18,4),(21,-40),(22,20),(23,-340),(24,-92),(25,-398),(26,-385),(27,-4),(28,-41),(29,35),(30,38),(31,11),(32,12),(33,52),(34,87),(35,47),(36,41),(39,-11),(40,-5)],[(1,-5),(5,-9),(6,-8),(7,-6),(8,-44),(10,-7),(14,7),(21,41),(22,8),(23,-418),(24,204),(25,-73),(26,240),(27,-29),(28,-7),(31,24),(32,23),(33,-22),(34,-42),(35,8),(36,11)]],[[(1,69),(2,-53),(3,-53),(4,69),(5,76),(6,260),(7,260),(8,1332),(9,-205),(10,55),(11,260),(12,-22),(13,-123),(14,-205),(15,260),(16,76),(17,-22),(18,-22),(19,-123),(20,-22)]],[[(1,198),(2,198),(3,-98),(4,-98),(5,82),(6,-131),(7,317),(8,-1400),(9,82),(10,-1400),(11,317),(12,-101),(13,323),(14,-597),(15,-18),(16,-597),(17,104),(19,138)],[(1,323),(2,-323),(5,-207),(7,16),(8,11),(9,207),(10,-11),(11,-16),(14,-9),(16,9),(18,-89),(20,89)],[(1,66),(2,-66),(5,140),(7,-4),(8,-4),(9,-140),(10,4),(11,4),(14,-4),(16,4),(18,-24),(20,24)]]⟩
def cert_16 : CertData := ⟨16,697,2500,false,10000,[[(1,-13),(2,1),(4,-2),(5,-59),(6,7),(7,4),(8,-66),(9,6),(10,21),(11,8),(12,3),(13,-2),(14,-2),(15,8),(16,-9),(18,3),(19,-3),(21,-35),(22,12),(23,-291),(24,-89),(25,-352),(26,-344),(27,-2),(28,-31),(29,28),(30,30),(31,9),(32,10),(33,44),(34,74),(35,37),(36,33),(39,-9),(40,-4)],[(1,-5),(3,1),(4,-2),(5,-10),(6,-7),(7,-5),(8,-35),(10,-5),(11,-2),(14,5),(15,-2),(16,-2),(21,32),(22,6),(23,-352),(24,179),(25,-57),(26,222),(27,-24),(28,-7),(29,3),(30,2),(31,19),(32,19),(33,-20),(34,-37),(35,7),(36,8),(37,-2),(38,-2),(39,-2),(40,3)]],[[(1,58),(2,-41),(3,-41),(4,58),(5,54),(6,186),(7,186),(8,1159),(9,-168),(10,29),(11,186),(12,-18),(13,-103),(14,-168),(15,186),(16,54),(17,-18),(18,-18),(19,-103),(20,-18)]],[[(1,171),(2,171),(3,-81),(4,-81),(5,68),(6,-149),(7,287),(8,-1319),(9,68),(10,-1319),(11,287),(12,-79),(13,321),(14,-494),(15,18),(16,-494),(17,84),(18,-9),(19,120),(20,-9)],[(1,326),(2,-326),(3,-3),(4,3),(5,-127),(7,18),(8,12),(9,127),(10,-12),(11,-18),(14,-15),(16,15),(18,-88),(20,88)],[(1,46),(2,-46),(3,-1),(4,1),(5,163),(7,-8),(8,-8),(9,-163),(10,8),(11,8),(14,-6),(16,6),(18,-17),(20,17)]]⟩
def cert_17 : CertData := ⟨17,27,100,false,10000,[[(1,-10),(5,-49),(6,7),(7,4),(8,-62),(9,5),(10,15),(11,7),(15,7),(16,-5),(21,-31),(22,4),(23,-225),(24,-112),(25,-301),(26,-316),(28,-22),(29,23),(30,24),(31,6),(32,7),(33,37),(34,63),(35,26),(36,24),(39,-8),(40,-4)],[(1,-4),(5,-11),(6,-6),(7,-4),(8,-29),(10,-4),(14,4),(21,23),(22,5),(23,-295),(24,153),(25,-55),(26,199),(27,-20),(28,-7),(29,4),(30,3),(31,16),(32,15),(33,-17),(34,-32),(35,7),(36,8)]],[[(1,53),(2,-27),(3,-27),(4,53),(5,37),(6,107),(7,107),(8,930),(9,-118),(10,13),(11,107),(12,-16),(13,-81),(14,-118),(15,107),(16,37),(17,-16),(18,-16),(19,-81),(20,-16)]],[[(1,327),(2,-327),(3,-5),(4,5),(5,-53),(7,19),(8,9),(9,53),(10,-9),(11,-19),(14,-25),(16,25),(18,-85),(20,85)],[(1,-143),(2,-143),(3,62),(4,62),(5,-54),(6,167),(7,-251),(8,1283),(9,-54),(10,1283),(11,-251),(12,59),(13,-320),(14,393),(15,-48),(16,393),(17,-66),(19,-102)],[(1,18),(2,-18),(5,160),(7,-16),(8,-14),(9,-160),(10,14),(11,16),(14,-8),(16,8),(18,-8),(20,8)]]⟩
def cert_18 : CertData := ⟨18,2619,10000,false,10000,[[(1,-8),(5,-39),(6,8),(7,6),(8,-23),(9,3),(10,9),(11,5),(12,2),(13,-1),(14,-2),(15,5),(16,-1),(18,2),(19,-2),(21,-29),(22,-1),(23,57),(24,-184),(25,-127),(26,-314),(27,13),(28,-5),(29,18),(30,19),(31,-7),(32,-6),(33,29),(34,54),(35,5),(36,5),(39,-6),(40,-3)],[(1,-4),(5,-15),(6,-2),(7,-1),(8,56),(9,-1),(10,-7),(11,-4),(14,1),(15,-4),(16,3),(21,11),(22,3),(23,272),(24,27),(25,224),(26,123),(27,6),(28,14),(29,6),(30,5),(31,-10),(32,-10),(33,-20),(34,-30),(35,-16),(36,-16),(37,-1),(38,-1),(39,-3),(40,1)],[(1,2),(5,6),(6,2),(7,1),(8,13),(9,-1),(10,1),(14,-1),(16,1),(21,-5),(22,-1),(23,113),(24,-47),(25,36),(26,-60),(27,6),(28,4),(29,-3),(30,-3),(31,-6),(32,-6),(33,5),(34,9),(35,-4),(36,-4),(39,1),(40,-1)]],[[(1,46),(2,-13),(3,-13),(4,46),(5,26),(6,26),(7,26),(8,708),(9,-63),(10,4),(11,26),(12,-14),(13,-61),(14,-63),(15,26),(16,26),(17,-14),(18,-14),(19,-61),(20,-14)]],[[(1,325),(2,-325),(3,-8),(4,8),(5,-5),(7,14),(8,-4),(9,5),(10,4),(11,-14),(14,-39),(16,39),(18,-81),(20,81)],[(1,-116),(2,-116),(3,43),(4,43),(5,-41),(6,170),(7,-206),(8,1270),(9,-41),(10,1270),(11,-206),(12,41),(13,-314),(14,296),(15,-69),(16,296),(17,-51),(18,8),(19,-85),(20,8)],[(3,2),(4,-2),(5,-133),(7,21),(8,19),(9,133),(10,-19),(11,-21),(14,10),(16,-10),(18,2),(20,-2)]]⟩
def cert_19 : CertData := ⟨19,509,2000,false,10000,[[(1,-7),(5,-35),(6,8),(7,5),(8,-25),(9,2),(10,7),(11,4),(12,1),(13,-1),(15,4),(16,-1),(18,2),(19,-1),(21,-26),(22,-2),(23,51),(24,-191),(25,-111),(26,-297),(27,11),(28,-3),(29,15),(30,16),(31,-7),(32,-7),(33,25),(34,48),(35,2),(36,2),(39,-6),(40,-3)],[(1,-3),(5,-11),(6,-2),(7,-1),(8,43),(10,-5),(11,-3),(14,1),(15,-3),(16,2),(21,7),(22,3),(23,192),(24,38),(25,172),(26,109),(27,4),(28,10),(29,5),(30,4),(31,-6),(32,-6),(33,-16),(34,-26),(35,-10),(36,-10),(37,-1),(38,-1),(39,-2),(40,1)]],[[(1,38),(2,-4),(3,-4),(4,38),(5,21),(6,-38),(7,-38),(8,589),(9,-29),(11,-38),(12,-12),(13,-44),(14,-29),(15,-38),(16,21),(17,-12),(18,-12),(19,-44),(20,-12)]],[[(1,316),(2,-316),(3,-10),(4,10),(5,15),(7,7),(8,-19),(9,-15),(10,19),(11,-7),(14,-50),(16,50),(18,-75),(20,75)],[(1,-96),(2,-96),(3,28),(4,28),(5,-33),(6,160),(7,-155),(8,1254),(9,-33),(10,1254),(11,-155),(12,31),(13,-294),(14,218),(15,-76),(16,218),(17,-39),(18,8),(19,-74),(20,8)],[(1,-4),(2,4),(3,-2),(4,2),(5,92),(7,-19),(8,-16),(9,-92),(10,16),(11,19),(14,-9),(16,9)]]⟩
def cert_20 : CertData := ⟨20,2477,10000,false,10000,[[(1,-6),(5,-32),(6,7),(7,5),(8,-31),(9,2),(10,6),(11,4),(12,1),(15,4),(16,-2),(18,1),(21,-23),(22,-3),(23,28),(24,-201),(25,-119),(26,-287),(27,11),(28,-1),(29,14),(30,15),(31,-7),(32,-7),(33,22),(34,43),(35,1),(36,2),(39,-5),(40,-2)],[(1,2),(5,8),(6,2),(7,1),(8,-21),(10,2),(11,2),(14,-1),(15,2),(16,-1),(21,-5),(22,-2),(23,-82),(24,-31),(25,-91),(26,-75),(28,-4),(29,-3),(30,-3),(31,2),(32,2),(33,10),(34,17),(35,4),(36,4),(39,1),(40,-1)]],[[(1,37),(4,37),(5,21),(6,-77),(7,-77),(8,542),(9,-12),(10,-2),(11,-77),(12,-11),(13,-32),(14,-12),(15,-77),(16,21),(17,-11),(18,-11),(19,-32),(20,-11)]],[[(1,306),(2,-306),(3,-11),(4,11),(5,22),(7,4),(8,-28),(9,-22),(10,28),(11,-4),(14,-55),(16,55),(18,-69),(20,69)],[(1,-80),(2,-80),(3,18),(4,18),(5,-26),(6,145),(7,-107),(8,1233),(9,-26),(10,1233),(11,-107),(12,24),(13,-255),(14,164),(15,-75),(16,164),(17,-29),(18,7),(19,-63),(20,7)]]⟩
def cert_21 : CertData := ⟨21,1207,5000,false,10000,[[(1,-5),(5,-29),(6,6),(7,5),(8,-32),(9,2),(10,5),(11,4),(12,1),(15,4),(16,-2),(18,1),(21,-20),(22,-4),(23,9),(24,-188),(25,-114),(26,-256),(27,9),(29,12),(30,13),(31,-7),(32,-6),(33,21),(34,38),(35,3),(36,4),(39,-4),(40,-2)],[(1,-1),(5,-5),(6,-1),(7,-1),(8,8),(10,-1),(11,-1),(14,1),(15,-1),(16,1),(21,3),(22,2),(23,3),(24,42),(25,33),(26,65),(27,-2),(28,1),(29,3),(30,3),(31,1),(32,1),(33,-7),(34,-12),(35,-1),(36,-1),(39,-1),(40,1)]],[[(1,28),(2,2),(3,2),(4,28),(5,18),(6,-82),(7,-82),(8,463),(10,-2),(11,-82),(12,-9),(13,-34),(15,-82),(16,18),(17,-9),(18,-9),(19,-34),(20,-9)],[(6,46),(7,-46),(11,-46),(12,-6),(13,-119),(15,46),(17,-6),(18,6),(19,119),(20,6)]],[[(1,295),(2,-295),(3,-11),(4,11),(5,26),(7,7),(8,-32),(9,-26),(10,32),(11,-7),(14,-57),(16,57),(18,-63),(20,63)],[(1,-68),(2,-68),(3,10),(4,10),(5,-17),(6,127),(7,-71),(8,1187),(9,-17),(10,1187),(11,-71),(12,19),(13,-224),(14,118),(15,-63),(16,118),(17,-21),(18,6),(19,-56),(20,6)]]⟩

def canonCode (idx : ℕ) : ℕ := canon3Arr.getD idx 0

noncomputable def avgCanon {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (idx : ℕ) : ℝ :=
  avgActive Z (get3 (canonCode idx))

def canonIdxOf (m : ℕ) : ℕ := canonTree.lookup m

private lemma canonWitArr_valid :
    (List.range canonWitArr.size).all (fun wi =>
      if h : wi < canonWitArr.size then
        let e := canonWitArr[wi]
        e.2.2.2.2 < 23 && applyPerm3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 == canonCode e.2.2.2.2
      else false) = true := by
  decide

private lemma canonTree_valid : canonTree.valid = true := by decide

private lemma canon3Arr_deg2 :
    (List.range 23).all (fun idx =>
      let m := canonCode idx
      (List.finRange 3).all (fun i =>
        let d := get3 m i 0 + get3 m i 1 + get3 m i 2
        d == 0 || 2 ≤ d) &&
      (List.finRange 3).all (fun j =>
        let d := get3 m 0 j + get3 m 1 j + get3 m 2 j
        d == 0 || 2 ≤ d)) = true := by
  decide

private lemma CanonTree.lookup_sound (t : CanonTree) (hv : t.valid = true) {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (h : t.lookup m < 23) :
    avgActive Z (get3 m) = avgCanon Z (t.lookup m) := by
  induction t with
  | leaf key idx wi =>
    unfold CanonTree.lookup at h ⊢
    unfold CanonTree.valid at hv
    by_cases hmk : m = key
    · subst hmk
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      split_ifs at hv with hwi
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
        have hmem : wi ∈ List.range canonWitArr.size := List.mem_range.mpr hwi
        have hwv := List.all_eq_true.mp canonWitArr_valid wi hmem
        simp only [hwi, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwv
        have hperm : applyPerm3 m (canonWitArr[wi]).2.1 (canonWitArr[wi]).2.2.1 (canonWitArr[wi]).2.2.2.1 =
            canonCode idx := by
          rw [← hv.1.1, ← hv.1.2]; exact hwv.2
        unfold avgCanon
        rw [← hperm, avgActive_applyPerm3]
    · have hb : (m == key) = false := beq_false_of_ne hmk
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; omega
  | branch piv lo hi ihlo ihhi =>
    unfold CanonTree.lookup at h ⊢
    unfold CanonTree.valid at hv
    have hv' := Bool.and_eq_true _ _ |>.mp hv
    split_ifs at h ⊢
    · exact ihlo hv'.1 h
    · exact ihhi hv'.2 h

lemma canonIdxOf_sound {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (h : canonIdxOf m < 23) :
    avgActive Z (get3 m) = avgCanon Z (canonIdxOf m) :=
  CanonTree.lookup_sound canonTree canonTree_valid Z m h

lemma avgCanon_zero {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) : avgCanon Z 0 = 1 := by
  unfold avgCanon
  have hc0 : canonCode 0 = 0 := by decide
  rw [hc0]
  have h0 : get3 0 = fun (_ : Fin 3) (_ : Fin 3) => (0 : ℕ) := by
    funext i j; simp [get3]
  rw [h0]; exact avgActive_zero Z

lemma abs_avgCanon_le_one {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hnorm : frobNormSq Z = 1)
    (idx : ℕ) (hidx : idx < 23) : |avgCanon Z idx| ≤ 1 := by
  unfold avgCanon
  have hv := List.all_eq_true.mp canon3Arr_deg2 idx (List.mem_range.mpr hidx)
  simp only [Bool.and_eq_true] at hv
  refine abs_avgActive_le_one hnorm ?_ ?_
  · intro i hi
    have hri := List.all_eq_true.mp hv.1 i (List.mem_finRange i)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hri
    have hsum : ∑ j : Fin 3, get3 (canonCode idx) i j =
        get3 (canonCode idx) i 0 + get3 (canonCode idx) i 1 + get3 (canonCode idx) i 2 := by
      rw [Fin.sum_univ_three]
    rw [hsum]
    rcases hri with h0 | h2
    · rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj⟩
      have hle : get3 (canonCode idx) i j ≤ get3 (canonCode idx) i 0 + get3 (canonCode idx) i 1 + get3 (canonCode idx) i 2 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun k => get3 (canonCode idx) i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    · exact h2
  · intro j hj
    have hcj := List.all_eq_true.mp hv.2 j (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcj
    have hsum : ∑ i : Fin 3, get3 (canonCode idx) i j =
        get3 (canonCode idx) 0 j + get3 (canonCode idx) 1 j + get3 (canonCode idx) 2 j := by
      rw [Fin.sum_univ_three]
    rw [hsum]
    rcases hcj with h0 | h2
    · rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
      have hle : get3 (canonCode idx) i j ≤ get3 (canonCode idx) 0 j + get3 (canonCode idx) 1 j + get3 (canonCode idx) 2 j := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun k => get3 (canonCode idx) k j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · exact h2

/-! ### 2b. Fast straight-line `Mat4` and `reduce4` with complete soundness proof -/

structure Row4 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  deriving BEq, DecidableEq

structure Mat4 where
  r0 : Row4
  r1 : Row4
  r2 : Row4
  r3 : Row4
  deriving BEq, DecidableEq

def Row4.zero : Row4 := ⟨0, 0, 0, 0⟩
def Mat4.zero : Mat4 := ⟨.zero, .zero, .zero, .zero⟩

def Row4.sum (r : Row4) : ℕ := r.c0 + r.c1 + r.c2 + r.c3

def Row4.get (r : Row4) : Fin 4 → ℕ
  | ⟨0, _⟩ => r.c0
  | ⟨1, _⟩ => r.c1
  | ⟨2, _⟩ => r.c2
  | ⟨3, _⟩ => r.c3

def Row4.inc (r : Row4) (c : ℕ) : Row4 :=
  match r with
  | ⟨c0, c1, c2, c3⟩ =>
    match c with
    | 0 => sNat (c0 + 1) fun x => ⟨x, c1, c2, c3⟩
    | 1 => sNat (c1 + 1) fun x => ⟨c0, x, c2, c3⟩
    | 2 => sNat (c2 + 1) fun x => ⟨c0, c1, x, c3⟩
    | 3 => sNat (c3 + 1) fun x => ⟨c0, c1, c2, x⟩
    | _ => ⟨c0, c1, c2, c3⟩

def seqRow4 {α : Type} (r : Row4) (k : Row4 → α) : α :=
  match r with | ⟨a, b, c, d⟩ => k ⟨a, b, c, d⟩

lemma seqRow4_eq {α : Type} (r : Row4) (k : Row4 → α) : seqRow4 r k = k r := by
  rcases r with ⟨_, _, _, _⟩; rfl

def seqRow4Full {α : Type} (r : Row4) (k : Row4 → α) : α :=
  match r with
  | ⟨c0, c1, c2, c3⟩ =>
    sNat c0 fun a0 => sNat c1 fun a1 => sNat c2 fun a2 => sNat c3 fun a3 => k ⟨a0, a1, a2, a3⟩

lemma seqRow4Full_eq {α : Type} (r : Row4) (k : Row4 → α) : seqRow4Full r k = k r := by
  rcases r with ⟨c0, c1, c2, c3⟩
  simp only [seqRow4Full, sNat_eq]

def seqMat4 {α : Type} (M : Mat4) (k : Mat4 → α) : α :=
  match M with
  | ⟨r0, r1, r2, r3⟩ =>
    seqRow4Full r0 fun a0 => seqRow4Full r1 fun a1 => seqRow4Full r2 fun a2 => seqRow4Full r3 fun a3 =>
      k ⟨a0, a1, a2, a3⟩

lemma seqMat4_eq {α : Type} (M : Mat4) (k : Mat4 → α) : seqMat4 M k = k M := by
  rcases M with ⟨r0, r1, r2, r3⟩
  simp only [seqMat4, seqRow4Full_eq]

def Mat4.row (M : Mat4) : Fin 4 → Row4
  | ⟨0, _⟩ => M.r0
  | ⟨1, _⟩ => M.r1
  | ⟨2, _⟩ => M.r2
  | ⟨3, _⟩ => M.r3

def Mat4.get (M : Mat4) (i j : Fin 4) : ℕ := (M.row i).get j

def Mat4.inc (M : Mat4) (r c : ℕ) : Mat4 :=
  match M with
  | ⟨r0, r1, r2, r3⟩ =>
    match r with
    | 0 => seqRow4 (r0.inc c) fun x => ⟨x, r1, r2, r3⟩
    | 1 => seqRow4 (r1.inc c) fun x => ⟨r0, x, r2, r3⟩
    | 2 => seqRow4 (r2.inc c) fun x => ⟨r0, r1, x, r3⟩
    | 3 => seqRow4 (r3.inc c) fun x => ⟨r0, r1, r2, x⟩
    | _ => ⟨r0, r1, r2, r3⟩

def Mat4.ofEdges (edges : List (ℕ × ℕ)) : Mat4 :=
  edges.foldl (fun M e => M.inc e.1 e.2) Mat4.zero

def Mat4.rd (M : Mat4) (i : Fin 4) : ℕ := (M.row i).sum

def Mat4.cd (M : Mat4) : Fin 4 → ℕ
  | ⟨0, _⟩ => M.r0.c0 + M.r1.c0 + M.r2.c0 + M.r3.c0
  | ⟨1, _⟩ => M.r0.c1 + M.r1.c1 + M.r2.c1 + M.r3.c1
  | ⟨2, _⟩ => M.r0.c2 + M.r1.c2 + M.r2.c2 + M.r3.c2
  | ⟨3, _⟩ => M.r0.c3 + M.r1.c3 + M.r2.c3 + M.r3.c3

lemma Mat4.rd_eq_sum (M : Mat4) (i : Fin 4) : M.rd i = ∑ j : Fin 4, M.get i j := by
  fin_cases i <;> simp [Mat4.rd, Mat4.row, Row4.sum, Mat4.get, Row4.get, Fin.sum_univ_four]

lemma Mat4.cd_eq_sum (M : Mat4) (j : Fin 4) : M.cd j = ∑ i : Fin 4, M.get i j := by
  fin_cases j <;> simp [Mat4.cd, Mat4.row, Mat4.get, Row4.get, Fin.sum_univ_four]

lemma Row4.get_inc (row : Row4) (c : ℕ) (j : Fin 4) :
    (row.inc c).get j = row.get j + if c = j.1 then 1 else 0 := by
  rcases row with ⟨c0, c1, c2, c3⟩
  fin_cases j <;> rcases c with _ | _ | _ | _ | c <;> simp [Row4.inc, Row4.get, sNat_eq]

lemma Mat4.get_inc (M : Mat4) (r c : ℕ) (i j : Fin 4) :
    (M.inc r c).get i j = M.get i j + if r = i.1 ∧ c = j.1 then 1 else 0 := by
  rcases M with ⟨r0, r1, r2, r3⟩
  fin_cases i <;> rcases r with _ | _ | _ | _ | r <;>
    simp [Mat4.inc, Mat4.get, Mat4.row, seqRow4_eq, Row4.get_inc]

lemma Mat4.get_ofEdges (edges : List (ℕ × ℕ)) (i j : Fin 4) :
    (Mat4.ofEdges edges).get i j = (edges.filter fun e => e.1 == i.1 && e.2 == j.1).length := by
  have hfold : ∀ (L : List (ℕ × ℕ)) (M : Mat4),
      (L.foldl (fun A e => A.inc e.1 e.2) M).get i j =
      M.get i j + (L.filter fun e => e.1 == i.1 && e.2 == j.1).length := by
    intro L
    induction L with
    | nil => intro M; simp
    | cons e es ih =>
      intro M
      simp only [List.foldl_cons, ih, Mat4.get_inc, List.filter_cons]
      by_cases h : e.1 = i.1 ∧ e.2 = j.1
      · simp [h]; omega
      · have hb : (e.1 == i.1 && e.2 == j.1) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
        simp [h, hb]
  unfold Mat4.ofEdges
  rw [hfold]
  have hz : Mat4.zero.get i j = 0 := by fin_cases i <;> fin_cases j <;> rfl
  rw [hz, zero_add]

def Mat4.dropIso2 (M : Mat4) : Mat4 :=
  match M with
  | ⟨⟨a00, a01, a02, a03⟩, ⟨a10, a11, a12, a13⟩, ⟨a20, a21, a22, a23⟩, ⟨a30, a31, a32, a33⟩⟩ =>
    sNat (a00 + a01 + a02 + a03) fun rd0 => sNat (a10 + a11 + a12 + a13) fun rd1 =>
    sNat (a20 + a21 + a22 + a23) fun rd2 => sNat (a30 + a31 + a32 + a33) fun rd3 =>
    sNat (a00 + a10 + a20 + a30) fun cd0 => sNat (a01 + a11 + a21 + a31) fun cd1 =>
    sNat (a02 + a12 + a22 + a32) fun cd2 => sNat (a03 + a13 + a23 + a33) fun cd3 =>
    let z (v rd cd : ℕ) : ℕ := if v == 2 && rd == 2 && cd == 2 then 0 else v
    ⟨⟨z a00 rd0 cd0, z a01 rd0 cd1, z a02 rd0 cd2, z a03 rd0 cd3⟩,
     ⟨z a10 rd1 cd0, z a11 rd1 cd1, z a12 rd1 cd2, z a13 rd1 cd3⟩,
     ⟨z a20 rd2 cd0, z a21 rd2 cd1, z a22 rd2 cd2, z a23 rd2 cd3⟩,
     ⟨z a30 rd3 cd0, z a31 rd3 cd1, z a32 rd3 cd2, z a33 rd3 cd3⟩⟩

private lemma ite_bool_and3 (a b c x : ℕ) :
    (if (a == 2 && b == 2 && c == 2) = true then 0 else x) =
    if a = 2 ∧ b = 2 ∧ c = 2 then 0 else x := by
  by_cases ha : a = 2 <;> by_cases hb : b = 2 <;> by_cases hc : c = 2 <;> simp [ha, hb, hc]

lemma Mat4.get_dropIso2 (M : Mat4) (i j : Fin 4) :
    M.dropIso2.get i j = if M.get i j = 2 ∧ M.rd i = 2 ∧ M.cd j = 2 then 0 else M.get i j := by
  rcases M with ⟨⟨a00, a01, a02, a03⟩, ⟨a10, a11, a12, a13⟩, ⟨a20, a21, a22, a23⟩, ⟨a30, a31, a32, a33⟩⟩
  fin_cases i <;> fin_cases j <;>
    (simp only [Mat4.dropIso2, sNat_eq, Mat4.get, Mat4.row, Row4.get, Mat4.rd, Mat4.cd, Row4.sum, ite_bool_and3]; rfl)

lemma evalActive_dropIso2 {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hnorm : frobNormSq Z = 1) (M : Mat4) :
    evalActive Z M.dropIso2.get = evalActive Z M.get := by
  let isIso (i j : Fin 4) : Prop := M.get i j = 2 ∧ M.rd i = 2 ∧ M.cd j = 2
  have hiso_row : ∀ i j, isIso i j → ∀ j' ≠ j, M.get i j' = 0 := by
    intro i j ⟨h2, hrd, _⟩ j' hj'
    rw [Mat4.rd_eq_sum] at hrd
    have hle : M.get i j + M.get i j' ≤ ∑ k : Fin 4, M.get i k := by
      have hsub : ({j, j'} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun k => M.get i k) hsub
      rw [Finset.sum_pair hj'.symm] at this; exact this
    omega
  have hiso_col : ∀ i j, isIso i j → ∀ i' ≠ i, M.get i' j = 0 := by
    intro i j ⟨h2, _, hcd⟩ i' hi'
    rw [Mat4.cd_eq_sum] at hcd
    have hle : M.get i j + M.get i' j ≤ ∑ k : Fin 4, M.get k j := by
      have hsub : ({i, i'} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun k => M.get k j) hsub
      rw [Finset.sum_pair hi'.symm] at this; exact this
    omega
  -- Zero out any Finset `S` of isolated double-edge pairs `(i, j)` inductively!
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => M.get p.1 p.2 = 2 ∧ M.rd p.1 = 2 ∧ M.cd p.2 = 2
  have hind : ∀ T : Finset (Fin 4 × Fin 4), T ⊆ S →
      evalActive Z (fun i j => if (i, j) ∈ T then 0 else M.get i j) = evalActive Z M.get := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p T hp ih =>
      intro hsub
      have hpS : p ∈ S := hsub (Finset.mem_insert_self p T)
      have hTsub : T ⊆ S := (Finset.subset_insert p T).trans hsub
      have hpIso : isIso p.1 p.2 := (Finset.mem_filter.mp hpS).2
      let E1 : Fin 4 → Fin 4 → ℕ := fun i j => if (i, j) ∈ T then 0 else M.get i j
      have hE1_p : E1 p.1 p.2 = 2 := by dsimp [E1]; rw [if_neg hp]; exact hpIso.1
      have hE1_row : ∀ j ≠ p.2, E1 p.1 j = 0 := fun j hj => by
        dsimp [E1]
        split_ifs
        · rfl
        · exact hiso_row p.1 p.2 hpIso j hj
      have hE1_col : ∀ i ≠ p.1, E1 i p.2 = 0 := fun i hi => by
        dsimp [E1]
        split_ifs
        · rfl
        · exact hiso_col p.1 p.2 hpIso i hi
      have hstep := (evalActive_drop_iso2 hnorm p.1 p.2 hE1_p hE1_row hE1_col).symm
      have heq : (fun i j => if i = p.1 ∧ j = p.2 then 0 else E1 i j) =
          (fun i j => if (i, j) ∈ insert p T then 0 else M.get i j) := by
        funext i j; dsimp [E1]
        by_cases h1 : i = p.1 ∧ j = p.2
        · have hp' : (i, j) = p := Prod.ext h1.1 h1.2
          rw [if_pos h1, if_pos (hp' ▸ Finset.mem_insert_self p T)]
        · have hp' : (i, j) ≠ p := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
          simp [h1, hp']
      rw [← heq, hstep]
      exact ih hTsub
  have hfinal : M.dropIso2.get = fun i j => if (i, j) ∈ S then 0 else M.get i j := by
    funext i j; rw [Mat4.get_dropIso2]; simp [S]
  rw [hfinal]; exact hind S (Finset.Subset.refl S)

def Mat4.hasDeg1 (nr nc : ℕ) (M : Mat4) : Bool :=
  (0 < nr && M.r0.sum == 1) || (1 < nr && M.r1.sum == 1) ||
  (2 < nr && M.r2.sum == 1) || (3 < nr && M.r3.sum == 1) ||
  (0 < nc && M.cd 0 == 1) || (1 < nc && M.cd 1 == 1) ||
  (2 < nc && M.cd 2 == 1) || (3 < nc && M.cd 3 == 1)

def Mat4.nIso (nr nc : ℕ) (M : Mat4) : ℕ :=
  (if 0 < nr && M.r0.sum == 0 then 1 else 0) +
  (if 1 < nr && M.r1.sum == 0 then 1 else 0) +
  (if 2 < nr && M.r2.sum == 0 then 1 else 0) +
  (if 3 < nr && M.r3.sum == 0 then 1 else 0) +
  (if 0 < nc && M.cd 0 == 0 then 1 else 0) +
  (if 1 < nc && M.cd 1 == 0 then 1 else 0) +
  (if 2 < nc && M.cd 2 == 0 then 1 else 0) +
  (if 3 < nc && M.cd 3 == 0 then 1 else 0)

def Mat4.reduce4 (nr nc : ℕ) (M : Mat4) : Option (ℕ × ℕ) :=
  if M.hasDeg1 nr nc then none
  else
    let niso := M.nIso nr nc
    let M' := M.dropIso2
    let kr : List (Fin 4) :=
      (if M'.r0.sum > 0 then [0] else []) ++
      (if M'.r1.sum > 0 then [1] else []) ++
      (if M'.r2.sum > 0 then [2] else []) ++
      (if M'.r3.sum > 0 then [3] else [])
    let kc : List (Fin 4) :=
      (if M'.cd 0 > 0 then [0] else []) ++
      (if M'.cd 1 > 0 then [1] else []) ++
      (if M'.cd 2 > 0 then [2] else []) ++
      (if M'.cd 3 > 0 then [3] else [])
    if hlen : kr.length ≤ 3 ∧ kc.length ≤ 3 then
      let E3 : Fin 3 → Fin 3 → ℕ := fun a b =>
        if ha : a.1 < kr.length then
          if hb : b.1 < kc.length then M'.get (kr[a.1]) (kc[b.1]) else 0
        else 0
      if (List.finRange 3).all (fun a => (List.finRange 3).all (fun b => E3 a b < 8)) then
        let idx := canonIdxOf (pack3 E3)
        if idx < 23 then some (niso, idx) else some (niso, 23)
      else some (niso, 23)
    else some (niso, 23)

private lemma ite_beq_zero_nat (x : ℕ) : (if (x == 0) = true then (1 : ℕ) else 0) = if x = 0 then 1 else 0 := by
  by_cases h : x = 0 <;> simp [h]

private lemma card_fin_filter_le4 (k : ℕ) (hk : k ≤ 4) (f : Fin 4 → ℕ) :
    (Finset.univ.filter fun i : Fin k => f ⟨i.1, by omega⟩ = 0).card =
    (if 0 < k && f 0 == 0 then 1 else 0) + (if 1 < k && f 1 == 0 then 1 else 0) +
    (if 2 < k && f 2 == 0 then 1 else 0) + (if 3 < k && f 3 == 0 then 1 else 0) := by
  rw [Finset.card_filter]
  match k, hk with
  | 0, _ => simp
  | 1, _ =>
    rw [Fin.sum_univ_one]
    simp only [Nat.lt_irrefl, Nat.zero_lt_succ, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, ite_beq_zero_nat]; rfl
  | 2, _ =>
    rw [Fin.sum_univ_two]
    simp only [Nat.zero_lt_succ, Nat.one_lt_two, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, ite_beq_zero_nat,
      show ¬ (2 < 2) by omega, show ¬ (3 < 2) by omega]; rfl
  | 3, _ =>
    rw [Fin.sum_univ_three]
    simp only [Nat.zero_lt_succ, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, ite_beq_zero_nat,
      show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega, show ¬ (3 < 3) by omega]; rfl
  | 4, _ =>
    rw [Fin.sum_univ_four]
    simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, ite_beq_zero_nat,
      show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega, show (3 : ℕ) < 4 by omega]

private lemma list_fin4_nodup (b0 b1 b2 b3 : Bool) :
    ((if b0 then ([0] : List (Fin 4)) else []) ++ (if b1 then [1] else []) ++
     (if b2 then [2] else []) ++ (if b3 then [3] else [])).Nodup := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma mem_list_fin4_iff (b0 b1 b2 b3 : Bool) (i : Fin 4) :
    i ∈ ((if b0 then ([0] : List (Fin 4)) else []) ++ (if b1 then [1] else []) ++
         (if b2 then [2] else []) ++ (if b3 then [3] else [])) ↔
    match i with
    | ⟨0, _⟩ => b0 = true
    | ⟨1, _⟩ => b1 = true
    | ⟨2, _⟩ => b2 = true
    | ⟨3, _⟩ => b3 = true := by
  fin_cases i <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma Mat4.nIso_eq {nr nc : ℕ} (hnr : nr ≤ 4) (hnc : nc ≤ 4) (M : Mat4)
    (hbound : ∀ i j : Fin 4, (nr ≤ i.1 ∨ nc ≤ j.1) → M.get i j = 0) :
    let Esub : Fin nr → Fin nc → ℕ := fun i j => M.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    M.nIso nr nc = (nr - (activeRows Esub).card) + (nc - (activeCols Esub).card) := by
  intro Esub
  have hR : (nr - (activeRows Esub).card) =
      (Finset.univ.filter fun i : Fin nr => ∑ j : Fin nc, Esub i j = 0).card := by
    have hcomp : Finset.univ.filter (fun i : Fin nr => ∑ j : Fin nc, Esub i j = 0) =
        Finset.univ \ activeRows Esub := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, activeRows]
      constructor
      · intro h0 ⟨j, hj⟩; have := Finset.single_le_sum (f := fun j => Esub i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); omega
      · intro hno; push Not at hno; exact Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hno j)
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hC : (nc - (activeCols Esub).card) =
      (Finset.univ.filter fun j : Fin nc => ∑ i : Fin nr, Esub i j = 0).card := by
    have hcomp : Finset.univ.filter (fun j : Fin nc => ∑ i : Fin nr, Esub i j = 0) =
        Finset.univ \ activeCols Esub := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, activeCols]
      constructor
      · intro h0 ⟨i, hi⟩; have := Finset.single_le_sum (f := fun i => Esub i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
      · intro hno; push Not at hno; exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hno i)
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hsumR : ∀ i : Fin nr, ∑ j : Fin nc, Esub i j = M.rd ⟨i.1, by omega⟩ := fun i => by
    rw [Mat4.rd_eq_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.1, by
      by_contra hge; push Not at hge
      have h0 := hbound ⟨i.1, by omega⟩ j (Or.inr hge); omega⟩)
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin nc → ℕ) h))
      (fun j _ hj => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hj, Fin.ext rfl⟩)
      (fun _ _ _ => rfl)
  have hsumC : ∀ j : Fin nc, ∑ i : Fin nr, Esub i j = M.cd ⟨j.1, by omega⟩ := fun j => by
    rw [Mat4.cd_eq_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun i _ _ => ⟨i.1, by
      by_contra hge; push Not at hge
      have h0 := hbound i ⟨j.1, by omega⟩ (Or.inl hge); omega⟩)
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin nr → ℕ) h))
      (fun i _ hi => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, hi, Fin.ext rfl⟩)
      (fun _ _ _ => rfl)
  have hcardR : (Finset.univ.filter fun i : Fin nr => ∑ j : Fin nc, Esub i j = 0).card =
      (if 0 < nr && M.r0.sum == 0 then 1 else 0) + (if 1 < nr && M.r1.sum == 0 then 1 else 0) +
      (if 2 < nr && M.r2.sum == 0 then 1 else 0) + (if 3 < nr && M.r3.sum == 0 then 1 else 0) := by
    have hfl : (Finset.univ.filter fun i : Fin nr => ∑ j : Fin nc, Esub i j = 0) =
        (Finset.univ.filter fun i : Fin nr => M.rd ⟨i.1, by omega⟩ = 0) := by ext i; simp [hsumR]
    rw [hfl]
    exact card_fin_filter_le4 nr hnr M.rd
  have hcardC : (Finset.univ.filter fun j : Fin nc => ∑ i : Fin nr, Esub i j = 0).card =
      (if 0 < nc && M.cd 0 == 0 then 1 else 0) + (if 1 < nc && M.cd 1 == 0 then 1 else 0) +
      (if 2 < nc && M.cd 2 == 0 then 1 else 0) + (if 3 < nc && M.cd 3 == 0 then 1 else 0) := by
    have hfl : (Finset.univ.filter fun j : Fin nc => ∑ i : Fin nr, Esub i j = 0) =
        (Finset.univ.filter fun j : Fin nc => M.cd ⟨j.1, by omega⟩ = 0) := by ext j; simp [hsumC]
    rw [hfl]
    exact card_fin_filter_le4 nc hnc M.cd
  unfold Mat4.nIso
  rw [hR, hC, hcardR, hcardC]; omega

private lemma evalActive_compact3 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (M' : Mat4) (kr kc : List (Fin 4))
    (hkr_nodup : kr.Nodup) (hkc_nodup : kc.Nodup)
    (hkr_mem : ∀ i : Fin 4, i ∈ kr ↔ 0 < M'.rd i)
    (hkc_mem : ∀ j : Fin 4, j ∈ kc ↔ 0 < M'.cd j)
    (hkr_le : kr.length ≤ 3) (hkc_le : kc.length ≤ 3) :
    evalActive W M'.get =
      evalActive W (fun a b : Fin 3 =>
        if ha : a.1 < kr.length then
          if hb : b.1 < kc.length then M'.get (kr[a.1]) (kc[b.1]) else 0
        else 0) := by
  let Esub' : Fin kr.length → Fin kc.length → ℕ := fun a b => M'.get (kr[a.1]) (kc[b.1])
  let E3 : Fin 3 → Fin 3 → ℕ := fun a b =>
    if ha : a.1 < kr.length then
      if hb : b.1 < kc.length then M'.get (kr[a.1]) (kc[b.1]) else 0
    else 0
  have hemb1 : evalActive W M'.get = evalActive W Esub' := by
    refine evalActive_emb W (fun a : Fin kr.length => kr[a.1]) (fun b : Fin kc.length => kc[b.1])
      (fun a b h => List.nodup_iff_injective_getElem.mp hkr_nodup h)
      (fun a b h => List.nodup_iff_injective_getElem.mp hkc_nodup h)
      (fun _ _ => rfl) fun i' j' h => ?_
    rcases h with h | h
    · have hnot : i' ∉ kr := fun hm => by
        rcases List.getElem_of_mem hm with ⟨a, ha, heq⟩; exact h ⟨a, ha⟩ heq
      have hrd0 : M'.rd i' = 0 := by have := mt (hkr_mem i').mpr hnot; omega
      rw [Mat4.rd_eq_sum] at hrd0
      have := Finset.single_le_sum (f := fun j => M'.get i' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
      omega
    · have hnot : j' ∉ kc := fun hm => by
        rcases List.getElem_of_mem hm with ⟨b, hb, heq⟩; exact h ⟨b, hb⟩ heq
      have hcd0 : M'.cd j' = 0 := by have := mt (hkc_mem j').mpr hnot; omega
      rw [Mat4.cd_eq_sum] at hcd0
      have := Finset.single_le_sum (f := fun i => M'.get i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i')
      omega
  have hemb2 : evalActive W E3 = evalActive W Esub' := by
    refine evalActive_emb W (fun a : Fin kr.length => ⟨a.1, by omega⟩) (fun b : Fin kc.length => ⟨b.1, by omega⟩)
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
      (fun a b => by dsimp [E3, Esub']; simp [a.2, b.2]) fun a' b' h => ?_
    dsimp [E3]
    rcases h with h | h
    · have hge : ¬ a'.1 < kr.length := fun hlt => h ⟨a'.1, hlt⟩ (Fin.ext rfl)
      simp [hge]
    · have hge : ¬ b'.1 < kc.length := fun hlt => h ⟨b'.1, hlt⟩ (Fin.ext rfl)
      split_ifs <;> simp
  exact hemb1.trans hemb2.symm

lemma Mat4.reduce4_sound {n nr nc : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1)
    (hnr : nr ≤ 4) (hnc : nc ≤ 4) (M : Mat4)
    (hbound : ∀ i j : Fin 4, (nr ≤ i.1 ∨ nc ≤ j.1) → M.get i j = 0) :
    let Esub : Fin nr → Fin nc → ℕ := fun i j => M.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    match M.reduce4 nr nc with
    | none => avgM Z Esub = 0
    | some (niso, idx) => idx < 23 →
        avgActive Z Esub = avgCanon Z idx ∧ avgM Z Esub = (n : ℝ) ^ niso * avgCanon Z idx := by
  intro Esub
  generalize hr : M.reduce4 nr nc = r
  have hZT : ZeroMargins Zᵀ := ⟨hZ.2, hZ.1⟩
  have hnormT : frobNormSq Zᵀ = 1 := by
    have : frobNormSq Zᵀ = frobNormSq Z := by unfold frobNormSq; rw [Finset.sum_comm]; rfl
    rw [this, hnorm]
  have hemb_sub : ∀ W : Matrix (Fin n) (Fin n) ℝ, evalActive W M.get = evalActive W Esub := fun W => by
    refine evalActive_emb W (fun i : Fin nr => ⟨i.1, by omega⟩) (fun j : Fin nc => ⟨j.1, by omega⟩)
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
      (fun _ _ => rfl) fun i' j' h => ?_
    apply hbound i' j'
    rcases h with h | h
    · left; by_contra hlt; push Not at hlt; exact h ⟨i'.1, hlt⟩ (Fin.ext rfl)
    · right; by_contra hlt; push Not at hlt; exact h ⟨j'.1, hlt⟩ (Fin.ext rfl)
  have hnIso_eq : M.nIso nr nc = (nr - (activeRows Esub).card) + (nc - (activeCols Esub).card) :=
    Mat4.nIso_eq hnr hnc M hbound
  unfold Mat4.reduce4 at hr
  by_cases hdeg1 : M.hasDeg1 nr nc = true
  · simp only [hdeg1, ↓reduceIte] at hr; subst hr
    have hex : (∃ i : Fin 4, ∑ j : Fin 4, M.get i j = 1) ∨ (∃ j : Fin 4, ∑ i : Fin 4, M.get i j = 1) := by
      unfold Mat4.hasDeg1 at hdeg1
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdeg1
      rcases hdeg1 with (((((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩)
      · exact Or.inl ⟨0, by rw [← Mat4.rd_eq_sum]; exact h⟩
      · exact Or.inl ⟨1, by rw [← Mat4.rd_eq_sum]; exact h⟩
      · exact Or.inl ⟨2, by rw [← Mat4.rd_eq_sum]; exact h⟩
      · exact Or.inl ⟨3, by rw [← Mat4.rd_eq_sum]; exact h⟩
      · exact Or.inr ⟨0, by rw [← Mat4.cd_eq_sum]; exact h⟩
      · exact Or.inr ⟨1, by rw [← Mat4.cd_eq_sum]; exact h⟩
      · exact Or.inr ⟨2, by rw [← Mat4.cd_eq_sum]; exact h⟩
      · exact Or.inr ⟨3, by rw [← Mat4.cd_eq_sum]; exact h⟩
    have hzW : ∀ W : Matrix (Fin n) (Fin n) ℝ, ZeroMargins W → evalM W Esub = 0 := fun W hW => by
      rw [evalM_eq_pow_mul_evalActive, ← hemb_sub W]
      rcases hex with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [evalActive_eq_zero_of_row_deg_one hW i hi, mul_zero]
      · rw [evalActive_eq_zero_of_col_deg_one hW j hj, mul_zero]
    unfold avgM
    rw [hzW Z hZ, hzW Zᵀ hZT]; norm_num
  · simp only [hdeg1, Bool.false_eq_true, ↓reduceIte] at hr
    set M' := M.dropIso2
    set kr : List (Fin 4) :=
      (if M'.r0.sum > 0 then [0] else []) ++ (if M'.r1.sum > 0 then [1] else []) ++
      (if M'.r2.sum > 0 then [2] else []) ++ (if M'.r3.sum > 0 then [3] else [])
    set kc : List (Fin 4) :=
      (if M'.cd 0 > 0 then [0] else []) ++ (if M'.cd 1 > 0 then [1] else []) ++
      (if M'.cd 2 > 0 then [2] else []) ++ (if M'.cd 3 > 0 then [3] else [])
    by_cases hlen : kr.length ≤ 3 ∧ kc.length ≤ 3
    · simp only [hlen] at hr
      set E3 : Fin 3 → Fin 3 → ℕ := fun a b =>
        if ha : a.1 < kr.length then
          if hb : b.1 < kc.length then M'.get (kr[a.1]) (kc[b.1]) else 0
        else 0
      by_cases hall : ((List.finRange 3).all fun a => (List.finRange 3).all fun b => decide (E3 a b < 8)) = true
      · rw [if_pos hall] at hr
        by_cases hidx : canonIdxOf (pack3 E3) < 23
        · rw [if_pos hidx] at hr; subst hr
          intro _
          have hkr_nodup : kr.Nodup := by
            simpa only [kr, decide_eq_true_eq] using list_fin4_nodup (decide (M'.r0.sum > 0))
              (decide (M'.r1.sum > 0)) (decide (M'.r2.sum > 0)) (decide (M'.r3.sum > 0))
          have hkc_nodup : kc.Nodup := by
            simpa only [kc, decide_eq_true_eq] using list_fin4_nodup (decide (M'.cd 0 > 0))
              (decide (M'.cd 1 > 0)) (decide (M'.cd 2 > 0)) (decide (M'.cd 3 > 0))
          have hkr_mem : ∀ i : Fin 4, i ∈ kr ↔ 0 < M'.rd i := by
            intro i
            have hm := mem_list_fin4_iff (decide (M'.r0.sum > 0)) (decide (M'.r1.sum > 0))
              (decide (M'.r2.sum > 0)) (decide (M'.r3.sum > 0)) i
            have heq : kr = (if decide (M'.r0.sum > 0) then [0] else []) ++ (if decide (M'.r1.sum > 0) then [1] else []) ++
                (if decide (M'.r2.sum > 0) then [2] else []) ++ (if decide (M'.r3.sum > 0) then [3] else []) := by
              dsimp [kr]; simp only [decide_eq_true_eq]
            rw [heq, hm]
            fin_cases i <;> simp [Mat4.rd, Mat4.row]
          have hkc_mem : ∀ j : Fin 4, j ∈ kc ↔ 0 < M'.cd j := by
            intro j
            have hm := mem_list_fin4_iff (decide (M'.cd 0 > 0)) (decide (M'.cd 1 > 0))
              (decide (M'.cd 2 > 0)) (decide (M'.cd 3 > 0)) j
            have heq : kc = (if decide (M'.cd 0 > 0) then [0] else []) ++ (if decide (M'.cd 1 > 0) then [1] else []) ++
                (if decide (M'.cd 2 > 0) then [2] else []) ++ (if decide (M'.cd 3 > 0) then [3] else []) := by
              dsimp [kc]; simp only [decide_eq_true_eq]
            rw [heq, hm]
            fin_cases j <;> simp
          have hcompZ := evalActive_compact3 Z M' kr kc hkr_nodup hkc_nodup hkr_mem hkc_mem hlen.1 hlen.2
          have hcompZT := evalActive_compact3 Zᵀ M' kr kc hkr_nodup hkc_nodup hkr_mem hkc_mem hlen.1 hlen.2
          have hE3_lt8 : ∀ a b : Fin 3, E3 a b < 8 := fun a b => by
            have ha := List.all_eq_true.mp hall a (List.mem_finRange a)
            exact of_decide_eq_true (List.all_eq_true.mp ha b (List.mem_finRange b))
          have hget3 : get3 (pack3 E3) = E3 := funext fun a => funext fun b => get3_pack3 hE3_lt8 a b
          have havg_eq : avgActive Z Esub = avgCanon Z (canonIdxOf (pack3 E3)) := by
            have hcan := (canonIdxOf_sound Z (pack3 E3) hidx).symm
            rw [hget3] at hcan
            rw [hcan]
            unfold avgActive
            rw [← hemb_sub Z, ← hemb_sub Zᵀ, ← evalActive_dropIso2 hnorm M, ← evalActive_dropIso2 hnormT M,
                hcompZ, hcompZT]
          refine ⟨havg_eq, ?_⟩
          unfold avgM
          rw [evalM_eq_pow_mul_evalActive Z Esub, evalM_eq_pow_mul_evalActive Zᵀ Esub, ← hnIso_eq,
              ← mul_add, mul_div_assoc]
          exact congrArg ((n : ℝ) ^ M.nIso nr nc * ·) havg_eq
        · rw [if_neg hidx] at hr; subst hr; intro h23; omega
      · rw [if_neg hall] at hr; subst hr; intro h23; omega
    · simp only [hlen, ↓reduceDIte] at hr; subst hr; intro h23; omega

/-! ### 2b. Zero-list, zero-`Fin`, pure-`Nat` fast reducer `Mat4.reduce4Fast` -/

def compact3Row (b0 b1 b2 b3 : Bool) (r0 r1 r2 r3 : Row4) : Row4 × Row4 × Row4 :=
  match b0, b1, b2, b3 with
  | true,  true,  true,  _     => (r0, r1, r2)
  | true,  true,  false, true  => (r0, r1, r3)
  | true,  true,  false, false => (r0, r1, Row4.zero)
  | true,  false, true,  true  => (r0, r2, r3)
  | true,  false, true,  false => (r0, r2, Row4.zero)
  | true,  false, false, true  => (r0, r3, Row4.zero)
  | true,  false, false, false => (r0, Row4.zero, Row4.zero)
  | false, true,  true,  true  => (r1, r2, r3)
  | false, true,  true,  false => (r1, r2, Row4.zero)
  | false, true,  false, true  => (r1, r3, Row4.zero)
  | false, true,  false, false => (r1, Row4.zero, Row4.zero)
  | false, false, true,  true  => (r2, r3, Row4.zero)
  | false, false, true,  false => (r2, Row4.zero, Row4.zero)
  | false, false, false, true  => (r3, Row4.zero, Row4.zero)
  | false, false, false, false => (Row4.zero, Row4.zero, Row4.zero)

def compact3Nat (b0 b1 b2 b3 : Bool) (c0 c1 c2 c3 : ℕ) : ℕ × ℕ × ℕ :=
  match b0, b1, b2, b3 with
  | true,  true,  true,  _     => (c0, c1, c2)
  | true,  true,  false, true  => (c0, c1, c3)
  | true,  true,  false, false => (c0, c1, 0)
  | true,  false, true,  true  => (c0, c2, c3)
  | true,  false, true,  false => (c0, c2, 0)
  | true,  false, false, true  => (c0, c3, 0)
  | true,  false, false, false => (c0, 0, 0)
  | false, true,  true,  true  => (c1, c2, c3)
  | false, true,  true,  false => (c1, c2, 0)
  | false, true,  false, true  => (c1, c3, 0)
  | false, true,  false, false => (c1, 0, 0)
  | false, false, true,  true  => (c2, c3, 0)
  | false, false, true,  false => (c2, 0, 0)
  | false, false, false, true  => (c3, 0, 0)
  | false, false, false, false => (0, 0, 0)

def Mat4.reduce4Fast (nr nc : ℕ) (M : Mat4) : Option (ℕ × ℕ) :=
  seqMat4 M fun M =>
  if M.hasDeg1 nr nc then none
  else
    sNat (M.nIso nr nc) fun niso =>
    seqMat4 M.dropIso2 fun M' =>
    sBool (decide (M'.r0.sum > 0)) fun r0 => sBool (decide (M'.r1.sum > 0)) fun r1 =>
    sBool (decide (M'.r2.sum > 0)) fun r2 => sBool (decide (M'.r3.sum > 0)) fun r3 =>
    sBool (decide (M'.cd 0 > 0)) fun c0 => sBool (decide (M'.cd 1 > 0)) fun c1 =>
    sBool (decide (M'.cd 2 > 0)) fun c2 => sBool (decide (M'.cd 3 > 0)) fun c3 =>
    if (r0 && r1 && r2 && r3) || (c0 && c1 && c2 && c3) then some (niso, 23)
    else
      let (a0, a1, a2) := compact3Row r0 r1 r2 r3 M'.r0 M'.r1 M'.r2 M'.r3
      let (x00, x01, x02) := compact3Nat c0 c1 c2 c3 a0.c0 a0.c1 a0.c2 a0.c3
      let (x10, x11, x12) := compact3Nat c0 c1 c2 c3 a1.c0 a1.c1 a1.c2 a1.c3
      let (x20, x21, x22) := compact3Nat c0 c1 c2 c3 a2.c0 a2.c1 a2.c2 a2.c3
      if x00 < 8 && x01 < 8 && x02 < 8 && x10 < 8 && x11 < 8 && x12 < 8 &&
         x20 < 8 && x21 < 8 && x22 < 8 then
        sNat (x00 + 8 * (x01 + 8 * (x02 + 8 * (x10 + 8 * (x11 + 8 * (x12 + 8 * (x20 + 8 * (x21 + 8 * x22)))))))) fun code =>
        sNat (canonTree.lookup code) fun idx =>
        if idx < 23 then some (niso, idx) else some (niso, 23)
      else some (niso, 23)

private lemma list_fin4_len_le3 (b0 b1 b2 b3 : Bool) :
    ((if b0 then ([0] : List (Fin 4)) else []) ++ (if b1 then [1] else []) ++
     (if b2 then [2] else []) ++ (if b3 then [3] else [])).length ≤ 3 ↔
    (b0 && b1 && b2 && b3) = false := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma compact3Row_spec (b0 b1 b2 b3 : Bool) (M : Mat4) (h : (b0 && b1 && b2 && b3) = false) :
    let kr : List (Fin 4) := (if b0 then [0] else []) ++ (if b1 then [1] else []) ++
      (if b2 then [2] else []) ++ (if b3 then [3] else [])
    let (a0, a1, a2) := compact3Row b0 b1 b2 b3 M.r0 M.r1 M.r2 M.r3
    (if h0 : 0 < kr.length then M.row (kr[0]) else Row4.zero) = a0 ∧
    (if h1 : 1 < kr.length then M.row (kr[1]) else Row4.zero) = a1 ∧
    (if h2 : 2 < kr.length then M.row (kr[2]) else Row4.zero) = a2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [compact3Row, Mat4.row]

private lemma compact3Nat_spec (b0 b1 b2 b3 : Bool) (r : Row4) (h : (b0 && b1 && b2 && b3) = false) :
    let kc : List (Fin 4) := (if b0 then [0] else []) ++ (if b1 then [1] else []) ++
      (if b2 then [2] else []) ++ (if b3 then [3] else [])
    let (x0, x1, x2) := compact3Nat b0 b1 b2 b3 r.c0 r.c1 r.c2 r.c3
    (if h0 : 0 < kc.length then r.get (kc[0]) else 0) = x0 ∧
    (if h1 : 1 < kc.length then r.get (kc[1]) else 0) = x1 ∧
    (if h2 : 2 < kc.length then r.get (kc[2]) else 0) = x2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [compact3Nat, Row4.get]

lemma Mat4.reduce4Fast_eq (nr nc : ℕ) (M : Mat4) : M.reduce4Fast nr nc = M.reduce4 nr nc := by
  unfold Mat4.reduce4Fast Mat4.reduce4
  simp only [seqMat4_eq, sNat_eq, sBool_eq]
  by_cases hdeg1 : M.hasDeg1 nr nc = true
  · simp [hdeg1]
  · simp only [hdeg1, Bool.false_eq_true, ↓reduceIte]
    set M' := M.dropIso2
    set r0 := decide (M'.r0.sum > 0); set r1 := decide (M'.r1.sum > 0)
    set r2 := decide (M'.r2.sum > 0); set r3 := decide (M'.r3.sum > 0)
    set c0 := decide (M'.cd 0 > 0); set c1 := decide (M'.cd 1 > 0)
    set c2 := decide (M'.cd 2 > 0); set c3 := decide (M'.cd 3 > 0)
    set kr : List (Fin 4) := (if r0 then [0] else []) ++ (if r1 then [1] else []) ++
      (if r2 then [2] else []) ++ (if r3 then [3] else [])
    set kc : List (Fin 4) := (if c0 then [0] else []) ++ (if c1 then [1] else []) ++
      (if c2 then [2] else []) ++ (if c3 then [3] else [])
    have hkr_eq : ((if M'.r0.sum > 0 then ([0] : List (Fin 4)) else []) ++ (if M'.r1.sum > 0 then [1] else []) ++
        (if M'.r2.sum > 0 then [2] else []) ++ (if M'.r3.sum > 0 then [3] else [])) = kr := by
      dsimp [kr, r0, r1, r2, r3]; simp only [decide_eq_true_eq]
    have hkc_eq : ((if M'.cd 0 > 0 then ([0] : List (Fin 4)) else []) ++ (if M'.cd 1 > 0 then [1] else []) ++
        (if M'.cd 2 > 0 then [2] else []) ++ (if M'.cd 3 > 0 then [3] else [])) = kc := by
      dsimp [kc, c0, c1, c2, c3]; simp only [decide_eq_true_eq]
    simp only [hkr_eq, hkc_eq]
    have hlen_iff : (kr.length ≤ 3 ∧ kc.length ≤ 3) ↔ (((r0 && r1 && r2 && r3) || (c0 && c1 && c2 && c3)) = false) := by
      rw [list_fin4_len_le3 r0 r1 r2 r3, list_fin4_len_le3 c0 c1 c2 c3, Bool.or_eq_false_iff]
    cases hbig : ((r0 && r1 && r2 && r3) || (c0 && c1 && c2 && c3)) with
    | true =>
      have hnot : ¬ (kr.length ≤ 3 ∧ kc.length ≤ 3) := by rw [hlen_iff, hbig]; decide
      simp [hnot]
    | false =>
      have hok : kr.length ≤ 3 ∧ kc.length ≤ 3 := hlen_iff.mpr hbig
      have hrf : (r0 && r1 && r2 && r3) = false := (Bool.or_eq_false_iff.mp hbig).1
      have hcf : (c0 && c1 && c2 && c3) = false := (Bool.or_eq_false_iff.mp hbig).2
      simp only [Bool.false_eq_true, ↓reduceIte, dif_pos hok]
      set E3 : Fin 3 → Fin 3 → ℕ := fun a b =>
        if ha : a.1 < kr.length then
          if hb : b.1 < kc.length then M'.get (kr[a.1]) (kc[b.1]) else 0
        else 0
      have hR := compact3Row_spec r0 r1 r2 r3 M' hrf
      rcases ha_eq : compact3Row r0 r1 r2 r3 M'.r0 M'.r1 M'.r2 M'.r3 with ⟨a0, a1, a2⟩
      rw [ha_eq] at hR; dsimp only at hR
      have hC0 := compact3Nat_spec c0 c1 c2 c3 a0 hcf
      have hC1 := compact3Nat_spec c0 c1 c2 c3 a1 hcf
      have hC2 := compact3Nat_spec c0 c1 c2 c3 a2 hcf
      rcases hx0 : compact3Nat c0 c1 c2 c3 a0.c0 a0.c1 a0.c2 a0.c3 with ⟨x00, x01, x02⟩
      rcases hx1 : compact3Nat c0 c1 c2 c3 a1.c0 a1.c1 a1.c2 a1.c3 with ⟨x10, x11, x12⟩
      rcases hx2 : compact3Nat c0 c1 c2 c3 a2.c0 a2.c1 a2.c2 a2.c3 with ⟨x20, x21, x22⟩
      rw [hx0] at hC0; rw [hx1] at hC1; rw [hx2] at hC2
      dsimp only at hC0 hC1 hC2 ⊢
      have hget_row : ∀ (a b : Fin 3) (row : Row4),
          (if ha : a.1 < kr.length then M'.row (kr[a.1]) else Row4.zero) = row →
          E3 a b = if hb : b.1 < kc.length then row.get (kc[b.1]) else 0 := by
        intro a b row hrow; dsimp [E3]; split_ifs with ha hb
        · rw [← hrow]; simp [ha, Mat4.get]
        · rfl
        · rw [← hrow]; simp [ha]
          have hrz : ∀ j : Fin 4, Row4.zero.get j = 0 := fun j => by fin_cases j <;> rfl
          rw [hrz]
        · rfl
      have h00 : E3 0 0 = x00 := (hget_row 0 0 a0 hR.1).trans hC0.1
      have h01 : E3 0 1 = x01 := (hget_row 0 1 a0 hR.1).trans hC0.2.1
      have h02 : E3 0 2 = x02 := (hget_row 0 2 a0 hR.1).trans hC0.2.2
      have h10 : E3 1 0 = x10 := (hget_row 1 0 a1 hR.2.1).trans hC1.1
      have h11 : E3 1 1 = x11 := (hget_row 1 1 a1 hR.2.1).trans hC1.2.1
      have h12 : E3 1 2 = x12 := (hget_row 1 2 a1 hR.2.1).trans hC1.2.2
      have h20 : E3 2 0 = x20 := (hget_row 2 0 a2 hR.2.2).trans hC2.1
      have h21 : E3 2 1 = x21 := (hget_row 2 1 a2 hR.2.2).trans hC2.2.1
      have h22 : E3 2 2 = x22 := (hget_row 2 2 a2 hR.2.2).trans hC2.2.2
      have hall_eq : (decide (x00 < 8) && decide (x01 < 8) && decide (x02 < 8) && decide (x10 < 8) &&
          decide (x11 < 8) && decide (x12 < 8) && decide (x20 < 8) && decide (x21 < 8) && decide (x22 < 8)) =
          ((List.finRange 3).all fun a => (List.finRange 3).all fun b => decide (E3 a b < 8)) := by
        simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.all_cons, List.all_nil, Bool.and_true,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h00, h01, h02, h10, h11, h12, h20, h21, h22, Bool.and_assoc]
      have hpack : x00 + 8 * (x01 + 8 * (x02 + 8 * (x10 + 8 * (x11 + 8 * (x12 + 8 * (x20 + 8 * (x21 + 8 * x22))))))) =
          pack3 E3 := by
        unfold pack3; rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
      rw [hall_eq, hpack]; rfl

/-! ### 3. Flat 23-coordinate integer vector `Vec23` (strict via `seqInt`) -/

structure Vec23 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ
  v10 : ℤ
  v11 : ℤ
  v12 : ℤ
  v13 : ℤ
  v14 : ℤ
  v15 : ℤ
  v16 : ℤ
  v17 : ℤ
  v18 : ℤ
  v19 : ℤ
  v20 : ℤ
  v21 : ℤ
  v22 : ℤ
  deriving BEq, DecidableEq

def Vec23.zero : Vec23 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def Vec23.get (v : Vec23) : Fin 23 → ℤ
  | ⟨0,_⟩ => v.v0 | ⟨1,_⟩ => v.v1 | ⟨2,_⟩ => v.v2 | ⟨3,_⟩ => v.v3
  | ⟨4,_⟩ => v.v4 | ⟨5,_⟩ => v.v5 | ⟨6,_⟩ => v.v6 | ⟨7,_⟩ => v.v7
  | ⟨8,_⟩ => v.v8 | ⟨9,_⟩ => v.v9 | ⟨10,_⟩ => v.v10 | ⟨11,_⟩ => v.v11
  | ⟨12,_⟩ => v.v12 | ⟨13,_⟩ => v.v13 | ⟨14,_⟩ => v.v14 | ⟨15,_⟩ => v.v15
  | ⟨16,_⟩ => v.v16 | ⟨17,_⟩ => v.v17 | ⟨18,_⟩ => v.v18 | ⟨19,_⟩ => v.v19
  | ⟨20,_⟩ => v.v20 | ⟨21,_⟩ => v.v21 | ⟨22,_⟩ => v.v22
  | ⟨_ + 23, h⟩ => absurd h (by omega)

def Vec23.addAtNZ (v : Vec23) (idx : ℕ) (δ : ℤ) : Vec23 :=
  match v with
  | ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩ =>
    match idx with
    | 0 => sInt (a0 + δ) fun x => ⟨x,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 1 => sInt (a1 + δ) fun x => ⟨a0,x,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 2 => sInt (a2 + δ) fun x => ⟨a0,a1,x,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 3 => sInt (a3 + δ) fun x => ⟨a0,a1,a2,x,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 4 => sInt (a4 + δ) fun x => ⟨a0,a1,a2,a3,x,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 5 => sInt (a5 + δ) fun x => ⟨a0,a1,a2,a3,a4,x,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 6 => sInt (a6 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,x,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 7 => sInt (a7 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,x,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 8 => sInt (a8 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,x,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 9 => sInt (a9 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,x,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 10 => sInt (a10 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,x,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 11 => sInt (a11 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,x,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 12 => sInt (a12 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,x,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 13 => sInt (a13 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,x,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 14 => sInt (a14 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,x,a15,a16,a17,a18,a19,a20,a21,a22⟩
    | 15 => sInt (a15 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,x,a16,a17,a18,a19,a20,a21,a22⟩
    | 16 => sInt (a16 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,x,a17,a18,a19,a20,a21,a22⟩
    | 17 => sInt (a17 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,x,a18,a19,a20,a21,a22⟩
    | 18 => sInt (a18 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,x,a19,a20,a21,a22⟩
    | 19 => sInt (a19 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,x,a20,a21,a22⟩
    | 20 => sInt (a20 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,x,a21,a22⟩
    | 21 => sInt (a21 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,x,a22⟩
    | 22 => sInt (a22 + δ) fun x => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,x⟩
    | _ => ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩

def Vec23.addAt (v : Vec23) (idx : ℕ) (δ : ℤ) : Vec23 :=
  match δ with
  | Int.ofNat 0 => v
  | Int.ofNat (m + 1) => v.addAtNZ idx (Int.ofNat (m + 1))
  | Int.negSucc 0 => v.addAtNZ idx (Int.negSucc 0)
  | Int.negSucc (m + 1) => v.addAtNZ idx (Int.negSucc (m + 1))

def Vec23.add (a b : Vec23) : Vec23 :=
  ⟨a.v0+b.v0, a.v1+b.v1, a.v2+b.v2, a.v3+b.v3, a.v4+b.v4, a.v5+b.v5, a.v6+b.v6, a.v7+b.v7,
   a.v8+b.v8, a.v9+b.v9, a.v10+b.v10, a.v11+b.v11, a.v12+b.v12, a.v13+b.v13, a.v14+b.v14, a.v15+b.v15,
   a.v16+b.v16, a.v17+b.v17, a.v18+b.v18, a.v19+b.v19, a.v20+b.v20, a.v21+b.v21, a.v22+b.v22⟩

noncomputable def Vec23.eval {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (v : Vec23) : ℝ :=
  ∑ i : Fin 23, (v.get i : ℝ) * avgCanon Z i.1

lemma Vec23.eval_zero {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) : Vec23.zero.eval Z = 0 := by
  unfold Vec23.eval
  refine Finset.sum_eq_zero fun i _ => ?_
  fin_cases i <;> simp [Vec23.get, Vec23.zero]

private lemma Vec23.get_addAtNZ (v : Vec23) (idx : ℕ) (δ : ℤ) (i : Fin 23) :
    (v.addAtNZ idx δ).get i = v.get i + if i.1 = idx then δ else 0 := by
  rcases v with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩
  unfold Vec23.addAtNZ
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 =>
    simp only [sInt_eq]
    fin_cases i <;> first | (rw [if_pos rfl]; rfl) | (rw [if_neg (by decide), add_zero]; rfl)
  | k + 23 =>
    have hne : i.1 ≠ k + 23 := by omega
    simp [hne]

lemma Vec23.get_addAt (v : Vec23) (idx : ℕ) (δ : ℤ) (i : Fin 23) :
    (v.addAt idx δ).get i = v.get i + if i.1 = idx then δ else 0 := by
  cases δ with
  | ofNat m =>
    cases m with
    | zero => simp [Vec23.addAt]
    | succ m => exact Vec23.get_addAtNZ v idx (Int.ofNat (m + 1)) i
  | negSucc m =>
    cases m with
    | zero => exact Vec23.get_addAtNZ v idx (Int.negSucc 0) i
    | succ m => exact Vec23.get_addAtNZ v idx (Int.negSucc (m + 1)) i

lemma Vec23.eval_addAt {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (v : Vec23) {idx : ℕ} (hidx : idx < 23) (δ : ℤ) :
    (v.addAt idx δ).eval Z = v.eval Z + (δ : ℝ) * avgCanon Z idx := by
  unfold Vec23.eval
  have h1 : ∀ i : Fin 23, ((v.addAt idx δ).get i : ℝ) * avgCanon Z i.1 =
      (v.get i : ℝ) * avgCanon Z i.1 + if i = ⟨idx, hidx⟩ then (δ : ℝ) * avgCanon Z idx else 0 := fun i => by
    rw [Vec23.get_addAt]
    by_cases h : i = ⟨idx, hidx⟩
    · subst h; simp [add_mul]
    · have hv : i.1 ≠ idx := fun he => h (Fin.ext he)
      simp [h, hv]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

lemma Vec23.eval_add {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (a b : Vec23) :
    (a.add b).eval Z = a.eval Z + b.eval Z := by
  unfold Vec23.eval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : (a.add b).get i = a.get i + b.get i := by fin_cases i <;> rfl
  rw [hget]; push_cast; ring

/-! ### 3b. Exact canonical expansions of `σ_2, σ_3, σ_4, σ_5, σ_6` -/

lemma sigma_two_canon {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    2 * sigma 2 Z = avgCanon Z 0 := by
  rw [sigma_two hZ, hnorm, avgCanon_zero]; ring

private lemma evalActive_get3_00 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (hAR : activeRows (get3 m) = {0}) (hAC : activeCols (get3 m) = {0}) (h00 : get3 m 0 0 = m) :
    evalActive W (get3 m) = ∑ i : Fin n, ∑ j : Fin n, (W i j) ^ m := by
  have h0R : (0 : Fin 3) ∈ activeRows (get3 m) := by rw [hAR]; simp
  have h0C : (0 : Fin 3) ∈ activeCols (get3 m) := by rw [hAC]; simp
  let eR : (↥(activeRows (get3 m)) → Fin n) ≃ Fin n :=
    { toFun := fun u => u ⟨0, h0R⟩
      invFun := fun i _ => i
      left_inv := fun u => funext fun ⟨i, hi⟩ => by rw [hAR, Finset.mem_singleton] at hi; subst hi; rfl
      right_inv := fun _ => rfl }
  let eC : (↥(activeCols (get3 m)) → Fin n) ≃ Fin n :=
    { toFun := fun v => v ⟨0, h0C⟩
      invFun := fun j _ => j
      left_inv := fun v => funext fun ⟨j, hj⟩ => by rw [hAC, Finset.mem_singleton] at hj; subst hj; rfl
      right_inv := fun _ => rfl }
  unfold evalActive
  refine Fintype.sum_equiv eR _ _ fun u => ?_
  refine Fintype.sum_equiv eC _ _ fun v => ?_
  have hprodR : ∀ f : ↥(activeRows (get3 m)) → ℝ, ∏ i, f i = f ⟨0, h0R⟩ := fun f =>
    Finset.prod_eq_single (⟨0, h0R⟩ : ↥(activeRows (get3 m))) (fun ⟨i, hi⟩ _ hne => by
      rw [hAR, Finset.mem_singleton] at hi; exact absurd (Subtype.ext hi) hne) (fun h => absurd (Finset.mem_univ _) h)
  have hprodC : ∀ f : ↥(activeCols (get3 m)) → ℝ, ∏ j, f j = f ⟨0, h0C⟩ := fun f =>
    Finset.prod_eq_single (⟨0, h0C⟩ : ↥(activeCols (get3 m))) (fun ⟨j, hj⟩ _ hne => by
      rw [hAC, Finset.mem_singleton] at hj; exact absurd (Subtype.ext hj) hne) (fun h => absurd (Finset.mem_univ _) h)
  rw [hprodR, hprodC, h00]; rfl

lemma sigma_three_canon {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) :
    6 * sigma 3 Z = 4 * avgCanon Z 18 := by
  rw [sigma_three hZ]
  have hc18 : canonCode 18 = 3 := by decide
  have hev : ∀ W : Matrix (Fin n) (Fin n) ℝ, evalActive W (get3 3) = ∑ i : Fin n, ∑ j : Fin n, (W i j) ^ 3 :=
    fun W => evalActive_get3_00 W 3 (by decide) (by decide) (by decide)
  have hT : ∑ i : Fin n, ∑ j : Fin n, (Zᵀ i j) ^ 3 = ∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 3 := by
    rw [Finset.sum_comm]; rfl
  unfold avgCanon avgActive
  rw [hc18, hev Z, hev Zᵀ, hT]; ring

lemma sigma_four_canon {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    24 * sigma 4 Z = 3 * avgCanon Z 0 + 6 * avgCanon Z 8 - 36 * avgCanon Z 14 + 36 * avgCanon Z 20 := by
  rw [sigma_four_exact hZ hnorm, avgCanon_zero]
  have hc20 : canonCode 20 = 4 := by decide
  have hc14 : canonCode 14 = 1026 := by decide
  have hc8 : canonCode 8 = 4617 := by decide
  -- Graph 20 (`((4,),)`): `∑ i j, Z_{ij}^4`
  have h20 : avgCanon Z 20 = ∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 4 := by
    have hev : ∀ W : Matrix (Fin n) (Fin n) ℝ, evalActive W (get3 4) = ∑ i : Fin n, ∑ j : Fin n, (W i j) ^ 4 :=
      fun W => evalActive_get3_00 W 4 (by decide) (by decide) (by decide)
    have hT : ∑ i : Fin n, ∑ j : Fin n, (Zᵀ i j) ^ 4 = ∑ i : Fin n, ∑ j : Fin n, (Z i j) ^ 4 := by
      rw [Finset.sum_comm]; rfl
    unfold avgCanon avgActive; rw [hc20, hev Z, hev Zᵀ, hT]; ring
  -- Graph 14 (`((2,), (2,))`, pack=1026): `evalActive Z = ∑ j, (∑ i, Z_{ij}^2)^2`, `evalActive Zᵀ = ∑ i, (∑ j, Z_{ij}^2)^2`!
  have h14 : 2 * avgCanon Z 14 =
      (∑ i : Fin n, (∑ j : Fin n, (Z i j) ^ 2) ^ 2) + (∑ j : Fin n, (∑ i : Fin n, (Z i j) ^ 2) ^ 2) := by
    have hev : ∀ W : Matrix (Fin n) (Fin n) ℝ,
        evalActive W (get3 1026) = ∑ j : Fin n, (∑ i : Fin n, (W i j) ^ 2) ^ 2 := by
      intro W
      have hAR : activeRows (get3 1026) = {0, 1} := by decide
      have hAC : activeCols (get3 1026) = {0} := by decide
      have h0R : (0 : Fin 3) ∈ activeRows (get3 1026) := by rw [hAR]; simp
      have h1R : (1 : Fin 3) ∈ activeRows (get3 1026) := by rw [hAR]; simp
      have h0C : (0 : Fin 3) ∈ activeCols (get3 1026) := by rw [hAC]; simp
      let eR : (↥(activeRows (get3 1026)) → Fin n) ≃ Fin n × Fin n :=
        { toFun := fun u => (u ⟨0, h0R⟩, u ⟨1, h1R⟩)
          invFun := fun p i => if i.1 = 0 then p.1 else p.2
          left_inv := fun u => funext fun ⟨i, hi⟩ => by
            rw [hAR] at hi; simp at hi; rcases hi with rfl | rfl <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      let eC : (↥(activeCols (get3 1026)) → Fin n) ≃ Fin n :=
        { toFun := fun v => v ⟨0, h0C⟩
          invFun := fun j _ => j
          left_inv := fun v => funext fun ⟨j, hj⟩ => by rw [hAC, Finset.mem_singleton] at hj; subst hj; rfl
          right_inv := fun _ => rfl }
      have hprodR : ∀ f : ↥(activeRows (get3 1026)) → ℝ, ∏ i, f i = f ⟨0, h0R⟩ * f ⟨1, h1R⟩ := fun f => by
        have hu : (Finset.univ : Finset (↥(activeRows (get3 1026)))) = {⟨0, h0R⟩, ⟨1, h1R⟩} := by
          ext ⟨i, hi⟩; rw [hAR] at hi; simp at hi; rcases hi with rfl | rfl <;> simp
        rw [hu, Finset.prod_pair (by intro h; have := congrArg (fun x => x.1.1) h; simp at this)]
      have hprodC : ∀ f : ↥(activeCols (get3 1026)) → ℝ, ∏ j, f j = f ⟨0, h0C⟩ := fun f =>
        Finset.prod_eq_single (⟨0, h0C⟩ : ↥(activeCols (get3 1026))) (fun ⟨j, hj⟩ _ hne => by
          rw [hAC, Finset.mem_singleton] at hj; exact absurd (Subtype.ext hj) hne) (fun h => absurd (Finset.mem_univ _) h)
      unfold evalActive
      have hstep : (∑ u : ↥(activeRows (get3 1026)) → Fin n, ∑ v : ↥(activeCols (get3 1026)) → Fin n,
            ∏ i, ∏ j, W (u i) (v j) ^ get3 1026 i.1 j.1) =
          ∑ p : Fin n × Fin n, ∑ j : Fin n, W p.1 j ^ 2 * W p.2 j ^ 2 := by
        refine Fintype.sum_equiv eR _ _ fun u => ?_
        refine Fintype.sum_equiv eC _ _ fun v => ?_
        rw [hprodR, hprodC, hprodC]
        have hg0 : get3 1026 0 0 = 2 := by decide
        have hg1 : get3 1026 1 0 = 2 := by decide
        rw [hg0, hg1]; rfl
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only; exact (Finset.mul_sum _ _ _).symm
    unfold avgCanon avgActive; rw [hc14, hev Z, hev Zᵀ]
    have hT : ∑ j : Fin n, (∑ i : Fin n, (Zᵀ i j) ^ 2) ^ 2 = ∑ i : Fin n, (∑ j : Fin n, (Z i j) ^ 2) ^ 2 := rfl
    rw [hT]; ring
  -- Graph 8 (`((1,1), (1,1))`, pack=4617): `∑ i1 i2, (∑ j, Z_{i1 j} * Z_{i2 j})^2`!
  have h8 : avgCanon Z 8 = ∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2 := by
    have hev : ∀ W : Matrix (Fin n) (Fin n) ℝ,
        evalActive W (get3 4617) = ∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, W i₁ j * W i₂ j) ^ 2 := by
      intro W
      have hAR : activeRows (get3 4617) = {0, 1} := by decide
      have hAC : activeCols (get3 4617) = {0, 1} := by decide
      have h0R : (0 : Fin 3) ∈ activeRows (get3 4617) := by rw [hAR]; simp
      have h1R : (1 : Fin 3) ∈ activeRows (get3 4617) := by rw [hAR]; simp
      have h0C : (0 : Fin 3) ∈ activeCols (get3 4617) := by rw [hAC]; simp
      have h1C : (1 : Fin 3) ∈ activeCols (get3 4617) := by rw [hAC]; simp
      let eR : (↥(activeRows (get3 4617)) → Fin n) ≃ Fin n × Fin n :=
        { toFun := fun u => (u ⟨0, h0R⟩, u ⟨1, h1R⟩)
          invFun := fun p i => if i.1 = 0 then p.1 else p.2
          left_inv := fun u => funext fun ⟨i, hi⟩ => by
            rw [hAR] at hi; simp at hi; rcases hi with rfl | rfl <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      let eC : (↥(activeCols (get3 4617)) → Fin n) ≃ Fin n × Fin n :=
        { toFun := fun v => (v ⟨0, h0C⟩, v ⟨1, h1C⟩)
          invFun := fun q j => if j.1 = 0 then q.1 else q.2
          left_inv := fun v => funext fun ⟨j, hj⟩ => by
            rw [hAC] at hj; simp at hj; rcases hj with rfl | rfl <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hprodR : ∀ f : ↥(activeRows (get3 4617)) → ℝ, ∏ i, f i = f ⟨0, h0R⟩ * f ⟨1, h1R⟩ := fun f => by
        have hu : (Finset.univ : Finset (↥(activeRows (get3 4617)))) = {⟨0, h0R⟩, ⟨1, h1R⟩} := by
          ext ⟨i, hi⟩; rw [hAR] at hi; simp at hi; rcases hi with rfl | rfl <;> simp
        rw [hu, Finset.prod_pair (by intro h; have := congrArg (fun x => x.1.1) h; simp at this)]
      have hprodC : ∀ f : ↥(activeCols (get3 4617)) → ℝ, ∏ j, f j = f ⟨0, h0C⟩ * f ⟨1, h1C⟩ := fun f => by
        have hu : (Finset.univ : Finset (↥(activeCols (get3 4617)))) = {⟨0, h0C⟩, ⟨1, h1C⟩} := by
          ext ⟨j, hj⟩; rw [hAC] at hj; simp at hj; rcases hj with rfl | rfl <;> simp
        rw [hu, Finset.prod_pair (by intro h; have := congrArg (fun x => x.1.1) h; simp at this)]
      unfold evalActive
      have hstep : (∑ u : ↥(activeRows (get3 4617)) → Fin n, ∑ v : ↥(activeCols (get3 4617)) → Fin n,
            ∏ i, ∏ j, W (u i) (v j) ^ get3 4617 i.1 j.1) =
          ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, (W p.1 q.1 * W p.1 q.2) * (W p.2 q.1 * W p.2 q.2) := by
        refine Fintype.sum_equiv eR _ _ fun u => ?_
        refine Fintype.sum_equiv eC _ _ fun v => ?_
        rw [hprodR, hprodC, hprodC]
        have h00 : get3 4617 0 0 = 1 := by decide
        have h01 : get3 4617 0 1 = 1 := by decide
        have h10 : get3 4617 1 0 = 1 := by decide
        have h11 : get3 4617 1 1 = 1 := by decide
        rw [h00, h01, h10, h11]; simp [eR, eC]
      rw [hstep, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
    have hsym : ∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, Zᵀ i₁ j * Zᵀ i₂ j) ^ 2 =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, Z i₁ j * Z i₂ j) ^ 2 := by
      have h1 : ∀ W : Matrix (Fin n) (Fin n) ℝ,
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, (∑ j : Fin n, W i₁ j * W i₂ j) ^ 2 =
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, W i₁ j₁ * W i₂ j₁ * W i₁ j₂ * W i₂ j₂ := fun W =>
        Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
      rw [h1 Zᵀ, h1 Z]
      calc ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₁ * Z i₂ j₂
          = ∑ j₁ : Fin n, ∑ i₁ : Fin n, ∑ j₂ : Fin n, ∑ i₂ : Fin n, Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₁ * Z i₂ j₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₂ : Fin n, Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₁ * Z i₂ j₂ :=
            Finset.sum_comm
        _ = ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n, Z i₁ j₁ * Z i₁ j₂ * Z i₂ j₁ * Z i₂ j₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, Z i₁ j₁ * Z i₂ j₁ * Z i₁ j₂ * Z i₂ j₂ := by
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    unfold avgCanon avgActive; rw [hc8, hev Z, hev Zᵀ, hsym]; ring
  linarith

/-! #### Universal block-map / conjugacy engine for `σ_5` and `σ_6` -/

noncomputable def pairTerm {n k : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (π₁ π₂ : Perm (Fin k)) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π₁ t) = r t),
    ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin n => ∀ t, c (π₂ t) = c t),
      ∏ t : Fin k, Z (r t) (c t)

lemma pairTerm_transpose {n k : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (π₁ π₂ : Perm (Fin k)) :
    pairTerm Zᵀ π₁ π₂ = pairTerm Z π₂ π₁ := by
  unfold pairTerm; rw [Finset.sum_comm]; rfl

lemma pairTerm_conj {n k : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (τ π₁ π₂ : Perm (Fin k)) :
    pairTerm Z (τ * π₁ * τ⁻¹) (τ * π₂ * τ⁻¹) = pairTerm Z π₁ π₂ := by
  unfold pairTerm
  refine Finset.sum_bij (fun r _ => fun t => r (τ t))
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => by
      have h := (Finset.mem_filter.mp hr).2 (τ t)
      simpa [Perm.mul_apply] using h⟩)
    (fun r₁ _ r₂ _ h => funext fun t => by
      have := congrFun h (τ⁻¹ t); simpa using this)
    (fun r hr => ⟨fun t => r (τ⁻¹ t),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => by
        have h := (Finset.mem_filter.mp hr).2 (τ⁻¹ t)
        simpa [Perm.mul_apply] using h⟩,
      funext fun t => by simp⟩)
    (fun r _ => ?_)
  refine Finset.sum_bij (fun c _ => fun t => c (τ t))
    (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => by
      have h := (Finset.mem_filter.mp hc).2 (τ t)
      simpa [Perm.mul_apply] using h⟩)
    (fun c₁ _ c₂ _ h => funext fun t => by
      have := congrFun h (τ⁻¹ t); simpa using this)
    (fun c hc => ⟨fun t => c (τ⁻¹ t),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => by
        have h := (Finset.mem_filter.mp hc).2 (τ⁻¹ t)
        simpa [Perm.mul_apply] using h⟩,
      funext fun t => by simp⟩)
    (fun c _ => (Equiv.prod_comp τ (fun t => Z (r t) (c t))).symm)

lemma sum_pairTerm_conj {n k : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (τ π₁ π₁' : Perm (Fin k))
    (hconj : τ * π₁ * τ⁻¹ = π₁') :
    let Dk := Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, π t ≠ t)
    ∑ π₂ ∈ Dk, (Perm.sign π₂ : ℝ) * pairTerm Z π₁' π₂ =
    ∑ π₂ ∈ Dk, (Perm.sign π₂ : ℝ) * pairTerm Z π₁ π₂ := by
  intro Dk
  rw [← hconj]
  refine Finset.sum_bij (fun π₂ _ => τ⁻¹ * π₂ * τ)
    (fun π₂ hπ₂ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => by
      have hne := (Finset.mem_filter.mp hπ₂).2 (τ t)
      have : π₂ (τ t) = τ t := by
        have h1 := congrArg τ ht; simpa [Perm.mul_apply] using h1
      exact hne this⟩)
    (fun a _ b _ h => by
      have h1 := congrArg (fun x => τ * x * τ⁻¹) h
      simpa [mul_assoc] using h1)
    (fun π₂ hπ₂ => ⟨τ * π₂ * τ⁻¹,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => by
        have hne := (Finset.mem_filter.mp hπ₂).2 (τ⁻¹ t)
        have : π₂ (τ⁻¹ t) = τ⁻¹ t := by
          have h1 := congrArg (fun x => τ⁻¹ x) ht; simpa [Perm.mul_apply] using h1
        exact hne this⟩,
      by group⟩)
    (fun π₂ _ => by
      have hs : Perm.sign (τ⁻¹ * π₂ * τ) = Perm.sign π₂ := by
        rw [map_mul, map_mul, map_inv, mul_comm (Perm.sign τ)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      have hp : pairTerm Z (τ * π₁ * τ⁻¹) π₂ = pairTerm Z π₁ (τ⁻¹ * π₂ * τ) := by
        have := pairTerm_conj Z τ π₁ (τ⁻¹ * π₂ * τ)
        rwa [show τ * (τ⁻¹ * π₂ * τ) * τ⁻¹ = π₂ by group] at this
      rw [hs, hp])

def reachL (steps : ℕ) (p : List ℕ) (cur target : ℕ) : Bool :=
  match steps with
  | 0 => cur == target
  | s + 1 => cur == target || reachL s p (p.getD cur 0) target

def isBlockMapL (k : ℕ) (p blk : List ℕ) : Bool :=
  blk.length == k &&
  (List.range k).all (fun i => blk.getD i 0 < 3 && blk.getD (p.getD i 0) 0 == blk.getD i 0) &&
  (List.range k).all (fun i => (List.range k).all (fun j =>
    if blk.getD i 0 == blk.getD j 0 then reachL k p i j else true))

def overlapMat4 (k : ℕ) (b₁ b₂ : List ℕ) : Mat4 :=
  (List.range k).foldl (fun A t => A.inc (b₁.getD t 0) (b₂.getD t 0)) Mat4.zero

lemma reachL_spec {k : ℕ} (π : Perm (Fin k)) (p : List ℕ)
    (hπ : ∀ t : Fin k, (π t).1 = p.getD t.1 0) :
    ∀ (steps : ℕ) (cur target : Fin k), reachL steps p cur.1 target.1 = true →
      ∃ r : ℕ, (π ^ r) cur = target := by
  intro steps
  induction steps with
  | zero =>
    intro cur target h
    simp only [reachL, beq_iff_eq] at h
    exact ⟨0, by simp [Fin.ext h]⟩
  | succ s ih =>
    intro cur target h
    simp only [reachL, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by simp [Fin.ext h]⟩
    · rw [← hπ cur] at h
      rcases ih (π cur) target h with ⟨r, hr⟩
      exact ⟨r + 1, by rw [pow_succ, Perm.mul_apply]; exact hr⟩

lemma fix_iff_blockMap {n k : ℕ} (π : Perm (Fin k)) (p blk : List ℕ)
    (hπ : ∀ t : Fin k, (π t).1 = p.getD t.1 0)
    (hbm : isBlockMapL k p blk = true) (f : Fin k → Fin n) :
    (∀ t : Fin k, f (π t) = f t) ↔ (∀ t₁ t₂ : Fin k, blk.getD t₁.1 0 = blk.getD t₂.1 0 → f t₁ = f t₂) := by
  unfold isBlockMapL at hbm
  simp only [Bool.and_eq_true, beq_iff_eq] at hbm
  rcases hbm with ⟨⟨_, hinv⟩, hreach⟩
  constructor
  · intro hf t₁ t₂ hbeq
    have hr1 := List.all_eq_true.mp hreach t₁.1 (List.mem_range.mpr t₁.2)
    have hr2 := List.all_eq_true.mp hr1 t₂.1 (List.mem_range.mpr t₂.2)
    simp only [hbeq, ↓reduceIte] at hr2
    rcases reachL_spec π p hπ k t₁ t₂ hr2 with ⟨r, hr⟩
    have hpow : ∀ m : ℕ, f ((π ^ m) t₁) = f t₁ := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Perm.mul_apply, hf, ih]
    rw [← hr, hpow r]
  · intro hblk t
    have hi := List.all_eq_true.mp hinv t.1 (List.mem_range.mpr t.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    rw [← hπ t] at hi
    exact hblk (π t) t hi.2

lemma pairTerm_eq_evalActive_overlap {n k : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (π₁ π₂ : Perm (Fin k)) (p₁ p₂ b₁ b₂ : List ℕ)
    (hπ₁ : ∀ t : Fin k, (π₁ t).1 = p₁.getD t.1 0)
    (hπ₂ : ∀ t : Fin k, (π₂ t).1 = p₂.getD t.1 0)
    (hbm₁ : isBlockMapL k p₁ b₁ = true)
    (hbm₂ : isBlockMapL k p₂ b₂ = true) :
    pairTerm Z π₁ π₂ = evalActive Z (fun (i j : Fin 3) => (overlapMat4 k b₁ b₂).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) := by
  let E : Fin 3 → Fin 3 → ℕ := fun i j => (overlapMat4 k b₁ b₂).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hb1_lt : ∀ t : Fin k, b₁.getD t.1 0 < 3 := fun t => by
    unfold isBlockMapL at hbm₁; simp only [Bool.and_eq_true] at hbm₁
    have := List.all_eq_true.mp hbm₁.1.2 t.1 (List.mem_range.mpr t.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have hb2_lt : ∀ t : Fin k, b₂.getD t.1 0 < 3 := fun t => by
    unfold isBlockMapL at hbm₂; simp only [Bool.and_eq_true] at hbm₂
    have := List.all_eq_true.mp hbm₂.1.2 t.1 (List.mem_range.mpr t.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  let f1 : Fin k → Fin 3 := fun t => ⟨b₁.getD t.1 0, hb1_lt t⟩
  let f2 : Fin k → Fin 3 := fun t => ⟨b₂.getD t.1 0, hb2_lt t⟩
  have hE_card : ∀ i j : Fin 3, E i j = (Finset.univ.filter fun t : Fin k => f1 t = i ∧ f2 t = j).card := by
    intro i j
    have hM : (overlapMat4 k b₁ b₂).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        ((List.range k).filter fun t => b₁.getD t 0 == i.1 && b₂.getD t 0 == j.1).length := by
      have hfold : ∀ (L : List ℕ) (M : Mat4),
          (L.foldl (fun A t => A.inc (b₁.getD t 0) (b₂.getD t 0)) M).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
          M.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ + (L.filter fun t => b₁.getD t 0 == i.1 && b₂.getD t 0 == j.1).length := by
        intro L; induction L with
        | nil => intro M; simp
        | cons x xs ih =>
          intro M; simp only [List.foldl_cons, ih, Mat4.get_inc, List.filter_cons]
          by_cases h : b₁.getD x 0 = i.1 ∧ b₂.getD x 0 = j.1
          · have hb : (b₁.getD x 0 == i.1 && b₂.getD x 0 == j.1) = true := by
              simp only [Bool.and_eq_true, beq_iff_eq]; exact h
            rw [if_pos h, hb]; simp; omega
          · have hb : (b₁.getD x 0 == i.1 && b₂.getD x 0 == j.1) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
            rw [if_neg h, hb]; simp
      unfold overlapMat4; rw [hfold]
      have hz : Mat4.zero.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by fin_cases i <;> fin_cases j <;> rfl
      rw [hz, zero_add]
    dsimp [E]; rw [hM]
    -- Bijection between filtered `List.range k` and filtered `Finset.univ : Finset (Fin k)`!
    have hnd : ((List.range k).filter fun t => b₁.getD t 0 == i.1 && b₂.getD t 0 == j.1).Nodup :=
      (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun t ht => ⟨t, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1⟩)
      (fun t ht => by
        have h := (List.mem_filter.mp (List.mem_toFinset.mp ht)).2
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h.1, Fin.ext h.2⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun t ht => by
        have h := (Finset.mem_filter.mp ht).2
        refine ⟨t.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr t.2, ?_⟩), Fin.ext rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩)
  have hAR : ∀ i : Fin 3, i ∈ activeRows E ↔ ∃ t : Fin k, f1 t = i := fun i => by
    simp only [activeRows, Finset.mem_filter, Finset.mem_univ, true_and, hE_card, Finset.card_pos]
    constructor
    · rintro ⟨j, ⟨t, ht⟩⟩; exact ⟨t, (Finset.mem_filter.mp ht).2.1⟩
    · rintro ⟨t, rfl⟩; exact ⟨f2 t, ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩
  have hAC : ∀ j : Fin 3, j ∈ activeCols E ↔ ∃ t : Fin k, f2 t = j := fun j => by
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, hE_card, Finset.card_pos]
    constructor
    · rintro ⟨i, ⟨t, ht⟩⟩; exact ⟨t, (Finset.mem_filter.mp ht).2.2⟩
    · rintro ⟨t, rfl⟩; exact ⟨f1 t, ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩
  let AR := {i : Fin 3 // i ∈ activeRows E}
  let AC := {j : Fin 3 // j ∈ activeCols E}
  unfold pairTerm evalActive
  refine Finset.sum_bij (fun r hr => fun i : AR => r ((hAR i.1).mp i.2).choose)
    (fun _ _ => Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ hEq => funext fun t => by
      have h1 := (fix_iff_blockMap π₁ p₁ b₁ hπ₁ hbm₁ r₁).mp (Finset.mem_filter.mp hr₁).2
      have h2 := (fix_iff_blockMap π₁ p₁ b₁ hπ₁ hbm₁ r₂).mp (Finset.mem_filter.mp hr₂).2
      let i : AR := ⟨f1 t, (hAR (f1 t)).mpr ⟨t, rfl⟩⟩
      let t₀ := ((hAR i.1).mp i.2).choose
      have ht₀ : f1 t₀ = f1 t := ((hAR i.1).mp i.2).choose_spec
      have heq0 : r₁ t₀ = r₂ t₀ := congrFun hEq i
      rw [h1 t t₀ (congrArg Fin.val ht₀.symm), h2 t t₀ (congrArg Fin.val ht₀.symm), heq0])
    (fun u _ => ⟨fun t => u ⟨f1 t, (hAR (f1 t)).mpr ⟨t, rfl⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (fix_iff_blockMap π₁ p₁ b₁ hπ₁ hbm₁ (fun t => u ⟨f1 t, (hAR (f1 t)).mpr ⟨t, rfl⟩⟩)).mpr fun t₁ t₂ h =>
          congrArg u (Subtype.ext (Fin.ext h))⟩,
      funext fun i => by
        dsimp only
        have ht₀ : f1 ((hAR i.1).mp i.2).choose = i.1 := ((hAR i.1).mp i.2).choose_spec
        congr 1; exact Subtype.ext ht₀⟩)
    (fun r hr => by
      have h1 := (fix_iff_blockMap π₁ p₁ b₁ hπ₁ hbm₁ r).mp (Finset.mem_filter.mp hr).2
      refine Finset.sum_bij (fun c hc => fun j : AC => c ((hAC j.1).mp j.2).choose)
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ hEq => funext fun t => by
          have hc1 := (fix_iff_blockMap π₂ p₂ b₂ hπ₂ hbm₂ c₁).mp (Finset.mem_filter.mp hc₁).2
          have hc2 := (fix_iff_blockMap π₂ p₂ b₂ hπ₂ hbm₂ c₂).mp (Finset.mem_filter.mp hc₂).2
          let j : AC := ⟨f2 t, (hAC (f2 t)).mpr ⟨t, rfl⟩⟩
          let t₀ := ((hAC j.1).mp j.2).choose
          have ht₀ : f2 t₀ = f2 t := ((hAC j.1).mp j.2).choose_spec
          have heq0 : c₁ t₀ = c₂ t₀ := congrFun hEq j
          rw [hc1 t t₀ (congrArg Fin.val ht₀.symm), hc2 t t₀ (congrArg Fin.val ht₀.symm), heq0])
        (fun v _ => ⟨fun t => v ⟨f2 t, (hAC (f2 t)).mpr ⟨t, rfl⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (fix_iff_blockMap π₂ p₂ b₂ hπ₂ hbm₂ (fun t => v ⟨f2 t, (hAC (f2 t)).mpr ⟨t, rfl⟩⟩)).mpr fun t₁ t₂ h =>
              congrArg v (Subtype.ext (Fin.ext h))⟩,
          funext fun j => by
            dsimp only
            have ht₀ : f2 ((hAC j.1).mp j.2).choose = j.1 := ((hAC j.1).mp j.2).choose_spec
            congr 1; exact Subtype.ext ht₀⟩)
        (fun c hc => by
          have h2 := (fix_iff_blockMap π₂ p₂ b₂ hπ₂ hbm₂ c).mp (Finset.mem_filter.mp hc).2
          let u : AR → Fin n := fun i => r ((hAR i.1).mp i.2).choose
          let v : AC → Fin n := fun j => c ((hAC j.1).mp j.2).choose
          have hru : ∀ t : Fin k, r t = u ⟨f1 t, (hAR (f1 t)).mpr ⟨t, rfl⟩⟩ := fun t =>
            h1 t _ (congrArg Fin.val ((hAR (f1 t)).mp ((hAR (f1 t)).mpr ⟨t, rfl⟩)).choose_spec.symm)
          have hcv : ∀ t : Fin k, c t = v ⟨f2 t, (hAC (f2 t)).mpr ⟨t, rfl⟩⟩ := fun t =>
            h2 t _ (congrArg Fin.val ((hAC (f2 t)).mp ((hAC (f2 t)).mpr ⟨t, rfl⟩)).choose_spec.symm)
          -- Partition `Finset.univ : Finset (Fin k)` by `(f1 t, f2 t) ∈ AR × AC`!
          have hpart : (Finset.univ : Finset (Fin k)) =
              (Finset.univ : Finset (AR × AC)).biUnion
                (fun p => Finset.univ.filter fun t : Fin k => f1 t = p.1.1 ∧ f2 t = p.2.1) := by
            ext t; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact ⟨(⟨f1 t, (hAR (f1 t)).mpr ⟨t, rfl⟩⟩, ⟨f2 t, (hAC (f2 t)).mpr ⟨t, rfl⟩⟩), rfl, rfl⟩
          rw [hpart, Finset.prod_biUnion (fun p₁ _ p₂ _ hne => by
            dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
            have a := (Finset.mem_filter.mp ht1).2; have b := (Finset.mem_filter.mp ht2).2
            exact hne (Prod.ext (Subtype.ext (a.1.symm.trans b.1)) (Subtype.ext (a.2.symm.trans b.2))))]
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin k => f1 t = i.1 ∧ f2 t = j.1),
              Z (r t) (c t) = Z (u i) (v j) := fun t ht => by
            have hp := (Finset.mem_filter.mp ht).2
            rw [hru t, hcv t]
            have hi' : (⟨f1 t, (hAR (f1 t)).mpr ⟨t, rfl⟩⟩ : AR) = i := Subtype.ext hp.1
            have hj' : (⟨f2 t, (hAC (f2 t)).mpr ⟨t, rfl⟩⟩ : AC) = j := Subtype.ext hp.2
            rw [hi', hj']
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]
          exact congrArg (Z (u i) (v j) ^ ·) (hE_card i.1 j.1).symm))

/-! #### Pure-`List Nat` pruned derangement generator & cycle analyzer for `k = 5, 6` -/

def genDerAux (k : ℕ) : ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, _, revAcc => [revAcc.reverse]
  | rem + 1, pos, usedMask, revAcc =>
    (List.range k).flatMap fun v =>
      if v == pos || ((usedMask >>> v) &&& 1) == 1 then []
      else genDerAux k rem (pos + 1) (usedMask ||| (1 <<< v)) (v :: revAcc)

def genDerList (k : ℕ) : List (List ℕ) := genDerAux k k 0 0 []

def invList (k : ℕ) (p : List ℕ) : List ℕ :=
  (List.range k).map fun i => (List.range k).find? (fun j => p.getD j 0 == i) |>.getD 0

def isPermL (k : ℕ) (p : List ℕ) : Bool :=
  let g := invList k p
  p.length == k &&
  (List.range k).all fun i =>
    let pi := p.getD i 0
    let gi := g.getD i 0
    pi < k && gi < k && g.getD pi 0 == i && p.getD gi 0 == i

def isDerL (k : ℕ) (p : List ℕ) : Bool :=
  isPermL k p && (List.range k).all fun i => p.getD i 0 != i

def permCodeL (k : ℕ) (p : List ℕ) : ℕ :=
  p.foldl (fun acc x => acc * k + x) 0

def isSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && isSortedStrict (b :: rest)

def cycleFrom (steps : ℕ) (p : List ℕ) (start cur : ℕ) : List ℕ :=
  match steps with
  | 0 => []
  | s + 1 =>
    let nxt := p.getD cur 0
    if nxt == start then [cur] else cur :: cycleFrom s p start nxt

def allCyclesGo (k : ℕ) (p : List ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | rem + 1, i, seen =>
    if ((seen >>> i) &&& 1) == 1 then allCyclesGo k p rem (i + 1) seen
    else
      let cyc := cycleFrom k p i i
      let seen' := cyc.foldl (fun m x => m ||| (1 <<< x)) seen
      cyc :: allCyclesGo k p rem (i + 1) seen'

def allCycles (k : ℕ) (p : List ℕ) : List (List ℕ) := allCyclesGo k p k 0 0

def insertByLen (c : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [c]
  | h :: t => if h.length ≤ c.length then c :: h :: t else h :: insertByLen c t

def sortByDescLen : List (List ℕ) → List (List ℕ)
  | [] => []
  | c :: rest => insertByLen c (sortByDescLen rest)

def blkOfCycles (k : ℕ) (cycs : List (List ℕ)) : List ℕ :=
  (List.range k).map fun i =>
    let rec findIdx (idx : ℕ) : List (List ℕ) → ℕ
      | [] => 0
      | c :: cs => if c.contains i then idx else findIdx (idx + 1) cs
    findIdx 0 cycs

def clsOfLens (k : ℕ) (lens : List ℕ) : ℕ :=
  if k == 5 then
    match lens with | [5] => 0 | [3, 2] => 1 | _ => 99
  else
    match lens with | [6] => 0 | [4, 2] => 1 | [3, 3] => 2 | [2, 2, 2] => 3 | _ => 99

def repsL (k : ℕ) : List (List ℕ × ℤ × List ℕ) :=
  if k == 5 then
    [([1,2,3,4,0], 1, [0,0,0,0,0]),
     ([1,2,0,4,3], -1, [0,0,0,1,1])]
  else
    [([1,2,3,4,5,0], -1, [0,0,0,0,0,0]),
     ([1,2,3,0,5,4], 1, [0,0,0,0,1,1]),
     ([1,2,0,4,5,3], 1, [0,0,0,1,1,1]),
     ([1,0,3,2,5,4], -1, [0,0,1,1,2,2])]

def isConjL (k : ℕ) (rep p tau : List ℕ) : Bool :=
  isPermL k tau && (List.range k).all fun i => tau.getD (rep.getD i 0) 0 == p.getD (tau.getD i 0) 0

def analyzeDer (k : ℕ) (p : List ℕ) : ℕ × List ℕ × List ℕ :=
  let cycs := sortByDescLen (allCycles k p)
  (clsOfLens k (cycs.map List.length), blkOfCycles k cycs, cycs.flatten)

def seqVec23 {α : Type} (v : Vec23) (k : Vec23 → α) : α :=
  match v with
  | ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩ =>
    k ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22⟩

lemma seqVec23_eq {α : Type} (v : Vec23) (k : Vec23 → α) : seqVec23 v k = k v := by
  rcases v with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl

def foldlVec23 {α : Type} (f : Vec23 → α → Vec23) : Vec23 → List α → Vec23
  | acc, [] => acc
  | acc, x :: xs => seqVec23 (f acc x) fun acc' => foldlVec23 f acc' xs

lemma foldlVec23_eq_foldl {α : Type} (f : Vec23 → α → Vec23) (init : Vec23) (L : List α) :
    foldlVec23 f init L = L.foldl f init := by
  induction L generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [foldlVec23, seqVec23_eq, List.foldl_cons, ih]

def listLenTR {α : Type} : List α → ℕ → ℕ
  | [], acc => acc
  | _ :: xs, acc => sNat (acc + 1) fun acc' => listLenTR xs acc'

lemma listLenTR_eq {α : Type} (L : List α) (acc : ℕ) : listLenTR L acc = L.length + acc := by
  induction L generalizing acc with
  | nil => simp [listLenTR]
  | cons _ xs ih => simp only [listLenTR, sNat_eq, ih, List.length_cons]; omega

def isSortedCodes (k : ℕ) : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => permCodeL k a < permCodeL k b && isSortedCodes k (b :: rest)

lemma isSortedCodes_eq (k : ℕ) (L : List (List ℕ)) :
    isSortedCodes k L = isSortedStrict (L.map (permCodeL k)) := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => simp only [isSortedCodes, List.map_cons, isSortedStrict, ih]

def countClsTR (k c : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
    if (analyzeDer k p).1 == c then sNat (acc + 1) fun acc' => countClsTR k c ps acc'
    else countClsTR k c ps acc

lemma countClsTR_eq (k c : ℕ) (L : List (List ℕ)) (acc : ℕ) :
    countClsTR k c L acc = (L.filter fun p => (analyzeDer k p).1 == c).length + acc := by
  induction L generalizing acc with
  | nil => simp [countClsTR]
  | cons p ps ih =>
    unfold countClsTR
    by_cases h : ((analyzeDer k p).1 == c) = true
    · simp only [h, ↓reduceIte, sNat_eq, ih, List.filter_cons, List.length_cons]; omega
    · simp only [h, ↓reduceIte, ih, List.filter_cons, Bool.false_eq_true]

def checkDerTable (k expectedLen : ℕ) : Bool :=
  let L := genDerList k
  let reps := repsL k
  listLenTR L 0 == expectedLen &&
  isSortedCodes k L &&
  L.all fun p =>
    let (cls, blk, tau) := analyzeDer k p
    isDerL k p && isBlockMapL k p blk &&
    match reps[cls]? with
    | some (rep, _, _) => isConjL k rep p tau
    | none => false

def checkSigmaAllValid (k : ℕ) : Bool :=
  let L := genDerList k
  let reps := repsL k
  (List.range reps.length).all fun c =>
    match reps[c]? with
    | none => false
    | some (rep, _, b1) =>
      isBlockMapL k rep b1 &&
      L.all fun p =>
        let (c2, b2, _) := analyzeDer k p
        c2 < reps.length &&
        match (overlapMat4 k b1 b2).reduce4Fast 3 3 with
        | some (_, idx) => idx < 23
        | _ => false

def genDerBucket (k v : ℕ) : List (List ℕ) := genDerAux k (k - 1) 1 (1 <<< v) [v]

def checkDerBucket (k v expectedLen : ℕ) : Bool :=
  let B := genDerBucket k v
  let reps := repsL k
  listLenTR B 0 == expectedLen &&
  isSortedCodes k B &&
  B.all fun p =>
    p.getD 0 0 == v &&
    let (cls, blk, tau) := analyzeDer k p
    isDerL k p && isBlockMapL k p blk &&
    match reps[cls]? with
    | some (rep, _, _) => isConjL k rep p tau
    | none => false

def checkSigmaBucket (k : ℕ) (B : List (List ℕ)) : Bool :=
  let reps := repsL k
  (List.range reps.length).all fun c =>
    match reps[c]? with
    | none => false
    | some (rep, _, b1) =>
      isBlockMapL k rep b1 &&
      B.all fun p =>
        let (c2, b2, _) := analyzeDer k p
        c2 < reps.length &&
        match (overlapMat4 k b1 b2).reduce4Fast 3 3 with
        | some (_, idx) => idx < 23
        | _ => false

def sigmaAccOneC (k : ℕ) (b1 : List ℕ) (w1 : ℤ) (B : List (List ℕ)) : Vec23 :=
  let reps := repsL k
  foldlVec23 (fun acc2 p =>
    let (c2, b2, _) := analyzeDer k p
    match reps[c2]? with
    | none => acc2
    | some (_, s2, _) =>
      match (overlapMat4 k b1 b2).reduce4Fast 3 3 with
      | some (_, idx) => if idx < 23 then acc2.addAt idx (w1 * s2) else acc2
      | _ => acc2) Vec23.zero B

def sigmaAccBucket (k : ℕ) (ws : List ℤ) (B : List (List ℕ)) : Vec23 :=
  let reps := repsL k
  (List.range reps.length).foldl (fun acc c =>
    match reps[c]? with
    | none => acc
    | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) B)) Vec23.zero

def sigma5Target : Vec23 :=
  Vec23.zero |>.addAt 4 120 |>.addAt 10 240 |>.addAt 16 (-960) |>.addAt 18 40 |>.addAt 21 576

def sigma6Target : Vec23 :=
  Vec23.zero
    |>.addAt 0 15 |>.addAt 1 120 |>.addAt 2 (-2160) |>.addAt 3 (-720)
    |>.addAt 5 3240 |>.addAt 6 2880 |>.addAt 7 160 |>.addAt 8 90
    |>.addAt 9 (-480) |>.addAt 11 4320 |>.addAt 12 4320 |>.addAt 13 1440
    |>.addAt 14 (-540) |>.addAt 15 3600 |>.addAt 17 (-21600) |>.addAt 19 (-9600)
    |>.addAt 20 540 |>.addAt 22 14400

private lemma checkDerTable_5 : checkDerTable 5 44 = true := by decide
private lemma checkSigmaAllValid_5 : checkSigmaAllValid 5 = true := by decide
private lemma cnts_5_eq : [countClsTR 5 0 (genDerList 5) 0, countClsTR 5 1 (genDerList 5) 0] = [24, 20] := by decide
private lemma sigmaAccBucket_5_eq : sigmaAccBucket 5 [24, -20] (genDerList 5) = sigma5Target := by decide

-- `k = 6` split into 5 buckets of size 53 (`v = 1..5`): each `by decide` stays well under `maxRecDepth = 512`!
private lemma checkDerBucket_6_1 : checkDerBucket 6 1 53 = true := by decide
private lemma checkDerBucket_6_2 : checkDerBucket 6 2 53 = true := by decide
private lemma checkDerBucket_6_3 : checkDerBucket 6 3 53 = true := by decide
private lemma checkDerBucket_6_4 : checkDerBucket 6 4 53 = true := by decide
private lemma checkDerBucket_6_5 : checkDerBucket 6 5 53 = true := by decide
private lemma checkSigmaBucket_6_1 : checkSigmaBucket 6 (genDerBucket 6 1) = true := by decide
private lemma checkSigmaBucket_6_2 : checkSigmaBucket 6 (genDerBucket 6 2) = true := by decide
private lemma checkSigmaBucket_6_3 : checkSigmaBucket 6 (genDerBucket 6 3) = true := by decide
private lemma checkSigmaBucket_6_4 : checkSigmaBucket 6 (genDerBucket 6 4) = true := by decide
private lemma checkSigmaBucket_6_5 : checkSigmaBucket 6 (genDerBucket 6 5) = true := by decide
private lemma cntsBucket_6_1 : (List.range 4).map (fun c => countClsTR 6 c (genDerBucket 6 1) 0) = [24, 18, 8, 3] := by decide
private lemma cntsBucket_6_2 : (List.range 4).map (fun c => countClsTR 6 c (genDerBucket 6 2) 0) = [24, 18, 8, 3] := by decide
private lemma cntsBucket_6_3 : (List.range 4).map (fun c => countClsTR 6 c (genDerBucket 6 3) 0) = [24, 18, 8, 3] := by decide
private lemma cntsBucket_6_4 : (List.range 4).map (fun c => countClsTR 6 c (genDerBucket 6 4) 0) = [24, 18, 8, 3] := by decide
private lemma cntsBucket_6_5 : (List.range 4).map (fun c => countClsTR 6 c (genDerBucket 6 5) 0) = [24, 18, 8, 3] := by decide
private def s6B1 : Vec23 := ⟨15,0,-300,-240,0,720,840,80,30,0,0,720,600,240,-240,720,0,-4320,0,-1920,180,0,2880⟩
private def s6B2 : Vec23 := ⟨0,30,-420,-180,0,720,840,80,15,-60,0,720,600,240,-120,720,0,-4320,0,-1920,180,0,2880⟩
private def s6B3 : Vec23 := ⟨0,30,-420,-100,0,720,520,0,15,-140,0,720,920,320,-120,720,0,-4320,0,-1920,180,0,2880⟩
private def s6B4 : Vec23 := ⟨0,30,-510,-100,0,540,340,0,15,-140,0,1080,1100,320,-30,720,0,-4320,0,-1920,0,0,2880⟩
private def s6B5 : Vec23 := ⟨0,30,-510,-100,0,540,340,0,15,-140,0,1080,1100,320,-30,720,0,-4320,0,-1920,0,0,2880⟩
private lemma sigmaAccBucket_6_1 : sigmaAccBucket 6 [-120, 90, 40, -15] (genDerBucket 6 1) = s6B1 := by decide
private lemma sigmaAccBucket_6_2 : sigmaAccBucket 6 [-120, 90, 40, -15] (genDerBucket 6 2) = s6B2 := by decide
private lemma sigmaAccBucket_6_3 : sigmaAccBucket 6 [-120, 90, 40, -15] (genDerBucket 6 3) = s6B3 := by decide
private lemma sigmaAccBucket_6_4 : sigmaAccBucket 6 [-120, 90, 40, -15] (genDerBucket 6 4) = s6B4 := by decide
private lemma sigmaAccBucket_6_5 : sigmaAccBucket 6 [-120, 90, 40, -15] (genDerBucket 6 5) = s6B5 := by decide
private lemma s6B_sum_eq : ((((s6B1.add s6B2).add s6B3).add s6B4).add s6B5) = sigma6Target := by decide

/-- Construct a `Perm (Fin k)` from any `p : List ℕ` satisfying `isPermL k p = true`. -/
def permOfList {k : ℕ} (p : List ℕ) (hp : isPermL k p = true) : Perm (Fin k) :=
  let g := invList k p
  have hall : ∀ i : Fin k, p.getD i.1 0 < k ∧ g.getD i.1 0 < k ∧
      g.getD (p.getD i.1 0) 0 = i.1 ∧ p.getD (g.getD i.1 0) 0 = i.1 := fun i => by
    unfold isPermL at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hi := List.all_eq_true.mp hp.2 i.1 (List.mem_range.mpr i.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2, hi.2⟩
  { toFun := fun i => ⟨p.getD i.1 0, (hall i).1⟩
    invFun := fun i => ⟨g.getD i.1 0, (hall i).2.1⟩
    left_inv := fun i => Fin.ext (hall i).2.2.1
    right_inv := fun i => Fin.ext (hall i).2.2.2 }

lemma isSortedStrict_nodup (L : List ℕ) (h : isSortedStrict L = true) : L.Nodup := by
  have hlt : ∀ (a : ℕ) (xs : List ℕ), isSortedStrict (a :: xs) = true → ∀ x ∈ xs, a < x := by
    intro a xs; induction xs generalizing a with
    | nil => intro _ _ hx; simp at hx
    | cons b bs ih =>
      intro hs x hx
      simp only [isSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs.1
      · exact lt_trans hs.1 (ih b hs.2 x hx')
  induction L with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    refine List.nodup_cons.mpr ⟨fun ha => lt_irrefl a (hlt a xs h a ha), ?_⟩
    cases xs with
    | nil => exact List.nodup_nil
    | cons b bs =>
      simp only [isSortedStrict, Bool.and_eq_true] at h
      exact ih h.2

/-- Exact `Perm.sign` of each standard representative in `repsL 5` and `repsL 6`. -/
private lemma rep_signs_5 :
    ∀ c : Fin 2, match (repsL 5)[c.1]? with
      | some (rep, s, _) => ∃ hp : isPermL 5 rep = true, (Perm.sign (permOfList rep hp) : ℤ) = s
      | none => False := by
  intro c; fin_cases c
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

private lemma rep_signs_6 :
    ∀ c : Fin 4, match (repsL 6)[c.1]? with
      | some (rep, s, _) => ∃ hp : isPermL 6 rep = true, (Perm.sign (permOfList rep hp) : ℤ) = s
      | none => False := by
  intro c; fin_cases c
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- Universal theorem turning any verified derangement list `L` into `(k! : ℝ) * sigma k Z = ...`. -/
private lemma factorial_mul_sigma_eq_general {n k : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1)
    (hk : k = 5 ∨ k = 6)
    (L : List (List ℕ)) (ws : List ℤ)
    (hder_card : numDerangements k = L.length)
    (hL_nodup : L.Nodup)
    (hL_ok : ∀ p ∈ L, isDerL k p = true ∧ isBlockMapL k p (analyzeDer k p).2.1 = true ∧
      match (repsL k)[(analyzeDer k p).1]? with
      | some (rep, _, _) => isConjL k rep p (analyzeDer k p).2.2 = true
      | none => False)
    (hval : ∀ c < (repsL k).length,
      match (repsL k)[c]? with
      | none => False
      | some (rep, _, b1) =>
        isBlockMapL k rep b1 = true ∧
        ∀ p ∈ L, (analyzeDer k p).1 < (repsL k).length ∧
          (match (overlapMat4 k b1 (analyzeDer k p).2.1).reduce4Fast 3 3 with
            | some (_, idx) => decide (idx < 23) | _ => false) = true)
    (hws : ∀ c < (repsL k).length,
      match (repsL k)[c]? with
      | none => False
      | some (_, s1, _) => ws.getD c 0 = ((L.filter fun p => (analyzeDer k p).1 == c).length : ℤ) * s1) :
    (k.factorial : ℝ) * sigma k Z = (sigmaAccBucket k ws L).eval Z := by
  have hZT : ZeroMargins Zᵀ := ⟨hZ.2, hZ.1⟩
  have hnormT : frobNormSq Zᵀ = 1 := by
    have : frobNormSq Zᵀ = frobNormSq Z := by unfold frobNormSq; rw [Finset.sum_comm]; rfl
    rw [this, hnorm]
  let Dk : Finset (Perm (Fin k)) := Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, π t ≠ t)
  have hsigZ : (k.factorial : ℝ) * sigma k Z =
      ∑ π₁ ∈ Dk, ∑ π₂ ∈ Dk, (Perm.sign π₁ : ℝ) * (Perm.sign π₂ : ℝ) * pairTerm Z π₁ π₂ := by
    simpa [Dk, pairTerm] using factorial_mul_sigma_eq_derangements (k := k) hZ
  have hsigZT : (k.factorial : ℝ) * sigma k Zᵀ =
      ∑ π₁ ∈ Dk, ∑ π₂ ∈ Dk, (Perm.sign π₁ : ℝ) * (Perm.sign π₂ : ℝ) * pairTerm Zᵀ π₁ π₂ := by
    simpa [Dk, pairTerm] using factorial_mul_sigma_eq_derangements (k := k) hZT
  have hsig_eqT : (k.factorial : ℝ) * sigma k Zᵀ = (k.factorial : ℝ) * sigma k Z := by
    rw [hsigZT, hsigZ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_congr rfl fun π₂ _ => ?_
    rw [pairTerm_transpose]; ring
  let reps := repsL k
  have hL_der : ∀ p ∈ L, isDerL k p = true := fun p hp => (hL_ok p hp).1
  have hL_perm : ∀ p ∈ L, isPermL k p = true := fun p hp => by
    have h := hL_der p hp; unfold isDerL at h; exact (Bool.and_eq_true _ _ |>.mp h).1
  have hL_bm : ∀ p ∈ L, isBlockMapL k p (analyzeDer k p).2.1 = true := fun p hp => (hL_ok p hp).2.1
  have hL_conj : ∀ p ∈ L, match reps[(analyzeDer k p).1]? with
      | some (rep, _, _) => isConjL k rep p (analyzeDer k p).2.2 = true
      | none => False := fun p hp => (hL_ok p hp).2.2
  let LP : List (Perm (Fin k)) := L.attach.map fun ⟨p, hp⟩ => permOfList p (hL_perm p hp)
  have hperm_inj : ∀ p₁ (hp₁ : p₁ ∈ L) p₂ (hp₂ : p₂ ∈ L),
      permOfList p₁ (hL_perm p₁ hp₁) = permOfList p₂ (hL_perm p₂ hp₂) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hlen1 : p₁.length = k := by
      have h := hL_perm p₁ hp₁; unfold isPermL at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    have hlen2 : p₂.length = k := by
      have h := hL_perm p₂ hp₂; unfold isPermL at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    refine List.ext_getElem (hlen1.trans hlen2.symm) fun i hi1 hi2 => ?_
    have hi : i < k := hlen1 ▸ hi1
    have h1 := congrArg (fun π : Perm (Fin k) => (π ⟨i, hi⟩).1) hEq
    dsimp [permOfList] at h1
    simpa [List.getD_eq_getElem?_getD, hi1, hi2] using h1
  have hLP_nodup : LP.Nodup := by
    have hnd_att : L.attach.Nodup := List.Nodup.of_map Subtype.val (by simpa using hL_nodup)
    rw [List.nodup_map_iff_inj_on hnd_att]
    intro ⟨p₁, hp₁⟩ _ ⟨p₂, hp₂⟩ _ hEq
    exact Subtype.ext (hperm_inj p₁ hp₁ p₂ hp₂ hEq)
  have hLP_sub : LP.toFinset ⊆ Dk := by
    intro π hπ
    rcases List.mem_map.mp (List.mem_toFinset.mp hπ) with ⟨⟨p, hp⟩, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
    have hd := hL_der p hp
    unfold isDerL at hd
    have h2 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hd).2 t.1 (List.mem_range.mpr t.2)
    have hval' := congrArg Fin.val ht
    dsimp [permOfList] at hval'
    simp only [bne_iff_ne] at h2
    exact h2 hval'
  have hDk_card : Dk.card = numDerangements k := by
    have h1 := card_derangements_eq_numDerangements (Fin k)
    rw [Fintype.card_fin] at h1
    rw [← h1, ← Finset.card_univ]
    refine Finset.card_bij (fun π hπ => ⟨π, (Finset.mem_filter.mp hπ).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨π, hπ⟩ _ => ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩, rfl⟩)
  have hDk_eq : Dk = LP.toFinset := by
    symm
    refine Finset.eq_of_subset_of_card_le hLP_sub ?_
    rw [List.toFinset_card_of_nodup hLP_nodup, List.length_map, List.length_attach, hDk_card, hder_card]
  have hsum_Dk : ∀ f : Perm (Fin k) → ℝ,
      ∑ π ∈ Dk, f π = (L.attach.map fun ⟨p, hp⟩ => f (permOfList p (hL_perm p hp))).sum := fun f => by
    rw [hDk_eq, List.sum_toFinset _ hLP_nodup, List.map_map]; rfl
  have hrep_info : ∀ c : ℕ, c < reps.length →
      ∃ (rep : List ℕ) (s : ℤ) (b1 : List ℕ) (hrep : isPermL k rep = true),
        reps[c]? = some (rep, s, b1) ∧
        (Perm.sign (permOfList rep hrep) : ℤ) = s ∧
        isBlockMapL k rep b1 = true := by
    intro c hc
    have hv := hval c hc
    rcases hk with rfl | rfl
    · have hc2 : c < 2 := by simpa [reps, repsL] using hc
      have hs := rep_signs_5 ⟨c, hc2⟩
      cases hget : (repsL 5)[c]? with
      | none => rw [hget] at hs; exact False.elim hs
      | some x =>
        rcases x with ⟨rep, s, b1⟩
        rw [hget] at hs hv
        rcases hs with ⟨hrep, hsign⟩
        exact ⟨rep, s, b1, hrep, rfl, hsign, hv.1⟩
    · have hc4 : c < 4 := by simpa [reps, repsL] using hc
      have hs := rep_signs_6 ⟨c, hc4⟩
      cases hget : (repsL 6)[c]? with
      | none => rw [hget] at hs; exact False.elim hs
      | some x =>
        rcases x with ⟨rep, s, b1⟩
        rw [hget] at hs hv
        rcases hs with ⟨hrep, hsign⟩
        exact ⟨rep, s, b1, hrep, rfl, hsign, hv.1⟩
  have hp_conj_sign : ∀ (p : List ℕ) (hp : p ∈ L),
      let c := (analyzeDer k p).1
      c < reps.length ∧
      match reps[c]? with
      | some (rep, s, _) =>
        ∃ (hrep : isPermL k rep = true) (τ : Perm (Fin k)),
          τ * permOfList rep hrep * τ⁻¹ = permOfList p (hL_perm p hp) ∧
          (Perm.sign (permOfList p (hL_perm p hp)) : ℤ) = s
      | none => False := by
    intro p hp
    have hc_opt := hL_conj p hp
    cases hget : reps[(analyzeDer k p).1]? with
    | none => rw [hget] at hc_opt; exact False.elim hc_opt
    | some x =>
      have hc_lt : (analyzeDer k p).1 < reps.length := by
        by_contra hge; push Not at hge; rw [List.getElem?_eq_none hge] at hget; simp at hget
      refine ⟨hc_lt, ?_⟩
      rcases hrep_info (analyzeDer k p).1 hc_lt with ⟨rep, s, b1, hrep, hget', hsign, _⟩
      rw [hget] at hget'
      cases Option.some.inj hget'
      rw [hget] at hc_opt ⊢
      unfold isConjL at hc_opt
      simp only [Bool.and_eq_true] at hc_opt
      let τ := permOfList (analyzeDer k p).2.2 hc_opt.1
      have hconj : τ * permOfList rep hrep * τ⁻¹ = permOfList p (hL_perm p hp) := by
        rw [mul_inv_eq_iff_eq_mul]
        ext i
        have hi := List.all_eq_true.mp hc_opt.2 i.1 (List.mem_range.mpr i.2)
        simpa [τ, permOfList, Perm.mul_apply] using hi
      have hsp : (Perm.sign (permOfList p (hL_perm p hp)) : ℤ) = s := by
        rw [← hconj]; simp [map_mul, mul_comm, mul_left_comm, hsign]
      exact ⟨hrep, τ, hconj, hsp⟩
  -- Collapse the outer sum over `π₁ ∈ Dk` by conjugacy class `c ∈ range reps.length`!
  let innerSum (W : Matrix (Fin n) (Fin n) ℝ) (π₁ : Perm (Fin k)) : ℝ :=
    ∑ π₂ ∈ Dk, (Perm.sign π₂ : ℝ) * pairTerm W π₁ π₂
  have houter : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      (∑ π₁ ∈ Dk, (Perm.sign π₁ : ℝ) * innerSum W π₁) =
      ((List.range reps.length).map fun c =>
        match reps[c]? with
        | none => (0 : ℝ)
        | some (rep, s1, _) =>
          let cnt := (L.filter fun p => (analyzeDer k p).1 == c).length
          if hrep : isPermL k rep = true then
            ((cnt : ℤ) * s1 : ℝ) * innerSum W (permOfList rep hrep)
          else 0).sum := by
    intro W
    rw [hsum_Dk]
    -- Partition `L.attach` by `c = (analyzeDer k p).1 ∈ range reps.length`!
    have hsplit : ∀ (M : List {p // p ∈ L}),
        (M.map fun ⟨p, hp⟩ => (Perm.sign (permOfList p (hL_perm p hp)) : ℝ) * innerSum W (permOfList p (hL_perm p hp))).sum =
        ((List.range reps.length).map fun c =>
          match reps[c]? with
          | none => (0 : ℝ)
          | some (rep, s1, _) =>
            let cnt := (M.filter fun ⟨p, _⟩ => (analyzeDer k p).1 == c).length
            if hrep : isPermL k rep = true then
              ((cnt : ℤ) * s1 : ℝ) * innerSum W (permOfList rep hrep)
            else 0).sum := by
      intro M
      induction M with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
        symm
        exact List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
          cases reps[c]? with
          | none => rfl
          | some y => dsimp only; split_ifs <;> simp
      | cons x xs ih =>
        rcases x with ⟨p, hp⟩
        simp only [List.map_cons, List.sum_cons, ih]
        rcases hp_conj_sign p hp with ⟨hc_lt, hcs⟩
        rcases hrep_info (analyzeDer k p).1 hc_lt with ⟨rep, s1, b1, hrep, hget, hsign, _⟩
        rw [hget] at hcs
        rcases hcs with ⟨hrep', τ, hconj, hsp⟩
        have hterm : (Perm.sign (permOfList p (hL_perm p hp)) : ℝ) * innerSum W (permOfList p (hL_perm p hp)) =
            (s1 : ℝ) * innerSum W (permOfList rep hrep) := by
          have h1 : (Perm.sign (permOfList p (hL_perm p hp)) : ℝ) = (s1 : ℝ) := by exact_mod_cast hsp
          have h2 : innerSum W (permOfList p (hL_perm p hp)) = innerSum W (permOfList rep hrep) :=
            sum_pairTerm_conj W τ (permOfList rep hrep) (permOfList p (hL_perm p hp)) hconj
          rw [h1, h2]
        rw [hterm]
        -- Show adding `(p, hp)` increments ONLY bucket `c = (analyzeDer k p).1`!
        have hlist_add : ∀ (N : ℕ) (f g : ℕ → ℝ) (c₀ : ℕ) (hc₀ : c₀ < N) (δ : ℝ),
            (∀ c < N, f c = g c + if c = c₀ then δ else 0) →
            ((List.range N).map f).sum = δ + ((List.range N).map g).sum := by
          intro N f g c₀ hc₀ δ hfg
          have h1 : ∀ c ∈ List.range N, f c = g c + if c = c₀ then δ else 0 := fun c hc => hfg c (List.mem_range.mp hc)
          have hsum_add : ∀ (A : List ℕ) (u v : ℕ → ℝ), (A.map fun x => u x + v x).sum = (A.map u).sum + (A.map v).sum := by
            intro A u v; induction A with | nil => simp | cons a as iha => simp [iha]; ring
          rw [List.map_congr_left h1, hsum_add]
          have hδ : ((List.range N).map fun c => if c = c₀ then δ else 0).sum = δ := by
            have : ∀ (m : ℕ), ((List.range m).map fun c => if c = c₀ then δ else 0).sum = if c₀ < m then δ else 0 := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                rw [List.range_succ, List.map_append, List.sum_append, ihm, List.map_singleton, List.sum_singleton]
                split_ifs <;> try omega
                · ring
                · ring
                · ring
            rw [this N, if_pos hc₀]
          rw [hδ, add_comm]
        symm
        refine hlist_add reps.length _ _ (analyzeDer k p).1 hc_lt ((s1 : ℝ) * innerSum W (permOfList rep hrep)) fun c hc => ?_
        by_cases hceq : c = (analyzeDer k p).1
        · subst hceq
          rw [hget, if_pos rfl]
          dsimp only
          rw [dif_pos hrep, dif_pos hrep]
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
          push_cast; ring
        · rw [if_neg hceq, add_zero]
          have hbeq : ((analyzeDer k p).1 == c) = false := beq_false_of_ne (Ne.symm hceq)
          simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
    have hfilt_len : ∀ c : ℕ, (L.attach.filter fun x => (analyzeDer k x.1).1 == c).length =
        (L.filter fun p => (analyzeDer k p).1 == c).length := fun c => by
      have hmp : (L.attach.filter fun x => (analyzeDer k x.1).1 == c).map Subtype.val =
          L.filter fun p => (analyzeDer k p).1 == c := by
        have hfun : (fun x : {p // p ∈ L} => (analyzeDer k x.1).1 == c) =
            (fun p => (analyzeDer k p).1 == c) ∘ Subtype.val := rfl
        rw [hfun, ← List.filter_map]; simp
      rw [← List.length_map (f := Subtype.val), hmp]
    simpa [hfilt_len] using hsplit L.attach
  -- Average `(k! * sigma k Z + k! * sigma k Zᵀ) / 2` and match `sigmaAccL k`!
  have havg : (k.factorial : ℝ) * sigma k Z =
      ((∑ π₁ ∈ Dk, (Perm.sign π₁ : ℝ) * innerSum Z π₁) +
       (∑ π₁ ∈ Dk, (Perm.sign π₁ : ℝ) * innerSum Zᵀ π₁)) / 2 := by
    have h1 : ∑ π₁ ∈ Dk, (Perm.sign π₁ : ℝ) * innerSum Z π₁ = (k.factorial : ℝ) * sigma k Z := by
      rw [hsigZ]; refine Finset.sum_congr rfl fun π₁ _ => ?_
      dsimp [innerSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π₂ _ => by ring
    have h2 : ∑ π₁ ∈ Dk, (Perm.sign π₁ : ℝ) * innerSum Zᵀ π₁ = (k.factorial : ℝ) * sigma k Z := by
      rw [← hsig_eqT, hsigZT]; refine Finset.sum_congr rfl fun π₁ _ => ?_
      dsimp [innerSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π₂ _ => by ring
    rw [h1, h2]; ring
  -- Helper: bound on `overlapMat4` when `b1, b2` have entries `< 3`!
  have hoverlap_bound : ∀ (b1 b2 : List ℕ),
      (∀ t < k, b1.getD t 0 < 3) → (∀ t < k, b2.getD t 0 < 3) →
      ∀ i j : Fin 4, (3 ≤ i.1 ∨ 3 ≤ j.1) → (overlapMat4 k b1 b2).get i j = 0 := by
    intro b1 b2 hb1 hb2 i j hij
    have hfold : ∀ (R : List ℕ) (M : Mat4), (∀ t ∈ R, t < k) → M.get i j = 0 →
        (R.foldl (fun A t => A.inc (b1.getD t 0) (b2.getD t 0)) M).get i j = 0 := by
      intro R; induction R with
      | nil => intro M _ hM; exact hM
      | cons t ts ih =>
        intro M hR hM
        simp only [List.foldl_cons]
        refine ih _ (fun x hx => hR x (List.mem_cons_of_mem _ hx)) ?_
        rw [Mat4.get_inc, hM, zero_add]
        have ht : t < k := hR t (List.mem_cons_self ..)
        have h1 := hb1 t ht; have h2 := hb2 t ht
        rw [if_neg (by omega)]
    unfold overlapMat4
    refine hfold (List.range k) Mat4.zero (fun t ht => List.mem_range.mp ht) ?_
    fin_cases i <;> fin_cases j <;> rfl
  have hbm_lt3 : ∀ (p b : List ℕ), isBlockMapL k p b = true → ∀ t < k, b.getD t 0 < 3 := by
    intro p b hbm t ht
    unfold isBlockMapL at hbm; simp only [Bool.and_eq_true] at hbm
    have h1 := List.all_eq_true.mp hbm.1.2 t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
  -- Evaluate `sigmaAccL k` by tracking `Vec23.eval Z` directly over `L` (using `foldlVec23` + `countClsTR`)!
  have hfold_inner : ∀ (B : List (List ℕ)) (w1 : ℤ) (b1 : List ℕ)
      (hb1 : ∀ t < k, b1.getD t 0 < 3)
      (hB : ∀ p ∈ B, (analyzeDer k p).1 < reps.length ∧ (∀ t < k, (analyzeDer k p).2.1.getD t 0 < 3) ∧
        (match (overlapMat4 k b1 (analyzeDer k p).2.1).reduce4Fast 3 3 with | some (_, idx) => decide (idx < 23) | _ => false) = true)
      (init : Vec23),
      (foldlVec23 (fun acc2 p =>
        let (c2, b2, _) := analyzeDer k p
        match reps[c2]? with
        | none => acc2
        | some (_, s2, _) =>
          match (overlapMat4 k b1 b2).reduce4Fast 3 3 with
          | some (_, idx) => if idx < 23 then acc2.addAt idx (w1 * s2) else acc2
          | _ => acc2) init B).eval Z =
      init.eval Z + (w1 : ℝ) * (B.map fun p =>
        let (c2, b2, _) := analyzeDer k p
        match reps[c2]? with
        | none => (0 : ℝ)
        | some (_, s2, _) =>
          (s2 : ℝ) * avgActive Z (fun (i j : Fin 3) => (overlapMat4 k b1 b2).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)).sum := by
    intro B w1 b1 hb1
    induction B with
    | nil => intro _ init; simp [foldlVec23]
    | cons p ps ih =>
      intro hB init
      have he := hB p (List.mem_cons_self ..)
      have hes : ∀ x ∈ ps, _ := fun x hx => hB x (List.mem_cons_of_mem _ hx)
      rcases hrep_info (analyzeDer k p).1 he.1 with ⟨rep2, s2, b2', _, hget2, _, _⟩
      simp only [foldlVec23, seqVec23_eq, List.map_cons, List.sum_cons, hget2]
      have hred_ok := he.2.2
      cases hred : (overlapMat4 k b1 (analyzeDer k p).2.1).reduce4Fast 3 3 with
      | none => rw [hred] at hred_ok; simp at hred_ok
      | some q =>
        rcases q with ⟨niso, idx⟩
        rw [hred] at hred_ok
        dsimp only at hred_ok ⊢
        have hidx : idx < 23 := of_decide_eq_true hred_ok
        rw [if_pos hidx, ih hes, Vec23.eval_addAt Z init hidx (w1 * s2)]
        have hsnd := Mat4.reduce4_sound hZ hnorm (by omega) (by omega) (overlapMat4 k b1 (analyzeDer k p).2.1)
          (hoverlap_bound b1 (analyzeDer k p).2.1 hb1 he.2.1)
        rw [← Mat4.reduce4Fast_eq, hred] at hsnd
        have havg_eq := (hsnd hidx).1
        rw [havg_eq]; push_cast; ring
  -- Track outer fold over `List.range reps.length`:
  have hfold_outer : ∀ (Cs : List ℕ) (hCs : ∀ c ∈ Cs, c < reps.length) (init : Vec23),
      (Cs.foldl (fun acc c =>
        match reps[c]? with
        | none => acc
        | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) L)) init).eval Z =
      init.eval Z + (Cs.map fun c =>
        match reps[c]? with
        | none => (0 : ℝ)
        | some (rep, s1, b1) =>
          let cnt := (L.filter fun p => (analyzeDer k p).1 == c).length
          if hrep : isPermL k rep = true then
            ((cnt : ℤ) * s1 : ℝ) * ((innerSum Z (permOfList rep hrep) + innerSum Zᵀ (permOfList rep hrep)) / 2)
          else 0).sum := by
    intro Cs
    induction Cs with
    | nil => intro _ init; simp
    | cons c cs ih =>
      intro hCs init
      have hc : c < reps.length := hCs c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x < reps.length := fun x hx => hCs x (List.mem_cons_of_mem _ hx)
      rcases hrep_info c hc with ⟨rep, s1, b1, hrep, hget, _, hbm1⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, hget, dif_pos hrep]
      rw [ih hcs, Vec23.eval_add]
      have hval_c := hval c hc
      rw [hget] at hval_c
      have hws_c := hws c hc
      rw [hget] at hws_c
      have hB_ok : ∀ p ∈ L, (analyzeDer k p).1 < reps.length ∧ (∀ t < k, (analyzeDer k p).2.1.getD t 0 < 3) ∧
          (match (overlapMat4 k b1 (analyzeDer k p).2.1).reduce4Fast 3 3 with | some (_, idx) => decide (idx < 23) | _ => false) = true := by
        intro p hp
        have hall2 := hval_c.2 p hp
        exact ⟨hall2.1, hbm_lt3 p (analyzeDer k p).2.1 (hL_bm p hp), hall2.2⟩
      have hone := hfold_inner L (ws.getD c 0) b1 (hbm_lt3 rep b1 hbm1) hB_ok Vec23.zero
      rw [Vec23.eval_zero, zero_add] at hone
      change Vec23.eval Z init + Vec23.eval Z (sigmaAccOneC k b1 (ws.getD c 0) L) + _ = _
      have hone' : (sigmaAccOneC k b1 (ws.getD c 0) L).eval Z = _ := hone
      rw [hone', hws_c]
      have hinner_eq : (innerSum Z (permOfList rep hrep) + innerSum Zᵀ (permOfList rep hrep)) / 2 =
          (L.map fun p =>
            let (c2, b2, _) := analyzeDer k p
            match reps[c2]? with
            | none => (0 : ℝ)
            | some (_, s2, _) =>
              (s2 : ℝ) * avgActive Z (fun (i j : Fin 3) => (overlapMat4 k b1 b2).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)).sum := by
        dsimp [innerSum]
        rw [hsum_Dk, hsum_Dk]
        have hadd_div : ∀ (A : List {p // p ∈ L}) (f g : {p // p ∈ L} → ℝ),
            ((A.map f).sum + (A.map g).sum) / 2 = (A.map fun x => (f x + g x) / 2).sum := by
          intro A f g; induction A with
          | nil => simp
          | cons a as iha => simp only [List.map_cons, List.sum_cons]; linarith
        rw [hadd_div]
        have hLatt : L = L.attach.map Subtype.val := by simp
        conv_rhs => rw [hLatt, List.map_map]
        congr 1
        refine List.map_congr_left fun ⟨p, hp⟩ _ => ?_
        rcases hp_conj_sign p hp with ⟨hc2_lt, hcs2⟩
        rcases hrep_info (analyzeDer k p).1 hc2_lt with ⟨rep2, s2, b2', hrep2, hget2, _, _⟩
        rw [hget2] at hcs2
        rcases hcs2 with ⟨_, _, _, hsp2⟩
        dsimp only [Function.comp_apply]
        rw [hget2]
        have hs2R : (Perm.sign (permOfList p (hL_perm p hp)) : ℝ) = (s2 : ℝ) := by exact_mod_cast hsp2
        have hpZ := pairTerm_eq_evalActive_overlap Z (permOfList rep hrep) (permOfList p (hL_perm p hp))
          rep p b1 (analyzeDer k p).2.1 (fun _ => rfl) (fun _ => rfl) hbm1 (hL_bm p hp)
        have hpZT := pairTerm_eq_evalActive_overlap Zᵀ (permOfList rep hrep) (permOfList p (hL_perm p hp))
          rep p b1 (analyzeDer k p).2.1 (fun _ => rfl) (fun _ => rfl) hbm1 (hL_bm p hp)
        rw [hs2R, hpZ, hpZT]; unfold avgActive; ring
      rw [hinner_eq]; push_cast; ring
  have houter_eval := hfold_outer (List.range reps.length) (fun c hc => List.mem_range.mp hc) Vec23.zero
  rw [Vec23.eval_zero, zero_add] at houter_eval
  have hsum_avg : ∀ (A : List ℕ) (f g : ℕ → ℝ),
      ((A.map f).sum + (A.map g).sum) / 2 = (A.map fun c => (f c + g c) / 2).sum := by
    intro A f g; induction A with
    | nil => simp
    | cons a as iha => simp only [List.map_cons, List.sum_cons]; linarith
  have hsig_def : sigmaAccBucket k ws L =
      (List.range reps.length).foldl (fun acc c =>
        match reps[c]? with
        | none => acc
        | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) L)) Vec23.zero := rfl
  rw [havg, houter Z, houter Zᵀ, hsum_avg, hsig_def, houter_eval]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rcases hrep_info c (List.mem_range.mp hc) with ⟨rep, s1, b1, hrep, hget, _, _⟩
  rw [hget]; dsimp only; simp only [dif_pos hrep]; ring

private lemma sigmaAccBucket_append {n : ℕ} (k : ℕ) (ws : List ℤ) (A B : List (List ℕ)) :
    ∀ Z : Matrix (Fin n) (Fin n) ℝ,
      (sigmaAccBucket k ws (A ++ B)).eval Z = (sigmaAccBucket k ws A).eval Z + (sigmaAccBucket k ws B).eval Z := by
  intro Z
  -- `foldlVec23` over `A ++ B` equals `add` on `Vec23.eval`!
  have hadd_step : ∀ (f : Vec23 → List ℕ → Vec23)
      (hlin : ∀ (v : Vec23) (p : List ℕ), (f v p).eval Z = v.eval Z + (f Vec23.zero p).eval Z)
      (init : Vec23) (M : List (List ℕ)),
      (foldlVec23 f init M).eval Z = init.eval Z + (foldlVec23 f Vec23.zero M).eval Z := by
    intro f hlin init M
    induction M generalizing init with
    | nil => simp [foldlVec23, Vec23.eval_zero]
    | cons p ps ih =>
      simp only [foldlVec23, seqVec23_eq]
      rw [ih (f init p), ih (f Vec23.zero p), hlin init p]; ring
  have hone_app : ∀ (b1 : List ℕ) (w1 : ℤ),
      (sigmaAccOneC k b1 w1 (A ++ B)).eval Z = (sigmaAccOneC k b1 w1 A).eval Z + (sigmaAccOneC k b1 w1 B).eval Z := by
    intro b1 w1
    unfold sigmaAccOneC
    rw [foldlVec23_eq_foldl, List.foldl_append, ← foldlVec23_eq_foldl, ← foldlVec23_eq_foldl]
    refine hadd_step _ (fun v p => ?_) _ B
    dsimp only
    cases (repsL k)[(analyzeDer k p).1]? with
    | none => simp [Vec23.eval_zero]
    | some y =>
      rcases y with ⟨_, s2, _⟩
      cases (overlapMat4 k b1 (analyzeDer k p).2.1).reduce4Fast 3 3 with
      | none => simp [Vec23.eval_zero]
      | some q =>
        rcases q with ⟨_, idx⟩
        dsimp only
        by_cases hidx : idx < 23
        · rw [if_pos hidx, if_pos hidx, Vec23.eval_addAt Z v hidx, Vec23.eval_addAt Z Vec23.zero hidx, Vec23.eval_zero]; ring
        · rw [if_neg hidx, if_neg hidx, Vec23.eval_zero]; ring
  have hfold_add : ∀ (Cs : List ℕ) (i1 i2 : Vec23),
      (Cs.foldl (fun acc c => match (repsL k)[c]? with | none => acc | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) (A ++ B))) (i1.add i2)).eval Z =
      (Cs.foldl (fun acc c => match (repsL k)[c]? with | none => acc | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) A)) i1).eval Z +
      (Cs.foldl (fun acc c => match (repsL k)[c]? with | none => acc | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) B)) i2).eval Z := by
    intro Cs; induction Cs with
    | nil => intro i1 i2; simp [Vec23.eval_add]
    | cons c cs ih =>
      intro i1 i2
      simp only [List.foldl_cons]
      cases (repsL k)[c]? with
      | none => exact ih i1 i2
      | some y =>
        rcases y with ⟨_, _, b1⟩
        dsimp only
        have hstep : ∀ (I : Vec23),
            (cs.foldl (fun acc c => match (repsL k)[c]? with | none => acc | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) (A ++ B))) I).eval Z =
            I.eval Z + (cs.foldl (fun acc c => match (repsL k)[c]? with | none => acc | some (_, _, b1) => acc.add (sigmaAccOneC k b1 (ws.getD c 0) (A ++ B))) Vec23.zero).eval Z := by
          clear i1 i2 ih
          induction cs with
          | nil => intro I; simp [Vec23.eval_zero]
          | cons d ds ihd =>
            intro I; simp only [List.foldl_cons]
            cases (repsL k)[d]? with
            | none => exact ihd I
            | some z =>
              rcases z with ⟨_, _, b1'⟩
              dsimp only
              rw [ihd (I.add _), ihd (Vec23.zero.add _), Vec23.eval_add, Vec23.eval_add, Vec23.eval_zero]; ring
        have hstepA := ih (i1.add (sigmaAccOneC k b1 (ws.getD c 0) A)) (i2.add (sigmaAccOneC k b1 (ws.getD c 0) B))
        rw [hstep] at hstepA ⊢
        simp only [Vec23.eval_add] at hstepA ⊢
        rw [hone_app]
        linarith
  unfold sigmaAccBucket
  exact hfold_add (List.range (repsL k).length) Vec23.zero Vec23.zero

lemma sigma_five_canon {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    120 * sigma 5 Z = sigma5Target.eval Z := by
  have htab := checkDerTable_5
  unfold checkDerTable at htab
  simp only [Bool.and_eq_true, beq_iff_eq, listLenTR_eq, add_zero, isSortedCodes_eq] at htab
  rcases htab with ⟨⟨hlen5, hsort5⟩, hLall5⟩
  have hd5 : numDerangements 5 = (genDerList 5).length := by rw [hlen5, ← derFast_eq]; decide
  have hnodup5 : (genDerList 5).Nodup := List.Nodup.of_map (permCodeL 5) (isSortedStrict_nodup _ hsort5)
  have hok5 : ∀ p ∈ genDerList 5, isDerL 5 p = true ∧ isBlockMapL 5 p (analyzeDer 5 p).2.1 = true ∧
      match (repsL 5)[(analyzeDer 5 p).1]? with
      | some (rep, _, _) => isConjL 5 rep p (analyzeDer 5 p).2.2 = true | none => False := fun p hp => by
    have h := List.all_eq_true.mp hLall5 p hp
    simp only [Bool.and_eq_true] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    cases hg : (repsL 5)[(analyzeDer 5 p).1]? with
    | none => have h2 := h.2; rw [hg] at h2; simp at h2
    | some x => have h2 := h.2; rw [hg] at h2; exact h2
  have hval5 : ∀ c < (repsL 5).length, match (repsL 5)[c]? with
      | none => False
      | some (rep, _, b1) => isBlockMapL 5 rep b1 = true ∧
        ∀ p ∈ genDerList 5, (analyzeDer 5 p).1 < (repsL 5).length ∧
          (match (overlapMat4 5 b1 (analyzeDer 5 p).2.1).reduce4Fast 3 3 with
            | some (_, idx) => decide (idx < 23) | _ => false) = true := fun c hc => by
    have hv := List.all_eq_true.mp checkSigmaAllValid_5 c (List.mem_range.mpr hc)
    cases hg : (repsL 5)[c]? with
    | none => rw [hg] at hv; simp at hv
    | some x =>
      rcases x with ⟨rep, s1, b1⟩
      rw [hg] at hv
      have hvp := Bool.and_eq_true _ _ |>.mp hv
      refine ⟨hvp.1, fun p hp => ?_⟩
      have hpv := List.all_eq_true.mp hvp.2 p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpv
      exact hpv
  have hws5 : ∀ c < (repsL 5).length, match (repsL 5)[c]? with
      | none => False
      | some (_, s1, _) => ([24, -20] : List ℤ).getD c 0 = (((genDerList 5).filter fun p => (analyzeDer 5 p).1 == c).length : ℤ) * s1 := by
    intro c hc
    have hc2 : c < 2 := by simpa [repsL] using hc
    have h0 : countClsTR 5 0 (genDerList 5) 0 = 24 := by simpa using congrArg (fun l => l.getD 0 0) cnts_5_eq
    have h1 : countClsTR 5 1 (genDerList 5) 0 = 20 := by simpa using congrArg (fun l => l.getD 1 0) cnts_5_eq
    rw [countClsTR_eq, add_zero] at h0 h1
    interval_cases c
    · simp [repsL, h0]
    · simp [repsL, h1]
  have hmain := factorial_mul_sigma_eq_general hZ hnorm (Or.inl rfl) (genDerList 5) [24, -20]
    hd5 hnodup5 hok5 hval5 hws5
  rw [sigmaAccBucket_5_eq] at hmain
  simpa [Nat.factorial] using hmain

lemma sigma_six_canon {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    720 * sigma 6 Z = sigma6Target.eval Z := by
  let B1 := genDerBucket 6 1
  let B2 := genDerBucket 6 2
  let B3 := genDerBucket 6 3
  let B4 := genDerBucket 6 4
  let B5 := genDerBucket 6 5
  let L := B1 ++ B2 ++ B3 ++ B4 ++ B5
  have hextract : ∀ (v : ℕ), checkDerBucket 6 v 53 = true →
      (genDerBucket 6 v).length = 53 ∧ (genDerBucket 6 v).Nodup ∧
      ∀ p ∈ genDerBucket 6 v, p.getD 0 0 = v ∧ isDerL 6 p = true ∧ isBlockMapL 6 p (analyzeDer 6 p).2.1 = true ∧
        match (repsL 6)[(analyzeDer 6 p).1]? with
        | some (rep, _, _) => isConjL 6 rep p (analyzeDer 6 p).2.2 = true | none => False := by
    intro v h
    unfold checkDerBucket at h
    simp only [Bool.and_eq_true, beq_iff_eq, listLenTR_eq, add_zero, isSortedCodes_eq] at h
    rcases h with ⟨⟨hlen, hsort⟩, hall⟩
    refine ⟨hlen, List.Nodup.of_map (permCodeL 6) (isSortedStrict_nodup _ hsort), fun p hp => ?_⟩
    have hp' := List.all_eq_true.mp hall p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp'
    refine ⟨hp'.1, hp'.2.1.1, hp'.2.1.2, ?_⟩
    cases hg : (repsL 6)[(analyzeDer 6 p).1]? with
    | none => have h2 := hp'.2.2; rw [hg] at h2; simp at h2
    | some x => have h2 := hp'.2.2; rw [hg] at h2; exact h2
  have hb1 := hextract 1 checkDerBucket_6_1
  have hb2 := hextract 2 checkDerBucket_6_2
  have hb3 := hextract 3 checkDerBucket_6_3
  have hb4 := hextract 4 checkDerBucket_6_4
  have hb5 := hextract 5 checkDerBucket_6_5
  have hlen6 : L.length = 265 := by
    dsimp [L, B1, B2, B3, B4, B5]; simp [hb1.1, hb2.1, hb3.1, hb4.1, hb5.1]
  have hd6 : numDerangements 6 = L.length := by rw [hlen6, ← derFast_eq]; decide
  have hdisj : ∀ (v₁ v₂ : ℕ), v₁ ≠ v₂ →
      (∀ p ∈ genDerBucket 6 v₁, p.getD 0 0 = v₁) → (∀ p ∈ genDerBucket 6 v₂, p.getD 0 0 = v₂) →
      ∀ a ∈ genDerBucket 6 v₁, ∀ b ∈ genDerBucket 6 v₂, a ≠ b := fun v₁ v₂ hne h1 h2 a ha b hb hab =>
    hne ((h1 a ha).symm.trans (hab ▸ h2 b hb))
  have hnodup6 : L.Nodup := by
    dsimp [L, B1, B2, B3, B4, B5]
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨hb1.2.1, hb2.2.1, hdisj 1 2 (by omega) (fun p hp => (hb1.2.2 p hp).1) (fun p hp => (hb2.2.2 p hp).1)⟩,
      hb3.2.1, fun p hp q hq => by
        simp only [List.mem_append] at hp; rcases hp with hp | hp
        · exact hdisj 1 3 (by omega) (fun r hr => (hb1.2.2 r hr).1) (fun r hr => (hb3.2.2 r hr).1) p hp q hq
        · exact hdisj 2 3 (by omega) (fun r hr => (hb2.2.2 r hr).1) (fun r hr => (hb3.2.2 r hr).1) p hp q hq⟩,
      hb4.2.1, fun p hp q hq => by
        simp only [List.mem_append] at hp; rcases hp with (hp | hp) | hp
        · exact hdisj 1 4 (by omega) (fun r hr => (hb1.2.2 r hr).1) (fun r hr => (hb4.2.2 r hr).1) p hp q hq
        · exact hdisj 2 4 (by omega) (fun r hr => (hb2.2.2 r hr).1) (fun r hr => (hb4.2.2 r hr).1) p hp q hq
        · exact hdisj 3 4 (by omega) (fun r hr => (hb3.2.2 r hr).1) (fun r hr => (hb4.2.2 r hr).1) p hp q hq⟩,
      hb5.2.1, fun p hp q hq => by
        simp only [List.mem_append] at hp; rcases hp with ((hp | hp) | hp) | hp
        · exact hdisj 1 5 (by omega) (fun r hr => (hb1.2.2 r hr).1) (fun r hr => (hb5.2.2 r hr).1) p hp q hq
        · exact hdisj 2 5 (by omega) (fun r hr => (hb2.2.2 r hr).1) (fun r hr => (hb5.2.2 r hr).1) p hp q hq
        · exact hdisj 3 5 (by omega) (fun r hr => (hb3.2.2 r hr).1) (fun r hr => (hb5.2.2 r hr).1) p hp q hq
        · exact hdisj 4 5 (by omega) (fun r hr => (hb4.2.2 r hr).1) (fun r hr => (hb5.2.2 r hr).1) p hp q hq⟩
  have hok6 : ∀ p ∈ L, isDerL 6 p = true ∧ isBlockMapL 6 p (analyzeDer 6 p).2.1 = true ∧
      match (repsL 6)[(analyzeDer 6 p).1]? with
      | some (rep, _, _) => isConjL 6 rep p (analyzeDer 6 p).2.2 = true | none => False := by
    intro p hp
    dsimp [L, B1, B2, B3, B4, B5] at hp
    simp only [List.mem_append] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · exact (hb1.2.2 p hp).2
    · exact (hb2.2.2 p hp).2
    · exact (hb3.2.2 p hp).2
    · exact (hb4.2.2 p hp).2
    · exact (hb5.2.2 p hp).2
  have hval_b : ∀ (B : List (List ℕ)), checkSigmaBucket 6 B = true → ∀ c < (repsL 6).length,
      match (repsL 6)[c]? with
      | none => False
      | some (rep, _, b1) => isBlockMapL 6 rep b1 = true ∧
        ∀ p ∈ B, (analyzeDer 6 p).1 < (repsL 6).length ∧
          (match (overlapMat4 6 b1 (analyzeDer 6 p).2.1).reduce4Fast 3 3 with
            | some (_, idx) => decide (idx < 23) | _ => false) = true := by
    intro B hB c hc
    have hv := List.all_eq_true.mp hB c (List.mem_range.mpr hc)
    cases hg : (repsL 6)[c]? with
    | none => rw [hg] at hv; simp at hv
    | some x =>
      rcases x with ⟨rep, s1, b1⟩
      rw [hg] at hv
      have hvp := Bool.and_eq_true _ _ |>.mp hv
      refine ⟨hvp.1, fun p hp => ?_⟩
      have hpv := List.all_eq_true.mp hvp.2 p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpv
      exact hpv
  have hval6 : ∀ c < (repsL 6).length, match (repsL 6)[c]? with
      | none => False
      | some (rep, _, b1) => isBlockMapL 6 rep b1 = true ∧
        ∀ p ∈ L, (analyzeDer 6 p).1 < (repsL 6).length ∧
          (match (overlapMat4 6 b1 (analyzeDer 6 p).2.1).reduce4Fast 3 3 with
            | some (_, idx) => decide (idx < 23) | _ => false) = true := by
    intro c hc
    have h1 := hval_b B1 checkSigmaBucket_6_1 c hc
    have h2 := hval_b B2 checkSigmaBucket_6_2 c hc
    have h3 := hval_b B3 checkSigmaBucket_6_3 c hc
    have h4 := hval_b B4 checkSigmaBucket_6_4 c hc
    have h5 := hval_b B5 checkSigmaBucket_6_5 c hc
    cases hg : (repsL 6)[c]? with
    | none => rw [hg] at h1; exact h1
    | some x =>
      rw [hg] at h1 h2 h3 h4 h5
      refine ⟨h1.1, fun p hp => ?_⟩
      dsimp [L] at hp; simp only [List.mem_append] at hp
      rcases hp with (((hp | hp) | hp) | hp) | hp
      · exact h1.2 p hp
      · exact h2.2 p hp
      · exact h3.2 p hp
      · exact h4.2 p hp
      · exact h5.2 p hp
  have hcnt_b : ∀ (B : List (List ℕ)),
      (List.range 4).map (fun c => countClsTR 6 c B 0) = [24, 18, 8, 3] →
      (B.filter fun p => (analyzeDer 6 p).1 == 0).length = 24 ∧
      (B.filter fun p => (analyzeDer 6 p).1 == 1).length = 18 ∧
      (B.filter fun p => (analyzeDer 6 p).1 == 2).length = 8 ∧
      (B.filter fun p => (analyzeDer 6 p).1 == 3).length = 3 := by
    intro B h
    have h0 : countClsTR 6 0 B 0 = 24 := by simpa using congrArg (fun l => l.getD 0 0) h
    have h1 : countClsTR 6 1 B 0 = 18 := by simpa using congrArg (fun l => l.getD 1 0) h
    have h2 : countClsTR 6 2 B 0 = 8 := by simpa using congrArg (fun l => l.getD 2 0) h
    have h3 : countClsTR 6 3 B 0 = 3 := by simpa using congrArg (fun l => l.getD 3 0) h
    rw [countClsTR_eq, add_zero] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  have hc1 := hcnt_b B1 cntsBucket_6_1
  have hc2 := hcnt_b B2 cntsBucket_6_2
  have hc3 := hcnt_b B3 cntsBucket_6_3
  have hc4 := hcnt_b B4 cntsBucket_6_4
  have hc5 := hcnt_b B5 cntsBucket_6_5
  have hws6 : ∀ c < (repsL 6).length, match (repsL 6)[c]? with
      | none => False
      | some (_, s1, _) => ([-120, 90, 40, -15] : List ℤ).getD c 0 =
          ((L.filter fun p => (analyzeDer 6 p).1 == c).length : ℤ) * s1 := by
    intro c hc
    have hc4' : c < 4 := by simpa [repsL] using hc
    have hfl : (L.filter fun p => (analyzeDer 6 p).1 == c).length =
        (B1.filter fun p => (analyzeDer 6 p).1 == c).length +
        (B2.filter fun p => (analyzeDer 6 p).1 == c).length +
        (B3.filter fun p => (analyzeDer 6 p).1 == c).length +
        (B4.filter fun p => (analyzeDer 6 p).1 == c).length +
        (B5.filter fun p => (analyzeDer 6 p).1 == c).length := by
      dsimp [L]; simp [List.filter_append]; omega
    rw [hfl]
    interval_cases c
    · simp [repsL, hc1.1, hc2.1, hc3.1, hc4.1, hc5.1]
    · simp [repsL, hc1.2.1, hc2.2.1, hc3.2.1, hc4.2.1, hc5.2.1]
    · simp [repsL, hc1.2.2.1, hc2.2.2.1, hc3.2.2.1, hc4.2.2.1, hc5.2.2.1]
    · simp [repsL, hc1.2.2.2, hc2.2.2.2, hc3.2.2.2, hc4.2.2.2, hc5.2.2.2]
  have hmain := factorial_mul_sigma_eq_general hZ hnorm (Or.inr rfl) L [-120, 90, 40, -15]
    hd6 hnodup6 hok6 hval6 hws6
  have hev : (sigmaAccBucket 6 [-120, 90, 40, -15] L).eval Z = sigma6Target.eval Z := by
    dsimp [L]
    rw [sigmaAccBucket_append, sigmaAccBucket_append, sigmaAccBucket_append, sigmaAccBucket_append]
    rw [sigmaAccBucket_6_1, sigmaAccBucket_6_2, sigmaAccBucket_6_3, sigmaAccBucket_6_4, sigmaAccBucket_6_5]
    rw [← Vec23.eval_add, ← Vec23.eval_add, ← Vec23.eval_add, ← Vec23.eval_add, s6B_sum_eq]
  rw [hev] at hmain
  simpa [Nat.factorial] using hmain

/-! ### 4. SOS Flag Blocks, Shared-Reduction Batcher, and Kernel Verification -/

def hasR2 (f : List ℕ) : Bool := f.any fun e => e / 3 == 2
def hasC2 (f : List ℕ) : Bool := f.any fun e => e % 3 == 2

def pick3 {n : ℕ} (a b c : Fin n) : ℕ → Fin n
  | 0 => a
  | 1 => b
  | _ => c

noncomputable def flagProd {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u₀ u₁ i₂ v₀ v₁ j₂ : Fin n) (f : List ℕ) : ℝ :=
  (f.map fun e => W (pick3 u₀ u₁ i₂ (e / 3)) (pick3 v₀ v₁ j₂ (e % 3))).prod

noncomputable def flagVal {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u₀ u₁ v₀ v₁ : Fin n) (f : List ℕ) : ℝ :=
  if hasR2 f then
    if hasC2 f then ∑ i₂ : Fin n, ∑ j₂ : Fin n, flagProd W u₀ u₁ i₂ v₀ v₁ j₂ f
    else ∑ i₂ : Fin n, flagProd W u₀ u₁ i₂ v₀ v₁ v₀ f
  else
    if hasC2 f then ∑ j₂ : Fin n, flagProd W u₀ u₁ u₀ v₀ v₁ j₂ f
    else flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f

noncomputable def wFactor {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (Rn Rd : ℕ)
    (u₀ u₁ v₀ v₁ : Fin n) (we : List (ℕ × ℕ)) : ℝ :=
  (we.map fun e =>
    (Rd : ℝ) + (n : ℝ) * (Rn : ℝ) * W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod

noncomputable def sosRaw {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (Rn Rd : ℕ)
    (we : List (ℕ × ℕ)) (flags : Array (List ℕ)) (rows : List (List (ℕ × ℤ))) : ℝ :=
  ∑ u₀ : Fin n, ∑ u₁ ∈ Finset.univ.erase u₀,
    ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀,
      wFactor W Rn Rd u₀ u₁ v₀ v₁ we *
      (rows.map fun row =>
        ((row.map fun kv => (kv.2 : ℝ) * flagVal W u₀ u₁ v₀ v₁ (flags.getD kv.1 [])).sum) ^ 2).sum

lemma sosRaw_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {Rn Rd : ℕ}
    (hW : ∀ i j : Fin n, 0 ≤ (Rd : ℝ) + (n : ℝ) * (Rn : ℝ) * W i j)
    (we : List (ℕ × ℕ)) (flags : Array (List ℕ)) (rows : List (List (ℕ × ℤ))) :
    0 ≤ sosRaw W Rn Rd we flags rows := by
  unfold sosRaw
  refine Finset.sum_nonneg fun u₀ _ => Finset.sum_nonneg fun u₁ _ =>
    Finset.sum_nonneg fun v₀ _ => Finset.sum_nonneg fun v₁ _ =>
      mul_nonneg ?_ ?_
  · unfold wFactor
    refine List.prod_nonneg fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact hW _ _
  · refine List.sum_nonneg fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨row, _, rfl⟩
    exact sq_nonneg _

def sublistsWithLen {α : Type} : List α → List (ℕ × List α)
  | [] => [(0, [])]
  | x :: xs =>
    let subs := sublistsWithLen xs
    subs ++ subs.map fun p => (p.1 + 1, x :: p.2)

private lemma sublistsWithLen_len {α : Type} (L : List α) :
    ∀ p ∈ sublistsWithLen L, p.1 ≤ L.length ∧ p.2.length = p.1 ∧ ∀ e ∈ p.2, e ∈ L := by
  induction L with
  | nil =>
    intro p hp; simp [sublistsWithLen] at hp; subst hp; simp
  | cons x xs ih =>
    intro p hp
    simp only [sublistsWithLen, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · rcases ih p hp with ⟨h1, h2, h3⟩
      exact ⟨by simp; omega, h2, fun e he => List.mem_cons_of_mem x (h3 e he)⟩
    · rcases ih q hq with ⟨h1, h2, h3⟩
      refine ⟨by simp; omega, by simp [h2], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (h3 e he')

private lemma prod_add_mul_eq_sublists {α : Type} (L : List α) (A B : ℝ) (f : α → ℝ) :
    (L.map fun e => A + B * f e).prod =
    ((sublistsWithLen L).map fun p => A ^ (L.length - p.1) * B ^ p.1 * (p.2.map f).prod).sum := by
  induction L with
  | nil => simp [sublistsWithLen]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, sublistsWithLen, List.map_append, List.sum_append,
      List.map_map, List.length_cons, ih]
    have hmul_sum : ∀ {β : Type} (c : ℝ) (M : List β) (g : β → ℝ),
        c * (M.map g).sum = (M.map fun y => c * g y).sum := by
      intro β c M g; induction M with
      | nil => simp
      | cons y ys ihy => simp [mul_add, ihy]
    rw [add_mul, hmul_sum, hmul_sum]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      have hle : p.1 ≤ xs.length := (sublistsWithLen_len xs p hp).1
      rw [show xs.length + 1 - p.1 = (xs.length - p.1) + 1 by omega, pow_succ']; ring
    · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp_apply, List.map_cons, List.prod_cons, Nat.succ_sub_succ_eq_sub, pow_succ']; ring

def shiftE (e : ℕ) : ℕ × ℕ :=
  let r := e / 3; let c := e % 3
  (if r == 2 then 3 else r, if c == 2 then 3 else c)

def rmap (mr hr2 : Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => if mr then 0 else 1
  | 2 => if mr then 1 else 2
  | _ => (if mr then 1 else 2) + (if hr2 then 1 else 0)

def addFlag1 (mr mc hr2 hc2 : Bool) (M : Mat4) : List ℕ → Mat4
  | [] => M
  | e :: es => addFlag1 mr mc hr2 hc2 (M.inc (rmap mr hr2 (e / 3)) (rmap mc hc2 (e % 3))) es

def addFlag2 (mr mc hr2 hc2 : Bool) (M : Mat4) : List ℕ → Mat4
  | [] => M
  | e :: es =>
    let rc := shiftE e
    addFlag2 mr mc hr2 hc2 (M.inc (rmap mr hr2 rc.1) (rmap mc hc2 rc.2)) es

def addWeights (mr mc hr2 hc2 : Bool) (M : Mat4) : List (ℕ × ℕ) → Mat4
  | [] => M
  | e :: es => addWeights mr mc hr2 hc2 (M.inc (rmap mr hr2 e.1) (rmap mc hc2 e.2)) es

def pairRedsSubs (mr mc hr2 hc2 : Bool) (nr nc : ℕ) (sgn : ℤ) (Mbase : Mat4) :
    List (ℕ × List (ℕ × ℕ)) → Option (List (ℤ × ℕ × ℕ × ℕ))
  | [] => some []
  | (d, sub) :: rest =>
    match (addWeights mr mc hr2 hc2 Mbase sub).reduce4Fast nr nc with
    | none => pairRedsSubs mr mc hr2 hc2 nr nc sgn Mbase rest
    | some (niso, idx) =>
      if idx < 23 then
        match pairRedsSubs mr mc hr2 hc2 nr nc sgn Mbase rest with
        | none => none
        | some tl => some ((sgn, d, niso, idx) :: tl)
      else none

def pairRedsOne (we : List (ℕ × ℕ)) (f1 f2 : List ℕ) (hr2 hc2 hr3 hc3 mr mc : Bool) :
    Option (List (ℤ × ℕ × ℕ × ℕ)) :=
  let nr := (if mr then 1 else 2) + (if hr2 then 1 else 0) + (if hr3 then 1 else 0)
  let nc := (if mc then 1 else 2) + (if hc2 then 1 else 0) + (if hc3 then 1 else 0)
  let sgn : ℤ := if mr == mc then 1 else -1
  seqMat4 (addFlag2 mr mc hr2 hc2 (addFlag1 mr mc hr2 hc2 Mat4.zero f1) f2) fun Mbase =>
  pairRedsSubs mr mc hr2 hc2 nr nc sgn Mbase (sublistsWithLen we)

def pairReds (we : List (ℕ × ℕ)) (f1 f2 : List ℕ) : Option (List (ℤ × ℕ × ℕ × ℕ)) :=
  sBool (hasR2 f1) fun hr2 => sBool (hasC2 f1) fun hc2 =>
  sBool (hasR2 f2) fun hr3 => sBool (hasC2 f2) fun hc3 =>
  match pairRedsOne we f1 f2 hr2 hc2 hr3 hc3 false false with
  | none => none
  | some r00 =>
    match pairRedsOne we f1 f2 hr2 hc2 hr3 hc3 false true with
    | none => none
    | some r01 =>
      match pairRedsOne we f1 f2 hr2 hc2 hr3 hc3 true false with
      | none => none
      | some r10 =>
        match pairRedsOne we f1 f2 hr2 hc2 hr3 hc3 true true with
        | none => none
        | some r11 => some (r00 ++ r01 ++ r10 ++ r11)

private def fin1FunEquiv {α : Type} : (Fin 1 → α) ≃ α where
  toFun f := f 0
  invFun a _ := a
  left_inv f := funext fun i => by fin_cases i; rfl
  right_inv _ := rfl

private def fin2FunEquiv {α : Type} : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

private def fin3FunEquiv {α : Type} : (Fin 3 → α) ≃ α × α × α where
  toFun f := (f 0, f 1, f 2)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

private def fin4FunEquiv {α : Type} : (Fin 4 → α) ≃ α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2.1 | ⟨3, _⟩ => p.2.2.2
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

private abbrev nrOf (mr hr2 hr3 : Bool) : ℕ :=
  (if mr then 1 else 2) + (if hr2 then 1 else 0) + (if hr3 then 1 else 0)

private def pickR {n : ℕ} (mr hr2 hr3 : Bool) (u : Fin (nrOf mr hr2 hr3) → Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  match mr, hr2, hr3 with
  | false, false, false => (u 0, u 1, u 0, u 0)
  | false, false, true  => (u 0, u 1, u 0, u 2)
  | false, true,  false => (u 0, u 1, u 2, u 0)
  | false, true,  true  => (u 0, u 1, u 2, u 3)
  | true,  false, false => (u 0, u 0, u 0, u 0)
  | true,  false, true  => (u 0, u 0, u 0, u 1)
  | true,  true,  false => (u 0, u 0, u 1, u 0)
  | true,  true,  true  => (u 0, u 0, u 1, u 2)

private lemma rowSum_eq_fin_sum {n : ℕ} (mr hr2 hr3 : Bool)
    (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (if mr then
      ∑ u₀ : Fin n,
        (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n, F u₀ u₀ i₂ i₃ else F u₀ u₀ i₂ u₀)
         else (if hr3 then ∑ i₃ : Fin n, F u₀ u₀ u₀ i₃ else F u₀ u₀ u₀ u₀))
     else
      ∑ u₀ : Fin n, ∑ u₁ : Fin n,
        (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n, F u₀ u₁ i₂ i₃ else F u₀ u₁ i₂ u₀)
         else (if hr3 then ∑ i₃ : Fin n, F u₀ u₁ u₀ i₃ else F u₀ u₁ u₀ u₀))) =
    ∑ u : Fin (nrOf mr hr2 hr3) → Fin n,
      let t := pickR mr hr2 hr3 u
      F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  cases mr <;> cases hr2 <;> cases hr3 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · symm
    exact Fintype.sum_equiv fin2FunEquiv _ (fun p => F p.1 p.2 p.1 p.1) (fun _ => rfl) |>.trans
      (Fintype.sum_prod_type _)
  · symm
    refine (Fintype.sum_equiv fin3FunEquiv _ (fun p => F p.1 p.2.1 p.1 p.2.2) (fun _ => rfl)).trans ?_
    simp only [Fintype.sum_prod_type]
  · symm
    refine (Fintype.sum_equiv fin3FunEquiv _ (fun p => F p.1 p.2.1 p.2.2 p.1) (fun _ => rfl)).trans ?_
    simp only [Fintype.sum_prod_type]
  · symm
    refine (Fintype.sum_equiv fin4FunEquiv _ (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2) (fun _ => rfl)).trans ?_
    simp only [Fintype.sum_prod_type]
  · symm
    exact Fintype.sum_equiv fin1FunEquiv _ (fun a => F a a a a) (fun _ => rfl)
  · symm
    exact Fintype.sum_equiv fin2FunEquiv _ (fun p => F p.1 p.1 p.1 p.2) (fun _ => rfl) |>.trans
      (Fintype.sum_prod_type _)
  · symm
    exact Fintype.sum_equiv fin2FunEquiv _ (fun p => F p.1 p.1 p.2 p.1) (fun _ => rfl) |>.trans
      (Fintype.sum_prod_type _)
  · symm
    refine (Fintype.sum_equiv fin3FunEquiv _ (fun p => F p.1 p.1 p.2.1 p.2.2) (fun _ => rfl)).trans ?_
    simp only [Fintype.sum_prod_type]

private lemma pickR_rmap_0 {n : ℕ} (mr hr2 hr3 : Bool) (u : Fin (nrOf mr hr2 hr3) → Fin n) :
    u ⟨rmap mr hr2 0, by cases mr <;> cases hr2 <;> cases hr3 <;> decide⟩ = (pickR mr hr2 hr3 u).1 := by
  cases mr <;> cases hr2 <;> cases hr3 <;> rfl

private lemma pickR_rmap_1 {n : ℕ} (mr hr2 hr3 : Bool) (u : Fin (nrOf mr hr2 hr3) → Fin n) :
    u ⟨rmap mr hr2 1, by cases mr <;> cases hr2 <;> cases hr3 <;> decide⟩ = (pickR mr hr2 hr3 u).2.1 := by
  cases mr <;> cases hr2 <;> cases hr3 <;> rfl

private lemma pickR_rmap_2 {n : ℕ} (mr hr2 hr3 : Bool) (h : hr2 = true) (u : Fin (nrOf mr hr2 hr3) → Fin n) :
    u ⟨rmap mr hr2 2, by subst h; cases mr <;> cases hr3 <;> decide⟩ = (pickR mr hr2 hr3 u).2.2.1 := by
  subst h; cases mr <;> cases hr3 <;> rfl

private lemma pickR_rmap_3 {n : ℕ} (mr hr2 hr3 : Bool) (h : hr3 = true) (u : Fin (nrOf mr hr2 hr3) → Fin n) :
    u ⟨rmap mr hr2 3, by subst h; cases mr <;> cases hr2 <;> decide⟩ = (pickR mr hr2 hr3 u).2.2.2 := by
  subst h; cases mr <;> cases hr2 <;> rfl

private lemma addFlag1_eq_foldl (mr mc hr2 hc2 : Bool) (M : Mat4) (f : List ℕ) :
    addFlag1 mr mc hr2 hc2 M f =
      (f.map fun e => (rmap mr hr2 (e / 3), rmap mc hc2 (e % 3))).foldl (fun A e => A.inc e.1 e.2) M := by
  induction f generalizing M with
  | nil => rfl
  | cons e es ih => exact ih _

private lemma addFlag2_eq_foldl (mr mc hr2 hc2 : Bool) (M : Mat4) (f : List ℕ) :
    addFlag2 mr mc hr2 hc2 M f =
      (f.map fun e => (rmap mr hr2 (shiftE e).1, rmap mc hc2 (shiftE e).2)).foldl (fun A e => A.inc e.1 e.2) M := by
  induction f generalizing M with
  | nil => rfl
  | cons e es ih => exact ih _

private lemma addWeights_eq_foldl (mr mc hr2 hc2 : Bool) (M : Mat4) (sub : List (ℕ × ℕ)) :
    addWeights mr mc hr2 hc2 M sub =
      (sub.map fun e => (rmap mr hr2 e.1, rmap mc hc2 e.2)).foldl (fun A e => A.inc e.1 e.2) M := by
  induction sub generalizing M with
  | nil => rfl
  | cons e es ih => exact ih _

private lemma list_edge_prod_eq_mat_prod {n nr nc : ℕ} (hnr : nr ≤ 4) (hnc : nc ≤ 4)
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Fin nr → Fin n) (v : Fin nc → Fin n)
    (edges : List (ℕ × ℕ)) (hE : ∀ e ∈ edges, e.1 < nr ∧ e.2 < nc) :
    (edges.map fun e => if h : e.1 < nr ∧ e.2 < nc then W (u ⟨e.1, h.1⟩) (v ⟨e.2, h.2⟩) else 1).prod =
    ∏ i : Fin nr, ∏ j : Fin nc,
      (W (u i) (v j)) ^ ((Mat4.ofEdges edges).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (M : Mat4), (∀ e ∈ L, e.1 < nr ∧ e.2 < nc) →
      (L.map fun e => if h : e.1 < nr ∧ e.2 < nc then W (u ⟨e.1, h.1⟩) (v ⟨e.2, h.2⟩) else 1).prod *
      (∏ i : Fin nr, ∏ j : Fin nc, (W (u i) (v j)) ^ (M.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)) =
      ∏ i : Fin nr, ∏ j : Fin nc,
        (W (u i) (v j)) ^ ((L.foldl (fun A e => A.inc e.1 e.2) M).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) := by
    intro L
    induction L with
    | nil => intro M _; simp
    | cons e es ih =>
      intro M hL
      have he := hL e (List.mem_cons_self ..)
      have hes : ∀ x ∈ es, x.1 < nr ∧ x.2 < nc := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.prod_cons, List.foldl_cons, dif_pos he]
      rw [← ih (M.inc e.1 e.2) hes, mul_comm (W _ _), mul_assoc]
      congr 1
      let i₀ : Fin nr := ⟨e.1, he.1⟩
      let j₀ : Fin nc := ⟨e.2, he.2⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hother_i : ∏ i ∈ Finset.univ.erase i₀, ∏ j : Fin nc,
            (W (u i) (v j)) ^ ((M.inc e.1 e.2).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) =
          ∏ i ∈ Finset.univ.erase i₀, ∏ j : Fin nc,
            (W (u i) (v j)) ^ (M.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j _ => ?_
        have hne : e.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h.symm)
        rw [Mat4.get_inc, if_neg (by intro h; exact hne h.1), add_zero]
      rw [hother_i, ← mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hother_j : ∏ j ∈ Finset.univ.erase j₀,
            (W (u i₀) (v j)) ^ ((M.inc e.1 e.2).get ⟨i₀.1, by omega⟩ ⟨j.1, by omega⟩) =
          ∏ j ∈ Finset.univ.erase j₀,
            (W (u i₀) (v j)) ^ (M.get ⟨i₀.1, by omega⟩ ⟨j.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : e.2 ≠ j.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
        rw [Mat4.get_inc, if_neg (by intro h; exact hne h.2), add_zero]
      rw [hother_j, Mat4.get_inc, if_pos ⟨rfl, rfl⟩, pow_succ']; ring
  have h0 := hgen edges Mat4.zero hE
  have hzero : (∏ i : Fin nr, ∏ j : Fin nc,
      (W (u i) (v j)) ^ (Mat4.zero.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)) = 1 := by
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
    have hz : Mat4.zero.get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
      have : ∀ a b : Fin 4, Mat4.zero.get a b = 0 := fun a b => by fin_cases a <;> fin_cases b <;> rfl
      exact this _ _
    rw [hz, pow_zero]
  rw [hzero, mul_one] at h0
  exact h0

private lemma mat4_ofEdges_bound {nr nc : ℕ} (edges : List (ℕ × ℕ))
    (hE : ∀ e ∈ edges, e.1 < nr ∧ e.2 < nc) :
    ∀ i j : Fin 4, (nr ≤ i.1 ∨ nc ≤ j.1) → (Mat4.ofEdges edges).get i j = 0 := by
  intro i j hij
  rw [Mat4.get_ofEdges, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  have hb := hE e he
  simp only [Bool.and_eq_true, beq_iff_eq]
  intro ⟨h1, h2⟩; omega

noncomputable def pairRaw {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (Rn Rd : ℕ)
    (we : List (ℕ × ℕ)) (f1 f2 : List ℕ) : ℝ :=
  ∑ u₀ : Fin n, ∑ u₁ ∈ Finset.univ.erase u₀,
    ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀,
      wFactor W Rn Rd u₀ u₁ v₀ v₁ we * flagVal W u₀ u₁ v₀ v₁ f1 * flagVal W u₀ u₁ v₀ v₁ f2

noncomputable def pairAvg {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (Rn Rd : ℕ)
    (we : List (ℕ × ℕ)) (f1 f2 : List ℕ) : ℝ :=
  (pairRaw Z Rn Rd we f1 f2 + pairRaw Zᵀ Rn Rd we f1 f2) / 2

private lemma sum_distinct_pair {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ u₀ : Fin n, ∑ u₁ ∈ Finset.univ.erase u₀, F u₀ u₁ =
      (∑ u₀ : Fin n, ∑ u₁ : Fin n, F u₀ u₁) - ∑ u₀ : Fin n, F u₀ u₀ := by
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]

private lemma flagVal_mul_flagVal_mul {n : ℕ} (hr2 hc2 hr3 hc3 : Bool)
    (A B : Fin n → Fin n → ℝ) (u₀ v₀ : Fin n) (wp : ℝ) :
    (if hr2 then if hc2 then ∑ i₂ : Fin n, ∑ j₂ : Fin n, A i₂ j₂ else ∑ i₂ : Fin n, A i₂ v₀
     else if hc2 then ∑ j₂ : Fin n, A u₀ j₂ else A u₀ v₀) *
    (if hr3 then if hc3 then ∑ i₃ : Fin n, ∑ j₃ : Fin n, B i₃ j₃ else ∑ i₃ : Fin n, B i₃ v₀
     else if hc3 then ∑ j₃ : Fin n, B u₀ j₃ else B u₀ v₀) * wp =
    (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n,
      (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, A i₂ j₂ * B i₃ j₃ * wp
        else A i₂ j₂ * B i₃ v₀ * wp)
       else (if hc3 then ∑ j₃ : Fin n, A i₂ v₀ * B i₃ j₃ * wp
        else A i₂ v₀ * B i₃ v₀ * wp))
      else
      (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, A i₂ j₂ * B u₀ j₃ * wp
        else A i₂ j₂ * B u₀ v₀ * wp)
       else (if hc3 then ∑ j₃ : Fin n, A i₂ v₀ * B u₀ j₃ * wp
        else A i₂ v₀ * B u₀ v₀ * wp)))
     else (if hr3 then ∑ i₃ : Fin n,
      (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, A u₀ j₂ * B i₃ j₃ * wp
        else A u₀ j₂ * B i₃ v₀ * wp)
       else (if hc3 then ∑ j₃ : Fin n, A u₀ v₀ * B i₃ j₃ * wp
        else A u₀ v₀ * B i₃ v₀ * wp))
      else
      (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, A u₀ j₂ * B u₀ j₃ * wp
        else A u₀ j₂ * B u₀ v₀ * wp)
       else (if hc3 then ∑ j₃ : Fin n, A u₀ v₀ * B u₀ j₃ * wp
        else A u₀ v₀ * B u₀ v₀ * wp)))) := by
  cases hr2 <;> cases hc2 <;> cases hr3 <;> cases hc3 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_mul] <;>
    simp only [Finset.mul_sum] <;>
    simp only [Finset.sum_mul]
  · exact Finset.sum_comm
  · exact Finset.sum_comm
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma pairRedsOne_sound {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) (Rn Rd : ℕ)
    (we : List (ℕ × ℕ)) (hwe : ∀ e ∈ we, e.1 < 2 ∧ e.2 < 2)
    (f1 f2 : List ℕ) (hf1 : ∀ e ∈ f1, e < 9) (hf2 : ∀ e ∈ f2, e < 9)
    (mr mc : Bool) (reds : List (ℤ × ℕ × ℕ × ℕ))
    (hred : pairRedsOne we f1 f2 (hasR2 f1) (hasC2 f1) (hasR2 f2) (hasC2 f2) mr mc = some reds) :
    (∀ x ∈ reds, x.2.2.2 < 23) ∧
    (reds.map fun x => (x.1 : ℝ) * ((Rn ^ x.2.1 * Rd ^ (we.length - x.2.1) * n ^ (x.2.2.1 + x.2.1) : ℕ) : ℝ) *
      avgCanon Z x.2.2.2).sum =
    ((if mr == mc then (1 : ℤ) else -1 : ℤ) : ℝ) *
      (((if mr then
          ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, wFactor Z Rn Rd u₀ u₀ v₀ v₀ we * flagVal Z u₀ u₀ v₀ v₀ f1 * flagVal Z u₀ u₀ v₀ v₀ f2
                         else ∑ v₀ : Fin n, ∑ v₁ : Fin n, wFactor Z Rn Rd u₀ u₀ v₀ v₁ we * flagVal Z u₀ u₀ v₀ v₁ f1 * flagVal Z u₀ u₀ v₀ v₁ f2)
         else
          ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, wFactor Z Rn Rd u₀ u₁ v₀ v₀ we * flagVal Z u₀ u₁ v₀ v₀ f1 * flagVal Z u₀ u₁ v₀ v₀ f2
                         else ∑ v₀ : Fin n, ∑ v₁ : Fin n, wFactor Z Rn Rd u₀ u₁ v₀ v₁ we * flagVal Z u₀ u₁ v₀ v₁ f1 * flagVal Z u₀ u₁ v₀ v₁ f2)) +
        (if mr then
          ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, wFactor Zᵀ Rn Rd u₀ u₀ v₀ v₀ we * flagVal Zᵀ u₀ u₀ v₀ v₀ f1 * flagVal Zᵀ u₀ u₀ v₀ v₀ f2
                         else ∑ v₀ : Fin n, ∑ v₁ : Fin n, wFactor Zᵀ Rn Rd u₀ u₀ v₀ v₁ we * flagVal Zᵀ u₀ u₀ v₀ v₁ f1 * flagVal Zᵀ u₀ u₀ v₀ v₁ f2)
         else
          ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, wFactor Zᵀ Rn Rd u₀ u₁ v₀ v₀ we * flagVal Zᵀ u₀ u₁ v₀ v₀ f1 * flagVal Zᵀ u₀ u₁ v₀ v₀ f2
                         else ∑ v₀ : Fin n, ∑ v₁ : Fin n, wFactor Zᵀ Rn Rd u₀ u₁ v₀ v₁ we * flagVal Zᵀ u₀ u₁ v₀ v₁ f1 * flagVal Zᵀ u₀ u₁ v₀ v₁ f2))) / 2) := by
  set hr2 := hasR2 f1; set hc2 := hasC2 f1
  set hr3 := hasR2 f2; set hc3 := hasC2 f2
  set nr := nrOf mr hr2 hr3; set nc := nrOf mc hc2 hc3
  have hnr4 : nr ≤ 4 := by dsimp [nr, nrOf]; cases mr <;> cases hr2 <;> cases hr3 <;> decide
  have hnc4 : nc ≤ 4 := by dsimp [nc, nrOf]; cases mc <;> cases hc2 <;> cases hc3 <;> decide
  set sgn : ℤ := if mr == mc then 1 else -1
  set Mbase := addFlag2 mr mc hr2 hc2 (addFlag1 mr mc hr2 hc2 Mat4.zero f1) f2
  let mkEdges (sub : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
    (f1.map fun e => (rmap mr hr2 (e / 3), rmap mc hc2 (e % 3))) ++
    (f2.map fun e => (rmap mr hr2 (shiftE e).1, rmap mc hc2 (shiftE e).2)) ++
    (sub.map fun e => (rmap mr hr2 e.1, rmap mc hc2 e.2))
  have hM_eq : ∀ sub, addWeights mr mc hr2 hc2 Mbase sub = Mat4.ofEdges (mkEdges sub) := fun sub => by
    dsimp [Mbase, mkEdges, Mat4.ofEdges]
    rw [addWeights_eq_foldl, addFlag2_eq_foldl, addFlag1_eq_foldl, List.foldl_append, List.foldl_append]
  have hf1_b : ∀ e ∈ f1, rmap mr hr2 (e / 3) < nr ∧ rmap mc hc2 (e % 3) < nc := by
    intro e he
    have he9 : e < 9 := hf1 e he
    have hr_ne2 : hr2 = false → e / 3 ≠ 2 := fun h h2 => by
      have : hasR2 f1 = true := List.any_eq_true.mpr ⟨e, he, by simp [h2]⟩
      dsimp [hr2] at h; rw [this] at h; cases h
    have hc_ne2 : hc2 = false → e % 3 ≠ 2 := fun h h2 => by
      have : hasC2 f1 = true := List.any_eq_true.mpr ⟨e, he, by simp [h2]⟩
      dsimp [hc2] at h; rw [this] at h; cases h
    constructor
    · rcases (show e / 3 = 0 ∨ e / 3 = 1 ∨ e / 3 = 2 by omega) with h | h | h
      · rw [h]; dsimp [nr, nrOf, rmap]; cases mr <;> cases hr2 <;> cases hr3 <;> decide
      · rw [h]; dsimp [nr, nrOf, rmap]; cases mr <;> cases hr2 <;> cases hr3 <;> decide
      · have hhr2 : hr2 = true := by cases h' : hr2; exact absurd h (hr_ne2 h'); rfl
        have hnr : nr = nrOf mr true hr3 := by dsimp [nr]; rw [hhr2]
        rw [hnr, h, hhr2]; dsimp [nrOf, rmap]; cases mr <;> cases hr3 <;> decide
    · rcases (show e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 by omega) with h | h | h
      · rw [h]; dsimp [nc, nrOf, rmap]; cases mc <;> cases hc2 <;> cases hc3 <;> decide
      · rw [h]; dsimp [nc, nrOf, rmap]; cases mc <;> cases hc2 <;> cases hc3 <;> decide
      · have hhc2 : hc2 = true := by cases h' : hc2; exact absurd h (hc_ne2 h'); rfl
        have hnc : nc = nrOf mc true hc3 := by dsimp [nc]; rw [hhc2]
        rw [hnc, h, hhc2]; dsimp [nrOf, rmap]; cases mc <;> cases hc3 <;> decide
  have hf2_b : ∀ e ∈ f2, rmap mr hr2 (shiftE e).1 < nr ∧ rmap mc hc2 (shiftE e).2 < nc := by
    intro e he
    have he9 : e < 9 := hf2 e he
    have hr_ne2 : hr3 = false → e / 3 ≠ 2 := fun h h2 => by
      have : hasR2 f2 = true := List.any_eq_true.mpr ⟨e, he, by simp [h2]⟩
      dsimp [hr3] at h; rw [this] at h; cases h
    have hc_ne2 : hc3 = false → e % 3 ≠ 2 := fun h h2 => by
      have : hasC2 f2 = true := List.any_eq_true.mpr ⟨e, he, by simp [h2]⟩
      dsimp [hc3] at h; rw [this] at h; cases h
    constructor
    · rcases (show e / 3 = 0 ∨ e / 3 = 1 ∨ e / 3 = 2 by omega) with h | h | h
      · simp only [shiftE, h]; dsimp [nr, nrOf, rmap]; cases mr <;> cases hr2 <;> cases hr3 <;> decide
      · simp only [shiftE, h]; dsimp [nr, nrOf, rmap]; cases mr <;> cases hr2 <;> cases hr3 <;> decide
      · have hhr3 : hr3 = true := by cases h' : hr3; exact absurd h (hr_ne2 h'); rfl
        have hnr : nr = nrOf mr hr2 true := by dsimp [nr]; rw [hhr3]
        rw [hnr]; simp only [shiftE, h]; dsimp [nrOf, rmap]; cases mr <;> cases hr2 <;> decide
    · rcases (show e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 by omega) with h | h | h
      · simp only [shiftE, h]; dsimp [nc, nrOf, rmap]; cases mc <;> cases hc2 <;> cases hc3 <;> decide
      · simp only [shiftE, h]; dsimp [nc, nrOf, rmap]; cases mc <;> cases hc2 <;> cases hc3 <;> decide
      · have hhc3 : hc3 = true := by cases h' : hc3; exact absurd h (hc_ne2 h'); rfl
        have hnc : nc = nrOf mc hc2 true := by dsimp [nc]; rw [hhc3]
        rw [hnc]; simp only [shiftE, h]; dsimp [nrOf, rmap]; cases mc <;> cases hc2 <;> decide
  have hsub_b : ∀ (sub : List (ℕ × ℕ)), (∀ e ∈ sub, e ∈ we) →
      ∀ e ∈ mkEdges sub, e.1 < nr ∧ e.2 < nc := by
    intro sub hsub e he
    dsimp [mkEdges] at he
    simp only [List.mem_append, List.mem_map] at he
    rcases he with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact hf1_b a ha
    · exact hf2_b a ha
    · have ha2 := hwe a (hsub a ha)
      constructor
      · rcases (show a.1 = 0 ∨ a.1 = 1 by omega) with h | h
        · rw [h]; dsimp [nr, nrOf, rmap]; cases mr <;> cases hr2 <;> cases hr3 <;> decide
        · rw [h]; dsimp [nr, nrOf, rmap]; cases mr <;> cases hr2 <;> cases hr3 <;> decide
      · rcases (show a.2 = 0 ∨ a.2 = 1 by omega) with h | h
        · rw [h]; dsimp [nc, nrOf, rmap]; cases mc <;> cases hc2 <;> cases hc3 <;> decide
        · rw [h]; dsimp [nc, nrOf, rmap]; cases mc <;> cases hc2 <;> cases hc3 <;> decide
  have hW_expand : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      (if mr then
        ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, wFactor W Rn Rd u₀ u₀ v₀ v₀ we * flagVal W u₀ u₀ v₀ v₀ f1 * flagVal W u₀ u₀ v₀ v₀ f2
                       else ∑ v₀ : Fin n, ∑ v₁ : Fin n, wFactor W Rn Rd u₀ u₀ v₀ v₁ we * flagVal W u₀ u₀ v₀ v₁ f1 * flagVal W u₀ u₀ v₀ v₁ f2)
       else
        ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, wFactor W Rn Rd u₀ u₁ v₀ v₀ we * flagVal W u₀ u₁ v₀ v₀ f1 * flagVal W u₀ u₁ v₀ v₀ f2
                       else ∑ v₀ : Fin n, ∑ v₁ : Fin n, wFactor W Rn Rd u₀ u₁ v₀ v₁ we * flagVal W u₀ u₁ v₀ v₁ f1 * flagVal W u₀ u₁ v₀ v₁ f2)) =
      ((sublistsWithLen we).map fun p =>
        (Rd : ℝ) ^ (we.length - p.1) * ((n : ℝ) * (Rn : ℝ)) ^ p.1 *
        evalM W (fun (i : Fin nr) (j : Fin nc) => (Mat4.ofEdges (mkEdges p.2)).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)).sum := by
    intro W
    let Gsub (p : ℕ × List (ℕ × ℕ)) (u₀ u₁ v₀ v₁ : Fin n) : ℝ :=
      if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n,
        (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ i₂ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ i₂ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod)
         else (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ i₂ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ i₂ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod))
        else
        (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ i₂ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ i₂ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod)
         else (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ i₂ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ i₂ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod)))
       else (if hr3 then ∑ i₃ : Fin n,
        (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ u₀ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ u₀ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod)
         else (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod))
        else
        (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ u₀ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ u₀ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod)
         else (if hc3 then ∑ j₃ : Fin n,
          flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ j₃ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
          else flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f1 * flagProd W u₀ u₁ u₀ v₀ v₁ v₀ f2 *
            (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod)))
    let Fsub (u₀ u₁ v₀ v₁ : Fin n) (p : ℕ × List (ℕ × ℕ)) : ℝ :=
      (Rd : ℝ) ^ (we.length - p.1) * ((n : ℝ) * (Rn : ℝ)) ^ p.1 * Gsub p u₀ u₁ v₀ v₁
    have hfv : ∀ u₀ u₁ v₀ v₁ : Fin n,
        wFactor W Rn Rd u₀ u₁ v₀ v₁ we * flagVal W u₀ u₁ v₀ v₁ f1 * flagVal W u₀ u₁ v₀ v₁ f2 =
        ((sublistsWithLen we).map (Fsub u₀ u₁ v₀ v₁)).sum := by
      intro u₀ u₁ v₀ v₁
      unfold wFactor
      rw [prod_add_mul_eq_sublists]
      have hpull : ∀ (M : List (ℕ × List (ℕ × ℕ))) (g : ℕ × List (ℕ × ℕ) → ℝ) (c : ℝ),
          (M.map g).sum * c = (M.map fun p => g p * c).sum := by
        intro M g c; induction M with | nil => simp | cons a as iha => simp [add_mul, iha]
      rw [mul_assoc, hpull]
      congr 1; refine List.map_congr_left fun p _ => ?_
      dsimp only [Fsub, Gsub]
      set wp := (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
      have hcomm : (Rd : ℝ) ^ (we.length - p.1) * ((n : ℝ) * (Rn : ℝ)) ^ p.1 * wp *
          (flagVal W u₀ u₁ v₀ v₁ f1 * flagVal W u₀ u₁ v₀ v₁ f2) =
          (Rd : ℝ) ^ (we.length - p.1) * ((n : ℝ) * (Rn : ℝ)) ^ p.1 *
          (flagVal W u₀ u₁ v₀ v₁ f1 * flagVal W u₀ u₁ v₀ v₁ f2 * wp) := by ring
      rw [hcomm]; congr 1
      unfold flagVal
      exact flagVal_mul_flagVal_mul hr2 hc2 hr3 hc3
        (fun i₂ j₂ => flagProd W u₀ u₁ i₂ v₀ v₁ j₂ f1)
        (fun i₃ j₃ => flagProd W u₀ u₁ i₃ v₀ v₁ j₃ f2) u₀ v₀ wp
    have hswap : ∀ {ι : Type} [Fintype ι] (M : List (ℕ × List (ℕ × ℕ))) (g : ι → ℕ × List (ℕ × ℕ) → ℝ),
        (∑ x : ι, (M.map (g x)).sum) = (M.map fun p => ∑ x : ι, g x p).sum := by
      intro ι _ M g; induction M with
      | nil => simp
      | cons a as iha => simp [Finset.sum_add_distrib, iha]
    simp_rw [hfv]
    have hstep1 : ∀ (g : Fin n → Fin n → Fin n → Fin n → ℕ × List (ℕ × ℕ) → ℝ),
        (if mr then
          ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, ((sublistsWithLen we).map (g u₀ u₀ v₀ v₀)).sum
                         else ∑ v₀ : Fin n, ∑ v₁ : Fin n, ((sublistsWithLen we).map (g u₀ u₀ v₀ v₁)).sum)
         else
          ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, ((sublistsWithLen we).map (g u₀ u₁ v₀ v₀)).sum
                         else ∑ v₀ : Fin n, ∑ v₁ : Fin n, ((sublistsWithLen we).map (g u₀ u₁ v₀ v₁)).sum)) =
        ((sublistsWithLen we).map fun p =>
          if mr then
            ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, g u₀ u₀ v₀ v₀ p
                           else ∑ v₀ : Fin n, ∑ v₁ : Fin n, g u₀ u₀ v₀ v₁ p)
          else
            ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, g u₀ u₁ v₀ v₀ p
                           else ∑ v₀ : Fin n, ∑ v₁ : Fin n, g u₀ u₁ v₀ v₁ p)).sum := by
      intro g; cases mr <;> cases mc <;> simp only [Bool.false_eq_true, ↓reduceIte, hswap]
    rw [hstep1 Fsub]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    dsimp only [Fsub]
    have hpsub : ∀ e ∈ p.2, e ∈ we := (sublistsWithLen_len we p hp).2.2
    have hfac : ∀ (G : Fin n → Fin n → Fin n → Fin n → ℝ) (c : ℝ),
        (if mr then ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, c * G u₀ u₀ v₀ v₀
                                   else ∑ v₀ : Fin n, ∑ v₁ : Fin n, c * G u₀ u₀ v₀ v₁)
         else ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, c * G u₀ u₁ v₀ v₀
                                   else ∑ v₀ : Fin n, ∑ v₁ : Fin n, c * G u₀ u₁ v₀ v₁)) =
        c * (if mr then ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, G u₀ u₀ v₀ v₀
                                       else ∑ v₀ : Fin n, ∑ v₁ : Fin n, G u₀ u₀ v₀ v₁)
             else ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, G u₀ u₁ v₀ v₀
                                       else ∑ v₀ : Fin n, ∑ v₁ : Fin n, G u₀ u₁ v₀ v₁)) := by
      intro G c; cases mr <;> cases mc <;> simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]
    rw [hfac (Gsub p)]; congr 1
    let body (u₀ u₁ i₂ i₃ v₀ v₁ j₂ j₃ : Fin n) : ℝ :=
      flagProd W u₀ u₁ i₂ v₀ v₁ j₂ f1 * flagProd W u₀ u₁ i₃ v₀ v₁ j₃ f2 *
        (p.2.map fun e => W (if e.1 = 0 then u₀ else u₁) (if e.2 = 0 then v₀ else v₁)).prod
    let colSum (u₀ u₁ i₂ i₃ : Fin n) : ℝ :=
      if mc then
        ∑ v₀ : Fin n, (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₀ j₂ j₃ else body u₀ u₁ i₂ i₃ v₀ v₀ j₂ v₀)
                       else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₀ v₀ j₃ else body u₀ u₁ i₂ i₃ v₀ v₀ v₀ v₀))
      else
        ∑ v₀ : Fin n, ∑ v₁ : Fin n,
          (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₁ j₂ j₃ else body u₀ u₁ i₂ i₃ v₀ v₁ j₂ v₀)
           else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₁ v₀ j₃ else body u₀ u₁ i₂ i₃ v₀ v₁ v₀ v₀))
    have hcomm_rc :
        (if mr then
          ∑ u₀ : Fin n, (if mc then ∑ v₀ : Fin n, Gsub p u₀ u₀ v₀ v₀ else ∑ v₀ : Fin n, ∑ v₁ : Fin n, Gsub p u₀ u₀ v₀ v₁)
         else
          ∑ u₀ : Fin n, ∑ u₁ : Fin n, (if mc then ∑ v₀ : Fin n, Gsub p u₀ u₁ v₀ v₀ else ∑ v₀ : Fin n, ∑ v₁ : Fin n, Gsub p u₀ u₁ v₀ v₁)) =
        (if mr then
          ∑ u₀ : Fin n, (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n, colSum u₀ u₀ i₂ i₃ else colSum u₀ u₀ i₂ u₀)
                         else (if hr3 then ∑ i₃ : Fin n, colSum u₀ u₀ u₀ i₃ else colSum u₀ u₀ u₀ u₀))
         else
          ∑ u₀ : Fin n, ∑ u₁ : Fin n,
            (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n, colSum u₀ u₁ i₂ i₃ else colSum u₀ u₁ i₂ u₀)
             else (if hr3 then ∑ i₃ : Fin n, colSum u₀ u₁ u₀ i₃ else colSum u₀ u₁ u₀ u₀))) := by
      have hswap_inner : ∀ u₀ u₁ : Fin n,
          (if mc then ∑ v₀ : Fin n,
            (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n,
              (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₀ j₂ j₃ else body u₀ u₁ i₂ i₃ v₀ v₀ j₂ v₀)
               else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₀ v₀ j₃ else body u₀ u₁ i₂ i₃ v₀ v₀ v₀ v₀))
              else (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ u₀ v₀ v₀ j₂ j₃ else body u₀ u₁ i₂ u₀ v₀ v₀ j₂ v₀)
                    else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ u₀ v₀ v₀ v₀ j₃ else body u₀ u₁ i₂ u₀ v₀ v₀ v₀ v₀)))
             else (if hr3 then ∑ i₃ : Fin n,
              (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ i₃ v₀ v₀ j₂ j₃ else body u₀ u₁ u₀ i₃ v₀ v₀ j₂ v₀)
               else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ i₃ v₀ v₀ v₀ j₃ else body u₀ u₁ u₀ i₃ v₀ v₀ v₀ v₀))
              else (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ u₀ v₀ v₀ j₂ j₃ else body u₀ u₁ u₀ u₀ v₀ v₀ j₂ v₀)
                    else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ u₀ v₀ v₀ v₀ j₃ else body u₀ u₁ u₀ u₀ v₀ v₀ v₀ v₀))))
           else ∑ v₀ : Fin n, ∑ v₁ : Fin n,
            (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n,
              (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₁ j₂ j₃ else body u₀ u₁ i₂ i₃ v₀ v₁ j₂ v₀)
               else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ i₃ v₀ v₁ v₀ j₃ else body u₀ u₁ i₂ i₃ v₀ v₁ v₀ v₀))
              else (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ u₀ v₀ v₁ j₂ j₃ else body u₀ u₁ i₂ u₀ v₀ v₁ j₂ v₀)
                    else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ i₂ u₀ v₀ v₁ v₀ j₃ else body u₀ u₁ i₂ u₀ v₀ v₁ v₀ v₀)))
             else (if hr3 then ∑ i₃ : Fin n,
              (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ i₃ v₀ v₁ j₂ j₃ else body u₀ u₁ u₀ i₃ v₀ v₁ j₂ v₀)
               else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ i₃ v₀ v₁ v₀ j₃ else body u₀ u₁ u₀ i₃ v₀ v₁ v₀ v₀))
              else (if hc2 then ∑ j₂ : Fin n, (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ u₀ v₀ v₁ j₂ j₃ else body u₀ u₁ u₀ u₀ v₀ v₁ j₂ v₀)
                    else (if hc3 then ∑ j₃ : Fin n, body u₀ u₁ u₀ u₀ v₀ v₁ v₀ j₃ else body u₀ u₁ u₀ u₀ v₀ v₁ v₀ v₀))))) =
          (if hr2 then ∑ i₂ : Fin n, (if hr3 then ∑ i₃ : Fin n, colSum u₀ u₁ i₂ i₃ else colSum u₀ u₁ i₂ u₀)
           else (if hr3 then ∑ i₃ : Fin n, colSum u₀ u₁ u₀ i₃ else colSum u₀ u₁ u₀ u₀)) := by
        intro u₀ u₁
        have h21 : ∀ G : Fin n → Fin n → Fin n → ℝ, ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ a, ∑ b, G a b c := fun G => by
          symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have h12 : ∀ G : Fin n → Fin n → Fin n → ℝ, ∑ a, ∑ b, ∑ c, G a b c = ∑ b, ∑ c, ∑ a, G a b c := fun G => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        dsimp only [colSum]
        cases mc <;> cases hr2 <;> cases hr3 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact h21 _
        · exact h21 _
        · exact (h21 (fun v₀ v₁ i₂ => ∑ i₃, _)).trans (Finset.sum_congr rfl fun _ _ => h21 _)
        · exact Finset.sum_comm
        · exact Finset.sum_comm
        · exact h12 _
      dsimp only [Gsub]
      cases mr <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ => hswap_inner u₀ u₁
      · refine Finset.sum_congr rfl fun u₀ _ => hswap_inner u₀ u₀
    rw [hcomm_rc, rowSum_eq_fin_sum mr hr2 hr3 colSum]
    unfold evalM
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [colSum]
    rw [rowSum_eq_fin_sum mc hc2 hc3 (fun v₀ v₁ j₂ j₃ =>
      let tr := pickR mr hr2 hr3 u; body tr.1 tr.2.1 tr.2.2.1 tr.2.2.2 v₀ v₁ j₂ j₃)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← list_edge_prod_eq_mat_prod hnr4 hnc4 W u v (mkEdges p.2) (hsub_b p.2 hpsub)]
    dsimp only [body, mkEdges]
    simp only [List.map_append, List.prod_append, List.map_map]
    set tr := pickR mr hr2 hr3 u
    set tc := pickR mc hc2 hc3 v
    have hm1 : flagProd W tr.1 tr.2.1 tr.2.2.1 tc.1 tc.2.1 tc.2.2.1 f1 =
        (f1.map ((fun e : ℕ × ℕ => if h : e.1 < nr ∧ e.2 < nc then W (u ⟨e.1, h.1⟩) (v ⟨e.2, h.2⟩) else 1) ∘
          fun e => (rmap mr hr2 (e / 3), rmap mc hc2 (e % 3)))).prod := by
      unfold flagProd; congr 1
      refine List.map_congr_left fun e he => ?_
      have hb := hf1_b e he
      have he9 := hf1 e he
      simp only [Function.comp_apply, dif_pos hb]
      congr 1
      · rcases (show e / 3 = 0 ∨ e / 3 = 1 ∨ e / 3 = 2 by omega) with h | h | h
        · simp only [h, pick3]; exact (pickR_rmap_0 mr hr2 hr3 u).symm
        · simp only [h, pick3]; exact (pickR_rmap_1 mr hr2 hr3 u).symm
        · have hhr2 : hr2 = true := List.any_eq_true.mpr ⟨e, he, by simp [h]⟩
          simp only [h, pick3]; exact (pickR_rmap_2 mr hr2 hr3 hhr2 u).symm
      · rcases (show e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 by omega) with h | h | h
        · simp only [h, pick3]; exact (pickR_rmap_0 mc hc2 hc3 v).symm
        · simp only [h, pick3]; exact (pickR_rmap_1 mc hc2 hc3 v).symm
        · have hhc2 : hc2 = true := List.any_eq_true.mpr ⟨e, he, by simp [h]⟩
          simp only [h, pick3]; exact (pickR_rmap_2 mc hc2 hc3 hhc2 v).symm
    have hm2 : flagProd W tr.1 tr.2.1 tr.2.2.2 tc.1 tc.2.1 tc.2.2.2 f2 =
        (f2.map ((fun e : ℕ × ℕ => if h : e.1 < nr ∧ e.2 < nc then W (u ⟨e.1, h.1⟩) (v ⟨e.2, h.2⟩) else 1) ∘
          fun e => (rmap mr hr2 (shiftE e).1, rmap mc hc2 (shiftE e).2))).prod := by
      unfold flagProd; congr 1
      refine List.map_congr_left fun e he => ?_
      have hb := hf2_b e he
      have he9 := hf2 e he
      simp only [Function.comp_apply, dif_pos hb]
      congr 1
      · rcases (show e / 3 = 0 ∨ e / 3 = 1 ∨ e / 3 = 2 by omega) with h | h | h
        · simp only [h, pick3, shiftE]; exact (pickR_rmap_0 mr hr2 hr3 u).symm
        · simp only [h, pick3, shiftE]; exact (pickR_rmap_1 mr hr2 hr3 u).symm
        · have hhr3 : hr3 = true := List.any_eq_true.mpr ⟨e, he, by simp [h]⟩
          simp only [h, pick3, shiftE]; exact (pickR_rmap_3 mr hr2 hr3 hhr3 u).symm
      · rcases (show e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 by omega) with h | h | h
        · simp only [h, pick3, shiftE]; exact (pickR_rmap_0 mc hc2 hc3 v).symm
        · simp only [h, pick3, shiftE]; exact (pickR_rmap_1 mc hc2 hc3 v).symm
        · have hhc3 : hc3 = true := List.any_eq_true.mpr ⟨e, he, by simp [h]⟩
          simp only [h, pick3, shiftE]; exact (pickR_rmap_3 mc hc2 hc3 hhc3 v).symm
    have hm3 : (p.2.map fun e => W (if e.1 = 0 then tr.1 else tr.2.1) (if e.2 = 0 then tc.1 else tc.2.1)).prod =
        (p.2.map ((fun e : ℕ × ℕ => if h : e.1 < nr ∧ e.2 < nc then W (u ⟨e.1, h.1⟩) (v ⟨e.2, h.2⟩) else 1) ∘
          fun e => (rmap mr hr2 e.1, rmap mc hc2 e.2))).prod := by
      congr 1
      refine List.map_congr_left fun e he => ?_
      have he2 := hwe e (hpsub e he)
      have hb : rmap mr hr2 e.1 < nr ∧ rmap mc hc2 e.2 < nc :=
        hsub_b p.2 hpsub (rmap mr hr2 e.1, rmap mc hc2 e.2)
          (by dsimp [mkEdges]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
      simp only [Function.comp_apply, dif_pos hb]
      congr 1
      · rcases (show e.1 = 0 ∨ e.1 = 1 by omega) with h | h
        · simp only [h, ↓reduceIte]; exact (pickR_rmap_0 mr hr2 hr3 u).symm
        · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact (pickR_rmap_1 mr hr2 hr3 u).symm
      · rcases (show e.2 = 0 ∨ e.2 = 1 by omega) with h | h
        · simp only [h, ↓reduceIte]; exact (pickR_rmap_0 mc hc2 hc3 v).symm
        · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact (pickR_rmap_1 mc hc2 hc3 v).symm
    rw [hm1, hm2, hm3]
  have hsubs : ∀ (S : List (ℕ × List (ℕ × ℕ))) (out : List (ℤ × ℕ × ℕ × ℕ)),
      (∀ p ∈ S, p.1 ≤ we.length ∧ ∀ e ∈ p.2, e ∈ we) →
      pairRedsSubs mr mc hr2 hc2 nr nc sgn Mbase S = some out →
      (∀ x ∈ out, x.2.2.2 < 23) ∧
      (out.map fun x => (x.1 : ℝ) * ((Rn ^ x.2.1 * Rd ^ (we.length - x.2.1) * n ^ (x.2.2.1 + x.2.1) : ℕ) : ℝ) *
        avgCanon Z x.2.2.2).sum =
      (sgn : ℝ) * (S.map fun p =>
        (Rd : ℝ) ^ (we.length - p.1) * ((n : ℝ) * (Rn : ℝ)) ^ p.1 *
        avgM Z (fun (i : Fin nr) (j : Fin nc) => (Mat4.ofEdges (mkEdges p.2)).get ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)).sum := by
    intro S
    induction S with
    | nil =>
      intro out _ h
      unfold pairRedsSubs at h; cases Option.some.inj h; simp
    | cons p ps ih =>
      intro out hS h
      rcases p with ⟨d, sub⟩
      have hp := hS (d, sub) (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, q.1 ≤ we.length ∧ ∀ e ∈ q.2, e ∈ we := fun q hq => hS q (List.mem_cons_of_mem _ hq)
      have hsnd := Mat4.reduce4_sound hZ hnorm hnr4 hnc4 (Mat4.ofEdges (mkEdges sub))
        (mat4_ofEdges_bound (mkEdges sub) (hsub_b sub hp.2))
      rw [← Mat4.reduce4Fast_eq] at hsnd
      unfold pairRedsSubs at h
      cases hr : (addWeights mr mc hr2 hc2 Mbase sub).reduce4Fast nr nc with
      | none =>
        rw [hr] at h
        rw [hM_eq sub] at hr
        rw [hr] at hsnd
        rcases ih out hps h with ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        simp only [List.map_cons, List.sum_cons, hsnd, mul_zero, zero_add, h2]
      | some ni =>
        rcases ni with ⟨niso, idx⟩
        rw [hr] at h
        rw [hM_eq sub] at hr
        rw [hr] at hsnd
        dsimp only at h hsnd
        by_cases hidx : idx < 23
        · rw [if_pos hidx] at h
          cases htl : pairRedsSubs mr mc hr2 hc2 nr nc sgn Mbase ps with
          | none => rw [htl] at h; cases h
          | some tl =>
            rw [htl] at h; cases Option.some.inj h
            rcases ih tl hps htl with ⟨h1, h2⟩
            refine ⟨fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'; exact hidx; exact h1 x hx', ?_⟩
            simp only [List.map_cons, List.sum_cons, h2, mul_add]
            congr 1
            rw [(hsnd hidx).2]
            push_cast; rw [pow_add, mul_pow]; ring
        · rw [if_neg hidx] at h; cases h
  unfold pairRedsOne at hred; simp only [seqMat4_eq] at hred
  rcases hsubs (sublistsWithLen we) reds (fun p hp => ⟨(sublistsWithLen_len we p hp).1, (sublistsWithLen_len we p hp).2.2⟩) hred with ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, hW_expand Z, hW_expand Zᵀ]
  have havg_list : ∀ (S : List (ℕ × List (ℕ × ℕ))) (f g : ℕ × List (ℕ × ℕ) → ℝ),
      ((S.map f).sum + (S.map g).sum) / 2 = (S.map fun p => (f p + g p) / 2).sum := by
    intro S f g; induction S with | nil => simp | cons a as iha => simp only [List.map_cons, List.sum_cons]; linarith
  rw [havg_list]; congr 1; congr 1
  refine List.map_congr_left fun p _ => ?_
  unfold avgM; ring

lemma pairReds_sound {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) (Rn Rd : ℕ)
    (we : List (ℕ × ℕ)) (hwe : ∀ e ∈ we, e.1 < 2 ∧ e.2 < 2)
    (f1 f2 : List ℕ) (hf1 : ∀ e ∈ f1, e < 9) (hf2 : ∀ e ∈ f2, e < 9)
    (reds : List (ℤ × ℕ × ℕ × ℕ)) (hred : pairReds we f1 f2 = some reds) :
    (∀ x ∈ reds, x.2.2.2 < 23) ∧
    (reds.map fun x => (x.1 : ℝ) * ((Rn ^ x.2.1 * Rd ^ (we.length - x.2.1) * n ^ (x.2.2.1 + x.2.1) : ℕ) : ℝ) *
      avgCanon Z x.2.2.2).sum =
    pairAvg Z Rn Rd we f1 f2 := by
  unfold pairReds at hred; simp only [sBool_eq] at hred
  cases h00 : pairRedsOne we f1 f2 (hasR2 f1) (hasC2 f1) (hasR2 f2) (hasC2 f2) false false with
  | none => rw [h00] at hred; cases hred
  | some r00 =>
    rw [h00] at hred
    cases h01 : pairRedsOne we f1 f2 (hasR2 f1) (hasC2 f1) (hasR2 f2) (hasC2 f2) false true with
    | none => rw [h01] at hred; cases hred
    | some r01 =>
      rw [h01] at hred
      cases h10 : pairRedsOne we f1 f2 (hasR2 f1) (hasC2 f1) (hasR2 f2) (hasC2 f2) true false with
      | none => rw [h10] at hred; cases hred
      | some r10 =>
        rw [h10] at hred
        cases h11 : pairRedsOne we f1 f2 (hasR2 f1) (hasC2 f1) (hasR2 f2) (hasC2 f2) true true with
        | none => rw [h11] at hred; cases hred
        | some r11 =>
          rw [h11] at hred; cases Option.some.inj hred
          have s00 := pairRedsOne_sound hZ hnorm Rn Rd we hwe f1 f2 hf1 hf2 false false r00 h00
          have s01 := pairRedsOne_sound hZ hnorm Rn Rd we hwe f1 f2 hf1 hf2 false true r01 h01
          have s10 := pairRedsOne_sound hZ hnorm Rn Rd we hwe f1 f2 hf1 hf2 true false r10 h10
          have s11 := pairRedsOne_sound hZ hnorm Rn Rd we hwe f1 f2 hf1 hf2 true true r11 h11
          refine ⟨fun x hx => by
            simp only [List.mem_append] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · exact s00.1 x hx
            · exact s01.1 x hx
            · exact s10.1 x hx
            · exact s11.1 x hx, ?_⟩
          simp only [List.map_append, List.sum_append, s00.2, s01.2, s10.2, s11.2]
          have hie : ∀ W : Matrix (Fin n) (Fin n) ℝ,
              pairRaw W Rn Rd we f1 f2 =
              (∑ u₀ : Fin n, ∑ u₁ : Fin n, ∑ v₀ : Fin n, ∑ v₁ : Fin n,
                wFactor W Rn Rd u₀ u₁ v₀ v₁ we * flagVal W u₀ u₁ v₀ v₁ f1 * flagVal W u₀ u₁ v₀ v₁ f2) -
              (∑ u₀ : Fin n, ∑ u₁ : Fin n, ∑ v₀ : Fin n,
                wFactor W Rn Rd u₀ u₁ v₀ v₀ we * flagVal W u₀ u₁ v₀ v₀ f1 * flagVal W u₀ u₁ v₀ v₀ f2) -
              (∑ u₀ : Fin n, ∑ v₀ : Fin n, ∑ v₁ : Fin n,
                wFactor W Rn Rd u₀ u₀ v₀ v₁ we * flagVal W u₀ u₀ v₀ v₁ f1 * flagVal W u₀ u₀ v₀ v₁ f2) +
              (∑ u₀ : Fin n, ∑ v₀ : Fin n,
                wFactor W Rn Rd u₀ u₀ v₀ v₀ we * flagVal W u₀ u₀ v₀ v₀ f1 * flagVal W u₀ u₀ v₀ v₀ f2) := by
            intro W
            unfold pairRaw
            rw [sum_distinct_pair (fun u₀ u₁ => ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀,
              wFactor W Rn Rd u₀ u₁ v₀ v₁ we * flagVal W u₀ u₁ v₀ v₁ f1 * flagVal W u₀ u₁ v₀ v₁ f2)]
            simp_rw [sum_distinct_pair (fun v₀ v₁ =>
              wFactor W Rn Rd _ _ v₀ v₁ we * flagVal W _ _ v₀ v₁ f1 * flagVal W _ _ v₀ v₁ f2),
              Finset.sum_sub_distrib]
            ring
          unfold pairAvg
          rw [hie Z, hie Zᵀ]
          simp only [show (false == true) = false by decide, show (true == false) = false by decide,
                     Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Int.cast_one, Int.cast_neg]
          ring

/-! ### 4b. Sorted sparse row peeling and shared-reduction batch evaluator -/

def isSortedFrom (lo hi : ℕ) : List (ℕ × ℤ) → Bool
  | [] => true
  | (k, _) :: t => decide (lo ≤ k) && decide (k < hi) && isSortedFrom (k + 1) hi t

def rowVal (p : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (k, v) :: t => if k == p then v else rowVal p t

def rowHeadVal (p : ℕ) : List (ℕ × ℤ) → ℤ
  | (k, v) :: _ => if k == p then v else 0
  | [] => 0

def rowDropLe (p : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | (k, v) :: t => if k ≤ p then t else (k, v) :: t
  | [] => []

def rowDropLt (lo : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (k, v) :: t => if k < lo then rowDropLt lo t else (k, v) :: t

private lemma rowVal_eq_zero_of_lt {lo hi p : ℕ} {r : List (ℕ × ℤ)}
    (hs : isSortedFrom lo hi r = true) (hlt : p < lo) : rowVal p r = 0 := by
  induction r generalizing lo with
  | nil => rfl
  | cons kv t ih =>
    rcases kv with ⟨k, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold rowVal
    have hne : (k == p) = false := beq_false_of_ne (by omega)
    rw [hne]; exact ih hs.2 (by omega)

private lemma rowHeadVal_eq_rowVal {p hi : ℕ} {r : List (ℕ × ℤ)}
    (hs : isSortedFrom p hi r = true) : rowHeadVal p r = rowVal p r := by
  cases r with
  | nil => rfl
  | cons kv t =>
    rcases kv with ⟨k, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold rowHeadVal rowVal
    by_cases hkp : k = p
    · subst hkp; simp
    · have hne : (k == p) = false := beq_false_of_ne hkp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact (rowVal_eq_zero_of_lt hs.2 (by omega)).symm

private lemma rowDropLe_spec {p hi : ℕ} {r : List (ℕ × ℤ)}
    (hs : isSortedFrom p hi r = true) :
    isSortedFrom (p + 1) hi (rowDropLe p r) = true ∧
    ∀ x, p + 1 ≤ x → rowVal x (rowDropLe p r) = rowVal x r := by
  cases r with
  | nil => simp [isSortedFrom, rowDropLe]
  | cons kv t =>
    rcases kv with ⟨k, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    dsimp only [rowDropLe]
    by_cases hle : k ≤ p
    · rw [if_pos hle]
      have hkp : k = p := by omega
      subst hkp
      refine ⟨hs.2, fun x hx => ?_⟩
      dsimp only [rowVal]
      have hne : (k == x) = false := beq_false_of_ne (by omega)
      simp [hne]
    · rw [if_neg hle]
      refine ⟨?_, fun _ _ => rfl⟩
      unfold isSortedFrom
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, hs.1.2⟩, hs.2⟩

private lemma rowDropLt_spec {lo₁ lo₂ hi : ℕ} {r : List (ℕ × ℤ)}
    (hs : isSortedFrom lo₁ hi r = true) :
    isSortedFrom lo₂ hi (rowDropLt lo₂ r) = true ∧
    ∀ x, lo₂ ≤ x → rowVal x (rowDropLt lo₂ r) = rowVal x r := by
  induction r generalizing lo₁ with
  | nil => simp [isSortedFrom, rowDropLt]
  | cons kv t ih =>
    rcases kv with ⟨k, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    dsimp only [rowDropLt]
    by_cases hlt : k < lo₂
    · rw [if_pos hlt]
      rcases ih hs.2 with ⟨h1, h2⟩
      refine ⟨h1, fun x hx => ?_⟩
      rw [h2 x hx]; dsimp only [rowVal]
      have hne : (k == x) = false := beq_false_of_ne (by omega)
      simp [hne]
    · rw [if_neg hlt]
      refine ⟨?_, fun _ _ => rfl⟩
      unfold isSortedFrom
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, hs.1.2⟩, hs.2⟩

private lemma row_sum_eq_range {nf : ℕ} {r : List (ℕ × ℤ)}
    (hs : isSortedFrom 0 nf r = true) (F : ℕ → ℝ) :
    (r.map fun kv => (kv.2 : ℝ) * F kv.1).sum =
    ∑ p ∈ Finset.range nf, (rowVal p r : ℝ) * F p := by
  have hgen : ∀ (lo : ℕ) (L : List (ℕ × ℤ)), isSortedFrom lo nf L = true →
      (L.map fun kv => (kv.2 : ℝ) * F kv.1).sum =
      ∑ p ∈ Finset.Ico lo nf, (rowVal p L : ℝ) * F p := by
    intro lo L
    induction L generalizing lo with
    | nil =>
      intro _; simp only [List.map_nil, List.sum_nil]
      symm; exact Finset.sum_eq_zero fun p _ => by simp [rowVal]
    | cons kv t ih =>
      intro hL
      rcases kv with ⟨k, v⟩
      unfold isSortedFrom at hL
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
      simp only [List.map_cons, List.sum_cons, ih (k + 1) hL.2]
      have hsplit : Finset.Ico lo nf = Finset.Ico lo k ∪ ({k} ∪ Finset.Ico (k + 1) nf) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega),
          Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega),
          Finset.sum_singleton]
      have hzero : ∑ p ∈ Finset.Ico lo k, (rowVal p ((k, v) :: t) : ℝ) * F p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpk : p < k := (Finset.mem_Ico.mp hp).2
        have hne : (k == p) = false := beq_false_of_ne (by omega)
        have hv0 : rowVal p ((k, v) :: t) = 0 := by
          dsimp only [rowVal]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact rowVal_eq_zero_of_lt hL.2 (by omega)
        rw [hv0]; simp
      have htail : ∑ p ∈ Finset.Ico (k + 1) nf, (rowVal p ((k, v) :: t) : ℝ) * F p =
          ∑ p ∈ Finset.Ico (k + 1) nf, (rowVal p t : ℝ) * F p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hkp : k + 1 ≤ p := (Finset.mem_Ico.mp hp).1
        have hne : (k == p) = false := beq_false_of_ne (by omega)
        dsimp only [rowVal]; simp [hne]
      rw [hzero, zero_add, htail]; dsimp only [rowVal]; simp
  simpa [Nat.Ico_zero_eq_range] using hgen 0 r hs

def gramDot (p q : ℕ) : List (List (ℕ × ℤ)) → List (List (ℕ × ℤ)) → ℤ → ℤ
  | r1 :: rs1, r2 :: rs2, acc =>
    let v1 := rowHeadVal p r1
    let v2 := rowHeadVal q r2
    if v1 == 0 || v2 == 0 then gramDot p q rs1 rs2 acc
    else sInt (acc + v1 * v2) fun acc' => gramDot p q rs1 rs2 acc'
  | _, _, acc => acc

def gramDotSpec (p q : ℕ) (rows : List (List (ℕ × ℤ))) : ℤ :=
  (rows.map fun r => rowVal p r * rowVal q r).sum

private lemma gramDot_eq (p q nf : ℕ) (rows pRows qRows : List (List (ℕ × ℤ)))
    (hp : List.Forall₂ (fun r rp => isSortedFrom p nf rp = true ∧ ∀ x, p ≤ x → rowVal x rp = rowVal x r) rows pRows)
    (hq : List.Forall₂ (fun r rq => isSortedFrom q nf rq = true ∧ ∀ x, q ≤ x → rowVal x rq = rowVal x r) rows qRows)
    (acc : ℤ) :
    gramDot p q pRows qRows acc = acc + gramDotSpec p q rows := by
  induction hp generalizing qRows acc with
  | nil => cases hq; simp [gramDot, gramDotSpec]
  | @cons r rp rs rps h1 _ ih =>
    cases hq with
    | @cons _ rq _ rqs h2 hqt =>
      unfold gramDot gramDotSpec
      simp only [List.map_cons, List.sum_cons]
      have hv1 : rowHeadVal p rp = rowVal p r := (rowHeadVal_eq_rowVal h1.1).trans (h1.2 p le_rfl)
      have hv2 : rowHeadVal q rq = rowVal q r := (rowHeadVal_eq_rowVal h2.1).trans (h2.2 q le_rfl)
      rw [hv1, hv2]
      by_cases hz : rowVal p r = 0 ∨ rowVal q r = 0
      · have hb : (rowVal p r == 0 || rowVal q r == 0) = true := by
          rcases hz with h | h <;> simp [h]
        rw [if_pos hb, ih rqs hqt acc]
        rcases hz with h | h <;> simp [h, gramDotSpec]
      · push Not at hz
        have hb : (rowVal p r == 0 || rowVal q r == 0) = false := by
          simp [beq_false_of_ne hz.1, beq_false_of_ne hz.2]
        rw [if_neg (by rw [hb]; decide), sInt_eq, ih rqs hqt]
        unfold gramDotSpec; ring

def peelDropRows (q : ℕ) : List (List (ℕ × ℤ)) → List (List (ℕ × ℤ))
  | [] => []
  | r :: rs => rowDropLe q r :: peelDropRows q rs

def seqRowList {α : Type} : List (List (ℕ × ℤ)) → (List (List (ℕ × ℤ)) → α) → α
  | [], k => k []
  | r :: rs, k =>
    match r with
    | [] => seqRowList rs fun rs' => k ([] :: rs')
    | (k0, v0) :: t => sNat k0 fun k0' => seqRowList rs fun rs' => k (((k0', v0) :: t) :: rs')

private lemma seqRowList_eq {α : Type} (rs : List (List (ℕ × ℤ))) (k : List (List (ℕ × ℤ)) → α) :
    seqRowList rs k = k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => exact ih _
    | cons kv t => rcases kv with ⟨k0, v0⟩; simp only [seqRowList, sNat_eq]; exact ih _

private lemma peelDropRows_eq_map (q : ℕ) (rs : List (List (ℕ × ℤ))) :
    peelDropRows q rs = rs.map (rowDropLe q) := by
  induction rs with | nil => rfl | cons r rs ih => simp [peelDropRows, ih]

def applyReds (n Rn Rd nw : ℕ) (mult : ℤ) : List (ℤ × ℕ × ℕ × ℕ) → Vec23 → Vec23
  | [], acc => acc
  | (sgn, d, niso, idx) :: rs, acc =>
    let sc : ℤ := ((Rn ^ d * Rd ^ (nw - d) * n ^ (niso + d) : ℕ) : ℤ)
    seqVec23 (acc.addAt idx (mult * sgn * sc)) fun acc' =>
      applyReds n Rn Rd nw mult rs acc'

private lemma applyReds_eval {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (Rn Rd nw : ℕ) (mult : ℤ)
    (reds : List (ℤ × ℕ × ℕ × ℕ)) (hreds : ∀ x ∈ reds, x.2.2.2 < 23) (acc : Vec23) :
    (applyReds n Rn Rd nw mult reds acc).eval Z =
    acc.eval Z + (mult : ℝ) * (reds.map fun x =>
      (x.1 : ℝ) * ((Rn ^ x.2.1 * Rd ^ (nw - x.2.1) * n ^ (x.2.2.1 + x.2.1) : ℕ) : ℝ) *
      avgCanon Z x.2.2.2).sum := by
  induction reds generalizing acc with
  | nil => simp [applyReds]
  | cons x rs ih =>
    rcases x with ⟨sgn, d, niso, idx⟩
    have hidx : idx < 23 := hreds _ (List.mem_cons_self ..)
    have hrs : ∀ y ∈ rs, y.2.2.2 < 23 := fun y hy => hreds y (List.mem_cons_of_mem _ hy)
    simp only [applyReds, seqVec23_eq, List.map_cons, List.sum_cons]
    rw [ih hrs, Vec23.eval_addAt Z acc hidx]
    push_cast; ring

structure BatchItem where
  n : ℕ
  Rn : ℕ
  Rd : ℕ
  rows : List (List (ℕ × ℤ))

structure BatchState where
  n : ℕ
  Rn : ℕ
  Rd : ℕ
  pRows : List (List (ℕ × ℤ))
  qRows : List (List (ℕ × ℤ))
  acc : Vec23

def seqReds {α : Type} : List (ℤ × ℕ × ℕ × ℕ) → (List (ℤ × ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | (sgn, d, niso, idx) :: rs, k =>
    sInt sgn fun sgn' => sNat d fun d' => sNat niso fun niso' => sNat idx fun idx' =>
    seqReds rs fun rs' => k ((sgn', d', niso', idx') :: rs')

private lemma seqReds_eq {α : Type} (rs : List (ℤ × ℕ × ℕ × ℕ)) (k : List (ℤ × ℕ × ℕ × ℕ) → α) :
    seqReds rs k = k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons x rs ih =>
    rcases x with ⟨sgn, d, niso, idx⟩
    simp only [seqReds, sInt_eq, sNat_eq]
    exact ih _

def seqNatList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => seqNatList xs fun xs' => k (x :: xs')

private lemma seqNatList_eq {α : Type} (L : List ℕ) (k : List ℕ → α) : seqNatList L k = k L := by
  induction L generalizing k with
  | nil => rfl
  | cons x xs ih => exact ih _

def seqBatch {α : Type} : List BatchState → (List BatchState → α) → α
  | [], k => k []
  | ⟨n, Rn, Rd, pR, qR, acc⟩ :: ss, k =>
    seqVec23 acc fun a' =>
    seqRowList pR fun pr' =>
    seqRowList qR fun qr' =>
    seqBatch ss fun ss' =>
    k (⟨n, Rn, Rd, pr', qr', a'⟩ :: ss')

private lemma seqBatch_eq {α : Type} (st : List BatchState) (k : List BatchState → α) :
    seqBatch st k = k st := by
  induction st generalizing k with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨n, Rn, Rd, pr, qr, a⟩
    simp only [seqBatch, seqVec23_eq, seqRowList_eq]
    exact ih _

def applyBatchReds (nw p q : ℕ) (reds : List (ℤ × ℕ × ℕ × ℕ)) : List BatchState → List BatchState
  | [] => []
  | ⟨n, Rn, Rd, pR, qR, acc⟩ :: ss =>
    sInt (gramDot p q pR qR 0) fun g =>
    let acc' := if g == 0 then acc else
      sInt (if p == q then g else 2 * g) fun mult =>
        applyReds n Rn Rd nw mult reds acc
    let qRows' := peelDropRows q qR
    ⟨n, Rn, Rd, pR, qRows', acc'⟩ :: applyBatchReds nw p q reds ss

def skipBatchQ (q : ℕ) : List BatchState → List BatchState
  | [] => []
  | ⟨n, Rn, Rd, pR, qR, acc⟩ :: ss =>
    ⟨n, Rn, Rd, pR, peelDropRows q qR, acc⟩ :: skipBatchQ q ss

def anyGramNz (p q : ℕ) : List BatchState → Bool
  | [] => false
  | s :: ss => (gramDot p q s.pRows s.qRows 0 != 0) || anyGramNz p q ss

def evalBatchInner (we : List (ℕ × ℕ)) (flags : Array (List ℕ)) (f1 : List ℕ) (p : ℕ) :
    ℕ → ℕ → List BatchState → Option (List BatchState)
  | 0, _, st => some st
  | rem + 1, q, st =>
    if anyGramNz p q st then
      match pairReds we f1 (flags.getD q []) with
      | none => none
      | some reds =>
        seqReds reds fun reds' =>
        seqBatch (applyBatchReds we.length p q reds' st) fun st' =>
        sNat (q + 1) fun q' => evalBatchInner we flags f1 p rem q' st'
    else
      seqBatch (skipBatchQ q st) fun st' =>
      sNat (q + 1) fun q' => evalBatchInner we flags f1 p rem q' st'

def advanceBatchP (p : ℕ) : List BatchState → List BatchState
  | [] => []
  | ⟨n, Rn, Rd, pR, _, acc⟩ :: ss =>
    let pRows' := peelDropRows p pR
    ⟨n, Rn, Rd, pRows', pRows', acc⟩ :: advanceBatchP p ss

def evalBatchOuter (we : List (ℕ × ℕ)) (flags : Array (List ℕ)) :
    ℕ → ℕ → List BatchState → Option (List BatchState)
  | 0, _, st => some st
  | rem + 1, p, st =>
    seqNatList (flags.getD p []) fun f1 =>
    match evalBatchInner we flags f1 p (flags.size - p) p st with
    | none => none
    | some st' =>
      seqBatch (advanceBatchP p st') fun st'' =>
      sNat (p + 1) fun p' => evalBatchOuter we flags rem p' st''

def evalBlockBatch (we : List (ℕ × ℕ)) (flags : Array (List ℕ)) (items : List BatchItem) (lo hi : ℕ) :
    Option (List Vec23) :=
  let init : List BatchState := items.map fun it =>
    let pr := it.rows.map (rowDropLt lo)
    ⟨it.n, it.Rn, it.Rd, pr, pr, Vec23.zero⟩
  seqBatch init fun init' =>
    match evalBatchOuter we flags (hi - lo) lo init' with
    | none => none
    | some st => some (st.map fun s => s.acc)

private lemma applyBatchReds_eq_map (nw p q : ℕ) (reds : List (ℤ × ℕ × ℕ × ℕ)) (st : List BatchState) :
    applyBatchReds nw p q reds st = st.map fun s =>
      let g := gramDot p q s.pRows s.qRows 0
      let acc' := if g == 0 then s.acc else applyReds s.n s.Rn s.Rd nw (if p == q then g else 2 * g) reds s.acc
      { s with qRows := s.qRows.map (rowDropLe q), acc := acc' } := by
  induction st with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨n, Rn, Rd, pR, qR, acc⟩
    simp only [applyBatchReds, sInt_eq, peelDropRows_eq_map, List.map_cons, ih]

private lemma skipBatchQ_eq_map (q : ℕ) (st : List BatchState) :
    skipBatchQ q st = st.map fun s => { s with qRows := s.qRows.map (rowDropLe q) } := by
  induction st with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨n, Rn, Rd, pR, qR, acc⟩
    simp only [skipBatchQ, peelDropRows_eq_map, List.map_cons, ih]

private lemma advanceBatchP_eq_map (p : ℕ) (st : List BatchState) :
    advanceBatchP p st = st.map fun s =>
      let pr' := s.pRows.map (rowDropLe p)
      { s with pRows := pr', qRows := pr' } := by
  induction st with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨n, Rn, Rd, pR, qR, acc⟩
    simp only [advanceBatchP, peelDropRows_eq_map, List.map_cons, ih]

private lemma anyGramNz_false_get (p q : ℕ) (st : List BatchState) (h : anyGramNz p q st = false)
    (k : ℕ) (hk : k < st.length) : gramDot p q st[k].pRows st[k].qRows 0 = 0 := by
  induction st generalizing k with
  | nil => cases hk
  | cons s ss ih =>
    unfold anyGramNz at h
    have h' := Bool.or_eq_false_iff.mp h
    cases k with
    | zero => simpa using h'.1
    | succ k' => exact ih h'.2 k' (by simpa using hk)

private lemma evalBatchInner_spec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1)
    (we : List (ℕ × ℕ)) (hwe : ∀ e ∈ we, e.1 < 2 ∧ e.2 < 2)
    (flags : Array (List ℕ)) (hflags : ∀ i < flags.size, ∀ e ∈ flags.getD i [], e < 9)
    (p : ℕ) (hp_lt : p < flags.size) (k : ℕ) (Rn Rd : ℕ) (rows : List (List (ℕ × ℤ))) :
    ∀ (rem q : ℕ) (st stOut : List BatchState),
      q + rem ≤ flags.size → (hk : k < st.length) →
      (st[k]'hk).n = n → (st[k]'hk).Rn = Rn → (st[k]'hk).Rd = Rd →
      List.Forall₂ (fun r rp => isSortedFrom p flags.size rp = true ∧ ∀ x, p ≤ x → rowVal x rp = rowVal x r) rows (st[k]'hk).pRows →
      List.Forall₂ (fun r rq => isSortedFrom q flags.size rq = true ∧ ∀ x, q ≤ x → rowVal x rq = rowVal x r) rows (st[k]'hk).qRows →
      evalBatchInner we flags (flags.getD p []) p rem q st = some stOut →
      ∃ (hko : k < stOut.length), (stOut[k]'hko).n = n ∧ (stOut[k]'hko).Rn = Rn ∧ (stOut[k]'hko).Rd = Rd ∧
      (stOut[k]'hko).pRows = (st[k]'hk).pRows ∧
      (stOut[k]'hko).acc.eval Z = (st[k]'hk).acc.eval Z +
        ∑ q' ∈ Finset.Ico q (q + rem),
          ((if p = q' then (1 : ℤ) else 2) * gramDotSpec p q' rows : ℝ) *
            pairAvg Z Rn Rd we (flags.getD p []) (flags.getD q' []) := by
  intro rem
  induction rem with
  | zero =>
    intro q st stOut _ hk hn hRn hRd _ _ hev
    unfold evalBatchInner at hev; cases Option.some.inj hev
    exact ⟨hk, hn, hRn, hRd, rfl, by simp⟩
  | succ rem ih =>
    intro q st stOut hqrem hk hn hRn hRd hpF hqF hev
    have hIco : Finset.Ico q (q + (rem + 1)) = insert q (Finset.Ico (q + 1) (q + 1 + rem)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hq_notin : q ∉ Finset.Ico (q + 1) (q + 1 + rem) := by simp
    have hqF_next : List.Forall₂ (fun r rq => isSortedFrom (q + 1) flags.size rq = true ∧ ∀ x, q + 1 ≤ x → rowVal x rq = rowVal x r)
        rows ((st[k]'hk).qRows.map (rowDropLe q)) := by
      rw [List.forall₂_map_right_iff]
      refine hqF.imp fun r rq h => ?_
      rcases rowDropLe_spec h.1 with ⟨h1, h2⟩
      exact ⟨h1, fun x hx => (h2 x hx).trans (h.2 x (by omega))⟩
    have hg_eq : gramDot p q (st[k]'hk).pRows (st[k]'hk).qRows 0 = gramDotSpec p q rows := by
      simpa using gramDot_eq p q flags.size rows (st[k]'hk).pRows (st[k]'hk).qRows hpF hqF 0
    unfold evalBatchInner at hev
    by_cases hnz : anyGramNz p q st = true
    · rw [if_pos hnz] at hev
      cases hr : pairReds we (flags.getD p []) (flags.getD q []) with
      | none => rw [hr] at hev; cases hev
      | some reds =>
        rw [hr] at hev; dsimp only at hev; rw [seqReds_eq, seqBatch_eq, sNat_eq] at hev
        set st1 := applyBatchReds we.length p q reds st
        have hst1_len : st1.length = st.length := by dsimp [st1]; rw [applyBatchReds_eq_map, List.length_map]
        have hk1 : k < st1.length := hst1_len ▸ hk
        have hst1_k : st1[k]'hk1 =
            let g := gramDot p q (st[k]'hk).pRows (st[k]'hk).qRows 0
            let acc' := if g == 0 then (st[k]'hk).acc else applyReds (st[k]'hk).n (st[k]'hk).Rn (st[k]'hk).Rd we.length (if p == q then g else 2 * g) reds (st[k]'hk).acc
            { st[k]'hk with qRows := (st[k]'hk).qRows.map (rowDropLe q), acc := acc' } := by
          dsimp [st1]; simp [applyBatchReds_eq_map]
        rcases ih (q + 1) st1 stOut (by omega) hk1
          (by rw [hst1_k]; exact hn) (by rw [hst1_k]; exact hRn) (by rw [hst1_k]; exact hRd)
          (by rw [hst1_k]; exact hpF) (by rw [hst1_k]; exact hqF_next) hev
          with ⟨hko, ho_n, ho_Rn, ho_Rd, ho_pR, ho_acc⟩
        refine ⟨hko, ho_n, ho_Rn, ho_Rd, ?_, ?_⟩
        · rw [ho_pR, hst1_k]
        · rw [ho_acc, hIco, Finset.sum_insert hq_notin, hst1_k]
          dsimp only
          rw [hg_eq, hn, hRn, hRd]
          by_cases hg0 : gramDotSpec p q rows = 0
          · simp [hg0]
          · have hbeq : (gramDotSpec p q rows == 0) = false := beq_false_of_ne hg0
            rw [if_neg (by rw [hbeq]; decide)]
            have hsnd := pairReds_sound hZ hnorm Rn Rd we hwe (flags.getD p []) (flags.getD q [])
              (hflags p hp_lt) (hflags q (by omega)) reds hr
            rw [applyReds_eval Z Rn Rd we.length _ reds hsnd.1 (st[k]'hk).acc, hsnd.2]
            have hite : ((if p == q then gramDotSpec p q rows else 2 * gramDotSpec p q rows : ℤ) : ℝ) =
                ((if p = q then (1 : ℤ) else 2) * gramDotSpec p q rows : ℝ) := by
              by_cases hpq : p = q <;> simp [hpq]
            rw [hite]; ring
    · have hnzF : anyGramNz p q st = false := Bool.eq_false_iff.mpr hnz
      rw [if_neg hnz, seqBatch_eq, sNat_eq] at hev
      have hg0 : gramDotSpec p q rows = 0 := hg_eq.symm.trans (anyGramNz_false_get p q st hnzF k hk)
      set st1 := skipBatchQ q st
      have hst1_len : st1.length = st.length := by dsimp [st1]; rw [skipBatchQ_eq_map, List.length_map]
      have hk1 : k < st1.length := hst1_len ▸ hk
      have hst1_k : st1[k]'hk1 = { st[k]'hk with qRows := (st[k]'hk).qRows.map (rowDropLe q) } := by
        dsimp [st1]; simp [skipBatchQ_eq_map]
      rcases ih (q + 1) st1 stOut (by omega) hk1
        (by rw [hst1_k]; exact hn) (by rw [hst1_k]; exact hRn) (by rw [hst1_k]; exact hRd)
        (by rw [hst1_k]; exact hpF) (by rw [hst1_k]; exact hqF_next) hev
        with ⟨hko, ho_n, ho_Rn, ho_Rd, ho_pR, ho_acc⟩
      refine ⟨hko, ho_n, ho_Rn, ho_Rd, ?_, ?_⟩
      · rw [ho_pR, hst1_k]
      · rw [ho_acc, hIco, Finset.sum_insert hq_notin, hst1_k, hg0]
        simp

private lemma evalBatchOuter_spec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1)
    (we : List (ℕ × ℕ)) (hwe : ∀ e ∈ we, e.1 < 2 ∧ e.2 < 2)
    (flags : Array (List ℕ)) (hflags : ∀ i < flags.size, ∀ e ∈ flags.getD i [], e < 9)
    (k : ℕ) (Rn Rd : ℕ) (rows : List (List (ℕ × ℤ))) :
    ∀ (rem p : ℕ) (st stOut : List BatchState),
      p + rem ≤ flags.size → (hk : k < st.length) →
      (st[k]'hk).n = n → (st[k]'hk).Rn = Rn → (st[k]'hk).Rd = Rd → (st[k]'hk).qRows = (st[k]'hk).pRows →
      List.Forall₂ (fun r rp => isSortedFrom p flags.size rp = true ∧ ∀ x, p ≤ x → rowVal x rp = rowVal x r) rows (st[k]'hk).pRows →
      evalBatchOuter we flags rem p st = some stOut →
      ∃ (hko : k < stOut.length),
      (stOut[k]'hko).acc.eval Z = (st[k]'hk).acc.eval Z +
        ∑ p' ∈ Finset.Ico p (p + rem), ∑ q' ∈ Finset.Ico p' flags.size,
          ((if p' = q' then (1 : ℤ) else 2) * gramDotSpec p' q' rows : ℝ) *
            pairAvg Z Rn Rd we (flags.getD p' []) (flags.getD q' []) := by
  intro rem
  induction rem with
  | zero =>
    intro p st stOut _ hk _ _ _ _ _ hev
    unfold evalBatchOuter at hev; cases Option.some.inj hev
    exact ⟨hk, by simp⟩
  | succ rem ih =>
    intro p st stOut hprem hk hn hRn hRd hqp hpF hev
    have hIco : Finset.Ico p (p + (rem + 1)) = insert p (Finset.Ico (p + 1) (p + 1 + rem)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hp_notin : p ∉ Finset.Ico (p + 1) (p + 1 + rem) := by simp
    unfold evalBatchOuter at hev; rw [seqNatList_eq] at hev
    cases hin : evalBatchInner we flags (flags.getD p []) p (flags.size - p) p st with
    | none => rw [hin] at hev; cases hev
    | some st' =>
      rw [hin] at hev; dsimp only at hev; rw [seqBatch_eq, sNat_eq] at hev
      rcases evalBatchInner_spec hZ hnorm we hwe flags hflags p (by omega) k Rn Rd rows
        (flags.size - p) p st st' (by omega) hk hn hRn hRd hpF (hqp ▸ hpF) hin
        with ⟨hk1, h1_n, h1_Rn, h1_Rd, h1_pR, h1_acc⟩
      set st2 := advanceBatchP p st'
      have hst2_len : st2.length = st'.length := by dsimp [st2]; rw [advanceBatchP_eq_map, List.length_map]
      have hk2 : k < st2.length := hst2_len ▸ hk1
      have hst2_k : st2[k]'hk2 = let pr' := (st'[k]'hk1).pRows.map (rowDropLe p); { st'[k]'hk1 with pRows := pr', qRows := pr' } := by
        dsimp [st2]; simp [advanceBatchP_eq_map]
      have hpF_next : List.Forall₂ (fun r rp => isSortedFrom (p + 1) flags.size rp = true ∧ ∀ x, p + 1 ≤ x → rowVal x rp = rowVal x r)
          rows (st2[k]'hk2).pRows := by
        rw [hst2_k]; dsimp only
        rw [h1_pR, List.forall₂_map_right_iff]
        refine hpF.imp fun r rp h => ?_
        rcases rowDropLe_spec h.1 with ⟨ha, hb⟩
        exact ⟨ha, fun x hx => (hb x hx).trans (h.2 x (by omega))⟩
      rcases ih (p + 1) st2 stOut (by omega) hk2
        (by rw [hst2_k]; exact h1_n) (by rw [hst2_k]; exact h1_Rn) (by rw [hst2_k]; exact h1_Rd)
        (by rw [hst2_k]) hpF_next hev with ⟨hko, h2_acc⟩
      refine ⟨hko, ?_⟩
      rw [h2_acc, hst2_k]; dsimp only
      rw [h1_acc, show p + (flags.size - p) = flags.size by omega, hIco, Finset.sum_insert hp_notin]; ring

lemma evalBlockBatch_sound {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1)
    (we : List (ℕ × ℕ)) (hwe : ∀ e ∈ we, e.1 < 2 ∧ e.2 < 2)
    (flags : Array (List ℕ)) (hflags : ∀ i < flags.size, ∀ e ∈ flags.getD i [], e < 9)
    (items : List BatchItem) (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ flags.size)
    (out : List Vec23) (hev : evalBlockBatch we flags items lo hi = some out)
    (k : ℕ) (hk : k < items.length) (hn : items[k].n = n)
    (hsorted : ∀ r ∈ items[k].rows, isSortedFrom 0 flags.size r = true) :
    (out.getD k Vec23.zero).eval Z =
      ∑ p ∈ Finset.Ico lo hi, ∑ q ∈ Finset.Ico p flags.size,
        ((if p = q then (1 : ℤ) else 2) * gramDotSpec p q items[k].rows : ℝ) *
          pairAvg Z items[k].Rn items[k].Rd we (flags.getD p []) (flags.getD q []) := by
  unfold evalBlockBatch at hev; dsimp only at hev; rw [seqBatch_eq] at hev
  set init : List BatchState := items.map fun it =>
    let pr := it.rows.map (rowDropLt lo)
    ⟨it.n, it.Rn, it.Rd, pr, pr, Vec23.zero⟩
  cases ho : evalBatchOuter we flags (hi - lo) lo init with
  | none => rw [ho] at hev; cases hev
  | some stOut =>
    rw [ho] at hev; cases Option.some.inj hev
    have hk_init : k < init.length := by simp [init, hk]
    have hinit_k : init[k]'hk_init =
        ⟨items[k].n, items[k].Rn, items[k].Rd, items[k].rows.map (rowDropLt lo), items[k].rows.map (rowDropLt lo), Vec23.zero⟩ := by
      simp [init]
    have hpF : List.Forall₂ (fun r rp => isSortedFrom lo flags.size rp = true ∧ ∀ x, lo ≤ x → rowVal x rp = rowVal x r)
        items[k].rows (init[k]'hk_init).pRows := by
      rw [hinit_k]; dsimp only
      rw [List.forall₂_map_right_iff, List.forall₂_same]
      intro r hr; exact rowDropLt_spec (hsorted r hr)
    rcases evalBatchOuter_spec hZ hnorm we hwe flags hflags k items[k].Rn items[k].Rd items[k].rows
      (hi - lo) lo init stOut (by omega) hk_init (by rw [hinit_k]; exact hn)
      (by rw [hinit_k]) (by rw [hinit_k]) (by rw [hinit_k]) hpF ho with ⟨hko, hspec⟩
    have hget : (stOut.map fun s => s.acc).getD k Vec23.zero = (stOut[k]'hko).acc := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hko])]; simp
    rw [hget, hspec, hinit_k]; dsimp only
    rw [Vec23.eval_zero, zero_add, show lo + (hi - lo) = hi by omega]

private lemma sum_symm_range (nf : ℕ) (F : ℕ → ℕ → ℝ) (hsym : ∀ p q, F p q = F q p) :
    ∑ p ∈ Finset.range nf, ∑ q ∈ Finset.range nf, F p q =
    ∑ p ∈ Finset.range nf, ∑ q ∈ Finset.Ico p nf, (if p = q then (1 : ℝ) else 2) * F p q := by
  have h1 : ∀ p ∈ Finset.range nf,
      ∑ q ∈ Finset.range nf, F p q =
      (∑ q ∈ Finset.range p, F p q) + F p p + ∑ q ∈ Finset.Ico (p + 1) nf, F p q := by
    intro p hp
    have hpn : p < nf := Finset.mem_range.mp hp
    have hsp : Finset.range nf = Finset.range p ∪ ({p} ∪ Finset.Ico (p + 1) nf) := by
      ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_union (by rw [Finset.disjoint_left]; intro q a b; simp at a b; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro q a b; simp at a b; omega),
        Finset.sum_singleton, add_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hlt_eq_gt : ∑ p ∈ Finset.range nf, ∑ q ∈ Finset.range p, F p q =
      ∑ p ∈ Finset.range nf, ∑ q ∈ Finset.Ico (p + 1) nf, F p q := by
    have hbij : ∑ p ∈ Finset.range nf, ∑ q ∈ Finset.range p, F p q =
        ∑ q ∈ Finset.range nf, ∑ p ∈ Finset.Ico (q + 1) nf, F p q := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
        (fun x hx => by
          rcases x with ⟨a, b⟩
          rcases Finset.mem_sigma.mp hx with ⟨h1, h2⟩
          dsimp only at h1 h2
          rw [Finset.mem_range] at h1 h2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩)
        (fun a _ b _ h => by
          cases a; cases b; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun y hy => by
          rcases Finset.mem_sigma.mp hy with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2
          exact ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h2.2, Finset.mem_range.mpr h2.1⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hsym q p
  rw [hlt_eq_gt]
  have hrhs : ∀ p ∈ Finset.range nf,
      ∑ q ∈ Finset.Ico p nf, (if p = q then (1 : ℝ) else 2) * F p q =
      F p p + (∑ q ∈ Finset.Ico (p + 1) nf, F p q) + ∑ q ∈ Finset.Ico (p + 1) nf, F p q := by
    intro p hp
    have hpn : p < nf := Finset.mem_range.mp hp
    have hsp : Finset.Ico p nf = insert p (Finset.Ico (p + 1) nf) := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), if_pos rfl, one_mul]
    have h2 : ∑ q ∈ Finset.Ico (p + 1) nf, (if p = q then (1 : ℝ) else 2) * F p q =
        ∑ q ∈ Finset.Ico (p + 1) nf, 2 * F p q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have := (Finset.mem_Ico.mp hq).1; rw [if_neg (by omega)]
    rw [h2, ← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl hrhs, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

lemma sosRaw_avg_eq_sum {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (Rn Rd : ℕ)
    (we : List (ℕ × ℕ)) (flags : Array (List ℕ)) (rows : List (List (ℕ × ℤ)))
    (hsorted : ∀ r ∈ rows, isSortedFrom 0 flags.size r = true) :
    (sosRaw Z Rn Rd we flags rows + sosRaw Zᵀ Rn Rd we flags rows) / 2 =
    ∑ p ∈ Finset.Ico 0 flags.size, ∑ q ∈ Finset.Ico p flags.size,
      ((if p = q then (1 : ℤ) else 2) * gramDotSpec p q rows : ℝ) *
        pairAvg Z Rn Rd we (flags.getD p []) (flags.getD q []) := by
  have hswap4 : ∀ (G : Fin n → Fin n → Fin n → Fin n → ℕ → ℝ),
      (∑ u₀ : Fin n, ∑ u₁ ∈ Finset.univ.erase u₀, ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀,
        ∑ i ∈ Finset.range flags.size, G u₀ u₁ v₀ v₁ i) =
      ∑ i ∈ Finset.range flags.size, ∑ u₀ : Fin n, ∑ u₁ ∈ Finset.univ.erase u₀,
        ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀, G u₀ u₁ v₀ v₁ i := by
    intro G
    have h3 : ∀ u₀ : Fin n,
        (∑ u₁ ∈ Finset.univ.erase u₀, ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀,
          ∑ i ∈ Finset.range flags.size, G u₀ u₁ v₀ v₁ i) =
        ∑ i ∈ Finset.range flags.size, ∑ u₁ ∈ Finset.univ.erase u₀,
          ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀, G u₀ u₁ v₀ v₁ i := by
      intro u₀
      have h2 : ∀ u₁ : Fin n,
          (∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀, ∑ i ∈ Finset.range flags.size, G u₀ u₁ v₀ v₁ i) =
          ∑ i ∈ Finset.range flags.size, ∑ v₀ : Fin n, ∑ v₁ ∈ Finset.univ.erase v₀, G u₀ u₁ v₀ v₁ i := by
        intro u₁
        have h1 : ∀ v₀ : Fin n,
            (∑ v₁ ∈ Finset.univ.erase v₀, ∑ i ∈ Finset.range flags.size, G u₀ u₁ v₀ v₁ i) =
            ∑ i ∈ Finset.range flags.size, ∑ v₁ ∈ Finset.univ.erase v₀, G u₀ u₁ v₀ v₁ i :=
          fun _ => Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm
      simp_rw [h2]; exact Finset.sum_comm
    simp_rw [h3]; exact Finset.sum_comm
  have hraw : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      sosRaw W Rn Rd we flags rows =
      ∑ p ∈ Finset.range flags.size, ∑ q ∈ Finset.range flags.size,
        (gramDotSpec p q rows : ℝ) * pairRaw W Rn Rd we (flags.getD p []) (flags.getD q []) := by
    intro W
    unfold sosRaw
    have hinner : ∀ u₀ u₁ v₀ v₁ : Fin n,
        wFactor W Rn Rd u₀ u₁ v₀ v₁ we *
          (rows.map fun row =>
            ((row.map fun kv => (kv.2 : ℝ) * flagVal W u₀ u₁ v₀ v₁ (flags.getD kv.1 [])).sum) ^ 2).sum =
        ∑ p ∈ Finset.range flags.size, ∑ q ∈ Finset.range flags.size,
          (gramDotSpec p q rows : ℝ) *
            (wFactor W Rn Rd u₀ u₁ v₀ v₁ we * flagVal W u₀ u₁ v₀ v₁ (flags.getD p []) *
              flagVal W u₀ u₁ v₀ v₁ (flags.getD q [])) := by
      intro u₀ u₁ v₀ v₁
      have hsq : ∀ row ∈ rows,
          ((row.map fun kv => (kv.2 : ℝ) * flagVal W u₀ u₁ v₀ v₁ (flags.getD kv.1 [])).sum) ^ 2 =
          ∑ p ∈ Finset.range flags.size, ∑ q ∈ Finset.range flags.size,
            ((rowVal p row * rowVal q row : ℤ) : ℝ) *
              (flagVal W u₀ u₁ v₀ v₁ (flags.getD p []) * flagVal W u₀ u₁ v₀ v₁ (flags.getD q [])) := by
        intro row hrow
        rw [row_sum_eq_range (hsorted row hrow) (fun p => flagVal W u₀ u₁ v₀ v₁ (flags.getD p [])), sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by push_cast; ring
      have hlist_sum : (rows.map fun row =>
          ((row.map fun kv => (kv.2 : ℝ) * flagVal W u₀ u₁ v₀ v₁ (flags.getD kv.1 [])).sum) ^ 2).sum =
          ∑ p ∈ Finset.range flags.size, ∑ q ∈ Finset.range flags.size,
            (gramDotSpec p q rows : ℝ) *
              (flagVal W u₀ u₁ v₀ v₁ (flags.getD p []) * flagVal W u₀ u₁ v₀ v₁ (flags.getD q [])) := by
        rw [List.map_congr_left hsq]
        have hswapL : ∀ (M : List (List (ℕ × ℤ))),
            (M.map fun row => ∑ p ∈ Finset.range flags.size, ∑ q ∈ Finset.range flags.size,
              ((rowVal p row * rowVal q row : ℤ) : ℝ) *
                (flagVal W u₀ u₁ v₀ v₁ (flags.getD p []) * flagVal W u₀ u₁ v₀ v₁ (flags.getD q []))).sum =
            ∑ p ∈ Finset.range flags.size, ∑ q ∈ Finset.range flags.size,
              ((M.map fun row => rowVal p row * rowVal q row).sum : ℤ) *
                (flagVal W u₀ u₁ v₀ v₁ (flags.getD p []) * flagVal W u₀ u₁ v₀ v₁ (flags.getD q [])) := by
          intro M; induction M with
          | nil => simp
          | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul, Finset.sum_add_distrib]
        exact hswapL rows
      rw [hlist_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hinner]
    rw [hswap4]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hswap4]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold pairRaw; simp_rw [← Finset.mul_sum]
  rw [hraw Z, hraw Zᵀ, ← Finset.sum_add_distrib, Finset.sum_div]
  have havg_term : ∀ p ∈ Finset.range flags.size,
      ((∑ q ∈ Finset.range flags.size, (gramDotSpec p q rows : ℝ) * pairRaw Z Rn Rd we (flags.getD p []) (flags.getD q [])) +
       (∑ q ∈ Finset.range flags.size, (gramDotSpec p q rows : ℝ) * pairRaw Zᵀ Rn Rd we (flags.getD p []) (flags.getD q []))) / 2 =
      ∑ q ∈ Finset.range flags.size, (gramDotSpec p q rows : ℝ) * pairAvg Z Rn Rd we (flags.getD p []) (flags.getD q []) := by
    intro p _
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => by unfold pairAvg; ring
  rw [Finset.sum_congr rfl havg_term]
  have hsym : ∀ p q,
      (gramDotSpec p q rows : ℝ) * pairAvg Z Rn Rd we (flags.getD p []) (flags.getD q []) =
      (gramDotSpec q p rows : ℝ) * pairAvg Z Rn Rd we (flags.getD q []) (flags.getD p []) := by
    intro p q
    have hg : gramDotSpec p q rows = gramDotSpec q p rows := by
      unfold gramDotSpec; congr 1; refine List.map_congr_left fun r _ => mul_comm _ _
    have hp : ∀ W : Matrix (Fin n) (Fin n) ℝ,
        pairRaw W Rn Rd we (flags.getD p []) (flags.getD q []) =
        pairRaw W Rn Rd we (flags.getD q []) (flags.getD p []) := by
      intro W; unfold pairRaw
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
        Finset.sum_congr rfl fun v₀ _ => Finset.sum_congr rfl fun v₁ _ => by ring
    unfold pairAvg; rw [hg, hp Z, hp Zᵀ]
  rw [sum_symm_range flags.size _ hsym, Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p = q <;> simp [hpq, mul_assoc]

/-! ### 4c. The 12 balanced shared-reduction batch targets (`n = 4..21`) -/

def certOf (n : ℕ) : CertData :=
  match n with
  | 4 => cert_4 | 5 => cert_5 | 6 => cert_6 | 7 => cert_7 | 8 => cert_8 | 9 => cert_9
  | 10 => cert_10 | 11 => cert_11 | 12 => cert_12 | 13 => cert_13 | 14 => cert_14
  | 15 => cert_15 | 16 => cert_16 | 17 => cert_17 | 18 => cert_18 | 19 => cert_19
  | 20 => cert_20 | _ => cert_21

def uFullItems : List BatchItem :=
  [cert_4, cert_5, cert_6, cert_7].map fun c => ⟨c.n, c.R_num, c.R_den, c.uRows⟩

def uCoreItems : List BatchItem :=
  [cert_8, cert_9, cert_10, cert_11, cert_12, cert_13, cert_14,
   cert_15, cert_16, cert_17, cert_18, cert_19, cert_20, cert_21].map fun c => ⟨c.n, c.R_num, c.R_den, c.uRows⟩

def w11Items : List BatchItem :=
  [cert_4, cert_5, cert_6, cert_7, cert_8, cert_9, cert_10, cert_11, cert_12,
   cert_13, cert_14, cert_15, cert_16, cert_17, cert_18, cert_19, cert_20, cert_21].map fun c =>
    ⟨c.n, c.R_num, c.R_den, c.w11Rows⟩

def w01Items : List BatchItem :=
  [cert_4, cert_5, cert_6, cert_7, cert_8, cert_9, cert_10, cert_11, cert_12,
   cert_13, cert_14, cert_15, cert_16, cert_17, cert_18, cert_19, cert_20, cert_21].map fun c =>
    ⟨c.n, c.R_num, c.R_den, c.w01Rows⟩

private def uFullTgt_0 : List Vec23 := [⟨21480505116,0,0,0,58331342782,0,0,0,55809687924,0,-254485153556,0,0,0,-577120626220,0,118706094864,0,52849411258,0,612936338414,171799809744,0⟩,⟨-212078634,0,0,0,2376407772,0,0,0,322264492,0,4123581726,0,0,0,-1848001600,0,-21161528242,0,1167520070,0,-493119448,13861153158,0⟩,⟨5186692,0,0,0,1984784,0,0,0,6606008,0,2421750,0,0,0,-54935532,0,-18998672,0,11751614,0,42098324,10012896,0⟩,⟨2213732,0,0,0,821388,0,0,0,2502344,0,2048572,0,0,0,-20200210,0,-11421832,0,7682394,0,13612364,6726978,0⟩]
private def uFullTgt_1 : List Vec23 := [⟨133618413698,0,0,0,160990948398,0,0,0,156732327180,0,127987368444,0,0,0,-761267968624,0,-760919804584,0,400030115930,0,528050667770,-105986859728,0⟩,⟨368610106,0,0,0,6638039692,0,0,0,435881176,0,11820206034,0,0,0,-3298875840,0,-49868664120,0,3636848352,0,2821722308,28364106050,0⟩,⟨425294,0,0,0,27069822,0,0,0,103982,0,51389314,0,0,0,-2203682,0,-215913068,0,10487636,0,6364096,118677456,0⟩,⟨338712,0,0,0,11309172,0,0,0,199696,0,21613068,0,0,0,-2094112,0,-95585024,0,5161122,0,6436684,51618734,0⟩]
private def uFullTgt_2 : List Vec23 := [⟨-2601776610,-10833068314,-50304910274,-24444191350,-159854013396,-171454158452,513949333678,170430786372,35019118698,7642503186,-7311573080,57897139108,-306695851824,48226919208,-40076744650,-20185419798,534999481376,538528126790,-131140979992,-648983380522,20615123813,0,-234760360016⟩,⟨412788240,-20448580,554664842,501287922,37568040,-3814798190,308509158,51147582,213357470,38394202,703476864,-2449234802,-1297454116,-321263596,753697214,-1862054218,-490080198,14854090988,-35106450,3264135556,-422436,0,-10469799996⟩,⟨139300,2510464,-56222784,-16333456,383922,80397261,141750452,5918492,1209754,-23476008,-18432,146005258,205911244,82240204,-2916736,112824660,-1807092,-916885700,61374,-560063086,13181972,0,754167142⟩,⟨13236,289842,-13466276,-5119224,497216,20292359,37300248,514650,371974,-4386696,2208,36262914,49290768,19699256,-1672900,27454082,-2005120,-225866340,274684,-131690984,5955345,0,181763692⟩]
private def uFullTgt_3 : List Vec23 := [⟨9676844656,-12619870576,78517855932,-71895012542,0,84470077330,241474421396,175052863752,11227980738,7989026778,0,-124529031444,-177846353786,-63865147712,-108363793196,-6364906952,0,47727415916,0,-116562698232,123297759024,0,-163341285389⟩,⟨38538810,-62827662,517643340,872443600,0,1057399406,287656956,-6224334,-97528270,82208252,0,2157064826,-1552374592,482390020,47664866,-2057518208,0,-10927973308,0,-3252430076,2122256686,0,10986056044⟩,⟨71032,6775086,-135407285,-37348282,0,129376834,110396544,6187360,3197636,-49888398,0,293005602,300866094,77573428,-9829372,198039784,0,-1092506760,0,-450545574,17538364,0,633780483⟩,⟨10096,778328,-28784402,-9841902,0,34401394,29598634,699298,1222892,-10850300,0,66320418,69844924,19798144,-4068642,47854774,0,-275174090,0,-116632204,8383422,0,169113968⟩]
private def uFullTgt_4 : List Vec23 := [⟨29030533968,-759594316,-8652322613,-9146084798,0,131207741704,-126576350920,-171437384436,-22274718738,-10438014270,0,34667600312,107018341070,-77170473484,-34317215458,8859152267,0,-317955200332,0,339028637300,125782497115,0,-34761641451⟩,⟨115616430,-35441718,207176018,158011392,0,193488818,-1022892110,21488372,-82829686,2622238,0,-949100436,-1308516256,-1011383116,-88165534,-112403022,0,3528188428,0,3075669700,960658806,0,-2561135740⟩,⟨213096,2037264,-52342339,-20558890,0,93742095,50231882,123084,2869334,7035636,0,45120072,6553438,320910,-14588120,70610072,0,-223033226,0,-42184910,12823192,0,94268113⟩,⟨30288,315436,-11610488,-3690464,0,22055009,10589692,63360,922420,599404,0,10227946,3202616,-466140,-3801608,16031112,0,-57020090,0,-10336438,4539705,0,24568982⟩]
private def uFullTgt_5 : List Vec23 := [⟨0,24193280478,5174944315,150097387802,0,-9986435270,-610027492730,-205937762200,-17238880002,-4500468510,0,-51316220336,204598233948,13212922044,71308974468,-29825292557,0,140706133698,0,753494546358,27515360916,0,32111116488⟩,⟨0,108336584,-483153000,-1001334166,0,760382142,1465806452,-371548192,-12484426,-35596592,0,-718189612,1809422356,-186085968,-294587522,2646769408,0,1420379148,0,1006737908,627589032,0,-4090256764⟩,⟨0,1880050,6498020,-3850696,0,53671814,27978274,661020,725932,13503990,0,-10506572,-39629880,-3264090,-4526934,15307268,0,-146790210,0,-2300286,5403840,0,102827590⟩,⟨0,1818806,-4262226,67494,0,14012690,4490914,171148,49284,1710384,0,3262402,-7093476,-867948,-486156,6277800,0,-28933296,0,6160210,607764,0,12230442⟩]
private def uCoreTgt_0 : List Vec23 := [⟨2715,0,0,0,-16454,0,0,0,428,0,10960,0,0,0,-15872,0,-872,0,9586,0,10276,8424,0⟩,⟨232676,0,0,0,-1031236,0,0,0,344058,0,1758840,0,0,0,-2174800,0,-3531140,0,1087014,0,2143480,3407516,0⟩,⟨314767,0,0,0,-514920,0,0,0,439928,0,1976734,0,0,0,-2955280,0,-6483766,0,1708708,0,2360030,3716352,0⟩,⟨339246,0,0,0,-255748,0,0,0,439924,0,1930430,0,0,0,-3150144,0,-7795436,0,2060072,0,2778068,3508184,0⟩,⟨201527,0,0,0,-57500,0,0,0,181540,0,925378,0,0,0,-1557014,0,-3939584,0,1237988,0,1687650,1653538,0⟩,⟨150650,0,0,0,-14086,0,0,0,125640,0,710638,0,0,0,-1164084,0,-3248920,0,986282,0,1584262,1547506,0⟩,⟨110310,0,0,0,5596,0,0,0,94938,0,565620,0,0,0,-865830,0,-2646820,0,774374,0,1391923,1322104,0⟩,⟨72949,0,0,0,-45780,0,0,0,78156,0,456028,0,0,0,-592680,0,-2114868,0,576696,0,1222515,1089502,0⟩,⟨57341,0,0,0,8586,0,0,0,56566,0,382720,0,0,0,-475069,0,-1726212,0,461144,0,974599,913160,0⟩,⟨36128,0,0,0,-20058,0,0,0,42934,0,313942,0,0,0,-254530,0,-1356146,0,335748,0,798864,766036,0⟩,⟨33249,0,0,0,4752,0,0,0,37320,0,261158,0,0,0,-274115,0,-1122200,0,279286,0,645883,650180,0⟩,⟨25302,0,0,0,-3122,0,0,0,32960,0,227122,0,0,0,-222374,0,-877292,0,223016,0,566350,629194,0⟩,⟨18988,0,0,0,-760,0,0,0,25520,0,183226,0,0,0,-172579,0,-788310,0,181342,0,510401,575850,0⟩,⟨14200,0,0,0,828,0,0,0,18626,0,146182,0,0,0,-141174,0,-668850,0,145544,0,446786,514518,0⟩]
private def uCoreTgt_1 : List Vec23 := [⟨-234,8413,-92288,-7360,-3246,122374,-3364,-19464,1664,-14880,-2648,211466,24774,-3478,-497,109100,9192,-684338,-164,44212,34635,-15156,315384⟩,⟨-27300,561492,-6600326,-826608,-56602,10287745,-218760,-872628,244680,-1381530,-110386,15434640,2432516,999124,-414776,8838550,-21832,-53406662,29428,-54718,3098423,-902064,25099322⟩,⟨-1272,387408,-4831980,-771826,190268,8898797,-598252,-638760,162464,-1126862,-138830,11828804,2126094,1287606,-590673,7470915,-344140,-42852832,-11880,-856116,3511133,-825600,20786560⟩,⟨9372,279706,-3490226,-665784,276098,7406519,-775832,-455730,92762,-911334,-178802,9171434,1836770,1360816,-548118,6125106,-473740,-34586300,-16254,-1131576,3468363,-868700,17345164⟩,⟨13226,86093,-1031400,-166238,142852,2616774,-320414,-244370,21504,-350186,-138588,3016388,766680,872368,-118756,1933505,-143090,-11546474,-23830,-1075664,1301461,-521118,6244493⟩,⟨4990,52968,-614992,-105792,103074,1774723,-186840,-187014,13278,-247230,-92694,2009166,527482,635952,-45984,1250450,-118232,-7904328,-7830,-820644,857061,-329432,4323496⟩,⟨3100,36705,-398277,-71156,67742,1269575,-103224,-143908,9318,-181836,-63108,1417934,375210,481396,-28513,850841,-61680,-5647023,-3700,-668640,591415,-200544,3123395⟩,⟨-88,27806,-267780,-51688,52678,941500,-31498,-108928,5070,-137750,-24568,1041700,273888,376028,-6224,601308,-42480,-4240250,3214,-542786,412482,-105856,2321306⟩,⟨92,19714,-189324,-41410,36822,708129,-26786,-73594,4196,-106492,-24894,762254,205432,303038,-3567,433218,-24558,-3185656,528,-491016,295915,-58074,1794865⟩,⟨564,18000,-138752,-37394,-702,540711,-14922,-39888,2966,-82702,-7552,608554,155494,243726,-24932,327592,15150,-2420476,268,-407054,200291,-17996,1378488⟩,⟨288,12721,-104365,-34560,19764,426240,-19594,-16402,3414,-66104,-9568,449792,117208,203544,-2364,257404,-18368,-1894642,-492,-372844,143768,-164,1093668⟩,⟨98,12872,-83880,-31078,19124,315895,-18698,-4312,2492,-52518,-3976,355738,91680,170466,11406,188836,-27356,-1444100,88,-325384,90404,1646,846729⟩,⟨30,9707,-68553,-27804,9306,263800,-16482,-6014,1914,-41360,-1392,271166,68648,131664,-3352,168854,-11858,-1153368,1004,-242344,62082,3580,647885⟩,⟨6,6962,-50726,-23780,8786,208358,-15340,-2960,1298,-32678,-1072,208760,58364,104076,1246,138598,-12654,-918392,1072,-193950,49570,6522,516756⟩]
private def w11Tgt_0 : List Vec23 := [⟨-709841522628533312,0,-10288243959395328,-150808480972872192,642288390933830784,609330534836622336,-214527785165214336,7478764365276288,221283856173485216,0,1155064121634494784,346157821330386048,698297093606398464,307713572890877952,-151435400611419200,311905205905139712,-3709879625551109760,-2727943193993700096,-1636711859899160704,-1224515050706636928,-1172193015973907136,2537485139516732928,2090639763831506112⟩,⟨-68012937029700,0,-19434737025000,-37958200825050,280677652961400,219340442064150,-34816087874700,2925611172450,45366777112250,0,170051541720300,178539757246350,151837122130650,143424040414050,-613043229884100,95351138675100,-874246562281500,-921688167487050,-85567337858800,-430757901103725,-13140899708400,536273748927600,664576424524800⟩,⟨-11065303896,0,-225192960,-5870029824,69497348544,33478686720,-108827214336,8813670912,-1260430960,0,3054479040,19803419136,10689159168,21738627072,-143246191264,11965252608,84519342720,-58643025408,-103796251536,34362413568,-254590386588,90508950720,2764958976⟩,⟨-9680756667,0,423079524,-1093705578,9166053960,4739390838,-18700372152,226717218,-666865458,0,1165146696,2363666508,3906734328,2551979682,-5018150188,1764331632,35002357740,-10638364716,-32592616160,10525109301,-59571300098,-1513569960,-328569696⟩,⟨-17090407200,0,-9080867968,-6006972032,30673654400,38415652352,55096294912,2916982400,8872345824,0,41074676032,51759693056,51934356992,26401708288,-93884169888,21094812032,-215325462528,-307068193024,29426328576,-169226396800,33920065200,108954803520,237147592384⟩,⟨-498528101555,0,-389680527510,-269900512776,1679276302272,1874079155700,2168891957358,67629807090,545131826762,0,1829321364168,2217498983460,2358633672468,1334278130148,-6965780265672,929481553062,-10457964738864,-12986373892896,2645990336208,-7503471883350,1141961307192,5526977451444,10085576393043⟩,⟨-299016800,0,-571960000,-368640000,2543536800,2820052000,3542460800,78500000,874858950,0,2294951800,3329372000,3297913600,2082772000,-12876069275,1309240000,-15395667600,-19374494400,6103014600,-11359048400,2449684750,8340012600,14985702400⟩,⟨66175294236,0,-148746721266,-77398442550,571094684160,679945731894,1088135787024,17827683588,222901961592,0,395458683048,838753238466,700470352296,525148846794,-3495120887424,303543606366,-3707757931020,-4870984436604,2040431590432,-2887627031289,1062044707052,2099919332940,3727993941243⟩,⟨9394679176640,0,-3942546914592,-816503798880,4113544897440,13040732102112,53293582222848,793890722592,5656693380720,0,-5988620824560,18611992992384,1726322317632,11407724504352,-65867558448804,5575554512352,-76777871940000,-133937107733088,69633180277680,-76404647111760,61849956458496,58413494700000,99268828731072⟩,⟨619528169999370,0,-214806655317384,-47583752760180,269333654521620,658015323883632,2806935691806792,48877610495688,347005635077946,0,-337062718397184,959543286508872,48943288553328,562847818363272,-4440443379940408,309974160837744,-4901667325133280,-7024787121253356,4804699900537300,-3861988009735752,4419385748890984,3626311429600080,5092177436167536⟩,⟨21974626823668,0,-6750637016032,-1426190918880,6796472879392,18920799523808,87439005726576,1492155765128,12152775465160,0,-12159212672768,28266147592256,-95079394592,16068417686048,-154653664695376,9603018853792,-160369828388448,-211809042452560,174369601634480,-114615397180816,157944637055968,120044801045120,151314004068444⟩,⟨110146810770050,0,-29965645359000,-5359708926000,9919493110800,74061432432000,388545164701200,5412181600800,59704345748450,0,-64920364083900,114742747594800,-6577824591000,63342014580000,-661091668769600,40685063211000,-659234076696000,-886664518529400,787642917013200,-483490721703600,679069835215200,514155163766400,629986933648800⟩,⟨20774635035712,0,-4765249956864,-832762128384,-1219306685696,10270732916736,62431788739584,725308950528,11206030563648,0,-11007496309504,16526895716352,-1665524256768,8605208659968,-121126791372224,6430774213632,-111894998401024,-134838814156800,148816013419264,-73135319178240,118455498714112,85728151154688,94558796513280⟩,⟨25152229458,0,-3651944454,-721371744,-2767722264,6266917026,48154513446,576844578,11253824498,0,-6772688208,11204436942,-1082057616,4824173538,-143183278224,5094687942,-124053201108,-102629456892,177517684324,-51735037041,135831674644,84614916816,68988757536⟩,⟨169493524790048,0,-7049351816208,-1617884023392,-37534855638528,6240409804512,95686283669184,3004641757728,55990346199432,0,19357965093456,24614949784464,231126289056,3004641757728,-935813450922384,10285119862992,-765373983239232,-300464175772800,1197154809317184,-82974337771104,977717071968208,434369973054816,165486422964096⟩,⟨4596855384008,0,312758437904,85297755792,-2313271788592,99514048424,-4625532686896,82491908562,1027755015712,0,2593044689168,303031500840,-106622194740,270109560008,-25173729754384,-483353949488,-18456251678320,-754585848388,33920073357520,3815952232800,32509060996242,8272929060696,-1365792903323⟩,⟨114629715360800,0,12094354764800,4157434450400,-79377617017600,20787172252000,-230548637704000,2164614631200,15094790400000,0,84003939641600,23398453394400,-6803074555200,29102041152800,-594626577121600,-20409223665600,-357904131699200,36661012880800,869116941358400,148757127710800,933436439584000,135623676400000,-76414332377600⟩,⟨17987656161312,0,-3451351037148,593642657916,-13930683014136,3315147310440,-54651102871176,416320825032,8100811763272,0,50707509342672,10898868018276,-10405450744164,11358876831120,-99946226752400,2264065721316,-86353041675600,21599855150580,144892702353648,25033217016276,172710515609612,14541501914520,-17888946068196⟩]
private def w11Tgt_1 : List Vec23 := [⟨642496932614000000,343982108990592,-385605901824850944,-563048546893655616,-1593678365867376000,-1157001413026318848,-86363312436209664,502806495159542016,-20464532192000000,-11044913447903616,985748097899040000,986504431876240896,2068394745726196992,965950072172044128,1093248049048841472,448583078537975808,5425415289073056000,-3816912816444833280,1042951677107520000,-4006882683218373696,416607461944827904,-3590535259698912000,4321551764135029824⟩,⟨137260994960000,2633512500000,-179801581026600,-94651007087250,-297375315081000,231704058873150,-224924183421300,73366933702500,-19831505980000,-21854642400000,160626415968000,311534783713350,435417080791950,115575300788400,473803453442000,250857708299100,784157059900500,-1297518890250150,102588962127000,-593064422258175,-175004198328500,-310596301101000,870035253249600⟩,⟨44468107500,2332800,-4344959232,-19419118848,-112597329600,-49697463168,-192672027648,99270365184,993197500,-63296640,24471129600,22601659392,30767330304,15647561856,160583240552,-26599549824,286616606400,100605348864,105376089600,-73326539520,49194149296,-11218075200,308634624⟩,⟨13846990800,70140168,2479212036,-9808899282,-30587724720,-74907294210,-41389779816,55695056004,1844056800,-50739696,16927182720,-1119099240,17291123136,9315056457,28649220656,-16719142608,79314388020,121206226932,41565295800,-92950276923,21807929812,-58225378680,364389921⟩,⟨31716170000,3136614016,-80763136640,-33430630016,11657540800,111192529024,104649731584,21219538176,5255540000,-24618384768,19442811200,120167841280,189431795456,72783858496,9197687424,152092054016,-29015024000,-694964607488,14398808000,-432680436992,25453084576,22348028800,496735950464⟩,⟨1655129350000,113841761202,-3408351379614,-1497751392816,730517860800,4145447515590,4716423419058,1388227841568,179555240000,-1030016844378,1092079558800,4700484684720,8544351652308,3511891880361,1744440484928,6461555656860,-710759829600,-27910501816176,840188793600,-21194437830624,1103337671176,371124148500,21727898383050⟩,⟨2420901350,157088000,-4749444800,-2337521600,1826853800,4735533600,7935830400,3027430800,299693050,-1505859200,2154240600,5825864800,12304089600,5756042800,3463297575,9327848000,-4487423600,-36677393600,1599776400,-35196236400,2044238500,1569395000,31822180000⟩,⟨517661210000,42133978458,-1102779929394,-657494938386,726573104400,875836395720,2514839286960,1037933819208,112485700000,-384760163502,733082321400,1066215399678,2838822854868,1637087944635,747302100800,2384732606256,-2971530833700,-7907217029712,493549828200,-10000364829741,687177417552,1160170311300,7857268670394⟩,⟨8998640625000,1362557113632,-18092607841440,-32300775787104,40406528580000,-17865475233408,133027098386688,81109765161216,7263237500000,-4458544874784,32156561250000,11983690052928,38009337170112,33107165720640,-21766858589420,65880478471104,-254521186260000,-140266192920480,43346073870000,-367427926022256,60352079398912,103733058660000,223062349713984⟩,⟨530392100000000,81979351546248,-1017103536224568,-1855759789841256,2113896286320000,-967766179325400,6918277015178568,4432364175456009,500095600000000,-225183788424504,1626182288640000,613892804761080,1994997272038056,1560681412476264,-1029440340917640,3767608640907072,-13408262749440000,-7167426726835908,2272810733700000,-18991457295473754,3566958897085372,5319986692020000,11314071648140625⟩,⟨17687792000000,2836066438688,-32270171564512,-63729636575136,66452877904000,-41454616042112,217422664933264,154456476514704,19964864000000,-6510969429664,52359500480000,16805986244096,62587558640096,43674072915872,-33922538577280,123986906147776,-433391096432000,-198838300190320,76169367120000,-609246819146784,128405886678832,164788019592000,346277537629156⟩,⟨79994125000000,14176055304450,-143068621866300,-324018766890000,296747105850000,-275720480772750,994342195267200,831234633699600,115799600000000,-26853828340950,259385022000000,59037381222300,299976911711100,172782679489875,-204681354452800,582265846954350,-2051817428700000,-728476270224300,395618652000000,-2956253340496950,654359578845600,739046663550000,1574128239831225⟩,⟨15113725000000,2638821212672,-23781975095296,-62045753248768,50005846800000,-57179765937664,163333307556864,167059967828224,24962312500000,-4124759371264,49440830720000,6417342566400,55875652485120,24090281146112,-40528997189184,106246070744576,-365807904000000,-94740869953536,76650762800000,-534763125679104,120053679141888,122962844160000,266555516534784⟩,⟨17570150000,2764556082,-21204199926,-65862251496,45122637600,-52517716956,126938252034,182217996900,30897620000,-3651944454,53659578600,1106075250,61123614444,15821089695,-40051346240,110464261920,-352198457100,-63202614552,80595810000,-512890464321,107660956420,110267497800,238959657225⟩,⟨119095600000000,16538863876488,-85587842731968,-390514533778080,189688093920000,-171366809126040,240869151086976,1113993155359296,229622400000000,-18707895204552,348896056320000,-31850980526448,386780955262560,33268851415080,-238721705932544,629370219308472,-1768247392320000,-137164563082080,476002202400000,-2512476104128560,398478306325824,504788993280000,1058069482880400⟩,⟨3503660000000,362141349152,-576133964560,-9493490574464,2346494072000,-478490480956,-13131365036400,32446910895961,6445408000000,-362141349152,11035694152000,-1277221659096,9375644990804,427424061370,-5324724859104,14398859758432,-37944284552000,7701115363940,13441065272000,-53835042576082,5419977625858,6986543162000,17942831866404⟩,⟨77339400000000,5026225356800,12840435091200,-158978919024800,5980468800000,71245762748000,-635277581083200,720959016462400,113794600000000,-4397947187200,241877068400000,-8093989856800,149225882126400,24497940191200,-37933776473600,239344532078400,-603690476800000,346156729333600,290600649200000,-925485648571600,59765272862400,8625904800000,229802557377600⟩,⟨14461775000000,-16710655338090,20014238181168,-38974824891576,-1153288500000,851915762334,-149613369084648,137725739106921,348406100000000,-19506686558058,142907399880000,17801570092572,9063972530172,10171591515288,-367813143554424,93922749091710,-182118195000000,75264123473532,54454734390000,-165216405437622,4527321777212,-24187374750000,36238543419645⟩]
private def w01Tgt_0 : List Vec23 := [⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨24566640000,0,0,0,18794961360,0,-12698386848,0,258552,0,1714608,0,0,0,-52551699372,0,66769520832,0,12496573040,-33178807872,-118947605760,47815608960,16326497376⟩,⟨203566528,0,0,0,3553993344,506951424,-169457152,0,133139168,0,5047256064,16567040,-104372352,0,-6291886480,536772096,-25888919872,-5455052928,3255566080,-16396044480,-2602412176,32964157760,15570059200⟩,⟨63051192200,0,0,0,418013502480,56653868880,-35192716704,0,6056944100,0,571225461120,-4426866432,-25696576242,0,-703317239032,78708410694,-2499936424740,-520036984080,585347198400,-1539714579084,-369070983496,2684753978760,1640213106930⟩,⟨898894050,0,0,0,903522600,205785600,-274159200,0,46394000,0,1558110600,-27468000,-144403200,0,-2747540250,297785600,-911681000,-874469600,1714356700,-3996916000,-5507327100,5517774400,2938584000⟩,⟨555715659200,0,0,0,236269944768,0,-201535569378,0,68693281800,0,833687591880,15965556750,0,0,-1904062678620,0,1769902417140,89103450150,1027601019320,-1786029565320,-4133627215750,1747976578920,816155580240⟩,⟨106520226000000,0,0,0,39040919630592,5467212115200,-28145933114112,0,5010197658528,0,95465631987264,6370399373184,-5029262663040,0,-333790758273760,7084476432000,171891475170624,8918330129280,261661425979296,-129000825841536,-509408559051840,150155902005120,56601388673280⟩,⟨6937747645040000,0,0,0,2426179612846392,535341847823640,-1649727723024576,0,311878115712258,0,5547810262483008,608126271300288,-601791622640910,0,-22932806908213474,721900370550060,9910212724300668,112476957611382,19338045540241296,-5970982686419556,-28918303474467964,6041524059243660,2752196314666734⟩,⟨288912969008000,0,0,0,104267421099184,27415777740624,-56181514104464,0,9751181802360,0,196089579577024,26545716890112,-32352592459824,0,-996484270724160,34705807475976,315941859396128,-16455627114024,899918673232160,-183381920944460,-978357300964480,184823232173552,97694007618284⟩,⟨1913469235500000,0,0,0,833744421233100,146561802788700,-244690389724950,0,34180074928200,0,1032141074351400,147062167223400,-234940779344700,0,-6473418267962100,225980133110550,1090780004889900,-185518078767450,6528674691082800,-945248385919500,-4578102450339200,1122433600509000,601664807425500⟩,⟨495721596440000,0,0,0,226278663918080,46623237415936,-42228601428992,0,2725867676608,0,209854924737024,30749517729792,-67377619731456,0,-1728324768060400,58927621217280,92882418862464,-67386076694528,1844035673032576,-194900538995456,-752566190125264,279693280820608,149091657376512⟩,⟨820499728000,0,0,0,412608719448,55308818844,-30703384854,0,-1615585722,0,253205838972,38225960640,-118217322720,0,-2793851640422,93588713820,-167784921828,-105045546600,3269235628088,-253295867232,-500058706732,433156632912,227273392836⟩,⟨8411913642560000,0,0,0,4273157421924624,652842871856640,-84183306052320,0,-26326695079832,0,1778685476658912,275902562824272,-1143986236100640,0,-29018051123344688,802452696657120,-3332959488526176,-975250710880776,35690700877687104,-1988081667414792,935814554701288,3615862711514832,1960184279852100⟩,⟨339218492768000,0,0,0,171014479419680,21668622874880,1848492155124,0,516174903760,0,51691822885584,8691392379648,-42140084264960,0,-1160965401645968,26666772073920,-153966918908656,-29231877611586,1507024689122784,-55492550063084,179371518956626,91044632263680,62354155935808⟩,⟨8539515124000000,0,0,0,4203806383252800,422762490216000,109605090056000,0,45143960309600,0,934646120686400,162331372070400,-905309575008000,0,-28727748852294400,526673809360000,-3685416105771200,-515394252846400,39396195202752000,-701656642228400,6249320387624800,599184706793600,1113964191028400⟩,⟨2138592251160000,0,0,0,1011589454876112,77677242329736,38800072940328,0,17824695262822,0,172446066930816,25841444790798,-193050793437138,0,-7062079771464728,101992177428750,-892276181386128,-64235476432638,10191378501763792,-180467368006464,1835772065810940,126651936867120,241196240946780⟩]
private def w01Tgt_1 : List Vec23 := [⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,⟨-4801680000,0,0,-4938261552,-4176375840,-78744960,-13076838936,0,-8195200,0,-26631360,78744960,-81316872,0,33621254400,0,28938752640,0,-4151377440,-475009920,10207513600,26970652800,-16326497376⟩,⟨3536180000,0,-8210625024,-8554036096,13486107200,8868573184,52991570816,0,3898603200,-864799488,20700268800,7986733312,58160132288,8388602368,-16976680400,20053691904,-103984251200,-133016409152,13767086400,-111412988992,32336994000,60434264000,100542644032⟩,⟨370663320000,0,-1016045228007,-942754255020,1587322798200,810007355934,6785734573710,0,481385020936,-103204863882,2542943574000,915931082664,7431190952661,1106706804408,-1929069925368,2289696311295,-12698290211400,-16795936049661,1616421547800,-14638196767491,3935016349472,6991550010000,13846749245145⟩,⟨452747900,0,-2890477600,-2135473600,3952467000,453652000,17407077600,0,1295567300,-194011200,6349550600,1979191200,19880527600,2493475200,-3116196475,4244944400,-29972379600,-39164522000,3925606200,-37689245200,10498725775,17959750200,33813416400⟩,⟨116332800000,0,-1340499431700,-729179275968,1603907104800,-310575812976,6583267300896,0,549802808950,-25305637500,2303440768200,579217884102,7854444193167,729008485920,-332423334399,1238036261319,-10534873720800,-13602379577787,1411744534200,-14111684334891,4296225643450,7025293618200,11927731993749⟩,⟨3657015625000,0,-109361655326880,-50047365395808,113771803200000,-49349317859424,391831275743424,0,63614629625240,2777782658112,134596764060000,12661509858624,515689320324816,390815023104,42941520270660,86821594467696,-647001123450000,-741524252643504,94065620220000,-784460616564240,466776140095732,464788411890000,625509200541456⟩,⟨105896600000000,0,-6265249939772694,-2373644409944184,5675442576960000,-2939470728221430,19121095929546468,0,3868952572422808,370552317301998,6416783997000000,478182234259548,25990887760623747,-771677770435416,4314212472589904,4269802773039804,-30821707853820000,-34253151288804045,4504828166280000,-37453258820964051,24075901233025792,21899224348560000,28950843475023093⟩,⟨1458768000000,0,-231154604952208,-75587978050648,189740562592000,-115844678110896,621363815957584,0,153071573837760,18027953374592,204620949344000,14522111674000,856079397407248,-43436374429392,218653010079040,148478500229724,-979723029488000,-1058147021413888,142931721968000,-1192746250758048,790263024099840,688861194112000,900005233808800⟩,⟨-23715800000000,0,-1288811818654425,-417480096805200,864518616000000,-590589324994500,3368713863750300,0,970308846941600,117135876370500,1092230076600000,63831134870100,4551007558078800,-307191904496100,1267152966465200,870715167920325,-5093356378500000,-5530923515824200,753411800700000,-6234550226482500,4022479661237600,3540445593750000,4632807773031750⟩,⟨-6051412500000,0,-308508147360000,-89989051643904,191092586800000,-158641682925568,756955155077632,0,250932515816640,28837746607104,250518193440000,15301631007744,996051409986048,-82230534227968,341830623724320,218448330833920,-1118330924000000,-1177888304010240,164482018960000,-1359459549900288,802476517703904,743855239520000,1005222240235008⟩,⟨-14364860000,0,-458364325392,-131244993036,222025001400,-212379088860,1146016575342,0,418455968984,43605910656,400922179200,41783941368,1427748057144,-134734713120,444266788208,353651654772,-1656703492200,-1752876032688,242079078600,-1984109385600,955025065832,1023076666800,1484750751228⟩,⟨-111773800000000,0,-4493548422354096,-1145377438571304,2054224906920000,-2155492661208912,10919592639605016,0,4250739131981880,395330405589468,4163036478480000,809670948453792,12880465853587956,-1318042110705120,4456423436929052,3705049975398732,-15868757129040000,-16753884663459492,2245538457000000,-18546491271905172,6515276056338152,8874175077000000,14402510249907456⟩,⟨-3840008000000,0,-168479528659616,-39915608581016,73982801844000,-69853624412152,415028763590270,0,160357141007052,14450487347464,167628758256000,52462983280612,467948912912890,-48228772754060,174190789069893,142451086830521,-612493520368000,-677261749254214,83359842128000,-701661957935740,172585426307666,303508165088000,579737794742212⟩,⟨-78588600000000,0,-3661975758380400,-852745270959200,1696920371600000,-1274162853218400,9896829156044000,0,3319085889186400,302140444287600,4002245446400000,1599301714409600,10780485222105200,-1077919185259200,4609686701224400,3137893596470000,-14732568823600000,-17427835142862000,1946485057200000,-16828452860640400,2905329548907200,6220445514000000,15026462718610000⟩,⟨-17106000000000,0,-795571107464700,-178586214648912,390603099810000,-215859777897456,2273421375411858,0,700505940401968,62962100082000,938738565030000,438772595944914,2424028646219229,-212683404195360,1169341426620181,683955365779539,-3437461033230000,-4284721891126215,438298296240000,-3927686950495917,511959076127974,1477931608650000,3651130423178595⟩]

private lemma flagsFull_lt9 : (List.range flagsFull.size).all (fun i => (flagsFull.getD i []).all (· < 9)) = true := by decide
private lemma flagsCore_lt9 : (List.range flagsCore.size).all (fun i => (flagsCore.getD i []).all (· < 9)) = true := by decide
private lemma flagsDeg2_lt9 : (List.range flagsDeg2.size).all (fun i => (flagsDeg2.getD i []).all (· < 9)) = true := by decide

private lemma certs_sorted_4_21 :
    (List.range 18).all (fun j =>
      let c := certOf (j + 4)
      let uf := if c.isFull then flagsFull.size else flagsCore.size
      c.uRows.all (isSortedFrom 0 uf) &&
      c.w11Rows.all (isSortedFrom 0 flagsDeg2.size) &&
      c.w01Rows.all (isSortedFrom 0 flagsDeg2.size)) = true := by decide

private lemma eval_uFull_0 : evalBlockBatch [] flagsFull uFullItems 0 8 = some uFullTgt_0 := by decide +kernel
private lemma eval_uFull_1 : evalBlockBatch [] flagsFull uFullItems 8 17 = some uFullTgt_1 := by decide +kernel
private lemma eval_uFull_2 : evalBlockBatch [] flagsFull uFullItems 17 27 = some uFullTgt_2 := by decide +kernel
private lemma eval_uFull_3 : evalBlockBatch [] flagsFull uFullItems 27 39 = some uFullTgt_3 := by decide +kernel
private lemma eval_uFull_4 : evalBlockBatch [] flagsFull uFullItems 39 54 = some uFullTgt_4 := by decide +kernel
private lemma eval_uFull_5 : evalBlockBatch [] flagsFull uFullItems 54 82 = some uFullTgt_5 := by decide +kernel

private lemma eval_uCore_0 : evalBlockBatch [] flagsCore uCoreItems 0 14 = some uCoreTgt_0 := by decide +kernel
private lemma eval_uCore_1 : evalBlockBatch [] flagsCore uCoreItems 14 41 = some uCoreTgt_1 := by decide +kernel

private lemma eval_w11_0 : evalBlockBatch [(0, 0), (1, 1)] flagsDeg2 w11Items 0 7 = some w11Tgt_0 := by decide +kernel
private lemma eval_w11_1 : evalBlockBatch [(0, 0), (1, 1)] flagsDeg2 w11Items 7 21 = some w11Tgt_1 := by decide +kernel

private lemma eval_w01_0 : evalBlockBatch [(0, 0), (0, 1)] flagsDeg2 w01Items 0 7 = some w01Tgt_0 := by decide +kernel
private lemma eval_w01_1 : evalBlockBatch [(0, 0), (0, 1)] flagsDeg2 w01Items 7 21 = some w01Tgt_1 := by decide +kernel

def uVecOf (n : ℕ) : Vec23 :=
  if n ≤ 7 then
    let k := n - 4
    (((((uFullTgt_0.getD k Vec23.zero).add (uFullTgt_1.getD k Vec23.zero)).add
        (uFullTgt_2.getD k Vec23.zero)).add (uFullTgt_3.getD k Vec23.zero)).add
        (uFullTgt_4.getD k Vec23.zero)).add (uFullTgt_5.getD k Vec23.zero)
  else
    let k := n - 8
    (uCoreTgt_0.getD k Vec23.zero).add (uCoreTgt_1.getD k Vec23.zero)

def w11VecOf (n : ℕ) : Vec23 :=
  let k := n - 4
  (w11Tgt_0.getD k Vec23.zero).add (w11Tgt_1.getD k Vec23.zero)

def w01VecOf (n : ℕ) : Vec23 :=
  let k := n - 4
  (w01Tgt_0.getD k Vec23.zero).add (w01Tgt_1.getD k Vec23.zero)

private lemma flags_lt9_of_all (arr : Array (List ℕ))
    (h : (List.range arr.size).all (fun i => (arr.getD i []).all (· < 9)) = true) :
    ∀ i < arr.size, ∀ e ∈ arr.getD i [], e < 9 := by
  intro i hi e he
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact of_decide_eq_true (List.all_eq_true.mp h1 e he)

private lemma uVecOf_eval {n : ℕ} (hn4 : 4 ≤ n) (hn21 : n ≤ 21) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    let c := certOf n
    let fl := if c.isFull then flagsFull else flagsCore
    (uVecOf n).eval Z = (sosRaw Z c.R_num c.R_den [] fl c.uRows + sosRaw Zᵀ c.R_num c.R_den [] fl c.uRows) / 2 := by
  have hcs := List.all_eq_true.mp certs_sorted_4_21 (n - 4) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn4] at hcs
  simp only [Bool.and_eq_true] at hcs
  have hwe : ∀ e ∈ ([] : List (ℕ × ℕ)), e.1 < 2 ∧ e.2 < 2 := by simp
  by_cases h7 : n ≤ 7
  · have hfull : (certOf n).isFull = true := by interval_cases n <;> rfl
    have hk : n - 4 < uFullItems.length := by dsimp [uFullItems]; simp; omega
    have hit : uFullItems[n - 4] = ⟨(certOf n).n, (certOf n).R_num, (certOf n).R_den, (certOf n).uRows⟩ := by
      interval_cases n <;> rfl
    have hcn : (certOf n).n = n := by interval_cases n <;> rfl
    have hsr : ∀ r ∈ (certOf n).uRows, isSortedFrom 0 flagsFull.size r = true := by
      have h1 := hcs.1.1; rw [hfull] at h1; exact List.all_eq_true.mp h1
    have hfl := flags_lt9_of_all flagsFull flagsFull_lt9
    have h0 := evalBlockBatch_sound hZ hnorm [] hwe flagsFull hfl uFullItems 0 8 (by decide) (by decide) uFullTgt_0 eval_uFull_0 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    have h1 := evalBlockBatch_sound hZ hnorm [] hwe flagsFull hfl uFullItems 8 17 (by decide) (by decide) uFullTgt_1 eval_uFull_1 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    have h2 := evalBlockBatch_sound hZ hnorm [] hwe flagsFull hfl uFullItems 17 27 (by decide) (by decide) uFullTgt_2 eval_uFull_2 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    have h3 := evalBlockBatch_sound hZ hnorm [] hwe flagsFull hfl uFullItems 27 39 (by decide) (by decide) uFullTgt_3 eval_uFull_3 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    have h4 := evalBlockBatch_sound hZ hnorm [] hwe flagsFull hfl uFullItems 39 54 (by decide) (by decide) uFullTgt_4 eval_uFull_4 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    have h5 := evalBlockBatch_sound hZ hnorm [] hwe flagsFull hfl uFullItems 54 82 (by decide) (by decide) uFullTgt_5 eval_uFull_5 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    dsimp only; rw [hfull, if_pos rfl]
    rw [sosRaw_avg_eq_sum Z (certOf n).R_num (certOf n).R_den [] flagsFull (certOf n).uRows hsr]
    unfold uVecOf; rw [if_pos h7]; dsimp only
    simp only [Vec23.eval_add, h0, h1, h2, h3, h4, h5, hit]
    have hsz : flagsFull.size = 82 := by decide
    rw [hsz]
    rw [Finset.sum_Ico_consecutive _ (show 0 ≤ 8 by omega) (show 8 ≤ 17 by omega),
        Finset.sum_Ico_consecutive _ (show 0 ≤ 17 by omega) (show 17 ≤ 27 by omega),
        Finset.sum_Ico_consecutive _ (show 0 ≤ 27 by omega) (show 27 ≤ 39 by omega),
        Finset.sum_Ico_consecutive _ (show 0 ≤ 39 by omega) (show 39 ≤ 54 by omega),
        Finset.sum_Ico_consecutive _ (show 0 ≤ 54 by omega) (show 54 ≤ 82 by omega)]
  · have hfull : (certOf n).isFull = false := by interval_cases n <;> first | omega | rfl
    have hk : n - 8 < uCoreItems.length := by dsimp [uCoreItems]; simp; omega
    have hit : uCoreItems[n - 8] = ⟨(certOf n).n, (certOf n).R_num, (certOf n).R_den, (certOf n).uRows⟩ := by
      interval_cases n <;> first | omega | rfl
    have hcn : (certOf n).n = n := by interval_cases n <;> first | omega | rfl
    have hsr : ∀ r ∈ (certOf n).uRows, isSortedFrom 0 flagsCore.size r = true := by
      have h1 := hcs.1.1; rw [hfull] at h1; exact List.all_eq_true.mp h1
    have hfl := flags_lt9_of_all flagsCore flagsCore_lt9
    have h0 := evalBlockBatch_sound hZ hnorm [] hwe flagsCore hfl uCoreItems 0 14 (by decide) (by decide) uCoreTgt_0 eval_uCore_0 (n - 8) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    have h1 := evalBlockBatch_sound hZ hnorm [] hwe flagsCore hfl uCoreItems 14 41 (by decide) (by decide) uCoreTgt_1 eval_uCore_1 (n - 8) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
    dsimp only; rw [hfull, if_neg Bool.false_ne_true]
    rw [sosRaw_avg_eq_sum Z (certOf n).R_num (certOf n).R_den [] flagsCore (certOf n).uRows hsr]
    unfold uVecOf; rw [if_neg h7]; dsimp only
    simp only [Vec23.eval_add, h0, h1, hit]
    have hsz : flagsCore.size = 41 := by decide
    rw [hsz, Finset.sum_Ico_consecutive _ (show 0 ≤ 14 by omega) (show 14 ≤ 41 by omega)]

private lemma w11VecOf_eval {n : ℕ} (hn4 : 4 ≤ n) (hn21 : n ≤ 21) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    let c := certOf n
    (w11VecOf n).eval Z =
      (sosRaw Z c.R_num c.R_den [(0, 0), (1, 1)] flagsDeg2 c.w11Rows +
       sosRaw Zᵀ c.R_num c.R_den [(0, 0), (1, 1)] flagsDeg2 c.w11Rows) / 2 := by
  have hcs := List.all_eq_true.mp certs_sorted_4_21 (n - 4) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn4] at hcs
  simp only [Bool.and_eq_true] at hcs
  have hwe : ∀ e ∈ ([(0, 0), (1, 1)] : List (ℕ × ℕ)), e.1 < 2 ∧ e.2 < 2 := by decide
  have hk : n - 4 < w11Items.length := by dsimp [w11Items]; simp; omega
  have hit : w11Items[n - 4] = ⟨(certOf n).n, (certOf n).R_num, (certOf n).R_den, (certOf n).w11Rows⟩ := by
    interval_cases n <;> rfl
  have hcn : (certOf n).n = n := by interval_cases n <;> rfl
  have hsr : ∀ r ∈ (certOf n).w11Rows, isSortedFrom 0 flagsDeg2.size r = true := List.all_eq_true.mp hcs.1.2
  have hfl := flags_lt9_of_all flagsDeg2 flagsDeg2_lt9
  have h0 := evalBlockBatch_sound hZ hnorm [(0, 0), (1, 1)] hwe flagsDeg2 hfl w11Items 0 7 (by decide) (by decide) w11Tgt_0 eval_w11_0 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
  have h1 := evalBlockBatch_sound hZ hnorm [(0, 0), (1, 1)] hwe flagsDeg2 hfl w11Items 7 21 (by decide) (by decide) w11Tgt_1 eval_w11_1 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
  dsimp only
  rw [sosRaw_avg_eq_sum Z (certOf n).R_num (certOf n).R_den [(0, 0), (1, 1)] flagsDeg2 (certOf n).w11Rows hsr]
  unfold w11VecOf; dsimp only
  simp only [Vec23.eval_add, h0, h1, hit]
  have hsz : flagsDeg2.size = 21 := by decide
  rw [hsz, Finset.sum_Ico_consecutive _ (show 0 ≤ 7 by omega) (show 7 ≤ 21 by omega)]

private lemma w01VecOf_eval {n : ℕ} (hn4 : 4 ≤ n) (hn21 : n ≤ 21) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) :
    let c := certOf n
    (w01VecOf n).eval Z =
      (sosRaw Z c.R_num c.R_den [(0, 0), (0, 1)] flagsDeg2 c.w01Rows +
       sosRaw Zᵀ c.R_num c.R_den [(0, 0), (0, 1)] flagsDeg2 c.w01Rows) / 2 := by
  have hcs := List.all_eq_true.mp certs_sorted_4_21 (n - 4) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn4] at hcs
  simp only [Bool.and_eq_true] at hcs
  have hwe : ∀ e ∈ ([(0, 0), (0, 1)] : List (ℕ × ℕ)), e.1 < 2 ∧ e.2 < 2 := by decide
  have hk : n - 4 < w01Items.length := by dsimp [w01Items]; simp; omega
  have hit : w01Items[n - 4] = ⟨(certOf n).n, (certOf n).R_num, (certOf n).R_den, (certOf n).w01Rows⟩ := by
    interval_cases n <;> rfl
  have hcn : (certOf n).n = n := by interval_cases n <;> rfl
  have hsr : ∀ r ∈ (certOf n).w01Rows, isSortedFrom 0 flagsDeg2.size r = true := List.all_eq_true.mp hcs.2
  have hfl := flags_lt9_of_all flagsDeg2 flagsDeg2_lt9
  have h0 := evalBlockBatch_sound hZ hnorm [(0, 0), (0, 1)] hwe flagsDeg2 hfl w01Items 0 7 (by decide) (by decide) w01Tgt_0 eval_w01_0 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
  have h1 := evalBlockBatch_sound hZ hnorm [(0, 0), (0, 1)] hwe flagsDeg2 hfl w01Items 7 21 (by decide) (by decide) w01Tgt_1 eval_w01_1 (n - 4) hk (by rw [hit]; exact hcn) (by rw [hit]; exact hsr)
  dsimp only
  rw [sosRaw_avg_eq_sum Z (certOf n).R_num (certOf n).R_den [(0, 0), (0, 1)] flagsDeg2 (certOf n).w01Rows hsr]
  unfold w01VecOf; dsimp only
  simp only [Vec23.eval_add, h0, h1, hit]
  have hsz : flagsDeg2.size = 21 := by decide
  rw [hsz, Finset.sum_Ico_consecutive _ (show 0 ≤ 7 by omega) (show 7 ≤ 21 by omega)]

/-! ### 5. Single-denominator integer certificate check, `outer_4_21`, and `outer_comparison` -/

def sigmaVec (k : ℕ) : Vec23 :=
  match k with
  | 2 => Vec23.zero.addAt 0 1
  | 3 => Vec23.zero.addAt 18 4
  | 4 => (((Vec23.zero.addAt 0 3).addAt 8 6).addAt 14 (-36)).addAt 20 36
  | 5 => sigma5Target
  | 6 => sigma6Target
  | _ => Vec23.zero

private lemma sigmaVec_eval {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1) {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6) :
    (k.factorial : ℝ) * sigma k Z = (sigmaVec k).eval Z := by
  interval_cases k
  · simp only [Nat.factorial, sigmaVec]
    rw [Vec23.eval_addAt Z Vec23.zero (by omega), Vec23.eval_zero, zero_add, Int.cast_one, one_mul]
    exact sigma_two_canon hZ hnorm
  · simp only [Nat.factorial, sigmaVec]
    rw [Vec23.eval_addAt Z Vec23.zero (by omega), Vec23.eval_zero, zero_add]
    exact_mod_cast sigma_three_canon hZ
  · simp only [Nat.factorial, sigmaVec]
    rw [Vec23.eval_addAt _ _ (by omega), Vec23.eval_addAt _ _ (by omega),
        Vec23.eval_addAt _ _ (by omega), Vec23.eval_addAt _ _ (by omega), Vec23.eval_zero]
    have h4 := sigma_four_canon hZ hnorm
    push_cast; linarith
  · simpa [Nat.factorial, sigmaVec] using sigma_five_canon hZ hnorm
  · simpa [Nat.factorial, sigmaVec] using sigma_six_canon hZ hnorm

def descTail (n k K : ℕ) : ℕ :=
  (List.range (K - k)).foldl (fun acc j => acc * (n - (k + j))) 1

private lemma descFact_mul_descTail (n k K : ℕ) (h : k ≤ K) :
    descFact n k * descTail n k K = descFact n K := by
  have hgen : ∀ (m : ℕ), descFact n k * ((List.range m).foldl (fun acc j => acc * (n - (k + j))) 1) =
      descFact n (k + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← mul_assoc, ih]
      simp [descFact]
  unfold descTail
  simpa [Nat.add_sub_of_le h] using hgen (K - k)


def resCoord (n : ℕ) (i : Fin 23) : ℤ :=
  let c := certOf n
  let Rn := c.R_num; let Rd := c.R_den; let L := c.L
  let K := min n 6
  let D_off : ℕ := 720 * descFact n K * Rd ^ K * (L * L * n * n)
  let base : ℤ := if i.1 == 0 then (D_off : ℤ) else 0
  let sigSum : ℤ :=
    (List.range (K - 1)).foldl (fun acc j =>
      let k := j + 2
      let mk : ℤ := (((720 / k.factorial) * descTail n k K * Rd ^ (K - k) * L * L * n * n * n ^ k * Rn ^ k : ℕ) : ℤ)
      acc + mk * (sigmaVec k).get i) base
  let mU : ℤ := ((720 * descFact n K * Rd ^ K * n * n : ℕ) : ℤ)
  let mW : ℤ := ((720 * descFact n K * Rd ^ (K - 2) : ℕ) : ℤ)
  sigSum - mU * (uVecOf n).get i - mW * ((w11VecOf n).get i + (w01VecOf n).get i)


def t7Table (n : ℕ) : ℕ :=
  if n ≤ 6 then 0 else if n = 7 then 32361 else if n = 8 then 79065 else if n = 9 then 113852
  else if n = 10 then 169770 else if n = 11 then 232236 else if n = 12 then 84327
  else if n = 13 then 69317 else if n = 14 then 57477 else if n = 15 then 42666
  else if n = 16 then 33622 else if n = 17 then 25020 else if n = 18 then 19416
  else if n = 19 then 15135 else if n = 20 then 11793 else 9383

def checkOuterCertDeg6 (n : ℕ) : Bool :=
  let c := certOf n
  let Rd := c.R_den; let L := c.L
  let K := min n 6
  let D_off : ℕ := 720 * descFact n K * Rd ^ K * (L * L * n * n)
  let num0 : ℤ := resCoord n 0
  let absOff : ℕ := (List.range 22).foldl (fun acc j =>
    acc + if h : j + 1 < 23 then (resCoord n ⟨j + 1, h⟩).natAbs else 0) 0
  let t7Num : ℕ := t7Table n
  let ps := pStarDivAlphaQ n
  decide (((t7Num : ℤ) * (ps.d : ℤ) + ps.n * 10000000) * (D_off : ℤ) <
    (num0 - (absOff : ℤ)) * (10000000 * (ps.d : ℤ)))

private lemma checkOuterCertDeg6_all_4_21 :
    (List.range 18).all (fun j => checkOuterCertDeg6 (j + 4)) = true := by decide

private lemma outerRadiusQ_eq_cert_all :
    (List.range 18).all (fun j =>
      let c := certOf (j + 4)
      decide (outerRadiusQ (j + 4) = (c.R_num : ℚ) / (c.R_den : ℚ)) &&
      decide (0 < c.R_den) && decide (0 < c.L)) = true := by decide +kernel

private lemma outerRadius_eq_cert {n : ℕ} (hn4 : 4 ≤ n) (hn21 : n ≤ 21) :
    outerRadius n = ((certOf n).R_num : ℝ) / ((certOf n).R_den : ℝ) ∧
    0 < (certOf n).R_den ∧ 0 < (certOf n).L := by
  have hR : outerRadius n = (outerRadiusQ n : ℝ) := by unfold outerRadius; rw [if_pos hn21]
  have hall := List.all_eq_true.mp outerRadiusQ_eq_cert_all (n - 4) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hn4, Bool.and_eq_true, decide_eq_true_eq] at hall
  refine ⟨?_, hall.1.2, hall.2⟩
  rw [hR, hall.1.1]; push_cast; rfl

private lemma foldl_int_add_range (a m : ℕ) (f : ℕ → ℤ) (base : ℤ) :
    (List.range m).foldl (fun acc j => acc + f (j + a)) base =
      base + ∑ k ∈ Finset.Ico a (a + m), f k := by
  have hfold : ∀ (L : List ℕ) (s : ℤ),
      L.foldl (fun acc x => acc + f (x + a)) s = s + (L.map (fun x => f (x + a))).sum := by
    intro L s; induction L generalizing s with
    | nil => simp
    | cons x xs ih => simp [List.foldl, ih, add_assoc]
  rw [hfold]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    have hIco : Finset.Ico a (a + (m + 1)) = insert (m + a) (Finset.Ico a (a + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp; omega), add_comm]

theorem outer_4_21_deg6 {n : ℕ} (hn4 : 4 ≤ n) (hn21 : n ≤ 21) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : DoublyStochastic X) (hsph : frobNormSq (X - uniformMat n) = (outerRadius n) ^ 2) :
    pStar n / alpha n + (t7Table n : ℝ) / 10000000 <
      1 + ∑ k ∈ Finset.Icc 2 (min n 6), Hterm k (X - uniformMat n) := by
  set c := certOf n
  set Rn := c.R_num; set Rd := c.R_den; set L := c.L
  rcases outerRadius_eq_cert hn4 hn21 with ⟨hR_eq, hRd_pos, hL_pos⟩
  set R := outerRadius n
  have hR_pos : 0 < R := outerRadius_pos hn4
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hRdR : (0 : ℝ) < (Rd : ℝ) := by exact_mod_cast hRd_pos
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  let Z : Matrix (Fin n) (Fin n) ℝ := R⁻¹ • (X - uniformMat n)
  have hX_eq : X = uniformMat n + R • Z := by
    ext i j; simp [Z, mul_inv_cancel_left₀ hR_pos.ne']
  have hP_DS : DoublyStochastic (uniformMat n) :=
    ⟨fun _ _ => by dsimp [uniformMat]; positivity,
     fun _ => by dsimp [uniformMat]; simp [mul_inv_cancel₀ hnR.ne'],
     fun _ => by dsimp [uniformMat]; simp [mul_inv_cancel₀ hnR.ne']⟩
  have hZ_zm : ZeroMargins Z := by
    have hsub := zeroMargins_sub hX hP_DS
    refine ⟨fun i => ?_, fun j => ?_⟩
    · calc ∑ k, Z i k = ∑ k, R⁻¹ * (X - uniformMat n) i k := rfl
        _ = R⁻¹ * ∑ k, (X - uniformMat n) i k := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hsub.1 i, mul_zero]
    · calc ∑ k, Z k j = ∑ k, R⁻¹ * (X - uniformMat n) k j := rfl
        _ = R⁻¹ * ∑ k, (X - uniformMat n) k j := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hsub.2 j, mul_zero]
  have hZ_norm : frobNormSq Z = 1 := by
    unfold frobNormSq
    have h1 : ∀ i j, (Z i j) ^ 2 = (R ^ 2)⁻¹ * ((X - uniformMat n) i j) ^ 2 := fun i j => by
      dsimp [Z]; rw [mul_pow, inv_pow]
    simp_rw [h1, ← Finset.mul_sum]
    change (R ^ 2)⁻¹ * frobNormSq (X - uniformMat n) = 1
    rw [hsph, inv_mul_cancel₀ (pow_ne_zero 2 hR_pos.ne')]
  have hW_nn : ∀ (W : Matrix (Fin n) (Fin n) ℝ), (W = Z ∨ W = Zᵀ) →
      ∀ i j : Fin n, 0 ≤ (Rd : ℝ) + (n : ℝ) * (Rn : ℝ) * W i j := by
    have hZ_nn : ∀ i j : Fin n, 0 ≤ (Rd : ℝ) + (n : ℝ) * (Rn : ℝ) * Z i j := fun i j => by
      have hnn := hX.1 i j
      rw [hX_eq] at hnn
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, uniformMat] at hnn
      have hmul : 0 ≤ ((n : ℝ) * (Rd : ℝ)) * ((n : ℝ)⁻¹ + R * Z i j) :=
        mul_nonneg (mul_nonneg hnR.le hRdR.le) hnn
      have heq : ((n : ℝ) * (Rd : ℝ)) * ((n : ℝ)⁻¹ + R * Z i j) = (Rd : ℝ) + (n : ℝ) * (Rn : ℝ) * Z i j := by
        rw [hR_eq]; field_simp [hnR.ne', hRdR.ne']; ring
      linarith
    intro W hW i j
    rcases hW with rfl | rfl
    · exact hZ_nn i j
    · exact hZ_nn j i
  -- SOS non-negativity for all 3 blocks:
  have hU_nn : 0 ≤ (uVecOf n).eval Z := by
    have hev := uVecOf_eval hn4 hn21 hZ_zm hZ_norm
    dsimp only at hev; rw [hev]
    exact div_nonneg (add_nonneg (sosRaw_nonneg (hW_nn Z (Or.inl rfl)) _ _ _)
                                 (sosRaw_nonneg (hW_nn Zᵀ (Or.inr rfl)) _ _ _)) (by norm_num)
  have h11_nn : 0 ≤ (w11VecOf n).eval Z := by
    have hev := w11VecOf_eval hn4 hn21 hZ_zm hZ_norm
    dsimp only at hev; rw [hev]
    exact div_nonneg (add_nonneg (sosRaw_nonneg (hW_nn Z (Or.inl rfl)) _ _ _)
                                 (sosRaw_nonneg (hW_nn Zᵀ (Or.inr rfl)) _ _ _)) (by norm_num)
  have h01_nn : 0 ≤ (w01VecOf n).eval Z := by
    have hev := w01VecOf_eval hn4 hn21 hZ_zm hZ_norm
    dsimp only at hev; rw [hev]
    exact div_nonneg (add_nonneg (sosRaw_nonneg (hW_nn Z (Or.inl rfl)) _ _ _)
                                 (sosRaw_nonneg (hW_nn Zᵀ (Or.inr rfl)) _ _ _)) (by norm_num)
  set K := min n 6
  have hK4 : 4 ≤ K := by omega
  have hK6 : K ≤ 6 := min_le_right n 6
  have hKn : K ≤ n := min_le_left n 6
  have hRZ_eq : R • Z = X - uniformMat n := by
    ext i j; simp [Z, mul_inv_cancel_left₀ hR_pos.ne']
  -- Exact single-denominator identity on `1 + ∑_{k=2}^K Hterm k (R • Z) - SOS`:
  set D_off : ℕ := 720 * descFact n K * Rd ^ K * (L * L * n * n)
  have hD_pos : 0 < D_off :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (descFact_pos hKn)) (pow_pos hRd_pos K))
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL_pos hL_pos) hn_pos) hn_pos)
  have hD_R : (0 : ℝ) < (D_off : ℝ) := by exact_mod_cast hD_pos
  have hlow_eq :
      (D_off : ℝ) * (1 + ∑ k ∈ Finset.Icc 2 K, Hterm k (R • Z)) -
        ((720 * descFact n K * Rd ^ K * n * n : ℕ) : ℝ) * (uVecOf n).eval Z -
        ((720 * descFact n K * Rd ^ (K - 2) : ℕ) : ℝ) * ((w11VecOf n).eval Z + (w01VecOf n).eval Z) =
      ∑ i : Fin 23, (resCoord n i : ℝ) * avgCanon Z i.1 := by
    have hH_mul : ∀ k ∈ Finset.Icc 2 K,
        (D_off : ℝ) * Hterm k (R • Z) =
        ((((720 / k.factorial) * descTail n k K * Rd ^ (K - k) * L * L * n * n * n ^ k * Rn ^ k : ℕ) : ℤ) : ℝ) *
          (sigmaVec k).eval Z := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hkn : k ≤ n := hkK.trans hKn
      have hk6 : k ≤ 6 := hkK.trans hK6
      have hdiv720 : k.factorial * (720 / k.factorial) = 720 := by interval_cases k <;> decide
      have hdt : descFact n k * descTail n k K = descFact n K := descFact_mul_descTail n k K hkK
      have hpowRd : Rd ^ k * Rd ^ (K - k) = Rd ^ K := by rw [← pow_add, Nat.add_sub_of_le hkK]
      rw [Hterm_smul, Hterm, hR_eq, div_pow, ← AcoeffQ_eq hkn, AcoeffQ, QPair.toReal]
      have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hdf : (descFact n k : ℝ) ≠ 0 := by exact_mod_cast (descFact_pos hkn).ne'
      have hRdk : (Rd : ℝ) ^ k ≠ 0 := pow_ne_zero k hRdR.ne'
      rw [← sigmaVec_eval hZ_zm hZ_norm hk2 hk6]
      have hD_fac : (D_off : ℝ) = ((k.factorial : ℝ) * (descFact n k : ℝ) * (Rd : ℝ) ^ k) *
          (((720 / k.factorial) * descTail n k K * Rd ^ (K - k) * L * L * n * n : ℕ) : ℝ) := by
        dsimp [D_off]
        have hnat : 720 * descFact n K * Rd ^ K * (L * L * n * n) =
            (k.factorial * descFact n k * Rd ^ k) * ((720 / k.factorial) * descTail n k K * Rd ^ (K - k) * L * L * n * n) := by
          calc 720 * descFact n K * Rd ^ K * (L * L * n * n)
              = (k.factorial * (720 / k.factorial)) * (descFact n k * descTail n k K) *
                  (Rd ^ k * Rd ^ (K - k)) * (L * L * n * n) := by rw [hdiv720, hdt, hpowRd]
            _ = _ := by ring
        exact_mod_cast hnat
      rw [hD_fac]
      simp only [Nat.cast_mul, Nat.cast_pow]
      dsimp only [Rn, Rd, c]
      field_simp [hkf, hdf, hRdk]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      ring
    rw [mul_add, mul_one, Finset.mul_sum, Finset.sum_congr rfl hH_mul]
    have hD_avg : (D_off : ℝ) = ∑ i : Fin 23, ((if i.1 == 0 then (D_off : ℤ) else 0 : ℤ) : ℝ) * avgCanon Z i.1 := by
      have h1 : ∀ i : Fin 23, ((if i.1 == 0 then (D_off : ℤ) else 0 : ℤ) : ℝ) * avgCanon Z i.1 =
          if i = 0 then (D_off : ℝ) else 0 := fun i => by
        by_cases h0 : i = 0
        · subst h0; simp [avgCanon_zero]
        · have hne : (i.1 == 0) = false := beq_false_of_ne (fun h => h0 (Fin.ext h))
          simp [h0, hne]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite_eq', if_pos (Finset.mem_univ 0)]
    have hres_expand : ∀ i : Fin 23,
        (resCoord n i : ℝ) =
        ((if i.1 == 0 then (D_off : ℤ) else 0 : ℤ) : ℝ) +
        (∑ k ∈ Finset.Icc 2 K,
          ((((720 / k.factorial) * descTail n k K * Rd ^ (K - k) * L * L * n * n * n ^ k * Rn ^ k : ℕ) : ℤ) : ℝ) *
            ((sigmaVec k).get i : ℝ)) -
        ((720 * descFact n K * Rd ^ K * n * n : ℕ) : ℝ) * ((uVecOf n).get i : ℝ) -
        ((720 * descFact n K * Rd ^ (K - 2) : ℕ) : ℝ) * (((w11VecOf n).get i : ℝ) + ((w01VecOf n).get i : ℝ)) := by
      intro i
      unfold resCoord
      dsimp only
      rw [foldl_int_add_range 2 (K - 1) (fun k =>
        (((720 / k.factorial) * descTail n k K * Rd ^ (K - k) * L * L * n * n * n ^ k * Rn ^ k : ℕ) : ℤ) *
          (sigmaVec k).get i)]
      have hIco_eq : Finset.Ico 2 (2 + (K - 1)) = Finset.Icc 2 K := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco_eq]
      dsimp only [D_off, K, Rn, Rd, L, c]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_sum]
    simp_rw [hres_expand, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    rw [← hD_avg]
    congr 1
    · congr 1
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold Vec23.eval; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · unfold Vec23.eval; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · unfold Vec23.eval; rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  -- Lower bound the canonical sum using `avgCanon Z 0 = 1` and `|avgCanon Z i| ≤ 1`:
  set absOff : ℕ := (List.range 22).foldl (fun acc j =>
    acc + if h : j + 1 < 23 then (resCoord n ⟨j + 1, h⟩).natAbs else 0) 0
  have habsOff_eq : (absOff : ℝ) = ∑ i ∈ Finset.univ.erase (0 : Fin 23), |(resCoord n i : ℝ)| := by
    dsimp [absOff]
    rw [foldl_nat_add_range 1 22 (fun k => if h : k < 23 then (resCoord n ⟨k, h⟩).natAbs else 0),
        Nat.cast_sum]
    refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩)
      (fun k hk => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; have := (Finset.mem_Ico.mp hk).1; omega, Finset.mem_univ _⟩)
      (fun a _ b _ h => congrArg Fin.val h)
      (fun i hi => ⟨i.1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_erase.mp hi).1; have : i.1 ≠ 0 := fun h => this (Fin.ext h); omega, i.2⟩, rfl⟩)
      (fun k hk => by
        have hlt : k < 23 := (Finset.mem_Ico.mp hk).2
        rw [dif_pos hlt, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs])
  have hsum_lb : ((resCoord n 0 - (absOff : ℤ) : ℤ) : ℝ) ≤ ∑ i : Fin 23, (resCoord n i : ℝ) * avgCanon Z i.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 23)), Fin.val_zero, avgCanon_zero, mul_one]
    push_cast; rw [habsOff_eq]
    have htri : -(∑ i ∈ Finset.univ.erase (0 : Fin 23), |(resCoord n i : ℝ)|) ≤
        ∑ i ∈ Finset.univ.erase (0 : Fin 23), (resCoord n i : ℝ) * avgCanon Z i.1 := by
      have h1 : |∑ i ∈ Finset.univ.erase (0 : Fin 23), (resCoord n i : ℝ) * avgCanon Z i.1| ≤
          ∑ i ∈ Finset.univ.erase (0 : Fin 23), |(resCoord n i : ℝ)| := by
        calc |∑ i ∈ Finset.univ.erase (0 : Fin 23), (resCoord n i : ℝ) * avgCanon Z i.1|
            ≤ ∑ i ∈ Finset.univ.erase (0 : Fin 23), |(resCoord n i : ℝ) * avgCanon Z i.1| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.univ.erase (0 : Fin 23), |(resCoord n i : ℝ)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              calc |(resCoord n i : ℝ)| * |avgCanon Z i.1|
                  ≤ |(resCoord n i : ℝ)| * 1 := mul_le_mul_of_nonneg_left (abs_avgCanon_le_one hZ_norm i.1 i.2) (abs_nonneg _)
                _ = |(resCoord n i : ℝ)| := mul_one _
      exact (abs_le.mp h1).1
    linarith
  have hlow_lb : ((resCoord n 0 - (absOff : ℤ) : ℤ) : ℝ) / (D_off : ℝ) ≤ 1 + ∑ k ∈ Finset.Icc 2 K, Hterm k (R • Z) := by
    rw [div_le_iff₀ hD_R, mul_comm]
    have hsos_nn : 0 ≤ ((720 * descFact n K * Rd ^ K * n * n : ℕ) : ℝ) * (uVecOf n).eval Z +
        ((720 * descFact n K * Rd ^ (K - 2) : ℕ) : ℝ) * ((w11VecOf n).eval Z + (w01VecOf n).eval Z) := by
      positivity
    linarith [hlow_eq, hsum_lb]
  have hchk := List.all_eq_true.mp checkOuterCertDeg6_all_4_21 (n - 4) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn4] at hchk
  unfold checkOuterCertDeg6 at hchk
  have hZ_lt : ((t7Table n : ℤ) * ((pStarDivAlphaQ n).d : ℤ) + (pStarDivAlphaQ n).n * 10000000) * (D_off : ℤ) <
      (resCoord n 0 - (absOff : ℤ)) * (10000000 * ((pStarDivAlphaQ n).d : ℤ)) := of_decide_eq_true hchk
  have hR_lt : (((t7Table n : ℝ) * ((pStarDivAlphaQ n).d : ℝ) + ((pStarDivAlphaQ n).n : ℝ) * 10000000) * (D_off : ℝ)) <
      ((resCoord n 0 - (absOff : ℤ) : ℤ) : ℝ) * (10000000 * ((pStarDivAlphaQ n).d : ℝ)) := by
    exact_mod_cast hZ_lt
  have hps_pos : (0 : ℝ) < ((pStarDivAlphaQ n).d : ℝ) := by exact_mod_cast pStarDivAlphaQ_pos hn4
  have hdiv_ineq : pStar n / alpha n + (t7Table n : ℝ) / 10000000 < ((resCoord n 0 - (absOff : ℤ) : ℤ) : ℝ) / (D_off : ℝ) := by
    rw [← pStarDivAlphaQ_eq hn4]; unfold QPair.toReal
    have hden1 : (0 : ℝ) < (10000000 : ℝ) * ((pStarDivAlphaQ n).d : ℝ) := by positivity
    have hadd : ((pStarDivAlphaQ n).n : ℝ) / ((pStarDivAlphaQ n).d : ℝ) + (t7Table n : ℝ) / 10000000 =
        ((t7Table n : ℝ) * ((pStarDivAlphaQ n).d : ℝ) + ((pStarDivAlphaQ n).n : ℝ) * 10000000) /
          (10000000 * ((pStarDivAlphaQ n).d : ℝ)) := by
      field_simp [hps_pos.ne']; ring
    rw [hadd, div_lt_div_iff₀ hden1 hD_R]
    exact hR_lt
  rw [hRZ_eq] at hlow_lb
  exact lt_of_lt_of_le hdiv_ineq hlow_lb

end BrualdiH2H1

theorem OMA.solution : OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1_H2_R1.H1 := by
  intro n hn4 hn21 X hnn hrow hcol hsph
  have hX : BrualdiH2H1.DoublyStochastic X := ⟨hnn, hrow, hcol⟩
  have hR_eq : BrualdiH2H1.outerRadius n = (if n ≤ 11 then (((if n = 4 then 543 else if n = 5 then 510 else if n = 6 then 480 else if n = 7 then 450 else if n = 8 then 430 else if n = 9 then 410 else if n = 10 then 400 else 390 : ℕ) : ℝ) / 1000) else ((Nat.sqrt (116640000 / (n - 1)) : ℕ) : ℝ) / 10000) := by
    unfold BrualdiH2H1.outerRadius; rw [if_pos hn21]
    interval_cases n <;> norm_num [BrualdiH2H1.outerRadiusQ]
  have hRsq : BrualdiH2H1.frobNormSq (X - BrualdiH2H1.uniformMat n) = (BrualdiH2H1.outerRadius n) ^ 2 := by
    rw [hR_eq]; exact hsph
  exact BrualdiH2H1.outer_4_21_deg6 hn4 hn21 hX hRsq
