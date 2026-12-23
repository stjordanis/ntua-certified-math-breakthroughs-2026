import OMAReductions.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1_H2_R1
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace BrualdiH2H2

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

/-! ### 1. Elementary symmetric polynomials and symmetric multilinear polarization -/

noncomputable def elemSymm (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      ∏ t : Fin k, x (c t)

noncomputable def symmPol (k : ℕ) {n : ℕ} (v : Fin k → Fin n → ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    ∑ c ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      ∏ t : Fin k, v t (c t)

lemma symmPol_diag (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    symmPol k (fun _ => x) = elemSymm k x := rfl

lemma sigma_eq_sum_symmPol (k : ℕ) {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    sigma k Y = ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      symmPol k (fun t => Y (r t)) := by
  unfold sigma symmPol
  rw [Finset.mul_sum]

lemma symmPol_perm (k : ℕ) {n : ℕ} (π : Perm (Fin k)) (v : Fin k → Fin n → ℝ) :
    symmPol k (v ∘ π) = symmPol k v := by
  unfold symmPol
  congr 1
  refine Finset.sum_bij (fun c _ => c ∘ π.symm) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.comp π.symm.injective
  · intro c₁ _ c₂ _ h
    funext t
    have := congrFun h (π t)
    simpa using this
  · intro c hc
    refine ⟨c ∘ π, ?_, by funext t; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.comp π.injective
  · intro c _
    have h := Equiv.prod_comp π (fun t => v t (c (π.symm t)))
    simpa [Function.comp_apply] using h

lemma symmPol_update_add (k : ℕ) {n : ℕ} (v : Fin k → Fin n → ℝ) (t₀ : Fin k)
    (u w : Fin n → ℝ) :
    symmPol k (Function.update v t₀ (u + w)) =
      symmPol k (Function.update v t₀ u) + symmPol k (Function.update v t₀ w) := by
  unfold symmPol
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
  have hrest : ∀ x : Fin n → ℝ,
      ∏ t ∈ Finset.univ.erase t₀, Function.update v t₀ x t (c t) =
      ∏ t ∈ Finset.univ.erase t₀, v t (c t) := fun x =>
    Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [hrest, hrest, hrest]
  simp only [Function.update_self, Pi.add_apply]
  ring

lemma symmPol_update_smul (k : ℕ) {n : ℕ} (v : Fin k → Fin n → ℝ) (t₀ : Fin k)
    (α : ℝ) (u : Fin n → ℝ) :
    symmPol k (Function.update v t₀ (α • u)) = α * symmPol k (Function.update v t₀ u) := by
  unfold symmPol
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
  have hrest : ∀ x : Fin n → ℝ,
      ∏ t ∈ Finset.univ.erase t₀, Function.update v t₀ x t (c t) =
      ∏ t ∈ Finset.univ.erase t₀, v t (c t) := fun x =>
    Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [hrest, hrest]
  simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
  ring

lemma symmPol_update_zero (k : ℕ) {n : ℕ} (v : Fin k → Fin n → ℝ) (t₀ : Fin k) :
    symmPol k (Function.update v t₀ 0) = 0 := by
  have h := symmPol_update_smul k v t₀ 0 (0 : Fin n → ℝ)
  simpa using h

private lemma coeff_prod_one_add_X {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n)) (m : ℕ) :
    (∏ i ∈ s, (1 + Polynomial.C (x i) * Polynomial.X)).coeff m =
    ∑ t ∈ s.powersetCard m, ∏ i ∈ t, x i := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.prod_empty, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty,
          Polynomial.coeff_one]
      simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add,
        mul_assoc, Polynomial.coeff_C_mul]
    cases m with
    | zero =>
      simp [ih 0, Finset.powersetCard_zero]
    | succ m =>
      rw [Polynomial.coeff_X_mul, ih (m + 1), ih m, Finset.powersetCard_succ_insert ha,
          Finset.sum_union]
      · rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ hEq => by
          have h1 : a ∉ u₁ := fun h => ha ((Finset.mem_powersetCard.mp hu₁).1 h)
          have h2 : a ∉ u₂ := fun h => ha ((Finset.mem_powersetCard.mp hu₂).1 h)
          rw [← Finset.erase_insert h1, hEq, Finset.erase_insert h2])]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
        rw [Finset.prod_insert hau]
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu2 with ⟨v, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hu1).1 (Finset.mem_insert_self a v))

lemma elemSymm_eq_coeff_prod {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    elemSymm k x = (∏ i : Fin n, (1 + Polynomial.C (x i) * Polynomial.X)).coeff k := by
  rw [coeff_prod_one_add_X x Finset.univ k]
  unfold elemSymm
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [inv_mul_eq_iff_eq_mul₀ hkf]
  -- Partition `c : Fin k ↪ Fin n` by its image `S ∈ univ.powersetCard k` (each `S` has `k!` orderings)!
  have hpart : Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop) =
      (Finset.univ.powersetCard k).biUnion (fun S =>
        (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
          (fun c => Finset.univ.image c = S)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
               Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hc => ⟨Finset.univ.image c, (Finset.card_image_of_injective _ hc).trans (by simp), hc, rfl⟩,
           fun ⟨_, _, hc, _⟩ => hc⟩
  rw [hpart, Finset.sum_biUnion, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hterm : ∀ c ∈ (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
        (fun c => Finset.univ.image c = S), (∏ t : Fin k, x (c t)) = ∏ i ∈ S, x i := by
      intro c hc
      have hcinj := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      have hcimg := (Finset.mem_filter.mp hc).2
      rw [← hcimg, Finset.prod_image (fun a _ b _ hab => hcinj hab)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hbij : ((Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
        (fun c => Finset.univ.image c = S)).card = Fintype.card (Fin k ≃ S) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun c hc =>
          let h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          let h2 := (Finset.mem_filter.mp hc).2
          Equiv.ofBijective
            (fun t => ⟨c t, h2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ t)⟩)
            ⟨fun a b hab => h1 (congrArg Subtype.val hab),
             fun ⟨y, hy⟩ => by
               rw [← h2] at hy
               rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
               exact ⟨t, rfl⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ _ c₂ _ hEq => funext fun t => congrArg (fun e : Fin k ≃ S => (e t).1) hEq)
        (fun e _ => ⟨fun t => (e t).1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun a b hab => e.injective (Subtype.ext hab), ?_⟩
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht⟩ => ht ▸ (e t).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩,
          by ext t; rfl⟩)
    rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
  · intro S₁ _ S₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro c h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-! ### 2. Parseval / discrete Fourier Cauchy bound: `e_k(x)^2 ≤ (e / k)^k` -/

private lemma roots_of_unity_orth {N : ℕ} (hN_pos : 0 < N) (a b : Fin N) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    (∑ m : Fin N, ζ ^ (m.val * a.val) * starRingEnd ℂ (ζ ^ (m.val * b.val))) =
      if a = b then (N : ℂ) else 0 := by
  intro ζ
  have hζ_norm : Complex.normSq ζ = 1 := by
    dsimp [ζ]
    rw [show (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hζ_pow_N : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hNne]
    rw [this, Complex.exp_two_pi_mul_I]
  have hconj : ∀ (m : ℕ), starRingEnd ℂ (ζ ^ m) = ζ⁻¹ ^ m := by
    intro m
    rw [map_pow]
    congr 1
    have hmul : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, hζ_norm]; simp
    exact eq_inv_of_mul_eq_one_right hmul
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hterm : ∀ m : Fin N, ζ ^ (m.val * a.val) * starRingEnd ℂ (ζ ^ (m.val * a.val)) = 1 := fun m => by
      rw [Complex.mul_conj, map_pow Complex.normSq, hζ_norm, one_pow]; simp
    rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hab, ↓reduceIte]
    let w : ℂ := ζ ^ a.val * (ζ ^ b.val)⁻¹
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      have hEq : ζ ^ a.val = ζ ^ b.val := by
        have hb_ne : ζ ^ b.val ≠ 0 := pow_ne_zero _ (fun h0 => by rw [h0] at hζ_norm; simp at hζ_norm)
        exact (mul_inv_eq_one₀ hb_ne).mp hw1
      dsimp [ζ] at hEq
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at hEq
      rcases hEq with ⟨t, ht⟩
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hEq2 : ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ) = (t : ℂ) := by
        have : ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ) * (2 * Real.pi * Complex.I) =
            (t : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination ht
        exact mul_right_cancel₀ hpi_ne this
      have hEq3 : (a.val : ℤ) - (b.val : ℤ) = t * (N : ℤ) := by
        have hc : ((a.val : ℂ) - (b.val : ℂ)) = (t : ℂ) * (N : ℂ) := (div_eq_iff hNne).mp hEq2
        have : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) = ((t * (N : ℤ) : ℤ) : ℂ) := by
          push_cast; exact hc
        exact_mod_cast this
      have haN : (a.val : ℤ) < (N : ℤ) := by exact_mod_cast a.isLt
      have hbN : (b.val : ℤ) < (N : ℤ) := by exact_mod_cast b.isLt
      have ht0 : t = 0 := by nlinarith
      subst ht0
      have : a.val = b.val := by omega
      exact hab (Fin.ext this)
    have hwN : w ^ N = 1 := by
      dsimp [w]
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm a.val N, pow_mul, hζ_pow_N, one_pow,
          ← pow_mul, mul_comm b.val N, pow_mul, hζ_pow_N, one_pow, inv_one, one_mul]
    have hsum_w : (∑ m : Fin N, ζ ^ (m.val * a.val) * starRingEnd ℂ (ζ ^ (m.val * b.val))) =
        ∑ m ∈ Finset.range N, w ^ m := by
      rw [Fin.sum_univ_eq_sum_range (fun m => ζ ^ (m * a.val) * starRingEnd ℂ (ζ ^ (m * b.val))) N]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [w]
      rw [hconj, mul_pow, ← pow_mul, mul_comm a.val m]
      congr 1
      rw [← inv_pow ζ b.val, ← pow_mul, mul_comm b.val m]
    rw [hsum_w]
    have hgeom := geom_sum_mul w N
    rw [hwN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

private lemma cauchy_pt_bound {n : ℕ} (x : Fin n → ℝ)
    (hsum : ∑ i : Fin n, x i = 0) (hnorm : ∑ i : Fin n, (x i) ^ 2 = 1)
    {k : ℕ} (w : ℂ) (hw_ns : Complex.normSq w = (k : ℝ)) :
    Complex.normSq (∏ i : Fin n, (1 + (x i : ℂ) * w)) ≤ Real.exp (k : ℝ) := by
  rw [map_prod]
  calc ∏ i : Fin n, Complex.normSq (1 + (x i : ℂ) * w)
      ≤ ∏ i : Fin n, Real.exp (2 * x i * w.re + (x i) ^ 2 * (k : ℝ)) := by
        refine Finset.prod_le_prod (fun i _ => Complex.normSq_nonneg _) fun i _ => ?_
        have hns : Complex.normSq (1 + (x i : ℂ) * w) = 1 + 2 * x i * w.re + (x i) ^ 2 * (k : ℝ) := by
          rw [Complex.normSq_apply]
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                     zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
          have hwn : w.re * w.re + w.im * w.im = (k : ℝ) := by
            rw [← Complex.normSq_apply]; exact hw_ns
          linear_combination (x i) ^ 2 * hwn
        rw [hns]
        have := Real.add_one_le_exp (2 * x i * w.re + (x i) ^ 2 * (k : ℝ))
        linarith
    _ = Real.exp (∑ i : Fin n, (2 * x i * w.re + (x i) ^ 2 * (k : ℝ))) := (Real.exp_sum _ _).symm
    _ = Real.exp (k : ℝ) := by
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have h1 : ∑ i : Fin n, 2 * x i = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
        rw [h1, zero_mul, zero_add, hnorm, one_mul]

private lemma elemSymm_parseval {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    let N := n + 1
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    (∑ m : Fin N, Complex.normSq (∏ i : Fin n, (1 + (x i : ℂ) * ((r : ℂ) * ζ ^ m.val)))) =
      (N : ℝ) * ∑ j : Fin N, (elemSymm j.val x) ^ 2 * (r ^ 2) ^ j.val := by
  intro N ζ
  have hN_pos : 0 < N := Nat.succ_pos n
  have horth : ∀ a b : Fin N,
      (∑ m : Fin N, ζ ^ (m.val * a.val) * starRingEnd ℂ (ζ ^ (m.val * b.val))) =
        if a = b then (N : ℂ) else 0 := roots_of_unity_orth hN_pos
  let P : ℝ[X] := ∏ i : Fin n, (1 + Polynomial.C (x i) * Polynomial.X)
  have hPdeg : P.natDegree ≤ n := by
    calc P.natDegree ≤ ∑ i : Fin n, (1 + Polynomial.C (x i) * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ (fun i : Fin n => 1 + Polynomial.C (x i) * Polynomial.X)
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (f := fun i : Fin n => (1 + Polynomial.C (x i) * Polynomial.X).natDegree) fun i _ =>
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
      _ = n := by simp
  have hPval : ∀ w : ℂ, (∏ i : Fin n, (1 + (x i : ℂ) * w)) =
      ∑ j : Fin N, (elemSymm j.val x : ℂ) * w ^ j.val := by
    intro w
    have hmap : (P.map (algebraMap ℝ ℂ)).eval w = ∏ i : Fin n, (1 + (x i : ℂ) * w) := by
      dsimp [P]; rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    have hmap_deg : (P.map (algebraMap ℝ ℂ)).natDegree < N :=
      Nat.lt_succ_of_le ((Polynomial.natDegree_map_le).trans hPdeg)
    rw [← hmap, Polynomial.eval_eq_sum_range' hmap_deg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, elemSymm_eq_coeff_prod]; rfl
  have hC : ((∑ m : Fin N, Complex.normSq (∏ i : Fin n, (1 + (x i : ℂ) * ((r : ℂ) * ζ ^ m.val))) : ℝ) : ℂ) =
      ((N : ℝ) * ∑ j : Fin N, (elemSymm j.val x) ^ 2 * (r ^ 2) ^ j.val : ℝ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    have hterm : ∀ m : Fin N,
        (Complex.normSq (∏ i : Fin n, (1 + (x i : ℂ) * ((r : ℂ) * ζ ^ m.val))) : ℂ) =
        ∑ a : Fin N, ∑ b : Fin N,
          ((elemSymm a.val x * elemSymm b.val x * r ^ a.val * r ^ b.val : ℝ) : ℂ) *
            (ζ ^ (m.val * a.val) * starRingEnd ℂ (ζ ^ (m.val * b.val))) := by
      intro m
      rw [← Complex.mul_conj, hPval, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_pow, mul_pow, map_mul, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal,
          ← pow_mul, ← pow_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    have hsimp : ∀ a : Fin N,
        (∑ b : Fin N, ∑ m : Fin N,
          ((elemSymm a.val x * elemSymm b.val x * r ^ a.val * r ^ b.val : ℝ) : ℂ) *
            (ζ ^ (m.val * a.val) * starRingEnd ℂ (ζ ^ (m.val * b.val)))) =
        (N : ℂ) * (((elemSymm a.val x) ^ 2 * (r ^ 2) ^ a.val : ℝ) : ℂ) := by
      intro a
      have h1 : ∀ b : Fin N,
          (∑ m : Fin N, ((elemSymm a.val x * elemSymm b.val x * r ^ a.val * r ^ b.val : ℝ) : ℂ) *
            (ζ ^ (m.val * a.val) * starRingEnd ℂ (ζ ^ (m.val * b.val)))) =
          if a = b then (N : ℂ) * (((elemSymm a.val x) ^ 2 * (r ^ 2) ^ a.val : ℝ) : ℂ) else 0 := by
        intro b
        rw [← Finset.mul_sum, horth a b]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
          rw [← pow_mul, mul_comm 2 a.val, pow_mul, sq]; ring
        · simp [hab]
      rw [Finset.sum_congr rfl (fun b _ => h1 b)]
      simp
    rw [Finset.sum_congr rfl (fun a _ => hsimp a), ← Finset.mul_sum]
  exact Complex.ofReal_injective hC

/-- Discrete Parseval identity over `(n + 1)`-th roots of unity gives `e_k(x)^2 ≤ (e / k)^k`
for any centered unit vector `x ∈ ℝ^n` and `1 ≤ k ≤ n`. -/
theorem elemSymm_sq_le_cauchy {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (hsum : ∑ i : Fin n, x i = 0) (hnorm : ∑ i : Fin n, (x i) ^ 2 = 1) :
    (elemSymm k x) ^ 2 ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
  let N := n + 1
  have hN_pos : 0 < N := Nat.succ_pos n
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let r : ℝ := Real.sqrt (k : ℝ)
  have hr_sq : r ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_norm : Complex.normSq ζ = 1 := by
    dsimp [ζ]
    rw [show (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hparseval := elemSymm_parseval x r
  -- Pointwise bound: for every m, normSq (∏ i, (1 + x_i * r * ζ^m)) ≤ exp(k)!
  have hpt : ∀ m : Fin N,
      Complex.normSq (∏ i : Fin n, (1 + (x i : ℂ) * ((r : ℂ) * ζ ^ m.val))) ≤ Real.exp (k : ℝ) := fun m =>
    cauchy_pt_bound x hsum hnorm ((r : ℂ) * ζ ^ m.val) (by
      rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hr_sq, map_pow Complex.normSq, hζ_norm, one_pow, mul_one])
  -- Extract the k-th term from the nonnegative Parseval sum!
  have hsum_le : (N : ℝ) * ∑ j : Fin N, (elemSymm j.val x) ^ 2 * (r ^ 2) ^ j.val ≤ (N : ℝ) * Real.exp (k : ℝ) := by
    rw [← hparseval]
    calc ∑ m : Fin N, Complex.normSq (∏ i : Fin n, (1 + (x i : ℂ) * ((r : ℂ) * ζ ^ m.val)))
        ≤ ∑ _m : Fin N, Real.exp (k : ℝ) := Finset.sum_le_sum fun m _ => hpt m
      _ = (N : ℝ) * Real.exp (k : ℝ) := by simp
  have hk_term : (elemSymm k x) ^ 2 * (k : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have h1 : ∑ j : Fin N, (elemSymm j.val x) ^ 2 * (r ^ 2) ^ j.val ≤ Real.exp (k : ℝ) :=
      le_of_mul_le_mul_left hsum_le hNR
    let f : Fin N → ℝ := fun j => (elemSymm j.val x) ^ 2 * (r ^ 2) ^ j.val
    have hsingle : f ⟨k, Nat.lt_succ_of_le hkn⟩ ≤ ∑ j : Fin N, f j :=
      Finset.single_le_sum (f := f) (fun j _ => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg r) _))
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin N))
    have hfk : f ⟨k, Nat.lt_succ_of_le hkn⟩ = (elemSymm k x) ^ 2 * (k : ℝ) ^ k := by
      dsimp [f]; rw [hr_sq]
    rw [hfk] at hsingle
    exact hsingle.trans h1
  rw [div_pow, le_div_iff₀ (pow_pos hkR k), ← Real.exp_nat_mul, mul_one]
  exact hk_term

/-! ### 3. Exact two-value constant `Enk` and KKR two-value reduction -/

/-- Exact integer polynomial `(1 + (n - j) X)^j * (1 - j X)^(n - j)` for KKR two-value bound. -/
noncomputable def twoValPoly (n j : ℕ) : ℤ[X] :=
  (1 + Polynomial.C ((n - j : ℕ) : ℤ) * Polynomial.X) ^ j *
  (1 - Polynomial.C (j : ℤ) * Polynomial.X) ^ (n - j)

noncomputable def twoValCoeff (n j k : ℕ) : ℤ := (twoValPoly n j).coeff k

noncomputable def EnkSq (n k : ℕ) : ℝ :=
  if h : 2 ≤ n then
    (Finset.Ico 1 n).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      (fun j => ((twoValCoeff n j k : ℝ) ^ 2) / ((n * j * (n - j) : ℝ) ^ k))
  else 0

noncomputable def Enk (n k : ℕ) : ℝ := Real.sqrt (EnkSq n k)

lemma EnkSq_nonneg (n k : ℕ) : 0 ≤ EnkSq n k := by
  unfold EnkSq
  split_ifs with h
  · refine le_trans ?_ (Finset.le_sup' (f := fun j => ((twoValCoeff n j k : ℝ) ^ 2) / ((n * j * (n - j) : ℝ) ^ k))
      (show 1 ∈ Finset.Ico 1 n from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    have h1 : (0 : ℝ) ≤ (n : ℝ) * (1 : ℕ) * ((n : ℝ) - (1 : ℕ)) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      push_cast; nlinarith
    exact div_nonneg (sq_nonneg _) (pow_nonneg h1 k)
  · rfl

lemma Enk_nonneg (n k : ℕ) : 0 ≤ Enk n k := Real.sqrt_nonneg _

lemma Enk_sq (n k : ℕ) : (Enk n k) ^ 2 = EnkSq n k := Real.sq_sqrt (EnkSq_nonneg n k)

/-- Exact evaluation of `elemSymm k x` when `x` takes only two values with multiplicities `j` and `n - j`. -/
private lemma elemSymm_two_values {n k j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (x : Fin n → ℝ) (hsum : ∑ i : Fin n, x i = 0) (hnorm : ∑ i : Fin n, (x i) ^ 2 = 1)
    (S : Finset (Fin n)) (hScard : S.card = j) (u v : ℝ)
    (hSu : ∀ i ∈ S, x i = u) (hSv : ∀ i ∉ S, x i = v) :
    (elemSymm k x) ^ 2 ≤ ((twoValCoeff n j k : ℝ) ^ 2) / ((n * j * (n - j) : ℝ) ^ k) := by
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hnjR : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hSc_card : (Finset.univ \ S).card = n - j := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hScard]
  -- Line sum & norm equations: j*u + (n-j)*v = 0 and j*u^2 + (n-j)*v^2 = 1
  have hlin : (j : ℝ) * u + ((n - j : ℕ) : ℝ) * v = 0 := by
    have hS1 : ∑ i ∈ S, x i = (j : ℝ) * u := by
      rw [Finset.sum_congr rfl (fun i hi => hSu i hi), Finset.sum_const, hScard, nsmul_eq_mul]
    have hS2 : ∑ i ∈ Finset.univ \ S, x i = ((n - j : ℕ) : ℝ) * v := by
      rw [Finset.sum_congr rfl (fun i hi => hSv i (Finset.mem_sdiff.mp hi).2),
          Finset.sum_const, hSc_card, nsmul_eq_mul]
    have htot := Finset.sum_sdiff (f := x) (Finset.subset_univ S)
    linarith
  have hquad : (j : ℝ) * u ^ 2 + ((n - j : ℕ) : ℝ) * v ^ 2 = 1 := by
    have hS1 : ∑ i ∈ S, (x i) ^ 2 = (j : ℝ) * u ^ 2 := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hSu i hi]), Finset.sum_const, hScard, nsmul_eq_mul]
    have hS2 : ∑ i ∈ Finset.univ \ S, (x i) ^ 2 = ((n - j : ℕ) : ℝ) * v ^ 2 := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hSv i (Finset.mem_sdiff.mp hi).2]),
          Finset.sum_const, hSc_card, nsmul_eq_mul]
    have htot := Finset.sum_sdiff (f := fun i => (x i) ^ 2) (Finset.subset_univ S)
    linarith
  -- Let s = u / (n - j) = -v / j, so u = (n - j) * s, v = -j * s, and s^2 = 1 / (n * j * (n - j))!
  set s := u / ((n - j : ℕ) : ℝ)
  have hu_eq : u = ((n - j : ℕ) : ℝ) * s := by dsimp [s]; field_simp [hnjR.ne']
  have hv_eq : v = -(j : ℝ) * s := by
    rw [hu_eq] at hlin
    have : ((n - j : ℕ) : ℝ) * (v + (j : ℝ) * s) = 0 := by linarith
    have hv0 := (mul_eq_zero.mp this).resolve_left hnjR.ne'
    linarith
  have hnj_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
  have hs_sq : s ^ 2 = 1 / ((n : ℝ) * (j : ℝ) * ((n : ℝ) - (j : ℝ))) := by
    rw [hu_eq, hv_eq] at hquad
    have hfact : (n : ℝ) * (j : ℝ) * ((n - j : ℕ) : ℝ) * s ^ 2 = 1 := by
      have : (j : ℝ) + ((n - j : ℕ) : ℝ) = (n : ℝ) := by rw [hnj_cast]; ring
      nlinarith [hquad, this]
    rw [← hnj_cast]
    have hden_ne : (n : ℝ) * (j : ℝ) * ((n - j : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hden_ne]
    linarith
  -- Compute `elemSymm k x = s^k * twoValCoeff n j k`!
  rw [elemSymm_eq_coeff_prod]
  have hprod : (∏ i : Fin n, (1 + Polynomial.C (x i) * Polynomial.X)) =
      (1 + Polynomial.C (((n - j : ℕ) : ℝ) * s) * Polynomial.X) ^ j *
      (1 - Polynomial.C ((j : ℝ) * s) * Polynomial.X) ^ (n - j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    congr 1
    · rw [Finset.prod_congr rfl (fun i hi => by rw [hSu i hi, hu_eq]),
          Finset.prod_const, hScard]
    · have hneg : 1 + Polynomial.C (-(j : ℝ) * s) * Polynomial.X =
          1 - Polynomial.C ((j : ℝ) * s) * Polynomial.X := by
        rw [neg_mul, map_neg, neg_mul, sub_eq_add_neg]
      rw [Finset.prod_congr rfl (fun i hi => by
            rw [hSv i (Finset.mem_sdiff.mp hi).2, hv_eq, hneg]),
          Finset.prod_const, hSc_card]
  -- Compare coefficients with `(twoValPoly n j).map (Int.castRingHom ℝ)` scaled by `s^k`!
  have hscale : ∀ (P : ℝ[X]) (m : ℕ), (P.comp (Polynomial.C s * Polynomial.X)).coeff m = s ^ m * P.coeff m := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro m; rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
    | monomial d a =>
      intro m
      rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      split_ifs with hdm
      · subst hdm; ring
      · simp
  have hcomp : (1 + Polynomial.C (((n - j : ℕ) : ℝ) * s) * Polynomial.X) ^ j *
      (1 - Polynomial.C ((j : ℝ) * s) * Polynomial.X) ^ (n - j) =
      ((twoValPoly n j).map (Int.castRingHom ℝ)).comp (Polynomial.C s * Polynomial.X) := by
    unfold twoValPoly
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
               Polynomial.map_one, Polynomial.map_X, eq_intCast,
               Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
               Polynomial.one_comp, Polynomial.X_comp,
               Polynomial.map_natCast, Polynomial.natCast_comp, Int.cast_natCast]
    congr 1
    · congr 1; rw [Polynomial.C_mul, Polynomial.C_eq_natCast]; ring
    · congr 1; rw [Polynomial.C_mul, Polynomial.C_eq_natCast]; ring
  rw [hprod, hcomp, hscale, Polynomial.coeff_map, eq_intCast]
  have hcoeff : ((twoValPoly n j).coeff k : ℝ) = (twoValCoeff n j k : ℝ) := rfl
  rw [hcoeff, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hs_sq, one_div_pow, mul_comm, mul_one_div]

/-- Perturbing a monic real-rooted polynomial with simple roots by small `± ε` keeps all roots real. -/
private lemma splits_add_const_of_simple_roots (S : Finset ℝ) (hSne : S.Nonempty) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| ≤ ε →
      ((∏ r ∈ S, (Polynomial.X - Polynomial.C r)) + Polynomial.C δ).Splits := by
  let h : ℝ[X] := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnd : L.Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort _
  have hL_nodup : L.Nodup := Finset.sort_nodup S _
  have h_eq : h = (L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    dsimp [h, L]
    have hperm : S.toList.Perm (S.sort (· ≤ ·)) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList S) (Finset.sort_nodup _ _)]
      intro x; simp [Finset.mem_sort]
    have h1 : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) =
        (S.toList.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      rw [Finset.prod_eq_multiset_prod, ← Multiset.coe_toList S.val]
      rfl
    rw [h1]
    exact (hperm.map _).prod_eq
  -- Build `m + 1` interleaved test points `a_0 < r_0 < a_1 < r_1 < ... < r_{m-1} < a_m` where `h(a_k)` alternates sign!
  set m := L.length
  have hm_pos : 0 < m := by rw [hL_len]; exact Finset.card_pos.mpr hSne
  let r : Fin m → ℝ := fun i => L.get i
  have hr_strict : StrictMono r := fun i j hij => List.pairwise_iff_get.mp hL_sorted i j hij
  let a : Fin (m + 1) → ℝ := fun k =>
    if h0 : k.val = 0 then r ⟨0, hm_pos⟩ - 1
    else if hm : k.val = m then r ⟨m - 1, by omega⟩ + 1
    else (r ⟨k.val - 1, by omega⟩ + r ⟨k.val, by omega⟩) / 2
  have ha_lt_r : ∀ i : Fin m, a (Fin.castSucc i) < r i := by
    intro i
    by_cases h0 : i.val = 0
    · have hEq : a (Fin.castSucc i) = r ⟨0, hm_pos⟩ - 1 := by simp only [a, Fin.val_castSucc, h0, ↓reduceDIte]
      have hr0 : r i = r ⟨0, hm_pos⟩ := congrArg r (Fin.ext h0)
      rw [hEq, hr0]; linarith
    · have hm' : ¬ i.val = m := by omega
      have hEq : a (Fin.castSucc i) = (r ⟨i.val - 1, by omega⟩ + r i) / 2 := by
        simp only [a, Fin.val_castSucc, h0, hm', ↓reduceDIte]
      have hlt : r ⟨i.val - 1, by omega⟩ < r i := hr_strict (by simp [Fin.lt_def]; omega)
      rw [hEq]; linarith
  have hr_lt_a : ∀ i : Fin m, r i < a i.succ := by
    intro i
    have h0 : ¬ i.val + 1 = 0 := by omega
    by_cases hm' : i.val + 1 = m
    · have hEq : a i.succ = r ⟨m - 1, by omega⟩ + 1 := by
        simp only [a, Fin.val_succ, hm', hm_pos.ne', ↓reduceDIte]
      have hrm : r i = r ⟨m - 1, by omega⟩ := congrArg r (Fin.ext (by dsimp; omega))
      rw [hEq, hrm]; linarith
    · have hEq : a i.succ = (r i + r ⟨i.val + 1, by omega⟩) / 2 := by
        simp only [a, Fin.val_succ, h0, hm', ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      have hlt : r i < r ⟨i.val + 1, by omega⟩ := hr_strict (by simp [Fin.lt_def])
      rw [hEq]; linarith
  -- At `a k`, the product `h.eval (a k) = ∏ i, (a k - r i)` has sign `(-1)^(m - k)` (nonzero)!
  have ha_sgn : ∀ k : Fin (m + 1), 0 < ((-1 : ℝ) ^ (m - k.val)) * h.eval (a k) := by
    intro k
    have heval : h.eval (a k) = ∏ i : Fin m, (a k - r i) := by
      rw [h_eq, Polynomial.eval_list_prod]
      have h1 : (L.map (fun x => Polynomial.X - Polynomial.C x)).map (Polynomial.eval (a k)) =
          List.ofFn (fun i : Fin m => a k - r i) := by
        rw [List.map_map]
        refine List.ext_getElem (by simp [m]) fun t ht1 ht2 => by simp [r]
      rw [h1, List.prod_ofFn]
    rw [heval]
    have hsign_prod : (-1 : ℝ) ^ (m - k.val) = ∏ i : Fin m, if i.val < k.val then (1 : ℝ) else -1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin m => ¬ i.val < k.val)).card = m - k.val := by
        have hEq : Finset.univ.filter (fun i : Fin m => ¬ i.val < k.val) =
            (Finset.Ico k.val m).attach.map ⟨fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩,
              fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨i.val, Finset.mem_Ico.mpr ⟨h, i.isLt⟩, rfl⟩,
                 fun ⟨v, hv, hEq⟩ => by subst hEq; exact (Finset.mem_Ico.mp hv).1⟩
        rw [hEq, Finset.card_map, Finset.card_attach, Nat.card_Ico]
      exact hcard.symm
    rw [hsign_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i _ => ?_
    by_cases hik : i.val < k.val
    · simp only [hik, ↓reduceIte, one_mul]
      -- r i < a i.succ ≤ a k (since i.succ ≤ k)
      have hle : a i.succ ≤ a k := by
        by_cases hEq : i.succ = k
        · rw [hEq]
        · have hne_val : i.val + 1 ≠ k.val := fun h => hEq (Fin.ext (by simp [h]))
          have hlt : i.val + 1 < k.val := by omega
          have h1 : a i.succ < r ⟨i.val + 1, by omega⟩ := ha_lt_r ⟨i.val + 1, by omega⟩
          have h2 : r ⟨i.val + 1, by omega⟩ ≤ r ⟨k.val - 1, by omega⟩ :=
            hr_strict.monotone (by simp [Fin.le_def]; omega)
          have h3 : r ⟨k.val - 1, by omega⟩ < a k := by
            have hk' : (⟨k.val - 1, by omega⟩ : Fin m).succ = k := Fin.ext (by simp; omega)
            have := hr_lt_a ⟨k.val - 1, by omega⟩
            rwa [hk'] at this
          linarith
      linarith [hr_lt_a i]
    · simp only [hik, ↓reduceIte, neg_one_mul, neg_pos, sub_neg]
      -- a k ≤ a i.castSucc < r i
      have hle : a k ≤ a (Fin.castSucc i) := by
        by_cases hEq : k = Fin.castSucc i
        · rw [hEq]
        · have hne_val : k.val ≠ i.val := fun h => hEq (Fin.ext (by simp [h]))
          have hlt : k.val < i.val := by omega
          have h1 : a k < r ⟨k.val, by omega⟩ := by
            have hk' : Fin.castSucc (⟨k.val, by omega⟩ : Fin m) = k := Fin.ext rfl
            have := ha_lt_r ⟨k.val, by omega⟩
            rwa [hk'] at this
          have h2 : r ⟨k.val, by omega⟩ ≤ r ⟨i.val - 1, by omega⟩ :=
            hr_strict.monotone (by simp [Fin.le_def]; omega)
          have h3 : r ⟨i.val - 1, by omega⟩ < a (Fin.castSucc i) := by
            have hi' : (⟨i.val - 1, by omega⟩ : Fin m).succ = Fin.castSucc i := Fin.ext (by simp; omega)
            have := hr_lt_a ⟨i.val - 1, by omega⟩
            rwa [hi'] at this
          linarith
      linarith [ha_lt_r i]
  -- Choose ε = (1/2) * min_k |h.eval (a k)| > 0!
  rcases Finset.exists_min_image Finset.univ (fun k : Fin (m + 1) => |h.eval (a k)|) ⟨0, Finset.mem_univ _⟩ with
    ⟨k₀, _, hk₀⟩
  have hmin_pos : 0 < |h.eval (a k₀)| := abs_pos.mpr fun h0 => by
    have := ha_sgn k₀; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  refine ⟨|h.eval (a k₀)| / 2, half_pos hmin_pos, fun δ hδ => ?_⟩
  let q : ℝ[X] := h + Polynomial.C δ
  have hq_sgn : ∀ k : Fin (m + 1), 0 < ((-1 : ℝ) ^ (m - k.val)) * q.eval (a k) := by
    intro k
    have h1 := ha_sgn k
    have h2 : |h.eval (a k₀)| ≤ |h.eval (a k)| := hk₀ k (Finset.mem_univ k)
    have hsign_abs : |(-1 : ℝ) ^ (m - k.val)| = 1 := by simp
    have hpos_eq : ((-1 : ℝ) ^ (m - k.val)) * h.eval (a k) = |h.eval (a k)| := by
      have : |((-1 : ℝ) ^ (m - k.val)) * h.eval (a k)| = |h.eval (a k)| := by rw [abs_mul, hsign_abs, one_mul]
      rw [← this, abs_of_pos h1]
    have hbound : |((-1 : ℝ) ^ (m - k.val)) * δ| ≤ |h.eval (a k₀)| / 2 := by
      rw [abs_mul, hsign_abs, one_mul]; exact hδ
    have hbound2 : -(|h.eval (a k₀)| / 2) ≤ ((-1 : ℝ) ^ (m - k.val)) * δ := (abs_le.mp hbound).1
    simp only [q, Polynomial.eval_add, Polynomial.eval_C, mul_add]
    linarith
  -- By IVT on each interval [a i.castSucc, a i.succ], q has a root in the open interval (a i.castSucc, a i.succ)!
  have hroot_in : ∀ i : Fin m, ∃ x ∈ Set.Ioo (a (Fin.castSucc i)) (a i.succ), q.eval x = 0 := by
    intro i
    have hle : a (Fin.castSucc i) ≤ a i.succ := (lt_trans (ha_lt_r i) (hr_lt_a i)).le
    have h1 := hq_sgn (Fin.castSucc i)
    have h2 := hq_sgn i.succ
    have hsub : m - i.val = (m - (i.val + 1)) + 1 := by omega
    simp only [Fin.val_castSucc, hsub, pow_succ] at h1
    simp only [Fin.val_succ] at h2
    -- So q.eval (a i.castSucc) and q.eval (a i.succ) have strictly opposite signs!
    have hprod_neg : q.eval (a (Fin.castSucc i)) * q.eval (a i.succ) < 0 := by
      have hsq : ((-1 : ℝ) ^ (m - (i.val + 1))) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hmul := mul_pos h1 h2
      have : ((-1 : ℝ) ^ (m - (i.val + 1)) * -1 * q.eval (a (Fin.castSucc i))) *
             ((-1 : ℝ) ^ (m - (i.val + 1)) * q.eval (a i.succ)) =
             -(q.eval (a (Fin.castSucc i)) * q.eval (a i.succ)) := by
        calc _ = -(((-1 : ℝ) ^ (m - (i.val + 1))) ^ 2 * (q.eval (a (Fin.castSucc i)) * q.eval (a i.succ))) := by ring
          _ = _ := by rw [hsq, one_mul]
      linarith
    have hcont : ContinuousOn (fun x => q.eval x) (Set.Icc (a (Fin.castSucc i)) (a i.succ)) :=
      q.continuous.continuousOn
    rcases lt_or_gt_of_ne (show q.eval (a (Fin.castSucc i)) ≠ 0 from fun h0 => by rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg) with hneg | hpos
    · have hpos2 : 0 < q.eval (a i.succ) := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (q.eval (a (Fin.castSucc i))) (q.eval (a i.succ)) := ⟨hneg.le, hpos2.le⟩
      rcases intermediate_value_Icc hle hcont h0mem with ⟨x, hxIcc, hxq⟩
      dsimp only at hxq
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun h => by rw [← h] at hxq; linarith),
                  lt_of_le_of_ne hxIcc.2 (fun h => by rw [h] at hxq; linarith)⟩, hxq⟩
    · have hneg2 : q.eval (a i.succ) < 0 := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (q.eval (a i.succ)) (q.eval (a (Fin.castSucc i))) := ⟨hneg2.le, hpos.le⟩
      rcases intermediate_value_Icc' hle hcont h0mem with ⟨x, hxIcc, hxq⟩
      dsimp only at hxq
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun h => by rw [← h] at hxq; linarith),
                  lt_of_le_of_ne hxIcc.2 (fun h => by rw [h] at hxq; linarith)⟩, hxq⟩
  choose xs hxs_mem hxs_root using hroot_in
  -- The `m` roots `xs` are strictly increasing (hence pairwise distinct!), while `q.natDegree = m`!
  have hxs_strict : StrictMono xs := fun i j hij => by
    have h1 : xs i < a i.succ := (hxs_mem i).2
    have h2 : a (Fin.castSucc j) < xs j := (hxs_mem j).1
    have hle : a i.succ ≤ a (Fin.castSucc j) := by
      by_cases hEq : i.succ = Fin.castSucc j
      · rw [hEq]
      · have hne_val : i.val + 1 ≠ j.val := fun h => hEq (Fin.ext (by simp [h]))
        have hlt : i.val + 1 < j.val := by omega
        have ha1 : a i.succ < r ⟨i.val + 1, by omega⟩ := ha_lt_r ⟨i.val + 1, by omega⟩
        have ha2 : r ⟨i.val + 1, by omega⟩ ≤ r ⟨j.val - 1, by omega⟩ :=
          hr_strict.monotone (by simp [Fin.le_def]; omega)
        have ha3 : r ⟨j.val - 1, by omega⟩ < a (Fin.castSucc j) := by
          have hj' : (⟨j.val - 1, by omega⟩ : Fin m).succ = Fin.castSucc j := Fin.ext (by simp; omega)
          have := hr_lt_a ⟨j.val - 1, by omega⟩
          rwa [hj'] at this
        linarith
    linarith
  have hh_monic : h.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
  have hh_deg : h.natDegree = m := by
    have h1 := Polynomial.natDegree_prod_of_monic S (fun r => Polynomial.X - Polynomial.C r)
      (fun r _ => Polynomial.monic_X_sub_C r)
    rw [h1]; simp [m, hL_len]
  have hq_deg : q.natDegree = m := by
    have hCdeg : (Polynomial.C δ).natDegree < h.natDegree := by simp [hh_deg, hm_pos]
    exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hCdeg).trans hh_deg
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0] at hq_deg; simp at hq_deg; omega
  have hcard_ge : m ≤ q.roots.card := by
    have hsub : (Finset.univ.image xs).val ⊆ q.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact (Polynomial.mem_roots hq_ne).mpr (hxs_root i)
    calc m = (Finset.univ.image xs).card := by
          rw [Finset.card_image_of_injective _ hxs_strict.injective, Finset.card_univ, Fintype.card_fin]
      _ = (Finset.univ.image xs).val.card := rfl
      _ ≤ q.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hcard_eq : q.roots.card = q.natDegree :=
    le_antisymm (Polynomial.card_roots' q) (hq_deg.symm ▸ hcard_ge)
  exact Polynomial.splits_iff_card_roots.mpr hcard_eq

/-- Vieta's formula connecting `∏ i, (X - C (w i))` and `elemSymm r w`. -/
private lemma coeff_prod_X_sub_C_eq_elemSymm {n : ℕ} (w : Fin n → ℝ) {r : ℕ} (hrn : r ≤ n) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (w i))).coeff (n - r) = (-1) ^ r * elemSymm r w := by
  have hind : ∀ (s : Finset (Fin n)) (m : ℕ), m ≤ s.card →
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (w i))).coeff (s.card - m) =
      (-1) ^ m * ∑ t ∈ s.powersetCard m, ∏ i ∈ t, w i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      have hm0 : m = 0 := by simpa using hm
      subst hm0; simp
    | @insert a s ha ih =>
      intro m hm
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases m with
      | zero =>
        simp only [Nat.sub_zero, pow_zero, one_mul, Finset.powersetCard_zero, Finset.sum_singleton,
                   Finset.prod_empty]
        have hhi : (∏ i ∈ s, (Polynomial.X - Polynomial.C (w i))).coeff (s.card + 1) = 0 := by
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          have hdeg := Polynomial.natDegree_prod_of_monic s (fun i => Polynomial.X - Polynomial.C (w i))
            (fun i _ => Polynomial.monic_X_sub_C _)
          have hdeg' : (∏ i ∈ s, (Polynomial.X - Polynomial.C (w i))).natDegree = s.card := by
            rw [hdeg]; simp
          omega
        rw [Polynomial.coeff_X_mul, hhi, mul_zero, sub_zero]
        simpa using ih 0 (Nat.zero_le _)
      | succ m =>
        rw [Nat.succ_sub_succ]
        have hm_le : m ≤ s.card := by
          rw [Finset.card_insert_of_notMem ha] at hm; omega
        have h1 : (Polynomial.X * ∏ i ∈ s, (Polynomial.X - Polynomial.C (w i))).coeff (s.card - m) =
            if m + 1 ≤ s.card then (-1) ^ (m + 1) * ∑ t ∈ s.powersetCard (m + 1), ∏ i ∈ t, w i else 0 := by
          by_cases hms : m + 1 ≤ s.card
          · simp only [hms, ↓reduceIte]
            have hpos : s.card - m = (s.card - (m + 1)) + 1 := by omega
            rw [hpos, Polynomial.coeff_X_mul, ih (m + 1) hms]
          · simp only [hms, ↓reduceIte]
            have hzero : s.card - m = 0 := by omega
            rw [hzero, Polynomial.coeff_X_mul_zero]
        rw [h1, ih m hm_le, Finset.powersetCard_succ_insert ha, Finset.sum_union]
        · rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ hEq => by
            have ha1 : a ∉ u₁ := fun h => ha ((Finset.mem_powersetCard.mp hu₁).1 h)
            have ha2 : a ∉ u₂ := fun h => ha ((Finset.mem_powersetCard.mp hu₂).1 h)
            rw [← Finset.erase_insert ha1, hEq, Finset.erase_insert ha2])]
          have h2 : ∑ x ∈ s.powersetCard m, ∏ i ∈ insert a x, w i =
              w a * ∑ x ∈ s.powersetCard m, ∏ i ∈ x, w i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u hu =>
              Finset.prod_insert (fun h => ha ((Finset.mem_powersetCard.mp hu).1 h))
          rw [h2]
          by_cases hms : m + 1 ≤ s.card
          · simp only [hms, ↓reduceIte, pow_succ]; ring
          · simp only [hms, ↓reduceIte]
            have hemp : s.powersetCard (m + 1) = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
            rw [hemp, Finset.sum_empty, zero_add, pow_succ]; ring
        · rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu2 with ⟨v, _, rfl⟩
          exact ha ((Finset.mem_powersetCard.mp hu1).1 (Finset.mem_insert_self a v))
  have h := hind Finset.univ r (by simpa using hrn)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h, elemSymm_eq_coeff_prod, coeff_prod_one_add_X]

/-- **KKR two-value reduction (`abs_elemSymm_le_Enk`)**:
for `n ≥ 2`, `2 ≤ k ≤ n`, and any centered unit vector `x ∈ ℝ^n`, `|elemSymm k x| ≤ Enk n k`. -/
theorem abs_elemSymm_le_Enk {n k : ℕ} (hn : 2 ≤ n) (_hk2 : 2 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (hsum : ∑ i : Fin n, x i = 0) (hnorm : ∑ i : Fin n, (x i) ^ 2 = 1) :
    |elemSymm k x| ≤ Enk n k := by
  -- Compact unit sphere in hyperplane `∑ x_i = 0`:
  let Sph : Set (Fin n → ℝ) := {y | ∑ i : Fin n, y i = 0 ∧ ∑ i : Fin n, (y i) ^ 2 = 1}
  have hSph_compact : IsCompact Sph := by
    let Box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
    have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Sph ⊆ Box := fun y hy i _ => by
      have hsq : (y i) ^ 2 ≤ 1 := by
        rw [← hy.2]; exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact ⟨by nlinarith, by nlinarith⟩
    have hclosed : IsClosed Sph :=
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const)
    exact hBox.of_isClosed_subset hclosed hsub
  have hcont_e : ∀ r : ℕ, Continuous (fun y : Fin n → ℝ => elemSymm r y) := fun r => by
    unfold elemSymm
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetProd _ fun t _ => continuous_apply (c t))
  have hSph_ne : Sph.Nonempty := ⟨x, hsum, hnorm⟩
  -- Choose sign `s ∈ {1, -1}` maximizing `s * elemSymm k y` on `Sph`:
  rcases hSph_compact.exists_isMaxOn hSph_ne ((hcont_e k).abs).continuousOn with ⟨y₀, hy₀, hy₀max⟩
  let sgn : ℝ := if 0 ≤ elemSymm k y₀ then 1 else -1
  have hsgn_abs : sgn * elemSymm k y₀ = |elemSymm k y₀| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  let M := |elemSymm k y₀|
  have hM_ge : ∀ y ∈ Sph, sgn * elemSymm k y ≤ M := fun y hy => by
    calc sgn * elemSymm k y ≤ |sgn * elemSymm k y| := le_abs_self _
      _ = |elemSymm k y| := by rw [abs_mul]; dsimp [sgn]; split_ifs <;> simp
      _ ≤ M := hy₀max hy
  -- Maximize secondary strictly convex functional `Q(y) = ∑_{r=0}^n (elemSymm r y)^2` among maximizers of `sgn * elemSymm k y`!
  let MaxSet : Set (Fin n → ℝ) := Sph ∩ {y | sgn * elemSymm k y = M}
  have hMax_compact : IsCompact MaxSet :=
    hSph_compact.inter_right (isClosed_eq (continuous_const.mul (hcont_e k)) continuous_const)
  have hMax_ne : MaxSet.Nonempty := ⟨y₀, hy₀, hsgn_abs⟩
  let Q : (Fin n → ℝ) → ℝ := fun y => ∑ r ∈ Finset.range (n + 1), (elemSymm r y) ^ 2
  have hQ_cont : Continuous Q := continuous_finsetSum _ fun r _ => (hcont_e r).pow 2
  rcases hMax_compact.exists_isMaxOn hMax_ne hQ_cont.continuousOn with ⟨y, hyMax, hyQmax⟩
  have hyS : y ∈ Sph := hyMax.1
  have hy_val : sgn * elemSymm k y = M := hyMax.2
  -- Show `y` takes at most 2 distinct values!
  let vals : Finset ℝ := Finset.univ.image y
  have hvals_le2 : vals.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hge3 : 3 ≤ vals.card := hgt
    have hvals_ne : vals.Nonempty := Finset.card_pos.mp (by omega)
    -- Factor `f(w) = ∏ i, (w - y i) = g * h`, where `h = ∏ r ∈ vals, (w - r)` has degree `m = vals.card ≥ 3`!
    let f : ℝ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (y i))
    let h : ℝ[X] := ∏ r ∈ vals, (Polynomial.X - Polynomial.C r)
    -- Every `r ∈ vals` appears at least once in `y`, so `h ∣ f`!
    -- Explicitly: choose one preimage `rep r : Fin n` for each `r ∈ vals`, let `rest = univ \ image rep`!
    classical
    have hrep : ∀ r ∈ vals, ∃ i : Fin n, y i = r := fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    let chosen : Finset (Fin n) := vals.attach.image (fun r => Classical.choose (hrep r.1 r.2))
    let g : ℝ[X] := ∏ i ∈ Finset.univ \ chosen, (Polynomial.X - Polynomial.C (y i))
    have hf_eq : f = g * h := by
      dsimp [f, g, h]
      rw [← Finset.prod_sdiff (Finset.subset_univ chosen)]
      congr 1
      refine Finset.prod_bij (fun i hi => y i) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; exact Finset.mem_image_of_mem y (Finset.mem_univ i)
      · intro i₁ hi₁ i₂ hi₂ hEq
        rcases Finset.mem_image.mp hi₁ with ⟨⟨r₁, hr₁⟩, _, rfl⟩
        rcases Finset.mem_image.mp hi₂ with ⟨⟨r₂, hr₂⟩, _, rfl⟩
        have h1 := Classical.choose_spec (hrep r₁ hr₁)
        have h2 := Classical.choose_spec (hrep r₂ hr₂)
        have hr12 : r₁ = r₂ := h1.symm.trans (hEq.trans h2)
        subst hr12; rfl
      · intro r hr
        refine ⟨Classical.choose (hrep r hr),
          Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩,
          Classical.choose_spec (hrep r hr)⟩
    have hg_monic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hh_monic : h.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hg_deg : g.natDegree = n - vals.card := by
      have hch_card : chosen.card = vals.card := by
        dsimp [chosen]
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hEq
          have h1 := Classical.choose_spec (hrep r₁ hr₁)
          have h2 := Classical.choose_spec (hrep r₂ hr₂)
          exact Subtype.ext (h1.symm.trans ((congrArg y hEq).trans h2))
      have h1 := Polynomial.natDegree_prod_of_monic (Finset.univ \ chosen)
        (fun i => Polynomial.X - Polynomial.C (y i)) (fun i _ => Polynomial.monic_X_sub_C _)
      rw [h1]
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), hch_card]
    have hh_deg : h.natDegree = vals.card := by
      have h1 := Polynomial.natDegree_prod_of_monic vals
        (fun r => Polynomial.X - Polynomial.C r) (fun r _ => Polynomial.monic_X_sub_C _)
      rw [h1]; simp
    have hvals_le_n : vals.card ≤ n := by
      calc vals.card = (Finset.univ.image y).card := rfl
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = n := Fintype.card_fin n
    -- Perturb `h` by `± ε`: `f_± = g * (h ± C ε)` splits over ℝ!
    rcases splits_add_const_of_simple_roots vals hvals_ne with ⟨ε, hε, hsplits⟩
    have hpm : ∀ (δ : ℝ), |δ| ≤ ε →
        ∃ z ∈ Sph, (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))) = g * (h + Polynomial.C δ) := by
      intro δ hδ
      have hsp_h : (h + Polynomial.C δ).Splits := hsplits δ hδ
      have hsp_g : g.Splits := Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
      have hsp_f : (g * (h + Polynomial.C δ)).Splits := hsp_g.mul hsp_h
      have hmon_h : (h + Polynomial.C δ).Monic := by
        refine Polynomial.Monic.add_of_left hh_monic ?_
        refine (Polynomial.degree_C_le).trans_lt ?_
        rw [Polynomial.degree_eq_natDegree hh_monic.ne_zero]
        exact_mod_cast (show 0 < h.natDegree by rw [hh_deg]; omega)
      have hmon_f : (g * (h + Polynomial.C δ)).Monic := hg_monic.mul hmon_h
      have hdeg_h : (h + Polynomial.C δ).natDegree = vals.card := by
        have hlt : (Polynomial.C δ).natDegree < h.natDegree := by simp [hh_deg]; omega
        exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hh_deg
      have hdeg_f : (g * (h + Polynomial.C δ)).natDegree = n := by
        rw [Polynomial.natDegree_mul' (by rw [hg_monic.leadingCoeff, hmon_h.leadingCoeff]; norm_num),
            hg_deg, hdeg_h]; omega
      have hcard_roots : (g * (h + Polynomial.C δ)).roots.card = n := by
        rw [← hdeg_f]; exact (Polynomial.splits_iff_card_roots.mp hsp_f)
      -- Index the multiset of roots by `Fin n`!
      let Lr : List ℝ := (g * (h + Polynomial.C δ)).roots.toList
      have hLr_len : Lr.length = n := by rw [Multiset.length_toList, hcard_roots]
      let z : Fin n → ℝ := fun i => Lr.get ⟨i.val, by omega⟩
      have hprod_z : (∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))) = g * (h + Polynomial.C δ) := by
        have hfac := hsp_f.eq_prod_roots_of_monic hmon_f
        rw [hfac]
        have h1 : (g * (h + Polynomial.C δ)).roots = Multiset.ofList Lr := (Multiset.coe_toList _).symm
        rw [h1, Multiset.map_coe, Multiset.prod_coe]
        have h2 : Lr.map (fun r => Polynomial.X - Polynomial.C r) =
            List.ofFn (fun i : Fin n => Polynomial.X - Polynomial.C (z i)) := by
          refine List.ext_getElem (by simp [hLr_len]) fun t ht1 ht2 => by simp [z]
        rw [h2, List.prod_ofFn]
      -- Since `deg (g * C δ) ≤ n - 3`, the coefficients of `X^(n-1)` and `X^(n-2)` match `f`, so `z ∈ Sph`!
      have hdiff : g * (h + Polynomial.C δ) = f + g * Polynomial.C δ := by rw [hf_eq, mul_add]
      have hdeg_err : (g * Polynomial.C δ).natDegree ≤ n - 3 := by
        calc (g * Polynomial.C δ).natDegree ≤ g.natDegree + (Polynomial.C δ).natDegree := Polynomial.natDegree_mul_le
          _ = n - vals.card + 0 := by rw [hg_deg, Polynomial.natDegree_C]
          _ ≤ n - 3 := by omega
      have he1_eq : elemSymm 1 z = elemSymm 1 y := by
        have hz1 := coeff_prod_X_sub_C_eq_elemSymm z (show 1 ≤ n by omega)
        have hy1 := coeff_prod_X_sub_C_eq_elemSymm y (show 1 ≤ n by omega)
        rw [hprod_z, hdiff, Polynomial.coeff_add,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_err (by omega)), add_zero] at hz1
        have := hz1.symm.trans hy1; linarith
      have he2_eq : elemSymm 2 z = elemSymm 2 y := by
        have hz2 := coeff_prod_X_sub_C_eq_elemSymm z (show 2 ≤ n by omega)
        have hy2 := coeff_prod_X_sub_C_eq_elemSymm y (show 2 ≤ n by omega)
        rw [hprod_z, hdiff, Polynomial.coeff_add,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_err (by omega)), add_zero] at hz2
        have := hz2.symm.trans hy2; linarith
      -- `elemSymm 1 w = ∑ w_i` and `2 * elemSymm 2 w = (∑ w_i)^2 - ∑ w_i^2`!
      have he1_sum : ∀ w : Fin n → ℝ, elemSymm 1 w = ∑ i : Fin n, w i := fun w => by
        unfold elemSymm
        have hinj : Finset.univ.filter (Function.Injective : (Fin 1 → Fin n) → Prop) = Finset.univ := by
          ext c; simp [Function.Injective]
        rw [hinj, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
        exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun c => by simp
      have he2_sum : ∀ w : Fin n → ℝ, 2 * elemSymm 2 w = (∑ i : Fin n, w i) ^ 2 - ∑ i : Fin n, (w i) ^ 2 := fun w => by
        unfold elemSymm
        have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hf2, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
        have hsum2 : (∑ c ∈ Finset.univ.filter (Function.Injective : (Fin 2 → Fin n) → Prop), ∏ t : Fin 2, w (c t)) =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j := by
          have hsig : ∑ p ∈ Finset.univ.sigma (fun i : Fin n => Finset.univ.erase i), w p.1 * w p.2 =
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j :=
            Finset.sum_sigma Finset.univ (fun i : Fin n => Finset.univ.erase i) (fun p => w p.1 * w p.2)
          rw [← hsig]
          refine Finset.sum_bij (fun c _ => ⟨c 0, c 1⟩)
            (fun c hc => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => by
                have := hc h; exact (by decide : (1 : Fin 2) ≠ 0) this, Finset.mem_univ _⟩⟩)
            (fun c₁ _ c₂ _ h => by
              funext t; fin_cases t
              · exact congrArg Sigma.fst h
              · exact congrArg Sigma.snd h)
            (fun ⟨i, j⟩ hij => by
              have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sigma.mp hij).2).1
              refine ⟨fun t => if t = 0 then i else j, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
            (fun c _ => by simp [Fin.prod_univ_two])
        rw [hsum2]
        have h1 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j = w i * (∑ j : Fin n, w j) - (w i) ^ 2 := fun i => by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), ← Finset.mul_sum, sq]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
      refine ⟨z, ⟨?_, ?_⟩, hprod_z⟩
      · rw [← he1_sum z, he1_eq, he1_sum y, hyS.1]
      · have hz1 : ∑ i : Fin n, z i = 0 := by rw [← he1_sum z, he1_eq, he1_sum y, hyS.1]
        have h2z := he2_sum z
        have h2y := he2_sum y
        rw [hz1, zero_pow two_ne_zero, zero_sub] at h2z
        rw [hyS.1, zero_pow two_ne_zero, zero_sub, hyS.2] at h2y
        linarith
    rcases hpm ε (by rw [abs_of_pos hε]) with ⟨zP, hzPS, hprodP⟩
    rcases hpm (-ε) (by rw [abs_neg, abs_of_pos hε]) with ⟨zM, hzMS, hprodM⟩
    -- Express `elemSymm r zP` and `elemSymm r zM` as `elemSymm r y ± (-1)^r * ε * g.coeff (n - r)`!
    have hshift : ∀ r ≤ n,
        elemSymm r zP = elemSymm r y + (-1) ^ r * (g.coeff (n - r) * ε) ∧
        elemSymm r zM = elemSymm r y - (-1) ^ r * (g.coeff (n - r) * ε) := by
      intro r hrn
      have hP := coeff_prod_X_sub_C_eq_elemSymm zP hrn
      have hM' := coeff_prod_X_sub_C_eq_elemSymm zM hrn
      have hY := coeff_prod_X_sub_C_eq_elemSymm y hrn
      rw [hprodP, mul_add, ← hf_eq, Polynomial.coeff_add, Polynomial.coeff_mul_C, hY] at hP
      rw [hprodM, mul_add, ← hf_eq, Polynomial.coeff_add, Polynomial.coeff_mul_C, hY] at hM'
      have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      constructor
      · linear_combination -((-1 : ℝ) ^ r) * hP - (elemSymm r zP - elemSymm r y) * hsq
      · linear_combination -((-1 : ℝ) ^ r) * hM' - (elemSymm r zM - elemSymm r y) * hsq
    -- Both `zP` and `zM` must be in `MaxSet`!
    have havg_k : sgn * elemSymm k zP + sgn * elemSymm k zM = 2 * M := by
      have hk_sh := hshift k hkn
      rw [hk_sh.1, hk_sh.2]
      linarith [hy_val]
    have hzP_max : zP ∈ MaxSet := ⟨hzPS, by change sgn * elemSymm k zP = M; linarith [hM_ge zP hzPS, hM_ge zM hzMS, havg_k]⟩
    have hzM_max : zM ∈ MaxSet := ⟨hzMS, by change sgn * elemSymm k zM = M; linarith [hM_ge zP hzPS, hM_ge zM hzMS, havg_k]⟩
    -- Yet `Q(zP) + Q(zM) = 2 * Q(y) + 2 * ε^2 * ∑ (g.coeff (n-r))^2 > 2 * Q(y)` (since `g` is monic of deg `n - vals.card`!)
    have hQ_strict : 2 * Q y < Q zP + Q zM := by
      dsimp [Q]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      have hterm_eq : ∀ r ∈ Finset.range (n + 1),
          (elemSymm r zP) ^ 2 + (elemSymm r zM) ^ 2 =
          2 * (elemSymm r y) ^ 2 + 2 * (g.coeff (n - r) * ε) ^ 2 := by
        intro r hr
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsh := hshift r hrn
        have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hsh.1, hsh.2]
        nlinarith [hsq]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
      have hextra : 0 < ∑ r ∈ Finset.range (n + 1), 2 * (g.coeff (n - r) * ε) ^ 2 := by
        refine Finset.sum_pos' (fun r _ => by positivity)
          ⟨vals.card, Finset.mem_range.mpr (by omega), ?_⟩
        rw [← hg_deg, hg_monic.coeff_natDegree, one_mul]
        positivity
      linarith
    have hQ1 : Q zP ≤ Q y := hyQmax hzP_max
    have hQ2 : Q zM ≤ Q y := hyQmax hzM_max
    linarith
  -- Now `vals.card ≤ 2`! It cannot be 0 (`n ≥ 2`) or 1 (`∑ y = 0` & `∑ y^2 = 1` impossible)!
  have hvals_eq2 : vals.card = 2 := by
    have hge1 : 1 ≤ vals.card := Finset.card_pos.mpr ⟨y ⟨0, by omega⟩, Finset.mem_image_of_mem y (Finset.mem_univ _)⟩
    have hne1 : vals.card ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
      have hall : ∀ i : Fin n, y i = u := fun i =>
        Finset.mem_singleton.mp (hu ▸ Finset.mem_image_of_mem y (Finset.mem_univ i))
      have h0 : (n : ℝ) * u = 0 := by
        have := hyS.1; simp_rw [hall] at this; simpa using this
      have hu0 : u = 0 := (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (show n ≠ 0 by omega))
      have h1' := hyS.2; simp_rw [hall, hu0] at h1'; norm_num at h1'
    omega
  rcases Finset.card_eq_two.mp hvals_eq2 with ⟨u, v, huv, hvals_pair⟩
  let S := Finset.univ.filter (fun i : Fin n => y i = u)
  have hSu : ∀ i ∈ S, y i = u := fun i hi => (Finset.mem_filter.mp hi).2
  have hSv : ∀ i ∉ S, y i = v := fun i hi => by
    have hmem : y i ∈ ({u, v} : Finset ℝ) := hvals_pair ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have hS_pos : 1 ≤ S.card := by
    have hu_mem : u ∈ vals := by rw [hvals_pair]; simp
    rcases Finset.mem_image.mp hu_mem with ⟨i, _, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hS_lt : S.card < n := by
    have hv_mem : v ∈ vals := by rw [hvals_pair]; simp
    rcases Finset.mem_image.mp hv_mem with ⟨i, _, hi⟩
    have hi_not : i ∉ S := fun h => huv.symm (hi.symm.trans (Finset.mem_filter.mp h).2)
    have hsub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun h => hi_not (h ▸ Finset.mem_univ i)⟩
    simpa using Finset.card_lt_card hsub
  have hy_bound := elemSymm_two_values (k := k) hS_pos hS_lt y hyS.1 hyS.2 S rfl u v hSu hSv
  have hle_EnkSq : (elemSymm k y) ^ 2 ≤ EnkSq n k := by
    refine hy_bound.trans ?_
    unfold EnkSq
    simp only [hn, ↓reduceDIte]
    exact Finset.le_sup' (f := fun j => ((twoValCoeff n j k : ℝ) ^ 2) / ((n * j * (n - j) : ℝ) ^ k))
      (Finset.mem_Ico.mpr ⟨hS_pos, hS_lt⟩)
  have hx_le_M : |elemSymm k x| ≤ M := hy₀max ⟨hsum, hnorm⟩
  have hM_eq : M = |elemSymm k y| := by
    have h1 : |sgn * elemSymm k y| = |elemSymm k y| := by
      rw [abs_mul]; dsimp [sgn]; split_ifs <;> simp
    rw [hy_val] at h1
    rw [abs_of_nonneg (abs_nonneg _)] at h1
    exact h1
  calc |elemSymm k x| ≤ |elemSymm k y| := hM_eq ▸ hx_le_M
    _ = Real.sqrt ((elemSymm k y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (EnkSq n k) := Real.sqrt_le_sqrt hle_EnkSq

/-! ### 4. Banach's polarization theorem (`‖T_k‖ = max |e_k|`) -/

/-- **Banach's polarization theorem**: any upper bound `M` for `|elemSymm k x|` on the centered unit
sphere implies `|symmPol k v| ≤ M * ∏ t, ‖v t‖_2` for all centered tuples `v`. -/
theorem banach_polarization {n k : ℕ} (hk : 1 ≤ k) {M : ℝ} (_hM_nn : 0 ≤ M)
    (hdiag : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) → (∑ i : Fin n, (x i) ^ 2 = 1) →
      |elemSymm k x| ≤ M)
    (v : Fin k → Fin n → ℝ) (hv : ∀ t : Fin k, ∑ i : Fin n, v t i = 0) :
    |symmPol k v| ≤ M * ∏ t : Fin k, Real.sqrt (∑ i : Fin n, (v t i) ^ 2) := by
  -- First reduce to unit vectors (if any `v t = 0`, both sides are 0; else scale each `v t` by `‖v t‖⁻¹`!)
  by_cases hzero : ∃ t : Fin k, ∑ i : Fin n, (v t i) ^ 2 = 0
  · rcases hzero with ⟨t₀, ht₀⟩
    have hv0 : v t₀ = 0 := funext fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v t₀ j)).mp ht₀ i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp this
    have hlhs : symmPol k v = 0 := by
      have : v = Function.update v t₀ 0 := by ext t i; by_cases h : t = t₀ <;> simp [h, hv0]
      rw [this, symmPol_update_zero]
    have hrhs : ∏ t : Fin k, Real.sqrt (∑ i : Fin n, (v t i) ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t₀) (by rw [ht₀, Real.sqrt_zero])
    rw [hlhs, abs_zero, hrhs, mul_zero]
  push Not at hzero
  have hnorm_pos : ∀ t : Fin k, 0 < Real.sqrt (∑ i : Fin n, (v t i) ^ 2) := fun t =>
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm (hzero t)))
  -- Prove the unit-sphere case: `∀ u : Fin k → Fin n → ℝ`, `(∀ t, u t ∈ Sph) → |symmPol k u| ≤ M`!
  let Sph : Set (Fin n → ℝ) := {y | ∑ i : Fin n, y i = 0 ∧ ∑ i : Fin n, (y i) ^ 2 = 1}
  have hunit : ∀ u : Fin k → Fin n → ℝ, (∀ t : Fin k, u t ∈ Sph) → |symmPol k u| ≤ M := by
    intro u hu
    let SphK : Set (Fin k → Fin n → ℝ) := Set.pi Set.univ fun _ => Sph
    have hSph_compact : IsCompact Sph := by
      let Box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
      have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
      have hsub : Sph ⊆ Box := fun y hy i _ => by
        have hsq : (y i) ^ 2 ≤ 1 := by
          rw [← hy.2]; exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        exact ⟨by nlinarith, by nlinarith⟩
      have hclosed : IsClosed Sph :=
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const)
      exact hBox.of_isClosed_subset hclosed hsub
    have hSphK_compact : IsCompact SphK := isCompact_univ_pi fun _ => hSph_compact
    have hSphK_ne : SphK.Nonempty := ⟨u, fun t _ => hu t⟩
    have hcont_pol : Continuous (fun w : Fin k → Fin n → ℝ => symmPol k w) := by
      unfold symmPol
      exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
        continuous_finsetProd _ fun t _ => (continuous_apply (c t)).comp (continuous_apply t))
    rcases hSphK_compact.exists_isMaxOn hSphK_ne (hcont_pol.abs).continuousOn with ⟨w₀, hw₀, hw₀max⟩
    set B := |symmPol k w₀|
    -- Among maximizers of `|symmPol k w|`, maximize `Φ(w) = ∑ a, ∑ b, (∑ i, w a i * w b i)^2`!
    let MaxK : Set (Fin k → Fin n → ℝ) := SphK ∩ {w | |symmPol k w| = B}
    have hMaxK_compact : IsCompact MaxK :=
      hSphK_compact.inter_right (isClosed_eq hcont_pol.abs continuous_const)
    have hMaxK_ne : MaxK.Nonempty := ⟨w₀, hw₀, rfl⟩
    let ip : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => ∑ i : Fin n, x i * y i
    let Φ : (Fin k → Fin n → ℝ) → ℝ := fun w => ∑ a : Fin k, ∑ b : Fin k, (ip (w a) (w b)) ^ 2
    have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (continuous_apply a)).mul ((continuous_apply i).comp (continuous_apply b))).pow 2
    rcases hMaxK_compact.exists_isMaxOn hMaxK_ne hΦ_cont.continuousOn with ⟨w, hwMax, hwΦmax⟩
    have hwS : ∀ t : Fin k, w t ∈ Sph := fun t => hwMax.1 t (Set.mem_univ t)
    -- Show every pair `(a, b)` is parallel: `|ip (w a) (w b)| = 1`!
    have hpar : ∀ a b : Fin k, (ip (w a) (w b)) ^ 2 = 1 := by
      intro a b
      have hCS : (ip (w a) (w b)) ^ 2 ≤ 1 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w a) (w b)
        rw [(hwS a).2, (hwS b).2, mul_one] at h1
        exact h1
      by_contra hne
      have hlt : (ip (w a) (w b)) ^ 2 < 1 := lt_of_le_of_ne hCS hne
      have hab : a ≠ b := fun hEq => by
        subst hEq
        have hip1 : ip (w a) (w a) = 1 := by
          dsimp [ip]; simp_rw [← sq]; exact (hwS a).2
        rw [hip1] at hlt; norm_num at hlt
      -- Construct orthonormal `s, t ∈ Sph` with `w a = α • s + β • t`, `w b = α • s - β • t`!
      set c := ip (w a) (w b)
      have hc1 : -1 < c ∧ c < 1 := ⟨by nlinarith, by nlinarith⟩
      set normP := Real.sqrt (2 + 2 * c)
      set normM := Real.sqrt (2 - 2 * c)
      have hP_pos : 0 < normP := Real.sqrt_pos.mpr (by linarith)
      have hM_pos : 0 < normM := Real.sqrt_pos.mpr (by linarith)
      let s : Fin n → ℝ := normP⁻¹ • (w a + w b)
      let t : Fin n → ℝ := normM⁻¹ • (w a - w b)
      let α : ℝ := normP / 2
      let β : ℝ := normM / 2
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        dsimp [α, β, normP, normM]
        rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        ring
      have hα_pos : 0 < α := half_pos hP_pos
      have hβ_pos : 0 < β := half_pos hM_pos
      have hsS : s ∈ Sph := by
        refine ⟨?_, ?_⟩
        · change ∑ i : Fin n, normP⁻¹ * (w a i + w b i) = 0
          rw [← Finset.mul_sum, Finset.sum_add_distrib, (hwS a).1, (hwS b).1, add_zero, mul_zero]
        · change ∑ i : Fin n, (normP⁻¹ * (w a i + w b i)) ^ 2 = 1
          have hsum_sq : ∑ i : Fin n, (w a i + w b i) ^ 2 = 2 + 2 * c := by
            have : ∀ i, (w a i + w b i) ^ 2 = (w a i) ^ 2 + (w b i) ^ 2 + 2 * (w a i * w b i) := fun i => by ring
            simp_rw [this]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, (hwS a).2, (hwS b).2]
            dsimp [c, ip]; ring
          simp_rw [mul_pow]
          rw [← Finset.mul_sum, hsum_sq, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
      have htS : t ∈ Sph := by
        refine ⟨?_, ?_⟩
        · change ∑ i : Fin n, normM⁻¹ * (w a i - w b i) = 0
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, (hwS a).1, (hwS b).1, sub_zero, mul_zero]
        · change ∑ i : Fin n, (normM⁻¹ * (w a i - w b i)) ^ 2 = 1
          have hsum_sq : ∑ i : Fin n, (w a i - w b i) ^ 2 = 2 - 2 * c := by
            have : ∀ i, (w a i - w b i) ^ 2 = (w a i) ^ 2 + (w b i) ^ 2 - 2 * (w a i * w b i) := fun i => by ring
            simp_rw [this]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, (hwS a).2, (hwS b).2]
            dsimp [c, ip]; ring
          simp_rw [mul_pow]
          rw [← Finset.mul_sum, hsum_sq, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
      have hwa : w a = α • s + β • t := by
        ext i; dsimp [s, t, α, β]
        field_simp [hP_pos.ne', hM_pos.ne']; ring
      have hwb : w b = α • s + (-β) • t := by
        ext i; dsimp [s, t, α, β]
        field_simp [hP_pos.ne', hM_pos.ne']; ring
      let ws := Function.update (Function.update w a s) b s
      let wt := Function.update (Function.update w a t) b t
      have hwsK : ws ∈ SphK := fun r _ => by
        dsimp [ws]; by_cases hrb : r = b
        · subst r; simpa using hsS
        · by_cases hra : r = a
          · subst r; simpa [hrb] using hsS
          · simp [hrb, hra, hwS r]
      have hwtK : wt ∈ SphK := fun r _ => by
        dsimp [wt]; by_cases hrb : r = b
        · subst r; simpa using htS
        · by_cases hra : r = a
          · subst r; simpa [hrb] using htS
          · simp [hrb, hra, hwS r]
      -- Expand `symmPol k w = α^2 * symmPol k ws - β^2 * symmPol k wt` using bilinearity + symmetry!
      have hpol_exp : symmPol k w = α ^ 2 * symmPol k ws - β ^ 2 * symmPol k wt := by
        have hw_eq : w = Function.update (Function.update w a (α • s + β • t)) b (α • s + (-β) • t) := by
          ext r i
          by_cases hrb : r = b
          · subst r; simp [hwb]
          · by_cases hra : r = a
            · subst r; simp [hrb, hwa]
            · simp [hrb, hra]
        have hcross : symmPol k (Function.update (Function.update w a s) b t) =
            symmPol k (Function.update (Function.update w a t) b s) := by
          rw [← symmPol_perm k (Equiv.swap a b)]
          congr 1; ext r i
          simp only [Function.comp_apply]
          by_cases hra : r = a
          · subst r; simp [Equiv.swap_apply_left, hab]
          · by_cases hrb : r = b
            · subst r; simp [Equiv.swap_apply_right, hab]
            · simp [Equiv.swap_apply_of_ne_of_ne hra hrb, hra, hrb]
        conv_lhs => rw [hw_eq]
        rw [symmPol_update_add k (Function.update w a (α • s + β • t)) b (α • s) ((-β) • t),
            symmPol_update_smul k _ b α s, symmPol_update_smul k _ b (-β) t]
        have hcomm : ∀ x y : Fin n → ℝ,
            Function.update (Function.update w a x) b y = Function.update (Function.update w b y) a x :=
          fun x y => Function.update_comm hab x y w
        rw [hcomm (α • s + β • t) s, symmPol_update_add k _ a (α • s) (β • t),
            symmPol_update_smul k _ a α s, symmPol_update_smul k _ a β t,
            ← hcomm s s, ← hcomm t s,
            hcomm (α • s + β • t) t, symmPol_update_add k _ a (α • s) (β • t),
            symmPol_update_smul k _ a α s, symmPol_update_smul k _ a β t,
            ← hcomm s t, ← hcomm t t, hcross]
        dsimp [ws, wt]; ring
      -- Hence both `ws` and `wt` attain `B`!
      have hws_le : |symmPol k ws| ≤ B := hw₀max hwsK
      have hwt_le : |symmPol k wt| ≤ B := hw₀max hwtK
      have hB_le : B ≤ α ^ 2 * |symmPol k ws| + β ^ 2 * |symmPol k wt| := by
        rw [← hwMax.2, hpol_exp]
        calc |α ^ 2 * symmPol k ws - β ^ 2 * symmPol k wt|
            ≤ |α ^ 2 * symmPol k ws| + |β ^ 2 * symmPol k wt| := abs_sub _ _
          _ = α ^ 2 * |symmPol k ws| + β ^ 2 * |symmPol k wt| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_nonneg (sq_nonneg β)]
      have hws_max : ws ∈ MaxK := ⟨hwsK, by
        change |symmPol k ws| = B
        by_contra hne
        have hlt' : |symmPol k ws| < B := lt_of_le_of_ne hws_le hne
        have h1 := mul_lt_mul_of_pos_left hlt' (sq_pos_of_pos hα_pos)
        have h2 := mul_le_mul_of_nonneg_left hwt_le (sq_nonneg β)
        have h3 : α ^ 2 * B + β ^ 2 * B = B := by linear_combination B * hαβ
        linarith⟩
      have hwt_max : wt ∈ MaxK := ⟨hwtK, by
        change |symmPol k wt| = B
        by_contra hne
        have hlt' : |symmPol k wt| < B := lt_of_le_of_ne hwt_le hne
        have h1 := mul_le_mul_of_nonneg_left hws_le (sq_nonneg α)
        have h2 := mul_lt_mul_of_pos_left hlt' (sq_pos_of_pos hβ_pos)
        have h3 : α ^ 2 * B + β ^ 2 * B = B := by linear_combination B * hαβ
        linarith⟩
      -- Yet `α^2 * Φ(ws) + β^2 * Φ(wt) > Φ(w)`!
      have hΦ_gt : Φ w < α ^ 2 * Φ ws + β ^ 2 * Φ wt := by
        have hip_lin : ∀ (u₁ u₂ z : Fin n → ℝ) (μ ν : ℝ),
            ip (μ • u₁ + ν • u₂) z = μ * ip u₁ z + ν * ip u₂ z := fun u₁ u₂ z μ ν => by
          change ∑ i : Fin n, (μ * u₁ i + ν * u₂ i) * z i = μ * ∑ i : Fin n, u₁ i * z i + ν * ∑ i : Fin n, u₂ i * z i
          simp_rw [add_mul, mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hip_sym : ∀ u₁ u₂, ip u₁ u₂ = ip u₂ u₁ := fun u₁ u₂ =>
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hip_self : ∀ u ∈ Sph, ip u u = 1 := fun u hu => by
          dsimp [ip]; simp_rw [← sq]; exact hu.2
        have hcross_eq : ∀ z : Fin n → ℝ,
            2 * (α ^ 2 * (ip s z) ^ 2 + β ^ 2 * (ip t z) ^ 2) = (ip (w a) z) ^ 2 + (ip (w b) z) ^ 2 := by
          intro z; rw [hwa, hwb, hip_lin, hip_lin]; ring
        -- Split `Φ(v)` by partitioning `Fin k` into `{a, b}` and `R := (univ.erase a).erase b`!
        let R := (Finset.univ.erase a).erase b
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
        have hsplit_Φ : ∀ v : Fin k → Fin n → ℝ,
            Φ v = (ip (v a) (v a)) ^ 2 + (ip (v b) (v b)) ^ 2 + 2 * (ip (v a) (v b)) ^ 2 +
              2 * ∑ r ∈ R, ((ip (v a) (v r)) ^ 2 + (ip (v b) (v r)) ^ 2) +
              ∑ r₁ ∈ R, ∑ r₂ ∈ R, (ip (v r₁) (v r₂)) ^ 2 := by
          intro v
          have hsum_split : ∀ g : Fin k → ℝ, ∑ p : Fin k, g p = g a + g b + ∑ r ∈ R, g r := fun g => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ hb_mem, add_assoc]
          dsimp [Φ]
          rw [hsum_split]
          simp_rw [hsum_split]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hsym1 : (∑ r ∈ R, (ip (v r) (v a)) ^ 2) = ∑ r ∈ R, (ip (v a) (v r)) ^ 2 :=
            Finset.sum_congr rfl fun r _ => by rw [hip_sym]
          have hsym2 : (∑ r ∈ R, (ip (v r) (v b)) ^ 2) = ∑ r ∈ R, (ip (v b) (v r)) ^ 2 :=
            Finset.sum_congr rfl fun r _ => by rw [hip_sym]
          rw [hsym1, hsym2, hip_sym (v b) (v a)]
          ring
        have hws_R : ∀ r ∈ R, ws r = w r := fun r hr => by
          dsimp [ws]
          have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
          have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hrb, hra]
        have hwt_R : ∀ r ∈ R, wt r = w r := fun r hr => by
          dsimp [wt]
          have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
          have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hrb, hra]
        have hwsa : ws a = s := by simp [ws, hab]
        have hwsb : ws b = s := by simp [ws]
        have hwta : wt a = t := by simp [wt, hab]
        have hwtb : wt b = t := by simp [wt]
        rw [hsplit_Φ w, hsplit_Φ ws, hsplit_Φ wt, hwsa, hwsb, hwta, hwtb,
            hip_self (w a) (hwS a), hip_self (w b) (hwS b),
            hip_self s hsS, hip_self t htS]
        have hRR_s : ∑ r₁ ∈ R, ∑ r₂ ∈ R, (ip (ws r₁) (ws r₂)) ^ 2 =
            ∑ r₁ ∈ R, ∑ r₂ ∈ R, (ip (w r₁) (w r₂)) ^ 2 :=
          Finset.sum_congr rfl fun r₁ h1 => Finset.sum_congr rfl fun r₂ h2 => by rw [hws_R r₁ h1, hws_R r₂ h2]
        have hRR_t : ∑ r₁ ∈ R, ∑ r₂ ∈ R, (ip (wt r₁) (wt r₂)) ^ 2 =
            ∑ r₁ ∈ R, ∑ r₂ ∈ R, (ip (w r₁) (w r₂)) ^ 2 :=
          Finset.sum_congr rfl fun r₁ h1 => Finset.sum_congr rfl fun r₂ h2 => by rw [hwt_R r₁ h1, hwt_R r₂ h2]
        have hcross_sum :
            α ^ 2 * (2 * ∑ r ∈ R, ((ip s (ws r)) ^ 2 + (ip s (ws r)) ^ 2)) +
            β ^ 2 * (2 * ∑ r ∈ R, ((ip t (wt r)) ^ 2 + (ip t (wt r)) ^ 2)) =
            2 * ∑ r ∈ R, ((ip (w a) (w r)) ^ 2 + (ip (w b) (w r)) ^ 2) := by
          have hs' : ∑ r ∈ R, ((ip s (ws r)) ^ 2 + (ip s (ws r)) ^ 2) = 2 * ∑ r ∈ R, (ip s (w r)) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr => by rw [hws_R r hr]; ring
          have ht' : ∑ r ∈ R, ((ip t (wt r)) ^ 2 + (ip t (wt r)) ^ 2) = 2 * ∑ r ∈ R, (ip t (w r)) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr => by rw [hwt_R r hr]; ring
          rw [hs', ht']
          calc α ^ 2 * (2 * (2 * ∑ r ∈ R, (ip s (w r)) ^ 2)) + β ^ 2 * (2 * (2 * ∑ r ∈ R, (ip t (w r)) ^ 2))
              = 2 * ∑ r ∈ R, (2 * (α ^ 2 * (ip s (w r)) ^ 2 + β ^ 2 * (ip t (w r)) ^ 2)) := by
                simp_rw [Finset.mul_sum]
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun r _ => by ring
            _ = 2 * ∑ r ∈ R, ((ip (w a) (w r)) ^ 2 + (ip (w b) (w r)) ^ 2) := by
                congr 1; exact Finset.sum_congr rfl fun r _ => hcross_eq (w r)
        rw [hRR_s, hRR_t]
        have hwa_wb : ip (w a) (w b) = c := rfl
        rw [hwa_wb]
        set S_RR := ∑ r₁ ∈ R, ∑ r₂ ∈ R, (ip (w r₁) (w r₂)) ^ 2
        set S_s := 2 * ∑ r ∈ R, ((ip s (ws r)) ^ 2 + (ip s (ws r)) ^ 2)
        set S_t := 2 * ∑ r ∈ R, ((ip t (wt r)) ^ 2 + (ip t (wt r)) ^ 2)
        set S_ab := 2 * ∑ r ∈ R, ((ip (w a) (w r)) ^ 2 + (ip (w b) (w r)) ^ 2)
        have hEq : α ^ 2 * (1 ^ 2 + 1 ^ 2 + 2 * 1 ^ 2 + S_s + S_RR) +
            β ^ 2 * (1 ^ 2 + 1 ^ 2 + 2 * 1 ^ 2 + S_t + S_RR) =
            4 + S_ab + S_RR := by
          linear_combination (4 + S_RR) * hαβ + hcross_sum
        linarith
      have h1 : Φ ws ≤ Φ w := hwΦmax hws_max
      have h2 : Φ wt ≤ Φ w := hwΦmax hwt_max
      have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
      have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
      have hcomb : α ^ 2 * Φ w + β ^ 2 * Φ w = Φ w := by linear_combination Φ w * hαβ
      linarith
    -- Since every `(ip (w a) (w b))^2 = 1`, each `w a = ± w ⟨0, hk⟩`, so `|symmPol k w| = |elemSymm k (w 0)| ≤ M`!
    let t0 : Fin k := ⟨0, hk⟩
    have hcollin : ∀ a : Fin k, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ w a = s • w t0 := by
      intro a
      have h1 := hpar a t0
      rcases sq_eq_one_iff.mp h1 with hpos | hneg
      · refine ⟨1, Or.inl rfl, ?_⟩
        ext i
        have hsq0 : ∑ j : Fin n, (w a j - w t0 j) ^ 2 = 0 := by
          have : ∀ j, (w a j - w t0 j) ^ 2 = (w a j) ^ 2 + (w t0 j) ^ 2 - 2 * (w a j * w t0 j) := fun j => by ring
          simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                   (hwS a).2, (hwS t0).2]
          dsimp [ip] at hpos; linarith
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsq0 i (Finset.mem_univ i)
        simp [sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        ext i
        have hsq0 : ∑ j : Fin n, (w a j + w t0 j) ^ 2 = 0 := by
          have : ∀ j, (w a j + w t0 j) ^ 2 = (w a j) ^ 2 + (w t0 j) ^ 2 + 2 * (w a j * w t0 j) := fun j => by ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, (hwS a).2, (hwS t0).2]
          dsimp [ip] at hneg; linarith
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsq0 i (Finset.mem_univ i)
        simp [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hj0)]
    choose signs hsigns_pm hsigns_eq using hcollin
    have hpol_eq : symmPol k w = (∏ a : Fin k, signs a) * elemSymm k (w t0) := by
      unfold symmPol elemSymm
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hterm : ∀ t : Fin k, w t (c t) = signs t * w t0 (c t) := fun t => by
        rw [hsigns_eq t]; simp
      simp_rw [hterm, Finset.prod_mul_distrib]
    have hprod_abs : |∏ a : Fin k, signs a| = 1 := by
      rw [Finset.abs_prod]
      have : ∀ a : Fin k, |signs a| = 1 := fun a => by
        rcases hsigns_pm a with h | h <;> simp [h]
      simp [this]
    calc |symmPol k u| ≤ B := hw₀max (fun t _ => hu t)
      _ = |symmPol k w| := hwMax.2.symm
      _ = |elemSymm k (w t0)| := by rw [hpol_eq, abs_mul, hprod_abs, one_mul]
      _ ≤ M := hdiag (w t0) (hwS t0).1 (hwS t0).2
  -- Scale general nonzero `v` to unit vectors `u t = (‖v t‖)⁻¹ • v t`!
  let u : Fin k → Fin n → ℝ := fun t => (Real.sqrt (∑ i : Fin n, (v t i) ^ 2))⁻¹ • v t
  have huS : ∀ t : Fin k, u t ∈ Sph := fun t => by
    refine ⟨?_, ?_⟩
    · change ∑ i : Fin n, (Real.sqrt (∑ j : Fin n, (v t j) ^ 2))⁻¹ * v t i = 0
      rw [← Finset.mul_sum, hv t, mul_zero]
    · change ∑ i : Fin n, ((Real.sqrt (∑ j : Fin n, (v t j) ^ 2))⁻¹ * v t i) ^ 2 = 1
      simp_rw [mul_pow]; rw [← Finset.mul_sum]
      have hnn : 0 ≤ ∑ i : Fin n, (v t i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [inv_pow, Real.sq_sqrt hnn, inv_mul_cancel₀ (hzero t)]
  have hscale : symmPol k v = (∏ t : Fin k, Real.sqrt (∑ i : Fin n, (v t i) ^ 2)) * symmPol k u := by
    unfold symmPol
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hterm : ∀ t : Fin k, v t (c t) = Real.sqrt (∑ i : Fin n, (v t i) ^ 2) * u t (c t) := fun t => by
      dsimp [u]; simp [mul_inv_cancel_left₀ (hnorm_pos t).ne']
    simp_rw [hterm, Finset.prod_mul_distrib]
  rw [hscale, abs_mul, abs_of_pos (Finset.prod_pos fun t _ => hnorm_pos t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hunit u huS) (Finset.prod_nonneg fun t _ => (hnorm_pos t).le)

/-! ### 5. Lemma 3.1 (`lem:tail`): Tail bounds `|H_k(RZ)| ≤ R^k M min(√(n^k), A_k S_k)` -/

/-- The sequence `S_0 = 1`, `S_k = ∑_{h=2}^k C(k-1, h-1) * (h - 1) * S_{k - h}`. -/
def Sseq : ℕ → ℕ
  | 0 => 1
  | k + 1 => ∑ h ∈ (Finset.Icc 2 (k + 1)).attach, k.choose (h.1 - 1) * (h.1 - 1) * Sseq (k + 1 - h.1)
termination_by k => k
decreasing_by
  have h2 : 2 ≤ h.1 := (Finset.mem_Icc.mp h.2).1
  omega

lemma Sseq_zero : Sseq 0 = 1 := by simp [Sseq]

lemma Sseq_succ (k : ℕ) :
    Sseq (k + 1) = ∑ h ∈ Finset.Icc 2 (k + 1), k.choose (h - 1) * (h - 1) * Sseq (k + 1 - h) := by
  rw [Sseq]
  exact Finset.sum_attach (Finset.Icc 2 (k + 1)) (fun h => k.choose (h - 1) * (h - 1) * Sseq (k + 1 - h))

lemma Sseq_le_factorial (k : ℕ) : Sseq k ≤ k.factorial := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [Sseq_zero]
    | m + 1 =>
      rw [Sseq_succ]
      -- Each term `m.choose (h - 1) * (h - 1) * Sseq (m + 1 - h) ≤ m.choose (h - 1) * (h - 1)! * (m + 1 - h)! = m!`
      -- Wait: better! Count permutations of `Fin (m + 1)` by the cycle length `h` of `0`:
      -- `∑_{h=1}^{m+1} m.choose (h - 1) * (h - 1)! * (m + 1 - h)! = (m + 1) * m! = (m + 1)!`!
      -- Since `h - 1 ≤ (h - 1)!` for `h ≥ 2` (check: `h = 2`: `1 ≤ 1`; `h = 3`: `2 ≤ 2`; `h ≥ 4`: `h - 1 ≤ (h - 1)!`),
      -- each term is `≤ m!`, and there are `m` terms (`h = 2..m+1`), so sum `≤ m * m! ≤ (m + 1)!`!
      have hterm : ∀ h ∈ Finset.Icc 2 (m + 1),
          m.choose (h - 1) * (h - 1) * Sseq (m + 1 - h) ≤ m.factorial := by
        intro h hh
        have h2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
        have hm1 : h ≤ m + 1 := (Finset.mem_Icc.mp hh).2
        have hS : Sseq (m + 1 - h) ≤ (m + 1 - h).factorial := ih (m + 1 - h) (by omega)
        have hfact_ge : h - 1 ≤ (h - 1).factorial := Nat.self_le_factorial (h - 1)
        have hchoose : m.choose (h - 1) * (h - 1).factorial * (m - (h - 1)).factorial = m.factorial := by
          rw [mul_assoc, ← Nat.choose_mul_factorial_mul_factorial (show h - 1 ≤ m by omega)]
          ring
        have hsub : m + 1 - h = m - (h - 1) := by omega
        calc m.choose (h - 1) * (h - 1) * Sseq (m + 1 - h)
            ≤ m.choose (h - 1) * (h - 1).factorial * (m + 1 - h).factorial := by
              gcongr
          _ = m.factorial := by rw [hsub]; exact hchoose
      calc ∑ h ∈ Finset.Icc 2 (m + 1), m.choose (h - 1) * (h - 1) * Sseq (m + 1 - h)
          ≤ ∑ _h ∈ Finset.Icc 2 (m + 1), m.factorial := Finset.sum_le_sum hterm
        _ = m * m.factorial := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ (Nat.le_succ m)
        _ = (m + 1).factorial := rfl

/-- Maclaurin / pairwise averaging bound: for nonnegative `a : Fin n → ℝ` with `∑ a = S`,
`∑_{r : Fin k ↪ Fin n} ∏_t a (r t) ≤ (n! / (n - k)!) * (S / n)^k`. -/
private lemma sum_inj_prod_le_avg {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), ∏ t : Fin k, a (r t) ≤
      ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * ((∑ i : Fin n, a i) / (n : ℝ)) ^ k := by
  set S := ∑ i : Fin n, a i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i
  let Simp : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = S}
  have hSimp_compact : IsCompact Simp := by
    let Box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) S
    have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Simp ⊆ Box := fun x hx i _ =>
      ⟨hx.1 i, hx.2 ▸ Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)⟩
    have hclosed1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hclosed : IsClosed Simp :=
      hclosed1.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    exact hBox.of_isClosed_subset hclosed hsub
  let F : (Fin n → ℝ) → ℝ := fun x =>
    ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), ∏ t : Fin k, x (r t)
  have hF_cont : Continuous F := continuous_finsetSum _ fun r _ =>
    continuous_finsetProd _ fun t _ => continuous_apply (r t)
  rcases hSimp_compact.exists_isMaxOn ⟨a, ha, rfl⟩ hF_cont.continuousOn with ⟨x₀, hx₀, hx₀max⟩
  let MaxS : Set (Fin n → ℝ) := Simp ∩ {x | F x = F x₀}
  have hMaxS_compact : IsCompact MaxS := hSimp_compact.inter_right (isClosed_eq hF_cont continuous_const)
  let N2 : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, (x i) ^ 2
  have hN2_cont : Continuous N2 := continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  rcases hMaxS_compact.exists_isMinOn ⟨x₀, hx₀, rfl⟩ hN2_cont.continuousOn with ⟨x, hxMax, hxMin⟩
  have hxS : x ∈ Simp := hxMax.1
  -- Show all coordinates of `x` are equal!
  have hall_eq : ∀ i j : Fin n, x i = x j := by
    intro i₀ i₁
    by_contra hne
    have h01 : i₀ ≠ i₁ := fun h => hne (by rw [h])
    let m : ℝ := (x i₀ + x i₁) / 2
    let x' : Fin n → ℝ := fun i => if i = i₀ ∨ i = i₁ then m else x i
    have hx'S : x' ∈ Simp := by
      refine ⟨fun i => by dsimp [x', m]; split_ifs <;> linarith [hxS.1 i₀, hxS.1 i₁, hxS.1 i], ?_⟩
      rw [← hxS.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      conv_rhs =>
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x' i =
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x i :=
        Finset.sum_congr rfl fun i hi => by
          have hi1 := (Finset.mem_erase.mp hi).1
          have hi0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [x', hi0, hi1]
      rw [hrest]; simp [x', m]; ring
    -- Pairwise averaging does not decrease `F`!
    have hF_le : F x ≤ F x' := by
      -- For every injection `r`, compare `(∏ t, x (r t)) + (∏ t, x (swap i₀ i₁ (r t)))` vs same for `x'`!
      -- Since `r ↦ swap i₀ i₁ ∘ r` is an involution on injections, `2 * F x = ∑ r inj, (P(x, r) + P(x, swap ∘ r))`!
      let sw := Equiv.swap i₀ i₁
      have hdouble : ∀ y : Fin n → ℝ, 2 * F y =
          ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
            ((∏ t : Fin k, y (r t)) + (∏ t : Fin k, y (sw (r t)))) := fun y => by
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        refine Finset.sum_bij (fun r _ => sw ∘ r)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, sw.injective.comp (Finset.mem_filter.mp hr).2⟩)
          (fun r₁ _ r₂ _ h => funext fun t => sw.injective (congrFun h t))
          (fun r hr => ⟨sw ∘ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sw.injective.comp (Finset.mem_filter.mp hr).2⟩,
            by funext t; simp [sw]⟩)
          (fun _ _ => Finset.prod_congr rfl fun t _ => by simp [sw])
      have h2le : 2 * F x ≤ 2 * F x' := by
        rw [hdouble x, hdouble x']
        refine Finset.sum_le_sum fun r hr => ?_
        have hrinj := (Finset.mem_filter.mp hr).2
        by_cases h0 : ∃ t₀ : Fin k, r t₀ = i₀ <;> by_cases h1 : ∃ t₁ : Fin k, r t₁ = i₁
        · -- Both `i₀` and `i₁` are hit (at distinct `t₀ ≠ t₁`): product gets `x i₀ * x i₁ ≤ m * m`!
          rcases h0 with ⟨t₀, ht₀⟩; rcases h1 with ⟨t₁, ht₁⟩
          have ht01 : t₀ ≠ t₁ := fun h => h01 (ht₀.symm.trans (h ▸ ht₁))
          have hsplit : ∀ y : Fin n → ℝ,
              ∏ t : Fin k, y (r t) = y i₀ * y i₁ * ∏ t ∈ (Finset.univ.erase t₀).erase t₁, y (r t) := fun y => by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ _⟩),
                ht₀, ht₁, mul_assoc]
          have hsplit_sw : ∀ y : Fin n → ℝ,
              ∏ t : Fin k, y (sw (r t)) = y i₁ * y i₀ * ∏ t ∈ (Finset.univ.erase t₀).erase t₁, y (r t) := fun y => by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ _⟩),
                ht₀, ht₁, mul_assoc]
            simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
            congr 1; congr 1
            refine Finset.prod_congr rfl fun t ht => ?_
            have hne1 : r t ≠ i₁ := fun h => (Finset.mem_erase.mp ht).1 (hrinj (h.trans ht₁.symm))
            have hne0 : r t ≠ i₀ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (hrinj (h.trans ht₀.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          have hrest_eq : ∏ t ∈ (Finset.univ.erase t₀).erase t₁, x' (r t) =
              ∏ t ∈ (Finset.univ.erase t₀).erase t₁, x (r t) :=
            Finset.prod_congr rfl fun t ht => by
              have hne1 : r t ≠ i₁ := fun h => (Finset.mem_erase.mp ht).1 (hrinj (h.trans ht₁.symm))
              have hne0 : r t ≠ i₀ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (hrinj (h.trans ht₀.symm))
              simp [x', hne0, hne1]
          rw [hsplit x, hsplit_sw x, hsplit x', hsplit_sw x', hrest_eq]
          have hrest_nn : 0 ≤ ∏ t ∈ (Finset.univ.erase t₀).erase t₁, x (r t) :=
            Finset.prod_nonneg fun t _ => hxS.1 (r t)
          have hxm : x i₀ * x i₁ ≤ m * m := by dsimp [m]; nlinarith [sq_nonneg (x i₀ - x i₁)]
          have hx'0 : x' i₀ = m := by simp [x']
          have hx'1 : x' i₁ = m := by simp [x']
          rw [hx'0, hx'1]
          nlinarith
        · -- Only `i₀` hit: sum has factor `(x i₀ + x i₁) = (m + m)`!
          rcases h0 with ⟨t₀, ht₀⟩
          push Not at h1
          have hrest_eq : ∀ y : Fin n → ℝ,
              ∏ t ∈ Finset.univ.erase t₀, y (sw (r t)) = ∏ t ∈ Finset.univ.erase t₀, y (r t) := fun y =>
            Finset.prod_congr rfl fun t ht => by
              have hne0 : r t ≠ i₀ := fun h => (Finset.mem_erase.mp ht).1 (hrinj (h.trans ht₀.symm))
              rw [Equiv.swap_apply_of_ne_of_ne hne0 (h1 t)]
          have hrest_xx' : ∏ t ∈ Finset.univ.erase t₀, x' (r t) = ∏ t ∈ Finset.univ.erase t₀, x (r t) :=
            Finset.prod_congr rfl fun t ht => by
              have hne0 : r t ≠ i₀ := fun h => (Finset.mem_erase.mp ht).1 (hrinj (h.trans ht₀.symm))
              simp [x', hne0, h1 t]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
              hrest_eq x, hrest_eq x', hrest_xx', ht₀]
          simp only [sw, Equiv.swap_apply_left, x', or_true, true_or, ↓reduceIte, m]
          ring_nf; exact le_rfl
        · -- Only `i₁` hit: symmetric!
          rcases h1 with ⟨t₁, ht₁⟩
          push Not at h0
          have hrest_eq : ∀ y : Fin n → ℝ,
              ∏ t ∈ Finset.univ.erase t₁, y (sw (r t)) = ∏ t ∈ Finset.univ.erase t₁, y (r t) := fun y =>
            Finset.prod_congr rfl fun t ht => by
              have hne1 : r t ≠ i₁ := fun h => (Finset.mem_erase.mp ht).1 (hrinj (h.trans ht₁.symm))
              rw [Equiv.swap_apply_of_ne_of_ne (h0 t) hne1]
          have hrest_xx' : ∏ t ∈ Finset.univ.erase t₁, x' (r t) = ∏ t ∈ Finset.univ.erase t₁, x (r t) :=
            Finset.prod_congr rfl fun t ht => by
              have hne1 : r t ≠ i₁ := fun h => (Finset.mem_erase.mp ht).1 (hrinj (h.trans ht₁.symm))
              simp [x', h0 t, hne1]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁),
              hrest_eq x, hrest_eq x', hrest_xx', ht₁]
          simp only [sw, Equiv.swap_apply_right, x', or_true, true_or, ↓reduceIte, m]
          ring_nf; exact le_rfl
        · -- Neither `i₀` nor `i₁` hit: identical!
          push Not at h0 h1
          have h1' : ∀ t, x' (r t) = x (r t) := fun t => by simp [x', h0 t, h1 t]
          have h2' : ∀ t, sw (r t) = r t := fun t => Equiv.swap_apply_of_ne_of_ne (h0 t) (h1 t)
          simp_rw [h2', h1']; exact le_rfl
      linarith
    have hx'Max : x' ∈ MaxS := ⟨hx'S, le_antisymm (hx₀max hx'S) (hxMax.2 ▸ hF_le)⟩
    -- Yet `N2 x' < N2 x`!
    have hN2_lt : N2 x' < N2 x := by
      dsimp [N2]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      conv_rhs =>
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, (x' i) ^ 2 =
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, (x i) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by
          have hi1 := (Finset.mem_erase.mp hi).1
          have hi0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [x', hi0, hi1]
      rw [hrest]
      have hx'0 : x' i₀ = m := by simp [x']
      have hx'1 : x' i₁ = m := by simp [x']
      rw [hx'0, hx'1]
      dsimp [m]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    have hleN2 : N2 x ≤ N2 x' := hxMin hx'Max
    linarith
  -- Evaluate `F x` where every `x i = S / n`!
  have hx_val : ∀ i : Fin n, x i = S / (n : ℝ) := fun i => by
    have h1 := hxS.2
    have hcongr : ∀ j : Fin n, x j = x i := fun j => hall_eq j i
    rw [Finset.sum_congr rfl (fun j _ => hcongr j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn_ne]; linarith
  have hcard_inj : (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).card =
      n.factorial / (n - k).factorial := by
    have hbij : (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).card =
        Fintype.card (Fin k ↪ Fin n) := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg DFunLike.coe h)
        (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩)
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_div hk]
  have hFx_eq : F x = ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * (S / (n : ℝ)) ^ k := by
    dsimp [F]
    have hterm : ∀ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
        ∏ t : Fin k, x (r t) = (S / (n : ℝ)) ^ k := fun r _ => by
      simp_rw [hx_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_inj, nsmul_eq_mul]
    congr 1
    exact Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le n k)) (by exact_mod_cast Nat.factorial_ne_zero _)
  calc F a ≤ F x₀ := hx₀max ⟨ha, rfl⟩
    _ = F x := hxMax.2.symm
    _ = ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * (S / (n : ℝ)) ^ k := hFx_eq

/-- Signed count of derangements on `Fin h` equals `(-1)^(h - 1) * (h - 1)` for `h ≥ 1`. -/
private lemma sum_sign_derangements (h : ℕ) :
    ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin h) => ∀ t, π t ≠ t), (Perm.sign π : ℤ) =
      if h = 0 then 1 else (-1 : ℤ) ^ (h - 1) * ((h - 1 : ℕ) : ℤ) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    match h with
    | 0 => simp
    | 1 =>
      have hemp : Finset.univ.filter (fun π : Perm (Fin 1) => ∀ t, π t ≠ t) = ∅ := by decide
      rw [hemp]; simp
    | m + 2 =>
      -- Use `derangementsRecursionEquiv` on `Option (Fin (m + 1)) ≃ Fin (m + 2)`!
      -- Even simpler: split derangements `π` of `Fin (m + 2)` by `j := π 0 ≠ 0` (there are `m + 1` choices for `j`),
      -- and for each `j`, split by whether `π j = 0`!
      -- • Case `π j = 0`: `π = swap 0 j * τ` where `τ` is a derangement on `{x // x ≠ 0 ∧ x ≠ j}` (size `m`), sign flips (`-sign τ`)!
      -- • Case `π j ≠ 0`: `π = swap 0 j * τ` where `τ = swap 0 j * π` fixes `0` and is a derangement on `{x // x ≠ 0}` (size `m + 1`)!
      --   Wait: check `τ x`: `τ 0 = swap 0 j (π 0) = swap 0 j j = 0`!
      --   For `x = j`: `τ j = swap 0 j (π j) = π j` (since `π j ≠ 0` and `π j ≠ j`) `≠ j`!
      --   For `x ∉ {0, j}`: `τ x = swap 0 j (π x)`. Since `π x ≠ j` (as `π 0 = j`), if `π x = 0` then `τ x = j ≠ x`; else `τ x = π x ≠ x`!
      --   AND `Perm.sign π = -Perm.sign τ`!!
      -- Therefore sum of signs over derangements with `π 0 = j` equals `-(D m + D (m + 1))`!!
      -- Summing over all `m + 1` values of `j ≠ 0` gives `D (m + 2) = -(m + 1) * (D m + D (m + 1))`!!
      let z0 : Fin (m + 2) := 0
      let Dset := Finset.univ.filter (fun π : Perm (Fin (m + 2)) => ∀ t, π t ≠ t)
      have hpart : Dset = (Finset.univ.erase z0).biUnion (fun j => Dset.filter (fun π => π z0 = j)) := by
        ext π
        simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase]
        exact ⟨fun h => ⟨π z0, ⟨h z0, trivial⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      rw [show Finset.univ.filter (fun π : Perm (Fin (m + 2)) => ∀ t, π t ≠ t) = Dset from rfl,
          hpart, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => by
            dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro π h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      -- Each fiber `j ∈ univ.erase z0` sums to `-(ih m + ih (m + 1))`!
      have hfiber : ∀ j ∈ Finset.univ.erase z0,
          ∑ π ∈ Dset.filter (fun π => π z0 = j), (Perm.sign π : ℤ) =
          -((∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin m) => ∀ t, τ t ≠ t), (Perm.sign τ : ℤ)) +
            (∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin (m + 1)) => ∀ t, τ t ≠ t), (Perm.sign τ : ℤ))) := by
        intro j hj
        have hj0 : j ≠ z0 := (Finset.mem_erase.mp hj).1
        -- Helper: sign-preserving transport of derangement sign sum across any `α ≃ β`!
        have htrans : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β),
            ∑ τ ∈ Finset.univ.filter (fun τ : Perm α => ∀ t, τ t ≠ t), (Perm.sign τ : ℤ) =
            ∑ τ ∈ Finset.univ.filter (fun τ : Perm β => ∀ t, τ t ≠ t), (Perm.sign τ : ℤ) := by
          intro α β _ _ _ _ e
          let conj := Equiv.permCongr e
          refine Finset.sum_bij (fun τ _ => conj τ)
            (fun τ hτ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
              intro y hy
              have := hτ (e.symm y)
              exact this (e.injective (by simpa [conj] using hy)))
            (fun _ _ _ _ h => conj.injective h)
            (fun σ hσ => ⟨conj.symm σ, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              intro x hx
              have := hσ (e x)
              exact this (e.symm.injective (by simpa [conj] using hx)), conj.apply_symm_apply σ⟩)
            (fun τ _ => by simp [conj, Perm.sign_permCongr])
        -- Split by `π j = z0` vs `π j ≠ z0`!
        let F1 := Finset.univ.filter (fun π : Perm (Fin (m + 2)) => (∀ t, π t ≠ t) ∧ π z0 = j ∧ π j = z0)
        let F2 := Finset.univ.filter (fun π : Perm (Fin (m + 2)) => (∀ t, π t ≠ t) ∧ π z0 = j ∧ π j ≠ z0)
        have hsplit : Dset.filter (fun π => π z0 = j) = F1 ∪ F2 := by
          ext π; simp only [Dset, F1, F2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          tauto
        have hdisj : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]; intro π h1 h2
          exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
        rw [hsplit, Finset.sum_union hdisj, neg_add]
        congr 1
        · -- F1 bijects with derangements on `{x : Fin (m + 2) // x ≠ z0 ∧ x ≠ j}` with sign flipped by `swap z0 j`!
          let T := {x : Fin (m + 2) // x ≠ z0 ∧ x ≠ j}
          have hcardT : Fintype.card T = m := by
            have hEq : Fintype.card T = ((Finset.univ.erase z0).erase j).card := by
              rw [Fintype.card_subtype]; congr 1; ext x; simp [and_comm]
            rw [hEq, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]; rfl
          have htrT := htrans (Fintype.equivFinOfCardEq hcardT)
          refine Eq.trans ?_ (congrArg Neg.neg (by convert htrT))
          rw [← Finset.sum_neg_distrib]
          -- Map `π ∈ F1` to `τ = restrict (swap z0 j * π)` on `T`!
          refine Finset.sum_bij
            (fun π hπ =>
              let hm := (Finset.mem_filter.mp hπ).2
              { toFun := fun ⟨x, hx⟩ => ⟨π x, ⟨fun h => hx.2 (π.injective (h.trans hm.2.2.symm)),
                                               fun h => hx.1 (π.injective (h.trans hm.2.1.symm))⟩⟩
                invFun := fun ⟨y, hy⟩ => ⟨π.symm y, ⟨fun h => hy.2 (by have := congrArg π h; simpa [hm.2.1] using this),
                                                    fun h => hy.1 (by have := congrArg π h; simpa [hm.2.2] using this)⟩⟩
                left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
                right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) })
            (fun π hπ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro ⟨x, hx⟩ hEq; exact (Finset.mem_filter.mp hπ).2.1 x (congrArg Subtype.val hEq))
            (fun π₁ h1 π₂ h2 hEq => by
              have hm1 := (Finset.mem_filter.mp h1).2
              have hm2 := (Finset.mem_filter.mp h2).2
              refine Equiv.ext fun x => ?_
              by_cases hx0 : x = z0
              · subst hx0; exact hm1.2.1.trans hm2.2.1.symm
              · by_cases hxj : x = j
                · subst hxj; exact hm1.2.2.trans hm2.2.2.symm
                · exact congrArg (fun τ : Perm T => (τ ⟨x, ⟨hx0, hxj⟩⟩).1) hEq)
            (fun τ hτ => by
              have hτd := (Finset.mem_filter.mp hτ).2
              let π : Perm (Fin (m + 2)) :=
                { toFun := fun x => if h0 : x = z0 then j else if h1 : x = j then z0 else (τ ⟨x, ⟨h0, h1⟩⟩).1
                  invFun := fun y => if h0 : y = z0 then j else if h1 : y = j then z0 else (τ.symm ⟨y, ⟨h0, h1⟩⟩).1
                  left_inv := fun x => by
                    by_cases h0 : x = z0; · simp [h0, hj0]
                    by_cases h1 : x = j; · simp [h1]
                    have hm := (τ ⟨x, ⟨h0, h1⟩⟩).2; simp [h0, h1, hm.1, hm.2]
                  right_inv := fun y => by
                    by_cases h0 : y = z0; · simp [h0, hj0]
                    by_cases h1 : y = j; · simp [h1]
                    have hm := (τ.symm ⟨y, ⟨h0, h1⟩⟩).2; simp [h0, h1, hm.1, hm.2] }
              refine ⟨π, ?_, ?_⟩
              · simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun x => ?_, by simp [π], by simp [π, hj0]⟩
                by_cases h0 : x = z0; · subst x; simp [π, hj0]
                by_cases h1 : x = j; · subst x; simp [π, hj0, hj0.symm]
                simp only [π, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
                intro hEq; exact hτd ⟨x, ⟨h0, h1⟩⟩ (Subtype.ext hEq)
              · ext ⟨x, hx⟩; simp [π, hx.1, hx.2])
            (fun π hπ => by
              have hm := (Finset.mem_filter.mp hπ).2
              let τ : Perm T :=
                { toFun := fun ⟨x, hx⟩ => ⟨π x, ⟨fun h => hx.2 (π.injective (h.trans hm.2.2.symm)),
                                                 fun h => hx.1 (π.injective (h.trans hm.2.1.symm))⟩⟩
                  invFun := fun ⟨y, hy⟩ => ⟨π.symm y, ⟨fun h => hy.2 (by have := congrArg π h; simpa [hm.2.1] using this),
                                                      fun h => hy.1 (by have := congrArg π h; simpa [hm.2.2] using this)⟩⟩
                  left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
                  right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
              have hfac : Equiv.swap z0 j * π = Perm.ofSubtype τ := by
                refine Equiv.ext fun x => ?_
                by_cases h0 : x = z0
                · subst x
                  have hnot : ¬ (z0 ≠ z0 ∧ z0 ≠ j) := by simp
                  rw [Perm.ofSubtype_apply_of_not_mem (p := fun y => y ≠ z0 ∧ y ≠ j) τ hnot]
                  simp [hm.2.1]
                · by_cases h1 : x = j
                  · subst x
                    have hnot : ¬ (j ≠ z0 ∧ j ≠ j) := by simp
                    rw [Perm.ofSubtype_apply_of_not_mem (p := fun y => y ≠ z0 ∧ y ≠ j) τ hnot]
                    simp [hm.2.2]
                  · have hmem : x ≠ z0 ∧ x ≠ j := ⟨h0, h1⟩
                    have hπx0 : π x ≠ z0 := fun h => h1 (π.injective (h.trans hm.2.2.symm))
                    have hπxj : π x ≠ j := fun h => h0 (π.injective (h.trans hm.2.1.symm))
                    rw [Perm.ofSubtype_apply_of_mem (p := fun y => y ≠ z0 ∧ y ≠ j) τ hmem]
                    simp [Equiv.swap_apply_of_ne_of_ne hπx0 hπxj, τ]
              have hsgn := congrArg Perm.sign hfac
              rw [map_mul, Perm.sign_swap hj0.symm, Perm.sign_ofSubtype] at hsgn
              have hEqSgn : Perm.sign π = -Perm.sign τ := by
                have := congrArg (-1 * ·) hsgn; simpa using this
              rw [hEqSgn]; rfl)
        · -- F2 bijects with derangements on `{x : Fin (m + 2) // x ≠ z0}` via `π ↦ restrict (swap z0 j * π)`!
          let U := {x : Fin (m + 2) // x ≠ z0}
          have hcardU : Fintype.card U = m + 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
          have htrU := htrans (Fintype.equivFinOfCardEq hcardU)
          refine Eq.trans ?_ (congrArg Neg.neg (by convert htrU))
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij
            (fun π hπ =>
              let hm := (Finset.mem_filter.mp hπ).2
              let σ := Equiv.swap z0 j * π
              have hσ0 : σ z0 = z0 := by simp [σ, hm.2.1]
              { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun h => hx (σ.injective (h.trans hσ0.symm))⟩
                invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, fun h => hy (by have := congrArg σ h; simpa [hσ0] using this)⟩
                left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
                right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) })
            (fun π hπ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hm := (Finset.mem_filter.mp hπ).2
              intro ⟨x, hx⟩ hEq
              have hv : Equiv.swap z0 j (π x) = x := congrArg Subtype.val hEq
              by_cases hπ0 : π x = z0
              · rw [hπ0, Equiv.swap_apply_left] at hv
                subst hv; exact hm.2.2 hπ0
              · have hπj : π x ≠ j := fun h => hx (π.injective (h.trans hm.2.1.symm))
                rw [Equiv.swap_apply_of_ne_of_ne hπ0 hπj] at hv
                exact hm.1 x hv)
            (fun π₁ h1 π₂ h2 hEq => by
              have hm1 := (Finset.mem_filter.mp h1).2
              have hm2 := (Finset.mem_filter.mp h2).2
              refine mul_left_cancel (a := Equiv.swap z0 j) (Equiv.ext fun x => ?_)
              by_cases hx0 : x = z0
              · subst hx0; simp [hm1.2.1, hm2.2.1]
              · exact congrArg (fun τ : Perm U => (τ ⟨x, hx0⟩).1) hEq)
            (fun τ hτ => by
              have hτd := (Finset.mem_filter.mp hτ).2
              let σ : Perm (Fin (m + 2)) := Perm.ofSubtype τ
              let π : Perm (Fin (m + 2)) := Equiv.swap z0 j * σ
              have hσ0 : σ z0 = z0 := Perm.ofSubtype_apply_of_not_mem τ (by simp)
              refine ⟨π, ?_, ?_⟩
              · simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun x => ?_, by simp [π, hσ0], ?_⟩
                · by_cases h0 : x = z0
                  · subst h0; simp [π, hσ0, hj0]
                  · simp only [π, Perm.coe_mul, Function.comp_apply, σ, Perm.ofSubtype_apply_of_mem τ h0]
                    have hne0 : (τ ⟨x, h0⟩).1 ≠ z0 := (τ ⟨x, h0⟩).2
                    by_cases hτj : (τ ⟨x, h0⟩).1 = j
                    · rw [hτj, Equiv.swap_apply_right]; exact Ne.symm h0
                    · rw [Equiv.swap_apply_of_ne_of_ne hne0 hτj]
                      intro hEq; exact hτd ⟨x, h0⟩ (Subtype.ext hEq)
                · simp only [π, Perm.coe_mul, Function.comp_apply, σ, Perm.ofSubtype_apply_of_mem τ hj0]
                  have hne0 : (τ ⟨j, hj0⟩).1 ≠ z0 := (τ ⟨j, hj0⟩).2
                  have hnej : (τ ⟨j, hj0⟩).1 ≠ j := fun h => hτd ⟨j, hj0⟩ (Subtype.ext h)
                  rw [Equiv.swap_apply_of_ne_of_ne hne0 hnej]; exact hne0
              · ext ⟨x, hx⟩
                have hfac : Equiv.swap z0 j * π = σ := by simp [π, ← mul_assoc]
                simp [hfac, σ, Perm.ofSubtype_apply_of_mem τ hx])
            (fun π hπ => by
              have hm := (Finset.mem_filter.mp hπ).2
              let σ := Equiv.swap z0 j * π
              have hσ0 : σ z0 = z0 := by simp [σ, hm.2.1]
              let τ : Perm U :=
                { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun h => hx (σ.injective (h.trans hσ0.symm))⟩
                  invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, fun h => hy (by have := congrArg σ h; simpa [hσ0] using this)⟩
                  left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
                  right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) }
              have hfac : σ = Perm.ofSubtype τ := by
                refine Equiv.ext fun x => ?_
                by_cases h0 : x = z0
                · subst h0; simp [hσ0, Perm.ofSubtype_apply_of_not_mem τ]
                · simp [Perm.ofSubtype_apply_of_mem τ h0, τ]
              have hsgn := congrArg Perm.sign hfac
              rw [Perm.sign_ofSubtype] at hsgn
              dsimp [σ] at hsgn
              rw [map_mul, Perm.sign_swap hj0.symm] at hsgn
              have hEqSgn : Perm.sign π = -Perm.sign τ := by
                have := congrArg (-1 * ·) hsgn; simpa using this
              rw [hEqSgn]; rfl)
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ih m (by omega), ih (m + 1) (by omega)]
      cases m with
      | zero => norm_num
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte, Nat.add_sub_cancel]
        have hsub : m' + 1 + 2 - 1 = m' + 2 := by omega
        rw [hsub, pow_succ, pow_succ]
        push_cast
        ring

/-- Product of fiber weights summed over all `r : Fin k → Fin n` is bounded by `Sseq k`
whenever `∑ i, (a i)^2 ≤ 1` and `a i ≥ 0`. -/
private lemma sum_fiber_weight_le_Sseq {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsq : ∑ i : Fin n, (a i) ^ 2 ≤ 1) :
    ∀ k : ℕ,
      ∑ r : Fin k → Fin n,
        (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin k => r t = i)).card - 1 : ℕ) : ℝ)) *
        (∏ t : Fin k, a (r t)) ≤ (Sseq k : ℝ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      have huniq : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
        ext r; simp [funext_iff]
      rw [huniq, Finset.sum_singleton]
      simp [Sseq_zero]
    | m + 1 =>
      -- Partition `r : Fin (m + 1) → Fin n` by `(i₀ := r 0, B := {t : Fin (m + 1) | r t = i₀})`!
      -- Any `r` with `B.card = 1` contributes `0` (factor `1 - 1 = 0`)!
      -- For `B` containing `0` with `h := B.card ≥ 2`, `B` is determined by `B' := B.erase 0 ⊆ univ.erase 0` of size `h - 1`,
      -- and the remaining `m + 1 - h` slots map into `Fin n`!
      have hterm_nonneg : ∀ r : Fin (m + 1) → Fin n,
          0 ≤ (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ)) *
            (∏ t : Fin (m + 1), a (r t)) := fun r =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.prod_nonneg fun t _ => ha (r t))
      let z0 : Fin (m + 1) := 0
      -- Group by `h = (fiber of r 0).card ∈ Icc 2 (m + 1)` and `B' = (fiber of r 0).erase 0 ∈ (univ.erase 0).powersetCard (h - 1)`!
      let GoodR := Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
        2 ≤ (Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0)).card)
      have hdrop1 : ∑ r : Fin (m + 1) → Fin n,
          (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ)) *
          (∏ t : Fin (m + 1), a (r t)) =
          ∑ r ∈ GoodR,
            (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ)) *
            (∏ t : Fin (m + 1), a (r t)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
        have hlt : (Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0)).card < 2 := by
          simp only [GoodR, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr; exact hr
        have hpos : 1 ≤ (Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0)).card :=
          Finset.card_pos.mpr ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hcard1 : (Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0)).card = 1 := by omega
        have hzero : ∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_image_of_mem r (Finset.mem_univ z0)) (by simp [hcard1])
        rw [hzero, zero_mul]
      rw [hdrop1, Sseq_succ, Nat.cast_sum]
      -- Partition `GoodR` by `h ∈ Icc 2 (m + 1)`, then `B' ∈ (univ.erase z0).powersetCard (h - 1)`, then `i₀ : Fin n`!
      have hpart_h : GoodR = (Finset.Icc 2 (m + 1)).biUnion (fun h =>
          Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
            (Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0)).card = h)) := by
        ext r
        simp only [GoodR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
        exact ⟨fun h2 => ⟨_, ⟨h2, (Finset.card_filter_le _ _).trans (by simp)⟩, rfl⟩,
               fun ⟨h, ⟨h2, _⟩, hEq⟩ => hEq ▸ h2⟩
      rw [hpart_h, Finset.sum_biUnion (fun h₁ _ h₂ _ hne => by
        dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro r h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      refine Finset.sum_le_sum fun h hh => ?_
      have h2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
      have hm1 : h ≤ m + 1 := (Finset.mem_Icc.mp hh).2
      -- Partition by `B' ∈ (univ.erase z0).powersetCard (h - 1)`!
      let Rh := Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
        (Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0)).card = h)
      have hpart_B : Rh = ((Finset.univ.erase z0).powersetCard (h - 1)).biUnion (fun B' =>
          Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
            Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = insert z0 B')) := by
        ext r
        simp only [Rh, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                   Finset.mem_powersetCard]
        constructor
        · intro hcard
          have hz0_mem : z0 ∈ Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z0, rfl⟩
          refine ⟨(Finset.univ.filter (fun t => r t = r z0)).erase z0, ⟨?_, ?_⟩, ?_⟩
          · intro t ht; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem hz0_mem, hcard]
          · exact (Finset.insert_erase hz0_mem).symm
        · rintro ⟨B', ⟨hsub, hBcard⟩, hEq⟩
          have hz0_not : z0 ∉ B' := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
          rw [hEq, Finset.card_insert_of_notMem hz0_not, hBcard]; omega
      rw [show Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
            (Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0)).card = h) = Rh from rfl,
          hpart_B, Finset.sum_biUnion (fun B₁ _ B₂ _ hne => by
        dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro r h1 h2
        have hEq := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
        have hz1 : z0 ∉ B₁ := fun hm => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ‹_›).1 hm)).1 rfl
        have hz2 : z0 ∉ B₂ := fun hm => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ‹_›).1 hm)).1 rfl
        exact hne (by rw [← Finset.erase_insert hz1, hEq, Finset.erase_insert hz2]))]
      -- Each `B'` contributes `≤ (h - 1) * Sseq (m + 1 - h)`!
      have hB_bound : ∀ B' ∈ (Finset.univ.erase z0).powersetCard (h - 1),
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
              Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = insert z0 B'),
            (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ)) *
            (∏ t : Fin (m + 1), a (r t)) ≤ ((h - 1 : ℕ) : ℝ) * (Sseq (m + 1 - h) : ℝ) := by
        intro B' hB'
        have hBsub : B' ⊆ Finset.univ.erase z0 := (Finset.mem_powersetCard.mp hB').1
        have hBcard : B'.card = h - 1 := (Finset.mem_powersetCard.mp hB').2
        have hz0_not : z0 ∉ B' := fun hm => (Finset.mem_erase.mp (hBsub hm)).1 rfl
        let B := insert z0 B'
        have hB_card : B.card = h := by rw [Finset.card_insert_of_notMem hz0_not, hBcard]; omega
        let Bc := {t : Fin (m + 1) // t ∉ B}
        have hBc_card : Fintype.card Bc = m + 1 - h := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hB_card]
        let e : Fin (m + 1 - h) ≃ Bc := (Fintype.equivFinOfCardEq hBc_card).symm
        -- Map each `r` injectively to `(r z0, fun u => r (e u).1) : Fin n × (Fin (m + 1 - h) → Fin n)`!
        let f_map : (Fin (m + 1) → Fin n) → Fin n × (Fin (m + 1 - h) → Fin n) :=
          fun r => (r z0, fun u => r (e u).1)
        have hmemB : ∀ r : Fin (m + 1) → Fin n,
            Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = B →
            ∀ t : Fin (m + 1), t ∈ B ↔ r t = r z0 := fun r hr t => by
          rw [← hr]; simp
        have hf_inj : Set.InjOn f_map
            ↑(Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
                Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = B)) := by
          intro r₁ h1 r₂ h2 hEq
          have hB1 := (Finset.mem_filter.mp h1).2
          have hB2 := (Finset.mem_filter.mp h2).2
          have h0 : r₁ z0 = r₂ z0 := congrArg Prod.fst hEq
          funext t
          by_cases ht : t ∈ B
          · have ht1 : r₁ t = r₁ z0 := (hmemB r₁ hB1 t).mp ht
            have ht2 : r₂ t = r₂ z0 := (hmemB r₂ hB2 t).mp ht
            exact ht1.trans (h0.trans ht2.symm)
          · have := congrFun (congrArg Prod.snd hEq) (e.symm ⟨t, ht⟩)
            simpa [f_map] using this
        have hterm_eq : ∀ r ∈ Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
              Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = B),
            (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ)) *
              (∏ t : Fin (m + 1), a (r t)) =
            ((h - 1 : ℕ) : ℝ) * (a (r z0)) ^ h *
              ((∏ i ∈ Finset.univ.image (f_map r).2,
                  (((Finset.univ.filter (fun u : Fin (m + 1 - h) => (f_map r).2 u = i)).card - 1 : ℕ) : ℝ)) *
               (∏ u : Fin (m + 1 - h), a ((f_map r).2 u))) := by
          intro r hr
          have hBr := (Finset.mem_filter.mp hr).2
          have hnotin : ∀ u : Fin (m + 1 - h), (f_map r).2 u ≠ r z0 := fun u hEq =>
            (e u).2 ((hmemB r hBr (e u).1).mpr hEq)
          have himg_eq : (Finset.univ.image r).erase (r z0) = Finset.univ.image (f_map r).2 := by
            ext i
            simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hi0, t, rfl⟩
              have htB : t ∉ B := fun ht => hi0 ((hmemB r hBr t).mp ht)
              exact ⟨e.symm ⟨t, htB⟩, by simp [f_map]⟩
            · rintro ⟨u, rfl⟩
              exact ⟨hnotin u, (e u).1, rfl⟩
          have hfib_eq : ∀ i ∈ Finset.univ.image (f_map r).2,
              (Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card =
              (Finset.univ.filter (fun u : Fin (m + 1 - h) => (f_map r).2 u = i)).card := by
            intro i hi
            have hi0 : i ≠ r z0 := by
              rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩; exact hnotin u
            refine Finset.card_bij (fun t ht => e.symm ⟨t, fun htB => hi0 ((Finset.mem_filter.mp ht).2.symm.trans ((hmemB r hBr t).mp htB))⟩)
              (fun t ht => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                simpa [f_map] using ht)
              (fun t₁ _ t₂ _ hEq => congrArg Subtype.val (e.symm.injective hEq))
              (fun u hu => ⟨(e u).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, by simp⟩)
          have hprod_w : (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ)) =
              ((h - 1 : ℕ) : ℝ) * ∏ i ∈ Finset.univ.image (f_map r).2,
                (((Finset.univ.filter (fun u : Fin (m + 1 - h) => (f_map r).2 u = i)).card - 1 : ℕ) : ℝ) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_image_of_mem r (Finset.mem_univ z0)),
                hBr, hB_card, himg_eq]
            congr 1
            exact Finset.prod_congr rfl fun i hi => by rw [hfib_eq i hi]
          have hprod_a : (∏ t : Fin (m + 1), a (r t)) =
              (a (r z0)) ^ h * ∏ u : Fin (m + 1 - h), a ((f_map r).2 u) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ B), mul_comm]
            congr 1
            · rw [Finset.prod_congr rfl (fun t ht => by rw [(hmemB r hBr t).mp ht]),
                  Finset.prod_const, hB_card]
            · refine Finset.prod_bij (fun t ht => e.symm ⟨t, (Finset.mem_sdiff.mp ht).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun t₁ _ t₂ _ hEq => congrArg Subtype.val (e.symm.injective hEq))
                (fun u _ => ⟨(e u).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (e u).2⟩, by simp⟩)
                (fun t ht => by simp [f_map])
          rw [hprod_w, hprod_a]; ring
        -- Now inject into `Fin n × (Fin (m + 1 - h) → Fin n)` and sum!
        let g : Fin n × (Fin (m + 1 - h) → Fin n) → ℝ := fun p =>
          ((h - 1 : ℕ) : ℝ) * (a p.1) ^ h *
            ((∏ i ∈ Finset.univ.image p.2,
                (((Finset.univ.filter (fun u : Fin (m + 1 - h) => p.2 u = i)).card - 1 : ℕ) : ℝ)) *
             (∏ u : Fin (m + 1 - h), a (p.2 u)))
        have hg_nn : ∀ p, 0 ≤ g p := fun p =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha p.1) h))
            (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.prod_nonneg fun u _ => ha (p.2 u)))
        calc ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
                Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = B),
              (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin (m + 1) => r t = i)).card - 1 : ℕ) : ℝ)) *
              (∏ t : Fin (m + 1), a (r t))
            = ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
                Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = B), g (f_map r) :=
              Finset.sum_congr rfl hterm_eq
          _ = ∑ p ∈ (Finset.univ.filter (fun r : Fin (m + 1) → Fin n =>
                Finset.univ.filter (fun t : Fin (m + 1) => r t = r z0) = B)).image f_map, g p :=
              (Finset.sum_image (fun r₁ h1 r₂ h2 hEq => hf_inj h1 h2 hEq)).symm
          _ ≤ ∑ p : Fin n × (Fin (m + 1 - h) → Fin n), g p :=
              Finset.sum_le_univ_sum_of_nonneg hg_nn
          _ = ((h - 1 : ℕ) : ℝ) * (∑ i : Fin n, (a i) ^ h) *
              (∑ r' : Fin (m + 1 - h) → Fin n,
                (∏ i ∈ Finset.univ.image r', (((Finset.univ.filter (fun u : Fin (m + 1 - h) => r' u = i)).card - 1 : ℕ) : ℝ)) *
                (∏ u : Fin (m + 1 - h), a (r' u))) := by
              rw [Fintype.sum_prod_type]
              set S2 : ℝ := ∑ r' : Fin (m + 1 - h) → Fin n,
                (∏ i ∈ Finset.univ.image r', (((Finset.univ.filter (fun u : Fin (m + 1 - h) => r' u = i)).card - 1 : ℕ) : ℝ)) *
                (∏ u : Fin (m + 1 - h), a (r' u))
              change ∑ x : Fin n, ∑ r' : Fin (m + 1 - h) → Fin n,
                ((h - 1 : ℕ) : ℝ) * (a x) ^ h *
                  ((∏ i ∈ Finset.univ.image r', (((Finset.univ.filter (fun u : Fin (m + 1 - h) => r' u = i)).card - 1 : ℕ) : ℝ)) *
                   (∏ u : Fin (m + 1 - h), a (r' u))) =
                ((h - 1 : ℕ) : ℝ) * (∑ i : Fin n, (a i) ^ h) * S2
              simp_rw [← Finset.mul_sum]
              change ∑ x : Fin n, ((h - 1 : ℕ) : ℝ) * (a x) ^ h * S2 =
                ((h - 1 : ℕ) : ℝ) * (∑ i : Fin n, (a i) ^ h) * S2
              have hfac : ∀ c : ℝ, ∑ x : Fin n, ((h - 1 : ℕ) : ℝ) * (a x) ^ h * c =
                  ((h - 1 : ℕ) : ℝ) * (∑ i : Fin n, (a i) ^ h) * c := fun c => by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
              exact hfac S2
          _ ≤ ((h - 1 : ℕ) : ℝ) * 1 * (Sseq (m + 1 - h) : ℝ) := by
              have ha_le1 : ∀ i : Fin n, a i ≤ 1 := fun i => by
                have : (a i) ^ 2 ≤ 1 := (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)).trans hsq
                nlinarith [ha i]
              have hah_le : ∑ i : Fin n, (a i) ^ h ≤ 1 :=
                (Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one (ha i) (ha_le1 i) h2).trans hsq
              have hih := ih (m + 1 - h) (by omega)
              have hsum_nn : 0 ≤ ∑ i : Fin n, (a i) ^ h := Finset.sum_nonneg fun i _ => pow_nonneg (ha i) h
              have hr'_nn : 0 ≤ ∑ r' : Fin (m + 1 - h) → Fin n,
                  (∏ i ∈ Finset.univ.image r', (((Finset.univ.filter (fun u : Fin (m + 1 - h) => r' u = i)).card - 1 : ℕ) : ℝ)) *
                  (∏ u : Fin (m + 1 - h), a (r' u)) :=
                Finset.sum_nonneg fun r' _ => mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
                  (Finset.prod_nonneg fun u _ => ha (r' u))
              have h1 : ((h - 1 : ℕ) : ℝ) * (∑ i : Fin n, (a i) ^ h) ≤ ((h - 1 : ℕ) : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hah_le (Nat.cast_nonneg _)
              exact mul_le_mul h1 hih hr'_nn (by positivity)
          _ = ((h - 1 : ℕ) : ℝ) * (Sseq (m + 1 - h) : ℝ) := by ring
      calc ∑ B' ∈ (Finset.univ.erase z0).powersetCard (h - 1), _
          ≤ ∑ _B' ∈ (Finset.univ.erase z0).powersetCard (h - 1),
              ((h - 1 : ℕ) : ℝ) * (Sseq (m + 1 - h) : ℝ) := Finset.sum_le_sum hB_bound
        _ = ((m.choose (h - 1) * (h - 1) * Sseq (m + 1 - h) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_powersetCard,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
                Nat.add_sub_cancel, nsmul_eq_mul]
            push_cast; ring

/-- **Lemma 3.1 (`abs_Hterm_le_tail`)**:
For any `M ≥ 0` bounding `|elemSymm k x| ≤ M` on the centered unit sphere,
`ZeroMargins Z`, `frobNormSq Z = 1`, `R ≥ 0`, `2 ≤ k ≤ n`:
`|Hterm k (R • Z)| ≤ R^k * M * min (Real.sqrt ((n : ℝ) ^ k)) (Acoeff n k * Sseq k)`. -/
theorem abs_Hterm_le_tail {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hdiag : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) → (∑ i : Fin n, (x i) ^ 2 = 1) →
      |elemSymm k x| ≤ M)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : ZeroMargins Z) (hnorm : frobNormSq Z = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    |Hterm k (R • Z)| ≤ R ^ k * M * min (Real.sqrt ((n : ℝ) ^ k)) (Acoeff n k * (Sseq k : ℝ)) := by
  have hn : 0 < n := by omega
  have hA_pos : 0 < Acoeff n k := Acoeff_pos hn
  let a : Fin n → ℝ := fun i => Real.sqrt (∑ j : Fin n, (Z i j) ^ 2)
  have ha_nn : ∀ i, 0 ≤ a i := fun i => Real.sqrt_nonneg _
  have ha_sq : ∑ i : Fin n, (a i) ^ 2 = 1 := by
    have h1 : ∀ i, (a i) ^ 2 = ∑ j : Fin n, (Z i j) ^ 2 := fun i =>
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
    simp_rw [h1]; exact hnorm
  rw [Hterm_smul, abs_mul, abs_of_nonneg (pow_nonneg hR k), Hterm, abs_mul, abs_of_pos hA_pos,
      mul_min_of_nonneg _ _ (mul_nonneg (pow_nonneg hR k) hM_nn)]
  refine le_min ?_ ?_
  · -- Bound 1: `R^k * A_k * |sigma k Z| ≤ R^k * M * √(n^k)`!
    have hsum_a : ∑ i : Fin n, a i ≤ Real.sqrt (n : ℝ) := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) a
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                 nsmul_eq_mul, mul_one, ha_sq] at hCS
      exact Real.le_sqrt_of_sq_le hCS
    have hsig : |sigma k Z| ≤ M * (((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * (Real.sqrt (n : ℝ) / (n : ℝ)) ^ k) := by
      rw [sigma_eq_sum_symmPol]
      calc |∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), symmPol k (fun t => Z (r t))|
          ≤ ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), |symmPol k (fun t => Z (r t))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), M * ∏ t : Fin k, a (r t) :=
            Finset.sum_le_sum fun r _ => banach_polarization (by omega) hM_nn hdiag (fun t => Z (r t)) (fun t => hZ.1 (r t))
        _ = M * ∑ r ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop), ∏ t : Fin k, a (r t) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ M * (((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * ((∑ i : Fin n, a i) / (n : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left (sum_inj_prod_le_avg hn hkn a ha_nn) hM_nn
        _ ≤ M * (((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * (Real.sqrt (n : ℝ) / (n : ℝ)) ^ k) := by
            gcongr
    have halg : Acoeff n k * (((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * (Real.sqrt (n : ℝ) / (n : ℝ)) ^ k) =
        Real.sqrt ((n : ℝ) ^ k) := by
      unfold Acoeff
      have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hmkf : ((n - k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hsqrt_pow : ∀ m : ℕ, Real.sqrt ((n : ℝ) ^ m) = (Real.sqrt (n : ℝ)) ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg n) _), ih]
      rw [div_pow, hsqrt_pow k]
      field_simp [hnf, hmkf, pow_ne_zero k hnR]
    calc R ^ k * (Acoeff n k * |sigma k Z|)
        ≤ R ^ k * (Acoeff n k * (M * (((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * (Real.sqrt (n : ℝ) / (n : ℝ)) ^ k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsig hA_pos.le) (pow_nonneg hR k)
      _ = R ^ k * M * (Acoeff n k * (((n.factorial : ℝ) / ((n - k).factorial : ℝ)) * (Real.sqrt (n : ℝ) / (n : ℝ)) ^ k)) := by ring
      _ = R ^ k * M * Real.sqrt ((n : ℝ) ^ k) := by rw [halg]
  · -- Bound 2: `|sigma k Z| ≤ M * Sseq k`!
    have hsig2 : |sigma k Z| ≤ M * (Sseq k : ℝ) := by
      rw [sigma_eq_sum_symmPol, sum_inj_eq_sum_perm_sign]
      -- Drop fixed-point permutations `π` using zero column sums of `Z`!
      have hdrop : ∀ π : Perm (Fin k), (∃ t₀, π t₀ = t₀) →
          ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
            symmPol k (fun t => Z (r t)) = 0 := by
        intro π ⟨t₀, ht₀⟩
        unfold symmPol
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hzero : ∀ c : Fin k → Fin n,
            ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
              ∏ t : Fin k, Z (r t) (c t) = 0 :=
          fun c => sum_fix_vanish_of_fixedPoint hZ.2 π ht₀ c
        simp [hzero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Perm (Fin k) => ∀ t, π t ≠ t)]
      have hz : ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => ¬ ∀ t, π t ≠ t),
          ((Perm.sign π : ℤ) : ℝ) *
            ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
              symmPol k (fun t => Z (r t)) = 0 := by
        refine Finset.sum_eq_zero fun π hπ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hπ
        rw [hdrop π hπ, mul_zero]
      rw [hz, add_zero]
      -- Swap sum over `π` (derangements) and `r : Fin k → Fin n`!
      have hswap :
          ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => ∀ t, π t ≠ t),
            ((Perm.sign π : ℤ) : ℝ) *
              ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin n => ∀ t, r (π t) = r t),
                symmPol k (fun t => Z (r t)) =
          ∑ r : Fin k → Fin n,
            ((∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => (∀ t, π t ≠ t) ∧ ∀ t, r (π t) = r t),
                (Perm.sign π : ℤ)) : ℝ) * symmPol k (fun t => Z (r t)) := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        have hpush : ∀ π : Perm (Fin k),
            (if ∀ t, π t ≠ t then
              ∑ r : Fin k → Fin n, if ∀ t, r (π t) = r t then ((Perm.sign π : ℤ) : ℝ) * symmPol k (fun t => Z (r t)) else 0
            else 0) =
            ∑ r : Fin k → Fin n,
              if (∀ t, π t ≠ t) ∧ ∀ t, r (π t) = r t then ((Perm.sign π : ℤ) : ℝ) * symmPol k (fun t => Z (r t)) else 0 :=
          fun π => by split_ifs with h <;> simp [h]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ => by split_ifs <;> simp
      rw [hswap]
      -- For each `r : Fin k → Fin n`, the signed count of fiber-preserving derangements equals
      -- `∏ i ∈ univ.image r, (-1)^{|fib(i)| - 1} * (|fib(i)| - 1)`!
      have hfib_sgn : ∀ r : Fin k → Fin n,
          |((∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => (∀ t, π t ≠ t) ∧ ∀ t, r (π t) = r t),
              (Perm.sign π : ℤ)) : ℝ)| =
          ∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin k => r t = i)).card - 1 : ℕ) : ℝ) := by
        intro r
        -- Factor `{π : Perm (Fin k) | r ∘ π = r}` as `∀ i ∈ univ.image r, Perm {t // r t = i}`!
        -- Better: prove by strong induction on `s : Finset (Fin k)` that for any `r : Fin k → Fin n`,
        -- the signed derangement sum on `{π : Perm s | ∀ t, r (π t) = r t}` factors over `s.image r`!
        let P (s : Finset (Fin k)) : Prop :=
          ∑ π ∈ Finset.univ.filter (fun π : Perm s => (∀ t, π t ≠ t) ∧ ∀ t, r (π t).1 = r t.1),
            (Perm.sign π : ℤ) =
          ∏ i ∈ s.image r, ((-1 : ℤ) ^ ((s.filter (fun t => r t = i)).card - 1) *
            (((s.filter (fun t => r t = i)).card - 1 : ℕ) : ℤ))
        have hP : ∀ s : Finset (Fin k), P s := by
          intro s
          induction hn_img : (s.image r).card generalizing s with
          | zero =>
            have hs_emp : s = ∅ := by
              rw [Finset.card_eq_zero, Finset.image_eq_empty] at hn_img; exact hn_img
            subst hs_emp
            have huniq : Finset.univ.filter (fun π : Perm (∅ : Finset (Fin k)) =>
                (∀ t, π t ≠ t) ∧ ∀ t, r (π t).1 = r t.1) = {1} := by
              ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun _ => Equiv.ext fun t => (Finset.notMem_empty t.1 t.2).elim,
                     fun _ => ⟨fun t => (Finset.notMem_empty t.1 t.2).elim, fun t => (Finset.notMem_empty t.1 t.2).elim⟩⟩
            dsimp [P]; rw [huniq]; simp
          | succ m ihm =>
            have hne_img : (s.image r).Nonempty := Finset.card_pos.mp (by omega)
            rcases hne_img with ⟨i₀, hi₀⟩
            let s₁ := s.filter (fun t => r t = i₀)
            let s₂ := s.filter (fun t => r t ≠ i₀)
            have hs₁_ne : s₁.Nonempty := by
              rcases Finset.mem_image.mp hi₀ with ⟨t, ht, rfl⟩
              exact ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
            have himg₂ : s₂.image r = (s.image r).erase i₀ := by
              ext i; simp only [s₂, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨t, ⟨ht, hne⟩, hEq⟩ => ⟨hEq ▸ hne, t, ht, hEq⟩,
                     fun ⟨hne, t, ht, hEq⟩ => ⟨t, ⟨ht, hEq.symm ▸ hne⟩, hEq⟩⟩
            have hcard₂ : (s₂.image r).card = m := by
              rw [himg₂, Finset.card_erase_of_mem hi₀, hn_img]; rfl
            -- Equivalence `s ≃ s₁ ⊕ s₂` induces `Perm s_fiber ≃ Perm s₁ × Perm s₂` preserving `sign = sign * sign`!
            let eSum : {x // x ∈ s} ≃ {x // x ∈ s₁} ⊕ {x // x ∈ s₂} :=
              { toFun := fun ⟨x, hx⟩ => if h : r x = i₀ then Sum.inl ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
                                        else Sum.inr ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
                invFun := fun u => match u with
                  | Sum.inl ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).1⟩
                  | Sum.inr ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).1⟩
                left_inv := fun ⟨x, hx⟩ => by by_cases h : r x = i₀ <;> simp [h]
                right_inv := fun u => by
                  cases u with
                  | inl x => simp [(Finset.mem_filter.mp x.2).2]
                  | inr x => simp [(Finset.mem_filter.mp x.2).2] }
            -- Compute `P s` as product of `derangements s₁` and `P s₂`!
            have hprod_sum :
                ∑ π ∈ Finset.univ.filter (fun π : Perm s => (∀ t, π t ≠ t) ∧ ∀ t, r (π t).1 = r t.1),
                  (Perm.sign π : ℤ) =
                (∑ π₁ ∈ Finset.univ.filter (fun π₁ : Perm s₁ => ∀ t, π₁ t ≠ t), (Perm.sign π₁ : ℤ)) *
                (∑ π₂ ∈ Finset.univ.filter (fun π₂ : Perm s₂ => (∀ t, π₂ t ≠ t) ∧ ∀ t, r (π₂ t).1 = r t.1),
                  (Perm.sign π₂ : ℤ)) := by
              let mkP1 (π : Perm s) (hfib : ∀ t : s, r (π t).1 = r t.1) : Perm s₁ :=
                { toFun := fun ⟨x, hx⟩ => ⟨(π ⟨x, (Finset.mem_filter.mp hx).1⟩).1,
                    Finset.mem_filter.mpr ⟨(π ⟨x, (Finset.mem_filter.mp hx).1⟩).2,
                      (hfib ⟨x, (Finset.mem_filter.mp hx).1⟩).trans (Finset.mem_filter.mp hx).2⟩⟩
                  invFun := fun ⟨y, hy⟩ => ⟨(π.symm ⟨y, (Finset.mem_filter.mp hy).1⟩).1,
                    Finset.mem_filter.mpr ⟨(π.symm ⟨y, (Finset.mem_filter.mp hy).1⟩).2,
                      (hfib (π.symm ⟨y, (Finset.mem_filter.mp hy).1⟩)).symm.trans (by simp [(Finset.mem_filter.mp hy).2])⟩⟩
                  left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
                    have h := congrArg Subtype.val (π.symm_apply_apply ⟨x, (Finset.mem_filter.mp hx).1⟩)
                    simpa only [Subtype.eta] using h)
                  right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
                    have h := congrArg Subtype.val (π.apply_symm_apply ⟨y, (Finset.mem_filter.mp hy).1⟩)
                    simpa only [Subtype.eta] using h) }
              let mkP2 (π : Perm s) (hfib : ∀ t : s, r (π t).1 = r t.1) : Perm s₂ :=
                { toFun := fun ⟨x, hx⟩ => ⟨(π ⟨x, (Finset.mem_filter.mp hx).1⟩).1,
                    Finset.mem_filter.mpr ⟨(π ⟨x, (Finset.mem_filter.mp hx).1⟩).2,
                      fun h => (Finset.mem_filter.mp hx).2 ((hfib ⟨x, (Finset.mem_filter.mp hx).1⟩).symm.trans h)⟩⟩
                  invFun := fun ⟨y, hy⟩ => ⟨(π.symm ⟨y, (Finset.mem_filter.mp hy).1⟩).1,
                    Finset.mem_filter.mpr ⟨(π.symm ⟨y, (Finset.mem_filter.mp hy).1⟩).2,
                      fun h => (Finset.mem_filter.mp hy).2 (by
                        have h1 := hfib (π.symm ⟨y, (Finset.mem_filter.mp hy).1⟩)
                        simp only [Equiv.apply_symm_apply] at h1; exact h1.trans h)⟩⟩
                  left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
                    have h := congrArg Subtype.val (π.symm_apply_apply ⟨x, (Finset.mem_filter.mp hx).1⟩)
                    simpa only [Subtype.eta] using h)
                  right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
                    have h := congrArg Subtype.val (π.apply_symm_apply ⟨y, (Finset.mem_filter.mp hy).1⟩)
                    simpa only [Subtype.eta] using h) }
              rw [Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_bij
                (fun π hπ => (mkP1 π (Finset.mem_filter.mp hπ).2.2, mkP2 π (Finset.mem_filter.mp hπ).2.2))
                (fun π hπ => by
                  have hder := (Finset.mem_filter.mp hπ).2.1
                  have hfib := (Finset.mem_filter.mp hπ).2.2
                  refine Finset.mem_product.mpr ⟨?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    intro ⟨x, hx⟩ hEq
                    exact hder ⟨x, (Finset.mem_filter.mp hx).1⟩ (Subtype.ext (by simpa [mkP1] using congrArg Subtype.val hEq))
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun ⟨x, hx⟩ hEq =>
                      hder ⟨x, (Finset.mem_filter.mp hx).1⟩ (Subtype.ext (by simpa [mkP2] using congrArg Subtype.val hEq)),
                           fun ⟨x, hx⟩ => hfib ⟨x, (Finset.mem_filter.mp hx).1⟩⟩)
                (fun π₁ h1 π₂ h2 hEq => by
                  refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
                  by_cases hrx : r x = i₀
                  · exact congrArg (fun p : Perm s₁ × Perm s₂ => (p.1 ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩).1) hEq
                  · exact congrArg (fun p : Perm s₁ × Perm s₂ => (p.2 ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩).1) hEq)
                (fun ⟨π₁, π₂⟩ hp => by
                  have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
                  have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
                  let π : Perm s := (Equiv.permCongr eSum).symm (Equiv.sumCongr π₁ π₂)
                  have hπ_mem : π ∈ Finset.univ.filter (fun τ : Perm s => (∀ t, τ t ≠ t) ∧ ∀ t, r (τ t).1 = r t.1) := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · intro t hEq
                      rcases t with ⟨x, hx⟩
                      by_cases hrx : r x = i₀
                      · have hval : (π ⟨x, hx⟩).1 = (π₁ ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩).1 := by
                          simp [π, eSum, hrx]
                        exact hp1 ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩ (Subtype.ext (hval.symm.trans (congrArg Subtype.val hEq)))
                      · have hval : (π ⟨x, hx⟩).1 = (π₂ ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩).1 := by
                          simp [π, eSum, hrx]
                        exact hp2.1 ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩ (Subtype.ext (hval.symm.trans (congrArg Subtype.val hEq)))
                    · intro t
                      rcases t with ⟨x, hx⟩
                      by_cases hrx : r x = i₀
                      · have hval : (π ⟨x, hx⟩).1 = (π₁ ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩).1 := by
                          simp [π, eSum, hrx]
                        rw [hval]
                        exact (Finset.mem_filter.mp (π₁ ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩).2).2.trans hrx.symm
                      · have hval : (π ⟨x, hx⟩).1 = (π₂ ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩).1 := by
                          simp [π, eSum, hrx]
                        rw [hval]; exact hp2.2 ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩
                  refine ⟨π, hπ_mem, Prod.ext (Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_) (Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_)⟩
                  · simp [mkP1, π, eSum, (Finset.mem_filter.mp hx).2]
                  · simp [mkP2, π, eSum, (Finset.mem_filter.mp hx).2])
                (fun π hπ => by
                  have hfib := (Finset.mem_filter.mp hπ).2.2
                  have hcong : Equiv.permCongr eSum π = Equiv.sumCongr (mkP1 π hfib) (mkP2 π hfib) := by
                    refine Equiv.ext fun u => ?_
                    cases u with
                    | inl x =>
                      have hrx := (Finset.mem_filter.mp x.2).2
                      have hπx : r (π ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).1 = i₀ := (hfib _).trans hrx
                      simp [eSum, hπx, mkP1]
                    | inr x =>
                      have hrx := (Finset.mem_filter.mp x.2).2
                      have hπx : r (π ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).1 ≠ i₀ :=
                        fun h => hrx ((hfib _).symm.trans h)
                      simp [eSum, hπx, mkP2]
                  have hs := congrArg Perm.sign hcong
                  rw [Perm.sign_permCongr, Perm.sign_sumCongr] at hs
                  exact_mod_cast hs)
            -- Evaluate first factor via `sum_sign_derangements`, second via `ihm s₂ hcard₂`!
            have hs₁_sum : ∑ π₁ ∈ Finset.univ.filter (fun π₁ : Perm s₁ => ∀ t, π₁ t ≠ t), (Perm.sign π₁ : ℤ) =
                (-1 : ℤ) ^ (s₁.card - 1) * ((s₁.card - 1 : ℕ) : ℤ) := by
              let e1 : {x // x ∈ s₁} ≃ Fin s₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe s₁)
              have htr : ∑ π₁ ∈ Finset.univ.filter (fun π₁ : Perm s₁ => ∀ t, π₁ t ≠ t), (Perm.sign π₁ : ℤ) =
                  ∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin s₁.card) => ∀ t, τ t ≠ t), (Perm.sign τ : ℤ) := by
                let conj := Equiv.permCongr e1
                refine Finset.sum_bij (fun τ _ => conj τ)
                  (fun τ hτ => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
                    intro y hy; exact hτ (e1.symm y) (e1.injective (by simpa [conj] using hy)))
                  (fun _ _ _ _ h => conj.injective h)
                  (fun σ hσ => ⟨conj.symm σ, by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
                    intro x hx; exact hσ (e1 x) (e1.symm.injective (by simpa [conj] using hx)), conj.apply_symm_apply σ⟩)
                  (fun τ _ => by simp [conj, Perm.sign_permCongr])
              rw [htr, sum_sign_derangements]
              have hne0 : s₁.card ≠ 0 := (Finset.card_pos.mpr hs₁_ne).ne'
              simp [hne0]
            have hih2 : P s₂ := ihm s₂ hcard₂
            dsimp [P] at hih2 ⊢
            rw [hprod_sum, hs₁_sum, hih2, ← Finset.mul_prod_erase _ _ hi₀, ← himg₂]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp (himg₂ ▸ hi)).1
            have hfilt_eq : s₂.filter (fun t => r t = i) = s.filter (fun t => r t = i) := by
              ext t; simp only [s₂, Finset.mem_filter]
              exact ⟨fun ⟨⟨ht, _⟩, hEq⟩ => ⟨ht, hEq⟩, fun ⟨ht, hEq⟩ => ⟨⟨ht, hEq.symm ▸ hi_ne⟩, hEq⟩⟩
            rw [hfilt_eq]
        -- Apply `hP Finset.univ`, transport from `Perm (Finset.univ : Finset (Fin k))` to `Perm (Fin k)`, and take `|·|`!
        have huniv := hP Finset.univ
        dsimp [P] at huniv
        let eU : {t : Fin k // t ∈ (Finset.univ : Finset (Fin k))} ≃ Fin k := Equiv.subtypeUnivEquiv Finset.mem_univ
        have htr : ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => (∀ t, π t ≠ t) ∧ ∀ t, r (π t) = r t), (Perm.sign π : ℤ) =
            ∑ π ∈ Finset.univ.filter (fun π : Perm (Finset.univ : Finset (Fin k)) =>
                (∀ t, π t ≠ t) ∧ ∀ t, r (π t).1 = r t.1), (Perm.sign π : ℤ) := by
          let conj := Equiv.permCongr eU.symm
          refine Finset.sum_bij (fun π _ => conj π)
            (fun π hπ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
              exact ⟨fun ⟨t, _⟩ hEq => hπ.1 t (by simpa [conj, eU] using congrArg Subtype.val hEq),
                     fun ⟨t, _⟩ => by simpa [conj, eU] using hπ.2 t⟩)
            (fun _ _ _ _ h => conj.injective h)
            (fun σ hσ => ⟨conj.symm σ, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              exact ⟨fun t hEq => hσ.1 ⟨t, Finset.mem_univ t⟩ (Subtype.ext (by simpa [conj, eU] using hEq)),
                     fun t => by simpa [conj, eU] using hσ.2 ⟨t, Finset.mem_univ t⟩⟩, conj.apply_symm_apply σ⟩)
            (fun π _ => by simp [conj, Perm.sign_permCongr])
        rw [← Int.cast_sum, htr, huniv, Int.cast_prod, Finset.abs_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc |∑ r : Fin k → Fin n,
              ((∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => (∀ t, π t ≠ t) ∧ ∀ t, r (π t) = r t),
                  (Perm.sign π : ℤ)) : ℝ) * symmPol k (fun t => Z (r t))|
          ≤ ∑ r : Fin k → Fin n,
              |((∑ π ∈ Finset.univ.filter (fun π : Perm (Fin k) => (∀ t, π t ≠ t) ∧ ∀ t, r (π t) = r t),
                  (Perm.sign π : ℤ)) : ℝ) * symmPol k (fun t => Z (r t))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin k → Fin n,
              (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin k => r t = i)).card - 1 : ℕ) : ℝ)) *
              (M * ∏ t : Fin k, a (r t)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul, hfib_sgn r]
            exact mul_le_mul_of_nonneg_left
              (banach_polarization (by omega) hM_nn hdiag (fun t => Z (r t)) (fun t => hZ.1 (r t)))
              (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        _ = M * ∑ r : Fin k → Fin n,
              (∏ i ∈ Finset.univ.image r, (((Finset.univ.filter (fun t : Fin k => r t = i)).card - 1 : ℕ) : ℝ)) *
              (∏ t : Fin k, a (r t)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ M * (Sseq k : ℝ) := mul_le_mul_of_nonneg_left (sum_fiber_weight_le_Sseq a ha_nn ha_sq.le k) hM_nn
    calc R ^ k * (Acoeff n k * |sigma k Z|)
        ≤ R ^ k * (Acoeff n k * (M * (Sseq k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsig2 hA_pos.le) (pow_nonneg hR k)
      _ = R ^ k * M * (Acoeff n k * (Sseq k : ℝ)) := by ring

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

lemma outerRadius_le_innerRadius {n : ℕ} (hn : 4 ≤ n) : outerRadius n ≤ innerRadius n := by
  unfold outerRadius innerRadius
  split_ifs with h21 h11
  · exact le_rfl
  · have hm : 0 < n - 1 := by omega
    have hmR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    have hsq_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hmR
    have hnat : (Nat.sqrt (10800 ^ 2 / (n - 1))) ^ 2 * (n - 1) ≤ 10800 ^ 2 := by
      calc (Nat.sqrt (10800 ^ 2 / (n - 1))) ^ 2 * (n - 1)
          ≤ (10800 ^ 2 / (n - 1)) * (n - 1) := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.sqrt_le _)
        _ ≤ 10800 ^ 2 := Nat.div_mul_le_self _ _
    have hreal : ((Nat.sqrt (10800 ^ 2 / (n - 1)) : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 ≤ 10800 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmR.le]
      exact_mod_cast hnat
    have hle' : (Nat.sqrt (10800 ^ 2 / (n - 1)) : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 10800 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.sqrt (10800 ^ 2 / (n - 1)))) hsq_pos.le]
    have hq_eq : (outerRadiusQ n : ℝ) = (Nat.sqrt (10800 ^ 2 / (n - 1)) : ℝ) / 10000 := by
      unfold outerRadiusQ
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
      | k + 12 => simp
    rw [hq_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · omega
  · exact le_rfl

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

/-- Fast exact reversed list `[S_k, S_{k-1}, ..., S_0]` of Lemma 3.1 weights. -/
def SseqRev : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let prev := SseqRev k
    let next := (List.range k).foldl (fun acc j =>
      acc + k.choose (j + 1) * (j + 1) * prev.getD (j + 1) 0) 0
    next :: prev

def SseqFast (k : ℕ) : ℕ := (SseqRev k).headD 0

lemma SseqRev_eq (k : ℕ) : SseqRev k = (List.range (k + 1)).map (fun j => Sseq (k - j)) := by
  induction k with
  | zero => simp [SseqRev, Sseq_zero]
  | succ k ih =>
    rw [SseqRev]
    have hfold : ∀ (L : List ℕ) (a : ℕ) (f : ℕ → ℕ),
        L.foldl (fun acc x => acc + f x) a = a + (L.map f).sum := by
      intro L a f
      induction L generalizing a with
      | nil => simp
      | cons x xs ihL => simp [List.foldl, ihL, add_assoc]
    have hnext : (List.range k).foldl (fun acc j =>
        acc + k.choose (j + 1) * (j + 1) * (SseqRev k).getD (j + 1) 0) 0 = Sseq (k + 1) := by
      rw [hfold, zero_add, Sseq_succ]
      have hget : ∀ j ∈ List.range k,
          (SseqRev k).getD (j + 1) 0 = Sseq (k - (j + 1)) := fun j hj => by
        have hjk : j < k := List.mem_range.mp hj
        rw [ih]
        have hlen : j + 1 < ((List.range (k + 1)).map (fun t => Sseq (k - t))).length := by
          simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        simp
      have hmap : (List.range k).map (fun j => k.choose (j + 1) * (j + 1) * (SseqRev k).getD (j + 1) 0) =
          (List.range k).map (fun j => k.choose (j + 1) * (j + 1) * Sseq (k - (j + 1))) :=
        List.map_congr_left fun j hj => by rw [hget j hj]
      have hlist_sum : ∀ (m : ℕ) (f : ℕ → ℕ), ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := fun m f => by
        induction m with
        | zero => simp
        | succ m ihm => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ihm]; simp
      rw [hmap, hlist_sum]
      refine Finset.sum_bij (fun j _ => j + 2)
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun j₁ _ j₂ _ h => by omega)
        (fun h hh => ⟨h - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega),
          by have := Finset.mem_Icc.mp hh; omega⟩)
        (fun j _ => by
          have h1 : j + 2 - 1 = j + 1 := by omega
          have h2 : k + 1 - (j + 2) = k - (j + 1) := by omega
          rw [h1, h2])
    rw [hnext, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.sub_zero]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [Nat.succ_sub_succ]

lemma SseqFast_eq (k : ℕ) : SseqFast k = Sseq k := by
  simp [SseqFast, SseqRev_eq, List.range_succ_eq_map]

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

/-- Tail-recursive 3-term KKR recurrence for `twoValCoeff n j k` (O(k) in kernel `decide`). -/
def twoValLoop (n j : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, c0, _ => c0
  | rem + 1, r, c0, c1 =>
    let a : ℤ := ((n - j : ℕ) : ℤ)
    let b : ℤ := (j : ℤ)
    let rhs : ℤ := (b - a) * ((r + 1 : ℕ) : ℤ) * c1 - a * b * ((n - r : ℕ) : ℤ) * c0
    seqInt (rhs / ((r + 2 : ℕ) : ℤ)) fun c2 => twoValLoop n j rem (r + 1) c1 c2

def twoValCoeffFast (n j k : ℕ) : ℤ := twoValLoop n j k 0 1 0

private lemma twoValPoly_deriv_eq {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    let a : ℤ := (n - j : ℕ)
    let b : ℤ := (j : ℕ)
    (1 + Polynomial.C (a - b) * Polynomial.X - Polynomial.C (a * b) * Polynomial.X ^ 2) *
      (twoValPoly n j).derivative =
      -Polynomial.C (a * b * (n : ℤ)) * Polynomial.X * twoValPoly n j := by
  intro a b
  let u : ℤ[X] := 1 + Polynomial.C a * Polynomial.X
  let v : ℤ[X] := 1 - Polynomial.C b * Polynomial.X
  have hP : twoValPoly n j = u ^ j * v ^ (n - j) := rfl
  have hdu : u.derivative = Polynomial.C a := by simp [u]
  have hdv : v.derivative = -Polynomial.C b := by simp [v]
  have hu_pow : u * (u ^ j).derivative = Polynomial.C (a * b) * u ^ j := by
    rw [Polynomial.derivative_pow, hdu]
    have hsplit : u * u ^ (j - 1) = u ^ j := by
      conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    calc u * (Polynomial.C (j : ℤ) * u ^ (j - 1) * Polynomial.C a)
        = (Polynomial.C a * Polynomial.C (j : ℤ)) * (u * u ^ (j - 1)) := by ring
      _ = Polynomial.C (a * b) * u ^ j := by rw [← map_mul, hsplit]
  have hv_pow : v * (v ^ (n - j)).derivative = -Polynomial.C (a * b) * v ^ (n - j) := by
    rw [Polynomial.derivative_pow, hdv]
    have hsplit : v * v ^ (n - j - 1) = v ^ (n - j) := by
      conv_rhs => rw [show n - j = (n - j - 1) + 1 by omega, pow_succ']
    calc v * (Polynomial.C ((n - j : ℕ) : ℤ) * v ^ (n - j - 1) * -Polynomial.C b)
        = -(Polynomial.C ((n - j : ℕ) : ℤ) * Polynomial.C b) * (v * v ^ (n - j - 1)) := by ring
      _ = -Polynomial.C (a * b) * v ^ (n - j) := by rw [← map_mul, hsplit]
  have huv : u * v = 1 + Polynomial.C (a - b) * Polynomial.X - Polynomial.C (a * b) * Polynomial.X ^ 2 := by
    dsimp [u, v]; rw [map_sub, map_mul]; ring
  have hvmu : v - u = -Polynomial.C (n : ℤ) * Polynomial.X := by
    dsimp [u, v]
    have hab : a + b = (n : ℤ) := by dsimp [a, b]; omega
    rw [← hab, map_add]; ring
  rw [← huv, hP, Polynomial.derivative_mul]
  calc u * v * ((u ^ j).derivative * v ^ (n - j) + u ^ j * (v ^ (n - j)).derivative)
      = (u * (u ^ j).derivative) * v * v ^ (n - j) + u * u ^ j * (v * (v ^ (n - j)).derivative) := by ring
    _ = (Polynomial.C (a * b) * u ^ j) * v * v ^ (n - j) +
          u * u ^ j * (-Polynomial.C (a * b) * v ^ (n - j)) := by rw [hu_pow, hv_pow]
    _ = Polynomial.C (a * b) * (v - u) * (u ^ j * v ^ (n - j)) := by ring
    _ = Polynomial.C (a * b) * (-Polynomial.C (n : ℤ) * Polynomial.X) * (u ^ j * v ^ (n - j)) := by rw [hvmu]
    _ = -Polynomial.C (a * b * (n : ℤ)) * Polynomial.X * (u ^ j * v ^ (n - j)) := by simp only [map_mul]; ring

lemma twoValCoeff_zero (n j : ℕ) : twoValCoeff n j 0 = 1 := by
  unfold twoValCoeff twoValPoly
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

lemma twoValCoeff_one {n j : ℕ} (_hj : j ≤ n) : twoValCoeff n j 1 = 0 := by
  unfold twoValCoeff twoValPoly
  have hd : ∀ (c : ℤ) (m : ℕ), ((1 + Polynomial.C c * Polynomial.X) ^ m).coeff 1 = (m : ℤ) * c := fun c m => by
    have h0 : ((1 + Polynomial.C c * Polynomial.X) ^ m).derivative.eval 0 = (m : ℤ) * c := by
      rw [Polynomial.derivative_pow]
      simp [Polynomial.eval_pow]
    have h1 : ∀ p : ℤ[X], p.coeff 1 = p.derivative.eval 0 := fun p => by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [h1, h0]
  have h0_l : ((1 + Polynomial.C ((n - j : ℕ) : ℤ) * Polynomial.X) ^ j).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp
  have h0_r : ((1 - Polynomial.C (j : ℤ) * Polynomial.X) ^ (n - j)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp
  have h1_r : ((1 - Polynomial.C (j : ℤ) * Polynomial.X) ^ (n - j)).coeff 1 = ((n - j : ℕ) : ℤ) * (-(j : ℤ)) := by
    have hsub : (1 : ℤ[X]) - Polynomial.C (j : ℤ) * Polynomial.X = 1 + Polynomial.C (-(j : ℤ)) * Polynomial.X := by
      rw [map_neg]; ring
    rw [hsub, hd]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [zero_add]
  rw [h0_l, h0_r, hd, h1_r]
  ring

private lemma twoValCoeff_step {n j r : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hr : r ≤ n) :
    let a : ℤ := ((n - j : ℕ) : ℤ)
    let b : ℤ := (j : ℤ)
    ((b - a) * ((r + 1 : ℕ) : ℤ) * twoValCoeff n j (r + 1) -
      a * b * ((n - r : ℕ) : ℤ) * twoValCoeff n j r) / ((r + 2 : ℕ) : ℤ) =
    twoValCoeff n j (r + 2) := by
  intro a b
  have hde := congrArg (fun p : ℤ[X] => p.coeff (r + 1)) (twoValPoly_deriv_eq hj1 hjn)
  have hX2 : (Polynomial.X ^ 2 * (twoValPoly n j).derivative).coeff (r + 1) =
      (r : ℤ) * twoValCoeff n j r := by
    rw [sq, mul_assoc, Polynomial.coeff_X_mul]
    cases r with
    | zero => simp
    | succ s =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      unfold twoValCoeff; push_cast; ring
  have hlhs : ((1 + Polynomial.C (a - b) * Polynomial.X - Polynomial.C (a * b) * Polynomial.X ^ 2) *
        (twoValPoly n j).derivative).coeff (r + 1) =
      ((r + 2 : ℕ) : ℤ) * twoValCoeff n j (r + 2) +
        (a - b) * ((r + 1 : ℕ) : ℤ) * twoValCoeff n j (r + 1) -
        a * b * (r : ℤ) * twoValCoeff n j r := by
    have hexp : (1 + Polynomial.C (a - b) * Polynomial.X - Polynomial.C (a * b) * Polynomial.X ^ 2) *
          (twoValPoly n j).derivative =
        (twoValPoly n j).derivative +
          Polynomial.C (a - b) * (Polynomial.X * (twoValPoly n j).derivative) -
          Polynomial.C (a * b) * (Polynomial.X ^ 2 * (twoValPoly n j).derivative) := by ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, hX2, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    unfold twoValCoeff; push_cast; ring
  have hrhs : (-Polynomial.C (a * b * (n : ℤ)) * Polynomial.X * twoValPoly n j).coeff (r + 1) =
      -(a * b * (n : ℤ)) * twoValCoeff n j r := by
    have hexp : -Polynomial.C (a * b * (n : ℤ)) * Polynomial.X * twoValPoly n j =
        Polynomial.C (-(a * b * (n : ℤ))) * (Polynomial.X * twoValPoly n j) := by rw [map_neg]; ring
    rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]; rfl
  rw [hlhs, hrhs] at hde
  have hnr : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub hr
  have hmul : (b - a) * ((r + 1 : ℕ) : ℤ) * twoValCoeff n j (r + 1) -
      a * b * ((n - r : ℕ) : ℤ) * twoValCoeff n j r =
      ((r + 2 : ℕ) : ℤ) * twoValCoeff n j (r + 2) := by
    rw [hnr]; linarith
  rw [hmul]
  exact Int.mul_ediv_cancel_left _ (by positivity)

lemma twoValLoop_eq {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    ∀ rem r, r + rem ≤ n →
      twoValLoop n j rem r (twoValCoeff n j r) (twoValCoeff n j (r + 1)) = twoValCoeff n j (r + rem) := by
  intro rem
  induction rem with
  | zero => intro r _; simp [twoValLoop]
  | succ rem ih =>
    intro r hr
    simp only [twoValLoop, seqInt_eq]
    rw [twoValCoeff_step hj1 hjn (by omega), ih (r + 1) (by omega)]
    congr 1; omega

lemma twoValCoeffFast_eq {n j k : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hkn : k ≤ n) :
    twoValCoeffFast n j k = twoValCoeff n j k := by
  unfold twoValCoeffFast
  have h := twoValLoop_eq hj1 hjn k 0 (by omega)
  rwa [twoValCoeff_zero, twoValCoeff_one hjn.le, zero_add] at h

lemma twoValCoeff_symm_sq {n j k : ℕ} (hjn : j ≤ n) :
    (twoValCoeff n (n - j) k) ^ 2 = (twoValCoeff n j k) ^ 2 := by
  have hpoly : twoValPoly n (n - j) = (twoValPoly n j).comp (-Polynomial.X) := by
    unfold twoValPoly
    rw [Nat.sub_sub_self hjn]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
               Polynomial.one_comp, Polynomial.C_comp, Polynomial.X_comp]
    ring
  have hscale : ∀ (p : ℤ[X]) (m : ℕ), (p.comp (-Polynomial.X)).coeff m = (-1 : ℤ) ^ m * p.coeff m := fun p m => by
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
    have hterm : ∀ d ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (p.coeff d) * (-Polynomial.X) ^ d).coeff m =
          if d = m then (-1 : ℤ) ^ m * p.coeff m else 0 := fun d _ => by
      have hneg : (-Polynomial.X : ℤ[X]) ^ d = Polynomial.C ((-1 : ℤ) ^ d) * Polynomial.X ^ d := by
        rw [show (-Polynomial.X : ℤ[X]) = Polynomial.C (-1 : ℤ) * Polynomial.X by simp, mul_pow, ← map_pow]
      rw [hneg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hdm : d = m
      · subst hdm; simp [mul_comm]
      · simp [hdm, Ne.symm hdm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · have hgt : p.natDegree < m := by simp only [Finset.mem_range, not_lt] at hm; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hcoeff : twoValCoeff n (n - j) k = (-1 : ℤ) ^ k * twoValCoeff n j k := by
    unfold twoValCoeff; rw [hpoly, hscale]
  rw [hcoeff, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

/-- Strict tail-recursive `EnkSq n k` over `1 ≤ j ≤ n / 2` (ZERO lazy nesting in `decide`). -/
def EnkSqLoop (n k : ℕ) : ℕ → ℕ → ℤ → ℕ → QPair
  | 0, _, bn, bd => ⟨bn, bd⟩
  | rem + 1, j, bn, bd =>
    let c := twoValCoeffFast n j k
    seqInt (c * c) fun vn =>
      seqNat ((n * j * (n - j)) ^ k) fun vd =>
        match decide (bn * (vd : ℤ) ≤ vn * (bd : ℤ)) with
        | true => EnkSqLoop n k rem (j + 1) vn vd
        | false => EnkSqLoop n k rem (j + 1) bn bd

def EnkSqQ (n k : ℕ) : QPair := EnkSqLoop n k (n / 2) 1 0 1

lemma EnkSqLoop_pos {n k : ℕ} (hn : 2 ≤ n) :
    ∀ rem j bn bd, 1 ≤ j → j + rem ≤ n / 2 + 1 → 0 < bd → (EnkSqLoop n k rem j bn bd).Pos := by
  intro rem
  induction rem with
  | zero => intro j bn bd _ _ hbd; exact hbd
  | succ rem ih =>
    intro j bn bd hj hrem hbd
    unfold EnkSqLoop
    rw [seqInt_eq, seqNat_eq]
    split
    · exact ih (j + 1) _ _ (by omega) (by omega)
        (pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) k)
    · exact ih (j + 1) _ _ (by omega) (by omega) hbd

lemma EnkSqQ_pos {n k : ℕ} (hn : 2 ≤ n) : (EnkSqQ n k).Pos :=
  EnkSqLoop_pos hn (n / 2) 1 0 1 le_rfl (by omega) Nat.zero_lt_one

private lemma EnkSqLoop_toReal {n k : ℕ} (hn : 2 ≤ n) :
    ∀ rem j bn bd, 1 ≤ j → j + rem ≤ n / 2 + 1 → 0 < bd →
      (EnkSqLoop n k rem j bn bd).toReal =
        (List.range rem).foldl (fun acc t =>
          max acc (((twoValCoeffFast n (j + t) k : ℝ) ^ 2) / (((n * (j + t) * (n - (j + t)) : ℕ) : ℝ) ^ k)))
          ((bn : ℝ) / (bd : ℝ)) := by
  intro rem
  induction rem with
  | zero => intro j bn bd _ _ _; rfl
  | succ rem ih =>
    intro j bn bd hj hrem hbd
    unfold EnkSqLoop
    rw [seqInt_eq, seqNat_eq]
    have hvd : 0 < (n * j * (n - j)) ^ k :=
      pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) k
    have hrange : List.range (rem + 1) = 0 :: (List.range rem).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldl_cons, List.foldl_map]
    simp only [add_zero]
    have hstep_eq : (fun (acc : ℝ) (x : ℕ) =>
        max acc (((twoValCoeffFast n (j + (x + 1)) k : ℝ) ^ 2) / (((n * (j + (x + 1)) * (n - (j + (x + 1))) : ℕ) : ℝ) ^ k))) =
        (fun (acc : ℝ) (t : ℕ) =>
        max acc (((twoValCoeffFast n (j + 1 + t) k : ℝ) ^ 2) / (((n * (j + 1 + t) * (n - (j + 1 + t)) : ℕ) : ℝ) ^ k))) := by
      funext acc t; rw [show j + (t + 1) = j + 1 + t by omega]
    rw [hstep_eq]
    set vn : ℤ := twoValCoeffFast n j k * twoValCoeffFast n j k
    set vd : ℕ := (n * j * (n - j)) ^ k
    have hvnR : (vn : ℝ) = (twoValCoeffFast n j k : ℝ) ^ 2 := by dsimp [vn]; push_cast; ring
    have hvdR_eq : (vd : ℝ) = ((n * j * (n - j) : ℕ) : ℝ) ^ k := by dsimp [vd]; push_cast; rfl
    have hbdR : (0 : ℝ) < (bd : ℝ) := by exact_mod_cast hbd
    have hvdR : (0 : ℝ) < (vd : ℝ) := by exact_mod_cast hvd
    split
    · rename_i hdec
      have hZ : bn * (vd : ℤ) ≤ vn * (bd : ℤ) := of_decide_eq_true hdec
      have hR : (bn : ℝ) / (bd : ℝ) ≤ (vn : ℝ) / (vd : ℝ) := by
        rw [div_le_div_iff₀ hbdR hvdR]; exact_mod_cast hZ
      rw [ih (j + 1) vn vd (by omega) (by omega) hvd, max_eq_right (by rwa [hvnR, hvdR_eq] at hR), hvnR, hvdR_eq]
    · rename_i hdec
      have hnot : ¬ (bn * (vd : ℤ) ≤ vn * (bd : ℤ)) := of_decide_eq_false hdec
      have hR : (vn : ℝ) / (vd : ℝ) ≤ (bn : ℝ) / (bd : ℝ) := by
        rw [div_le_div_iff₀ hvdR hbdR]
        have : vn * (bd : ℤ) ≤ bn * (vd : ℤ) := by omega
        exact_mod_cast this
      rw [ih (j + 1) bn bd (by omega) (by omega) hbd, max_eq_left (by rwa [hvnR, hvdR_eq] at hR)]

lemma EnkSqQ_eq {n k : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n) :
    (EnkSqQ n k).toReal = EnkSq n k := by
  unfold EnkSq EnkSqQ
  simp only [hn, ↓reduceDIte]
  rw [EnkSqLoop_toReal hn (n / 2) 1 0 1 le_rfl (by omega) Nat.zero_lt_one]
  simp only [Int.cast_zero, Nat.cast_one, zero_div]
  let fR : ℕ → ℝ := fun t =>
    ((twoValCoeffFast n (1 + t) k : ℝ) ^ 2) / (((n * (1 + t) * (n - (1 + t)) : ℕ) : ℝ) ^ k)
  change (List.range (n / 2)).foldl (fun acc t => max acc (fR t)) 0 = _
  let g : ℕ → ℝ := fun j => ((twoValCoeff n j k : ℝ) ^ 2) / ((n * j * (n - j) : ℝ) ^ k)
  have hterm : ∀ t ∈ List.range (n / 2), fR t = g (t + 1) := by
    intro t ht
    have htlt : t < n / 2 := List.mem_range.mp ht
    have hj1 : 1 ≤ t + 1 := by omega
    have hjn : t + 1 < n := by omega
    dsimp [fR, g]
    rw [show 1 + t = t + 1 by omega, twoValCoeffFast_eq hj1 hjn hkn]
    push_cast; rw [Nat.cast_sub hjn.le]; push_cast; rfl
  have hfold_le : ∀ (L : List ℕ) (a : ℝ) (f : ℕ → ℝ) (M : ℝ),
      a ≤ M → (∀ x ∈ L, f x ≤ M) → L.foldl (fun acc x => max acc (f x)) a ≤ M := by
    intro L a f M ha hL
    induction L generalizing a with
    | nil => exact ha
    | cons x xs ih =>
      exact ih (max a (f x)) (max_le ha (hL x (by simp))) (fun y hy => hL y (by simp [hy]))
  have hfold_ge_init : ∀ (L : List ℕ) (a : ℝ) (f : ℕ → ℝ),
      a ≤ L.foldl (fun acc x => max acc (f x)) a := by
    intro L a f
    induction L generalizing a with
    | nil => exact le_rfl
    | cons x xs ih => exact (le_max_left a (f x)).trans (ih _)
  have hfold_ge_mem : ∀ (L : List ℕ) (a : ℝ) (f : ℕ → ℝ) (x : ℕ),
      x ∈ L → f x ≤ L.foldl (fun acc y => max acc (f y)) a := by
    intro L a f x hx
    induction L generalizing a with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (le_max_right a (f x)).trans (hfold_ge_init ys _ f)
      · exact ih _ hmem
  refine le_antisymm ?_ ?_
  · refine hfold_le _ _ _ _ ?_ fun t ht => ?_
    · have h1 : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hnn : (0 : ℝ) ≤ g 1 := by dsimp [g]; simp only [Nat.cast_one, mul_one]; positivity
      exact hnn.trans (Finset.le_sup' g h1)
    · rw [hterm t ht]
      have htlt : t < n / 2 := List.mem_range.mp ht
      exact Finset.le_sup' g (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · refine Finset.sup'_le _ _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    by_cases hle : j ≤ n / 2
    · have ht : j - 1 ∈ List.range (n / 2) := List.mem_range.mpr (by omega)
      have hge := hfold_ge_mem (List.range (n / 2)) 0 fR (j - 1) ht
      rw [hterm (j - 1) ht, show j - 1 + 1 = j by omega] at hge
      exact hge
    · have hj'1 : 1 ≤ n - j := by omega
      have hj'le : n - j ≤ n / 2 := by omega
      have ht : n - j - 1 ∈ List.range (n / 2) := List.mem_range.mpr (by omega)
      have hge := hfold_ge_mem (List.range (n / 2)) 0 fR (n - j - 1) ht
      rw [hterm (n - j - 1) ht, show n - j - 1 + 1 = n - j by omega] at hge
      have hgsym : g (n - j) = g j := by
        dsimp [g]
        have hsq : ((twoValCoeff n (n - j) k : ℝ) ^ 2) = ((twoValCoeff n j k : ℝ) ^ 2) := by
          exact_mod_cast twoValCoeff_symm_sq hjn.le
        rw [hsq]
        have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
        have hcast2 : (n : ℝ) - ((n - j : ℕ) : ℝ) = (j : ℝ) := by rw [hcast]; ring
        rw [hcast2, hcast]; ring
      rwa [hgsym] at hge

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

def tailRadSmall (n Rn Rd k : ℕ) : QPair :=
  let u := (QPair.norm (Rn : ℤ) Rd).pow (2 * k)
  let eSq := EnkSqQ n k
  let mSq := (QPair.ofNat (n ^ k)).qmin (((AcoeffQ n k).mul (QPair.ofNat (SseqFast k))).pow 2)
  u.mul (eSq.mul mSq)

def tailNumSmall (n Rn Rd k : ℕ) : ℕ := upperSqrtNum (tailRadSmall n Rn Rd k) 10000000

def radPair (n : ℕ) : ℕ × ℕ :=
  match n with
  | 4 => (543, 1000) | 5 => (51, 100) | 6 => (12, 25) | 7 => (9, 20)
  | 8 => (43, 100) | 9 => (41, 100) | 10 => (2, 5) | 11 => (39, 100)
  | 12 => (407, 1250) | 13 => (3117, 10000) | 14 => (599, 2000) | 15 => (1443, 5000)
  | 16 => (697, 2500) | 17 => (27, 100) | 18 => (2619, 10000) | 19 => (509, 2000)
  | 20 => (2477, 10000) | _ => (1207, 5000)

def t7Table (n : ℕ) : ℕ :=
  if n ≤ 6 then 0 else if n = 7 then 32361 else if n = 8 then 79065 else if n = 9 then 113852
  else if n = 10 then 169770 else if n = 11 then 232236 else if n = 12 then 84327
  else if n = 13 then 69317 else if n = 14 then 57477 else if n = 15 then 42666
  else if n = 16 then 33622 else if n = 17 then 25020 else if n = 18 then 19416
  else if n = 19 then 15135 else if n = 20 then 11793 else 9383

private lemma t7_sum_le_table_all :
    (List.range 18).all (fun j =>
      let n := j + 4
      let rp := radPair n
      decide ((List.range (n - 6)).foldl (fun acc t => acc + tailNumSmall n rp.1 rp.2 (t + 7)) 0 ≤ t7Table n)) = true := by
  decide +kernel

theorem outer_4_21_tail {n : ℕ} (hn4 : 4 ≤ n) (hn21 : n ≤ 21) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : DoublyStochastic X) (hsph : frobNormSq (X - uniformMat n) = (outerRadius n) ^ 2) :
    -(∑ k ∈ Finset.Icc 7 n, Hterm k (X - uniformMat n)) ≤ (t7Table n : ℝ) / 10000000 := by
  set rp := radPair n
  set Rn := rp.1; set Rd := rp.2
  have hRd_pos : 0 < Rd := by dsimp [Rd, rp]; interval_cases n <;> decide
  set R := outerRadius n
  have hR_pos : 0 < R := outerRadius_pos hn4
  have hR_eq : R = (Rn : ℝ) / (Rd : ℝ) := by
    dsimp [R, Rn, Rd, rp]
    unfold outerRadius; rw [if_pos hn21]
    interval_cases n <;> norm_num [outerRadiusQ, radPair]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let Z : Matrix (Fin n) (Fin n) ℝ := R⁻¹ • (X - uniformMat n)
  have hRZ_eq : R • Z = X - uniformMat n := by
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
  have htail_k : ∀ k ∈ Finset.Icc 7 n, |Hterm k (R • Z)| ≤ (tailNumSmall n Rn Rd k : ℝ) / 10000000 := by
    intro k hk
    have hk7 : 7 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    let uQ : QPair := (QPair.norm (Rn : ℤ) Rd).pow (2 * k)
    let eSqQ : QPair := EnkSqQ n k
    let mSqQ : QPair := (QPair.ofNat (n ^ k)).qmin (((AcoeffQ n k).mul (QPair.ofNat (SseqFast k))).pow 2)
    have hu_pos : uQ.Pos := QPair.pow_pos (QPair.norm_pos _ hRd_pos) (2 * k)
    have he_pos : eSqQ.Pos := EnkSqQ_pos (by omega)
    have hm_pos : mSqQ.Pos := QPair.qmin_pos (QPair.ofNat_pos _)
      (QPair.pow_pos (QPair.mul_pos (AcoeffQ_pos hkn) (QPair.ofNat_pos _)) 2)
    have hu_R : uQ.toReal = (R ^ 2) ^ k := by
      dsimp [uQ]; rw [QPair.pow_toReal, QPair.norm_toReal _ hRd_pos]; push_cast
      rw [← hR_eq, pow_mul]
    have he_R : eSqQ.toReal = EnkSq n k := EnkSqQ_eq (by omega) hkn
    have hdiag : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) → (∑ i : Fin n, (x i) ^ 2 = 1) →
        |elemSymm k x| ≤ Real.sqrt eSqQ.toReal := fun x hx1 hx2 => by
      rw [he_R]; exact abs_elemSymm_le_Enk (by omega) (by omega) hkn x hx1 hx2
    have htail := abs_Hterm_le_tail (n := n) (k := k) (by omega) hkn (Real.sqrt_nonneg _) hdiag hZ_zm hZ_norm hR_pos.le
    have hmin_le : min (Real.sqrt ((n : ℝ) ^ k)) (Acoeff n k * (Sseq k : ℝ)) ≤ Real.sqrt mSqQ.toReal := by
      have hsqrt_min : ∀ a b : ℝ, min (Real.sqrt a) (Real.sqrt b) = Real.sqrt (min a b) := fun a b => by
        cases le_total a b with
        | inl h => rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
        | inr h => rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt h)]
      dsimp [mSqQ]
      rw [QPair.qmin_toReal (QPair.ofNat_pos _) (QPair.pow_pos (QPair.mul_pos (AcoeffQ_pos hkn) (QPair.ofNat_pos _)) 2),
          ← hsqrt_min, QPair.ofNat_toReal, QPair.pow_toReal,
          QPair.mul_toReal (AcoeffQ_pos hkn) (QPair.ofNat_pos _), AcoeffQ_eq hkn, QPair.ofNat_toReal, SseqFast_eq]
      refine min_le_min (by push_cast; exact le_rfl) ?_
      rw [Real.sqrt_sq (mul_nonneg (Acoeff_pos (by omega)).le (Nat.cast_nonneg _))]
    have hrad_pos : (tailRadSmall n Rn Rd k).Pos := QPair.mul_pos hu_pos (QPair.mul_pos he_pos hm_pos)
    have hrad_R : (tailRadSmall n Rn Rd k).toReal = (R ^ 2) ^ k * eSqQ.toReal * mSqQ.toReal := by
      change (uQ.mul (eSqQ.mul mSqQ)).toReal = _
      rw [QPair.mul_toReal hu_pos (QPair.mul_pos he_pos hm_pos), QPair.mul_toReal he_pos hm_pos, hu_R]; ring
    have he_nn : 0 ≤ eSqQ.toReal := by rw [he_R]; exact EnkSq_nonneg n k
    have hm_nn : 0 ≤ mSqQ.toReal := by
      dsimp [mSqQ]
      rw [QPair.qmin_toReal (QPair.ofNat_pos _) (QPair.pow_pos (QPair.mul_pos (AcoeffQ_pos hkn) (QPair.ofNat_pos _)) 2),
          QPair.ofNat_toReal, QPair.pow_toReal]
      exact le_min (Nat.cast_nonneg _) (sq_nonneg _)
    have hprod_eq : R ^ k * Real.sqrt eSqQ.toReal * Real.sqrt mSqQ.toReal = Real.sqrt (tailRadSmall n Rn Rd k).toReal := by
      have hRk : R ^ k = Real.sqrt ((R ^ 2) ^ k) := by
        rw [← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_sq (pow_nonneg hR_pos.le k)]
      rw [hrad_R, hRk, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    calc |Hterm k (R • Z)|
        ≤ R ^ k * Real.sqrt eSqQ.toReal * min (Real.sqrt ((n : ℝ) ^ k)) (Acoeff n k * (Sseq k : ℝ)) := htail
      _ ≤ R ^ k * Real.sqrt eSqQ.toReal * Real.sqrt mSqQ.toReal :=
          mul_le_mul_of_nonneg_left hmin_le (by positivity)
      _ = Real.sqrt (tailRadSmall n Rn Rd k).toReal := hprod_eq
      _ ≤ (tailNumSmall n Rn Rd k : ℝ) / 10000000 :=
          upperSqrtNum_spec hrad_pos (by rw [hrad_R]; positivity) (by norm_num)
  have h1 : -(∑ k ∈ Finset.Icc 7 n, Hterm k (R • Z)) ≤ ∑ k ∈ Finset.Icc 7 n, |Hterm k (R • Z)| := by
    have := (abs_le.mp (Finset.abs_sum_le_sum_abs (fun k => Hterm k (R • Z)) (Finset.Icc 7 n))).1
    linarith
  have h2 : ∑ k ∈ Finset.Icc 7 n, |Hterm k (R • Z)| ≤ ∑ k ∈ Finset.Icc 7 n, (tailNumSmall n Rn Rd k : ℝ) / 10000000 :=
    Finset.sum_le_sum htail_k
  set t7Sum : ℕ := (List.range (n - 6)).foldl (fun acc j => acc + tailNumSmall n Rn Rd (j + 7)) 0
  have h3 : ∑ k ∈ Finset.Icc 7 n, (tailNumSmall n Rn Rd k : ℝ) / 10000000 = (t7Sum : ℝ) / 10000000 := by
    dsimp [t7Sum]
    rw [foldl_nat_add_range 7 (n - 6) (tailNumSmall n Rn Rd), ← Finset.sum_div, Nat.cast_sum]
    have hIcc : Finset.Icc 7 n = Finset.Ico 7 (7 + (n - 6)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
  have h4 : t7Sum ≤ t7Table n := by
    have hall := List.all_eq_true.mp t7_sum_le_table_all (n - 4) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hn4, decide_eq_true_eq] at hall
    exact hall
  have h4R : (t7Sum : ℝ) / 10000000 ≤ (t7Table n : ℝ) / 10000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast h4) (by norm_num)
  rw [← hRZ_eq]; linarith

end BrualdiH2H2

theorem OMA.solution : OMA.R_minc_brualdi_cohesiveness_almost_all_ones_matrix_R1_H2_R1.H2 := by
  intro n hn4 hn21 X hnn hrow hcol hsph
  have hX : BrualdiH2H2.DoublyStochastic X := ⟨hnn, hrow, hcol⟩
  have hR_eq : BrualdiH2H2.outerRadius n = (if n ≤ 11 then (((if n = 4 then 543 else if n = 5 then 510 else if n = 6 then 480 else if n = 7 then 450 else if n = 8 then 430 else if n = 9 then 410 else if n = 10 then 400 else 390 : ℕ) : ℝ) / 1000) else ((Nat.sqrt (116640000 / (n - 1)) : ℕ) : ℝ) / 10000) := by
    unfold BrualdiH2H2.outerRadius; rw [if_pos hn21]
    interval_cases n <;> norm_num [BrualdiH2H2.outerRadiusQ]
  have hRsq : BrualdiH2H2.frobNormSq (X - BrualdiH2H2.uniformMat n) = (BrualdiH2H2.outerRadius n) ^ 2 := by
    rw [hR_eq]; exact hsph
  exact BrualdiH2H2.outer_4_21_tail hn4 hn21 hX hRsq
