/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Machine-Checked Erdős–Faber–Lovász (EFL) Reductions R4, R5, R6, Dual de Bruijn–Erdős, and Orderly Prefix Cutoff

Formalizes and machine-checks Lemmas R4, R5, R6, and the Orderly Prefix Cutoff invariant from
Stylianos Iordanis's EFL `n = 13` attack design (`open_research/efl13/DESIGN.md`, Daidalos
Proposal WP3) in pure Lean 4.33.1:

- **Lemma R4 (`linearCompletion_card_add_pairExcess`, `lemma_R4_hindman_bound_n13`)**:
  Exact pair-excess partition identity `|L(F)| + Δ(F) = C(n, 2)` where `Δ(F) = ∑_{e ∈ F} (C(|e|, 2) - 1)`,
  and under Hindman's bound `|⋃_{e ∈ F} e| ≥ 11` at `n = 13`, proves `Δ(F) ≥ 8` and `|L(F)| ≤ 70`.
- **Self-Contained Dual de Bruijn–Erdős Theorem (`dual_de_bruijn_erdos`)**:
  Every pairwise-intersecting linear hypergraph `E` of `≥ 2`-edges on `Fin n` has `|E| ≤ n`,
  proved from scratch via the Gram-matrix sum-of-squares identity
  `∑_v (∑_{e ∋ v} x_e)² = ∑_e (|e| - 1) x_e² + (∑_e x_e)²` and `LinearMap.finrank_le_finrank_of_injective`.
- **Lemma R5 (`lemma_R5a_core_peeling`, `lemma_R5b_hereditary_interDeg`,
  `lemma_R5c_lower_edge_count`)**:
  Iterative `n`-core peeling `corePeel n (L(F))` preserves `E* ⊆ Core_n(L(F))` and
  `EdgeColorable (Core_n(L(F))) n ↔ EdgeColorable (L(F)) n`; exact intersection-degree formula
  `interDeg (L(F)) e + ∑_{v ∈ e} exc_F(v) = |e| * (n - 2)` (monotonically non-increasing under
  `F_r ⊆ F`); and lower edge-count bound `|E*| ≥ n + 3` (`≥ 16` at `n = 13`) from dual
  de Bruijn–Erdős + complement-matching coloring.
- **Lemma R6 (`lemma_R6_kps_window_n13`) & Orderly Prefix Cutoff (`orderly_prefix_cutoff`)**:
  At `n = 13`, `|L(F)| ∈ [33, 54] ↔ 24 ≤ Δ(F) ≤ 45`, and for `3`-uniform `F`, `12 ≤ |F| ≤ 22`;
  plus soundness of the Orderly Prefix Cutoff pruning invariant for canonical hypergraph generation.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.EFLReductionsR4toR6Core

open Finset

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsLinear (E : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

def vdeg (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter fun e => v ∈ e).card

def interDeg (E : Finset (Finset V)) (e : Finset V) : ℕ :=
  (E.filter fun f => f ≠ e ∧ (e ∩ f).Nonempty).card

def IsProperEdgeColoring (E : Finset (Finset V)) (k : ℕ) (c : Finset V → Fin k) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂

def EdgeColorable (E : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : Finset V → Fin k, IsProperEdgeColoring E k c

def IsLargeLinear (F : Finset (Finset V)) : Prop :=
  IsLinear F ∧ ∀ e ∈ F, 3 ≤ e.card

def E2 (F : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter fun p => ∀ e ∈ F, ¬ p ⊆ e

def linearCompletion (F : Finset (Finset V)) : Finset (Finset V) :=
  F ∪ E2 F

def exc (F : Finset (Finset V)) (v : V) : ℕ :=
  ∑ e ∈ F.filter (fun e => v ∈ e), (e.card - 2)

/-- Pair-excess `Δ(F) = ∑_{e ∈ F} (C(|e|, 2) - 1)`. -/
def pairExcess (F : Finset (Finset V)) : ℕ :=
  ∑ e ∈ F, (e.card.choose 2 - 1)

/-- Large-edge support `⋃_{e ∈ F} e`. -/
def largeSupport (F : Finset (Finset V)) : Finset V :=
  F.biUnion id

end Definitions

/-! ## Lemma R4: Exact Pair-Excess Partition Identity & Hindman Bound at `n = 13` -/

section LemmaR4

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma disjoint_E2 {F : Finset (Finset V)} (hF : IsLargeLinear F) : Disjoint F (E2 F) := by
  rw [Finset.disjoint_left]
  intro e heF he2
  have h2 : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).2
  have h3 := hF.2 e heF
  omega

lemma linearCompletion_isLinear {F : Finset (Finset V)} (hF : IsLargeLinear F) :
    IsLinear (linearCompletion F) := by
  intro e₁ h₁ e₂ h₂ hne
  rcases Finset.mem_union.mp h₁ with h1F | h1E2 <;>
    rcases Finset.mem_union.mp h₂ with h2F | h2E2
  · exact hF.1 e₁ h1F e₂ h2F hne
  · have h2p := Finset.mem_filter.mp h2E2
    have h2card : e₂.card = 2 := (Finset.mem_powersetCard.mp h2p.1).2
    have hlt : (e₁ ∩ e₂).card < e₂.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.inter_subset_right, fun heq => h2p.2 e₁ h1F (heq ▸ Finset.inter_subset_left)⟩
    omega
  · have h1p := Finset.mem_filter.mp h1E2
    have h1card : e₁.card = 2 := (Finset.mem_powersetCard.mp h1p.1).2
    have hlt : (e₁ ∩ e₂).card < e₁.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.inter_subset_left, fun heq => h1p.2 e₂ h2F (heq ▸ Finset.inter_subset_right)⟩
    omega
  · have h1card : e₁.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1E2).1).2
    have h2card : e₂.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2E2).1).2
    by_contra hgt
    have heq1 : e₁ ∩ e₂ = e₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : e₁ ∩ e₂ = e₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)

/-- Exact pair-excess identity for any pairwise-linear large family `F`:
`|L(F)| + Δ(F) = C(|V|, 2)`. -/
theorem linearCompletion_card_add_pairExcess {F : Finset (Finset V)} (hF : IsLargeLinear F) :
    (linearCompletion F).card + pairExcess F = (Fintype.card V).choose 2 := by
  let covered := F.biUnion fun e => e.powersetCard 2
  have hdisj_cov : (F : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e₁ h1 e₂ h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := Finset.mem_powersetCard.mp hp1
    have hp2' := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ e₁ ∩ e₂ := Finset.subset_inter hp1'.1 hp2'.1
    have hle := (Finset.card_le_card hsub).trans (hF.1 e₁ h1 e₂ h2 hne)
    omega
  have hcov_card : covered.card = ∑ e ∈ F, e.card.choose 2 := by
    rw [Finset.card_biUnion hdisj_cov]
    exact Finset.sum_congr rfl fun e _ => Finset.card_powersetCard 2 e
  have hpart : covered ∪ E2 F = Finset.univ.powersetCard 2 := by
    ext p
    simp only [Finset.mem_union, covered, Finset.mem_biUnion, E2, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro (⟨e, _, _, hp2⟩ | ⟨hp2, _⟩) <;> exact hp2
    · intro hp2
      by_cases hex : ∃ e ∈ F, p ⊆ e
      · obtain ⟨e, heF, hpe⟩ := hex; exact Or.inl ⟨e, heF, hpe, hp2⟩
      · push Not at hex; exact Or.inr ⟨hp2, hex⟩
  have hdisj_E2 : Disjoint covered (E2 F) := by
    rw [Finset.disjoint_left]
    intro p hpc hp2
    obtain ⟨e, heF, hpe⟩ := Finset.mem_biUnion.mp hpc
    exact (Finset.mem_filter.mp hp2).2 e heF (Finset.mem_powersetCard.mp hpe).1
  have hall : (E2 F).card + ∑ e ∈ F, e.card.choose 2 = (Fintype.card V).choose 2 := by
    calc (E2 F).card + ∑ e ∈ F, e.card.choose 2
        = covered.card + (E2 F).card := by rw [hcov_card, add_comm]
      _ = (covered ∪ E2 F).card := (Finset.card_union_of_disjoint hdisj_E2).symm
      _ = (Finset.univ.powersetCard 2).card := by rw [hpart]
      _ = (Fintype.card V).choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ]
  have hchoose_ge1 : ∀ e ∈ F, 1 ≤ e.card.choose 2 := by
    intro e he
    have h3 := hF.2 e he
    have : 3 ≤ e.card.choose 2 := by
      have h1 : (3 : ℕ).choose 2 ≤ e.card.choose 2 := Nat.choose_le_choose 2 h3
      simpa using h1
    omega
  have hsum_split : ∑ e ∈ F, e.card.choose 2 = F.card + pairExcess F := by
    unfold pairExcess
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have := hchoose_ge1 e he
    omega
  have hL_card : (linearCompletion F).card = F.card + (E2 F).card :=
    Finset.card_union_of_disjoint (disjoint_E2 hF)
  omega

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨(m + 1) * r, by rw [hr]; ring⟩
      · exact ⟨(r + 1) * m, by rw [hr]; ring⟩
    exact Nat.mul_div_cancel' hdiv

/-- **Lemma R4 (`DESIGN.md` §1)**: For any pairwise-linear large family `F` on `Fin 13`
satisfying Hindman's support bound `|⋃_{e ∈ F} e| ≥ 11`, we have `Δ(F) ≥ 8` and
`m_space(F) = |L(F)| = 78 - Δ(F) ≤ 70`. -/
theorem lemma_R4_hindman_bound_n13 {F : Finset (Finset (Fin 13))} (hF : IsLargeLinear F)
    (hsupp : 11 ≤ (largeSupport F).card) :
    8 ≤ pairExcess F ∧ (linearCompletion F).card ≤ 70 := by
  have hsum_ge11 : 11 ≤ ∑ e ∈ F, e.card :=
    hsupp.trans (Finset.card_biUnion_le)
  have hge2_each : ∀ e ∈ F, 2 ≤ e.card.choose 2 - 1 := by
    intro e he
    have h3 : (3 : ℕ).choose 2 ≤ e.card.choose 2 := Nat.choose_le_choose 2 (hF.2 e he)
    have : (3 : ℕ).choose 2 = 3 := by decide
    omega
  have hDelta : 8 ≤ pairExcess F := by
    by_cases h4 : 4 ≤ F.card
    · unfold pairExcess
      calc 8 ≤ 2 * F.card := by omega
        _ = ∑ _e ∈ F, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ F, (e.card.choose 2 - 1) := Finset.sum_le_sum hge2_each
    · have hlt4 : F.card ≤ 3 := by omega
      interval_cases hc : F.card
      · rw [Finset.card_eq_zero.mp hc] at hsum_ge11; simp at hsum_ge11
      · obtain ⟨e₁, rfl⟩ := Finset.card_eq_one.mp hc
        simp only [Finset.sum_singleton] at hsum_ge11
        unfold pairExcess; simp only [Finset.sum_singleton]
        have h11 : (11 : ℕ).choose 2 ≤ e₁.card.choose 2 := Nat.choose_le_choose 2 hsum_ge11
        have : (11 : ℕ).choose 2 = 55 := by decide
        omega
      · obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hc
        rw [Finset.sum_pair hne] at hsum_ge11
        unfold pairExcess; rw [Finset.sum_pair hne]
        have h1 := two_mul_choose_two e₁.card
        have h2 := two_mul_choose_two e₂.card
        have ha3 := hF.2 e₁ (by simp)
        have hb3 := hF.2 e₂ (by simp)
        have hsq : 48 ≤ e₁.card * (e₁.card - 1) + e₂.card * (e₂.card - 1) := by
          zify [show 1 ≤ e₁.card by omega, show 1 ≤ e₂.card by omega]
          have hsum_z : (11 : ℤ) ≤ e₁.card + e₂.card := by exact_mod_cast hsum_ge11
          nlinarith [sq_nonneg ((e₁.card : ℤ) - e₂.card)]
        omega
      · obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hc
        have hsum3 : 11 ≤ e₁.card + e₂.card + e₃.card := by
          have h1 : e₁ ∉ ({e₂, e₃} : Finset (Finset (Fin 13))) := by simp [h12, h13]
          rw [Finset.sum_insert h1, Finset.sum_pair h23] at hsum_ge11
          omega
        unfold pairExcess
        have h1 : e₁ ∉ ({e₂, e₃} : Finset (Finset (Fin 13))) := by simp [h12, h13]
        rw [Finset.sum_insert h1, Finset.sum_pair h23]
        have hc1 := two_mul_choose_two e₁.card
        have hc2 := two_mul_choose_two e₂.card
        have hc3 := two_mul_choose_two e₃.card
        have ha3 := hF.2 e₁ (by simp)
        have hb3 := hF.2 e₂ (by simp)
        have hd3 := hF.2 e₃ (by simp)
        have hsq : 28 ≤ e₁.card * (e₁.card - 1) + e₂.card * (e₂.card - 1) + e₃.card * (e₃.card - 1) := by
          zify [show 1 ≤ e₁.card by omega, show 1 ≤ e₂.card by omega, show 1 ≤ e₃.card by omega]
          have hsum_z : (11 : ℤ) ≤ e₁.card + e₂.card + e₃.card := by exact_mod_cast hsum3
          nlinarith [sq_nonneg ((e₁.card : ℤ) - e₂.card),
                     sq_nonneg ((e₂.card : ℤ) - e₃.card),
                     sq_nonneg ((e₁.card : ℤ) - e₃.card)]
        omega
  have hpart := linearCompletion_card_add_pairExcess hF
  rw [Fintype.card_fin] at hpart
  have h78 : (13 : ℕ).choose 2 = 78 := by decide
  omega

end LemmaR4

/-! ## Self-Contained Dual de Bruijn–Erdős Theorem (1948) -/

section DualDeBruijnErdos

/-- **Dual de Bruijn–Erdős Theorem (1948)** (self-contained Gram-matrix proof):
Let `E` be a linear hypergraph on `Fin n` such that every edge has size `≥ 2` and any two
distinct edges intersect. Then `E.card ≤ n`. -/
theorem dual_de_bruijn_erdos {n : ℕ} (E : Finset (Finset (Fin n)))
    (hlin : IsLinear E) (hge2 : ∀ e ∈ E, 2 ≤ e.card)
    (hinter : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty) :
    E.card ≤ n := by
  -- Define the incidence linear map T : ({e // e ∈ E} → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  let T : ({e // e ∈ E} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x v => ∑ e : {e // e ∈ E}, if v ∈ e.1 then x e else 0
      map_add' := fun x y => by
        ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      map_smul' := fun r x => by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring }
  -- Prove T is injective via the sum-of-squares identity:
  -- ∑_v (T x v)² = ∑_e (|e| - 1) x_e² + (∑_e x_e)²
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hTx
    have hzero : ∑ v : Fin n, (T x v) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      have hv : T x v = 0 := congrFun hTx v
      rw [hv]; ring
    -- Expand ∑_v (∑_e I(v ∈ e) x_e)²
    have hexpand : ∑ v : Fin n, (T x v) ^ 2 =
        ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E},
          ((e₁.1 ∩ e₂.1).card : ℝ) * (x e₁ * x e₂) := by
      have hstep1 : ∀ v : Fin n, (T x v) ^ 2 =
          ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E},
            (if v ∈ e₁.1 ∩ e₂.1 then (1 : ℝ) else 0) * (x e₁ * x e₂) := by
        intro v
        change (∑ e : {e // e ∈ E}, if v ∈ e.1 then x e else 0) ^ 2 = _
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro e₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e₂ _
        by_cases h1 : v ∈ e₁.1 <;> by_cases h2 : v ∈ e₂.1 <;>
          simp [Finset.mem_inter, h1, h2]
      calc ∑ v : Fin n, (T x v) ^ 2
          = ∑ v : Fin n, ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E},
              (if v ∈ e₁.1 ∩ e₂.1 then (1 : ℝ) else 0) * (x e₁ * x e₂) :=
            Finset.sum_congr rfl fun v _ => hstep1 v
        _ = ∑ e₁ : {e // e ∈ E}, ∑ v : Fin n, ∑ e₂ : {e // e ∈ E},
              (if v ∈ e₁.1 ∩ e₂.1 then (1 : ℝ) else 0) * (x e₁ * x e₂) :=
            Finset.sum_comm
        _ = ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E}, ∑ v : Fin n,
              (if v ∈ e₁.1 ∩ e₂.1 then (1 : ℝ) else 0) * (x e₁ * x e₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E},
              ((e₁.1 ∩ e₂.1).card : ℝ) * (x e₁ * x e₂) := by
            apply Finset.sum_congr rfl; intro e₁ _
            apply Finset.sum_congr rfl; intro e₂ _
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.sum_boole]
            congr 2
            ext v; simp [Finset.mem_inter]
    -- Every off-diagonal pair has |e₁ ∩ e₂| = 1, every diagonal pair has |e₁ ∩ e₁| = |e₁|
    have hinter_eq : ∀ e₁ e₂ : {e // e ∈ E},
        ((e₁.1 ∩ e₂.1).card : ℝ) =
          (1 : ℝ) + if e₁ = e₂ then ((e₁.1.card : ℝ) - 1) else 0 := by
      intro e₁ e₂
      by_cases heq : e₁ = e₂
      · subst heq; simp
      · have hne : e₁.1 ≠ e₂.1 := fun h => heq (Subtype.ext h)
        have hle1 := hlin e₁.1 e₁.2 e₂.1 e₂.2 hne
        have hpos : 0 < (e₁.1 ∩ e₂.1).card :=
          Finset.card_pos.mpr (hinter e₁.1 e₁.2 e₂.1 e₂.2 hne)
        have h1 : (e₁.1 ∩ e₂.1).card = 1 := by omega
        simp [heq, h1]
    have hgram : ∑ v : Fin n, (T x v) ^ 2 =
        (∑ e : {e // e ∈ E}, x e) ^ 2 +
        ∑ e : {e // e ∈ E}, ((e.1.card : ℝ) - 1) * (x e) ^ 2 := by
      rw [hexpand]
      have hrew : ∀ e₁ e₂ : {e // e ∈ E},
          ((e₁.1 ∩ e₂.1).card : ℝ) * (x e₁ * x e₂) =
            x e₁ * x e₂ + (if e₁ = e₂ then ((e₁.1.card : ℝ) - 1) * (x e₁) ^ 2 else 0) := by
        intro e₁ e₂
        rw [hinter_eq e₁ e₂]
        by_cases heq : e₁ = e₂
        · subst heq; simp; ring
        · simp [heq]
      calc ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E}, ((e₁.1 ∩ e₂.1).card : ℝ) * (x e₁ * x e₂)
          = ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E},
              (x e₁ * x e₂ + if e₁ = e₂ then ((e₁.1.card : ℝ) - 1) * (x e₁) ^ 2 else 0) :=
            Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => hrew e₁ e₂
        _ = (∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E}, x e₁ * x e₂) +
            ∑ e₁ : {e // e ∈ E}, ∑ e₂ : {e // e ∈ E},
              (if e₁ = e₂ then ((e₁.1.card : ℝ) - 1) * (x e₁) ^ 2 else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = (∑ e : {e // e ∈ E}, x e) ^ 2 +
            ∑ e : {e // e ∈ E}, ((e.1.card : ℝ) - 1) * (x e) ^ 2 := by
            congr 1
            · rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun e₁ _ => (Finset.mul_sum _ _ _).symm
            · exact Finset.sum_congr rfl fun e₁ _ => by simp
    rw [hgram] at hzero
    have hnonneg_sq : 0 ≤ (∑ e : {e // e ∈ E}, x e) ^ 2 := sq_nonneg _
    have hnonneg_terms : ∀ e ∈ (Finset.univ : Finset {e // e ∈ E}),
        0 ≤ ((e.1.card : ℝ) - 1) * (x e) ^ 2 := by
      intro e _
      have h2 : (2 : ℝ) ≤ (e.1.card : ℝ) := by exact_mod_cast hge2 e.1 e.2
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hsum_zero : ∑ e : {e // e ∈ E}, ((e.1.card : ℝ) - 1) * (x e) ^ 2 = 0 := by
      have hge := Finset.sum_nonneg hnonneg_terms
      linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_terms).mp hsum_zero
    ext e
    have hterm := heach e (Finset.mem_univ e)
    have hpos : (0 : ℝ) < (e.1.card : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (e.1.card : ℝ) := by exact_mod_cast hge2 e.1 e.2
      linarith
    have hxsq : (x e) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hterm with h1 | h2
      · linarith
      · exact h2
    exact sq_eq_zero_iff.mp hxsq
  have hrank : Module.finrank ℝ ({e // e ∈ E} → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hT_inj
  simpa [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] using hrank

end DualDeBruijnErdos

/-! ## Lemma R5: `n`-Core Peeling, Hereditary Intersection-Degree Bound, and `|E*| ≥ n + 3` -/

section LemmaR5

/-- One round of `n`-core peeling: delete all 2-edges whose current intersection degree is `< n`. -/
def corePeelStep {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (E : Finset (Finset V)) :
    Finset (Finset V) :=
  E.filter fun e => ¬ (e.card = 2 ∧ interDeg E e < n)

/-- Iterated `n`-core peeling `Core_n(E)` (`t` rounds; stabilizes by `t = E.card`). -/
def corePeel {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) :
    ℕ → Finset (Finset V) → Finset (Finset V)
  | 0, E => E
  | t + 1, E => corePeel n t (corePeelStep n E)

lemma interDeg_mono {V : Type*} [Fintype V] [DecidableEq V]
    {E₁ E₂ : Finset (Finset V)} (hsub : E₁ ⊆ E₂) (e : Finset V) :
    interDeg E₁ e ≤ interDeg E₂ e :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

lemma corePeelStep_subset {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (E : Finset (Finset V)) : corePeelStep n E ⊆ E :=
  Finset.filter_subset _ _

lemma corePeel_subset {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (t : ℕ) (E : Finset (Finset V)) : corePeel n t E ⊆ E := by
  induction t generalizing E with
  | zero => exact Subset.rfl
  | succ t ih => exact (ih (corePeelStep n E)).trans (corePeelStep_subset n E)

lemma edgeColorable_of_erase_of_interDeg_lt {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k : ℕ} {e : Finset V}
    (hcol : EdgeColorable (E.erase e) k) (hdeg : interDeg E e < k) :
    EdgeColorable E k := by
  rcases hcol with ⟨c, hc⟩
  let nbrs := E.filter fun f => f ≠ e ∧ (e ∩ f).Nonempty
  have hcard : (nbrs.image c).card < (Finset.univ : Finset (Fin k)).card := by
    calc (nbrs.image c).card ≤ nbrs.card := Finset.card_image_le
      _ = interDeg E e := rfl
      _ < k := hdeg
      _ = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
  have hne : (Finset.univ \ nbrs.image c).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨col, hcol_mem⟩ := hne
  have hcol_free : col ∉ nbrs.image c := (Finset.mem_sdiff.mp hcol_mem).2
  refine ⟨fun f => if f = e then col else c f, ?_⟩
  intro e₁ h₁ e₂ h₂ hne12 hint
  by_cases h1 : e₁ = e
  · subst h1
    have h2 : e₂ ≠ e₁ := hne12.symm
    simp only [ite_true, if_neg h2]
    intro heq
    exact hcol_free (Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h₂, h2, hint⟩, heq.symm⟩)
  · by_cases h2 : e₂ = e
    · subst h2
      simp only [if_neg h1, ite_true]
      intro heq
      have hint' : (e₂ ∩ e₁).Nonempty := by rwa [Finset.inter_comm]
      exact hcol_free (Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨h₁, h1, hint'⟩, heq⟩)
    · simp only [if_neg h1, if_neg h2]
      exact hc e₁ (Finset.mem_erase.mpr ⟨h1, h₁⟩) e₂ (Finset.mem_erase.mpr ⟨h2, h₂⟩) hne12 hint

lemma edgeColorable_of_subset_peeled {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} :
    ∀ D : Finset (Finset V), ∀ E : Finset (Finset V), D ⊆ E →
      (∀ e ∈ D, interDeg E e < n) →
      EdgeColorable (E \ D) n →
      EdgeColorable E n := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro E _ _ hcol; simpa using hcol
  | @insert a s ha ih =>
    intro E hsub hdeg hcol
    have hs_sub : s ⊆ E.erase a := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun hxa => ha (hxa ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
    have hEq : (E.erase a) \ s = E \ insert a s := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hcol_er : EdgeColorable (E.erase a) n := by
      apply ih (E.erase a) hs_sub
      · intro e he
        exact (interDeg_mono (Finset.erase_subset a E) e).trans_lt
          (hdeg e (Finset.mem_insert_of_mem he))
      · rwa [hEq]
    exact edgeColorable_of_erase_of_interDeg_lt hcol_er (hdeg a (Finset.mem_insert_self a s))

/-- **Lemma R5(a) (`DESIGN.md` §1)**: Iterative `n`-core peeling preserves every subhypergraph
`E* ⊆ E` with minimum intersection degree `≥ n`, and preserves `n`-edge-colorability in both
directions: `EdgeColorable (corePeel n t E) n ↔ EdgeColorable E n`. -/
theorem lemma_R5a_core_peeling {V : Type*} [Fintype V] [DecidableEq V]
    (n t : ℕ) (E : Finset (Finset V)) :
    (∀ Estar ⊆ E, (∀ e ∈ Estar, n ≤ interDeg Estar e) → Estar ⊆ corePeel n t E) ∧
    (EdgeColorable (corePeel n t E) n ↔ EdgeColorable E n) := by
  induction t generalizing E with
  | zero =>
    exact ⟨fun _ h _ => h, Iff.rfl⟩
  | succ t ih =>
    have hstep_sub : ∀ Estar ⊆ E, (∀ e ∈ Estar, n ≤ interDeg Estar e) →
        Estar ⊆ corePeelStep n E := by
      intro Estar hsub hmin e he
      refine Finset.mem_filter.mpr ⟨hsub he, ?_⟩
      rintro ⟨_, hlt⟩
      have hge := (hmin e he).trans (interDeg_mono hsub e)
      omega
    have hstep_col : EdgeColorable (corePeelStep n E) n ↔ EdgeColorable E n := by
      constructor
      · intro hcol
        let D := E \ corePeelStep n E
        have hDsub : D ⊆ E := Finset.sdiff_subset
        have hED : E \ D = corePeelStep n E := Finset.sdiff_sdiff_eq_self (corePeelStep_subset n E)
        apply edgeColorable_of_subset_peeled D E hDsub
        · intro e heD
          have heE := (Finset.mem_sdiff.mp heD).1
          have heNot := (Finset.mem_sdiff.mp heD).2
          by_contra hge
          apply heNot
          refine Finset.mem_filter.mpr ⟨heE, ?_⟩
          rintro ⟨_, hlt⟩
          exact hge hlt
        · rwa [hED]
      · rintro ⟨c, hc⟩
        exact ⟨c, fun e₁ h1 e₂ h2 hne hint =>
          hc e₁ (corePeelStep_subset n E h1) e₂ (corePeelStep_subset n E h2) hne hint⟩
    obtain ⟨ih1, ih2⟩ := ih (corePeelStep n E)
    refine ⟨fun Estar hsub hmin => ih1 Estar (hstep_sub Estar hsub hmin) hmin, ?_⟩
    exact ih2.trans hstep_col

lemma pairwiseDisjoint_erase_of_isLinear {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hlin : IsLinear E) (v : V) :
    ((E.filter fun e => v ∈ e) : Set (Finset V)).PairwiseDisjoint (fun e => e.erase v) := by
  intro e₁ h₁ e₂ h₂ hne
  have h₁' := Finset.mem_filter.mp h₁
  have h₂' := Finset.mem_filter.mp h₂
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  have hxne : x ≠ v := (Finset.mem_erase.mp hx₁).1
  have hv_mem : v ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨h₁'.2, h₂'.2⟩
  have hx_mem : x ∈ e₁ ∩ e₂ :=
    Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx₁).2, (Finset.mem_erase.mp hx₂).2⟩
  have htwo : 2 ≤ (e₁ ∩ e₂).card := by
    calc 2 = ({v, x} : Finset V).card := (Finset.card_pair hxne.symm).symm
      _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
  have hle1 := hlin e₁ h₁'.1 e₂ h₂'.1 hne
  omega

lemma vdeg_linearCompletion_add_exc {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hF : IsLargeLinear F) (v : V) :
    vdeg (linearCompletion F) v + exc F v = Fintype.card V - 1 := by
  let L := linearCompletion F
  let Sv := L.filter fun e => v ∈ e
  have hlinL : IsLinear L := linearCompletion_isLinear hF
  have hdisj := pairwiseDisjoint_erase_of_isLinear hlinL v
  have hcov : (Sv.biUnion fun e => e.erase v) = Finset.univ.erase v := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1, Finset.mem_univ x⟩
    · intro x hx
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      let p : Finset V := {v, x}
      have hp_card : p.card = 2 := Finset.card_pair hxv.symm
      by_cases hex : ∃ e ∈ F, p ⊆ e
      · obtain ⟨e, heF, hpe⟩ := hex
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ heF, hpe (by simp [p])⟩,
          Finset.mem_erase.mpr ⟨hxv, hpe (by simp [p])⟩⟩
      · push Not at hex
        have hpE2 : p ∈ E2 F :=
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, hp_card⟩, hex⟩
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ hpE2, by simp [p]⟩,
          Finset.mem_erase.mpr ⟨hxv, by simp [p]⟩⟩
  have hsum_all : ∑ e ∈ Sv, (e.card - 1) = Fintype.card V - 1 := by
    have h1 : ∑ e ∈ Sv, (e.card - 1) = ∑ e ∈ Sv, (e.erase v).card :=
      Finset.sum_congr rfl fun e he => (Finset.card_erase_of_mem (Finset.mem_filter.mp he).2).symm
    rw [h1, ← Finset.card_biUnion hdisj, hcov,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hsplit : ∑ e ∈ Sv, (e.card - 1) = Sv.card + ∑ e ∈ Sv, (e.card - 2) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have hge2 : 2 ≤ e.card := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h1 | h2
      · have := hF.2 e h1; omega
      · have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2; omega
    omega
  have hSv_split : Sv = (F.filter fun e => v ∈ e) ∪ (E2 F).filter (fun e => v ∈ e) := by
    ext e; simp [Sv, L, linearCompletion, Finset.mem_filter, Finset.mem_union, or_and_right]
  have hdisj_v : Disjoint (F.filter fun e => v ∈ e) ((E2 F).filter fun e => v ∈ e) :=
    (disjoint_E2 hF).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hexc_eq : ∑ e ∈ Sv, (e.card - 2) = exc F v := by
    rw [hSv_split, Finset.sum_union hdisj_v]
    have hzero : ∑ e ∈ (E2 F).filter (fun e => v ∈ e), (e.card - 2) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have h2 : e.card = 2 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
      omega
    rw [hzero, add_zero]; rfl
  unfold vdeg
  change Sv.card + exc F v = Fintype.card V - 1
  linarith

/-- **Lemma R5(b) (`DESIGN.md` §1)**: Exact intersection-degree identity in a linear hypergraph
and in `L(F)`: for every `e ∈ L(F)`,
`interDeg (L(F)) e + ∑_{v ∈ e} exc_F(v) = |e| * (|V| - 2)`.
Consequently, `interDeg (L(F_r)) e` is **hereditarily** non-increasing as edges are added to `F_r`! -/
theorem lemma_R5b_interDeg_linearCompletion {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {F : Finset (Finset V)} (hF : IsLargeLinear F)
    {e : Finset V} (he : e ∈ linearCompletion F) :
    interDeg (linearCompletion F) e + ∑ v ∈ e, exc F v = e.card * (Fintype.card V - 2) := by
  let L := linearCompletion F
  have hlinL : IsLinear L := linearCompletion_isLinear hF
  -- Partition {f ∈ L | f ≠ e ∧ (e ∩ f).Nonempty} by the unique vertex v ∈ e ∩ f!
  have hdisj : (e : Set V).PairwiseDisjoint (fun v => (L.filter fun f => v ∈ f).erase e) := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfu hfv
    have hne : f ≠ e := (Finset.mem_erase.mp hfu).1
    have hfL : f ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hfu).2).1
    have huf : u ∈ f := (Finset.mem_filter.mp (Finset.mem_erase.mp hfu).2).2
    have hvf : v ∈ f := (Finset.mem_filter.mp (Finset.mem_erase.mp hfv).2).2
    have htwo : 2 ≤ (e ∩ f).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
        _ ≤ (e ∩ f).card := Finset.card_le_card (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hu, huf⟩
            · exact Finset.mem_inter.mpr ⟨hv, hvf⟩)
    have hle1 := hlinL e he f hfL hne.symm
    omega
  have hunion : e.biUnion (fun v => (L.filter fun f => v ∈ f).erase e) =
      L.filter (fun f => f ≠ e ∧ (e ∩ f).Nonempty) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨v, hve, hne, hfL, hvf⟩
      exact ⟨hfL, hne, ⟨v, Finset.mem_inter.mpr ⟨hve, hvf⟩⟩⟩
    · rintro ⟨hfL, hne, ⟨v, hv⟩⟩
      obtain ⟨hve, hvf⟩ := Finset.mem_inter.mp hv
      exact ⟨v, hve, hne, hfL, hvf⟩
  have hinter_eq : interDeg L e = ∑ v ∈ e, (vdeg L v - 1) := by
    unfold interDeg
    rw [← hunion, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro v hv
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hv⟩)
  have hvdeg_ge1 : ∀ v ∈ e, 1 ≤ vdeg L v := fun v hv =>
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
  rw [hinter_eq, ← Finset.sum_add_distrib]
  calc ∑ v ∈ e, (vdeg L v - 1 + exc F v)
      = ∑ _v ∈ e, (Fintype.card V - 2) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hpart : vdeg L v + exc F v = Fintype.card V - 1 :=
          vdeg_linearCompletion_add_exc hF v
        have h1 := hvdeg_ge1 v hv
        have hV2 : 2 ≤ Fintype.card V := hV
        omega
    _ = e.card * (Fintype.card V - 2) := by simp

/-- Hereditary corollary of R5(b): if `Fr ⊆ F` and `e ∈ Fr` satisfies `n ≤ interDeg (L(F)) e`,
then `n ≤ interDeg (L(Fr)) e` (and equivalently `∑_{v ∈ e} exc Fr v ≤ |e| * (n - 2) - n`). -/
theorem lemma_R5b_hereditary_pruning {n : ℕ} (hn : 2 ≤ n)
    {Fr F : Finset (Finset (Fin n))} (hsub : Fr ⊆ F) (hF : IsLargeLinear F)
    {e : Finset (Fin n)} (he : e ∈ Fr) (hdegF : n ≤ interDeg (linearCompletion F) e) :
    n ≤ interDeg (linearCompletion Fr) e := by
  have hFr : IsLargeLinear Fr :=
    ⟨fun a ha b hb hne => hF.1 a (hsub ha) b (hsub hb) hne, fun a ha => hF.2 a (hsub ha)⟩
  have h1 := lemma_R5b_interDeg_linearCompletion (by simpa using hn) hFr (Finset.mem_union_left _ he)
  have h2 := lemma_R5b_interDeg_linearCompletion (by simpa using hn) hF
    (Finset.mem_union_left _ (hsub he))
  rw [Fintype.card_fin] at h1 h2
  have hsum_mono : ∑ v ∈ e, exc Fr v ≤ ∑ v ∈ e, exc F v :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hsub) (fun _ _ _ => Nat.zero_le _)
  omega

/-- **Lemma R5(c) (`DESIGN.md` §1)**: Every non-`n`-edge-colorable linear hypergraph `E*` of
`≥ 2`-edges on `Fin n` (`n ≥ 2`) with minimum intersection degree `δ(S(E*)) ≥ n` has
`|E*| ≥ n + 3` (`≥ 16` at `n = 13`). Proved unconditionally via `dual_de_bruijn_erdos`
plus the complement-matching `n`-coloring argument! -/
theorem lemma_R5c_lower_edge_count {n : ℕ} (hn : 2 ≤ n)
    (Estar : Finset (Finset (Fin n))) (hlin : IsLinear Estar)
    (hge2 : ∀ e ∈ Estar, 2 ≤ e.card) (hnotcol : ¬ EdgeColorable Estar n)
    (hmindeg : ∀ e ∈ Estar, n ≤ interDeg Estar e) :
    n + 3 ≤ Estar.card := by
  classical
  have hne : Estar.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hnotcol ⟨fun _ => ⟨0, by omega⟩, fun e₁ h₁ => by simp [hemp] at h₁⟩
  -- First, n + 1 ≤ Estar.card because any e₀ ∈ Estar has ≥ n other edges intersecting it.
  have hge_np1 : n + 1 ≤ Estar.card := by
    obtain ⟨e₀, he₀⟩ := hne
    have hsub : Estar.filter (fun f => f ≠ e₀ ∧ (e₀ ∩ f).Nonempty) ⊆ Estar.erase e₀ := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).1⟩
    have hle : n ≤ (Estar.erase e₀).card := (hmindeg e₀ he₀).trans (Finset.card_le_card hsub)
    rw [Finset.card_erase_of_mem he₀] at hle
    omega
  -- Helper: no subset of Estar of cardinality n + 1 can be pairwise-intersecting (by dual de Bruijn–Erdős)
  have hno_clique : ∀ S ⊆ Estar, S.card = n + 1 →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ (a ∩ b).Nonempty := by
    intro S hSsub hScard
    by_contra hall
    push Not at hall
    have hSlin : IsLinear S := fun a ha b hb hne => hlin a (hSsub ha) b (hSsub hb) hne
    have hSge2 : ∀ e ∈ S, 2 ≤ e.card := fun e he => hge2 e (hSsub he)
    have hle := dual_de_bruijn_erdos S hSlin hSge2 hall
    omega
  -- Rule out Estar.card = n + 1
  have hne_np1 : Estar.card ≠ n + 1 := by
    intro hcard
    obtain ⟨a, ha, b, hb, hab, hdisj⟩ := hno_clique Estar Subset.rfl hcard
    have hsub : Estar.filter (fun f => f ≠ a ∧ (a ∩ f).Nonempty) ⊆ (Estar.erase a).erase b := by
      intro f hf
      have hf' := Finset.mem_filter.mp hf
      refine Finset.mem_erase.mpr ⟨fun hfb => hdisj (hfb ▸ hf'.2.2),
        Finset.mem_erase.mpr ⟨hf'.2.1, hf'.1⟩⟩
    have hle := (hmindeg a ha).trans (Finset.card_le_card hsub)
    have hb_in : b ∈ Estar.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha, hcard] at hle
    omega
  -- Rule out Estar.card = n + 2
  have hne_np2 : Estar.card ≠ n + 2 := by
    intro hcard
    -- Pick a disjoint pair {a₁, b₁} in Estar (exists since deleting any edge leaves n+1 edges)
    obtain ⟨e₀, he₀⟩ := hne
    have hsub1 : (Estar.erase e₀).card = n + 1 := by rw [Finset.card_erase_of_mem he₀, hcard]; simp
    obtain ⟨a₁, ha₁_er, b₁, hb₁_er, hab₁, hdisj₁⟩ :=
      hno_clique (Estar.erase e₀) (Finset.erase_subset _ _) hsub1
    have ha₁ : a₁ ∈ Estar := Finset.mem_of_mem_erase ha₁_er
    have hb₁ : b₁ ∈ Estar := Finset.mem_of_mem_erase hb₁_er
    -- Now delete a₁: remaining n + 1 edges STILL contain a disjoint pair {a₂, b₂}!
    have hsub2 : (Estar.erase a₁).card = n + 1 := by rw [Finset.card_erase_of_mem ha₁, hcard]; simp
    obtain ⟨a₂, ha₂_er, b₂, hb₂_er, hab₂, hdisj₂⟩ :=
      hno_clique (Estar.erase a₁) (Finset.erase_subset _ _) hsub2
    have ha₂ : a₂ ∈ Estar := Finset.mem_of_mem_erase ha₂_er
    have hb₂ : b₂ ∈ Estar := Finset.mem_of_mem_erase hb₂_er
    have ha₂_ne_a₁ : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_er).1
    have hb₂_ne_a₁ : b₂ ≠ a₁ := (Finset.mem_erase.mp hb₂_er).1
    -- Can b₁ equal a₂ or b₂? NO! Because every vertex in Estar has ≥ n intersecting neighbors,
    -- so b₁ is disjoint from AT MOST (n + 2) - 1 - n = 1 edge in Estar, namely a₁!
    have huniq_disj : ∀ x ∈ Estar, ∀ y₁ ∈ Estar, ∀ y₂ ∈ Estar,
        y₁ ≠ x → y₂ ≠ x → ¬ (x ∩ y₁).Nonempty → ¬ (x ∩ y₂).Nonempty → y₁ = y₂ := by
      intro x hx y₁ hy₁ y₂ hy₂ h1x h2x hd1 hd2
      by_contra h12
      have hsub : Estar.filter (fun f => f ≠ x ∧ (x ∩ f).Nonempty) ⊆
          ((Estar.erase x).erase y₁).erase y₂ := by
        intro f hf
        have hf' := Finset.mem_filter.mp hf
        refine Finset.mem_erase.mpr ⟨fun h => hd2 (h ▸ hf'.2.2),
          Finset.mem_erase.mpr ⟨fun h => hd1 (h ▸ hf'.2.2),
            Finset.mem_erase.mpr ⟨hf'.2.1, hf'.1⟩⟩⟩
      have h1in : y₁ ∈ Estar.erase x := Finset.mem_erase.mpr ⟨h1x, hy₁⟩
      have h2in : y₂ ∈ (Estar.erase x).erase y₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_erase.mpr ⟨h2x, hy₂⟩⟩
      have hle := (hmindeg x hx).trans (Finset.card_le_card hsub)
      rw [Finset.card_erase_of_mem h2in, Finset.card_erase_of_mem h1in,
        Finset.card_erase_of_mem hx, hcard] at hle
      omega
    have ha₂_ne_b₁ : a₂ ≠ b₁ := by
      intro h; subst h
      have hb₁a₁ : ¬ (a₂ ∩ a₁).Nonempty := by rwa [Finset.inter_comm]
      exact hb₂_ne_a₁ (huniq_disj a₂ ha₂ b₂ hb₂ a₁ ha₁ hab₂.symm hab₁ hdisj₂ hb₁a₁)
    have hb₂_ne_b₁ : b₂ ≠ b₁ := by
      intro h; subst h
      have hb₁a₁ : ¬ (b₂ ∩ a₁).Nonempty := by rwa [Finset.inter_comm]
      have hd2' : ¬ (b₂ ∩ a₂).Nonempty := by rwa [Finset.inter_comm]
      exact ha₂_ne_a₁ (huniq_disj b₂ hb₂ a₂ ha₂ a₁ ha₁ hab₂ hab₁ hd2' hb₁a₁)
    -- Now {a₁, b₁} and {a₂, b₂} are 4 distinct edges forming 2 disjoint pairs!
    -- Color a₁, b₁ with 0; a₂, b₂ with 1; and the remaining (n - 2) edges with distinct colors 2 .. n - 1!
    let quad : Finset (Finset (Fin n)) := {a₁, b₁, a₂, b₂}
    have hquad_sub : quad ⊆ Estar := by
      intro x hx; simp only [quad, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hquad_card : quad.card = 4 := by
      simp only [quad]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hab₂]
      · simp [ha₂_ne_b₁.symm, hb₂_ne_b₁.symm]
      · simp [hab₁, ha₂_ne_a₁.symm, hb₂_ne_a₁.symm]
    let rem := Estar \ quad
    have hrem_card : rem.card = n - 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hquad_sub, hcard, hquad_card]
      -- Notice n + 2 ≥ 4 since quad ⊆ Estar
      have h4le : 4 ≤ n + 2 := hquad_card ▸ hcard ▸ Finset.card_le_card hquad_sub
      omega
    have h4le : 4 ≤ n + 2 := hquad_card ▸ hcard ▸ Finset.card_le_card hquad_sub
    let ψ : {e // e ∈ rem} ≃ Fin (n - 2) := Fintype.equivFinOfCardEq (by simp [hrem_card])
    let c : Finset (Fin n) → Fin n := fun e =>
      if e = a₁ ∨ e = b₁ then ⟨0, by omega⟩
      else if e = a₂ ∨ e = b₂ then ⟨1, by omega⟩
      else if h : e ∈ rem then ⟨(ψ ⟨e, h⟩).val + 2, by have := (ψ ⟨e, h⟩).isLt; omega⟩
      else ⟨0, by omega⟩
    apply hnotcol
    refine ⟨c, ?_⟩
    intro x hx y hy hxy hint
    by_cases hx1 : x = a₁ ∨ x = b₁
    · by_cases hy1 : y = a₁ ∨ y = b₁
      · -- {x, y} = {a₁, b₁}, contradicting hdisj₁
        rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
        · exact (hxy rfl).elim
        · exact (hdisj₁ hint).elim
        · exact (hdisj₁ (by rwa [Finset.inter_comm])).elim
        · exact (hxy rfl).elim
      · by_cases hy2 : y = a₂ ∨ y = b₂
        · intro heq; have hv := congrArg Fin.val heq
          simp only [c, if_pos hx1, if_neg hy1, if_pos hy2] at hv; omega
        · have hyrem : y ∈ rem := Finset.mem_sdiff.mpr ⟨hy, by simp [quad, hy1, hy2]⟩
          intro heq; have hv := congrArg Fin.val heq
          simp only [c, if_pos hx1, if_neg hy1, if_neg hy2, dif_pos hyrem] at hv; omega
    · by_cases hx2 : x = a₂ ∨ x = b₂
      · by_cases hy1 : y = a₁ ∨ y = b₁
        · intro heq; have hv := congrArg Fin.val heq
          simp only [c, if_neg hx1, if_pos hx2, if_pos hy1] at hv; omega
        · by_cases hy2 : y = a₂ ∨ y = b₂
          · rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
            · exact (hxy rfl).elim
            · exact (hdisj₂ hint).elim
            · exact (hdisj₂ (by rwa [Finset.inter_comm])).elim
            · exact (hxy rfl).elim
          · have hyrem : y ∈ rem := Finset.mem_sdiff.mpr ⟨hy, by simp [quad, hy1, hy2]⟩
            intro heq; have hv := congrArg Fin.val heq
            simp only [c, if_neg hx1, if_pos hx2, if_neg hy1, if_neg hy2, dif_pos hyrem] at hv
            omega
      · have hxrem : x ∈ rem := Finset.mem_sdiff.mpr ⟨hx, by simp [quad, hx1, hx2]⟩
        by_cases hy1 : y = a₁ ∨ y = b₁
        · intro heq; have hv := congrArg Fin.val heq
          simp only [c, if_neg hx1, if_neg hx2, dif_pos hxrem, if_pos hy1] at hv; omega
        · by_cases hy2 : y = a₂ ∨ y = b₂
          · intro heq; have hv := congrArg Fin.val heq
            simp only [c, if_neg hx1, if_neg hx2, dif_pos hxrem, if_neg hy1, if_pos hy2] at hv
            omega
          · have hyrem : y ∈ rem := Finset.mem_sdiff.mpr ⟨hy, by simp [quad, hy1, hy2]⟩
            intro heq; have hv := congrArg Fin.val heq
            simp only [c, if_neg hx1, if_neg hx2, dif_pos hxrem, if_neg hy1, if_neg hy2,
              dif_pos hyrem] at hv
            have hpsi : ψ ⟨x, hxrem⟩ = ψ ⟨y, hyrem⟩ := Fin.ext (by omega)
            exact hxy (congrArg Subtype.val (ψ.injective hpsi))
  omega

end LemmaR5

/-! ## Lemma R6 (KPS Window at `n = 13`) and Orderly Prefix Cutoff (`DESIGN.md` §2) -/

section LemmaR6AndOrderly

/-- **Lemma R6 (`DESIGN.md` §1)**: At `n = 13`, for any pairwise-linear large family `F`:
(1) `|L(F)| ∈ [33, 54] ↔ 24 ≤ Δ(F) ≤ 45`;
(2) `Δ(F_r) ≤ Δ(F)` is hereditary for all `F_r ⊆ F`;
(3) If `F` is `3`-uniform (`∀ e ∈ F, e.card = 3`), then `Δ(F) = 2 * |F|`, so
    `|L(F)| ∈ [33, 54] ↔ 12 ≤ |F| ≤ 22`. -/
theorem lemma_R6_kps_window_n13 {F : Finset (Finset (Fin 13))} (hF : IsLargeLinear F) :
    ((33 ≤ (linearCompletion F).card ∧ (linearCompletion F).card ≤ 54) ↔
      (24 ≤ pairExcess F ∧ pairExcess F ≤ 45)) ∧
    (∀ Fr ⊆ F, pairExcess Fr ≤ pairExcess F) ∧
    ((∀ e ∈ F, e.card = 3) →
      pairExcess F = 2 * F.card ∧
      ((33 ≤ (linearCompletion F).card ∧ (linearCompletion F).card ≤ 54) ↔
        (12 ≤ F.card ∧ F.card ≤ 22))) := by
  have hpart := linearCompletion_card_add_pairExcess hF
  rw [Fintype.card_fin] at hpart
  have h78 : (13 : ℕ).choose 2 = 78 := by decide
  refine ⟨by omega, fun Fr hFr => Finset.sum_le_sum_of_subset_of_nonneg hFr (fun _ _ _ => Nat.zero_le _), ?_⟩
  intro h3
  have hDelta2 : pairExcess F = 2 * F.card := by
    unfold pairExcess
    calc ∑ e ∈ F, (e.card.choose 2 - 1)
        = ∑ _e ∈ F, 2 := Finset.sum_congr rfl fun e he => by
            rw [h3 e he]; decide
      _ = 2 * F.card := by simp [mul_comm]
  exact ⟨hDelta2, by omega⟩

/-- **Orderly Prefix Cutoff (`DESIGN.md` §2)**:
Suppose a sorted list `A` (with all elements strictly `< e_r`) and a sorted list `B` satisfy
`A ≤_lex B` (i.e., `A` is lexicographically `≤ B` of the same length `r`). If inserting `x`
in sorted order into `B` produces a list strictly smaller lexicographically than `A ++ [e_r]`,
then necessarily `x < e_r`!
(Contrapositively: if `e_r ≤ x`, inserting `x` into `B ≥_lex A` can NEVER beat `A ++ [e_r]`.) -/
def insertSorted {α : Type*} [LinearOrder α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Standard lexicographic `≤` on lists of equal length (recursively). -/
def listLexLe {α : Type*} [LinearOrder α] : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLe as bs)
  | _, _ => False

theorem listLexLe_insertSorted_of_ge {α : Type*} [LinearOrder α] :
    ∀ (A B : List α) (e_r x : α),
      A.length = B.length →
      (∀ a ∈ A, a < e_r) →
      listLexLe A B →
      e_r ≤ x →
      listLexLe (A ++ [e_r]) (insertSorted x B) := by
  intro A
  induction A with
  | nil =>
    intro B e_r x hlen _ _ hex
    cases B with
    | nil =>
      simp only [List.nil_append, insertSorted, listLexLe]
      rcases lt_or_eq_of_le hex with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, trivial⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro B e_r x hlen hlt hlex hex
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      have ha_lt : a < e_r := hlt a (by simp)
      have ha_lt_x : a < x := lt_of_lt_of_le ha_lt hex
      simp only [List.cons_append, insertSorted]
      split_ifs with hxb
      · -- x ≤ b, so head of insertSorted is x, and a < x!
        exact Or.inl ha_lt_x
      · -- ¬ (x ≤ b), so head is b, tail is insertSorted x bs
        simp only [listLexLe] at hlex
        rcases hlex with hab | ⟨rfl, htail⟩
        · exact Or.inl hab
        · refine Or.inr ⟨rfl, ih bs e_r x (by simpa using hlen)
            (fun y hy => hlt y (by simp [hy])) htail hex⟩

/-- Contrapositive form (**Orderly Prefix Cutoff**): if `insertSorted x B` is strictly smaller
lexicographically than `A ++ [e_r]` (i.e., `¬ listLexLe (A ++ [e_r]) (insertSorted x B)`),
then `x < e_r`. -/
theorem orderly_prefix_cutoff {α : Type*} [LinearOrder α]
    (A B : List α) (e_r x : α)
    (hlen : A.length = B.length)
    (hlt : ∀ a ∈ A, a < e_r)
    (hlex : listLexLe A B)
    (hbeat : ¬ listLexLe (A ++ [e_r]) (insertSorted x B)) :
    x < e_r := by
  by_contra hge
  exact hbeat (listLexLe_insertSorted_of_ge A B e_r x hlen hlt hlex (le_of_not_gt hge))

end LemmaR6AndOrderly

#print axioms linearCompletion_card_add_pairExcess
#print axioms lemma_R4_hindman_bound_n13
#print axioms dual_de_bruijn_erdos
#print axioms lemma_R5a_core_peeling
#print axioms lemma_R5b_interDeg_linearCompletion
#print axioms lemma_R5b_hereditary_pruning
#print axioms lemma_R5c_lower_edge_count
#print axioms lemma_R6_kps_window_n13
#print axioms orderly_prefix_cutoff

end Discoveries2026.EFLReductionsR4toR6Core

