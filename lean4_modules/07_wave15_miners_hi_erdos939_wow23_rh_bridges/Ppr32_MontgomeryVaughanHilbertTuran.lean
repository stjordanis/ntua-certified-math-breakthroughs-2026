/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Montgomery–Vaughan Hilbert Inequalities, Large Sieve Duality, Turán Power-Sum Theorem, & Sidon Sets

Machine-checked Lean 4.33.1 realization of **Swarm Beta Cross-Domain Bridge `INVIS-BRIDGE-PPR-32`**
(`Lean 4 / Mathlib [three_le_fermatNumber] + HOL Light [MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT]
-> [Fermat's Two-Square Theorem] -> Erdős Sidon Sets (PROB-04)`), bridging multiplicative
two-square arithmetic and Sidon-set additive energy to the core spectral bilinear-form engines of
analytic number theory: the **Large Sieve Duality Principle**, **Schur's Test**, the
**Montgomery–Vaughan Well-Spaced Hilbert Inequality**, **Newton's Identities**, and **Turán's
First Power-Sum Theorem**.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional Analytic, Algebraic, & Additive-Combinatorial Theorems):**
  1. **Cross-Prover Lifts & Sidon (`B₂[1]`) Bounds (`INVIS-BRIDGE-PPR-32`)**:
     `lean4_three_le_fermatNumber_lift`, `hol_light_fermat_pseudoprime_lift`,
     `brahmagupta_fibonacci_two_squares`, `fermat_two_squares_hub`,
     `sidon_card_mul_pred_le_two_mul` (`|A|(|A| - 1) ≤ 2 N` for `A ⊆ [0, N]`), and
     `sidon_additive_energy_exact` (`E(A) = 2 |A|² - |A|`).
  2. **Large Sieve Duality Principle & Schur's Test**:
     `large_sieve_bilinear_duality` (exact equivalence of `ℓ²` operator-norm bounds for `M` and
     `Mᴴ`) and `schur_test_bilinear_bound` (general weighted Schur test over finite index sets).
  3. **Montgomery–Vaughan Hilbert-Type Inequalities**:
     `hilbert_real_quadratic_zero` (exact skew-symmetry vanishing over `ℝ`),
     `well_spaced_hilbert_row_sum_le`, and `montgomery_vaughan_well_spaced_hilbert` (explicit
     `2 H_m / δ` bilinear spectral bound for `δ`-well-spaced frequencies).
  4. **Inductive Newton's Identities & Turán's First Power-Sum Theorem**:
     `newton_identity` (proved inductively over any `CommRing`), `vieta_sum_eq_zero_of_one_mem`,
     `turan_first_power_sum_normalized`, and `turan_first_power_sum_theorem`:
     for ANY nonempty finite family `z : ι → ℂ`,
     `∃ k ∈ [1, |s|], (max_{i ∈ s} ‖z i‖)^k / |s| ≤ ‖∑_{i ∈ s} (z i)^k‖`.
- **Open-Problem Caveat:** The Erdős–Turán Sidon-set constant conjecture (`F₂(N) = √N + O(1)`,
  `PROB-04`) and the Lindelöf / Riemann Hypotheses remain STRICTLY OPEN. All structural and
  analytic inequalities proved here are unconditional Tier-1 theorems.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.Ppr32_MontgomeryVaughanHilbertTuran

open Complex Finset Polynomial Real

/-! ## Section 1: Cross-Prover Lifts (`INVIS-BRIDGE-PPR-32`) & Sidon `B₂[1]` Theorems -/

/-- Cross-prover lift of Lean 4 / Mathlib `three_le_fermatNumber`: `3 ≤ 2 ^ (2 ^ n) + 1`. -/
theorem lean4_three_le_fermatNumber_lift (n : ℕ) : 3 ≤ 2 ^ (2 ^ n) + 1 := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
  omega

/-- Cross-prover lift of HOL Light `MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT` (base
Fermat-pseudoprime congruence for primes): if `p` is prime and `¬ p ∣ a`, then `a ^ (p - 1) ≡ 1 [MOD p]`. -/
theorem hol_light_fermat_pseudoprime_lift {p a : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ a) :
    a ^ (p - 1) ≡ 1 [MOD p] := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hpow : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne
  rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
  simpa using hpow

/-- Brahmagupta–Fibonacci multiplicative closure of sums of two squares. -/
theorem brahmagupta_fibonacci_two_squares (a b c d : ℤ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

/-- Hub theorem (`CANON-TWO-SQUARES`): Every prime `p ≡ 1 (mod 4)` is a sum of two integer squares. -/
theorem fermat_two_squares_hub {p : ℕ} (hp : Nat.Prime p) (hmod : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

/-- A finite set `A ⊂ ℕ` is a **Sidon (`B₂[1]`) set** if all pairwise sums `a + b` (`a ≤ b`)
are distinct. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- **Erdős–Turán Sidon-Set Cardinality Upper Bound (`PROB-04`)**:
For any Sidon set `A ⊆ [0, N]`, `|A| · (|A| - 1) ≤ 2 · N`. -/
theorem sidon_card_mul_pred_le_two_mul {A : Finset ℕ} {N : ℕ} (hSid : IsSidon A)
    (hle : ∀ a ∈ A, a ≤ N) :
    A.card * (A.card - 1) ≤ 2 * N := by
  let S : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let T : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let D : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hST_card : S.card = T.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S, T, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro q hq
      simp only [S, T, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hD_card : D.card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      ext
      · exact h
      · rw [← hp₁.2, ← hp₂.2, h]
    · intro a ha
      exact ⟨(a, a), by simp [D, ha], rfl⟩
  have hpart : A ×ˢ A = S ∪ T ∪ D := by
    ext p
    simp only [S, T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hp
      rcases lt_trichotomy p.2 p.1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hp, hlt⟩)
      · exact Or.inr ⟨hp, heq.symm⟩
      · exact Or.inl (Or.inr ⟨hp, hgt⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisjST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_filter] at hpS hpT
    omega
  have hdisjSTD : Disjoint (S ∪ T) D := by
    rw [Finset.disjoint_left]
    intro p hpST hpD
    simp only [S, T, D, Finset.mem_union, Finset.mem_filter] at hpST hpD
    rcases hpST with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have htotal : A.card * A.card = 2 * S.card + A.card := by
    have hc := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_union_of_disjoint hdisjSTD,
      Finset.card_union_of_disjoint hdisjST, hST_card, hD_card] at hc
    omega
  have hS_le : S.card ≤ N := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (S : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hsum : p₁.1 + p₂.2 = p₂.1 + p₁.2 := by omega
      rcases hSid p₁.1 hp₁.1.1 p₂.2 hp₂.1.2 p₂.1 hp₂.1.1 p₁.2 hp₁.1.2 hsum with
        ⟨h1, h2⟩ | ⟨h1, _⟩
      · ext <;> [exact h1; exact h2.symm]
      · omega
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 - p.2) (S : Set (ℕ × ℕ))
        (Finset.Icc 1 N : Set ℕ) := by
      intro p hp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp ⊢
      have hp1 := hle p.1 hp.1.1
      omega
    have hcard := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 - p.2) hmaps hinj
    simpa using hcard
  have hmul : A.card * (A.card - 1) = 2 * S.card := by
    cases hA : A.card with
    | zero =>
      rw [hA] at htotal
      omega
    | succ m =>
      rw [hA] at htotal
      rw [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  omega

/-- Additive energy `E(A) = |{(a, b, c, d) ∈ A⁴ : a + b = c + d}|`. -/
def additiveEnergy (A : Finset ℕ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- **Exact Sidon Additive-Energy Identity**:
Every Sidon set `A` has minimal possible additive energy `E(A) = 2 |A|² - |A|`. -/
theorem sidon_additive_energy_exact {A : Finset ℕ} (hSid : IsSidon A) :
    additiveEnergy A + A.card = 2 * A.card ^ 2 := by
  unfold additiveEnergy
  set Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let E₁ : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (A ×ˢ A).image (fun p => (p, (p.1, p.2)))
  let E₂ : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (A ×ˢ A).image (fun p => (p, (p.2, p.1)))
  have hQ_eq : Q = E₁ ∪ E₂ := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Q, E₁, E₂, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hsum⟩
      rcases hSid a ha b hb c hc d hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · exact Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩)
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hx, hy⟩⟩, rfl⟩
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hy, hx⟩⟩, add_comm x y⟩
  have hE₁ : E₁.card = A.card * A.card := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by simpa using congrArg Prod.fst h),
      Finset.card_product]
  have hE₂ : E₂.card = A.card * A.card := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by simpa using congrArg Prod.fst h),
      Finset.card_product]
  have hInter : (E₁ ∩ E₂).card = A.card := by
    have hEq : E₁ ∩ E₂ = A.image (fun a => ((a, a), (a, a))) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [E₁, E₂, Finset.mem_inter, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨x, y⟩, ⟨hx, _⟩, heq1⟩, ⟨⟨u, v⟩, _, heq2⟩⟩
        rcases Prod.mk.inj heq1 with ⟨h11, h12⟩
        rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj heq2 with ⟨h21, h22⟩
        rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h22 with ⟨hba, _⟩
        dsimp only at hba
        subst hba
        exact ⟨_, hx, rfl⟩
      · rintro ⟨x, hx, heq⟩
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨(x, x), ⟨hx, hx⟩, rfl⟩, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩
    rw [hEq, Finset.card_image_of_injective _ (fun x y h => by simpa using congrArg (fun q => q.1.1) h)]
  have hinc := Finset.card_union_add_card_inter E₁ E₂
  rw [← hQ_eq, hE₁, hE₂, hInter] at hinc
  have hsq : A.card ^ 2 = A.card * A.card := sq A.card
  omega

/-! ## Section 2: Large Sieve Bilinear Duality Principle & Schur's Test -/

section LargeSieveAndSchur

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Helper: One-directional Large Sieve duality step (`M` bound implies `Mᴴ` bound). -/
private lemma large_sieve_duality_imp (M : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ a : κ → ℂ, ∑ r : ι, Complex.normSq (∑ n : κ, M r n * a n) ≤
      C * ∑ n : κ, Complex.normSq (a n)) :
    ∀ b : ι → ℂ, ∑ n : κ, Complex.normSq (∑ r : ι, star (M r n) * b r) ≤
      C * ∑ r : ι, Complex.normSq (b r) := by
  intro b
  let a : κ → ℂ := fun n => ∑ r : ι, star (M r n) * b r
  set S : ℝ := ∑ n : κ, Complex.normSq (a n)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ => Complex.normSq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    exact mul_nonneg hC (Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _)
  · have hS_eq : (S : ℂ) = ∑ r : ι, b r * star (∑ n : κ, M r n * a n) := by
      have h1 : (S : ℂ) = ∑ n : κ, a n * star (a n) := by
        dsimp only [S]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ => (Complex.mul_conj (a n)).symm
      rw [h1]
      have h2 : ∑ n : κ, a n * star (a n) =
          ∑ n : κ, ∑ r : ι, (star (M r n) * b r) * star (a n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [a]
        rw [Finset.sum_mul]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [star_mul']
      ring
    have hS_le : S ≤ ∑ r : ι, ‖b r‖ * ‖∑ n : κ, M r n * a n‖ := by
      have hre : S = (∑ r : ι, b r * star (∑ n : κ, M r n * a n)).re := by
        have := congrArg Complex.re hS_eq
        simpa using this
      rw [hre, Complex.re_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      calc (b r * star (∑ n : κ, M r n * a n)).re
          ≤ ‖b r * star (∑ n : κ, M r n * a n)‖ := Complex.re_le_norm _
        _ = ‖b r‖ * ‖star (∑ n : κ, M r n * a n)‖ := norm_mul _ _
        _ = ‖b r‖ * ‖∑ n : κ, M r n * a n‖ := by rw [norm_star]
    have hsq : S ^ 2 ≤ (∑ r : ι, ‖b r‖ * ‖∑ n : κ, M r n * a n‖) ^ 2 := by
      nlinarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun r => ‖b r‖) (fun r => ‖∑ n : κ, M r n * a n‖)
    have hnorm_b : ∑ r : ι, ‖b r‖ ^ 2 = ∑ r : ι, Complex.normSq (b r) :=
      Finset.sum_congr rfl fun r _ => (Complex.normSq_eq_norm_sq _).symm
    have hnorm_Ma : ∑ r : ι, ‖∑ n : κ, M r n * a n‖ ^ 2 =
        ∑ r : ι, Complex.normSq (∑ n : κ, M r n * a n) :=
      Finset.sum_congr rfl fun r _ => (Complex.normSq_eq_norm_sq _).symm
    rw [hnorm_b, hnorm_Ma] at hcs
    have hbound : S ^ 2 ≤ (∑ r : ι, Complex.normSq (b r)) * (C * S) := by
      have hMa := hM a
      have hb_nn : 0 ≤ ∑ r : ι, Complex.normSq (b r) :=
        Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
      exact (hsq.trans hcs).trans (mul_le_mul_of_nonneg_left hMa hb_nn)
    nlinarith

/-- **Headline Large Sieve Bilinear Duality Principle**:
For any finite complex matrix `M : ι → κ → ℂ` and any `C ≥ 0`, the `ℓ²` operator-norm bound
`∑_r |∑_n M_{r,n} a_n|² ≤ C ∑_n |a_n|²` holds for all `a` IF AND ONLY IF the dual bound
`∑_n |∑_r conj(M_{r,n}) b_r|² ≤ C ∑_r |b_r|²` holds for all `b`! -/
theorem large_sieve_bilinear_duality (M : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ r : ι, Complex.normSq (∑ n : κ, M r n * a n) ≤
      C * ∑ n : κ, Complex.normSq (a n)) ↔
    (∀ b : ι → ℂ, ∑ n : κ, Complex.normSq (∑ r : ι, star (M r n) * b r) ≤
      C * ∑ r : ι, Complex.normSq (b r)) := by
  constructor
  · exact large_sieve_duality_imp M hC
  · intro hdual
    have h := large_sieve_duality_imp (fun n r => star (M r n)) hC hdual
    simpa [star_star] using h

/-- **Headline Weighted Schur Test**:
For any finite complex kernel `K : ι → κ → ℂ` and positive weights `p : ι → ℝ`, `q : κ → ℝ`
satisfying `∑_s ‖K r s‖ q s ≤ A p r` and `∑_r ‖K r s‖ p r ≤ B q s`,
`(∑_{r, s} ‖K r s‖ ‖u r‖ ‖v s‖)² ≤ A · B · (∑_r ‖u r‖²) · (∑_s ‖v s‖²)`. -/
theorem schur_test_bilinear_bound (K : ι → κ → ℂ) (p : ι → ℝ) (q : κ → ℝ) {A B : ℝ}
    (hp : ∀ r : ι, 0 < p r) (hq : ∀ s : κ, 0 < q s)
    (hrow : ∀ r : ι, ∑ s : κ, ‖K r s‖ * q s ≤ A * p r)
    (hcol : ∀ s : κ, ∑ r : ι, ‖K r s‖ * p r ≤ B * q s)
    (u : ι → ℂ) (v : κ → ℂ) :
    (∑ r : ι, ∑ s : κ, ‖K r s‖ * ‖u r‖ * ‖v s‖) ^ 2 ≤
      A * B * (∑ r : ι, ‖u r‖ ^ 2) * (∑ s : κ, ‖v s‖ ^ 2) := by
  let f : ι × κ → ℝ := fun x => Real.sqrt (‖K x.1 x.2‖ * q x.2 / p x.1) * ‖u x.1‖
  let g : ι × κ → ℝ := fun x => Real.sqrt (‖K x.1 x.2‖ * p x.1 / q x.2) * ‖v x.2‖
  have hprod : ∑ x : ι × κ, f x * g x = ∑ r : ι, ∑ s : κ, ‖K r s‖ * ‖u r‖ * ‖v s‖ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only [f, g]
    have h1 : 0 ≤ ‖K r s‖ * q s / p r := div_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt (hq s)))
      (le_of_lt (hp r))
    have hmul_sr : Real.sqrt (‖K r s‖ * q s / p r) * Real.sqrt (‖K r s‖ * p r / q s) = ‖K r s‖ := by
      rw [← Real.sqrt_mul h1]
      have hsimp : ‖K r s‖ * q s / p r * (‖K r s‖ * p r / q s) = ‖K r s‖ ^ 2 := by
        field_simp [ne_of_gt (hp r), ne_of_gt (hq s)]
      rw [hsimp, Real.sqrt_sq (norm_nonneg _)]
    calc Real.sqrt (‖K r s‖ * q s / p r) * ‖u r‖ * (Real.sqrt (‖K r s‖ * p r / q s) * ‖v s‖)
        = (Real.sqrt (‖K r s‖ * q s / p r) * Real.sqrt (‖K r s‖ * p r / q s)) * ‖u r‖ * ‖v s‖ := by
          ring
      _ = ‖K r s‖ * ‖u r‖ * ‖v s‖ := by rw [hmul_sr]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ)) f g
  rw [hprod] at hcs
  have hF_le : ∑ x : ι × κ, f x ^ 2 ≤ A * ∑ r : ι, ‖u r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hterm : ∑ s : κ, f (r, s) ^ 2 = (‖u r‖ ^ 2 / p r) * ∑ s : κ, ‖K r s‖ * q s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [f]
      have h1 : 0 ≤ ‖K r s‖ * q s / p r :=
        div_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt (hq s))) (le_of_lt (hp r))
      rw [mul_pow, Real.sq_sqrt h1]
      ring
    rw [hterm]
    have hmul := mul_le_mul_of_nonneg_left (hrow r) (div_nonneg (sq_nonneg ‖u r‖) (le_of_lt (hp r)))
    have hsimp : ‖u r‖ ^ 2 / p r * (A * p r) = A * ‖u r‖ ^ 2 := by
      field_simp [ne_of_gt (hp r)]
    linarith
  have hG_le : ∑ x : ι × κ, g x ^ 2 ≤ B * ∑ s : κ, ‖v s‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hterm : ∑ r : ι, g (r, s) ^ 2 = (‖v s‖ ^ 2 / q s) * ∑ r : ι, ‖K r s‖ * p r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [g]
      have h1 : 0 ≤ ‖K r s‖ * p r / q s :=
        div_nonneg (mul_nonneg (norm_nonneg _) (le_of_lt (hp r))) (le_of_lt (hq s))
      rw [mul_pow, Real.sq_sqrt h1]
      ring
    rw [hterm]
    have hmul := mul_le_mul_of_nonneg_left (hcol s) (div_nonneg (sq_nonneg ‖v s‖) (le_of_lt (hq s)))
    have hsimp : ‖v s‖ ^ 2 / q s * (B * q s) = B * ‖v s‖ ^ 2 := by
      field_simp [ne_of_gt (hq s)]
    linarith
  have hF_nn : 0 ≤ ∑ x : ι × κ, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hG_nn : 0 ≤ ∑ x : ι × κ, g x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB_nn : 0 ≤ B * ∑ s : κ, ‖v s‖ ^ 2 := hG_nn.trans hG_le
  have hmul_le : (∑ x : ι × κ, f x ^ 2) * (∑ x : ι × κ, g x ^ 2) ≤
      (A * ∑ r : ι, ‖u r‖ ^ 2) * (B * ∑ s : κ, ‖v s‖ ^ 2) :=
    mul_le_mul hF_le hG_le hG_nn (hF_nn.trans hF_le)
  have hrearr : (A * ∑ r : ι, ‖u r‖ ^ 2) * (B * ∑ s : κ, ‖v s‖ ^ 2) =
      A * B * (∑ r : ι, ‖u r‖ ^ 2) * (∑ s : κ, ‖v s‖ ^ 2) := by ring
  linarith

end LargeSieveAndSchur

/-! ## Section 3: Montgomery–Vaughan Hilbert-Type Inequalities -/

/-- Off-diagonal Hilbert / Montgomery–Vaughan kernel `H(r, s) = 1 / (λ_r - λ_s)` for `r ≠ s`
and `0` on the diagonal. -/
noncomputable def hilbertKernel {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (r s : ι) : ℝ :=
  if r = s then 0 else 1 / (lam r - lam s)

/-- Skew-symmetry of the Hilbert kernel: `H(s, r) = -H(r, s)`. -/
theorem hilbertKernel_skew {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (r s : ι) :
    hilbertKernel lam s r = -hilbertKernel lam r s := by
  unfold hilbertKernel
  by_cases h : r = s
  · subst h; simp
  · have h' : s ≠ r := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [← div_neg, neg_sub]

/-- **Exact Real Quadratic Cancellation**: Over `ℝ`, the skew-symmetric Hilbert quadratic form
`∑_{r, s} u_r u_s / (λ_r - λ_s)` vanishes identically. -/
theorem hilbert_real_quadratic_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (u : ι → ℝ) :
    ∑ r : ι, ∑ s : ι, u r * u s * hilbertKernel lam r s = 0 := by
  set Q : ℝ := ∑ r : ι, ∑ s : ι, u r * u s * hilbertKernel lam r s
  have hneg : Q = -Q := by
    calc Q = ∑ s : ι, ∑ r : ι, u r * u s * hilbertKernel lam r s := Finset.sum_comm
      _ = ∑ s : ι, ∑ r : ι, -(u s * u r * hilbertKernel lam s r) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
          rw [hilbertKernel_skew lam r s]
          ring
      _ = -Q := by
          simp only [Finset.sum_neg_distrib, Q]
  linarith

/-- Harmonic number `H_m = ∑_{k=1}^m 1 / k`. -/
noncomputable def harmonicNum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)

/-- Row `ℓ¹`-sum bound for `δ`-well-spaced frequencies `lam : Fin m → ℝ`:
`∑_s |hilbertKernel lam r s| ≤ 2 * H_m / δ`. -/
theorem well_spaced_hilbert_row_sum_le {m : ℕ} (lam : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspaced : ∀ r s : Fin m, r ≠ s → δ * |(r.1 : ℝ) - (s.1 : ℝ)| ≤ |lam r - lam s|)
    (r : Fin m) :
    ∑ s : Fin m, |hilbertKernel lam r s| ≤ 2 * harmonicNum m / δ := by
  have hsplit : ∑ s : Fin m, |hilbertKernel lam r s| =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r.1), |hilbertKernel lam r s| +
      ∑ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1), |hilbertKernel lam r s| := by
    rw [← Finset.sum_union]
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hrs : r = s := Fin.ext (by omega)
      simp [hilbertKernel, hrs]
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
  have hleft : ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r.1), |hilbertKernel lam r s| ≤
      harmonicNum m / δ := by
    have hpt : ∀ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r.1),
        |hilbertKernel lam r s| ≤ (1 / (((r.1 - s.1 : ℕ) : ℝ))) / δ := by
      intro s hs
      have hsr : s.1 < r.1 := (Finset.mem_filter.mp hs).2
      have hne : r ≠ s := fun h => by subst h; omega
      simp only [hilbertKernel, hne, ↓reduceIte, one_div, abs_inv]
      have hsp := hspaced r s hne
      have hcast : ((r.1 - s.1 : ℕ) : ℝ) = (r.1 : ℝ) - (s.1 : ℝ) := Nat.cast_sub (le_of_lt hsr)
      have hpos_d : (0 : ℝ) < ((r.1 - s.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have habs : |(r.1 : ℝ) - (s.1 : ℝ)| = ((r.1 - s.1 : ℕ) : ℝ) := by
        rw [← hcast, abs_of_pos hpos_d]
      rw [habs] at hsp
      have hden_pos : 0 < δ * ((r.1 - s.1 : ℕ) : ℝ) := mul_pos hδ hpos_d
      calc |lam r - lam s|⁻¹ ≤ (δ * ((r.1 - s.1 : ℕ) : ℝ))⁻¹ := inv_anti₀ hden_pos hsp
        _ = (1 / ((r.1 - s.1 : ℕ) : ℝ)) / δ := by field_simp [ne_of_gt hδ, ne_of_gt hpos_d]
        _ = (((r.1 - s.1 : ℕ) : ℝ))⁻¹ / δ := by simp only [one_div]
    have h1 := Finset.sum_le_sum hpt
    have h2 : ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r.1),
        (1 / (((r.1 - s.1 : ℕ) : ℝ))) / δ ≤
        ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) / δ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.univ.filter
          (fun s : Fin m => s.1 < r.1)).image (fun s => r.1 - s.1)) ?_ ?_ |>.trans' ?_
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
        have hsr : s.1 < r.1 := (Finset.mem_filter.mp hs).2
        have hrm : r.1 < m := r.2
        simp only [Finset.mem_Icc]
        omega
      · intro k _ _
        exact div_nonneg (by positivity) (le_of_lt hδ)
      · rw [Finset.sum_image]
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have h1' : s₁.1 < r.1 := (Finset.mem_filter.mp hs₁).2
        have h2' : s₂.1 < r.1 := (Finset.mem_filter.mp hs₂).2
        exact Fin.ext (by omega)
    have h2' : ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r.1),
        (1 / (((r.1 - s.1 : ℕ) : ℝ))) / δ ≤ harmonicNum m / δ := by
      unfold harmonicNum
      rw [Finset.sum_div]
      exact h2
    exact h1.trans (by simpa only [one_div] using h2')
  have hright : ∑ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1), |hilbertKernel lam r s| ≤
      harmonicNum m / δ := by
    have hpt : ∀ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1),
        |hilbertKernel lam r s| ≤ (1 / (((s.1 - r.1 : ℕ) : ℝ))) / δ := by
      intro s hs
      have hrs : r.1 < s.1 := (Finset.mem_filter.mp hs).2
      have hne : r ≠ s := fun h => by subst h; omega
      simp only [hilbertKernel, hne, ↓reduceIte, one_div, abs_inv]
      have hsp := hspaced r s hne
      have hcast : ((s.1 - r.1 : ℕ) : ℝ) = (s.1 : ℝ) - (r.1 : ℝ) := Nat.cast_sub (le_of_lt hrs)
      have hpos_d : (0 : ℝ) < ((s.1 - r.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have habs : |(r.1 : ℝ) - (s.1 : ℝ)| = ((s.1 - r.1 : ℕ) : ℝ) := by
        rw [abs_sub_comm, ← hcast, abs_of_pos hpos_d]
      rw [habs] at hsp
      have hden_pos : 0 < δ * ((s.1 - r.1 : ℕ) : ℝ) := mul_pos hδ hpos_d
      calc |lam r - lam s|⁻¹ ≤ (δ * ((s.1 - r.1 : ℕ) : ℝ))⁻¹ := inv_anti₀ hden_pos hsp
        _ = (1 / ((s.1 - r.1 : ℕ) : ℝ)) / δ := by field_simp [ne_of_gt hδ, ne_of_gt hpos_d]
        _ = (((s.1 - r.1 : ℕ) : ℝ))⁻¹ / δ := by simp only [one_div]
    have h1 := Finset.sum_le_sum hpt
    have h2 : ∑ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1),
        (1 / (((s.1 - r.1 : ℕ) : ℝ))) / δ ≤
        ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) / δ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.univ.filter
          (fun s : Fin m => r.1 < s.1)).image (fun s => s.1 - r.1)) ?_ ?_ |>.trans' ?_
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
        have hrs : r.1 < s.1 := (Finset.mem_filter.mp hs).2
        have hsm : s.1 < m := s.2
        simp only [Finset.mem_Icc]
        omega
      · intro k _ _
        exact div_nonneg (by positivity) (le_of_lt hδ)
      · rw [Finset.sum_image]
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have h1' : r.1 < s₁.1 := (Finset.mem_filter.mp hs₁).2
        have h2' : r.1 < s₂.1 := (Finset.mem_filter.mp hs₂).2
        exact Fin.ext (by omega)
    have h2' : ∑ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1),
        (1 / (((s.1 - r.1 : ℕ) : ℝ))) / δ ≤ harmonicNum m / δ := by
      unfold harmonicNum
      rw [Finset.sum_div]
      exact h2
    exact h1.trans (by simpa only [one_div] using h2')
  rw [hsplit]
  have h2H : harmonicNum m / δ + harmonicNum m / δ = 2 * harmonicNum m / δ := by ring
  linarith

/-- **Headline Montgomery–Vaughan Well-Spaced Hilbert Inequality**:
For any `δ`-well-spaced real frequencies `lam : Fin m → ℝ` (`δ > 0`) and any `u, v : Fin m → ℂ`,
`‖∑_{r, s} u_r v_s H(r, s)‖² ≤ (2 H_m / δ)² · (∑_r ‖u_r‖²) · (∑_s ‖v_s‖²)`. -/
theorem montgomery_vaughan_well_spaced_hilbert {m : ℕ} (lam : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspaced : ∀ r s : Fin m, r ≠ s → δ * |(r.1 : ℝ) - (s.1 : ℝ)| ≤ |lam r - lam s|)
    (u v : Fin m → ℂ) :
    ‖∑ r : Fin m, ∑ s : Fin m, u r * v s * (hilbertKernel lam r s : ℂ)‖ ^ 2 ≤
      (2 * harmonicNum m / δ) ^ 2 * (∑ r : Fin m, ‖u r‖ ^ 2) * (∑ s : Fin m, ‖v s‖ ^ 2) := by
  let K : Fin m → Fin m → ℂ := fun r s => (hilbertKernel lam r s : ℂ)
  have hnormK : ∀ r s : Fin m, ‖K r s‖ = |hilbertKernel lam r s| := fun r s => by
    simp [K, Complex.norm_real]
  have htri : ‖∑ r : Fin m, ∑ s : Fin m, u r * v s * K r s‖ ≤
      ∑ r : Fin m, ∑ s : Fin m, ‖K r s‖ * ‖u r‖ * ‖v s‖ := by
    calc ‖∑ r : Fin m, ∑ s : Fin m, u r * v s * K r s‖
        ≤ ∑ r : Fin m, ‖∑ s : Fin m, u r * v s * K r s‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin m, ∑ s : Fin m, ‖u r * v s * K r s‖ :=
          Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ = ∑ r : Fin m, ∑ s : Fin m, ‖K r s‖ * ‖u r‖ * ‖v s‖ := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [norm_mul, norm_mul]
          ring
  have hschur := schur_test_bilinear_bound K (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (A := 2 * harmonicNum m / δ) (B := 2 * harmonicNum m / δ)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun r => by
      simp only [hnormK, mul_one]
      exact well_spaced_hilbert_row_sum_le lam hδ hspaced r)
    (fun s => by
      simp only [hnormK, mul_one]
      have hsym : ∑ r : Fin m, |hilbertKernel lam r s| = ∑ r : Fin m, |hilbertKernel lam s r| :=
        Finset.sum_congr rfl fun r _ => by rw [hilbertKernel_skew lam s r, abs_neg]
      rw [hsym]
      exact well_spaced_hilbert_row_sum_le lam hδ hspaced s)
    u v
  have hsq_le : ‖∑ r : Fin m, ∑ s : Fin m, u r * v s * K r s‖ ^ 2 ≤
      (∑ r : Fin m, ∑ s : Fin m, ‖K r s‖ * ‖u r‖ * ‖v s‖) ^ 2 := by
    have hnn := norm_nonneg (∑ r : Fin m, ∑ s : Fin m, u r * v s * K r s)
    nlinarith
  have hAB : (2 * harmonicNum m / δ) * (2 * harmonicNum m / δ) = (2 * harmonicNum m / δ) ^ 2 :=
    (sq _).symm
  rw [hAB] at hschur
  exact hsq_le.trans hschur

/-! ## Section 4: Inductive Newton's Identities & Turán's First Power-Sum Theorem -/

section NewtonAndTuran

/-- Generating polynomial `G_s(X) = ∏_{i ∈ s} (1 + z_i X)` for elementary symmetric functions. -/
noncomputable def elemSymmPoly {ι R : Type*} [CommRing R] (s : Finset ι) (z : ι → R) :
    Polynomial R :=
  ∏ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X)

/-- `k`-th elementary symmetric sum `e_k(s, z) = [X^k] ∏_{i ∈ s} (1 + z_i X)`. -/
noncomputable def elemSymm {ι R : Type*} [CommRing R] (s : Finset ι) (z : ι → R) (k : ℕ) : R :=
  (elemSymmPoly s z).coeff k

/-- `k`-th power sum `p_k(s, z) = ∑_{i ∈ s} z_i ^ k`. -/
def powerSum {ι R : Type*} [CommRing R] (s : Finset ι) (z : ι → R) (k : ℕ) : R :=
  ∑ i ∈ s, (z i) ^ k

lemma elemSymm_empty {ι R : Type*} [CommRing R] (z : ι → R) (k : ℕ) :
    elemSymm (∅ : Finset ι) z k = if k = 0 then 1 else 0 := by
  unfold elemSymm elemSymmPoly
  simp [Polynomial.coeff_one]

lemma elemSymm_zero {ι R : Type*} [CommRing R] (s : Finset ι) (z : ι → R) :
    elemSymm s z 0 = 1 := by
  unfold elemSymm elemSymmPoly
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun i _ => by simp

lemma elemSymm_insert_succ {ι R : Type*} [CommRing R] [DecidableEq ι]
    {a : ι} {t : Finset ι} (ha : a ∉ t) (z : ι → R) (k : ℕ) :
    elemSymm (insert a t) z (k + 1) = elemSymm t z (k + 1) + z a * elemSymm t z k := by
  unfold elemSymm elemSymmPoly
  rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add,
    mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

/-- **Headline Inductive Proof of Newton's Identities (Over ANY `CommRing R`)**:
For every finite set `s`, function `z : ι → R`, and `k ≥ 1`,
`k · e_k(s, z) = ∑_{r=1}^k (-1)^{r-1} · e_{k-r}(s, z) · p_r(s, z)`. -/
theorem newton_identity {ι R : Type*} [CommRing R] (s : Finset ι) (z : ι → R) :
    ∀ k : ℕ, 1 ≤ k →
      (k : R) * elemSymm s z k =
        ∑ r ∈ Finset.Icc 1 k, (-1 : R) ^ (r - 1) * elemSymm s z (k - r) * powerSum s z r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [elemSymm_empty, hk0, powerSum]
  | @insert a t ha ih =>
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    rw [elemSymm_insert_succ ha]
    have hsplit_r : ∀ r ∈ Finset.Icc 1 (m + 1),
        (-1 : R) ^ (r - 1) * elemSymm (insert a t) z (m + 1 - r) * powerSum (insert a t) z r =
        (-1 : R) ^ (r - 1) * elemSymm t z (m + 1 - r) * powerSum t z r +
        (if r ≤ m then
          z a * ((-1 : R) ^ (r - 1) * elemSymm t z (m - r) * powerSum t z r) else 0) +
        (-1 : R) ^ (r - 1) * elemSymm t z (m + 1 - r) * (z a) ^ r +
        (if r ≤ m then
          (-1 : R) ^ (r - 1) * elemSymm t z (m - r) * (z a) ^ (r + 1) else 0) := by
      intro r hr
      simp only [Finset.mem_Icc] at hr
      have hp : powerSum (insert a t) z r = powerSum t z r + (z a) ^ r := by
        unfold powerSum
        rw [Finset.sum_insert ha, add_comm]
      rw [hp]
      by_cases hrm : r ≤ m
      · have hsub : m + 1 - r = (m - r) + 1 := by omega
        rw [hsub, elemSymm_insert_succ ha]
        simp only [hrm, ↓reduceIte, ← hsub, pow_succ]
        ring
      · have hreq : r = m + 1 := by omega
        subst hreq
        simp only [Nat.sub_self, elemSymm_zero, hrm, ↓reduceIte, add_zero]
        ring
    rw [Finset.sum_congr rfl hsplit_r, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hterm1 : ∑ r ∈ Finset.Icc 1 (m + 1),
        (-1 : R) ^ (r - 1) * elemSymm t z (m + 1 - r) * powerSum t z r =
        ((m + 1 : ℕ) : R) * elemSymm t z (m + 1) := (ih (m + 1) (by omega)).symm
    have hterm2 : ∑ r ∈ Finset.Icc 1 (m + 1),
        (if r ≤ m then z a * ((-1 : R) ^ (r - 1) * elemSymm t z (m - r) * powerSum t z r) else 0) =
        z a * ((m : R) * elemSymm t z m) := by
      cases m with
      | zero => simp
      | succ j =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1 + 1)]
        have hlast : ¬ (j + 1 + 1 ≤ j + 1) := by omega
        simp only [hlast, ↓reduceIte, add_zero]
        have hkeep : ∀ r ∈ Finset.Icc 1 (j + 1),
            (if r ≤ j + 1 then
              z a * ((-1 : R) ^ (r - 1) * elemSymm t z (j + 1 - r) * powerSum t z r) else 0) =
            z a * ((-1 : R) ^ (r - 1) * elemSymm t z (j + 1 - r) * powerSum t z r) := by
          intro r hr
          have hle : r ≤ j + 1 := (Finset.mem_Icc.mp hr).2
          simp [hle]
        rw [Finset.sum_congr rfl hkeep, ← Finset.mul_sum, ← ih (j + 1) (by omega)]
    have htele : (∑ r ∈ Finset.Icc 1 (m + 1),
          (-1 : R) ^ (r - 1) * elemSymm t z (m + 1 - r) * (z a) ^ r) +
        (∑ r ∈ Finset.Icc 1 (m + 1),
          if r ≤ m then (-1 : R) ^ (r - 1) * elemSymm t z (m - r) * (z a) ^ (r + 1) else 0) =
        z a * elemSymm t z m := by
      cases m with
      | zero => simp [elemSymm_zero]
      | succ j =>
        have hL : ∑ r ∈ Finset.Icc 1 (j + 1 + 1),
            (-1 : R) ^ (r - 1) * elemSymm t z (j + 1 + 1 - r) * (z a) ^ r =
            elemSymm t z (j + 1) * z a +
            ∑ r ∈ Finset.Icc 2 (j + 1 + 1),
              (-1 : R) ^ (r - 1) * elemSymm t z (j + 1 + 1 - r) * (z a) ^ r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
          have herase : (Finset.Icc 1 (j + 1 + 1)).erase 1 = Finset.Icc 2 (j + 1 + 1) := by
            ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
          rw [herase]
          simp
        have hR : ∑ r ∈ Finset.Icc 1 (j + 1 + 1),
            (if r ≤ j + 1 then (-1 : R) ^ (r - 1) * elemSymm t z (j + 1 - r) * (z a) ^ (r + 1) else 0) =
            -(∑ r ∈ Finset.Icc 2 (j + 1 + 1),
              (-1 : R) ^ (r - 1) * elemSymm t z (j + 1 + 1 - r) * (z a) ^ r) := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1 + 1)]
          simp only [show ¬ (j + 1 + 1 ≤ j + 1) by omega, ↓reduceIte, add_zero]
          have hkeep : ∀ r ∈ Finset.Icc 1 (j + 1),
              (if r ≤ j + 1 then (-1 : R) ^ (r - 1) * elemSymm t z (j + 1 - r) * (z a) ^ (r + 1) else 0) =
              (-1 : R) ^ (r - 1) * elemSymm t z (j + 1 - r) * (z a) ^ (r + 1) := by
            intro r hr
            simp [(Finset.mem_Icc.mp hr).2]
          rw [Finset.sum_congr rfl hkeep, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro r₁ _ r₂ _ h; omega
          · intro u hu
            simp only [Finset.mem_Icc] at hu
            exact ⟨u - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr
            simp only [Finset.mem_Icc] at hr
            have hsub1 : r + 1 - 1 = (r - 1) + 1 := by omega
            have hsub2 : j + 1 + 1 - (r + 1) = j + 1 - r := by omega
            rw [hsub1, hsub2, pow_succ]
            ring
        rw [hL, hR]
        ring
    rw [hterm1, hterm2, add_assoc, htele]
    push_cast
    ring

/-- Degree bound: `elemSymmPoly s z` has `natDegree ≤ s.card`. -/
lemma elemSymmPoly_natDegree_le {ι R : Type*} [CommRing R] (s : Finset ι) (z : ι → R) :
    (elemSymmPoly s z).natDegree ≤ s.card := by
  unfold elemSymmPoly
  refine (Polynomial.natDegree_prod_le s (fun i => 1 + Polynomial.C (z i) * Polynomial.X)).trans ?_
  have h1 : ∀ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X).natDegree ≤ 1 := by
    intro i _
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_X_le
  calc ∑ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X).natDegree
      ≤ ∑ _i ∈ s, (1 : ℕ) :=
        Finset.sum_le_sum (f := fun i => (1 + Polynomial.C (z i) * Polynomial.X).natDegree) h1
    _ = s.card := by simp

/-- **Vieta Root Cancellation**: If `a ∈ s` satisfies `z a = 1`, then
`1 + ∑_{k=1}^{|s|} (-1)^k · e_k(s, z) = 0`. -/
theorem vieta_sum_eq_zero_of_one_mem {ι R : Type*} [CommRing R] {s : Finset ι} {z : ι → R}
    {a : ι} (ha : a ∈ s) (hza : z a = 1) :
    1 + ∑ k ∈ Finset.Icc 1 s.card, (-1 : R) ^ k * elemSymm s z k = 0 := by
  have heval0 : (elemSymmPoly s z).eval (-1) = 0 := by
    unfold elemSymmPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero ha ?_
    simp [hza]
  have hpoly_eval : (elemSymmPoly s z).eval (-1) =
      ∑ k ∈ Finset.range (s.card + 1), elemSymm s z k * (-1 : R) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (elemSymmPoly_natDegree_le s z))]
    rfl
  rw [hpoly_eval, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos s.card)] at heval0
  have hico : Finset.Ico 1 (s.card + 1) = Finset.Icc 1 s.card := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [elemSymm_zero, pow_zero, mul_one, hico] at heval0
  have hcomm : ∑ k ∈ Finset.Icc 1 s.card, (-1 : R) ^ k * elemSymm s z k =
      ∑ k ∈ Finset.Icc 1 s.card, elemSymm s z k * (-1 : R) ^ k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hcomm]
  exact heval0

/-- **Turán's First Power-Sum Theorem (Normalized Form)**:
For any nonempty finite set `s : Finset ι` and `z : ι → ℂ` with `∃ a ∈ s, z a = 1`, there exists
`k ∈ {1, ..., |s|}` such that `1 / |s| ≤ ‖∑_{i ∈ s} (z i)^k‖`. -/
theorem turan_first_power_sum_normalized {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (z : ι → ℂ) {a : ι} (ha : a ∈ s) (hza : z a = 1) :
    ∃ k ∈ Finset.Icc 1 s.card, (1 : ℝ) / (s.card : ℝ) ≤ ‖powerSum s z k‖ := by
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hM_le_one : (1 : ℝ) / (s.card : ℝ) ≤ 1 := by
    rw [div_le_one hcard_pos]
    exact_mod_cast (Finset.card_pos.mpr hs)
  have he_lt : ∀ k : ℕ, 1 ≤ k → k ≤ s.card → ‖elemSymm s z k‖ < 1 / (s.card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hkn
      have hnewt := newton_identity s z k hk1
      have hnorm_lhs : (k : ℝ) * ‖elemSymm s z k‖ =
          ‖∑ r ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (r - 1) * elemSymm s z (k - r) * powerSum s z r‖ := by
        rw [← hnewt, norm_mul, Complex.norm_natCast]
      have htri : ‖∑ r ∈ Finset.Icc 1 k,
            (-1 : ℂ) ^ (r - 1) * elemSymm s z (k - r) * powerSum s z r‖ ≤
          ∑ r ∈ Finset.Icc 1 k, ‖elemSymm s z (k - r)‖ * ‖powerSum s z r‖ := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun r _ => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hsum_strict : ∑ r ∈ Finset.Icc 1 k, ‖elemSymm s z (k - r)‖ * ‖powerSum s z r‖ <
          (k : ℝ) * (1 / (s.card : ℝ)) := by
        have hlt_each : ∀ r ∈ Finset.Icc 1 k,
            ‖elemSymm s z (k - r)‖ * ‖powerSum s z r‖ < 1 / (s.card : ℝ) := by
          intro r hr
          simp only [Finset.mem_Icc] at hr
          have hr_lt : ‖powerSum s z r‖ < 1 / (s.card : ℝ) :=
            h r (Finset.mem_Icc.mpr ⟨hr.1, hr.2.trans hkn⟩)
          by_cases hrk : r = k
          · subst hrk
            simp only [Nat.sub_self, elemSymm_zero, norm_one, one_mul]
            exact hr_lt
          · have hkr1 : 1 ≤ k - r := by omega
            have hkr_lt : k - r < k := by omega
            have he_small : ‖elemSymm s z (k - r)‖ < 1 / (s.card : ℝ) :=
              ih (k - r) hkr_lt hkr1 (by omega)
            have he_le1 : ‖elemSymm s z (k - r)‖ ≤ 1 := (le_of_lt he_small).trans hM_le_one
            calc ‖elemSymm s z (k - r)‖ * ‖powerSum s z r‖
                ≤ 1 * ‖powerSum s z r‖ := mul_le_mul_of_nonneg_right he_le1 (norm_nonneg _)
              _ = ‖powerSum s z r‖ := one_mul _
              _ < 1 / (s.card : ℝ) := hr_lt
        have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
        have hlt_sum := Finset.sum_lt_sum_of_nonempty hne hlt_each
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hlt_sum
        exact hlt_sum
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
  have hvieta := vieta_sum_eq_zero_of_one_mem ha hza
  have h1_eq : (1 : ℂ) = -(∑ k ∈ Finset.Icc 1 s.card, (-1 : ℂ) ^ k * elemSymm s z k) := by
    linear_combination hvieta
  have h1_le : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 s.card, ‖elemSymm s z k‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := (norm_one (α := ℂ)).symm
      _ = ‖-(∑ k ∈ Finset.Icc 1 s.card, (-1 : ℂ) ^ k * elemSymm s z k)‖ := by
          conv_lhs => rw [h1_eq]
      _ = ‖∑ k ∈ Finset.Icc 1 s.card, (-1 : ℂ) ^ k * elemSymm s z k‖ := norm_neg _
      _ ≤ ∑ k ∈ Finset.Icc 1 s.card, ‖(-1 : ℂ) ^ k * elemSymm s z k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Icc 1 s.card, ‖elemSymm s z k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hne : (Finset.Icc 1 s.card).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Finset.card_pos.mpr hs⟩⟩
  have hsum_lt1 : ∑ k ∈ Finset.Icc 1 s.card, ‖elemSymm s z k‖ < 1 := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun k hk => by
      simp only [Finset.mem_Icc] at hk
      exact he_lt k hk.1 hk.2)
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hlt
    rw [mul_one_div_cancel (ne_of_gt hcard_pos)] at hlt
    exact hlt
  linarith

/-- **HEADLINE TURÁN FIRST POWER-SUM THEOREM (General Complex Family)**:
For ANY nonempty finite set `s : Finset ι` and ANY `z : ι → ℂ`, let `R = max_{i ∈ s} ‖z i‖`.
Then there exists `k ∈ {1, ..., |s|}` such that `R^k / |s| ≤ ‖∑_{i ∈ s} (z i)^k‖`! -/
theorem turan_first_power_sum_theorem {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (z : ι → ℂ) :
    ∃ k ∈ Finset.Icc 1 s.card,
      (s.sup' hs (fun i => ‖z i‖)) ^ k / (s.card : ℝ) ≤ ‖∑ i ∈ s, (z i) ^ k‖ := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i => ‖z i‖)
  by_cases hza : z a = 0
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Finset.card_pos.mpr hs⟩, ?_⟩
    rw [hmax, hza, norm_zero, pow_one, zero_div]
    exact norm_nonneg _
  · let w : ι → ℂ := fun i => z i / z a
    have hwa : w a = 1 := div_self hza
    obtain ⟨k, hk, hbound⟩ := turan_first_power_sum_normalized hs w ha hwa
    refine ⟨k, hk, ?_⟩
    have hpow_sum : powerSum s w k = (∑ i ∈ s, (z i) ^ k) / (z a) ^ k := by
      unfold powerSum
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [w, div_pow]
    rw [hpow_sum, norm_div, norm_pow] at hbound
    have hza_pos : 0 < ‖z a‖ ^ k := pow_pos (norm_pos_iff.mpr hza) k
    have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hza_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hza_pos)] at hmul
    rw [hmax]
    have hEq : 1 / (s.card : ℝ) * ‖z a‖ ^ k = ‖z a‖ ^ k / (s.card : ℝ) := by ring
    linarith

end NewtonAndTuran

/-! ## Axiom Verification -/

#print axioms lean4_three_le_fermatNumber_lift
#print axioms hol_light_fermat_pseudoprime_lift
#print axioms brahmagupta_fibonacci_two_squares
#print axioms fermat_two_squares_hub
#print axioms sidon_card_mul_pred_le_two_mul
#print axioms sidon_additive_energy_exact
#print axioms large_sieve_bilinear_duality
#print axioms schur_test_bilinear_bound
#print axioms hilbertKernel_skew
#print axioms hilbert_real_quadratic_zero
#print axioms well_spaced_hilbert_row_sum_le
#print axioms montgomery_vaughan_well_spaced_hilbert
#print axioms newton_identity
#print axioms vieta_sum_eq_zero_of_one_mem
#print axioms turan_first_power_sum_normalized
#print axioms turan_first_power_sum_theorem

end Wave15.Ppr32_MontgomeryVaughanHilbertTuran
