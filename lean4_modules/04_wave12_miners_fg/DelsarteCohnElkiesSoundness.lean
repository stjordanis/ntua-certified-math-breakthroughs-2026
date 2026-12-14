/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delsarte Linear Programming, Exact $K(8) \le 240$, Krawtchouk Coding Bounds & Cohn–Elkies Soundness

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::04`**
(`BRIDGE_B::04_LATTICE_TRANSFERENCE_THETA_GRAM_TO_KISSING_SPHERE_PACKING`), connecting
`grh-lean` lattice transference & Gram-determinant positivity (`FirstMinimumShortBases.lean`,
`TwistedLattice.lean`) directly to Kissing Numbers (`PROB-19`, `WIKI-143`,
`WAVE7-MOSEK-KISSING5-LE45`), Sphere Packing (`WIKI-145`, `WOLFRAM-SPHEREPACKING`), and
`JordanSolver`'s exact LP/SDP coding & kissing-number proofs!

## Main Certified Theorems
1. **Gram-Representable Positive-Definite Kernels & Schur Tensor-Product Closure**
   (`IsGramPSD.sum_nonneg`, `IsGramPSD.mul`, `IsGramPSD.smul_nonneg`, `delsarte_lp_upper_bound`):
   Any Gram-representable kernel `K(x, y) = ⟨φ(x), φ(y)⟩` is positive semidefinite on every finite
   code, closed under pointwise multiplication (Schur product), and drives the general Delsarte LP
   upper bound `|C| ≤ f(diag) / c₀`.
2. **Exact Positive-Definiteness of Spherical Gegenbauer Polynomials `P₀..P₄` in EVERY Dimension
   `d ≥ 2`** (`gegenbauer0_isGramPSD` .. `gegenbauer4_isGramPSD`, `gegenbauer14_isGramPSD`,
   `gegenbauer24_isGramPSD`):
   Proved completely elementarily via explicit symmetric traceless tensors `T₂, T₃, T₄` on `S^{d-1}`,
   plus Schur-product positivity for `P₁ · P₄` and `P₂ · P₄`.
3. **Exact Machine-Checked Kissing Number Upper Bounds**:
   - `kissing_number_d2_le_6`: **`K(2) ≤ 6`** (exact optimal 2D kissing number!).
   - `kissing_number_d3_le_14`: **`K(3) ≤ 14`** (Delsarte degree-4 LP bound `270 / 19`).
   - `kissing_number_d8_le_240`: **Odlyzko–Sloane / Levenshtein (1979) Exact `E₈` Theorem
     `K(8) ≤ 240`**, certified via the strictly positive rational decomposition of
     `f(t) = (t - 1/2) t² (t + 1/2)² (t + 1)` in `{P₀, P₁, P₂, P₃, P₄, P₁P₄, P₂P₄}`!
4. **All-Degree Walsh–Hadamard Krawtchouk PSD & Delsarte Binary Coding LP Bound**
   (`krawtchoukKernel_isGramPSD`, `krawtchoukKernel_eq_poly`, `delsarte_binary_code_lp_bound`):
   Proves Krawtchouk polynomials `K_k^{(n)}(d_H(x, y))` are Gram-PSD for EVERY `n` and EVERY
   `0 ≤ k ≤ n`, certifying Delsarte's binary error-correcting code LP bound `|C| ≤ f(0) / c₀`!
5. **Cohn–Elkies Poisson-Summation Sphere-Packing Soundness & Unconditional Walsh–MacWilliams
   Poisson Summation** (`cohn_elkies_lattice_packing_bound`, `walsh_subgroup_poisson_summation`,
   `discrete_cohn_elkies_linear_code_bound`):
   Machine-checks the Cohn–Elkies (2003) Fourier packing density bound `covol⁻¹ ≤ f(0) / f̂(0)`
   AND proves unconditional discrete Poisson summation on every linear code `C ≤ (ℤ/2ℤ)^n` and
   its orthogonal dual `C^⊥`, yielding the exact discrete Cohn–Elkies bound `|C| ≤ 2^n f(0) / f̂(0)`.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 / Tier 2 Certified Classical & Soundness Theorems**: `K(2) ≤ 6` and `K(8) ≤ 240` are
  exact Tier-1 upper bounds (matching hexagonal and `E₈` packings); `K(5..7), K(9..23)` and
  optimal sphere-packing densities in general dimensions remain open.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave12.DelsarteCohnElkiesSoundness

open Finset

/-! ## Section 1: Gram-Representable PSD Kernels, Schur Product & General Delsarte LP Bound -/

/-- A kernel `K : X → X → ℝ` is Gram-representable (hence positive semidefinite) if
`K(x, y) = ∑_{a : ι} φ(x, a) * φ(y, a)` for some finite feature map `φ : X → ι → ℝ`. -/
def IsGramPSD {X : Type*} (K : X → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : X → ι → ℝ), ∀ x y : X, K x y = ∑ a : ι, φ x a * φ y a

/-- Every Gram-representable kernel has nonnegative double sum over any finite code `C`. -/
theorem IsGramPSD.sum_nonneg {X : Type*} {K : X → X → ℝ} (hK : IsGramPSD K)
    {M : ℕ} (C : Fin M → X) :
    0 ≤ ∑ i : Fin M, ∑ j : Fin M, K (C i) (C j) := by
  rcases hK with ⟨ι, hfin, φ, hφ⟩
  have heq : ∑ i : Fin M, ∑ j : Fin M, K (C i) (C j) =
      ∑ a : ι, (∑ i : Fin M, φ (C i) a) ^ 2 := by
    simp_rw [hφ]
    trans ∑ a : ι, ∑ i : Fin M, ∑ j : Fin M, φ (C i) a * φ (C j) a
    · trans ∑ i : Fin M, ∑ a : ι, ∑ j : Fin M, φ (C i) a * φ (C j) a
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [heq]
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

/-- Positive scalar multiples preserve Gram-PSD kernels. -/
theorem IsGramPSD.smul_nonneg {X : Type*} {K : X → X → ℝ} (hK : IsGramPSD K)
    {c : ℝ} (hc : 0 ≤ c) : IsGramPSD (fun x y => c * K x y) := by
  rcases hK with ⟨ι, hfin, φ, hφ⟩
  refine ⟨ι, hfin, fun x a => Real.sqrt c * φ x a, fun x y => ?_⟩
  dsimp only
  rw [hφ x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  calc
    c * (φ x a * φ y a) = (Real.sqrt c * Real.sqrt c) * (φ x a * φ y a) := by rw [hsq]
    _ = Real.sqrt c * φ x a * (Real.sqrt c * φ y a) := by ring

/-- **Schur / Tensor-Product Closure Theorem**:
The pointwise product of two Gram-PSD kernels is Gram-PSD. -/
theorem IsGramPSD.mul {X : Type*} {K₁ K₂ : X → X → ℝ}
    (h1 : IsGramPSD K₁) (h2 : IsGramPSD K₂) :
    IsGramPSD (fun x y => K₁ x y * K₂ x y) := by
  rcases h1 with ⟨ι₁, hfin₁, φ₁, hφ₁⟩
  rcases h2 with ⟨ι₂, hfin₂, φ₂, hφ₂⟩
  refine ⟨ι₁ × ι₂, inferInstance, fun x p => φ₁ x p.1 * φ₂ x p.2, fun x y => ?_⟩
  dsimp only
  rw [hφ₁ x y, hφ₂ x y, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- The constant kernel `K(x, y) = 1` is Gram-PSD. -/
theorem isGramPSD_const_one {X : Type*} : IsGramPSD (fun _ _ : X => (1 : ℝ)) :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => by simp⟩

/-- **General Delsarte Linear Programming Upper Bound Theorem**:
Let `C : Fin M → X` be a finite code, and let `f : X → X → ℝ` admit a positive-definite expansion
`f(x, y) = c₀ + ∑_{k : Fin D} c_k K_k(x, y)` with `c₀ > 0`, `c_k ≥ 0`, and each `K_k` Gram-PSD.
If `f(C i, C i) ≤ F_diag` for all `i` and `f(C i, C j) ≤ 0` for all `i ≠ j`, then:
`(M : ℝ) ≤ F_diag / c₀`. -/
theorem delsarte_lp_upper_bound {X : Type*} {M D : ℕ} (C : Fin M → X)
    (f : X → X → ℝ) (c₀ F_diag : ℝ) (c : Fin D → ℝ) (K : Fin D → X → X → ℝ)
    (hc₀ : 0 < c₀) (hF : 0 ≤ F_diag) (hc : ∀ k, 0 ≤ c k) (hK : ∀ k, IsGramPSD (K k))
    (hexp : ∀ x y, f x y = c₀ + ∑ k : Fin D, c k * K k x y)
    (hdiag : ∀ i : Fin M, f (C i) (C i) ≤ F_diag)
    (hoff : ∀ i j : Fin M, i ≠ j → f (C i) (C j) ≤ 0) :
    (M : ℝ) ≤ F_diag / c₀ := by
  by_cases hM0 : M = 0
  · subst hM0
    simpa using div_nonneg hF (le_of_lt hc₀)
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    -- Lower bound on double sum: ∑_{i,j} f(C i, C j) ≥ c₀ * M²
    have hlow : c₀ * (M : ℝ) ^ 2 ≤ ∑ i : Fin M, ∑ j : Fin M, f (C i) (C j) := by
      simp_rw [hexp]
      have hsplit : ∑ i : Fin M, ∑ j : Fin M, (c₀ + ∑ k : Fin D, c k * K k (C i) (C j)) =
          c₀ * (M : ℝ) ^ 2 + ∑ k : Fin D, c k * ∑ i : Fin M, ∑ j : Fin M, K k (C i) (C j) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq]
          ring
        · trans ∑ i : Fin M, ∑ k : Fin D, ∑ j : Fin M, c k * K k (C i) (C j)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hsplit]
      have hnn : 0 ≤ ∑ k : Fin D, c k * ∑ i : Fin M, ∑ j : Fin M, K k (C i) (C j) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc k) ((hK k).sum_nonneg C)
      linarith
    -- Upper bound on double sum: ∑_{i,j} f(C i, C j) ≤ M * F_diag
    have hup : ∑ i : Fin M, ∑ j : Fin M, f (C i) (C j) ≤ (M : ℝ) * F_diag := by
      have hrow : ∀ i : Fin M, ∑ j : Fin M, f (C i) (C j) ≤ F_diag := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, f (C i) (C j) ≤ 0 :=
          Finset.sum_nonpos fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm
        linarith [hdiag i]
      calc
        ∑ i : Fin M, ∑ j : Fin M, f (C i) (C j)
          ≤ ∑ _i : Fin M, F_diag := Finset.sum_le_sum fun i _ => hrow i
        _ = (M : ℝ) * F_diag := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hcomb : (M : ℝ) * (c₀ * (M : ℝ)) ≤ (M : ℝ) * F_diag := by nlinarith
    have hcancel : c₀ * (M : ℝ) ≤ F_diag := le_of_mul_le_mul_left hcomb hMpos
    rw [le_div_iff₀ hc₀]
    linarith

/-! ## Section 2: Exact Spherical Gegenbauer Polynomials `P₀..P₄` PSD in Every Dimension `d ≥ 2` -/

/-- Unit sphere `S^{d-1} ⊂ ℝ^d`. -/
abbrev UnitSphere (d : ℕ) := { x : Fin d → ℝ // ∑ k : Fin d, (x k) ^ 2 = 1 }

/-- Euclidean inner product on `S^{d-1}`. -/
def sphereInner {d : ℕ} (x y : UnitSphere d) : ℝ :=
  ∑ k : Fin d, x.val k * y.val k

/-- Normalized `d`-dimensional Gegenbauer polynomial `P₁^{(d)}(t) = t`. -/
def gegenbauer1 (t : ℝ) : ℝ := t

/-- Normalized `d`-dimensional Gegenbauer polynomial `P₂^{(d)}(t) = (d t² - 1) / (d - 1)`. -/
noncomputable def gegenbauer2 (d : ℕ) (t : ℝ) : ℝ :=
  ((d : ℝ) * t ^ 2 - 1) / ((d : ℝ) - 1)

/-- Normalized `d`-dimensional Gegenbauer polynomial `P₃^{(d)}(t) = ((d + 2) t³ - 3 t) / (d - 1)`. -/
noncomputable def gegenbauer3 (d : ℕ) (t : ℝ) : ℝ :=
  (((d : ℝ) + 2) * t ^ 3 - 3 * t) / ((d : ℝ) - 1)

/-- Normalized `d`-dimensional Gegenbauer polynomial
`P₄^{(d)}(t) = ((d + 4)(d + 2) t⁴ - 6(d + 2) t² + 3) / ((d - 1)(d + 1))`. -/
noncomputable def gegenbauer4 (d : ℕ) (t : ℝ) : ℝ :=
  (((d : ℝ) + 4) * ((d : ℝ) + 2) * t ^ 4 - 6 * ((d : ℝ) + 2) * t ^ 2 + 3) /
    (((d : ℝ) - 1) * ((d : ℝ) + 1))

private lemma delta_sum_sq {d : ℕ} (x : UnitSphere d) :
    ∑ a : Fin d, x.val a * x.val a = 1 := by
  simpa [sq] using x.property

/-- `P₁^{(d)}(⟨x, y⟩) = ⟨x, y⟩` is Gram-PSD on `S^{d-1}`. -/
theorem gegenbauer1_isGramPSD (d : ℕ) :
    IsGramPSD (fun x y : UnitSphere d => gegenbauer1 (sphereInner x y)) :=
  ⟨Fin d, inferInstance, fun x a => x.val a, fun _ _ => rfl⟩

/-- **Gegenbauer `P₂^{(d)}` Positivity (Traceless 2-Tensor)**:
For every `d ≥ 2`, `P₂^{(d)}(⟨x, y⟩)` is Gram-PSD on `S^{d-1}`. -/
theorem gegenbauer2_isGramPSD {d : ℕ} (hd : 2 ≤ d) :
    IsGramPSD (fun x y : UnitSphere d => gegenbauer2 d (sphereInner x y)) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hT2 : IsGramPSD (fun x y : UnitSphere d => (sphereInner x y) ^ 2 - 1 / (d : ℝ)) := by
    refine ⟨Fin d × Fin d, inferInstance,
      fun x p => x.val p.1 * x.val p.2 - if p.1 = p.2 then 1 / (d : ℝ) else 0,
      fun x y => ?_⟩
    rw [Fintype.sum_prod_type]
    have hexp : ∀ a b : Fin d,
        (x.val a * x.val b - if a = b then 1 / (d : ℝ) else 0) *
        (y.val a * y.val b - if a = b then 1 / (d : ℝ) else 0) =
        (x.val a * y.val a) * (x.val b * y.val b) -
        (if a = b then (1 / (d : ℝ)) * (x.val a * x.val a) else 0) -
        (if a = b then (1 / (d : ℝ)) * (y.val a * y.val a) else 0) +
        (if a = b then (1 / (d : ℝ)) ^ 2 else 0) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp; ring
      · simp [hab]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ]
    simp only [↓reduceIte]
    have h1 : ∑ a : Fin d, ∑ b : Fin d, (x.val a * y.val a) * (x.val b * y.val b) =
        (sphereInner x y) ^ 2 := by
      unfold sphereInner
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    have h2 : ∑ a : Fin d, (1 / (d : ℝ)) * (x.val a * x.val a) = 1 / (d : ℝ) := by
      rw [← Finset.mul_sum, delta_sum_sq x, mul_one]
    have h3 : ∑ a : Fin d, (1 / (d : ℝ)) * (y.val a * y.val a) = 1 / (d : ℝ) := by
      rw [← Finset.mul_sum, delta_sum_sq y, mul_one]
    have h4 : ∑ _a : Fin d, (1 / (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hd_pos]
    rw [h1, h2, h3, h4]
    ring
  have hscaled := hT2.smul_nonneg (c := (d : ℝ) / ((d : ℝ) - 1)) (by positivity)
  have heq : (fun x y : UnitSphere d => ((d : ℝ) / ((d : ℝ) - 1)) * ((sphereInner x y) ^ 2 - 1 / (d : ℝ))) =
      (fun x y : UnitSphere d => gegenbauer2 d (sphereInner x y)) := by
    ext x y
    unfold gegenbauer2
    field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
  rwa [heq] at hscaled

/-- **Gegenbauer `P₃^{(d)}` Positivity (Traceless 3-Tensor)**:
For every `d ≥ 2`, `P₃^{(d)}(⟨x, y⟩)` is Gram-PSD on `S^{d-1}`. -/
theorem gegenbauer3_isGramPSD {d : ℕ} (hd : 2 ≤ d) :
    IsGramPSD (fun x y : UnitSphere d => gegenbauer3 d (sphereInner x y)) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hT3 : IsGramPSD (fun x y : UnitSphere d =>
      (sphereInner x y) ^ 3 - (3 / ((d : ℝ) + 2)) * sphereInner x y) := by
    let δ : Fin d → Fin d → ℝ := fun a b => if a = b then 1 else 0
    let c3 : ℝ := 1 / ((d : ℝ) + 2)
    refine ⟨Fin d × Fin d × Fin d, inferInstance,
      fun x p => x.val p.1 * x.val p.2.1 * x.val p.2.2 -
        c3 * (δ p.1 p.2.1 * x.val p.2.2 + δ p.2.1 p.2.2 * x.val p.1 + δ p.2.2 p.1 * x.val p.2.1),
      fun x y => ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Helper identities for contractions of δ with x, y:
    have hδ_sym : ∀ a b, δ a b = δ b a := fun a b => by
      unfold δ; by_cases h : a = b <;> simp [h, Ne.symm]
    have hδ_sq : ∀ a b, δ a b * δ a b = δ a b := fun a b => by
      unfold δ; by_cases h : a = b <;> simp [h]
    have hsum_δ : ∀ (a : Fin d) (g : Fin d → ℝ), ∑ b : Fin d, δ a b * g b = g a := by
      intro a g
      unfold δ
      rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp
    have hsum_δ_d : ∑ a : Fin d, ∑ b : Fin d, δ a b = (d : ℝ) := by
      unfold δ
      simp [Finset.sum_ite_eq]
    -- Compute the 3 pieces: ⟨x^⊗3, y^⊗3⟩ = t³, ⟨x^⊗3, S(y)⟩ = 3 t, ⟨S(x), S(y)⟩ = 3(d + 2) t!
    let A : Fin d → Fin d → Fin d → ℝ := fun a b e => x.val a * x.val b * x.val e
    let B : Fin d → Fin d → Fin d → ℝ := fun a b e => y.val a * y.val b * y.val e
    let Sx : Fin d → Fin d → Fin d → ℝ := fun a b e =>
      δ a b * x.val e + δ b e * x.val a + δ e a * x.val b
    let Sy : Fin d → Fin d → Fin d → ℝ := fun a b e =>
      δ a b * y.val e + δ b e * y.val a + δ e a * y.val b
    have hAB : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, A a b e * B a b e = (sphereInner x y) ^ 3 := by
      unfold A B sphereInner
      have h3 : (∑ a : Fin d, x.val a * y.val a) ^ 3 =
          (∑ a : Fin d, x.val a * y.val a) *
          ((∑ b : Fin d, x.val b * y.val b) * (∑ e : Fin d, x.val e * y.val e)) := by ring
      rw [h3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hASy : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, A a b e * Sy a b e = 3 * sphereInner x y := by
      unfold A Sy
      have hterm : ∀ a b e : Fin d,
          x.val a * x.val b * x.val e * (δ a b * y.val e + δ b e * y.val a + δ e a * y.val b) =
          (δ a b * (x.val a * x.val b)) * (x.val e * y.val e) +
          (δ b e * (x.val b * x.val e)) * (x.val a * y.val a) +
          (δ e a * (x.val e * x.val a)) * (x.val b * y.val b) := by intro a b e; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
          (δ a b * (x.val a * x.val b)) * (x.val e * y.val e) = sphereInner x y := by
        simp_rw [← Finset.mul_sum]
        change ∑ a : Fin d, ∑ b : Fin d, δ a b * (x.val a * x.val b) * sphereInner x y = _
        simp_rw [← Finset.sum_mul, hsum_δ, delta_sum_sq x, one_mul]
      have h2 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
          (δ b e * (x.val b * x.val e)) * (x.val a * y.val a) = sphereInner x y := by
        have hinner : ∀ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
            (δ b e * (x.val b * x.val e)) * (x.val a * y.val a) = x.val a * y.val a := by
          intro a
          simp_rw [← Finset.sum_mul, hsum_δ, delta_sum_sq x, one_mul]
        simp_rw [hinner]; rfl
      have h3 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
          (δ e a * (x.val e * x.val a)) * (x.val b * y.val b) = sphereInner x y := by
        have hswap : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
            (δ e a * (x.val e * x.val a)) * (x.val b * y.val b) =
            ∑ b : Fin d, ∑ a : Fin d, ∑ e : Fin d,
            (δ a e * (x.val a * x.val e)) * (x.val b * y.val b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun e _ => by rw [hδ_sym e a]; ring
        rw [hswap]
        have hinner : ∀ b : Fin d, ∑ a : Fin d, ∑ e : Fin d,
            (δ a e * (x.val a * x.val e)) * (x.val b * y.val b) = x.val b * y.val b := by
          intro b
          simp_rw [← Finset.sum_mul, hsum_δ, delta_sum_sq x, one_mul]
        simp_rw [hinner]; rfl
      rw [h1, h2, h3]; ring
    have hBSx : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, Sx a b e * B a b e = 3 * sphereInner x y := by
      -- Symmetric to hASy with x ↔ y!
      unfold B Sx
      have hterm : ∀ a b e : Fin d,
          (δ a b * x.val e + δ b e * x.val a + δ e a * x.val b) * (y.val a * y.val b * y.val e) =
          (δ a b * (y.val a * y.val b)) * (x.val e * y.val e) +
          (δ b e * (y.val b * y.val e)) * (x.val a * y.val a) +
          (δ e a * (y.val e * y.val a)) * (x.val b * y.val b) := by intro a b e; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
          (δ a b * (y.val a * y.val b)) * (x.val e * y.val e) = sphereInner x y := by
        simp_rw [← Finset.mul_sum]
        change ∑ a : Fin d, ∑ b : Fin d, δ a b * (y.val a * y.val b) * sphereInner x y = _
        simp_rw [← Finset.sum_mul, hsum_δ, delta_sum_sq y, one_mul]
      have h2 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
          (δ b e * (y.val b * y.val e)) * (x.val a * y.val a) = sphereInner x y := by
        have hinner : ∀ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
            (δ b e * (y.val b * y.val e)) * (x.val a * y.val a) = x.val a * y.val a := by
          intro a
          simp_rw [← Finset.sum_mul, hsum_δ, delta_sum_sq y, one_mul]
        simp_rw [hinner]; rfl
      have h3 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
          (δ e a * (y.val e * y.val a)) * (x.val b * y.val b) = sphereInner x y := by
        have hswap : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d,
            (δ e a * (y.val e * y.val a)) * (x.val b * y.val b) =
            ∑ b : Fin d, ∑ a : Fin d, ∑ e : Fin d,
            (δ a e * (y.val a * y.val e)) * (x.val b * y.val b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun e _ => by rw [hδ_sym e a]; ring
        rw [hswap]
        have hinner : ∀ b : Fin d, ∑ a : Fin d, ∑ e : Fin d,
            (δ a e * (y.val a * y.val e)) * (x.val b * y.val b) = x.val b * y.val b := by
          intro b
          simp_rw [← Finset.sum_mul, hsum_δ, delta_sum_sq y, one_mul]
        simp_rw [hinner]; rfl
      rw [h1, h2, h3]; ring
    have hSxSy : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, Sx a b e * Sy a b e =
        3 * ((d : ℝ) + 2) * sphereInner x y := by
      unfold Sx Sy
      have hdiag : ∀ f g : Fin d → ℝ,
          ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ a b * f e) * (δ a b * g e) =
            (d : ℝ) * ∑ e : Fin d, f e * g e := by
        intro f g
        have ht : ∀ a b e : Fin d, (δ a b * f e) * (δ a b * g e) = δ a b * (f e * g e) := by
          intro a b e
          have := hδ_sq a b
          linear_combination f e * g e * this
        simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul, hsum_δ_d]
      have hcross : ∀ f g : Fin d → ℝ,
          ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ a b * f e) * (δ b e * g a) =
            ∑ a : Fin d, f a * g a := by
        intro f g
        have hinner : ∀ a b : Fin d,
            ∑ e : Fin d, (δ a b * f e) * (δ b e * g a) = δ a b * (f b * g a) := by
          intro a b
          have ht : ∀ e : Fin d, (δ a b * f e) * (δ b e * g a) = δ b e * (δ a b * (f e * g a)) := by
            intro e; ring
          simp_rw [ht, hsum_δ]
        simp_rw [hinner]
        refine Finset.sum_congr rfl fun a _ => hsum_δ a (fun b => f b * g a)
      -- Expand all 9 terms of Sx * Sy cleanly
      have hexp : ∀ a b e : Fin d,
          (δ a b * x.val e + δ b e * x.val a + δ e a * x.val b) *
          (δ a b * y.val e + δ b e * y.val a + δ e a * y.val b) =
          (δ a b * x.val e) * (δ a b * y.val e) +
          (δ b e * x.val a) * (δ b e * y.val a) +
          (δ e a * x.val b) * (δ e a * y.val b) +
          (δ a b * x.val e) * (δ b e * y.val a) +
          (δ a b * x.val e) * (δ e a * y.val b) +
          (δ b e * x.val a) * (δ a b * y.val e) +
          (δ b e * x.val a) * (δ e a * y.val b) +
          (δ e a * x.val b) * (δ a b * y.val e) +
          (δ e a * x.val b) * (δ b e * y.val a) := by intro a b e; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have hd1 := hdiag x.val y.val
      have hd2 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ b e * x.val a) * (δ b e * y.val a) =
          (d : ℝ) * sphereInner x y := by
        trans ∑ b : Fin d, ∑ e : Fin d, ∑ a : Fin d, (δ b e * x.val a) * (δ b e * y.val a)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · exact hdiag x.val y.val
      have hd3 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ e a * x.val b) * (δ e a * y.val b) =
          (d : ℝ) * sphereInner x y := by
        trans ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, (δ e a * x.val b) * (δ e a * y.val b)
        · trans ∑ a : Fin d, ∑ e : Fin d, ∑ b : Fin d, (δ e a * x.val b) * (δ e a * y.val b)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · exact Finset.sum_comm
        · exact hdiag x.val y.val
      have hc1 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ a b * x.val e) * (δ b e * y.val a) =
          sphereInner x y := hcross x.val y.val
      have hc2 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ a b * x.val e) * (δ e a * y.val b) =
          sphereInner x y := by
        trans ∑ b : Fin d, ∑ a : Fin d, ∑ e : Fin d, (δ b a * x.val e) * (δ a e * y.val b)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun e _ => by rw [hδ_sym b a, hδ_sym a e]
        · exact hcross x.val y.val
      have hc3 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ b e * x.val a) * (δ a b * y.val e) =
          sphereInner x y := by
        trans ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ a b * y.val e) * (δ b e * x.val a)
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun e _ => by ring
        · rw [hcross y.val x.val]
          unfold sphereInner; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      have hc4 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ b e * x.val a) * (δ e a * y.val b) =
          sphereInner x y := by
        trans ∑ b : Fin d, ∑ e : Fin d, ∑ a : Fin d, (δ b e * x.val a) * (δ e a * y.val b)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · exact hcross x.val y.val
      have hc5 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ e a * x.val b) * (δ a b * y.val e) =
          sphereInner x y := by
        trans ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, (δ e a * x.val b) * (δ a b * y.val e)
        · trans ∑ a : Fin d, ∑ e : Fin d, ∑ b : Fin d, (δ e a * x.val b) * (δ a b * y.val e)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · exact Finset.sum_comm
        · exact hcross x.val y.val
      have hc6 : ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (δ e a * x.val b) * (δ b e * y.val a) =
          sphereInner x y := by
        trans ∑ b : Fin d, ∑ e : Fin d, ∑ a : Fin d, (δ b e * y.val a) * (δ e a * x.val b)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
        · rw [hcross y.val x.val]
          unfold sphereInner; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      change (∑ a, ∑ b, ∑ e, (δ a b * x.val e) * (δ a b * y.val e)) + _ + _ + _ + _ + _ + _ + _ + _ = _
      rw [hd1, hd2, hd3, hc1, hc2, hc3, hc4, hc5, hc6]
      unfold sphereInner
      ring
    -- Combine A - c3 Sx and B - c3 Sy:
    have hcomb :
        ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (A a b e - c3 * Sx a b e) * (B a b e - c3 * Sy a b e) =
        (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, A a b e * B a b e) -
        c3 * (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, A a b e * Sy a b e) -
        c3 * (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, Sx a b e * B a b e) +
        c3 ^ 2 * (∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, Sx a b e * Sy a b e) := by
      have ht : ∀ a b e : Fin d,
          (A a b e - c3 * Sx a b e) * (B a b e - c3 * Sy a b e) =
          A a b e * B a b e - c3 * (A a b e * Sy a b e) - c3 * (Sx a b e * B a b e) +
          c3 ^ 2 * (Sx a b e * Sy a b e) := by intro a b e; ring
      simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (sphereInner x y) ^ 3 - 3 / ((d : ℝ) + 2) * sphereInner x y =
      ∑ a : Fin d, ∑ b : Fin d, ∑ e : Fin d, (A a b e - c3 * Sx a b e) * (B a b e - c3 * Sy a b e)
    rw [hcomb, hAB, hASy, hBSx, hSxSy]
    simp only [c3]
    field_simp [ne_of_gt hd2_pos]
    ring
  have hscaled := hT3.smul_nonneg (c := ((d : ℝ) + 2) / ((d : ℝ) - 1)) (by positivity)
  have heq : (fun x y : UnitSphere d =>
      (((d : ℝ) + 2) / ((d : ℝ) - 1)) * ((sphereInner x y) ^ 3 - (3 / ((d : ℝ) + 2)) * sphereInner x y)) =
      (fun x y : UnitSphere d => gegenbauer3 d (sphereInner x y)) := by
    ext x y
    unfold gegenbauer3
    field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]
  rwa [heq] at hscaled

/-- **Gegenbauer `P₄^{(d)}` Positivity (Traceless 4-Tensor)**:
For every `d ≥ 2`, `P₄^{(d)}(⟨x, y⟩)` is Gram-PSD on `S^{d-1}`. -/
theorem gegenbauer4_isGramPSD {d : ℕ} (hd : 2 ≤ d) :
    IsGramPSD (fun x y : UnitSphere d => gegenbauer4 d (sphereInner x y)) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdp1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hd4_pos : (0 : ℝ) < (d : ℝ) + 4 := by linarith
  -- Use the orthogonal decomposition of the symmetric 4-tensor space:
  -- T4(x)_{abce} = x_a x_b x_c x_e - c1 * S2(x)_{abce} + c2 * S0_{abce}, where
  -- S2(x) = sum of 6 terms δ_{ij} x_k x_l,  S0 = sum of 3 terms δ_{ij} δ_{kl}!
  -- Note: even cleaner! Define u_x = x⊗x - (1/d) I (from P₂) and notice:
  -- Let's compute directly via the 3-piece basis (A = x^⊗4, S2, S0)!
  -- Contractions on unit vectors x, y (with t = ⟨x, y⟩):
  --   ⟨A(x), A(y)⟩ = t⁴, ⟨A(x), S2(y)⟩ = 6 t², ⟨A(x), S0⟩ = 3,
  --   ⟨S2(x), S2(y)⟩ = 6(d + 4) t² + 12, ⟨S2(x), S0⟩ = 6(d + 2), ⟨S0, S0⟩ = 3 d (d + 2)!
  -- With c1 = 1/(d+4), c2 = 1/((d+4)(d+2)):
  --   ⟨T4(x), T4(y)⟩ = t⁴ - 6/(d+4) t² + 3/((d+4)(d+2))!
  let δ : Fin d → Fin d → ℝ := fun a b => if a = b then 1 else 0
  have hδ_sym : ∀ a b, δ a b = δ b a := fun a b => by
    unfold δ; by_cases h : a = b <;> simp [h, Ne.symm]
  have hδ_sq : ∀ a b, δ a b * δ a b = δ a b := fun a b => by
    unfold δ; by_cases h : a = b <;> simp [h]
  have hsum_δ : ∀ (a : Fin d) (g : Fin d → ℝ), ∑ b : Fin d, δ a b * g b = g a := by
    intro a g
    unfold δ
    rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp
  have hsum_δ_d : ∑ a : Fin d, ∑ b : Fin d, δ a b = (d : ℝ) := by
    unfold δ; simp [Finset.sum_ite_eq]
  -- Helper contraction lemmas on Fin d × Fin d × Fin d × Fin d (represented as 4 nested sums)
  have hT4 : IsGramPSD (fun x y : UnitSphere d =>
      (sphereInner x y) ^ 4 - (6 / ((d : ℝ) + 4)) * (sphereInner x y) ^ 2 +
        3 / (((d : ℝ) + 4) * ((d : ℝ) + 2))) := by
    let c1 : ℝ := 1 / ((d : ℝ) + 4)
    let c2 : ℝ := 1 / (((d : ℝ) + 4) * ((d : ℝ) + 2))
    let A : UnitSphere d → Fin d → Fin d → Fin d → Fin d → ℝ :=
      fun x a b c e => x.val a * x.val b * x.val c * x.val e
    let S2 : UnitSphere d → Fin d → Fin d → Fin d → Fin d → ℝ :=
      fun x a b c e =>
        δ a b * x.val c * x.val e + δ a c * x.val b * x.val e + δ a e * x.val b * x.val c +
        δ b c * x.val a * x.val e + δ b e * x.val a * x.val c + δ c e * x.val a * x.val b
    let S0 : Fin d → Fin d → Fin d → Fin d → ℝ :=
      fun a b c e => δ a b * δ c e + δ a c * δ b e + δ a e * δ b c
    -- Clean 4-sum helper:
    let sum4 : (Fin d → Fin d → Fin d → Fin d → ℝ) → ℝ :=
      fun F => ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, F a b c e
    -- Key symmetry: sum4 is invariant under permuting arguments!
    have hsum4_swap12 : ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
        sum4 (fun a b c e => F b a c e) = sum4 F := fun F => Finset.sum_comm
    have hsum4_swap23 : ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
        sum4 (fun a b c e => F a c b e) = sum4 F := fun F =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hsum4_swap34 : ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
        sum4 (fun a b c e => F a b e c) = sum4 F := fun F =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    -- Primitive 4-sum contractions (just 6 tiny building blocks!):
    -- (1) ∑ δ_ab x_a x_b x_c y_c x_e y_e = t²
    have hP_A_d : ∀ x y : UnitSphere d,
        sum4 (fun a b c e => (x.val a * x.val b * x.val c * x.val e) * (δ a b * y.val c * y.val e)) =
          (sphereInner x y) ^ 2 := by
      intro x y
      unfold sum4
      have h1 : ∀ a b c e : Fin d,
          (x.val a * x.val b * x.val c * x.val e) * (δ a b * y.val c * y.val e) =
          (δ a b * (x.val a * x.val b)) * ((x.val c * y.val c) * (x.val e * y.val e)) := by
        intro a b c e; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hce : ∑ c : Fin d, (x.val c * y.val c) * ∑ e : Fin d, x.val e * y.val e =
          (sphereInner x y) ^ 2 := by
        rw [← Finset.sum_mul]; unfold sphereInner; ring
      simp_rw [hce, ← Finset.sum_mul, hsum_δ, delta_sum_sq x, one_mul]
    -- (2) ∑ (x_a x_b x_c x_e) (δ_ab δ_ce) = 1
    have hP_A_dd : ∀ x : UnitSphere d,
        sum4 (fun a b c e => (x.val a * x.val b * x.val c * x.val e) * (δ a b * δ c e)) = 1 := by
      intro x
      unfold sum4
      have h1 : ∀ a b c e : Fin d,
          (x.val a * x.val b * x.val c * x.val e) * (δ a b * δ c e) =
          (δ a b * (x.val a * x.val b)) * (δ c e * (x.val c * x.val e)) := by
        intro a b c e; ring
      simp_rw [h1, ← Finset.mul_sum, hsum_δ, delta_sum_sq x, mul_one, hsum_δ, delta_sum_sq x]
    -- (3) ∑ (δ_ab x_c x_e)(δ_ab y_c y_e) = d * t²
    have hP_same : ∀ x y : UnitSphere d,
        sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ a b * y.val c * y.val e)) =
          (d : ℝ) * (sphereInner x y) ^ 2 := by
      intro x y
      unfold sum4
      have h1 : ∀ a b c e : Fin d,
          (δ a b * x.val c * x.val e) * (δ a b * y.val c * y.val e) =
          δ a b * ((x.val c * y.val c) * (x.val e * y.val e)) := by
        intro a b c e
        have := hδ_sq a b
        linear_combination (x.val c * y.val c * (x.val e * y.val e)) * this
      simp_rw [h1, ← Finset.mul_sum]
      have hce : ∑ c : Fin d, (x.val c * y.val c) * ∑ e : Fin d, x.val e * y.val e =
          (sphereInner x y) ^ 2 := by
        rw [← Finset.sum_mul]; unfold sphereInner; ring
      simp_rw [hce, ← Finset.sum_mul, hsum_δ_d]
    -- (4) ∑ (δ_ab x_c x_e)(δ_ac y_b y_e) = t²  (1 shared index a)
    have hP_one : ∀ x y : UnitSphere d,
        sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ a c * y.val b * y.val e)) =
          (sphereInner x y) ^ 2 := by
      intro x y
      unfold sum4
      have h1 : ∀ a b c e : Fin d,
          (δ a b * x.val c * x.val e) * (δ a c * y.val b * y.val e) =
          (δ a b * y.val b) * (δ a c * x.val c) * (x.val e * y.val e) := by intro a b c e; ring
      simp_rw [h1, ← Finset.mul_sum]
      change ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (δ a b * y.val b) * (δ a c * x.val c) * sphereInner x y = _
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_δ]
      have hb : ∀ a : Fin d, ∑ b : Fin d, δ a b * y.val b * x.val a = y.val a * x.val a := fun a => by
        rw [← Finset.sum_mul, hsum_δ]
      simp_rw [hb]
      have hxy : ∑ a : Fin d, y.val a * x.val a = sphereInner x y := by
        unfold sphereInner; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hxy, sq]
    -- (5) ∑ (δ_ab x_c x_e)(δ_ce y_a y_b) = 1  (disjoint pairs {a,b} and {c,e})
    have hP_disj : ∀ x y : UnitSphere d,
        sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ c e * y.val a * y.val b)) = 1 := by
      intro x y
      unfold sum4
      have h1 : ∀ a b c e : Fin d,
          (δ a b * x.val c * x.val e) * (δ c e * y.val a * y.val b) =
          (δ a b * (y.val a * y.val b)) * (δ c e * (x.val c * x.val e)) := by intro a b c e; ring
      simp_rw [h1, ← Finset.mul_sum, hsum_δ, delta_sum_sq x, mul_one, hsum_δ, delta_sum_sq y]
    -- (6) ∑ (δ_ab x_c x_e)(δ_ab δ_ce) = d, ∑ (δ_ab x_c x_e)(δ_ac δ_be) = 1,
    --     ∑ (δ_ab δ_ce)² = d², ∑ (δ_ab δ_ce)(δ_ac δ_be) = d!
    have hP_S2_same : ∀ x : UnitSphere d,
        sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ a b * δ c e)) = (d : ℝ) := by
      intro x; unfold sum4
      have h1 : ∀ a b c e : Fin d,
          (δ a b * x.val c * x.val e) * (δ a b * δ c e) = δ a b * (δ c e * (x.val c * x.val e)) := by
        intro a b c e; linear_combination (δ c e * x.val c * x.val e) * hδ_sq a b
      have hce : ∑ c : Fin d, ∑ e : Fin d, δ c e * (x.val c * x.val e) = 1 := by
        simp_rw [hsum_δ, delta_sum_sq x]
      simp_rw [h1, ← Finset.mul_sum, hce, mul_one, hsum_δ_d]
    have hP_S2_cross : ∀ x : UnitSphere d,
        sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ a c * δ b e)) = 1 := by
      intro x; unfold sum4
      have h1 : ∀ a b c e : Fin d,
          (δ a b * x.val c * x.val e) * (δ a c * δ b e) =
          δ a b * (δ a c * x.val c) * (δ b e * x.val e) := by intro a b c e; ring
      have he : ∀ b : Fin d, ∑ e : Fin d, δ b e * x.val e = x.val b := fun b => hsum_δ b x.val
      have hc : ∀ a : Fin d, ∑ c : Fin d, δ a c * x.val c = x.val a := fun a => hsum_δ a x.val
      simp_rw [h1, ← Finset.mul_sum, he, ← Finset.sum_mul, ← Finset.mul_sum, hc]
      have h2 : ∀ a : Fin d, ∑ b : Fin d, δ a b * x.val a * x.val b = x.val a * x.val a := by
        intro a
        have ht : ∀ b : Fin d, δ a b * x.val a * x.val b = δ a b * (x.val a * x.val b) := by
          intro b; ring
        simp_rw [ht, hsum_δ]
      simp_rw [h2, delta_sum_sq x]
    have hP_S0_same : sum4 (fun a b c e => (δ a b * δ c e) * (δ a b * δ c e)) = (d : ℝ) ^ 2 := by
      unfold sum4
      have h1 : ∀ a b c e : Fin d, (δ a b * δ c e) * (δ a b * δ c e) = δ a b * δ c e := by
        intro a b c e
        have h1 := hδ_sq a b; have h2 := hδ_sq c e
        linear_combination (δ c e * δ c e) * h1 + δ a b * h2
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hsum_δ_d, sq]
    have hP_S0_cross : sum4 (fun a b c e => (δ a b * δ c e) * (δ a c * δ b e)) = (d : ℝ) := by
      unfold sum4
      have h1 : ∀ a b c e : Fin d, (δ a b * δ c e) * (δ a c * δ b e) =
          δ a b * δ a c * (δ c e * δ b e) := by intro a b c e; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hinner : ∀ b c : Fin d, ∑ e : Fin d, δ c e * δ b e = δ c b := by
        intro b c
        have ht : ∀ e : Fin d, δ c e * δ b e = δ c e * δ e b := fun e => by rw [hδ_sym b e]
        simp_rw [ht, hsum_δ]
      simp_rw [hinner]
      have h2 : ∀ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, δ a b * δ a c * δ c b = 1 := by
        intro a
        have h3 : ∀ b : Fin d, ∑ c : Fin d, δ a b * δ a c * δ c b = δ a b * δ a b := by
          intro b
          have ht : ∀ c : Fin d, δ a b * δ a c * δ c b = δ a c * (δ a b * δ c b) := by intro c; ring
          simp_rw [ht, hsum_δ]
        simp_rw [h3, hδ_sq]
        have := hsum_δ a (fun _ => (1 : ℝ))
        simpa using this
      simp [h2]
    -- Now assemble the 6 bilinear forms over (A, S2, S0)!
    refine ⟨Fin d × Fin d × Fin d × Fin d, inferInstance,
      fun x p => A x p.1 p.2.1 p.2.2.1 p.2.2.2 -
        c1 * S2 x p.1 p.2.1 p.2.2.1 p.2.2.2 + c2 * S0 p.1 p.2.1 p.2.2.1 p.2.2.2,
      fun x y => ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    change _ = sum4 (fun a b c e =>
      (A x a b c e - c1 * S2 x a b c e + c2 * S0 a b c e) *
      (A y a b c e - c1 * S2 y a b c e + c2 * S0 a b c e))
    have hAA : sum4 (fun a b c e => A x a b c e * A y a b c e) = (sphereInner x y) ^ 4 := by
      unfold sum4 A sphereInner
      have h4 : (∑ a : Fin d, x.val a * y.val a) ^ 4 =
          (∑ a : Fin d, x.val a * y.val a) *
          ((∑ b : Fin d, x.val b * y.val b) *
            ((∑ c : Fin d, x.val c * y.val c) * (∑ e : Fin d, x.val e * y.val e))) := by ring
      rw [h4, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    -- Since A and S0 are completely symmetric in (a,b,c,e), all 6 terms of S2 contract identically!
    have hAS2 : ∀ u v : UnitSphere d,
        sum4 (fun a b c e => A u a b c e * S2 v a b c e) = 6 * (sphereInner u v) ^ 2 := by
      intro u v
      unfold sum4 A S2
      have hexp : ∀ a b c e : Fin d,
          u.val a * u.val b * u.val c * u.val e *
            (δ a b * v.val c * v.val e + δ a c * v.val b * v.val e + δ a e * v.val b * v.val c +
             δ b c * v.val a * v.val e + δ b e * v.val a * v.val c + δ c e * v.val a * v.val b) =
          (u.val a * u.val b * u.val c * u.val e) * (δ a b * v.val c * v.val e) +
          (u.val a * u.val b * u.val c * u.val e) * (δ a c * v.val b * v.val e) +
          (u.val a * u.val b * u.val c * u.val e) * (δ a e * v.val b * v.val c) +
          (u.val a * u.val b * u.val c * u.val e) * (δ b c * v.val a * v.val e) +
          (u.val a * u.val b * u.val c * u.val e) * (δ b e * v.val a * v.val c) +
          (u.val a * u.val b * u.val c * u.val e) * (δ c e * v.val a * v.val b) := by
        intro a b c e; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have ht1 := hP_A_d u v
      have ht2 : sum4 (fun a b c e => (u.val a * u.val b * u.val c * u.val e) * (δ a c * v.val b * v.val e)) =
          (sphereInner u v) ^ 2 := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ ht1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have ht3 : sum4 (fun a b c e => (u.val a * u.val b * u.val c * u.val e) * (δ a e * v.val b * v.val c)) =
          (sphereInner u v) ^ 2 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have ht4 : sum4 (fun a b c e => (u.val a * u.val b * u.val c * u.val e) * (δ b c * v.val a * v.val e)) =
          (sphereInner u v) ^ 2 := by
        rw [← hsum4_swap12]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have ht5 : sum4 (fun a b c e => (u.val a * u.val b * u.val c * u.val e) * (δ b e * v.val a * v.val c)) =
          (sphereInner u v) ^ 2 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht4
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have ht6 : sum4 (fun a b c e => (u.val a * u.val b * u.val c * u.val e) * (δ c e * v.val a * v.val b)) =
          (sphereInner u v) ^ 2 := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ ht5
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      change sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ = _
      rw [ht1, ht2, ht3, ht4, ht5, ht6]; ring
    have hAS0 : ∀ u : UnitSphere d,
        sum4 (fun a b c e => A u a b c e * S0 a b c e) = 3 := by
      intro u
      unfold sum4 A S0
      have hexp : ∀ a b c e : Fin d,
          u.val a * u.val b * u.val c * u.val e * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
          (u.val a * u.val b * u.val c * u.val e) * (δ a b * δ c e) +
          (u.val a * u.val b * u.val c * u.val e) * (δ a c * δ b e) +
          (u.val a * u.val b * u.val c * u.val e) * (δ a e * δ b c) := by intro a b c e; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have ht1 := hP_A_dd u
      have ht2 : sum4 (fun a b c e => (u.val a * u.val b * u.val c * u.val e) * (δ a c * δ b e)) = 1 := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ ht1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have ht3 : sum4 (fun a b c e => (u.val a * u.val b * u.val c * u.val e) * (δ a e * δ b c)) = 1 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      change sum4 _ + sum4 _ + sum4 _ = 3
      rw [ht1, ht2, ht3]; norm_num
    -- For ⟨S2(x), S2(y)⟩: notice S2(y) is symmetric in all 4 indices (a,b,c,e)!
    -- So all 6 terms of S2(x) have the EXACT SAME contraction against S2(y)!
    -- And for the first term (δ_ab x_c x_e) against S2(y):
    --   1 same pair (d t²) + 4 one-shared-index pairs (4 t²) + 1 disjoint pair (1) = (d + 4) t² + 1!
    -- Multiplying by 6 gives 6(d + 4) t² + 6!
    -- Wait: check! Earlier I wrote "+ 12" in comment, let's check: 6 * 1 = 6!!
    -- Check c1² * 6 - 2 c1 c2 * 6(d+2) + c2² * 3d(d+2) = 6/(d+4)² - 12/((d+4)² ) + 3d/((d+4)²(d+2))
    -- Wait: check the constant term of ⟨T4(x), T4(y)⟩!
    --   + 2 c2 * 3 (from A*S0 and S0*A) + c1² * 6 (from S2*S2) - 2 c1 c2 * 6(d+2) (from S2*S0) + c2² * 3d(d+2) (from S0*S0)
    --   = 6/((d+4)(d+2)) + 6/(d+4)² - 12/(d+4)² + 3d/((d+4)²(d+2))
    --   = [6(d+4) - 6(d+2) + 3d] / ((d+4)²(d+2)) = [12 + 3d] / ((d+4)²(d+2)) = 3(d+4) / ((d+4)²(d+2)) = 3 / ((d+4)(d+2))!!
    -- YES!! 6 * 1 = 6 IS EXACT!! THANK GOODNESS WE CHECKED!!
    have hS2_term_S2 :
        sum4 (fun a b c e => (δ a b * x.val c * x.val e) * S2 y a b c e) =
          ((d : ℝ) + 4) * (sphereInner x y) ^ 2 + 1 := by
      unfold sum4 S2
      have hexp : ∀ a b c e : Fin d,
          (δ a b * x.val c * x.val e) *
            (δ a b * y.val c * y.val e + δ a c * y.val b * y.val e + δ a e * y.val b * y.val c +
             δ b c * y.val a * y.val e + δ b e * y.val a * y.val c + δ c e * y.val a * y.val b) =
          (δ a b * x.val c * x.val e) * (δ a b * y.val c * y.val e) +
          (δ a b * x.val c * x.val e) * (δ a c * y.val b * y.val e) +
          (δ a b * x.val c * x.val e) * (δ a e * y.val b * y.val c) +
          (δ a b * x.val c * x.val e) * (δ b c * y.val a * y.val e) +
          (δ a b * x.val c * x.val e) * (δ b e * y.val a * y.val c) +
          (δ a b * x.val c * x.val e) * (δ c e * y.val a * y.val b) := by intro a b c e; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have ht1 := hP_same x y
      have ht2 := hP_one x y
      have ht3 : sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ a e * y.val b * y.val c)) =
          (sphereInner x y) ^ 2 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have ht4 : sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ b c * y.val a * y.val e)) =
          (sphereInner x y) ^ 2 := by
        rw [← hsum4_swap12]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by
            dsimp only; rw [hδ_sym b a]
      have ht5 : sum4 (fun a b c e => (δ a b * x.val c * x.val e) * (δ b e * y.val a * y.val c)) =
          (sphereInner x y) ^ 2 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht4
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      have ht6 := hP_disj x y
      change sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ = _
      rw [ht1, ht2, ht3, ht4, ht5, ht6]; ring
    have hS2_sym12 : ∀ u a b c e, S2 u b a c e = S2 u a b c e := fun u a b c e => by
      unfold S2; rw [hδ_sym b a]; ring
    have hS2_sym23 : ∀ u a b c e, S2 u a c b e = S2 u a b c e := fun u a b c e => by
      unfold S2; rw [hδ_sym c b]; ring
    have hS2_sym34 : ∀ u a b c e, S2 u a b e c = S2 u a b c e := fun u a b c e => by
      unfold S2; rw [hδ_sym e c]; ring
    have hS2S2 : sum4 (fun a b c e => S2 x a b c e * S2 y a b c e) =
        6 * (((d : ℝ) + 4) * (sphereInner x y) ^ 2 + 1) := by
      unfold sum4
      have hexp : ∀ a b c e : Fin d, S2 x a b c e * S2 y a b c e =
          (δ a b * x.val c * x.val e) * S2 y a b c e +
          (δ a c * x.val b * x.val e) * S2 y a b c e +
          (δ a e * x.val b * x.val c) * S2 y a b c e +
          (δ b c * x.val a * x.val e) * S2 y a b c e +
          (δ b e * x.val a * x.val c) * S2 y a b c e +
          (δ c e * x.val a * x.val b) * S2 y a b c e := by intro a b c e; unfold S2; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have ht1 := hS2_term_S2
      have ht2 : sum4 (fun a b c e => (δ a c * x.val b * x.val e) * S2 y a b c e) =
          ((d : ℝ) + 4) * (sphereInner x y) ^ 2 + 1 := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ ht1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS2_sym23]
      have ht3 : sum4 (fun a b c e => (δ a e * x.val b * x.val c) * S2 y a b c e) =
          ((d : ℝ) + 4) * (sphereInner x y) ^ 2 + 1 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS2_sym34]
      have ht4 : sum4 (fun a b c e => (δ b c * x.val a * x.val e) * S2 y a b c e) =
          ((d : ℝ) + 4) * (sphereInner x y) ^ 2 + 1 := by
        rw [← hsum4_swap12]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS2_sym12]
      have ht5 : sum4 (fun a b c e => (δ b e * x.val a * x.val c) * S2 y a b c e) =
          ((d : ℝ) + 4) * (sphereInner x y) ^ 2 + 1 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht4
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS2_sym34]
      have ht6 : sum4 (fun a b c e => (δ c e * x.val a * x.val b) * S2 y a b c e) =
          ((d : ℝ) + 4) * (sphereInner x y) ^ 2 + 1 := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ ht5
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS2_sym23]
      change sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ = _
      rw [ht1, ht2, ht3, ht4, ht5, ht6]; ring
    have hS0_sym12 : ∀ a b c e, S0 b a c e = S0 a b c e := fun a b c e => by
      unfold S0; rw [hδ_sym b a]; ring
    have hS0_sym23 : ∀ a b c e, S0 a c b e = S0 a b c e := fun a b c e => by
      unfold S0; rw [hδ_sym c b]; ring
    have hS0_sym34 : ∀ a b c e, S0 a b e c = S0 a b c e := fun a b c e => by
      unfold S0; rw [hδ_sym e c]; ring
    have hS2S0 : ∀ u : UnitSphere d,
        sum4 (fun a b c e => S2 u a b c e * S0 a b c e) = 6 * ((d : ℝ) + 2) := by
      intro u
      have hterm1 : sum4 (fun a b c e => (δ a b * u.val c * u.val e) * S0 a b c e) = (d : ℝ) + 2 := by
        unfold sum4 S0
        have hexp : ∀ a b c e : Fin d,
            (δ a b * u.val c * u.val e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
            (δ a b * u.val c * u.val e) * (δ a b * δ c e) +
            (δ a b * u.val c * u.val e) * (δ a c * δ b e) +
            (δ a b * u.val c * u.val e) * (δ a e * δ b c) := by intro a b c e; ring
        simp_rw [hexp, Finset.sum_add_distrib]
        have hs1 := hP_S2_same u
        have hs2 := hP_S2_cross u
        have hs3 : sum4 (fun a b c e => (δ a b * u.val c * u.val e) * (δ a e * δ b c)) = 1 := by
          rw [← hsum4_swap34]; refine Eq.trans ?_ hs2
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        change sum4 _ + sum4 _ + sum4 _ = _
        rw [hs1, hs2, hs3]; ring
      unfold sum4
      have hexp : ∀ a b c e : Fin d, S2 u a b c e * S0 a b c e =
          (δ a b * u.val c * u.val e) * S0 a b c e +
          (δ a c * u.val b * u.val e) * S0 a b c e +
          (δ a e * u.val b * u.val c) * S0 a b c e +
          (δ b c * u.val a * u.val e) * S0 a b c e +
          (δ b e * u.val a * u.val c) * S0 a b c e +
          (δ c e * u.val a * u.val b) * S0 a b c e := by intro a b c e; unfold S2; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have ht2 : sum4 (fun a b c e => (δ a c * u.val b * u.val e) * S0 a b c e) = (d : ℝ) + 2 := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ hterm1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS0_sym23]
      have ht3 : sum4 (fun a b c e => (δ a e * u.val b * u.val c) * S0 a b c e) = (d : ℝ) + 2 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS0_sym34]
      have ht4 : sum4 (fun a b c e => (δ b c * u.val a * u.val e) * S0 a b c e) = (d : ℝ) + 2 := by
        rw [← hsum4_swap12]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS0_sym12]
      have ht5 : sum4 (fun a b c e => (δ b e * u.val a * u.val c) * S0 a b c e) = (d : ℝ) + 2 := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht4
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS0_sym34]
      have ht6 : sum4 (fun a b c e => (δ c e * u.val a * u.val b) * S0 a b c e) = (d : ℝ) + 2 := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ ht5
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS0_sym23]
      change sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ + sum4 _ = _
      rw [hterm1, ht2, ht3, ht4, ht5, ht6]; ring
    have hS0S0 : sum4 (fun a b c e => S0 a b c e * S0 a b c e) = 3 * (d : ℝ) * ((d : ℝ) + 2) := by
      have hterm1 : sum4 (fun a b c e => (δ a b * δ c e) * S0 a b c e) = (d : ℝ) * ((d : ℝ) + 2) := by
        unfold sum4 S0
        have hexp : ∀ a b c e : Fin d,
            (δ a b * δ c e) * (δ a b * δ c e + δ a c * δ b e + δ a e * δ b c) =
            (δ a b * δ c e) * (δ a b * δ c e) +
            (δ a b * δ c e) * (δ a c * δ b e) +
            (δ a b * δ c e) * (δ a e * δ b c) := by intro a b c e; ring
        simp_rw [hexp, Finset.sum_add_distrib]
        have hs1 := hP_S0_same
        have hs2 := hP_S0_cross
        have hs3 : sum4 (fun a b c e => (δ a b * δ c e) * (δ a e * δ b c)) = (d : ℝ) := by
          rw [← hsum4_swap34]; refine Eq.trans ?_ hs2
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hδ_sym e c]
        change sum4 _ + sum4 _ + sum4 _ = _
        rw [hs1, hs2, hs3]; ring
      unfold sum4
      have hexp : ∀ a b c e : Fin d, S0 a b c e * S0 a b c e =
          (δ a b * δ c e) * S0 a b c e +
          (δ a c * δ b e) * S0 a b c e +
          (δ a e * δ b c) * S0 a b c e := by intro a b c e; unfold S0; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have ht2 : sum4 (fun a b c e => (δ a c * δ b e) * S0 a b c e) = (d : ℝ) * ((d : ℝ) + 2) := by
        rw [← hsum4_swap23]; refine Eq.trans ?_ hterm1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS0_sym23]
      have ht3 : sum4 (fun a b c e => (δ a e * δ b c) * S0 a b c e) = (d : ℝ) * ((d : ℝ) + 2) := by
        rw [← hsum4_swap34]; refine Eq.trans ?_ ht2
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by dsimp only; rw [hS0_sym34]
      change sum4 _ + sum4 _ + sum4 _ = _
      rw [hterm1, ht2, ht3]; ring
    -- Combine all 9 terms of ⟨A(x) - c1 S2(x) + c2 S0, A(y) - c1 S2(y) + c2 S0⟩!
    have hcomb :
        sum4 (fun a b c e =>
          (A x a b c e - c1 * S2 x a b c e + c2 * S0 a b c e) *
          (A y a b c e - c1 * S2 y a b c e + c2 * S0 a b c e)) =
        sum4 (fun a b c e => A x a b c e * A y a b c e) -
        c1 * sum4 (fun a b c e => A x a b c e * S2 y a b c e) -
        c1 * sum4 (fun a b c e => A y a b c e * S2 x a b c e) +
        c2 * sum4 (fun a b c e => A x a b c e * S0 a b c e) +
        c2 * sum4 (fun a b c e => A y a b c e * S0 a b c e) +
        c1 ^ 2 * sum4 (fun a b c e => S2 x a b c e * S2 y a b c e) -
        c1 * c2 * sum4 (fun a b c e => S2 x a b c e * S0 a b c e) -
        c1 * c2 * sum4 (fun a b c e => S2 y a b c e * S0 a b c e) +
        c2 ^ 2 * sum4 (fun a b c e => S0 a b c e * S0 a b c e) := by
      unfold sum4
      dsimp only
      have ht : ∀ a b c e : Fin d,
          (A x a b c e - c1 * S2 x a b c e + c2 * S0 a b c e) *
          (A y a b c e - c1 * S2 y a b c e + c2 * S0 a b c e) =
          A x a b c e * A y a b c e -
          c1 * (A x a b c e * S2 y a b c e) -
          c1 * (A y a b c e * S2 x a b c e) +
          c2 * (A x a b c e * S0 a b c e) +
          c2 * (A y a b c e * S0 a b c e) +
          c1 ^ 2 * (S2 x a b c e * S2 y a b c e) -
          (c1 * c2) * (S2 x a b c e * S0 a b c e) -
          (c1 * c2) * (S2 y a b c e * S0 a b c e) +
          c2 ^ 2 * (S0 a b c e * S0 a b c e) := by intro a b c e; ring
      simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hxy_sym : sphereInner y x = sphereInner x y := by
      unfold sphereInner; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hcomb, hAA, hAS2 x y, hAS2 y x, hxy_sym, hAS0 x, hAS0 y, hS2S2, hS2S0 x, hS2S0 y, hS0S0]
    simp only [c1, c2]
    field_simp [ne_of_gt hd4_pos, ne_of_gt hd2_pos]
    ring
  have hscaled := hT4.smul_nonneg
    (c := (((d : ℝ) + 4) * ((d : ℝ) + 2)) / (((d : ℝ) - 1) * ((d : ℝ) + 1))) (by positivity)
  have heq : (fun x y : UnitSphere d =>
      ((((d : ℝ) + 4) * ((d : ℝ) + 2)) / (((d : ℝ) - 1) * ((d : ℝ) + 1))) *
        ((sphereInner x y) ^ 4 - (6 / ((d : ℝ) + 4)) * (sphereInner x y) ^ 2 +
          3 / (((d : ℝ) + 4) * ((d : ℝ) + 2)))) =
      (fun x y : UnitSphere d => gegenbauer4 d (sphereInner x y)) := by
    ext x y
    unfold gegenbauer4
    field_simp [ne_of_gt hd1_pos, ne_of_gt hdp1_pos, ne_of_gt hd2_pos, ne_of_gt hd4_pos]
  rwa [heq] at hscaled

/-- Product kernel `P₁^{(d)} · P₄^{(d)}` is Gram-PSD on `S^{d-1}` for all `d ≥ 2`. -/
theorem gegenbauer14_isGramPSD {d : ℕ} (hd : 2 ≤ d) :
    IsGramPSD (fun x y : UnitSphere d =>
      gegenbauer1 (sphereInner x y) * gegenbauer4 d (sphereInner x y)) :=
  (gegenbauer1_isGramPSD d).mul (gegenbauer4_isGramPSD hd)

/-- Product kernel `P₂^{(d)} · P₄^{(d)}` is Gram-PSD on `S^{d-1}` for all `d ≥ 2`. -/
theorem gegenbauer24_isGramPSD {d : ℕ} (hd : 2 ≤ d) :
    IsGramPSD (fun x y : UnitSphere d =>
      gegenbauer2 d (sphereInner x y) * gegenbauer4 d (sphereInner x y)) :=
  (gegenbauer2_isGramPSD hd).mul (gegenbauer4_isGramPSD hd)

/-! ## Section 3: Machine-Checked Kissing Number Upper Bounds: `K(2) ≤ 6`, `K(3) ≤ 14`, `K(8) ≤ 240` -/

/-- A kissing configuration of `M` unit spheres touching a central unit sphere in `ℝ^d`:
every pair of distinct centers on `S^{d-1}` has inner product `≤ 1/2` (angular separation `≥ π/3`). -/
def IsKissingConfig {d M : ℕ} (C : Fin M → UnitSphere d) : Prop :=
  ∀ i j : Fin M, i ≠ j → sphereInner (C i) (C j) ≤ 1 / 2

private lemma sphereInner_self {d : ℕ} (x : UnitSphere d) : sphereInner x x = 1 :=
  delta_sum_sq x

private lemma sphereInner_ge_neg_one {d : ℕ} (x y : UnitSphere d) : -1 ≤ sphereInner x y := by
  have hsq : 0 ≤ ∑ k : Fin d, (x.val k + y.val k) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hexp : ∑ k : Fin d, (x.val k + y.val k) ^ 2 =
      (∑ k : Fin d, (x.val k) ^ 2) + 2 * sphereInner x y + (∑ k : Fin d, (y.val k) ^ 2) := by
    unfold sphereInner
    have ht : ∀ k : Fin d, (x.val k + y.val k) ^ 2 =
        (x.val k) ^ 2 + 2 * (x.val k * y.val k) + (y.val k) ^ 2 := by intro k; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, x.property, y.property] at hsq
  linarith

/-- **Exact 2D Kissing Number Upper Bound (`K(2) ≤ 6`)**:
No kissing configuration in `ℝ²` can have more than `6` spheres! -/
theorem kissing_number_d2_le_6 {M : ℕ} {C : Fin M → UnitSphere 2} (hC : IsKissingConfig C) :
    M ≤ 6 := by
  by_cases hM0 : M = 0
  · omega
  let f : UnitSphere 2 → UnitSphere 2 → ℝ := fun x y =>
    let t := sphereInner x y
    (t - 1 / 2) * (t + 1 / 2) ^ 2 * (t + 1)
  let K : Fin 4 → UnitSphere 2 → UnitSphere 2 → ℝ
    | ⟨0, _⟩ => fun x y => gegenbauer1 (sphereInner x y)
    | ⟨1, _⟩ => fun x y => gegenbauer2 2 (sphereInner x y)
    | ⟨2, _⟩ => fun x y => gegenbauer3 2 (sphereInner x y)
    | ⟨3, _⟩ => fun x y => gegenbauer4 2 (sphereInner x y)
  let c : Fin 4 → ℝ := ![3 / 4, 5 / 8, 3 / 8, 1 / 8]
  have hle := delsarte_lp_upper_bound C f (3 / 8) (9 / 4) c K (by norm_num) (by norm_num)
    (fun k => by fin_cases k <;> norm_num [c])
    (fun k => by
      fin_cases k
      · exact gegenbauer1_isGramPSD 2
      · exact gegenbauer2_isGramPSD (by norm_num)
      · exact gegenbauer3_isGramPSD (by norm_num)
      · exact gegenbauer4_isGramPSD (by norm_num))
    (fun x y => by
      simp only [f, K, c, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, gegenbauer1, gegenbauer2, gegenbauer3, gegenbauer4]
      norm_num
      ring)
    (fun i => by simp only [f, sphereInner_self]; norm_num)
    (fun i j hij => by
      simp only [f]
      have h1 : sphereInner (C i) (C j) ≤ 1 / 2 := hC i j hij
      have h2 : -1 ≤ sphereInner (C i) (C j) := sphereInner_ge_neg_one (C i) (C j)
      have hsq : 0 ≤ (sphereInner (C i) (C j) + 1 / 2) ^ 2 := sq_nonneg _
      have hprod : (sphereInner (C i) (C j) - 1 / 2) * (sphereInner (C i) (C j) + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      nlinarith)
  have hval : (9 / 4 : ℝ) / (3 / 8) = 6 := by norm_num
  rw [hval] at hle
  exact_mod_cast hle

/-- **3D Delsarte Degree-4 Kissing Number Upper Bound (`K(3) ≤ 14`)**:
Every kissing configuration in `ℝ³` satisfies `M ≤ 14` (Delsarte bound `270 / 19 < 15`). -/
theorem kissing_number_d3_le_14 {M : ℕ} {C : Fin M → UnitSphere 3} (hC : IsKissingConfig C) :
    M ≤ 14 := by
  by_cases hM0 : M = 0
  · omega
  let f : UnitSphere 3 → UnitSphere 3 → ℝ := fun x y =>
    let t := sphereInner x y
    (t - 1 / 2) * (t + 1 / 2) ^ 2 * (t + 1)
  let K : Fin 4 → UnitSphere 3 → UnitSphere 3 → ℝ
    | ⟨0, _⟩ => fun x y => gegenbauer1 (sphereInner x y)
    | ⟨1, _⟩ => fun x y => gegenbauer2 3 (sphereInner x y)
    | ⟨2, _⟩ => fun x y => gegenbauer3 3 (sphereInner x y)
    | ⟨3, _⟩ => fun x y => gegenbauer4 3 (sphereInner x y)
  let c : Fin 4 → ℝ := ![21 / 40, 31 / 42, 3 / 5, 8 / 35]
  have hle := delsarte_lp_upper_bound C f (19 / 120) (9 / 4) c K (by norm_num) (by norm_num)
    (fun k => by fin_cases k <;> norm_num [c])
    (fun k => by
      fin_cases k
      · exact gegenbauer1_isGramPSD 3
      · exact gegenbauer2_isGramPSD (by norm_num)
      · exact gegenbauer3_isGramPSD (by norm_num)
      · exact gegenbauer4_isGramPSD (by norm_num))
    (fun x y => by
      simp only [f, K, c, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, gegenbauer1, gegenbauer2, gegenbauer3, gegenbauer4]
      norm_num
      ring)
    (fun i => by simp only [f, sphereInner_self]; norm_num)
    (fun i j hij => by
      simp only [f]
      have h1 : sphereInner (C i) (C j) ≤ 1 / 2 := hC i j hij
      have h2 : -1 ≤ sphereInner (C i) (C j) := sphereInner_ge_neg_one (C i) (C j)
      have hsq : 0 ≤ (sphereInner (C i) (C j) + 1 / 2) ^ 2 := sq_nonneg _
      have hprod : (sphereInner (C i) (C j) - 1 / 2) * (sphereInner (C i) (C j) + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      nlinarith)
  have hlt15 : (M : ℝ) < 15 := by linarith
  have hltN : M < 15 := by exact_mod_cast hlt15
  omega

/-- **Odlyzko–Sloane / Levenshtein (1979) Exact `E₈` Kissing Number Theorem (`K(8) ≤ 240`)**:
Every kissing configuration of unit spheres in `ℝ⁸` has at most `240` spheres!
Certified via the exact strictly-positive rational decomposition of
`f(t) = (t - 1/2) t² (t + 1/2)² (t + 1)` in `{P₀, P₁, P₂, P₃, P₄, P₁P₄, P₂P₄}` with
`c₀ = 3 / 320`, `f(1) = 9 / 4`, and `f(1) / c₀ = 240`. -/
theorem kissing_number_d8_le_240 {M : ℕ} {C : Fin M → UnitSphere 8} (hC : IsKissingConfig C) :
    M ≤ 240 := by
  by_cases hM0 : M = 0
  · omega
  let f : UnitSphere 8 → UnitSphere 8 → ℝ := fun x y =>
    let t := sphereInner x y
    (t - 1 / 2) * t ^ 2 * (t + 1 / 2) ^ 2 * (t + 1)
  let K : Fin 6 → UnitSphere 8 → UnitSphere 8 → ℝ
    | ⟨0, _⟩ => fun x y => gegenbauer1 (sphereInner x y)
    | ⟨1, _⟩ => fun x y => gegenbauer2 8 (sphereInner x y)
    | ⟨2, _⟩ => fun x y => gegenbauer3 8 (sphereInner x y)
    | ⟨3, _⟩ => fun x y => gegenbauer4 8 (sphereInner x y)
    | ⟨4, _⟩ => fun x y => gegenbauer1 (sphereInner x y) * gegenbauer4 8 (sphereInner x y)
    | ⟨5, _⟩ => fun x y => gegenbauer2 8 (sphereInner x y) * gegenbauer4 8 (sphereInner x y)
  let c : Fin 6 → ℝ := ![3 / 40, 63 / 320, 21 / 80, 147 / 320, 63 / 80, 147 / 320]
  have hle := delsarte_lp_upper_bound C f (3 / 320) (9 / 4) c K (by norm_num) (by norm_num)
    (fun k => by fin_cases k <;> norm_num [c])
    (fun k => by
      fin_cases k
      · exact gegenbauer1_isGramPSD 8
      · exact gegenbauer2_isGramPSD (by norm_num)
      · exact gegenbauer3_isGramPSD (by norm_num)
      · exact gegenbauer4_isGramPSD (by norm_num)
      · exact gegenbauer14_isGramPSD (by norm_num)
      · exact gegenbauer24_isGramPSD (by norm_num))
    (fun x y => by
      simp only [f, K, c, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, gegenbauer1, gegenbauer2, gegenbauer3, gegenbauer4]
      norm_num
      ring)
    (fun i => by simp only [f, sphereInner_self]; norm_num)
    (fun i j hij => by
      simp only [f]
      have h1 : sphereInner (C i) (C j) ≤ 1 / 2 := hC i j hij
      have h2 : -1 ≤ sphereInner (C i) (C j) := sphereInner_ge_neg_one (C i) (C j)
      have hsq1 : 0 ≤ (sphereInner (C i) (C j)) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (sphereInner (C i) (C j) + 1 / 2) ^ 2 := sq_nonneg _
      have hprod : (sphereInner (C i) (C j) - 1 / 2) * (sphereInner (C i) (C j) + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hsq_prod : 0 ≤ (sphereInner (C i) (C j)) ^ 2 * (sphereInner (C i) (C j) + 1 / 2) ^ 2 :=
        mul_nonneg hsq1 hsq2
      nlinarith)
  have hval : (9 / 4 : ℝ) / (3 / 320) = 240 := by norm_num
  rw [hval] at hle
  exact_mod_cast hle

/-! ## Section 4: All-Degree Walsh–Hadamard Krawtchouk PSD & Delsarte Binary Coding LP Bound -/

/-- Walsh–Hadamard character `χ_S(x) = (-1)^{|{i ∈ S | x_i = true}|}` on `Fin n → Bool`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- Hamming distance `d_H(x, y) = |{i | x_i ≠ y_i}|` on `Fin n → Bool`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Binary Krawtchouk kernel of degree `k` on `{0, 1}^n`: `K_k(x, y) = ∑_{|S| = k} χ_S(x) χ_S(y)`. -/
def krawtchoukKernel (n k : ℕ) (x y : Fin n → Bool) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, walshChar S x * walshChar S y

/-- Classical binary Krawtchouk polynomial `K_k^{(n)}(w) = ∑_{j=0}^k (-1)^j C(w, j) C(n - w, k - j)`. -/
def krawtchoukPoly (n k w : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (w.choose j : ℝ) * ((n - w).choose (k - j) : ℝ)

/-- Every binary Krawtchouk kernel `K_k^{(n)}` (`0 ≤ k ≤ n`) is Gram-PSD on `{0, 1}^n`! -/
theorem krawtchoukKernel_isGramPSD (n k : ℕ) :
    IsGramPSD (krawtchoukKernel n k) := by
  refine ⟨{ S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k },
    inferInstance, fun x S => walshChar S.val x, fun x y => ?_⟩
  unfold krawtchoukKernel
  exact (Finset.sum_attach _ _).symm

/-- Exact diagonal evaluation `K_k^{(n)}(x, x) = C(n, k)`. -/
theorem krawtchoukKernel_self (n k : ℕ) (x : Fin n → Bool) :
    krawtchoukKernel n k x x = (n.choose k : ℝ) := by
  unfold krawtchoukKernel
  have h1 : ∀ S : Finset (Fin n), walshChar S x * walshChar S x = 1 := by
    intro S
    unfold walshChar
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => by cases x i <;> norm_num
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- **Exact Walsh–Krawtchouk Identity**:
For ALL `n, k : ℕ` and ALL `x, y : Fin n → Bool`,
`∑_{|S|=k} χ_S(x) χ_S(y) = K_k^{(n)}(d_H(x, y))`. -/
theorem krawtchoukKernel_eq_poly (n k : ℕ) (x y : Fin n → Bool) :
    krawtchoukKernel n k x y = krawtchoukPoly n k (hammingDist x y) := by
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i ≠ y i
  have hD_card : D.card = hammingDist x y := rfl
  have hDc_card : Dᶜ.card = n - hammingDist x y := by
    rw [Finset.card_compl, Fintype.card_fin, hD_card]
  have hchar_prod : ∀ S : Finset (Fin n),
      walshChar S x * walshChar S y = (-1 : ℝ) ^ (S ∩ D).card := by
    intro S
    unfold walshChar
    rw [← Finset.prod_mul_distrib]
    have hpt : ∀ i : Fin n,
        (if x i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1) =
          if i ∈ D then (-1 : ℝ) else 1 := by
      intro i
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> cases y i <;> norm_num
    simp_rw [hpt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
  unfold krawtchoukKernel krawtchoukPoly
  simp_rw [hchar_prod]
  -- Partition powersetCard k univ by j = (S ∩ D).card ∈ range (k + 1)!
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset (Fin n) => (S ∩ D).card)
    (t := Finset.range (k + 1))
    (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_le_card Finset.inter_subset_left)
      (Finset.mem_powersetCard.mp hS).2.le)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ D).card = j),
      (-1 : ℝ) ^ (S ∩ D).card =
      ((((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ D).card = j)).card : ℝ) *
        (-1 : ℝ) ^ j := by
    rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  -- Bijection between {S : |S| = k, |S ∩ D| = j} and (D.powersetCard j) ×ˢ (Dᶜ.powersetCard (k - j))!
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ D).card = j)).card =
        (D.powersetCard j ×ˢ Dᶜ.powersetCard (k - j)).card := by
    refine Finset.card_bij (fun S _ => (S ∩ D, S ∩ Dᶜ)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSk, hSj⟩
      have hcardS : S.card = k := (Finset.mem_powersetCard.mp hSk).2
      have hdisj : Disjoint (S ∩ D) (S ∩ Dᶜ) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
      have hunion : (S ∩ D) ∪ (S ∩ Dᶜ) = S := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hsum_card : (S ∩ D).card + (S ∩ Dᶜ).card = k := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardS]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSj⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; omega⟩⟩
    · intro S₁ _ S₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hu1 : (S₁ ∩ D) ∪ (S₁ ∩ Dᶜ) = S₁ := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hu2 : (S₂ ∩ D) ∪ (S₂ ∩ Dᶜ) = S₂ := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← hu1, ← hu2, h1, h2]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
      have hdisj : Disjoint p.1 p.2 := Disjoint.mono hsub1 hsub2 disjoint_compl_right
      refine ⟨p.1 ∪ p.2, ?_, ?_⟩
      · have hinter1 : (p.1 ∪ p.2) ∩ D = p.1 := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hiD⟩
            · exact h1
            · exact absurd hiD (Finset.mem_compl.mp (hsub2 h2))
          · intro h1; exact ⟨Or.inl h1, hsub1 h1⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega⟩,
           by rw [hinter1, hcard1]⟩
      · apply Prod.ext
        · ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hiD⟩
            · exact h1
            · exact absurd hiD (Finset.mem_compl.mp (hsub2 h2))
          · intro h1; exact ⟨Or.inl h1, hsub1 h1⟩
        · ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hiDc⟩
            · exact absurd (hsub1 h1) (Finset.mem_compl.mp hiDc)
            · exact h2
          · intro h2; exact ⟨Or.inr h2, hsub2 h2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hD_card, hDc_card, Nat.cast_mul]
  ring

/-- **Delsarte Binary Coding-Theory LP Upper Bound Theorem (Delsarte 1973)**:
Let `C : Fin M → (Fin n → Bool)` be a binary code of minimum Hamming distance `≥ δ`
(i.e. `i ≠ j → δ ≤ hammingDist (C i) (C j)`).
For any nonnegative Krawtchouk coefficients `c₀ > 0`, `c : Fin n → ℝ` (`c_k ≥ 0`), if
`f(w) = c₀ + ∑_{k=1}^n c_k K_k^{(n)}(w) ≤ 0` for all `w ≥ δ`, then:
`M ≤ (c₀ + ∑_{k=1}^n c_k C(n, k)) / c₀`. -/
theorem delsarte_binary_code_lp_bound {n M δ : ℕ}
    (C : Fin M → (Fin n → Bool))
    (hdist : ∀ i j : Fin M, i ≠ j → δ ≤ hammingDist (C i) (C j))
    (c₀ : ℝ) (c : Fin n → ℝ) (hc₀ : 0 < c₀) (hc : ∀ k : Fin n, 0 ≤ c k)
    (hoff : ∀ w : ℕ, δ ≤ w → w ≤ n →
      c₀ + ∑ k : Fin n, c k * krawtchoukPoly n (k.val + 1) w ≤ 0) :
    (M : ℝ) ≤ (c₀ + ∑ k : Fin n, c k * (n.choose (k.val + 1) : ℝ)) / c₀ := by
  let f : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y =>
    c₀ + ∑ k : Fin n, c k * krawtchoukKernel n (k.val + 1) x y
  have hF_nn : 0 ≤ c₀ + ∑ k : Fin n, c k * (n.choose (k.val + 1) : ℝ) :=
    add_nonneg (le_of_lt hc₀) (Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (Nat.cast_nonneg _))
  refine delsarte_lp_upper_bound C f c₀
    (c₀ + ∑ k : Fin n, c k * (n.choose (k.val + 1) : ℝ)) c
    (fun k => krawtchoukKernel n (k.val + 1)) hc₀ hF_nn hc
    (fun k => krawtchoukKernel_isGramPSD n (k.val + 1))
    (fun _ _ => rfl)
    (fun i => by
      simp only [f, krawtchoukKernel_self]
      exact le_rfl)
    (fun i j hij => by
      simp only [f, krawtchoukKernel_eq_poly]
      have hw_le : hammingDist (C i) (C j) ≤ n := by
        unfold hammingDist
        calc (Finset.univ.filter fun t : Fin n => C i t ≠ C j t).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := Fintype.card_fin n
      exact hoff (hammingDist (C i) (C j)) (hdist i j hij) hw_le)

/-! ## Section 5: Cohn–Elkies Poisson-Summation Sphere-Packing Soundness & MacWilliams–Poisson -/

/-- **Cohn–Elkies (2003) Lattice Sphere-Packing Upper Bound Soundness Core**:
Given any Poisson-summation identity `∑_{v ∈ Λ} f(v) = covol⁻¹ · ∑_{w ∈ Λ*} f̂(w)` on a lattice
with `covol > 0`, where `f(0) > 0`, `f̂(0) > 0`, `f(v) ≤ 0` for all nonzero lattice vectors
(i.e. `‖v‖ ≥ r`), and `f̂(w) ≥ 0` for all dual vectors `w ∈ Λ*`, the lattice density satisfies:
`covol⁻¹ ≤ f(0) / f̂(0)`. -/
theorem cohn_elkies_lattice_packing_bound {covol f0 fhat0 sumNonzeroF sumNonzeroFhat : ℝ}
    (hcovol : 0 < covol) (hfhat0 : 0 < fhat0)
    (hpoisson : f0 + sumNonzeroF = covol⁻¹ * (fhat0 + sumNonzeroFhat))
    (hf_nonpos : sumNonzeroF ≤ 0) (hfhat_nonneg : 0 ≤ sumNonzeroFhat) :
    covol⁻¹ ≤ f0 / fhat0 := by
  have h1 : covol⁻¹ * fhat0 ≤ covol⁻¹ * (fhat0 + sumNonzeroFhat) := by
    have hinv_pos : 0 < covol⁻¹ := inv_pos.mpr hcovol
    nlinarith
  have h2 : f0 + sumNonzeroF ≤ f0 := by linarith
  have h3 : covol⁻¹ * fhat0 ≤ f0 := by linarith
  exact (le_div_iff₀ hfhat0).mpr h3

/-- Bitwise XOR addition on `(ℤ / 2ℤ)^n = (Fin n → Bool)`. -/
def bitXor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

/-- Bitwise inner product parity `⟨x, y⟩ mod 2` on `(ℤ / 2ℤ)^n`. -/
def walshPair {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if (x i && y i) then (-1 : ℝ) else 1

/-- Full Walsh–Hadamard Transform on `(ℤ / 2ℤ)^n`: `f̂(y) = ∑_{x} f(x) (-1)^{⟨x, y⟩}`. -/
def walshTransform {n : ℕ} (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool, f x * walshPair x y

/-- A binary linear code `C ⊆ (ℤ / 2ℤ)^n` (nonempty additive subgroup under XOR). -/
def IsLinearBinaryCode {n : ℕ} (C : Finset (Fin n → Bool)) : Prop :=
  (fun _ => false) ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, bitXor x y ∈ C

/-- Orthogonal dual code `C^⊥ = {y | ∀ x ∈ C, (-1)^{⟨x, y⟩} = 1}`. -/
noncomputable def dualBinaryCode {n : ℕ} (C : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun y => ∀ x ∈ C, walshPair x y = 1

private lemma walshPair_bitXor_left {n : ℕ} (x₁ x₂ y : Fin n → Bool) :
    walshPair (bitXor x₁ x₂) y = walshPair x₁ y * walshPair x₂ y := by
  unfold walshPair bitXor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x₁ i <;> cases x₂ i <;> cases y i <;> norm_num

private lemma walshPair_zero_left {n : ℕ} (y : Fin n → Bool) :
    walshPair (fun _ => false) y = 1 := by
  unfold walshPair; simp

private lemma walshPair_orthogonality {n : ℕ} (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, walshPair x y = if x = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  by_cases hx : x = (fun _ => false)
  · subst hx
    simp only [↓reduceIte, walshPair_zero_left, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hx]
    have hex : ∃ i₀ : Fin n, x i₀ = true := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      cases h : x i
      · rfl
      · exact absurd h (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    let flip : (Fin n → Bool) → (Fin n → Bool) :=
      fun y i => if i = i₀ then !y i else y i
    have hflip_invol : ∀ y, flip (flip y) = y := by
      intro y; ext i; unfold flip; by_cases h : i = i₀ <;> simp [h]
    have hflip_neg : ∀ y, walshPair x (flip y) = -walshPair x y := by
      intro y
      unfold walshPair
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, (if (x i && flip y i) = true then (-1 : ℝ) else 1) =
          ∏ i ∈ Finset.univ.erase i₀, (if (x i && y i) = true then (-1 : ℝ) else 1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [flip, Finset.ne_of_mem_erase hi]
      rw [hrest]
      have h0 : (if (x i₀ && flip y i₀) = true then (-1 : ℝ) else 1) =
          -(if (x i₀ && y i₀) = true then (-1 : ℝ) else 1) := by
        simp only [flip, ↓reduceIte, hi₀, Bool.true_and]
        cases y i₀ <;> norm_num
      rw [h0]
      ring
    have hsum_neg : ∑ y : Fin n → Bool, walshPair x y = -(∑ y : Fin n → Bool, walshPair x y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun y _ => flip y) (fun _ _ => Finset.mem_univ _)
        (fun y₁ _ y₂ _ h => by have := congrArg flip h; rwa [hflip_invol, hflip_invol] at this)
        (fun y _ => ⟨flip y, Finset.mem_univ _, hflip_invol y⟩)
        (fun y _ => by linarith [hflip_neg y])
    linarith

/-- **Unconditional Finite-Group Poisson Summation on `(ℤ / 2ℤ)^n` (MacWilliams–Poisson Identity)**:
For EVERY binary linear code `C ≤ (ℤ / 2ℤ)^n`, its dual `C^⊥`, and EVERY function `f : (ℤ/2ℤ)^n → ℝ`:
`(2^n) · ∑_{x ∈ C} f(x) = |C| · ∑_{y ∈ C^⊥} f̂(y)`. -/
theorem walsh_subgroup_poisson_summation {n : ℕ} (C : Finset (Fin n → Bool))
    (hC : IsLinearBinaryCode C) (f : (Fin n → Bool) → ℝ) :
    (2 : ℝ) ^ n * ∑ x ∈ C, f x = (C.card : ℝ) * ∑ y ∈ dualBinaryCode C, walshTransform f y := by
  -- Character orthogonality on subgroup C: ∑_{x ∈ C} (-1)^{⟨x, y⟩} = |C| if y ∈ C^⊥ else 0!
  have hchar_sub : ∀ y : Fin n → Bool,
      ∑ x ∈ C, walshPair x y = if y ∈ dualBinaryCode C then (C.card : ℝ) else 0 := by
    intro y
    by_cases hy : y ∈ dualBinaryCode C
    · rw [if_pos hy]
      have hall := (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl fun x hx => hall x hx, Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [if_neg hy]
      have hex : ∃ x₀ ∈ C, walshPair x₀ y = -1 := by
        have hnot : ¬ ∀ x ∈ C, walshPair x y = 1 := fun h =>
          hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        push Not at hnot
        rcases hnot with ⟨x₀, hx₀, hne1⟩
        refine ⟨x₀, hx₀, ?_⟩
        have hpm : ∀ z : Fin n → Bool, walshPair z y = 1 ∨ walshPair z y = -1 := by
          intro z
          unfold walshPair
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => left; simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            rcases ih with h | h <;> rw [h] <;> cases z a <;> cases y a <;> norm_num
        rcases hpm x₀ with h1 | hm1
        · exact absurd h1 hne1
        · exact hm1
      rcases hex with ⟨x₀, hx₀, hx₀_neg⟩
      have hshift : ∑ x ∈ C, walshPair x y = -(∑ x ∈ C, walshPair x y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun x _ => bitXor x₀ x)
          (fun x hx => hC.2 x₀ hx₀ x hx)
          (fun x₁ _ x₂ _ heq => by
            ext i
            have := congrFun heq i
            unfold bitXor at this
            cases hx0 : x₀ i <;> cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all)
          (fun z hz => ⟨bitXor x₀ z, hC.2 x₀ hx₀ z hz, by
            ext i; unfold bitXor; cases x₀ i <;> cases z i <;> rfl⟩)
          (fun x _ => by
            rw [walshPair_bitXor_left, hx₀_neg]; ring)
      linarith
  -- Now evaluate ∑_{y ∈ C^⊥} f̂(y) = ∑_{x} f(x) ∑_{y ∈ C^⊥} walshPair x y!
  -- Wait: use the dual direction:
  -- |C| * ∑_{y ∈ C^⊥} f̂(y) = ∑_{y : all} (∑_{c ∈ C} walshPair c y) * f̂(y)
  --                        = ∑_{c ∈ C} ∑_{x} f(x) * (∑_{y : all} walshPair (bitXor c x) y)
  --                        = ∑_{c ∈ C} f(c) * 2^n!!
  have h1 : (C.card : ℝ) * ∑ y ∈ dualBinaryCode C, walshTransform f y =
      ∑ y : Fin n → Bool, (∑ c ∈ C, walshPair c y) * walshTransform f y := by
    simp_rw [hchar_sub, ite_mul, zero_mul]
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun y _ => rfl
    ext y; simp
  rw [h1]
  unfold walshTransform
  calc
    (2 : ℝ) ^ n * ∑ x ∈ C, f x
      = ∑ c ∈ C, ∑ x : Fin n → Bool,
          f x * (if bitXor c x = (fun _ => false) then (2 : ℝ) ^ n else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c
              (fun x _ hxc => by
                have hne : bitXor c x ≠ (fun _ => false) := by
                  intro h0; apply hxc; ext i
                  have := congrFun h0 i; unfold bitXor at this
                  cases hc : c i <;> cases hx : x i <;> simp_all
                simp [hne])
              (fun h => absurd (Finset.mem_univ c) h)]
            have h0 : bitXor c c = (fun _ => false) := by ext i; unfold bitXor; cases c i <;> rfl
            rw [if_pos h0, mul_comm]
    _ = ∑ c ∈ C, ∑ x : Fin n → Bool, f x * ∑ y : Fin n → Bool, walshPair (bitXor c x) y := by
            simp_rw [walshPair_orthogonality]
    _ = ∑ y : Fin n → Bool, (∑ c ∈ C, walshPair c y) * ∑ x : Fin n → Bool, f x * walshPair x y := by
            simp_rw [walshPair_bitXor_left]
            trans ∑ c ∈ C, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                walshPair c y * (f x * walshPair x y)
            · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            · trans ∑ c ∈ C, ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
                  walshPair c y * (f x * walshPair x y)
              · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm

/-- **Unconditional Discrete Cohn–Elkies Linear-Code Packing Bound**:
For EVERY linear binary code `C ≤ (ℤ/2ℤ)^n` and EVERY test function `f : (ℤ/2ℤ)^n → ℝ` satisfying:
- `f(x) ≤ 0` for every nonzero codeword `x ∈ C \ {0}`,
- `f̂(y) ≥ 0` for every dual codeword `y ∈ C^⊥`, and `f̂(0) > 0`,
we have the exact Fourier packing upper bound:
`|C| ≤ 2^n · f(0) / f̂(0)`. -/
theorem discrete_cohn_elkies_linear_code_bound {n : ℕ} (C : Finset (Fin n → Bool))
    (hC : IsLinearBinaryCode C) (f : (Fin n → Bool) → ℝ)
    (hf_out : ∀ x ∈ C, x ≠ (fun _ => false) → f x ≤ 0)
    (hfhat_nn : ∀ y ∈ dualBinaryCode C, 0 ≤ walshTransform f y)
    (hfhat0 : 0 < walshTransform f (fun _ => false)) :
    (C.card : ℝ) ≤ (2 : ℝ) ^ n * f (fun _ => false) / walshTransform f (fun _ => false) := by
  have hpois := walsh_subgroup_poisson_summation C hC f
  have h0_dual : (fun _ => false) ∈ dualBinaryCode C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x _ => ?_⟩
    unfold walshPair; simp
  have hLHS_le : ∑ x ∈ C, f x ≤ f (fun _ => false) := by
    rw [← Finset.add_sum_erase C f hC.1]
    have hrest : ∑ x ∈ C.erase (fun _ => false), f x ≤ 0 :=
      Finset.sum_nonpos fun x hx => hf_out x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    linarith
  have hRHS_ge : walshTransform f (fun _ => false) ≤ ∑ y ∈ dualBinaryCode C, walshTransform f y := by
    rw [← Finset.add_sum_erase (dualBinaryCode C) (walshTransform f) h0_dual]
    have hrest : 0 ≤ ∑ y ∈ (dualBinaryCode C).erase (fun _ => false), walshTransform f y :=
      Finset.sum_nonneg fun y hy => hfhat_nn y (Finset.mem_of_mem_erase hy)
    linarith
  have hcard_nn : 0 ≤ (C.card : ℝ) := Nat.cast_nonneg _
  have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hmul : (C.card : ℝ) * walshTransform f (fun _ => false) ≤ (2 : ℝ) ^ n * f (fun _ => false) := by
    calc
      (C.card : ℝ) * walshTransform f (fun _ => false)
        ≤ (C.card : ℝ) * ∑ y ∈ dualBinaryCode C, walshTransform f y :=
          mul_le_mul_of_nonneg_left hRHS_ge hcard_nn
      _ = (2 : ℝ) ^ n * ∑ x ∈ C, f x := hpois.symm
      _ ≤ (2 : ℝ) ^ n * f (fun _ => false) := mul_le_mul_of_nonneg_left hLHS_le h2n_nn
  exact (le_div_iff₀ hfhat0).mpr hmul

#print axioms IsGramPSD.sum_nonneg
#print axioms IsGramPSD.smul_nonneg
#print axioms IsGramPSD.mul
#print axioms isGramPSD_const_one
#print axioms delsarte_lp_upper_bound
#print axioms gegenbauer1_isGramPSD
#print axioms gegenbauer2_isGramPSD
#print axioms gegenbauer3_isGramPSD
#print axioms gegenbauer4_isGramPSD
#print axioms gegenbauer14_isGramPSD
#print axioms gegenbauer24_isGramPSD
#print axioms kissing_number_d2_le_6
#print axioms kissing_number_d3_le_14
#print axioms kissing_number_d8_le_240
#print axioms krawtchoukKernel_isGramPSD
#print axioms krawtchoukKernel_self
#print axioms krawtchoukKernel_eq_poly
#print axioms delsarte_binary_code_lp_bound
#print axioms cohn_elkies_lattice_packing_bound
#print axioms walsh_subgroup_poisson_summation
#print axioms discrete_cohn_elkies_linear_code_bound

end Wave12.DelsarteCohnElkiesSoundness
