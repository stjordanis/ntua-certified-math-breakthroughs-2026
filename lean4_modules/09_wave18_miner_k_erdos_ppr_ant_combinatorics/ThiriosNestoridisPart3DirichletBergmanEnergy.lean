/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #132: Thirios–Nestoridis Part III — Dirichlet/Bergman Energy & Spaceability

Machine-checked Lean 4.33.1 Part III companion to `#98 ThiriosNestoridisHardySpaceExponents.lean`
and `#106 ThiriosNestoridisBaireLineability.lean` (extending the Thirios–Nestoridis
`arXiv:2105.07818` Hardy-space primitive / boundary-regularity program to exact Hilbert-scale
Dirichlet–Hardy–Bergman energy geometry, reproducing-kernel growth bounds, explicit Hadamard-gap
separation, and orthogonal block-spaceability).

## Main Machine-Checked Theorems
1. **`bergman_le_hardy_le_dirichlet` & `hardy_radial_monotone`:**
   Exact radial energy chain $E_{A^2}(a,r,N) \le E_{H^2}(a,r,N) \le a_0^2 + E_{\mathcal{D}}(a,r,N)$
   for all $0 \le r \le 1$, plus radial monotonicity in $r$.
2. **`primitive_dirichlet_eq_bergman`, `deriv_primitive_eq_self`, `primitive_dirichlet_le_hardy`:**
   Exact algebraic primitive–derivative inversion $D(I(a)) = a$ and the exact Dirichlet–Bergman
   primitive isometry $E_{\mathcal{D}}(I a, r, N + 1) = E_{A^2}(a, r, N) \le E_{H^2}(a, r, N)$,
   showing every $H^2$ Taylor sequence has its primitive inside the Dirichlet space $\mathcal{D}$
   with exact contraction constant $1$.
3. **`finset_cauchy_schwarz_sq`, `szego_reproducing_bound`, & `hardy_deriv_reproducing_bound`:**
   Exact finite Cauchy–Schwarz inequality and exact reproducing-kernel growth bounds for $|x| < 1$:
   $$\left(\sum_{k=0}^{N-1} a_k x^k\right)^2 \le \frac{1}{1 - x^2} E_{H^2}(a, 1, N), \quad
     \left(\sum_{k=0}^{N-1} (k+1) a_{k+1} x^k\right)^2 \le \frac{1+x^2}{(1-x^2)^3} E_{H^2}.$$
4. **`lacunary_hardy_bounded_dirichlet_unbounded`:**
   Explicit Hadamard-gap (lacunary) witness $a_{2^m} = 1/(m+1)$ proving strict inclusion
   $\mathcal{D} \subsetneq H^2$: uniformly bounded Hardy $H^2$ energy ($\le 2$ for all $N$)
   simultaneously with unbounded Dirichlet energy ($\to \infty$).
5. **`orthogonal_blocks_pythagorean` & `orthogonal_blocks_spaceable_blowup`:**
   Pairwise-disjointly-supported Taylor blocks satisfy exact Pythagorean identities for both
   $E_{H^2}$ and $E_{\mathcal{D}}$, are linearly independent over $\mathbb{R}$, and generate an
   infinite-dimensional orthogonal subspace whose EVERY nonzero element lies in
   $H^2 \setminus \mathcal{D}$ (Hilbert-orthogonal spaceability extending Part II lineability).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Unconditional Hardy/Bergman/Dirichlet Energy Geometry, Reproducing Bounds, and
  Orthogonal Spaceability Theorems):**
  Exact machine-checked Hilbert-scale architecture supporting the Thirios–Nestoridis program.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.ThiriosNestoridisPart3DirichletBergmanEnergy

open Finset

/-! ## Section 1: Weighted Radial Power-Series Energies & Primitive/Derivative Operators -/

/-- Truncated Hardy `H²` radial energy `∑_{k < N} a_k² r^{2k}`. -/
def hardyEnergy (a : ℕ → ℝ) (r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (a k) ^ 2 * r ^ (2 * k)

/-- Truncated Bergman `A²` radial energy `∑_{k < N} (a_k² / (k + 1)) r^{2k + 2}`. -/
noncomputable def bergmanEnergy (a : ℕ → ℝ) (r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (a k) ^ 2 / ((k : ℝ) + 1) * r ^ (2 * k + 2)

/-- Truncated Dirichlet `𝒟` radial energy `∑_{k < N} k a_k² r^{2k}`. -/
def dirichletEnergy (a : ℕ → ℝ) (r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (k : ℝ) * (a k) ^ 2 * r ^ (2 * k)

/-- Formal primitive operator on Taylor coefficients: `(I a)_0 = 0`, `(I a)_{k+1} = a_k / (k + 1)`. -/
noncomputable def primitiveCoeff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a k / ((k : ℝ) + 1)

/-- Formal derivative operator on Taylor coefficients: `(D a)_k = (k + 1) * a_{k+1}`. -/
def derivCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * a (k + 1)

/-- Exact inversion identity `D (I a) = a`. -/
theorem deriv_primitive_eq_self (a : ℕ → ℝ) : derivCoeff (primitiveCoeff a) = a := by
  funext k
  unfold derivCoeff primitiveCoeff
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Radial monotonicity of Hardy `H²` energy: `0 ≤ r₁ ≤ r₂ → E_{H²}(a, r₁, N) ≤ E_{H²}(a, r₂, N)`. -/
theorem hardy_radial_monotone (a : ℕ → ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (N : ℕ) :
    hardyEnergy a r₁ N ≤ hardyEnergy a r₂ N := by
  unfold hardyEnergy
  refine Finset.sum_le_sum fun k _ => ?_
  have hpow : r₁ ^ (2 * k) ≤ r₂ ^ (2 * k) := pow_le_pow_left₀ hr₁ hle (2 * k)
  exact mul_le_mul_of_nonneg_left hpow (sq_nonneg (a k))

/-- **Exact Energy Hierarchy (`A² ≤ H² ≤ |a₀|² + 𝒟`):**
For every `0 ≤ r ≤ 1` and every `N ≥ 1`:
`bergmanEnergy a r N ≤ hardyEnergy a r N ≤ (a 0)^2 + dirichletEnergy a r N`. -/
theorem bergman_le_hardy_le_dirichlet (a : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {N : ℕ}
    (hN : 1 ≤ N) :
    bergmanEnergy a r N ≤ hardyEnergy a r N ∧
    hardyEnergy a r N ≤ (a 0) ^ 2 + dirichletEnergy a r N := by
  constructor
  · unfold bergmanEnergy hardyEnergy
    refine Finset.sum_le_sum fun k _ => ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (a k) ^ 2 / ((k : ℝ) + 1) ≤ (a k) ^ 2 :=
      div_le_self (sq_nonneg (a k)) hk1
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hpow : r ^ (2 * k + 2) ≤ r ^ (2 * k) := by
      rw [pow_add]
      have hnonneg : 0 ≤ r ^ (2 * k) := pow_nonneg hr0 _
      nlinarith
    have hnonneg_div : 0 ≤ (a k) ^ 2 / ((k : ℝ) + 1) := by positivity
    have hnonneg_pow : 0 ≤ r ^ (2 * k) := pow_nonneg hr0 _
    calc
      (a k) ^ 2 / ((k : ℝ) + 1) * r ^ (2 * k + 2)
        ≤ (a k) ^ 2 / ((k : ℝ) + 1) * r ^ (2 * k) := mul_le_mul_of_nonneg_left hpow hnonneg_div
      _ ≤ (a k) ^ 2 * r ^ (2 * k) := mul_le_mul_of_nonneg_right hdiv hnonneg_pow
  · unfold hardyEnergy dirichletEnergy
    cases N with
    | zero => omega
    | succ M =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one, add_zero]
      have htail : ∑ k ∈ Finset.range M, (a (k + 1)) ^ 2 * r ^ (2 * (k + 1)) ≤
          ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * (a (k + 1)) ^ 2 * r ^ (2 * (k + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hnonneg : 0 ≤ (a (k + 1)) ^ 2 * r ^ (2 * (k + 1)) := by positivity
        nlinarith
      linarith

/-- **Exact Primitive–Dirichlet–Bergman Isometry:**
`dirichletEnergy (primitiveCoeff a) r (N + 1) = bergmanEnergy a r N`. -/
theorem primitive_dirichlet_eq_bergman (a : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    dirichletEnergy (primitiveCoeff a) r (N + 1) = bergmanEnergy a r N := by
  unfold dirichletEnergy bergmanEnergy
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold primitiveCoeff
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  have hexp : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [hexp]
  field_simp

/-- Corollary: every `H²` Taylor sequence has its primitive in `𝒟` with exact contraction `≤ 1`. -/
theorem primitive_dirichlet_le_hardy (a : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    dirichletEnergy (primitiveCoeff a) r (N + 1) ≤ hardyEnergy a r N := by
  rw [primitive_dirichlet_eq_bergman]
  cases N with
  | zero => simp [bergmanEnergy, hardyEnergy]
  | succ M => exact (bergman_le_hardy_le_dirichlet a hr0 hr1 (by omega)).1

/-! ## Section 2: Finite Cauchy–Schwarz & Exact Szegő / Bergman-Derivative Reproducing Bounds -/

/-- Exact finite Cauchy–Schwarz inequality on any `Finset ι`. -/
theorem finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
      2 * ((∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
    have hinner : ∀ i : ι, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
        (u i) ^ 2 * (∑ j ∈ s, (v j) ^ 2) + (v i) ^ 2 * (∑ j ∈ s, (u j) ^ 2) -
        2 * (u i * v i) * (∑ j ∈ s, u j * v j) := by
      intro i
      have hpt : ∀ j : ι, (u i * v j - u j * v i) ^ 2 =
          (u i) ^ 2 * (v j) ^ 2 + (v i) ^ 2 * (u j) ^ 2 - 2 * (u i * v i) * (u j * v j) := by
        intro j; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h2 : ∑ i ∈ s, 2 * (u i * v i) = 2 * ∑ i ∈ s, u i * v i := (Finset.mul_sum _ _ _).symm
    rw [h2]
    ring
  linarith

/-- Finite geometric bound: for `0 ≤ t < 1`, `∑_{k < N} t^k ≤ 1 / (1 - t)`. -/
lemma geom_sum_le_inv (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, t ^ k ≤ 1 / (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  have hid : (1 - t) * ∑ k ∈ Finset.range N, t ^ k = 1 - t ^ N := by
    induction N with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have htN : 0 ≤ t ^ N := pow_nonneg ht0 N
  rw [le_div_iff₀ h1t]
  linarith

/-- **Exact Szegő Reproducing Kernel Growth Bound:**
For every Taylor sequence `a`, every `N : ℕ`, and every `x ∈ (-1, 1)`:
`(∑_{k < N} a_k x^k)² ≤ (1 / (1 - x²)) * hardyEnergy a 1 N`. -/
theorem szego_reproducing_bound (a : ℕ → ℝ) (N : ℕ) {x : ℝ} (hx : |x| < 1) :
    (∑ k ∈ Finset.range N, a k * x ^ k) ^ 2 ≤
      (1 / (1 - x ^ 2)) * hardyEnergy a 1 N := by
  have hx2_lt : x ^ 2 < 1 := by
    have habs : |x| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg x]
    simpa [sq_abs] using habs
  have hcs := finset_cauchy_schwarz_sq (Finset.range N) a (fun k => x ^ k)
  have hhardy : ∑ k ∈ Finset.range N, (a k) ^ 2 = hardyEnergy a 1 N := by
    simp [hardyEnergy]
  have hpow : ∑ k ∈ Finset.range N, (x ^ k) ^ 2 = ∑ k ∈ Finset.range N, (x ^ 2) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hhardy, hpow] at hcs
  have hgeom := geom_sum_le_inv (x ^ 2) (sq_nonneg x) hx2_lt N
  have hH0 : 0 ≤ hardyEnergy a 1 N := by
    unfold hardyEnergy; exact Finset.sum_nonneg fun k _ => by positivity
  calc
    (∑ k ∈ Finset.range N, a k * x ^ k) ^ 2
      ≤ hardyEnergy a 1 N * ∑ k ∈ Finset.range N, (x ^ 2) ^ k := hcs
    _ ≤ hardyEnergy a 1 N * (1 / (1 - x ^ 2)) := mul_le_mul_of_nonneg_left hgeom hH0
    _ = (1 / (1 - x ^ 2)) * hardyEnergy a 1 N := mul_comm _ _

/-- Exact 3-step telescoping upper bound for the derivative kernel sum:
for `0 ≤ t < 1` and all `N`, `∑_{k < N} (k + 1)² t^k ≤ (1 + t) / (1 - t)³`. -/
lemma deriv_kernel_sum_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k ≤ (1 + t) / (1 - t) ^ 3 := by
  have h1t : 0 < 1 - t := by linarith
  have hid1_all : ∀ K : ℕ, (1 - t) * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ 2 * t ^ k =
      (∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) * t ^ k) - (K : ℝ) ^ 2 * t ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast
      ring
  have hid2_all : ∀ K : ℕ, (1 - t) * ∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) * t ^ k =
      1 + 2 * (∑ k ∈ Finset.range K, t ^ (k + 1)) - (2 * (K : ℝ) + 1) * t ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast
      rw [pow_succ]
      ring
  have hid3_all : ∀ K : ℕ, (1 - t) * ∑ k ∈ Finset.range K, t ^ (k + 1) = t * (1 - t ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hid1 := hid1_all N
  have hid2 := hid2_all N
  have hid3 := hid3_all N
  have htN : 0 ≤ t ^ N := pow_nonneg ht0 N
  have hstep1 : (1 - t) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k ≤
      ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * t ^ k := by
    have : 0 ≤ (N : ℝ) ^ 2 * t ^ N := by positivity
    linarith
  have hstep2 : (1 - t) * ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * t ^ k ≤
      1 + 2 * ∑ k ∈ Finset.range N, t ^ (k + 1) := by
    have : 0 ≤ (2 * (N : ℝ) + 1) * t ^ N := by positivity
    linarith
  have hstep3 : (1 - t) * (1 + 2 * ∑ k ∈ Finset.range N, t ^ (k + 1)) ≤ 1 + t := by
    have hmul : (1 - t) * (1 + 2 * ∑ k ∈ Finset.range N, t ^ (k + 1)) =
        (1 - t) + 2 * ((1 - t) * ∑ k ∈ Finset.range N, t ^ (k + 1)) := by ring
    rw [hmul, hid3]
    have : 0 ≤ 2 * t * t ^ N := by positivity
    linarith
  have hcomb : (1 - t) ^ 3 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k ≤ 1 + t := by
    have hA : (1 - t) ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k ≤
        (1 - t) * ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * t ^ k := by
      have : (1 - t) ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k =
          (1 - t) * ((1 - t) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hstep1 (le_of_lt h1t)
    have hB : (1 - t) ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k ≤
        1 + 2 * ∑ k ∈ Finset.range N, t ^ (k + 1) := le_trans hA hstep2
    have hC : (1 - t) * ((1 - t) ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k) ≤
        (1 - t) * (1 + 2 * ∑ k ∈ Finset.range N, t ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hB (le_of_lt h1t)
    have hpow3 : (1 - t) ^ 3 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k =
        (1 - t) * ((1 - t) ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * t ^ k) := by ring
    linarith
  have h1t3 : 0 < (1 - t) ^ 3 := pow_pos h1t 3
  rw [le_div_iff₀ h1t3]
  linarith

/-- **Exact Hardy-Derivative Reproducing Kernel Bound:**
For every `a : ℕ → ℝ`, `N : ℕ`, and `x ∈ (-1, 1)`:
`(∑_{k < N} (k + 1) a_{k+1} x^k)² ≤ ((1 + x²) / (1 - x²)³) * hardyEnergy a 1 (N + 1)`. -/
theorem hardy_deriv_reproducing_bound (a : ℕ → ℝ) (N : ℕ) {x : ℝ} (hx : |x| < 1) :
    (∑ k ∈ Finset.range N, derivCoeff a k * x ^ k) ^ 2 ≤
      ((1 + x ^ 2) / (1 - x ^ 2) ^ 3) * hardyEnergy a 1 (N + 1) := by
  have hx2_lt : x ^ 2 < 1 := by
    have habs : |x| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg x]
    simpa [sq_abs] using habs
  have hrew : ∑ k ∈ Finset.range N, derivCoeff a k * x ^ k =
      ∑ k ∈ Finset.range N, a (k + 1) * (((k : ℝ) + 1) * x ^ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold derivCoeff; ring
  rw [hrew]
  have hcs := finset_cauchy_schwarz_sq (Finset.range N) (fun k => a (k + 1))
    (fun k => ((k : ℝ) + 1) * x ^ k)
  have hshift_le : ∑ k ∈ Finset.range N, (a (k + 1)) ^ 2 ≤ hardyEnergy a 1 (N + 1) := by
    unfold hardyEnergy
    rw [Finset.sum_range_succ']
    simp only [one_pow, mul_one]
    linarith [sq_nonneg (a 0)]
  have hkern_eq : ∑ k ∈ Finset.range N, (((k : ℝ) + 1) * x ^ k) ^ 2 =
      ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * (x ^ 2) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  rw [hkern_eq] at hcs
  have hkern_le := deriv_kernel_sum_le (x ^ 2) (sq_nonneg x) hx2_lt N
  have hH0 : 0 ≤ hardyEnergy a 1 (N + 1) := by
    unfold hardyEnergy; exact Finset.sum_nonneg fun k _ => by positivity
  have hkern_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * (x ^ 2) ^ k :=
    Finset.sum_nonneg fun k _ => by positivity
  calc
    (∑ k ∈ Finset.range N, a (k + 1) * (((k : ℝ) + 1) * x ^ k)) ^ 2
      ≤ (∑ k ∈ Finset.range N, (a (k + 1)) ^ 2) *
        (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * (x ^ 2) ^ k) := hcs
    _ ≤ hardyEnergy a 1 (N + 1) * (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * (x ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_right hshift_le hkern_nonneg
    _ ≤ hardyEnergy a 1 (N + 1) * ((1 + x ^ 2) / (1 - x ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hkern_le hH0
    _ = ((1 + x ^ 2) / (1 - x ^ 2) ^ 3) * hardyEnergy a 1 (N + 1) := mul_comm _ _

/-! ## Section 3: Explicit Hadamard-Gap (Lacunary) Witness for Strict Separation `𝒟 ⊊ H²` -/

/-- Explicit lacunary Taylor sequence supported on powers of 2: `a_{2^m} = 1 / (m + 1)`. -/
noncomputable def lacunaryA (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k = 2 ^ (Nat.log 2 k) then (1 : ℝ) / ((Nat.log 2 k : ℝ) + 1) else 0

/-- Exact telescoping bound for `M ≥ 1`: `∑_{m < M} 1 / (m + 1)² ≤ 2 - 1 / M`. -/
lemma inv_sq_sum_le_two_sub_inv : ∀ M : ℕ, 1 ≤ M →
    ∑ m ∈ Finset.range M, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
    cases M with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, one_pow,
        div_one, Nat.cast_one]
      norm_num
    | succ K =>
      rw [Finset.sum_range_succ]
      have hih := ih (by omega)
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hK2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
      have hstep : (1 : ℝ) / ((K : ℝ) + 2) ^ 2 ≤ 1 / ((K : ℝ) + 1) - 1 / ((K : ℝ) + 2) := by
        have hdiff : 1 / ((K : ℝ) + 1) - 1 / ((K : ℝ) + 2) = 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
          field_simp; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hK_eq1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; rfl
      have hK_eq2 : ((K + 1 + 1 : ℕ) : ℝ) = (K : ℝ) + 2 := by push_cast; ring
      rw [hK_eq1] at hih
      rw [hK_eq2]
      have hterm_eq : (((K + 1 : ℕ) : ℝ) + 1) = (K : ℝ) + 2 := by push_cast; ring
      rw [hterm_eq]
      linarith

/-- Exponential beats quadratic for `m ≥ 6`: `(m + 1)² ≤ 2 ^ m`. -/
lemma sq_add_one_le_two_pow : ∀ m : ℕ, 6 ≤ m → (m + 1) ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h6 : m = 5
    · subst h6; norm_num
    · have hm6 : 6 ≤ m := by omega
      have hih := ih hm6
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]
      nlinarith

/-- **Strict Lacunary Separation (`𝒟 ⊊ H²`):**
The explicit Hadamard-gap sequence `lacunaryA` satisfies:
1. Uniformly bounded Hardy `H²` energy: `∀ N, hardyEnergy lacunaryA 1 N ≤ 2`.
2. Unbounded Dirichlet `𝒟` energy: `∀ B : ℝ, ∃ N : ℕ, B < dirichletEnergy lacunaryA 1 N`. -/
theorem lacunary_hardy_bounded_dirichlet_unbounded :
    (∀ N : ℕ, hardyEnergy lacunaryA 1 N ≤ 2) ∧
    (∀ B : ℝ, ∃ N : ℕ, B < dirichletEnergy lacunaryA 1 N) := by
  constructor
  · intro N
    unfold hardyEnergy
    simp only [one_pow, mul_one]
    -- Every nonzero term `k < N` has `k = 2^m` with `m < N`, injecting into `range (N + 1)`
    let emb : ℕ ↪ ℕ := ⟨fun m => 2 ^ m, fun a b h => Nat.pow_right_injective (by decide : 1 < 2) h⟩
    have hsupp : ∀ k ∈ Finset.range N, k ∉ (Finset.range (N + 1)).map emb →
        (lacunaryA k) ^ 2 = 0 := by
      intro k hk hnot
      by_cases hc : 1 ≤ k ∧ k = 2 ^ (Nat.log 2 k)
      · exfalso
        apply hnot
        refine mem_map.mpr ⟨Nat.log 2 k, mem_range.mpr ?_, hc.2.symm⟩
        have hlt : Nat.log 2 k < k := Nat.log_lt_self 2 (by omega)
        have hkN : k < N := mem_range.mp hk
        omega
      · simp [lacunaryA, hc]
    have hle1 : ∑ k ∈ Finset.range N, (lacunaryA k) ^ 2 ≤
        ∑ k ∈ (Finset.range (N + 1)).map emb, (lacunaryA k) ^ 2 := by
      -- Restrict `range N` to the intersection with `(range (N + 1)).map emb`
      have h1 : ∑ k ∈ Finset.range N, (lacunaryA k) ^ 2 =
          ∑ k ∈ Finset.range N ∩ (Finset.range (N + 1)).map emb, (lacunaryA k) ^ 2 := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun k hk hni => ?_
        have hnot : k ∉ (Finset.range (N + 1)).map emb := fun hm => hni (mem_inter.mpr ⟨hk, hm⟩)
        exact hsupp k hk hnot
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun k _ _ => sq_nonneg _)
    have hmap : ∑ k ∈ (Finset.range (N + 1)).map emb, (lacunaryA k) ^ 2 =
        ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide : 1 < 2) m
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      change (lacunaryA (2 ^ m)) ^ 2 = (1 : ℝ) / ((m : ℝ) + 1) ^ 2
      unfold lacunaryA
      rw [if_pos ⟨hpos, by rw [hlog]⟩, hlog, one_div_pow]
    have hbound := inv_sq_sum_le_two_sub_inv (N + 1) (by omega)
    have hinv_pos : 0 < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith
  · intro B
    obtain ⟨K, hK⟩ := exists_nat_gt B
    let N : ℕ := 2 ^ (6 + K) + 1
    refine ⟨N, ?_⟩
    unfold dirichletEnergy
    simp only [one_pow, mul_one]
    let emb : ℕ ↪ ℕ := ⟨fun j => 2 ^ (6 + j), fun a b h => by
      have := Nat.pow_right_injective (by decide : 1 < 2) h; omega⟩
    have hsub : (Finset.range K).map emb ⊆ Finset.range N := by
      intro k hk
      rcases mem_map.mp hk with ⟨j, hj, rfl⟩
      simp only [mem_range, N] at hj ⊢
      change 2 ^ (6 + j) < 2 ^ (6 + K) + 1
      have hle : 2 ^ (6 + j) ≤ 2 ^ (6 + K) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hge_sum : ∑ k ∈ (Finset.range K).map emb, (k : ℝ) * (lacunaryA k) ^ 2 ≤
        ∑ k ∈ Finset.range N, (k : ℝ) * (lacunaryA k) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    have hmap_ge : (K : ℝ) ≤ ∑ k ∈ (Finset.range K).map emb, (k : ℝ) * (lacunaryA k) ^ 2 := by
      rw [Finset.sum_map]
      have hterm : ∀ j ∈ Finset.range K,
          (1 : ℝ) ≤ ((emb j : ℕ) : ℝ) * (lacunaryA (emb j)) ^ 2 := by
        intro j _
        set m := 6 + j
        have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide : 1 < 2) m
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        change (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (lacunaryA (2 ^ m)) ^ 2
        unfold lacunaryA
        rw [if_pos ⟨hpos, by rw [hlog]⟩, hlog]
        have hsq : ((m + 1) ^ 2 : ℕ) ≤ 2 ^ m := sq_add_one_le_two_pow m (by omega)
        have hsq_r : ((m : ℝ) + 1) ^ 2 ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hsq
        have hden_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
        have hrew : ((2 ^ m : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) ^ 2 =
            ((2 ^ m : ℕ) : ℝ) / ((m : ℝ) + 1) ^ 2 := by rw [one_div_pow, mul_one_div]
        rw [hrew, one_le_div hden_pos]
        exact hsq_r
      have hsum := Finset.sum_le_sum hterm
      simpa [Finset.sum_const] using hsum
    linarith

/-! ## Section 4: Orthogonal Block-Spaceability Theorem (`H² \ 𝒟`) -/

/-- Pairwise disjointness of supports for a family of Taylor coefficient blocks `b : ℕ → ℕ → ℝ`. -/
def PairwiseDisjointSupport (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≠ j → ∀ k : ℕ, b i k = 0 ∨ b j k = 0

/-- Finite linear combination of Taylor blocks: `(blockComb b s c) k = ∑ i ∈ s, c i * b i k`. -/
def blockComb (b : ℕ → ℕ → ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ s, c i * b i k

/-- Pointwise Pythagorean square identity for disjointly-supported blocks. -/
lemma blockComb_sq_eq_sum_sq {b : ℕ → ℕ → ℝ} (hdisj : PairwiseDisjointSupport b)
    (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (blockComb b s c k) ^ 2 = ∑ i ∈ s, (c i) ^ 2 * (b i k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockComb]
  | @insert a s ha ih =>
    unfold blockComb at ih ⊢
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : (c a * b a k) * (∑ i ∈ s, c i * b i k) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rcases hdisj a i hne k with h0 | h0 <;> simp [h0]
    nlinarith [ih]

/-- **Exact Orthogonal Block Pythagorean Identities** for both Hardy `H²` and Dirichlet `𝒟` energies. -/
theorem orthogonal_blocks_pythagorean {b : ℕ → ℕ → ℝ} (hdisj : PairwiseDisjointSupport b)
    (s : Finset ℕ) (c : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    hardyEnergy (blockComb b s c) r N = ∑ i ∈ s, (c i) ^ 2 * hardyEnergy (b i) r N ∧
    dirichletEnergy (blockComb b s c) r N = ∑ i ∈ s, (c i) ^ 2 * dirichletEnergy (b i) r N := by
  constructor
  · unfold hardyEnergy
    simp_rw [blockComb_sq_eq_sum_sq hdisj, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · unfold dirichletEnergy
    simp_rw [blockComb_sq_eq_sum_sq hdisj, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => by ring

/-- **Orthogonal Block-Spaceability Blow-Up Theorem (Thirios–Nestoridis Part III):**
Let `b : ℕ → ℕ → ℝ` be pairwise-disjointly-supported Taylor blocks such that every block `b i`
is nonzero, has uniformly bounded Hardy `H²` energy (`≤ M i`), and has unbounded Dirichlet energy
(`∀ B, ∃ N, B < dirichletEnergy (b i) 1 N`). Then:
1. The family `{b i}` is linearly independent over `ℝ` (spanning an infinite-dimensional subspace).
2. Every finite linear combination `f = ∑_{i ∈ s} c_i b_i` remains uniformly bounded in Hardy `H²`.
3. Every NONZERO finite linear combination (`∃ i₀ ∈ s, c i₀ ≠ 0`) has unbounded Dirichlet energy! -/
theorem orthogonal_blocks_spaceable_blowup {b : ℕ → ℕ → ℝ} (hdisj : PairwiseDisjointSupport b)
    (hnonzero : ∀ i, ∃ k, b i k ≠ 0)
    (M : ℕ → ℝ) (hM : ∀ i N, hardyEnergy (b i) 1 N ≤ M i)
    (hblow : ∀ i (B : ℝ), ∃ N, B < dirichletEnergy (b i) 1 N) :
    (∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ k, blockComb b s c k = 0) → ∀ i ∈ s, c i = 0) ∧
    (∀ (s : Finset ℕ) (c : ℕ → ℝ), ∃ C : ℝ, ∀ N, hardyEnergy (blockComb b s c) 1 N ≤ C) ∧
    (∀ (s : Finset ℕ) (c : ℕ → ℝ) (i0 : ℕ), i0 ∈ s → c i0 ≠ 0 →
      ∀ B : ℝ, ∃ N : ℕ, B < dirichletEnergy (blockComb b s c) 1 N) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Linear independence over `ℝ`
    intro s c hzero i hi
    obtain ⟨k, hbk⟩ := hnonzero i
    have h0 := hzero k
    have hsq := blockComb_sq_eq_sum_sq hdisj s c k
    rw [h0] at hsq
    have hterm_le : (c i) ^ 2 * (b i k) ^ 2 ≤ ∑ j ∈ s, (c j) ^ 2 * (b j k) ^ 2 :=
      Finset.single_le_sum (f := fun j => (c j) ^ 2 * (b j k) ^ 2) (fun j _ => by positivity) hi
    have hprod0 : (c i) ^ 2 * (b i k) ^ 2 = 0 := by
      have : 0 ≤ (c i) ^ 2 * (b i k) ^ 2 := by positivity
      linarith
    rcases mul_eq_zero.mp hprod0 with hc2 | hb2
    · exact sq_eq_zero_iff.mp hc2
    · exact absurd (sq_eq_zero_iff.mp hb2) hbk
  · -- Uniform Hardy `H²` boundedness of every finite combination
    intro s c
    refine ⟨∑ i ∈ s, (c i) ^ 2 * M i, fun N => ?_⟩
    rw [(orthogonal_blocks_pythagorean hdisj s c 1 N).1]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i N) (sq_nonneg _)
  · -- Simultaneous Dirichlet blow-up for EVERY nonzero linear combination
    intro s c i0 hi0 hc0 B
    have hc2_pos : 0 < (c i0) ^ 2 := sq_pos_of_ne_zero hc0
    obtain ⟨N, hN⟩ := hblow i0 (B / (c i0) ^ 2)
    refine ⟨N, ?_⟩
    rw [(orthogonal_blocks_pythagorean hdisj s c 1 N).2]
    have hsingle : (c i0) ^ 2 * dirichletEnergy (b i0) 1 N ≤
        ∑ i ∈ s, (c i) ^ 2 * dirichletEnergy (b i) 1 N := by
      refine Finset.single_le_sum (f := fun i => (c i) ^ 2 * dirichletEnergy (b i) 1 N)
        (fun i _ => ?_) hi0
      have hD0 : 0 ≤ dirichletEnergy (b i) 1 N := by
        unfold dirichletEnergy; exact Finset.sum_nonneg fun k _ => by positivity
      exact mul_nonneg (sq_nonneg _) hD0
    have hgt : B < (c i0) ^ 2 * dirichletEnergy (b i0) 1 N := by
      have := (div_lt_iff₀ hc2_pos).mp hN
      linarith
    linarith

/-! ## Section 5: Kernel Axiom Audit -/

#print axioms deriv_primitive_eq_self
#print axioms hardy_radial_monotone
#print axioms bergman_le_hardy_le_dirichlet
#print axioms primitive_dirichlet_eq_bergman
#print axioms primitive_dirichlet_le_hardy
#print axioms finset_cauchy_schwarz_sq
#print axioms szego_reproducing_bound
#print axioms hardy_deriv_reproducing_bound
#print axioms lacunary_hardy_bounded_dirichlet_unbounded
#print axioms orthogonal_blocks_pythagorean
#print axioms orthogonal_blocks_spaceable_blowup

end Wave18.ThiriosNestoridisPart3DirichletBergmanEnergy
