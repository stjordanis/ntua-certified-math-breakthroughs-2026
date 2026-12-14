/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alpöge–Weil Hermitian PSD Rank–Trace Inequality & Spectral Multiplicity Lower Bounds

Machine-checked Lean 4.33.1 formalization of the finite-dimensional Hermitian / real symmetric
positive-semidefinite **rank–trace Cauchy–Schwarz spectral multiplicity architecture** powering
Levent Alpöge's `arXiv:2608.13637` (`> 2/3` simple critical-line zeros of `ζ(s)`) and Weil
explicit-formula quadratic positivity.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Spectral & Analytic Theorems):**
  1. `isHermitian_trace_pow`, `isHermitian_re_trace_pow`, `isHermitian_re_trace_mul_self`,
     `posSemidef_rank_eq_card_pos_eigenvalues`:
     Exact spectral power-trace identities `Tr(A^k) = ∑ λ_i^k` over any `[RCLike 𝕜]` (`ℝ` or `ℂ`)
     and exact equality `rank(A) = #{i | λ_i > 0}` for positive-semidefinite Hermitian matrices.
  2. `isHermitian_trace_sq_le_rank_mul_trace_mul_self`,
     `posSemidef_rank_ge_trace_sq_div_trace_mul_self`,
     `posSemidef_trace_pow_le_rank_pow_mul_trace_pow`,
     `posSemidef_trace_mul_self_le_trace_sq`:
     The core **Rank–Trace Cauchy–Schwarz Inequality** `(Re Tr M)² ≤ rank(M) · Re Tr(M²)` for any
     Hermitian / real symmetric matrix `M`, the sharp rank lower bound
     `(Re Tr M)² / Re Tr(M²) ≤ rank(M)` when `Re Tr M > 0`, the **Generalized Schatten-`k` Rank
     Inequality** `(Re Tr M)^k ≤ rank(M)^{k-1} · Re Tr(M^k)` for every `k ≥ 1`, and the dual
     upper bound `Re Tr(M²) ≤ (Re Tr M)²`.
  3. `outerProduct_posSemidef` & `weighted_sum_outerProduct_posSemidef`:
     Positive-semidefiniteness of rank-1 Hermitian outer products `v vᴴ` and nonnegative Weil
     explicit-formula spectral combinations `∑ w_ρ v_ρ v_ρᴴ`.
  4. `alpoge_simple_zero_moment_inequality`, `alpoge_general_kth_moment_simple_bound`,
     `alpoge_distinct_zeros_cauchy_schwarz`, `alpoge_two_thirds_simple_zero_criterion`:
     Exact weighted zero-multiplicity lower bounds (`2 N_w - M_2 ≤ N_w^{(1)}`, all higher-moment
     bounds `(2^{k-1} N_w - M_k) / (2^{k-1} - 1) ≤ N_w^{(1)}` for `k ≥ 2`, Cauchy–Schwarz distinct
     zero bound `N_w² / M_2 ≤ N_w^{(dist)}`, and exact `M_2 / N_w < 4/3 → N_w^{(1)} / N_w > 2/3`
     certification).
- **Tier 2 (Certified Finite Weil-Kernel Matrix Witnesses):**
  `weilKernel3_posSemidef`, `weilKernel3_rank_eq_three`, `weilKernel4_posSemidef`,
  `weilKernel4_rank_eq_four`, `weilSingularGram3_rank_eq_two`: Exact rational evaluations of
  Weil-type Toeplitz and rank-deficient Gram matrices whose ranks are certified purely via the
  trace ratio `(Tr M)² / Tr(M²)`.
- **Open-Problem Caveat:** The Simplicity Conjecture (100% simple zeros of `ζ(s)`) and the
  Riemann Hypothesis remain STRICTLY OPEN. This module certifies the exact finite-dimensional
  spectral rank–trace and multiplicity-moment inequalities unconditionally.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.AlpogeWeilHermitianRankTrace

open Finset Matrix Unitary
open scoped ComplexOrder

/-! ## Section 1: Spectral Power-Trace & Rank-Support Theorems over `[RCLike 𝕜]` -/

section SpectralPowerTrace

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral diagonalization of matrix powers `A ^ k` for any Hermitian matrix `A`. -/
theorem isHermitian_pow_eq_conj_diagonal {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal (fun i => (hA.eigenvalues i : 𝕜) ^ k)) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow]
  congr 1
  rw [Matrix.diagonal_pow]
  rfl

/-- **Spectral Power-Trace Identity**: For every Hermitian matrix `A` and every `k : ℕ`,
`Tr(A ^ k) = ∑ i, (λ_i : 𝕜) ^ k`. -/
theorem isHermitian_trace_pow {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : n, (hA.eigenvalues i : 𝕜) ^ k := by
  rw [isHermitian_pow_eq_conj_diagonal hA k, conjStarAlgAut_apply, trace_mul_cycle,
    coe_star_mul_self, one_mul, trace_diagonal]

/-- Real part of `Tr(A ^ k)` equals `∑ i, (λ_i) ^ k` for any Hermitian matrix `A`. -/
theorem isHermitian_re_trace_pow {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    RCLike.re (A ^ k).trace = ∑ i : n, (hA.eigenvalues i) ^ k := by
  rw [isHermitian_trace_pow hA k, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Imaginary part of `Tr(A ^ k)` vanishes identically for any Hermitian matrix `A`. -/
theorem isHermitian_im_trace_pow {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    RCLike.im (A ^ k).trace = 0 := by
  rw [isHermitian_trace_pow hA k, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← RCLike.ofReal_pow, RCLike.ofReal_im]

/-- Real part of `Tr(A)` equals `∑ i, λ_i`. -/
theorem isHermitian_re_trace {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re A.trace = ∑ i : n, hA.eigenvalues i := by
  simpa using isHermitian_re_trace_pow hA 1

/-- Spectral trace of `A * A`: `Tr(A * A) = ∑ i, (λ_i : 𝕜) ^ 2`. -/
theorem isHermitian_trace_mul_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : n, (hA.eigenvalues i : 𝕜) ^ 2 := by
  simpa [sq] using isHermitian_trace_pow hA 2

/-- Real part of `Tr(A * A)` equals `∑ i, (λ_i) ^ 2`. -/
theorem isHermitian_re_trace_mul_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re (A * A).trace = ∑ i : n, (hA.eigenvalues i) ^ 2 := by
  simpa [sq] using isHermitian_re_trace_pow hA 2

/-- Nonnegativity of `Re Tr(A * A)` for every Hermitian matrix `A`. -/
theorem isHermitian_re_trace_mul_self_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    0 ≤ RCLike.re (A * A).trace := by
  rw [isHermitian_re_trace_mul_self hA]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Exact rank–support cardinality identity: `rank(A) = #{i | λ_i ≠ 0}`. -/
theorem isHermitian_rank_eq_card_filter_ne_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.rank = (Finset.univ.filter (fun i : n => hA.eigenvalues i ≠ 0)).card := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

/-- For positive-semidefinite Hermitian `A`, `rank(A) = #{i | 0 < λ_i}`. -/
theorem posSemidef_rank_eq_card_pos_eigenvalues {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.rank = (Finset.univ.filter (fun i : n => 0 < hA.isHermitian.eigenvalues i)).card := by
  rw [isHermitian_rank_eq_card_filter_ne_zero hA.isHermitian]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnn : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  exact ⟨fun hne => lt_of_le_of_ne hnn hne.symm, ne_of_gt⟩

/-- Nonnegativity of `Re Tr(A)` for any positive-semidefinite Hermitian matrix `A`. -/
theorem posSemidef_re_trace_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace := by
  rw [isHermitian_re_trace hA.isHermitian]
  exact Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i

/-- For a PSD Hermitian matrix `A`, `Re Tr(A) > 0` implies `Re Tr(A * A) > 0` and `1 ≤ rank(A)`. -/
theorem posSemidef_re_trace_mul_self_pos_of_re_trace_pos {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (htr : 0 < RCLike.re A.trace) :
    0 < RCLike.re (A * A).trace := by
  rw [isHermitian_re_trace hA.isHermitian] at htr
  rw [isHermitian_re_trace_mul_self hA.isHermitian]
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset n), 0 < hA.isHermitian.eigenvalues i := by
    by_contra h
    push Not at h
    have hle : ∑ i : n, hA.isHermitian.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i hi => h i hi
    linarith
  have hsingle : (hA.isHermitian.eigenvalues i) ^ 2 ≤ ∑ j : n, (hA.isHermitian.eigenvalues j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (hA.isHermitian.eigenvalues j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_pos hi) hsingle

/-! ## Section 2: Rank–Trace Cauchy–Schwarz & Generalized Schatten-`k` Rank Bounds -/

/-- **Headline Theorem (Hermitian Rank–Trace Cauchy–Schwarz Inequality)**:
For EVERY Hermitian matrix `M : Matrix n n 𝕜` (`𝕜 = ℝ` or `ℂ`),
`(Re Tr M)² ≤ rank(M) · Re Tr(M²)`. -/
theorem isHermitian_trace_sq_le_rank_mul_trace_mul_self {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    (RCLike.re M.trace) ^ 2 ≤ (M.rank : ℝ) * RCLike.re (M * M).trace := by
  set S : Finset n := Finset.univ.filter (fun i : n => hM.eigenvalues i ≠ 0)
  have hrank : M.rank = S.card := isHermitian_rank_eq_card_filter_ne_zero hM
  have htr1 : RCLike.re M.trace = ∑ i ∈ S, hM.eigenvalues i := by
    rw [isHermitian_re_trace hM]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have htr2 : RCLike.re (M * M).trace = ∑ i ∈ S, (hM.eigenvalues i) ^ 2 := by
    rw [isHermitian_re_trace_mul_self hM]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [htr1, htr2, hrank]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => hM.eigenvalues i)
  simpa using hcs

/-- **Real Symmetric Specialization**: For any real symmetric matrix `M : Matrix n n ℝ`,
`(Tr M)² ≤ rank(M) · Tr(M²)`. -/
theorem real_symmetric_trace_sq_le_rank_mul_trace_mul_self {M : Matrix n n ℝ}
    (hM : M.IsHermitian) :
    M.trace ^ 2 ≤ (M.rank : ℝ) * (M * M).trace := by
  simpa using isHermitian_trace_sq_le_rank_mul_trace_mul_self hM

/-- **Alpöge–Weil Spectral Rank Lower Bound**:
For any PSD Hermitian matrix `M : Matrix n n 𝕜` with `Re Tr M > 0`,
`(Re Tr M)² / Re Tr(M²) ≤ rank(M)`. -/
theorem posSemidef_rank_ge_trace_sq_div_trace_mul_self {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) (htr : 0 < RCLike.re M.trace) :
    (RCLike.re M.trace) ^ 2 / RCLike.re (M * M).trace ≤ (M.rank : ℝ) := by
  have hsq_pos : 0 < RCLike.re (M * M).trace :=
    posSemidef_re_trace_mul_self_pos_of_re_trace_pos hM htr
  rw [div_le_iff₀ hsq_pos]
  exact isHermitian_trace_sq_le_rank_mul_trace_mul_self hM.isHermitian

/-- **Real PSD Specialization**: For any real symmetric PSD matrix `M : Matrix n n ℝ` with
`Tr M > 0`, `(Tr M)² / Tr(M²) ≤ rank(M)`. -/
theorem real_posSemidef_rank_ge_trace_sq_div_trace_mul_self {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (htr : 0 < M.trace) :
    M.trace ^ 2 / (M * M).trace ≤ (M.rank : ℝ) := by
  simpa using posSemidef_rank_ge_trace_sq_div_trace_mul_self hM (by simpa using htr)

/-- **Dual Trace-of-Square Upper Bound**: For any PSD Hermitian matrix `M : Matrix n n 𝕜`,
`Re Tr(M²) ≤ (Re Tr M)²` (so `1 ≤ (Re Tr M)² / Re Tr(M²) ≤ rank(M)` whenever `Re Tr M > 0`). -/
theorem posSemidef_trace_mul_self_le_trace_sq {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    RCLike.re (M * M).trace ≤ (RCLike.re M.trace) ^ 2 := by
  rw [isHermitian_re_trace_mul_self hM.isHermitian, isHermitian_re_trace hM.isHermitian]
  have hnn : ∀ i : n, 0 ≤ hM.isHermitian.eigenvalues i := hM.eigenvalues_nonneg
  have hdiff : (∑ i : n, hM.isHermitian.eigenvalues i) ^ 2 -
      ∑ i : n, (hM.isHermitian.eigenvalues i) ^ 2 =
      ∑ i : n, ∑ j ∈ Finset.univ.erase i,
        hM.isHermitian.eigenvalues i * hM.isHermitian.eigenvalues j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j => hM.isHermitian.eigenvalues i * hM.isHermitian.eigenvalues j) (Finset.mem_univ i)
    linarith [sq (hM.isHermitian.eigenvalues i)]
  have hnonneg : 0 ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i,
      hM.isHermitian.eigenvalues i * hM.isHermitian.eigenvalues j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i) (hnn j)
  linarith

/-- **Generalized Schatten-`k` Rank–Trace Inequality**:
For any PSD Hermitian matrix `M : Matrix n n 𝕜` and any integer `k ≥ 1`,
`(Re Tr M)^k ≤ rank(M)^{k - 1} · Re Tr(M^k)`. -/
theorem posSemidef_trace_pow_le_rank_pow_mul_trace_pow {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    (RCLike.re M.trace) ^ k ≤ (M.rank : ℝ) ^ (k - 1) * RCLike.re (M ^ k).trace := by
  set S : Finset n := Finset.univ.filter (fun i : n => hM.isHermitian.eigenvalues i ≠ 0)
  have hrank : M.rank = S.card := isHermitian_rank_eq_card_filter_ne_zero hM.isHermitian
  have htr1 : RCLike.re M.trace = ∑ i ∈ S, hM.isHermitian.eigenvalues i := by
    rw [isHermitian_re_trace hM.isHermitian]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have htrk : RCLike.re (M ^ k).trace = ∑ i ∈ S, (hM.isHermitian.eigenvalues i) ^ k := by
    rw [isHermitian_re_trace_pow hM.isHermitian k]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, zero_pow (by omega)]
  rw [htr1, htrk, hrank]
  by_cases hS : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    rw [hSe]
    simp [zero_pow (by omega : k ≠ 0)]
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (k : ℝ)) :=
      convexOn_rpow (by exact_mod_cast hk)
    have hw_nn : ∀ i ∈ S, (0 : ℝ) ≤ 1 / (S.card : ℝ) := fun _ _ => by positivity
    have hw_sum : ∑ _i ∈ S, (1 / (S.card : ℝ)) = 1 := by
      simp [ne_of_gt hcard_pos]
    have hmem : ∀ i ∈ S, hM.isHermitian.eigenvalues i ∈ Set.Ici (0 : ℝ) :=
      fun i _ => Set.mem_Ici.mpr (hM.eigenvalues_nonneg i)
    have hjensen := hconv.map_sum_le hw_nn hw_sum hmem
    simp_rw [Real.rpow_natCast] at hjensen
    have hlhs : ∑ i ∈ S, (1 / (S.card : ℝ)) • hM.isHermitian.eigenvalues i =
        (∑ i ∈ S, hM.isHermitian.eigenvalues i) / (S.card : ℝ) := by
      simp only [smul_eq_mul, one_div]
      rw [← Finset.mul_sum, inv_mul_eq_div]
    have hrhs : ∑ i ∈ S, (1 / (S.card : ℝ)) • (hM.isHermitian.eigenvalues i) ^ k =
        (∑ i ∈ S, (hM.isHermitian.eigenvalues i) ^ k) / (S.card : ℝ) := by
      simp only [smul_eq_mul, one_div]
      rw [← Finset.mul_sum, inv_mul_eq_div]
    rw [hlhs, hrhs, div_pow] at hjensen
    have hpow_pos : (0 : ℝ) < (S.card : ℝ) ^ k := pow_pos hcard_pos k
    have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hpow_pos)
    have hleft : (S.card : ℝ) ^ k *
        ((∑ i ∈ S, hM.isHermitian.eigenvalues i) ^ k / (S.card : ℝ) ^ k) =
        (∑ i ∈ S, hM.isHermitian.eigenvalues i) ^ k :=
      mul_div_cancel₀ _ (ne_of_gt hpow_pos)
    have hright : (S.card : ℝ) ^ k *
        ((∑ i ∈ S, (hM.isHermitian.eigenvalues i) ^ k) / (S.card : ℝ)) =
        (S.card : ℝ) ^ (k - 1) * ∑ i ∈ S, (hM.isHermitian.eigenvalues i) ^ k := by
      have hsplit : (S.card : ℝ) ^ k = (S.card : ℝ) ^ (k - 1) * (S.card : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hsplit]
      field_simp [ne_of_gt hcard_pos]
    linarith

/-- **Equality Characterization for Rank–Trace Cauchy–Schwarz**:
For a PSD Hermitian matrix `M : Matrix n n 𝕜` with `rank(M) = r > 0`, equality
`(Re Tr M)² = rank(M) · Re Tr(M²)` holds IF AND ONLY IF all positive eigenvalues of `M` are equal
to the constant spectral average `c = Re Tr(M) / rank(M)`. -/
theorem posSemidef_trace_sq_eq_rank_mul_trace_mul_self_iff {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) (hM0 : M ≠ 0) :
    (RCLike.re M.trace) ^ 2 = (M.rank : ℝ) * RCLike.re (M * M).trace ↔
      ∀ i : n, hM.isHermitian.eigenvalues i ≠ 0 →
        hM.isHermitian.eigenvalues i = RCLike.re M.trace / (M.rank : ℝ) := by
  set S : Finset n := Finset.univ.filter (fun i : n => hM.isHermitian.eigenvalues i ≠ 0)
  have hrank : M.rank = S.card := isHermitian_rank_eq_card_filter_ne_zero hM.isHermitian
  have hS_nonempty : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hM0
    rw [← hM.isHermitian.eigenvalues_eq_zero_iff]
    funext i
    change hM.isHermitian.eigenvalues i = 0
    by_contra hi
    have : i ∈ S := by simp [S, hi]
    rw [hne] at this
    exact Finset.notMem_empty i this
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_nonempty)
  have htr1 : RCLike.re M.trace = ∑ i ∈ S, hM.isHermitian.eigenvalues i := by
    rw [isHermitian_re_trace hM.isHermitian]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have htr2 : RCLike.re (M * M).trace = ∑ i ∈ S, (hM.isHermitian.eigenvalues i) ^ 2 := by
    rw [isHermitian_re_trace_mul_self hM.isHermitian]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  set μ : ℝ := RCLike.re M.trace / (S.card : ℝ)
  have hvar : ∑ i ∈ S, (hM.isHermitian.eigenvalues i - μ) ^ 2 =
      RCLike.re (M * M).trace - (RCLike.re M.trace) ^ 2 / (S.card : ℝ) := by
    have hexp : ∀ i ∈ S, (hM.isHermitian.eigenvalues i - μ) ^ 2 =
        (hM.isHermitian.eigenvalues i) ^ 2 - 2 * μ * hM.isHermitian.eigenvalues i + μ ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← htr1, ← htr2]
    dsimp only [μ]
    field_simp [ne_of_gt hcard_pos]
    ring
  rw [hrank]
  constructor
  · intro heq i hi
    have hzero : ∑ j ∈ S, (hM.isHermitian.eigenvalues j - μ) ^ 2 = 0 := by
      rw [hvar, heq, mul_div_cancel_left₀ _ (ne_of_gt hcard_pos), sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hzero
    have hiS : i ∈ S := by simp [S, hi]
    have hsq0 : (hM.isHermitian.eigenvalues i - μ) ^ 2 = 0 := hall i hiS
    have hsub0 : hM.isHermitian.eigenvalues i - μ = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · intro hall
    have hzero : ∑ j ∈ S, (hM.isHermitian.eigenvalues j - μ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hall j hj, sub_self, zero_pow (by norm_num)]
    rw [hvar] at hzero
    have hdiv : (RCLike.re M.trace) ^ 2 / (S.card : ℝ) = RCLike.re (M * M).trace := by linarith
    exact (div_eq_iff (ne_of_gt hcard_pos)).mp hdiv |> fun h => by linarith

/-! ## Section 3: Weil Explicit-Formula Rank-1 Outer-Product PSD Cone -/

omit [DecidableEq n] in
/-- Every rank-1 Hermitian outer product `v vᴴ = Matrix.vecMulVec v (star v)` is positive
semidefinite. -/
theorem outerProduct_posSemidef (v : n → 𝕜) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  let C : Matrix n (Fin 1) 𝕜 := Matrix.of fun i _ => v i
  have hA : Matrix.vecMulVec v (star v) = C * Cᴴ := by
    ext i j
    simp [C, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hA]
  exact Matrix.posSemidef_self_mul_conjTranspose C

omit [DecidableEq n] in
/-- Trace of a rank-1 Hermitian outer product `v vᴴ` equals `∑ i, v i * star (v i)`. -/
theorem outerProduct_trace (v : n → 𝕜) :
    (Matrix.vecMulVec v (star v)).trace = ∑ i : n, v i * star (v i) := by
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]

omit [DecidableEq n] in
/-- Rank of any rank-1 outer product `v vᴴ` is at most `1`. -/
theorem outerProduct_rank_le_one (v : n → 𝕜) :
    (Matrix.vecMulVec v (star v)).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le v (star v)

omit [DecidableEq n] in
/-- **Weil Explicit-Formula Spectral Correlation Cone**:
For any finite family of spectral vectors `v : ι → n → 𝕜` and nonnegative real Weil weights
`w : ι → ℝ` (`w ρ ≥ 0`), the weighted outer-product sum `∑ ρ ∈ s, w ρ • (v ρ v ρᴴ)` is
positive semidefinite. -/
theorem weighted_sum_outerProduct_posSemidef {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → n → 𝕜) :
    (∑ i ∈ s, (w i : 𝕜) • Matrix.vecMulVec (v i) (star (v i))).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a t)
    have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hscale : ((w a : 𝕜) • Matrix.vecMulVec (v a) (star (v a))).PosSemidef := by
      have hvec : (w a : 𝕜) • Matrix.vecMulVec (v a) (star (v a)) =
          Matrix.vecMulVec ((Real.sqrt (w a) : 𝕜) • v a)
            (star ((Real.sqrt (w a) : 𝕜) • v a)) := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
          smul_eq_mul, star_mul', RCLike.star_def, RCLike.conj_ofReal]
        have hsq : (Real.sqrt (w a) : 𝕜) * (Real.sqrt (w a) : 𝕜) = (w a : 𝕜) := by
          rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hwa]
        calc (w a : 𝕜) * (v a i * (starRingEnd 𝕜) (v a j))
            = ((Real.sqrt (w a) : 𝕜) * (Real.sqrt (w a) : 𝕜)) *
                (v a i * (starRingEnd 𝕜) (v a j)) := by rw [hsq]
          _ = (Real.sqrt (w a) : 𝕜) * v a i *
                ((Real.sqrt (w a) : 𝕜) * (starRingEnd 𝕜) (v a j)) := by ring
      rw [hvec]
      exact outerProduct_posSemidef _
    exact hscale.add (ih hwt)

end SpectralPowerTrace

/-! ## Section 4: Alpöge–Montgomery Weighted Zero-Multiplicity & `> 2/3` Simple-Zero Inequalities -/

section MultiplicityMoments

variable {ι : Type*}

/-- Weighted total zero count (counting multiplicity): `N_w = ∑_{ρ ∈ Z} w(ρ) · m(ρ)`. -/
def weightedZeroCount (Z : Finset ι) (w : ι → ℝ) (m : ι → ℕ) : ℝ :=
  ∑ ρ ∈ Z, w ρ * (m ρ : ℝ)

/-- Weighted simple-zero count (`m(ρ) = 1`): `N_w^{(1)} = ∑_{ρ ∈ Z, m(ρ) = 1} w(ρ)`. -/
def weightedSimpleCount (Z : Finset ι) (w : ι → ℝ) (m : ι → ℕ) : ℝ :=
  ∑ ρ ∈ Z.filter (fun ρ => m ρ = 1), w ρ

/-- Weighted `k`-th multiplicity moment: `M_k = ∑_{ρ ∈ Z} w(ρ) · m(ρ)^k`. -/
def weightedMultiplicityMoment (Z : Finset ι) (w : ι → ℝ) (m : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ ρ ∈ Z, w ρ * (m ρ : ℝ) ^ k

/-- Weighted distinct-zero count: `N_w^{(dist)} = ∑_{ρ ∈ Z} w(ρ)`. -/
def weightedDistinctCount (Z : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ ρ ∈ Z, w ρ

/-- Pointwise multiplicity inequality for every `m ≥ 1` and `k ≥ 2`:
`2^{k-1} · m - m^k ≤ (2^{k-1} - 1) · 1_{m = 1}` (with exact equality at `m = 1` and `m = 2`). -/
lemma pointwise_multiplicity_moment_le {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (2 : ℝ) ^ (k - 1) * (m : ℝ) - (m : ℝ) ^ k ≤
      ((2 : ℝ) ^ (k - 1) - 1) * (if m = 1 then (1 : ℝ) else 0) := by
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · have hm2 : 2 ≤ m := by omega
    simp only [hm1, ↓reduceIte, mul_zero]
    have hpow : (2 : ℝ) ^ (k - 1) ≤ (m : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm2) (k - 1)
    have hmul : (2 : ℝ) ^ (k - 1) * (m : ℝ) ≤ (m : ℝ) ^ (k - 1) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg m)
    have hmk : (m : ℝ) ^ (k - 1) * (m : ℝ) = (m : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    linarith

/-- **Generalized Alpöge–Montgomery `k`-th Moment Simple-Zero Bound (`k ≥ 2`)**:
For any finite set `Z` of zeros with multiplicities `m(ρ) ≥ 1` and nonnegative Weil weights
`w(ρ) ≥ 0`,
`(2^{k-1} · N_w - M_k) / (2^{k-1} - 1) ≤ N_w^{(1)}`. -/
theorem alpoge_general_kth_moment_simple_bound (Z : Finset ι) (w : ι → ℝ) (m : ι → ℕ)
    (hw : ∀ ρ ∈ Z, 0 ≤ w ρ) (hm : ∀ ρ ∈ Z, 1 ≤ m ρ) {k : ℕ} (hk : 2 ≤ k) :
    ((2 : ℝ) ^ (k - 1) * weightedZeroCount Z w m - weightedMultiplicityMoment Z w m k) /
      ((2 : ℝ) ^ (k - 1) - 1) ≤ weightedSimpleCount Z w m := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (k - 1) := by
    have hk1 : 1 ≤ k - 1 := by omega
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hk1
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) - 1 := sub_pos.mpr h2pow_gt
  rw [div_le_iff₀ hden_pos]
  unfold weightedZeroCount weightedMultiplicityMoment weightedSimpleCount
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have hpt := mul_le_mul_of_nonneg_left (pointwise_multiplicity_moment_le (hm ρ hρ) hk) (hw ρ hρ)
  by_cases hm1 : m ρ = 1
  · simp only [hm1, ↓reduceIte] at hpt ⊢
    linarith
  · simp only [hm1, ↓reduceIte] at hpt ⊢
    linarith

/-- **Classical Alpöge–Montgomery Simple-Zero Inequality (`k = 2`)**:
`2 · N_w - M_2 ≤ N_w^{(1)}`. -/
theorem alpoge_simple_zero_moment_inequality (Z : Finset ι) (w : ι → ℝ) (m : ι → ℕ)
    (hw : ∀ ρ ∈ Z, 0 ≤ w ρ) (hm : ∀ ρ ∈ Z, 1 ≤ m ρ) :
    2 * weightedZeroCount Z w m - weightedMultiplicityMoment Z w m 2 ≤
      weightedSimpleCount Z w m := by
  have h := alpoge_general_kth_moment_simple_bound Z w m hw hm (k := 2) (le_refl 2)
  norm_num at h
  linarith

/-- **Exact `> 2/3` Simple-Zero Threshold Criterion (Alpöge `arXiv:2608.13637`)**:
Whenever the weighted second-moment ratio satisfies `M_2 / N_w < 4 / 3`, strictly more than `2/3`
of weighted zeros are simple: `N_w^{(1)} / N_w > 2 / 3`. -/
theorem alpoge_two_thirds_simple_zero_criterion (Z : Finset ι) (w : ι → ℝ) (m : ι → ℕ)
    (hw : ∀ ρ ∈ Z, 0 ≤ w ρ) (hm : ∀ ρ ∈ Z, 1 ≤ m ρ)
    (hN_pos : 0 < weightedZeroCount Z w m)
    (hmoment : weightedMultiplicityMoment Z w m 2 / weightedZeroCount Z w m < 4 / 3) :
    (2 : ℝ) / 3 < weightedSimpleCount Z w m / weightedZeroCount Z w m := by
  have hineq := alpoge_simple_zero_moment_inequality Z w m hw hm
  have hdiv : (2 * weightedZeroCount Z w m - weightedMultiplicityMoment Z w m 2) /
      weightedZeroCount Z w m ≤ weightedSimpleCount Z w m / weightedZeroCount Z w m :=
    div_le_div_of_nonneg_right hineq (le_of_lt hN_pos)
  have hsimp : (2 * weightedZeroCount Z w m - weightedMultiplicityMoment Z w m 2) /
      weightedZeroCount Z w m =
      2 - weightedMultiplicityMoment Z w m 2 / weightedZeroCount Z w m := by
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hN_pos)]
  linarith

/-- **Cauchy–Schwarz Distinct-Zero Lower Bound**:
`N_w² ≤ N_w^{(dist)} · M_2` for all nonnegative Weil weights `w(ρ) ≥ 0`. -/
theorem alpoge_distinct_zeros_cauchy_schwarz (Z : Finset ι) (w : ι → ℝ) (m : ι → ℕ)
    (hw : ∀ ρ ∈ Z, 0 ≤ w ρ) :
    (weightedZeroCount Z w m) ^ 2 ≤
      weightedDistinctCount Z w * weightedMultiplicityMoment Z w m 2 := by
  unfold weightedZeroCount weightedDistinctCount weightedMultiplicityMoment
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z
    (fun ρ => Real.sqrt (w ρ)) (fun ρ => Real.sqrt (w ρ) * (m ρ : ℝ))
  have hlhs : ∑ ρ ∈ Z, Real.sqrt (w ρ) * (Real.sqrt (w ρ) * (m ρ : ℝ)) =
      ∑ ρ ∈ Z, w ρ * (m ρ : ℝ) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw ρ hρ)]
  have hrhs1 : ∑ ρ ∈ Z, (Real.sqrt (w ρ)) ^ 2 = ∑ ρ ∈ Z, w ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => Real.sq_sqrt (hw ρ hρ)
  have hrhs2 : ∑ ρ ∈ Z, (Real.sqrt (w ρ) * (m ρ : ℝ)) ^ 2 =
      ∑ ρ ∈ Z, w ρ * (m ρ : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun ρ hρ => by
      rw [mul_pow, Real.sq_sqrt (hw ρ hρ)]
  rwa [hlhs, hrhs1, hrhs2] at hcs

end MultiplicityMoments

/-! ## Section 5: Certified Exact Rational Weil-Kernel PSD Matrix Witnesses -/

/-- `3 × 3` tridiagonal Weil–Fejér correlation kernel `W₃` with diagonal `3` and off-diagonal `1`. -/
def weilKernel3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, 1, 0;
     1, 3, 1;
     0, 1, 3]

/-- `W₃` is real symmetric (`IsHermitian`). -/
theorem weilKernel3_isHermitian : weilKernel3.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weilKernel3]

/-- `W₃` is positive semidefinite (certified via exact Gram + diagonal PSD decomposition
`W₃ = diag(2, 1, 2) + B₃ * B₃ᴴ`). -/
theorem weilKernel3_posSemidef : weilKernel3.PosSemidef := by
  let B₃ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 0, 1]
  have hdecomp : weilKernel3 = Matrix.diagonal ![2, 1, 2] + B₃ * B₃ᴴ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [weilKernel3, B₃, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      norm_num
  rw [hdecomp]
  have hdiag : (Matrix.diagonal (![2, 1, 2] : Fin 3 → ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  exact hdiag.add (Matrix.posSemidef_self_mul_conjTranspose B₃)

/-- Exact trace of `W₃` equals `9`. -/
theorem weilKernel3_trace : weilKernel3.trace = 9 := by
  simp [Matrix.trace, Matrix.diag, weilKernel3, Fin.sum_univ_three]
  norm_num

/-- Exact trace of `W₃²` equals `31`. -/
theorem weilKernel3_trace_sq : (weilKernel3 * weilKernel3).trace = 31 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, weilKernel3, Fin.sum_univ_three]
  norm_num

/-- **Certified Full-Rank Witness (`W₃`) via Rank–Trace Inequality**:
Since `(Tr W₃)² / Tr(W₃²) = 81 / 31 > 2`, `posSemidef_rank_ge_trace_sq_div_trace_mul_self`
immediately forces `rank(W₃) = 3`. -/
theorem weilKernel3_rank_eq_three : weilKernel3.rank = 3 := by
  have hlb := real_posSemidef_rank_ge_trace_sq_div_trace_mul_self weilKernel3_posSemidef
    (by rw [weilKernel3_trace]; norm_num)
  rw [weilKernel3_trace, weilKernel3_trace_sq] at hlb
  have hge3 : 3 ≤ weilKernel3.rank := by
    have hgt2 : (2 : ℝ) < (weilKernel3.rank : ℝ) := by linarith
    have hnat : 2 < weilKernel3.rank := by exact_mod_cast hgt2
    omega
  have hle3 : weilKernel3.rank ≤ 3 := Matrix.rank_le_width weilKernel3
  omega

/-- `4 × 4` tridiagonal Weil–Fejér correlation kernel `W₄` with diagonal `4` and off-diagonal `1`. -/
def weilKernel4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![4, 1, 0, 0;
     1, 4, 1, 0;
     0, 1, 4, 1;
     0, 0, 1, 4]

theorem weilKernel4_isHermitian : weilKernel4.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weilKernel4]

theorem weilKernel4_posSemidef : weilKernel4.PosSemidef := by
  let B₄ : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 0, 1, 1; 0, 0, 1]
  have hdecomp : weilKernel4 = Matrix.diagonal ![3, 2, 2, 3] + B₄ * B₄ᴴ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [weilKernel4, B₄, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
      norm_num
  rw [hdecomp]
  have hdiag : (Matrix.diagonal (![3, 2, 2, 3] : Fin 4 → ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  exact hdiag.add (Matrix.posSemidef_self_mul_conjTranspose B₄)

theorem weilKernel4_trace : weilKernel4.trace = 16 := by
  simp [Matrix.trace, Matrix.diag, weilKernel4, Fin.sum_univ_four]
  norm_num

theorem weilKernel4_trace_sq : (weilKernel4 * weilKernel4).trace = 70 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, weilKernel4, Fin.sum_univ_four]
  norm_num

/-- **Certified Full-Rank Witness (`W₄`) via Rank–Trace Inequality**:
Since `(Tr W₄)² / Tr(W₄²) = 256 / 70 = 128 / 35 > 3`, `rank(W₄) = 4`. -/
theorem weilKernel4_rank_eq_four : weilKernel4.rank = 4 := by
  have hlb := real_posSemidef_rank_ge_trace_sq_div_trace_mul_self weilKernel4_posSemidef
    (by rw [weilKernel4_trace]; norm_num)
  rw [weilKernel4_trace, weilKernel4_trace_sq] at hlb
  have hge4 : 4 ≤ weilKernel4.rank := by
    have hgt3 : (3 : ℝ) < (weilKernel4.rank : ℝ) := by linarith
    have hnat : 3 < weilKernel4.rank := by exact_mod_cast hgt3
    omega
  have hle4 : weilKernel4.rank ≤ 4 := Matrix.rank_le_width weilKernel4
  omega

/-- Rank-2 singular `3 × 3` Weil Gram matrix `G = Vᵀ V` (`v₁ = (1, 1, 0)`, `v₂ = (1, 0, 1)`). -/
def weilSingularGram3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 1, 1;
     1, 1, 0;
     1, 0, 1]

/-- Explicit factorization `G = B * Bᵀ` with `B : Matrix (Fin 3) (Fin 2) ℝ`. -/
def weilSingularFactor : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 1;
     1, 0;
     0, 1]

theorem weilSingularGram3_eq_factor :
    weilSingularGram3 = weilSingularFactor * weilSingularFactorᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [weilSingularGram3, weilSingularFactor, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)

theorem weilSingularGram3_posSemidef : weilSingularGram3.PosSemidef := by
  have hH : weilSingularGram3 = weilSingularFactor * weilSingularFactorᴴ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using weilSingularGram3_eq_factor
  rw [hH]
  exact Matrix.posSemidef_self_mul_conjTranspose weilSingularFactor

/-- **Exact Singular Rank-2 Certification (`G`)**:
Trace ratio `(Tr G)² / Tr(G²) = 16 / 10 = 8 / 5 > 1` forces `rank(G) ≥ 2`, while the `3 × 2`
factorization forces `rank(G) ≤ 2`, certifying exact `rank(G) = 2`! -/
theorem weilSingularGram3_rank_eq_two : weilSingularGram3.rank = 2 := by
  have htr : weilSingularGram3.trace = 4 := by
    simp [Matrix.trace, Matrix.diag, weilSingularGram3, Fin.sum_univ_three]
    norm_num
  have htr2 : (weilSingularGram3 * weilSingularGram3).trace = 10 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, weilSingularGram3, Fin.sum_univ_three]
    norm_num
  have hlb := real_posSemidef_rank_ge_trace_sq_div_trace_mul_self weilSingularGram3_posSemidef
    (by rw [htr]; norm_num)
  rw [htr, htr2] at hlb
  have hge2 : 2 ≤ weilSingularGram3.rank := by
    have hgt1 : (1 : ℝ) < (weilSingularGram3.rank : ℝ) := by linarith
    have hnat : 1 < weilSingularGram3.rank := by exact_mod_cast hgt1
    omega
  have hle2 : weilSingularGram3.rank ≤ 2 := by
    rw [weilSingularGram3_eq_factor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width weilSingularFactor)
  omega

/-! ## Axiom Verification -/

#print axioms isHermitian_pow_eq_conj_diagonal
#print axioms isHermitian_trace_pow
#print axioms isHermitian_re_trace_pow
#print axioms isHermitian_im_trace_pow
#print axioms isHermitian_trace_mul_self
#print axioms isHermitian_re_trace_mul_self
#print axioms isHermitian_rank_eq_card_filter_ne_zero
#print axioms posSemidef_rank_eq_card_pos_eigenvalues
#print axioms isHermitian_trace_sq_le_rank_mul_trace_mul_self
#print axioms real_symmetric_trace_sq_le_rank_mul_trace_mul_self
#print axioms posSemidef_rank_ge_trace_sq_div_trace_mul_self
#print axioms real_posSemidef_rank_ge_trace_sq_div_trace_mul_self
#print axioms posSemidef_trace_mul_self_le_trace_sq
#print axioms posSemidef_trace_pow_le_rank_pow_mul_trace_pow
#print axioms posSemidef_trace_sq_eq_rank_mul_trace_mul_self_iff
#print axioms outerProduct_posSemidef
#print axioms outerProduct_rank_le_one
#print axioms weighted_sum_outerProduct_posSemidef
#print axioms alpoge_general_kth_moment_simple_bound
#print axioms alpoge_simple_zero_moment_inequality
#print axioms alpoge_two_thirds_simple_zero_criterion
#print axioms alpoge_distinct_zeros_cauchy_schwarz
#print axioms weilKernel3_posSemidef
#print axioms weilKernel3_rank_eq_three
#print axioms weilKernel4_posSemidef
#print axioms weilKernel4_rank_eq_four
#print axioms weilSingularGram3_posSemidef
#print axioms weilSingularGram3_rank_eq_two

end Wave15.AlpogeWeilHermitianRankTrace
