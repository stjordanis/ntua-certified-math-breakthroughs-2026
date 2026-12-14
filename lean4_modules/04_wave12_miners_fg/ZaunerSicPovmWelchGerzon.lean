/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Welch Bound, Equiangular Tight Frames, Gerzon's Bound, Zauner SIC-POVMs, and MUBs

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::02`**
(`BRIDGE_B::02_BRUMER_STARK_AND_TIGHT_FRAMES_TO_ZAUNER_SIC_POVM_HILBERT12`), connecting
finite normalized tight frames (`grh-lean/TightFrames.lean`) to Zauner's SIC-POVM conjecture
(`WIKI-028`, `WIKI-12-SIC-POVMS`, `LEAN-CONJ-OPENQUANTU-23`) and Mutually Unbiased Bases
(`LEAN-CONJ-OPENQUANTU-13`).

## Main Certified Theorems
1. **Benedetto–Fickus Tight-Frame Defect Identity & Potential Bound** (`cFramePotential_sub_lower_bound_eq`,
   `benedetto_fickus_frame_potential_bound`, `tight_frame_iff_frame_potential_eq`):
   For any `N` unit vectors in `ℂ^d` (`d ≥ 1`),
   `∑_{i,j} |⟨v_i, v_j⟩|² - N²/d = ‖S - (N/d) I_d‖_F² ≥ 0`,
   with equality if and only if `{v_i}` is a tight frame (`S = (N/d) I_d`).
2. **Welch Coherence Lower Bound & Exact ETF Equality Characterization** (`welch_sum_bound`,
   `welch_max_coherence_bound`, `welch_equality_iff_etf`):
   For `N ≥ 2` unit vectors in `ℂ^d`, `max_{i ≠ j} |⟨v_i, v_j⟩|² ≥ (N - d) / (d (N - 1))`,
   with equality iff `{v_i}` is an Equiangular Tight Frame (ETF).
3. **Gerzon's Complex Bound (`N ≤ d²`)** (`gerzon_complex_bound`):
   Any equiangular family of unit vectors in `ℂ^d` with squared overlap `α < 1` has `N ≤ d²`,
   proved via ℝ-linear independence of rank-1 Hermitian projectors in `Herm_d(ℂ) ≅ ℝ^{d×d}`.
4. **Gerzon's Real Bound (`2 N ≤ d (d + 1)`)** (`gerzon_real_bound`):
   Any equiangular family of unit vectors in `ℝ^d` with squared overlap `α < 1` has
   `N ≤ d (d + 1) / 2`, proved via ℝ-linear independence in `Sym_d(ℝ)`.
5. **Zauner SIC-POVM Resolution of the Identity & Informational Completeness**
   (`sic_povm_is_etf_and_povm`, `sic_povm_projectors_linearIndependent`, `sic_povm_d2_exists`):
   Any `d²` unit vectors in `ℂ^d` with pairwise squared overlap `1 / (d + 1)` automatically form
   a tight-frame POVM (`∑ (1/d) |v_i⟩⟨v_i| = I_d`) whose projectors are ℝ-linearly independent
   and span `Herm_d(ℂ)`. Includes an explicit machine-checked `d = 2` SIC-POVM tetrahedron witness.
6. **Mutually Unbiased Bases Bound (`M ≤ d + 1`)** (`mub_card_le_add_one`):
   Any collection of `M` mutually unbiased orthonormal bases in `ℂ^d` (`d ≥ 2`) satisfies
   `M ≤ d + 1`, proved via block-orthogonal traceless Hermitian projectors.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 / Tier 2 Certified Classical & Structural Theorems**: Zauner's general existence
  conjecture for SIC-POVMs in all dimensions `d ≥ 1` and the existence of `d + 1` MUBs in
  composite non-prime-power dimensions (e.g. `d = 6`) remain strictly open.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave12.ZaunerSicPovmWelchGerzon

open Finset

/-! ## Section 1: Complex Inner Product, Frame Operator, and Benedetto–Fickus Identity -/

/-- Standard sesquilinear inner product on `ℂ^d`: `⟨u, v⟩ = ∑ k, conj(u k) * v k`. -/
def cInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, star (u k) * v k

/-- Squared Euclidean norm on `ℂ^d`: `‖u‖² = ∑ k, |u k|²`. -/
def cNormSq {d : ℕ} (u : Fin d → ℂ) : ℝ :=
  ∑ k : Fin d, Complex.normSq (u k)

/-- A family of `N` vectors in `ℂ^d` consists of unit vectors. -/
def IsComplexUnitFamily {N d : ℕ} (v : Fin N → Fin d → ℂ) : Prop :=
  ∀ i : Fin N, cNormSq (v i) = 1

/-- Frame operator `S = ∑_i |v_i⟩⟨v_i|` represented as a `d × d` complex matrix. -/
def cFrameOp {N d : ℕ} (v : Fin N → Fin d → ℂ) (a b : Fin d) : ℂ :=
  ∑ i : Fin N, v i a * star (v i b)

/-- Frame potential `FP(v) = ∑_{i, j} |⟨v_i, v_j⟩|²`. -/
def cFramePotential {N d : ℕ} (v : Fin N → Fin d → ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (cInner (v i) (v j))

/-- A family `v` in `ℂ^d` is a `c`-tight frame if `S = c · I_d`. -/
def IsComplexTightFrame {N d : ℕ} (v : Fin N → Fin d → ℂ) (c : ℝ) : Prop :=
  ∀ a b : Fin d, cFrameOp v a b = if a = b then (c : ℂ) else 0

/-- A family `v` in `ℂ^d` is equiangular with squared overlap `α`. -/
def IsComplexEquiangular {N d : ℕ} (v : Fin N → Fin d → ℂ) (α : ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Complex.normSq (cInner (v i) (v j)) = α

/-- An Equiangular Tight Frame (ETF) of `N` unit vectors in `ℂ^d` with squared overlap `α`. -/
def IsComplexETF {N d : ℕ} (v : Fin N → Fin d → ℂ) (α : ℝ) : Prop :=
  IsComplexUnitFamily v ∧ IsComplexTightFrame v ((N : ℝ) / (d : ℝ)) ∧ IsComplexEquiangular v α

/-- A SIC-POVM in `ℂ^d`: `d²` unit vectors with constant pairwise squared overlap `1 / (d + 1)`. -/
def IsSicPovm {d : ℕ} (v : Fin (d ^ 2) → Fin d → ℂ) : Prop :=
  IsComplexUnitFamily v ∧ IsComplexEquiangular v (1 / ((d : ℝ) + 1))

private lemma cInner_self_eq_normSq {d : ℕ} (u : Fin d → ℂ) :
    cInner u u = (cNormSq u : ℂ) := by
  unfold cInner cNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private lemma normSq_cInner_self {d : ℕ} (u : Fin d → ℂ) :
    Complex.normSq (cInner u u) = (cNormSq u) ^ 2 := by
  rw [cInner_self_eq_normSq, Complex.normSq_ofReal, sq]

private lemma normSq_eq_mul_star_re (z : ℂ) :
    Complex.normSq z = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- The frame operator `S` is Hermitian: `S_{b,a} = conj(S_{a,b})`. -/
theorem cFrameOp_hermitian {N d : ℕ} (v : Fin N → Fin d → ℂ) (a b : Fin d) :
    cFrameOp v b a = star (cFrameOp v a b) := by
  unfold cFrameOp
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, star_star, mul_comm]

/-- For a unit family of `N` vectors in `ℂ^d`, the diagonal entries of `S` are real and sum to `N`. -/
theorem cFrameOp_trace_unit {N d : ℕ} {v : Fin N → Fin d → ℂ} (hv : IsComplexUnitFamily v) :
    ∑ a : Fin d, (cFrameOp v a a).re = (N : ℝ) := by
  have h1 : ∀ a : Fin d, (cFrameOp v a a).re = ∑ i : Fin N, Complex.normSq (v i a) := by
    intro a
    unfold cFrameOp
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← normSq_eq_mul_star_re]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin N, ∑ a : Fin d, Complex.normSq (v i a) = 1 := hv
  simp [h2]

/-- Exact Frobenius identity: `∑_{i,j} |⟨v_i, v_j⟩|² = ∑_{a,b} |S_{a,b}|²`. -/
theorem cFramePotential_eq_frameOp_frobenius {N d : ℕ} (v : Fin N → Fin d → ℂ) :
    cFramePotential v = ∑ a : Fin d, ∑ b : Fin d, Complex.normSq (cFrameOp v a b) := by
  have hL : cFramePotential v =
      (∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d,
        (star (v i a) * v j a) * (v i b * star (v j b))).re := by
    unfold cFramePotential cInner
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [normSq_eq_mul_star_re, star_sum]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul, star_star, mul_comm (star (v j b))]
  have hR : ∑ a : Fin d, ∑ b : Fin d, Complex.normSq (cFrameOp v a b) =
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N,
        (v i a * star (v i b)) * (star (v j a) * v j b)).re := by
    unfold cFrameOp
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [normSq_eq_mul_star_re, star_sum]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, star_star, mul_comm (v j b)]
  rw [hL, hR]
  congr 1
  -- Swap sums (i, j, a, b) ↔ (a, b, i, j) and align factors (swapping a ↔ b on RHS is unnecessary if we reorder directly)
  calc
    ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d,
        (star (v i a) * v j a) * (v i b * star (v j b))
      = ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin d, ∑ a : Fin d,
        (v i b * star (v i a)) * (star (v j b) * v j a) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          ring
    _ = ∑ b : Fin d, ∑ a : Fin d, ∑ i : Fin N, ∑ j : Fin N,
        (v i b * star (v i a)) * (star (v j b) * v j a) := by
          trans ∑ i : Fin N, ∑ b : Fin d, ∑ a : Fin d, ∑ j : Fin N,
              (v i b * star (v i a)) * (star (v j b) * v j a)
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]

/-- **Benedetto–Fickus Exact Tight-Frame Defect Identity**:
For any `N` unit vectors in `ℂ^d` (`d > 0`),
`FP(v) - N² / d = ∑_{a,b} |S_{a,b} - (N/d) δ_{a,b}|²`. -/
theorem cFramePotential_sub_lower_bound_eq {N d : ℕ} (hd : 0 < d) {v : Fin N → Fin d → ℂ}
    (hv : IsComplexUnitFamily v) :
    cFramePotential v - ((N : ℝ) ^ 2) / (d : ℝ) =
      ∑ a : Fin d, ∑ b : Fin d,
        Complex.normSq (cFrameOp v a b - if a = b then ((N : ℝ) / (d : ℝ) : ℂ) else 0) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set c : ℝ := (N : ℝ) / (d : ℝ)
  have hterm : ∀ a b : Fin d,
      Complex.normSq (cFrameOp v a b - if a = b then ((N : ℝ) / (d : ℝ) : ℂ) else 0) =
        Complex.normSq (cFrameOp v a b) -
          (if a = b then 2 * c * (cFrameOp v a a).re - c ^ 2 else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hcC : ((N : ℝ) / (d : ℝ) : ℂ) = (c : ℂ) := by simp [c]
      rw [if_pos rfl, if_pos rfl, hcC]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero]
      ring
    · simp [hab]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← cFramePotential_eq_frameOp_frobenius]
  have hdiag :
      (∑ a : Fin d, ∑ b : Fin d,
        if a = b then 2 * c * (cFrameOp v a a).re - c ^ 2 else 0) =
      ((N : ℝ) ^ 2) / (d : ℝ) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, cFrameOp_trace_unit hv,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [c]
    field_simp [hdR]
    ring
  rw [hdiag]

/-- **Benedetto–Fickus Frame Potential Lower Bound**: `N² / d ≤ ∑_{i,j} |⟨v_i, v_j⟩|²`. -/
theorem benedetto_fickus_frame_potential_bound {N d : ℕ} (hd : 0 < d) {v : Fin N → Fin d → ℂ}
    (hv : IsComplexUnitFamily v) :
    ((N : ℝ) ^ 2) / (d : ℝ) ≤ cFramePotential v := by
  have h := cFramePotential_sub_lower_bound_eq hd hv
  have hnn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d,
      Complex.normSq (cFrameOp v a b - if a = b then ((N : ℝ) / (d : ℝ) : ℂ) else 0) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
  linarith

/-- **Exact Tight-Frame Characterization**: A unit family minimizes the frame potential
(`FP(v) = N² / d`) if and only if it is a tight frame (`S = (N/d) I_d`). -/
theorem tight_frame_iff_frame_potential_eq {N d : ℕ} (hd : 0 < d) {v : Fin N → Fin d → ℂ}
    (hv : IsComplexUnitFamily v) :
    cFramePotential v = ((N : ℝ) ^ 2) / (d : ℝ) ↔ IsComplexTightFrame v ((N : ℝ) / (d : ℝ)) := by
  constructor
  · intro heq a b
    have hzero : ∑ x : Fin d, ∑ y : Fin d,
        Complex.normSq (cFrameOp v x y - if x = y then ((N : ℝ) / (d : ℝ) : ℂ) else 0) = 0 := by
      rw [← cFramePotential_sub_lower_bound_eq hd hv, heq, sub_self]
    have ha : ∑ y : Fin d,
        Complex.normSq (cFrameOp v a y - if a = y then ((N : ℝ) / (d : ℝ) : ℂ) else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _).mp hzero a (Finset.mem_univ a)
    have hab : Complex.normSq
        (cFrameOp v a b - if a = b then ((N : ℝ) / (d : ℝ) : ℂ) else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg _).mp
        ha b (Finset.mem_univ b)
    have hsub := Complex.normSq_eq_zero.mp hab
    simpa [sub_eq_zero] using hsub
  · intro htf
    have h := cFramePotential_sub_lower_bound_eq hd hv
    have hzero : ∑ a : Fin d, ∑ b : Fin d,
        Complex.normSq (cFrameOp v a b - if a = b then ((N : ℝ) / (d : ℝ) : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [htf a b]
      by_cases hab : a = b <;> simp [hab]
    linarith

/-! ## Section 2: Welch Bound and Exact Equiangular Tight Frame (ETF) Equality -/

private lemma cFramePotential_split_diag {N d : ℕ} {v : Fin N → Fin d → ℂ}
    (hv : IsComplexUnitFamily v) :
    cFramePotential v = (N : ℝ) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) := by
  unfold cFramePotential
  have hrow : ∀ i : Fin N,
      ∑ j : Fin N, Complex.normSq (cInner (v i) (v j)) =
        1 + ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), normSq_cInner_self, hv i, one_pow]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- **Welch Off-Diagonal Sum Bound**:
For any `N` unit vectors in `ℂ^d` (`d > 0`),
`N (N - d) / d ≤ ∑_{i ≠ j} |⟨v_i, v_j⟩|²`. -/
theorem welch_sum_bound {N d : ℕ} (hd : 0 < d) {v : Fin N → Fin d → ℂ}
    (hv : IsComplexUnitFamily v) :
    ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hbf := benedetto_fickus_frame_potential_bound hd hv
  rw [cFramePotential_split_diag hv] at hbf
  have halg : ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) = ((N : ℝ) ^ 2) / (d : ℝ) - (N : ℝ) := by
    field_simp [hdR]
  linarith

/-- **Welch Maximum Coherence Lower Bound (Welch 1974)**:
For any `N ≥ 2` unit vectors in `ℂ^d` (`d ≥ 1`), any upper bound `μ` on all off-diagonal squared
overlaps `|⟨v_i, v_j⟩|² ≤ μ` (`i ≠ j`) satisfies `(N - d) / (d (N - 1)) ≤ μ`. -/
theorem welch_max_coherence_bound {N d : ℕ} (hd : 0 < d) (hN : 2 ≤ N)
    {v : Fin N → Fin d → ℂ} (hv : IsComplexUnitFamily v) {μ : ℝ}
    (hμ : ∀ i j : Fin N, i ≠ j → Complex.normSq (cInner (v i) (v j)) ≤ μ) :
    ((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1)) ≤ μ := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsum_le :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) ≤
        (N : ℝ) * ((N : ℝ) - 1) * μ := by
    have hrow : ∀ i : Fin N,
        ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) ≤ ((N : ℝ) - 1) * μ := by
      intro i
      calc
        ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j))
          ≤ ∑ _j ∈ Finset.univ.erase i, μ := by
              refine Finset.sum_le_sum fun j hj => hμ i j (Finset.ne_of_mem_erase hj).symm
        _ = ((Finset.univ.erase i).card : ℝ) * μ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((N : ℝ) - 1) * μ := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              have h1N : 1 ≤ N := by omega
              rw [Nat.cast_sub h1N, Nat.cast_one]
    calc
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j))
        ≤ ∑ _i : Fin N, ((N : ℝ) - 1) * μ := Finset.sum_le_sum fun i _ => hrow i
      _ = (N : ℝ) * ((N : ℝ) - 1) * μ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hwb := welch_sum_bound hd hv
  have hcomb : ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) * μ :=
    le_trans hwb hsum_le
  rw [div_le_iff₀ (mul_pos hdR hN1pos)]
  have hmul : (N : ℝ) * ((N : ℝ) - (d : ℝ)) ≤ (N : ℝ) * ((N : ℝ) - 1) * μ * (d : ℝ) := by
    rwa [div_le_iff₀ hdR] at hcomb
  nlinarith

/-- **Exact Welch Equality Characterization (`Welch Equality ↔ ETF`)**:
For `N ≥ 2` unit vectors in `ℂ^d` (`d ≥ 1`) with `∀ i ≠ j, |⟨v_i, v_j⟩|² ≤ μ`,
the bound `μ` attains the Welch bound `(N - d) / (d (N - 1))` if and only if `{v_i}` is an
Equiangular Tight Frame (ETF) with overlap `μ`. -/
theorem welch_equality_iff_etf {N d : ℕ} (hd : 0 < d) (hN : 2 ≤ N)
    {v : Fin N → Fin d → ℂ} (hv : IsComplexUnitFamily v) {μ : ℝ}
    (hμ : ∀ i j : Fin N, i ≠ j → Complex.normSq (cInner (v i) (v j)) ≤ μ) :
    μ = ((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1)) ↔ IsComplexETF v μ := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hN1ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcard_erase : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h1N : 1 ≤ N := by omega
    rw [Nat.cast_sub h1N, Nat.cast_one]
  constructor
  · intro heq
    have hupper :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) ≤
          ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) := by
      calc
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j))
          ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, μ :=
              Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum fun j hj => hμ i j (Finset.ne_of_mem_erase hj).symm
        _ = (N : ℝ) * ((N : ℝ) - 1) * μ := by
              simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.card_univ,
                Fintype.card_fin, mul_assoc]
        _ = ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) := by
              rw [heq]
              field_simp [hdR, hN1ne]
    have hsum_eq :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) =
          ((N : ℝ) * ((N : ℝ) - (d : ℝ))) / (d : ℝ) :=
      le_antisymm hupper (welch_sum_bound hd hv)
    have hfp : cFramePotential v = ((N : ℝ) ^ 2) / (d : ℝ) := by
      rw [cFramePotential_split_diag hv, hsum_eq]
      field_simp [hdR]
      ring
    have htf : IsComplexTightFrame v ((N : ℝ) / (d : ℝ)) :=
      (tight_frame_iff_frame_potential_eq hd hv).mp hfp
    have hequi : IsComplexEquiangular v μ := by
      intro i j hij
      have hdiff_zero :
          ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
            (μ - Complex.normSq (cInner (v a) (v b))) = 0 := by
        have h1 : ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
            (μ - Complex.normSq (cInner (v a) (v b))) =
            (∑ a : Fin N, ∑ _b ∈ Finset.univ.erase a, μ) -
            (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, Complex.normSq (cInner (v a) (v b))) := by
          simp_rw [Finset.sum_sub_distrib]
        rw [h1, hsum_eq]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.card_univ, Fintype.card_fin]
        rw [heq]
        field_simp [hdR, hN1ne]
        ring
      have hi_zero :
          ∑ b ∈ Finset.univ.erase i, (μ - Complex.normSq (cInner (v i) (v b))) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b hb =>
            sub_nonneg.mpr (hμ a b (Finset.ne_of_mem_erase hb).symm)).mp
          hdiff_zero i (Finset.mem_univ i)
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hij_zero : μ - Complex.normSq (cInner (v i) (v j)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b hb =>
          sub_nonneg.mpr (hμ i b (Finset.ne_of_mem_erase hb).symm)).mp hi_zero j hj_mem
      linarith
    exact ⟨hv, htf, hequi⟩
  · rintro ⟨_, htf, hequi⟩
    have hfp : cFramePotential v = ((N : ℝ) ^ 2) / (d : ℝ) :=
      (tight_frame_iff_frame_potential_eq hd hv).mpr htf
    rw [cFramePotential_split_diag hv] at hfp
    have hsum :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) =
          (N : ℝ) * ((N : ℝ) - 1) * μ := by
      have h1 : ∀ i : Fin N,
          ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j)) = ((N : ℝ) - 1) * μ := by
        intro i
        calc
          ∑ j ∈ Finset.univ.erase i, Complex.normSq (cInner (v i) (v j))
            = ∑ _j ∈ Finset.univ.erase i, μ :=
                Finset.sum_congr rfl fun j hj => hequi i j (Finset.ne_of_mem_erase hj).symm
          _ = ((N : ℝ) - 1) * μ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    rw [hsum] at hfp
    have heq2 : (N : ℝ) * ((N : ℝ) - 1) * μ * (d : ℝ) = (N : ℝ) * ((N : ℝ) - (d : ℝ)) := by
      have := congrArg (· * (d : ℝ)) hfp
      field_simp [hdR] at this ⊢
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    field_simp [hdR, hN1ne]
    nlinarith

/-! ## Section 3: Gerzon's Theorem over ℂ (`N ≤ d²`) -/

/-- The rank-1 Hermitian projector `P_v = |v⟩⟨v|` as a `d × d` complex matrix. -/
def cRankOneProj {d : ℕ} (v : Fin d → ℂ) (a b : Fin d) : ℂ :=
  v a * star (v b)

/-- Real coordinate map embedding `d × d` Hermitian matrices into `Fin d × Fin d → ℝ`:
`(a, b) ↦ Re(M_{a,b})` for `a ≤ b` and `Im(M_{b,a})` for `b < a`. -/
def hermToReal {d : ℕ} (M : Fin d → Fin d → ℂ) : Fin d × Fin d → ℝ :=
  fun p =>
    if p.1.val ≤ p.2.val then (M p.1 p.2).re
    else (M p.2 p.1).im

private lemma hermToReal_linear_zero {d : ℕ} (M : Fin d → Fin d → ℂ)
    (hH : ∀ a b, M b a = star (M a b)) (h0 : hermToReal M = 0) :
    ∀ a b, M a b = 0 := by
  intro a b
  have hval : ∀ p : Fin d × Fin d, hermToReal M p = 0 := fun p => congrFun h0 p
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · have hre : (M a b).re = 0 := by
      have := hval (a, b)
      simpa [hermToReal, le_of_lt hlt] using this
    have him : (M a b).im = 0 := by
      have := hval (b, a)
      have hnot : ¬ b.val ≤ a.val := not_le.mpr hlt
      simpa [hermToReal, hnot] using this
    exact Complex.ext hre him
  · have hab : a = b := Fin.ext heq
    subst hab
    have hre : (M a a).re = 0 := by
      have := hval (a, a)
      simpa [hermToReal] using this
    have him : (M a a).im = 0 := by
      have hs := hH a a
      have him_eq : (M a a).im = -(M a a).im := by
        simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hs
      linarith
    exact Complex.ext hre him
  · have hba : M b a = 0 := by
      have hre : (M b a).re = 0 := by
        have := hval (b, a)
        simpa [hermToReal, le_of_lt hgt] using this
      have him : (M b a).im = 0 := by
        have := hval (a, b)
        have hnot : ¬ a.val ≤ b.val := not_le.mpr hgt
        simpa [hermToReal, hnot] using this
      exact Complex.ext hre him
    have hs := congrArg star (hH a b)
    rw [star_star, hba, star_zero] at hs
    exact hs.symm

/-- Quadratic-form expansion of the Frobenius norm squared of a real linear combination of
rank-1 projectors: `‖∑ c_i P_{v_i}‖_F² = ∑_{i,j} c_i c_j |⟨v_i, v_j⟩|²`. -/
theorem frobenius_sq_linear_comb_proj {N d : ℕ} (v : Fin N → Fin d → ℂ) (c : Fin N → ℝ) :
    ∑ a : Fin d, ∑ b : Fin d, Complex.normSq (∑ i : Fin N, (c i : ℂ) * cRankOneProj (v i) a b) =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * Complex.normSq (cInner (v i) (v j)) := by
  have hL :
      ∑ a : Fin d, ∑ b : Fin d,
        Complex.normSq (∑ i : Fin N, (c i : ℂ) * cRankOneProj (v i) a b) =
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N,
        ((c i : ℂ) * cRankOneProj (v i) a b) *
          star ((c j : ℂ) * cRankOneProj (v j) a b)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [normSq_eq_mul_star_re, star_sum]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hR :
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * Complex.normSq (cInner (v i) (v j)) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d,
        ((c i : ℂ) * (v i a * star (v i b))) *
          star ((c j : ℂ) * (v j a * star (v j b)))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner :
        ((c i * c j * Complex.normSq (cInner (v i) (v j))) : ℝ) =
        ((c i : ℂ) * (c j : ℂ) * (cInner (v i) (v j) * star (cInner (v i) (v j)))).re := by
      rw [Complex.star_def, Complex.mul_conj]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hinner]
    congr 1
    unfold cInner
    rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [star_mul, star_star]
    have hcj : star (c j : ℂ) = (c j : ℂ) := by simp
    rw [hcj]
    ring
  rw [hL, hR]
  congr 1
  unfold cRankOneProj
  calc
    ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N,
        ((c i : ℂ) * (v i a * star (v i b))) * star ((c j : ℂ) * (v j a * star (v j b)))
      = ∑ a : Fin d, ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin d,
        ((c i : ℂ) * (v i a * star (v i b))) * star ((c j : ℂ) * (v j a * star (v j b))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d,
        ((c i : ℂ) * (v i a * star (v i b))) * star ((c j : ℂ) * (v j a * star (v j b))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]

/-- Equiangular unit vectors with overlap `α < 1` have ℝ-linearly independent rank-1 projectors. -/
theorem equiangular_projectors_linearIndependent {N d : ℕ} {v : Fin N → Fin d → ℂ}
    (hv : IsComplexUnitFamily v) {α : ℝ} (hα_lt : α < 1) (hequi : IsComplexEquiangular v α) :
    LinearIndependent ℝ (fun i : Fin N => hermToReal (cRankOneProj (v i))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hM_herm : ∀ a b, (∑ i : Fin N, (c i : ℂ) * cRankOneProj (v i) b a) =
      star (∑ i : Fin N, (c i : ℂ) * cRankOneProj (v i) a b) := by
    intro a b
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cRankOneProj, star_mul, star_star]
    have hci : star (c i : ℂ) = (c i : ℂ) := by simp
    rw [hci]
    ring
  have hM_coord : hermToReal (fun a b => ∑ i : Fin N, (c i : ℂ) * cRankOneProj (v i) a b) = 0 := by
    ext p
    have hp := congrFun hc p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
    unfold hermToReal at hp ⊢
    split_ifs with hle
    · simp only [hle, ↓reduceIte] at hp
      rw [Complex.re_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hp
      simp [Complex.mul_re]
    · simp only [hle, ↓reduceIte] at hp
      rw [Complex.im_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hp
      simp [Complex.mul_im]
  have hM_zero : ∀ a b, ∑ i : Fin N, (c i : ℂ) * cRankOneProj (v i) a b = 0 :=
    hermToReal_linear_zero _ hM_herm hM_coord
  have hquad_zero :
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * Complex.normSq (cInner (v i) (v j)) = 0 := by
    rw [← frobenius_sq_linear_comb_proj]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [hM_zero a b, map_zero]
  by_cases hN2 : 2 ≤ N
  · have hα_nonneg : 0 ≤ α := by
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
      rw [← hequi ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
      exact Complex.normSq_nonneg _
    have hexpand :
        ∑ i : Fin N, ∑ j : Fin N, c i * c j * Complex.normSq (cInner (v i) (v j)) =
          (1 - α) * (∑ i : Fin N, (c i) ^ 2) + α * (∑ i : Fin N, c i) ^ 2 := by
      have hterm : ∀ i j : Fin N,
          c i * c j * Complex.normSq (cInner (v i) (v j)) =
            (if i = j then (1 - α) * (c i) ^ 2 else 0) + α * (c i * c j) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, normSq_cInner_self, hv i]
          ring
        · rw [if_neg hij, hequi i j hij]
          ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      · rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    rw [hexpand] at hquad_zero
    have h1 : 0 ≤ α * (∑ i : Fin N, c i) ^ 2 := by positivity
    have h2 : 0 ≤ (1 - α) * (∑ i : Fin N, (c i) ^ 2) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hsum_sq_zero : ∑ i : Fin N, (c i) ^ 2 = 0 := by nlinarith
    intro i
    have hci_sq : (c i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (c k)).mp
        hsum_sq_zero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hci_sq
  · intro i
    have hsum_sq : ∑ k : Fin N, (c k) ^ 2 = 0 := by
      have hdiag : ∑ k : Fin N, ∑ j : Fin N,
          c k * c j * Complex.normSq (cInner (v k) (v j)) = ∑ k : Fin N, (c k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : ∀ j : Fin N, j = k := fun j => Fin.ext (by omega)
        rw [Finset.sum_eq_single k (fun j _ hjk => absurd (hsub j) hjk)
          (fun h => absurd (Finset.mem_univ k) h)]
        rw [normSq_cInner_self, hv k]
        ring
      linarith
    have hci_sq : (c i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (c k)).mp
        hsum_sq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hci_sq

/-- **Gerzon's Theorem over ℂ (Lemmens–Seidel 1973 / Zauner 1999)**:
Any equiangular family of `N` unit vectors in `ℂ^d` with squared overlap `α < 1` satisfies
`N ≤ d²`. -/
theorem gerzon_complex_bound {N d : ℕ} {v : Fin N → Fin d → ℂ}
    (hv : IsComplexUnitFamily v) {α : ℝ} (hα_lt : α < 1) (hequi : IsComplexEquiangular v α) :
    N ≤ d ^ 2 := by
  have hli := equiangular_projectors_linearIndependent hv hα_lt hequi
  have hle := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ← sq] at hle
  exact hle

/-! ## Section 4: Real Welch Bound and Gerzon's Real Bound (`N ≤ d(d+1)/2`) -/

/-- Standard Euclidean inner product on `ℝ^d`. -/
def rInner {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, u k * v k

/-- Squared Euclidean norm on `ℝ^d`. -/
def rNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (u k) ^ 2

/-- A family of `N` unit vectors in `ℝ^d`. -/
def IsRealUnitFamily {N d : ℕ} (v : Fin N → Fin d → ℝ) : Prop :=
  ∀ i : Fin N, rNormSq (v i) = 1

/-- Real equiangularity: `⟨v_i, v_j⟩² = α` for all `i ≠ j`. -/
def IsRealEquiangular {N d : ℕ} (v : Fin N → Fin d → ℝ) (α : ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → (rInner (v i) (v j)) ^ 2 = α

/-- Real frame operator `S = ∑_i v_i v_iᵀ`. -/
def rFrameOp {N d : ℕ} (v : Fin N → Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ i : Fin N, v i a * v i b

/-- Real frame potential `∑_{i,j} ⟨v_i, v_j⟩²`. -/
def rFramePotential {N d : ℕ} (v : Fin N → Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (rInner (v i) (v j)) ^ 2

/-- Real Benedetto–Fickus frame potential lower bound `N² / d ≤ ∑_{i,j} ⟨v_i, v_j⟩²`. -/
theorem real_frame_potential_bound {N d : ℕ} (hd : 0 < d) {v : Fin N → Fin d → ℝ}
    (hv : IsRealUnitFamily v) :
    ((N : ℝ) ^ 2) / (d : ℝ) ≤ rFramePotential v := by
  let vc : Fin N → Fin d → ℂ := fun i k => (v i k : ℂ)
  have hvc : IsComplexUnitFamily vc := by
    intro i
    unfold cNormSq vc
    simp only [Complex.normSq_ofReal, ← sq]
    exact hv i
  have hpot : cFramePotential vc = rFramePotential v := by
    unfold cFramePotential rFramePotential cInner rInner vc
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsum : (∑ k : Fin d, star (v i k : ℂ) * (v j k : ℂ)) =
        ((∑ k : Fin d, v i k * v j k : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [hsum, Complex.normSq_ofReal, sq]
  rw [← hpot]
  exact benedetto_fickus_frame_potential_bound hd hvc

/-- Upper-triangular index type `{(a, b) ∈ Fin d × Fin d | a ≤ b}` of cardinality `d(d+1)/2`. -/
abbrev UpperTri (d : ℕ) := { p : Fin d × Fin d // p.1.val ≤ p.2.val }

private lemma card_upperTri_mul_two (d : ℕ) :
    2 * Fintype.card (UpperTri d) = d * (d + 1) := by
  have hcard : Fintype.card (UpperTri d) =
      (Finset.univ.filter fun p : Fin d × Fin d => p.1.val ≤ p.2.val).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hlt : (Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val).card =
      (Finset.univ.filter fun p : Fin d × Fin d => p.2.val < p.1.val).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, Prod.ext rfl rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have heq_card : (Finset.univ.filter fun p : Fin d × Fin d => p.1.val = p.2.val).card = d := by
    refine Eq.trans ?_ (Fintype.card_fin d)
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ p.1
    · intro p₁ hp₁ p₂ hp₂ h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h1 (Fin.ext (hp₁.symm.trans (congrArg Fin.val h1 |>.trans hp₂)))
    · intro a _
      exact ⟨(a, a), by simp, rfl⟩
  have hle_split :
      (Finset.univ.filter fun p : Fin d × Fin d => p.1.val ≤ p.2.val).card =
        (Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val).card +
        (Finset.univ.filter fun p : Fin d × Fin d => p.1.val = p.2.val).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
  have hall_split :
      (Finset.univ.filter fun p : Fin d × Fin d => p.1.val ≤ p.2.val).card +
        (Finset.univ.filter fun p : Fin d × Fin d => p.2.val < p.1.val).card = d * d := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          (Finset.univ.filter fun p : Fin d × Fin d => p.1.val ≤ p.2.val) ∪
          (Finset.univ.filter fun p : Fin d × Fin d => p.2.val < p.1.val) = Finset.univ := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
  have hdd : 2 * (Finset.univ.filter fun p : Fin d × Fin d => p.1.val ≤ p.2.val).card =
      d * d + d := by omega
  linarith [hdd, show d * (d + 1) = d * d + d by ring]

/-- **Gerzon's Real Bound (Lemmens–Seidel 1973)**:
Any equiangular family of `N` unit vectors in `ℝ^d` with squared overlap `α < 1` satisfies
`2 * N ≤ d * (d + 1)` (i.e. `N ≤ d(d+1)/2`). -/
theorem gerzon_real_bound {N d : ℕ} {v : Fin N → Fin d → ℝ}
    (hv : IsRealUnitFamily v) {α : ℝ} (hα_lt : α < 1) (hequi : IsRealEquiangular v α) :
    2 * N ≤ d * (d + 1) := by
  let symVec : Fin N → (UpperTri d → ℝ) := fun i p => v i p.1.1 * v i p.1.2
  have hli : LinearIndependent ℝ symVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hM_zero : ∀ a b : Fin d, ∑ i : Fin N, c i * (v i a * v i b) = 0 := by
      intro a b
      by_cases hle : a.val ≤ b.val
      · have := congrFun hc ⟨(a, b), hle⟩
        simpa [symVec, Finset.sum_apply] using this
      · have hle' : b.val ≤ a.val := by omega
        have := congrFun hc ⟨(b, a), hle'⟩
        simp only [symVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        refine Eq.trans (Finset.sum_congr rfl fun i _ => by ring) this
    have hquad_zero :
        ∑ i : Fin N, ∑ j : Fin N, c i * c j * (rInner (v i) (v j)) ^ 2 = 0 := by
      have hsum_sq :
          ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, c i * (v i a * v i b)) ^ 2 =
            ∑ i : Fin N, ∑ j : Fin N, c i * c j * (rInner (v i) (v j)) ^ 2 := by
        calc
          ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, c i * (v i a * v i b)) ^ 2
            = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N,
                (c i * (v i a * v i b)) * (c j * (v j a * v j b)) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  rw [sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d,
                (c i * (v i a * v i b)) * (c j * (v j a * v j b)) := by
                  trans ∑ a : Fin d, ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin d,
                      (c i * (v i a * v i b)) * (c j * (v j a * v j b))
                  · refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin N, c i * c j * (rInner (v i) (v j)) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  unfold rInner
                  rw [sq, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => by ring
      rw [← hsum_sq]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [hM_zero a b, zero_pow two_ne_zero]
    by_cases hN2 : 2 ≤ N
    · have hα_nn : 0 ≤ α := by
        have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
        rw [← hequi ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
        exact sq_nonneg _
      have hexpand :
          ∑ i : Fin N, ∑ j : Fin N, c i * c j * (rInner (v i) (v j)) ^ 2 =
            (1 - α) * (∑ i : Fin N, (c i) ^ 2) + α * (∑ i : Fin N, c i) ^ 2 := by
        have hterm : ∀ i j : Fin N,
            c i * c j * (rInner (v i) (v j)) ^ 2 =
              (if i = j then (1 - α) * (c i) ^ 2 else 0) + α * (c i * c j) := by
          intro i j
          by_cases hij : i = j
          · subst hij
            have hself : rInner (v i) (v i) = 1 := by
              unfold rInner
              simpa [rNormSq, sq] using hv i
            rw [if_pos rfl, hself]
            ring
          · rw [if_neg hij, hequi i j hij]
            ring
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        · rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      rw [hexpand] at hquad_zero
      have h1 : 0 ≤ α * (∑ i : Fin N, c i) ^ 2 := by positivity
      have h2 : 0 ≤ (1 - α) * (∑ i : Fin N, (c i) ^ 2) :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hsum_sq_zero : ∑ i : Fin N, (c i) ^ 2 = 0 := by nlinarith
      intro i
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (c k)).mp
          hsum_sq_zero i (Finset.mem_univ i))
    · intro i
      have hsum_sq : ∑ k : Fin N, (c k) ^ 2 = 0 := by
        have hdiag : ∑ k : Fin N, ∑ j : Fin N,
            c k * c j * (rInner (v k) (v j)) ^ 2 = ∑ k : Fin N, (c k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsub : ∀ j : Fin N, j = k := fun j => Fin.ext (by omega)
          rw [Finset.sum_eq_single k (fun j _ hjk => absurd (hsub j) hjk)
            (fun h => absurd (Finset.mem_univ k) h)]
          have hself : rInner (v k) (v k) = 1 := by
            unfold rInner
            simpa [rNormSq, sq] using hv k
          rw [hself]
          ring
        linarith
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (c k)).mp
          hsum_sq i (Finset.mem_univ i))
  have hle := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_fin, Module.finrank_pi] at hle
  have hcard := card_upperTri_mul_two d
  omega

/-! ## Section 5: Zauner's SIC-POVM Structural Theorems & Dimension 2 Witness -/

/-- At Gerzon's maximal cardinality `N = d²` (`d ≥ 2`), the Welch bound specializes to `1 / (d + 1)`. -/
theorem sic_povm_overlap_eq_welch {d : ℕ} (hd : 2 ≤ d) :
    (((d ^ 2 : ℕ) : ℝ) - (d : ℝ)) / ((d : ℝ) * (((d ^ 2 : ℕ) : ℝ) - 1)) =
      1 / ((d : ℝ) + 1) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd_sub : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  push_cast
  field_simp [hdR, hd1, hd2]
  ring

/-- **Zauner SIC-POVM Automatic POVM / Tight-Frame Theorem**:
Any `d²` unit vectors in `ℂ^d` (`d ≥ 2`) with pairwise squared overlap `1 / (d + 1)` automatically
saturate the Welch bound and form a quantum POVM (`∑_i (1/d) |v_i⟩⟨v_i| = I_d`). -/
theorem sic_povm_is_etf_and_povm {d : ℕ} (hd : 2 ≤ d) {v : Fin (d ^ 2) → Fin d → ℂ}
    (hsic : IsSicPovm v) :
    IsComplexTightFrame v (d : ℝ) ∧
      ∀ a b : Fin d, ∑ i : Fin (d ^ 2), ((1 / (d : ℝ) : ℂ) * cRankOneProj (v i) a b) =
        if a = b then 1 else 0 := by
  have hd_pos : 0 < d := by omega
  have hN2 : 2 ≤ d ^ 2 := by nlinarith
  have hμ : ∀ i j : Fin (d ^ 2), i ≠ j →
      Complex.normSq (cInner (v i) (v j)) ≤ 1 / ((d : ℝ) + 1) :=
    fun i j hij => le_of_eq (hsic.2 i j hij)
  have hetf : IsComplexETF v (1 / ((d : ℝ) + 1)) :=
    (welch_equality_iff_etf hd_pos hN2 hsic.1 hμ).mp (sic_povm_overlap_eq_welch hd).symm
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have htf : IsComplexTightFrame v (d : ℝ) := by
    intro a b
    have h := hetf.2.1 a b
    have hdiv : ((d ^ 2 : ℕ) : ℝ) / (d : ℝ) = (d : ℝ) := by
      push_cast
      field_simp [hdR]
    rw [hdiv] at h
    exact h
  refine ⟨htf, ?_⟩
  intro a b
  rw [← Finset.mul_sum]
  change (1 / (d : ℂ)) * cFrameOp v a b = if a = b then 1 else 0
  rw [htf a b]
  by_cases hab : a = b
  · subst hab
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    simp [hdC]
  · simp [hab]

/-- **SIC-POVM Informational Completeness**:
The `d²` rank-1 projectors `{|v_i⟩⟨v_i|}` of any SIC-POVM in `ℂ^d` (`d ≥ 1`) are ℝ-linearly
independent in the `d²`-dimensional space `Herm_d(ℂ)`. -/
theorem sic_povm_projectors_linearIndependent {d : ℕ} (hd : 1 ≤ d) {v : Fin (d ^ 2) → Fin d → ℂ}
    (hsic : IsSicPovm v) :
    LinearIndependent ℝ (fun i : Fin (d ^ 2) => hermToReal (cRankOneProj (v i))) := by
  have hlt : 1 / ((d : ℝ) + 1) < 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]
    linarith
  exact equiangular_projectors_linearIndependent hsic.1 hlt hsic.2

/-- Explicit `d = 2` Zauner SIC-POVM (regular tetrahedron on the Bloch sphere):
4 unit vectors in `ℂ²` with constant pairwise squared overlap `1 / 3`. -/
noncomputable def sicPovmD2 : Fin (2 ^ 2) → Fin 2 → ℂ
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![((Real.sqrt 3)⁻¹ : ℝ), ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)]
  | ⟨2, _⟩ =>
      ![((Real.sqrt 3)⁻¹ : ℝ),
        ⟨-(Real.sqrt 2 / (2 * Real.sqrt 3)), Real.sqrt 2 / 2⟩]
  | ⟨3, _⟩ =>
      ![((Real.sqrt 3)⁻¹ : ℝ),
        ⟨-(Real.sqrt 2 / (2 * Real.sqrt 3)), -(Real.sqrt 2 / 2)⟩]

/-- **Certified Existence of a `d = 2` Zauner SIC-POVM** (`N = 4`, `α = 1/3`). -/
theorem sic_povm_d2_exists : ∃ v : Fin (2 ^ 2) → Fin 2 → ℂ, IsSicPovm v := by
  refine ⟨sicPovmD2, ?_, ?_⟩
  · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3ne : Real.sqrt 3 ≠ 0 := by positivity
    intro i
    fin_cases i <;>
    · simp only [cNormSq, Fin.sum_univ_two, sicPovmD2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im]
      field_simp [hs3ne]
      nlinarith [hsq2, hsq3]
  · have h2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3_2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2_4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by nlinarith
    have hs3ne : Real.sqrt 3 ≠ 0 := by positivity
    intro i j hij
    fin_cases i <;> fin_cases j <;>
    · first
      | exact absurd rfl hij
      | (simp only [cInner, Fin.sum_univ_two, sicPovmD2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
         push_cast
         field_simp [hs3ne]
         ring_nf
         simp only [h2_4, h3_4, h2_2, h3_2]
         try norm_num)

/-! ## Section 6: Mutually Unbiased Bases (MUB) Upper Bound (`M ≤ d + 1`) -/

/-- A collection of `M` Mutually Unbiased Bases (MUBs) in `ℂ^d`:
each basis `B r` is orthonormal, and `|⟨B r k, B s l⟩|² = 1/d` for all `r ≠ s`. -/
def IsMubFamily {M d : ℕ} (B : Fin M → Fin d → Fin d → ℂ) : Prop :=
  (∀ r : Fin M, ∀ k l : Fin d, cInner (B r k) (B r l) = if k = l then 1 else 0) ∧
  (∀ r s : Fin M, r ≠ s → ∀ k l : Fin d,
    Complex.normSq (cInner (B r k) (B s l)) = 1 / (d : ℝ))

private lemma mub_basis_unit {M d : ℕ} {B : Fin M → Fin d → Fin d → ℂ}
    (hB : IsMubFamily B) (r : Fin M) (k : Fin d) : cNormSq (B r k) = 1 := by
  have h := hB.1 r k k
  rw [if_pos rfl, cInner_self_eq_normSq] at h
  exact_mod_cast h

/-- **MUB Cardinality Upper Bound (Wootters–Fields 1989 / Bandyopadhyay et al.)**:
Any collection of `M` mutually unbiased orthonormal bases in `ℂ^d` (`d ≥ 2`) satisfies
`M ≤ d + 1`. -/
theorem mub_card_le_add_one {M d : ℕ} (hd : 2 ≤ d) {B : Fin M → Fin d → Fin d → ℂ}
    (hB : IsMubFamily B) : M ≤ d + 1 := by
  have hd_pos : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  -- Traceless projectors Q_{r, k} = |B_{r,k}⟩⟨B_{r,k}| - (1/d) I_d for k ∈ Fin (d - 1),
  -- together with I_d itself: Option (Fin M × Fin (d - 1)) has M * (d - 1) + 1 elements.
  let Qmat : Option (Fin M × Fin (d - 1)) → Fin d → Fin d → ℂ
    | none => fun a b => if a = b then 1 else 0
    | some (r, k) =>
        let k' : Fin d := ⟨k.val, by omega⟩
        fun a b => cRankOneProj (B r k') a b - if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0
  have hQ_herm : ∀ idx a b, Qmat idx b a = star (Qmat idx a b) := by
    intro idx a b
    cases idx with
    | none =>
      by_cases hab : a = b
      · subst hab; simp [Qmat]
      · have hba : b ≠ a := Ne.symm hab
        simp [Qmat, hab, hba]
    | some rk =>
      rcases rk with ⟨r, k⟩
      simp only [Qmat, cRankOneProj, star_sub, star_mul, star_star]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
  -- Pairwise Frobenius inner product Re(∑_{a,b} Q_x(a,b) * conj(Q_y(a,b)))
  have hFrob_id_proj : ∀ (u : Fin d → ℂ), cNormSq u = 1 →
      (∑ a : Fin d, ∑ b : Fin d,
        (if a = b then (1 : ℂ) else 0) *
          star (cRankOneProj u a b - if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0)) = 0 := by
    intro u hu
    have hrow : ∀ a : Fin d,
        (∑ b : Fin d, (if a = b then (1 : ℂ) else 0) *
          star (cRankOneProj u a b - if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0)) =
        (Complex.normSq (u a) : ℂ) - ((1 / (d : ℝ) : ℝ) : ℂ) := by
      intro a
      rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [↓reduceIte, one_mul, cRankOneProj, star_sub,
        Complex.star_def, Complex.conj_ofReal, Complex.mul_conj]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, ← Complex.ofReal_sum]
    have hsum1 : (∑ a : Fin d, Complex.normSq (u a)) = 1 := hu
    rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    have hd1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hdR]
    rw [hd1, Complex.ofReal_one, sub_self]
  have hFrob_proj_proj : ∀ (u w : Fin d → ℂ), cNormSq u = 1 → cNormSq w = 1 →
      (∑ a : Fin d, ∑ b : Fin d,
        (cRankOneProj u a b - if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) *
        star (cRankOneProj w a b - if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0)) =
      ((Complex.normSq (cInner u w) - 1 / (d : ℝ)) : ℂ) := by
    intro u w hu hw
    have h1 :
        ∑ a : Fin d, ∑ b : Fin d,
          cRankOneProj u a b * star (cRankOneProj w a b) =
        (Complex.normSq (cInner u w) : ℂ) := by
      rw [← Complex.mul_conj, ← Complex.star_def]
      unfold cRankOneProj cInner
      rw [star_sum, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [star_mul, star_star]
      ring
    have hdiag_u :
        ∑ a : Fin d, ∑ b : Fin d,
          cRankOneProj u a b * star (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) =
        ((1 / (d : ℝ) : ℝ) : ℂ) := by
      have hrow : ∀ a : Fin d,
          ∑ b : Fin d, cRankOneProj u a b * star (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) =
            (Complex.normSq (u a) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ) := by
        intro a
        rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
          (fun h => absurd (Finset.mem_univ a) h)]
        simp only [↓reduceIte, cRankOneProj, Complex.star_def, Complex.conj_ofReal, Complex.mul_conj]
      simp_rw [hrow, ← Finset.sum_mul, ← Complex.ofReal_sum]
      have hsum1 : (∑ a : Fin d, Complex.normSq (u a)) = 1 := hu
      rw [hsum1, Complex.ofReal_one, one_mul]
    have hdiag_w :
        ∑ a : Fin d, ∑ b : Fin d,
          (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) * star (cRankOneProj w a b) =
        ((1 / (d : ℝ) : ℝ) : ℂ) := by
      have hrow : ∀ a : Fin d,
          ∑ b : Fin d,
            (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) * star (cRankOneProj w a b) =
            ((1 / (d : ℝ) : ℝ) : ℂ) * (Complex.normSq (w a) : ℂ) := by
        intro a
        rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
          (fun h => absurd (Finset.mem_univ a) h)]
        simp only [↓reduceIte, cRankOneProj, star_mul, star_star]
        rw [Complex.star_def, Complex.mul_conj]
      simp_rw [hrow, ← Finset.mul_sum, ← Complex.ofReal_sum]
      have hsum1 : (∑ a : Fin d, Complex.normSq (w a)) = 1 := hw
      rw [hsum1, Complex.ofReal_one, mul_one]
    have hdiag_id :
        ∑ a : Fin d, ∑ b : Fin d,
          (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) *
          star (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) =
        ((1 / (d : ℝ) : ℝ) : ℂ) := by
      have hrow : ∀ a : Fin d,
          ∑ b : Fin d,
            (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) *
            star (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) =
            (((1 / (d : ℝ)) * (1 / (d : ℝ)) : ℝ) : ℂ) := by
        intro a
        rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
          (fun h => absurd (Finset.mem_univ a) h)]
        simp
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      field_simp [hdR]
    have hexpand :
        ∑ a : Fin d, ∑ b : Fin d,
          (cRankOneProj u a b - if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) *
          star (cRankOneProj w a b - if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) =
        (∑ a : Fin d, ∑ b : Fin d, cRankOneProj u a b * star (cRankOneProj w a b)) -
        (∑ a : Fin d, ∑ b : Fin d,
          cRankOneProj u a b * star (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0)) -
        (∑ a : Fin d, ∑ b : Fin d,
          (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) * star (cRankOneProj w a b)) +
        (∑ a : Fin d, ∑ b : Fin d,
          (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) *
          star (if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0)) := by
      simp_rw [star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hexpand, h1, hdiag_u, hdiag_w, hdiag_id]
    push_cast
    ring
  have hFrob_id_id :
      (∑ a : Fin d, ∑ b : Fin d,
        (if a = b then (1 : ℂ) else 0) * star (if a = b then (1 : ℂ) else 0)) = (d : ℂ) := by
    have hrow : ∀ a : Fin d,
        ∑ b : Fin d, (if a = b then (1 : ℂ) else 0) * star (if a = b then (1 : ℂ) else 0) = 1 := by
      intro a
      rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp
    simp_rw [hrow]
    simp
  -- Pairwise inner product formula for Qmat x, Qmat y
  have hFrob_Q : ∀ x y : Option (Fin M × Fin (d - 1)),
      (∑ a : Fin d, ∑ b : Fin d, Qmat x a b * star (Qmat y a b)) =
        match x, y with
        | none, none => (d : ℂ)
        | none, some _ => 0
        | some _, none => 0
        | some (r, k), some (s, l) =>
            if r = s then
              if k = l then ((1 - 1 / (d : ℝ) : ℝ) : ℂ) else ((-(1 / (d : ℝ)) : ℝ) : ℂ)
            else 0 := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => exact hFrob_id_id
      | some sl =>
        rcases sl with ⟨s, l⟩
        exact hFrob_id_proj (B s ⟨l.val, by omega⟩) (mub_basis_unit hB s ⟨l.val, by omega⟩)
    | some rk =>
      rcases rk with ⟨r, k⟩
      cases y with
      | none =>
        have hconj :
            (∑ a : Fin d, ∑ b : Fin d, Qmat (some (r, k)) a b * star (Qmat none a b)) =
            star (∑ a : Fin d, ∑ b : Fin d, Qmat none a b * star (Qmat (some (r, k)) a b)) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [star_mul, star_star, mul_comm]
        rw [hconj, hFrob_id_proj (B r ⟨k.val, by omega⟩) (mub_basis_unit hB r ⟨k.val, by omega⟩),
          star_zero]
      | some sl =>
        rcases sl with ⟨s, l⟩
        have hpp := hFrob_proj_proj (B r ⟨k.val, by omega⟩) (B s ⟨l.val, by omega⟩)
          (mub_basis_unit hB r ⟨k.val, by omega⟩) (mub_basis_unit hB s ⟨l.val, by omega⟩)
        change (∑ a : Fin d, ∑ b : Fin d,
          (cRankOneProj (B r ⟨k.val, by omega⟩) a b -
            if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0) *
          star (cRankOneProj (B s ⟨l.val, by omega⟩) a b -
            if a = b then ((1 / (d : ℝ) : ℝ) : ℂ) else 0)) = _
        rw [hpp]
        dsimp only
        by_cases hrs : r = s
        · subst hrs
          rw [if_pos rfl]
          by_cases hkl : k = l
          · subst hkl
            rw [if_pos rfl, hB.1 r ⟨k.val, by omega⟩ ⟨k.val, by omega⟩, if_pos rfl, map_one]
            push_cast
            rfl
          · rw [if_neg hkl]
            have hne : (⟨k.val, by omega⟩ : Fin d) ≠ ⟨l.val, by omega⟩ := fun h =>
              hkl (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
            rw [hB.1 r ⟨k.val, by omega⟩ ⟨l.val, by omega⟩, if_neg hne, map_zero]
            push_cast
            ring
        · rw [if_neg hrs, hB.2 r s hrs ⟨k.val, by omega⟩ ⟨l.val, by omega⟩]
          push_cast
          ring
  -- Prove LinearIndependent ℝ (fun idx => hermToReal (Qmat idx))
  have hli : LinearIndependent ℝ (fun idx : Option (Fin M × Fin (d - 1)) => hermToReal (Qmat idx)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hM_herm : ∀ a b,
        (∑ idx : Option (Fin M × Fin (d - 1)), (c idx : ℂ) * Qmat idx b a) =
        star (∑ idx : Option (Fin M × Fin (d - 1)), (c idx : ℂ) * Qmat idx a b) := by
      intro a b
      rw [star_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [star_mul, mul_comm, ← hQ_herm idx a b]
      have hcidx : star (c idx : ℂ) = (c idx : ℂ) := by simp
      rw [hcidx]
    have hM_coord :
        hermToReal (fun a b => ∑ idx : Option (Fin M × Fin (d - 1)), (c idx : ℂ) * Qmat idx a b) = 0 := by
      ext p
      have hp := congrFun hc p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
      unfold hermToReal at hp ⊢
      split_ifs with hle
      · simp only [hle, ↓reduceIte] at hp
        rw [Complex.re_sum]
        refine Eq.trans (Finset.sum_congr rfl fun idx _ => ?_) hp
        simp [Complex.mul_re]
      · simp only [hle, ↓reduceIte] at hp
        rw [Complex.im_sum]
        refine Eq.trans (Finset.sum_congr rfl fun idx _ => ?_) hp
        simp [Complex.mul_im]
    have hM_zero : ∀ a b, ∑ idx : Option (Fin M × Fin (d - 1)), (c idx : ℂ) * Qmat idx a b = 0 :=
      hermToReal_linear_zero _ hM_herm hM_coord
    have hFrob_zero :
        (∑ x : Option (Fin M × Fin (d - 1)), ∑ y : Option (Fin M × Fin (d - 1)),
          (c x : ℂ) * (c y : ℂ) * (∑ a : Fin d, ∑ b : Fin d, Qmat x a b * star (Qmat y a b))).re = 0 := by
      have htot :
          ∑ a : Fin d, ∑ b : Fin d,
            Complex.normSq (∑ idx : Option (Fin M × Fin (d - 1)), (c idx : ℂ) * Qmat idx a b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [hM_zero a b, map_zero]
      rw [← htot]
      trans (∑ a : Fin d, ∑ b : Fin d,
        (∑ x, (c x : ℂ) * Qmat x a b) * star (∑ y, (c y : ℂ) * Qmat y a b)).re
      · congr 1
        calc
          ∑ x, ∑ y, (c x : ℂ) * (c y : ℂ) * (∑ a : Fin d, ∑ b : Fin d, Qmat x a b * star (Qmat y a b))
            = ∑ x, ∑ y, ∑ a : Fin d, ∑ b : Fin d,
                ((c x : ℂ) * Qmat x a b) * star ((c y : ℂ) * Qmat y a b) := by
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
                  ring
          _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x, ∑ y,
                ((c x : ℂ) * Qmat x a b) * star ((c y : ℂ) * Qmat y a b) := by
                  trans ∑ x, ∑ a : Fin d, ∑ b : Fin d, ∑ y,
                      ((c x : ℂ) * Qmat x a b) * star ((c y : ℂ) * Qmat y a b)
                  · refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : Fin d, ∑ b : Fin d,
                (∑ x, (c x : ℂ) * Qmat x a b) * star (∑ y, (c y : ℂ) * Qmat y a b) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  rw [star_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      · rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => (normSq_eq_mul_star_re _).symm
    -- Evaluate the block-diagonal quadratic form explicitly:
    -- d * c(none)² + ∑_r [ (∑_k c(r,k)²) - (1/d) (∑_k c(r,k))² ] = 0
    have hblock :
        (∑ x : Option (Fin M × Fin (d - 1)), ∑ y : Option (Fin M × Fin (d - 1)),
          (c x : ℂ) * (c y : ℂ) * (∑ a : Fin d, ∑ b : Fin d, Qmat x a b * star (Qmat y a b))).re =
        (d : ℝ) * (c none) ^ 2 +
          ∑ r : Fin M,
            ((∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) -
              (1 / (d : ℝ)) * (∑ k : Fin (d - 1), c (some (r, k))) ^ 2) := by
      simp_rw [hFrob_Q]
      rw [Fintype.sum_option, Complex.add_re]
      congr 1
      · rw [Fintype.sum_option]
        simp only [mul_zero, Finset.sum_const_zero, add_zero]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      · rw [Fintype.sum_prod_type, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hinner_r :
            (∑ k : Fin (d - 1), ∑ y : Option (Fin M × Fin (d - 1)),
              (c (some (r, k)) : ℂ) * (c y : ℂ) *
                match some (r, k), y with
                | none, none => (d : ℂ)
                | none, some _ => 0
                | some _, none => 0
                | some (r', k'), some (s, l) =>
                    if r' = s then
                      if k' = l then ((1 - 1 / (d : ℝ) : ℝ) : ℂ)
                      else ((-(1 / (d : ℝ)) : ℝ) : ℂ)
                    else 0).re =
            (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) -
              (1 / (d : ℝ)) * (∑ k : Fin (d - 1), c (some (r, k))) ^ 2 := by
          have hrow : ∀ k : Fin (d - 1),
              (∑ y : Option (Fin M × Fin (d - 1)),
                (c (some (r, k)) : ℂ) * (c y : ℂ) *
                  match some (r, k), y with
                  | none, none => (d : ℂ)
                  | none, some _ => 0
                  | some _, none => 0
                  | some (r', k'), some (s, l) =>
                      if r' = s then
                        if k' = l then ((1 - 1 / (d : ℝ) : ℝ) : ℂ)
                        else ((-(1 / (d : ℝ)) : ℝ) : ℂ)
                      else 0).re =
              (c (some (r, k))) ^ 2 -
                (1 / (d : ℝ)) * (c (some (r, k)) * ∑ l : Fin (d - 1), c (some (r, l))) := by
            intro k
            rw [Fintype.sum_option, mul_zero, zero_add, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single r
              (fun s _ hsr => by
                refine Finset.sum_eq_zero fun l _ => ?_
                simp [Ne.symm hsr])
              (fun h => absurd (Finset.mem_univ r) h)]
            rw [Complex.re_sum]
            have hterm : ∀ l : Fin (d - 1),
                ((c (some (r, k)) : ℂ) * (c (some (r, l)) : ℂ) *
                  if k = l then ((1 - 1 / (d : ℝ) : ℝ) : ℂ) else ((-(1 / (d : ℝ)) : ℝ) : ℂ)).re =
                (if k = l then (c (some (r, k))) ^ 2 else 0) -
                  (1 / (d : ℝ)) * (c (some (r, k)) * c (some (r, l))) := by
              intro l
              by_cases hkl : k = l
              · subst hkl
                rw [if_pos rfl, if_pos rfl, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
                  Complex.ofReal_re]
                ring
              · rw [if_neg hkl, if_neg hkl, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
                  Complex.ofReal_re]
                ring
            simp only [↓reduceIte]
            simp_rw [hterm]
            rw [Finset.sum_sub_distrib]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [Complex.re_sum]
          simp_rw [hrow]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        exact hinner_r
    rw [hblock] at hFrob_zero
    -- For each r, Cauchy–Schwarz gives (∑_{k : Fin (d-1)} x_k)² ≤ (d-1) ∑ x_k²,
    -- hence (∑ x_k²) - (1/d)(∑ x_k)² ≥ (1/d) ∑ x_k² ≥ 0!
    have hcs_r : ∀ r : Fin M,
        (1 / (d : ℝ)) * (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) ≤
          (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) -
            (1 / (d : ℝ)) * (∑ k : Fin (d - 1), c (some (r, k))) ^ 2 := by
      intro r
      have hcs : (∑ k : Fin (d - 1), c (some (r, k))) ^ 2 ≤
          ((d - 1 : ℕ) : ℝ) * (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d - 1)))
          (fun _ => (1 : ℝ)) (fun k => c (some (r, k)))
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast] at hcs
      have hmul : (1 / (d : ℝ)) * (∑ k : Fin (d - 1), c (some (r, k))) ^ 2 ≤
          (1 / (d : ℝ)) * (((d : ℝ) - 1) * (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      have hident :
          (1 / (d : ℝ)) * (((d : ℝ) - 1) * (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2)) =
          (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) -
            (1 / (d : ℝ)) * (∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) := by
        field_simp [hdR]
      linarith
    have hsum_nn :
        0 ≤ ∑ r : Fin M,
          ((∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) -
            (1 / (d : ℝ)) * (∑ k : Fin (d - 1), c (some (r, k))) ^ 2) :=
      Finset.sum_nonneg fun r _ => le_trans (by positivity) (hcs_r r)
    have hnone_zero : c none = 0 := by
      have hsq : (c none) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq
    have hblocks_zero :
        ∑ r : Fin M,
          ((∑ k : Fin (d - 1), (c (some (r, k))) ^ 2) -
            (1 / (d : ℝ)) * (∑ k : Fin (d - 1), c (some (r, k))) ^ 2) = 0 := by
      nlinarith
    intro idx
    cases idx with
    | none => exact hnone_zero
    | some rk =>
      rcases rk with ⟨r, k⟩
      have hr_zero :
          (∑ j : Fin (d - 1), (c (some (r, j))) ^ 2) -
            (1 / (d : ℝ)) * (∑ j : Fin (d - 1), c (some (r, j))) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ => le_trans (by positivity) (hcs_r s)).mp
          hblocks_zero r (Finset.mem_univ r)
      have hsq_sum_zero : ∑ j : Fin (d - 1), (c (some (r, j))) ^ 2 = 0 := by
        have h1 := hcs_r r
        have h2 : 0 ≤ ∑ j : Fin (d - 1), (c (some (r, j))) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        have hinv_pos : 0 < 1 / (d : ℝ) := by positivity
        nlinarith
      have hkj_zero : (c (some (r, k))) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp
          hsq_sum_zero k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hkj_zero
  have hle := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hle
  -- M * (d - 1) + 1 ≤ d * d ⇒ M * (d - 1) ≤ (d + 1) * (d - 1) ⇒ M ≤ d + 1
  have hmul : M * (d - 1) ≤ (d + 1) * (d - 1) := by
    have hdd : (d + 1) * (d - 1) + 1 = d * d := by
      zify [show 1 ≤ d by omega]
      ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

#print axioms cFrameOp_hermitian
#print axioms cFrameOp_trace_unit
#print axioms cFramePotential_eq_frameOp_frobenius
#print axioms cFramePotential_sub_lower_bound_eq
#print axioms benedetto_fickus_frame_potential_bound
#print axioms tight_frame_iff_frame_potential_eq
#print axioms welch_sum_bound
#print axioms welch_max_coherence_bound
#print axioms welch_equality_iff_etf
#print axioms frobenius_sq_linear_comb_proj
#print axioms equiangular_projectors_linearIndependent
#print axioms gerzon_complex_bound
#print axioms real_frame_potential_bound
#print axioms gerzon_real_bound
#print axioms sic_povm_overlap_eq_welch
#print axioms sic_povm_is_etf_and_povm
#print axioms sic_povm_projectors_linearIndependent
#print axioms sic_povm_d2_exists
#print axioms mub_card_le_add_one

end Wave12.ZaunerSicPovmWelchGerzon
