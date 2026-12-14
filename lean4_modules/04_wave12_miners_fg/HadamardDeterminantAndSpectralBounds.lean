/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard's Maximal Determinant Inequality, Order Divisibility & Sylvester/Paley Spectral Optimality

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::10`**
(`BRIDGE_B::10_OKOUNKOV_PIERI_CONE_HORN_TO_MAHLER_VOLUME_AND_HADAMARD_DET`), connecting
volume/determinant extremal inequalities, Gram-matrix positivity, and orthogonal spectral
optimality directly to Hadamard's Maximal Determinant Problem (`WIKI-012`), Hadamard Conjecture
(`PROB-01`), and Mahler Volume / log-concavity barriers (`WIKI-189`, `WIKI-51-MAHLER-S-CONJECTURE`).

## Main Certified Theorems
1. **Schur Complement & Hadamard's PSD Determinant Inequality (with Exact Equality)**
   (`hadamard_psd_det_nonneg_and_le`, `hadamard_psd_det_eq_iff_diagonal`):
   For EVERY symmetric PSD matrix `G : Matrix (Fin n) (Fin n) ℝ`, `0 ≤ det G ≤ ∏ i, G i i`, and
   when `∀ i, 0 < G i i`, equality holds **if and only if** `G` is diagonal (`∀ i ≠ j, G i j = 0`).
   Proved via explicit unit lower-triangular Schur factorization `G = L * B` with zero eigenvalue machinery.
2. **Hadamard's Maximal Determinant Inequality (1893) & Orthogonal-Row Equality**
   (`hadamard_det_sq_le_prod_row_norm_sq`, `hadamard_abs_det_le_prod_row_norm`,
   `hadamard_det_eq_iff_orthogonal_rows`):
   For EVERY `A : Matrix (Fin n) (Fin n) ℝ`, `(det A)² ≤ ∏ i, ∑ j, (A i j)²` and
   `|det A| ≤ ∏ i, ‖A_{i,·}‖₂`, with equality (for nonzero rows) **iff** rows are pairwise orthogonal.
3. **Hadamard `±1` & `{0, 1}` Maximal Determinant Bounds**
   (`hadamard_pmOne_det_sq_le`, `hadamard_pmOne_det_eq_iff_hadamard`, `zero_one_matrix_det_sq_le`):
   - Every matrix with entries in `[-1, 1]` satisfies `(det A)² ≤ n^n`, attaining equality **iff**
     `A` is a Hadamard matrix (`A i j ∈ {-1, 1}` and `A Aᵀ = n I_n`).
   - Every `{0, 1}` matrix `B` of order `n` satisfies `(2^n det B)² ≤ (n + 1)^{n + 1}` via bordered
     `±1` embedding.
4. **Hadamard Matrix Order Divisibility Theorem (Hadamard 1893)**
   (`hadamard_order_divisible_by_four`):
   Every Hadamard matrix of order `n` satisfies `n = 0 ∨ n = 1 ∨ n = 2 ∨ 4 ∣ n`.
5. **Spectral Optimality, Sylvester–Kronecker Closure & Paley Type-I Infinite Family**
   (`hadamard_transpose_isHadamard`, `hadamard_spectral_isometry`, `hadamard_kronecker_closure`,
   `sylvester_hadamard_exists`, `paley_type1_hadamard_exists`):
   - Every Hadamard matrix satisfies `Hᵀ H = n I_n` and `‖H x‖₂² = n ‖x‖₂²` (flat singular spectrum).
   - Hadamard matrices are closed under Kronecker product (yielding Sylvester orders `2^k` for all `k`).
   - **Paley Type-I Theorem (1933)**: For EVERY prime `p ≡ 3 (mod 4)`, there exists a Hadamard matrix
     of order `p + 1` constructed from the quadratic character on `ZMod p`.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 Certified Classical Theorems**: All determinant inequalities, equality characterizations,
  order divisibility, Sylvester `2^k` family, and Paley `p + 1` (`p ≡ 3 mod 4`) infinite family are
  unconditionally machine-checked. The full Hadamard Conjecture (`4 ∣ n ⇒ ∃ H_n`, e.g. `n = 668`)
  and general Hadamard maximal determinant for `n ≢ 0 (mod 4)` remain open problems.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave12.HadamardDeterminantAndSpectralBounds

open Finset Matrix

/-! ## Section 1: Symmetric PSD Matrices, Cauchy–Schwarz & Schur Complement Factorization -/

/-- A real `n × n` matrix `G` is symmetric positive semidefinite (PSD). -/
def IsSymmPSD {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.IsSymm ∧ ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * G i j * x j

/-- Every Gram matrix `A * Aᵀ` is symmetric PSD. -/
theorem mul_transpose_isSymmPSD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSymmPSD (A * Aᵀ) := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  · have heq : ∑ i : Fin m, ∑ j : Fin m, x i * (A * Aᵀ) i j * x j =
        ∑ k : Fin n, (∑ i : Fin m, x i * A i k) ^ 2 := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      trans ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m, (x i * A i k) * (x j * A j k)
      · trans ∑ i : Fin m, ∑ k : Fin n, ∑ j : Fin m, x i * (A i k * A j k) * x j
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [heq]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Every diagonal entry of a symmetric PSD matrix is nonnegative. -/
theorem IsSymmPSD.diag_nonneg {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsSymmPSD G) (i : Fin n) : 0 ≤ G i i := by
  let e : Fin n → ℝ := fun k => if k = i then 1 else 0
  have h := hG.2 e
  have heval : ∑ p : Fin n, ∑ q : Fin n, e p * G p q * e q = G i i := by
    rw [Finset.sum_eq_single i (fun p _ hp => by simp [e, hp]) (fun h0 => absurd (Finset.mem_univ i) h0)]
    rw [Finset.sum_eq_single i (fun q _ hq => by simp [e, hq]) (fun h0 => absurd (Finset.mem_univ i) h0)]
    simp [e]
  rwa [heval] at h

/-- **2×2 Principal Minor / Cauchy–Schwarz Inequality for PSD Matrices**:
`(G i j)² ≤ G i i * G j j` for all indices `i, j`. -/
theorem IsSymmPSD.cauchy_schwarz {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsSymmPSD G) (i j : Fin n) : (G i j) ^ 2 ≤ G i i * G j j := by
  by_cases hij : i = j
  · subst hij; exact le_of_eq (sq (G i i))
  · have hsym : G j i = G i j := by
      have := congrFun (congrFun hG.1 i) j
      simpa [Matrix.transpose_apply] using this
    -- Evaluate xᵀ G x for x = t • e_i + s • e_j:
    have hquad : ∀ t s : ℝ, 0 ≤ t ^ 2 * G i i + 2 * t * s * G i j + s ^ 2 * G j j := by
      intro t s
      let x : Fin n → ℝ := fun k => (if k = i then t else 0) + (if k = j then s else 0)
      have hx := hG.2 x
      have hx_i : x i = t := by simp [x, hij]
      have hx_j : x j = s := by simp [x, Ne.symm hij]
      have hx_other : ∀ k : Fin n, k ≠ i → k ≠ j → x k = 0 := by
        intro k hki hkj; simp [x, hki, hkj]
      have hsum_ij : ∀ f : Fin n → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
          ∑ k : Fin n, f k = f i + f j := by
        intro f hf
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have h0 : ∑ k ∈ (Finset.univ.erase i).erase j, f k = 0 :=
          Finset.sum_eq_zero fun k hk => hf k
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)
        rw [h0, add_zero]
      have heval : ∑ p : Fin n, ∑ q : Fin n, x p * G p q * x q =
          t ^ 2 * G i i + 2 * t * s * G i j + s ^ 2 * G j j := by
        have hinner : ∀ p : Fin n, ∑ q : Fin n, x p * G p q * x q =
            x p * G p i * t + x p * G p j * s := by
          intro p
          rw [hsum_ij (fun q => x p * G p q * x q)
            (fun q hqi hqj => by rw [hx_other q hqi hqj, mul_zero]), hx_i, hx_j]
        simp_rw [hinner]
        rw [hsum_ij (fun p => x p * G p i * t + x p * G p j * s)
          (fun p hpi hpj => by rw [hx_other p hpi hpj]; ring), hx_i, hx_j, hsym]
        ring
      rwa [heval] at hx
    have hii : 0 ≤ G i i := hG.diag_nonneg i
    have hjj : 0 ≤ G j j := hG.diag_nonneg j
    by_cases h0 : G i i = 0
    · -- If G i i = 0, then 2 t (G i j) + G j j ≥ 0 for all t forces G i j = 0!
      have hij0 : G i j = 0 := by
        by_contra hne
        have h1 := hquad (-(G j j + 1) / (2 * G i j)) 1
        rw [h0] at h1
        have hsimp : 2 * (-(G j j + 1) / (2 * G i j)) * 1 * G i j = -(G j j + 1) := by
          field_simp [hne]
        linarith
      rw [h0, hij0]; norm_num
    · have hii_pos : 0 < G i i := lt_of_le_of_ne hii (Ne.symm h0)
      have h1 := hquad (-G i j) (G i i)
      have hfact : (-G i j) ^ 2 * G i i + 2 * (-G i j) * G i i * G i j + (G i i) ^ 2 * G j j =
          G i i * (G i i * G j j - (G i j) ^ 2) := by ring
      rw [hfact] at h1
      have hdiff : 0 ≤ G i i * G j j - (G i j) ^ 2 := nonneg_of_mul_nonneg_right h1 hii_pos
      linarith

/-- If `G i i = 0` in a symmetric PSD matrix, then the entire `i`-th row is zero. -/
private lemma IsSymmPSD.row_eq_zero_of_diag_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsSymmPSD G) {i : Fin n} (h0 : G i i = 0) (j : Fin n) : G i j = 0 := by
  have hcs := hG.cauchy_schwarz i j
  rw [h0, zero_mul] at hcs
  have hsq0 : (G i j) ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq0

/-- **Schur Complement Positivity & Determinant Identity**:
For any symmetric PSD matrix `G` of size `(n + 1) × (n + 1)` with `a = G 0 0 > 0`,
the `n × n` Schur complement `S i j = G i.succ j.succ - a⁻¹ * G i.succ 0 * G 0 j.succ`
is symmetric PSD and satisfies `G.det = a * S.det`. -/
theorem schur_complement_psd_and_det {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : IsSymmPSD G) (ha : 0 < G 0 0) :
    let a := G 0 0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => G i.succ j.succ - a⁻¹ * G i.succ 0 * G 0 j.succ
    IsSymmPSD S ∧ G.det = a * S.det := by
  intro a S
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hsym : ∀ p q : Fin (n + 1), G q p = G p q := fun p q => by
    have := congrFun (congrFun hG.1 p) q
    simpa [Matrix.transpose_apply] using this
  constructor
  · -- Part 1: S is symmetric PSD
    refine ⟨?_, fun y => ?_⟩
    · ext i j
      simp only [S, Matrix.transpose_apply, Matrix.of_apply]
      rw [hsym i.succ j.succ, hsym 0 i.succ, hsym j.succ 0]
      ring
    · -- Plug x = Fin.cons (-a⁻¹ * ∑ j, G 0 j.succ * y j) y into xᵀ G x ≥ 0!
      let t : ℝ := ∑ j : Fin n, G 0 j.succ * y j
      let x : Fin (n + 1) → ℝ := Fin.cons (-a⁻¹ * t) y
      have hx := hG.2 x
      have heval : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), x p * G p q * x q =
          ∑ i : Fin n, ∑ j : Fin n, y i * S i j * y j := by
        rw [Fin.sum_univ_succ]
        simp_rw [Fin.sum_univ_succ]
        have hx0 : x 0 = -a⁻¹ * t := rfl
        have hxs : ∀ i : Fin n, x i.succ = y i := fun _ => rfl
        simp_rw [hx0, hxs]
        have h1 : ∑ j : Fin n, (-a⁻¹ * t) * G 0 j.succ * y j = -a⁻¹ * t ^ 2 := by
          have : ∀ j : Fin n, (-a⁻¹ * t) * G 0 j.succ * y j = (-a⁻¹ * t) * (G 0 j.succ * y j) := by
            intro j; ring
          simp_rw [this, ← Finset.mul_sum]
          change (-a⁻¹ * t) * t = -a⁻¹ * t ^ 2
          ring
        have h2 : ∑ i : Fin n, y i * G i.succ 0 * (-a⁻¹ * t) = -a⁻¹ * t ^ 2 := by
          have : ∀ i : Fin n, y i * G i.succ 0 * (-a⁻¹ * t) = (-a⁻¹ * t) * (G 0 i.succ * y i) := by
            intro i; rw [hsym 0 i.succ]; ring
          simp_rw [this, ← Finset.mul_sum]
          change (-a⁻¹ * t) * t = -a⁻¹ * t ^ 2
          ring
        have hS_expand : ∑ i : Fin n, ∑ j : Fin n, y i * S i j * y j =
            (∑ i : Fin n, ∑ j : Fin n, y i * G i.succ j.succ * y j) - a⁻¹ * t ^ 2 := by
          have hpt : ∀ i j : Fin n, y i * S i j * y j =
              y i * G i.succ j.succ * y j - a⁻¹ * ((G 0 i.succ * y i) * (G 0 j.succ * y j)) := by
            intro i j
            simp only [S, Matrix.of_apply]
            rw [hsym 0 i.succ]
            ring
          simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          change a⁻¹ * (t * t) = a⁻¹ * t ^ 2
          ring
        rw [Finset.sum_add_distrib, h1, h2, hS_expand]
        change (-a⁻¹ * t) * a * (-a⁻¹ * t) + -a⁻¹ * t ^ 2 + (-a⁻¹ * t ^ 2 + _) = _
        field_simp [ha_ne]
        ring
      rwa [heval] at hx
  · -- Part 2: Factor G = L * B where L is unit lower triangular and B has col 0 = (a, 0, ..., 0)!
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun p q => if p = q then 1 else if q = 0 then a⁻¹ * G p 0 else 0
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun p q => if p = 0 then G 0 q else if q = 0 then 0 else G p q - a⁻¹ * G p 0 * G 0 q
    have hLB : L * B = G := by
      ext p q
      rw [Matrix.mul_apply]
      by_cases hp0 : p = 0
      · subst hp0
        rw [Finset.sum_eq_single 0
          (fun k _ hk0 => by simp [L, Ne.symm hk0, hk0])
          (fun h0 => absurd (Finset.mem_univ 0) h0)]
        simp [L, B]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase p, L p k * B k q = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkp : k ≠ p := Finset.ne_of_mem_erase hk
          have hk0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [L, Ne.symm hkp, hk0]
        rw [hrest, add_zero]
        by_cases hq0 : q = 0
        · subst hq0
          simp only [L, B, Matrix.of_apply, hp0, ↓reduceIte, mul_zero, add_zero]
          change a⁻¹ * G p 0 * a = G p 0
          field_simp [ha_ne]
        · simp only [L, B, Matrix.of_apply, hp0, hq0, ↓reduceIte, one_mul]
          ring
    have hL_tri : L.IsLowerTriangular := by
      intro p q hpq
      have hne : p ≠ q := ne_of_lt hpq
      have hq0 : q ≠ 0 := by
        intro h; subst h; exact Nat.not_lt_zero p.val hpq
      simp [L, hne, hq0]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_tri]
      refine Finset.prod_eq_one fun p _ => ?_
      simp [L]
    have hB_det : B.det = a * S.det := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single 0
        (fun i _ hi0 => by simp [B, hi0])
        (fun h0 => absurd (Finset.mem_univ 0) h0)]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have hB00 : B 0 0 = a := by simp [B, a]
      have hBsub : B.submatrix Fin.succ Fin.succ = S := by
        ext i j
        simp [B, S, Fin.succ_ne_zero]
      rw [hB00, hBsub]
    rw [← hLB, Matrix.det_mul, hL_det, one_mul, hB_det]

/-- **Hadamard's PSD Determinant Inequality (1893)**:
Every real symmetric PSD matrix `G` satisfies `0 ≤ det G ≤ ∏ i, G i i`. -/
theorem hadamard_psd_det_nonneg_and_le :
    ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ), IsSymmPSD G →
      0 ≤ G.det ∧ G.det ≤ ∏ i : Fin n, G i i
  | 0, G, _ => by simp
  | n + 1, G, hG => by
    have h0_nn : 0 ≤ G 0 0 := hG.diag_nonneg 0
    by_cases h0 : G 0 0 = 0
    · have hrow0 : ∀ j : Fin (n + 1), G 0 j = 0 := hG.row_eq_zero_of_diag_eq_zero h0
      have hdet0 : G.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (n + 1)) hrow0
      have hprod0 : ∏ i : Fin (n + 1), G i i = 0 := by
        rw [Fin.prod_univ_succ, h0, zero_mul]
      rw [hdet0, hprod0]
      exact ⟨le_rfl, le_rfl⟩
    · have ha_pos : 0 < G 0 0 := lt_of_le_of_ne h0_nn (Ne.symm h0)
      have ⟨hS_psd, hdet_eq⟩ := schur_complement_psd_and_det hG ha_pos
      let a := G 0 0
      let S : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => G i.succ j.succ - a⁻¹ * G i.succ 0 * G 0 j.succ
      have ⟨hS_det_nn, hS_det_le⟩ := hadamard_psd_det_nonneg_and_le S hS_psd
      have hsym0 : ∀ i : Fin n, G 0 i.succ = G i.succ 0 := fun i => by
        have := congrFun (congrFun hG.1 i.succ) 0
        simpa [Matrix.transpose_apply] using this
      have hdiag_le : ∀ i : Fin n, S i i ≤ G i.succ i.succ := by
        intro i
        simp only [S, Matrix.of_apply, hsym0 i]
        have hsq_nn : 0 ≤ a⁻¹ * (G i.succ 0 * G i.succ 0) :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt ha_pos)) (mul_self_nonneg _)
        linarith
      have hprod_le : ∏ i : Fin n, S i i ≤ ∏ i : Fin n, G i.succ i.succ :=
        Finset.prod_le_prod (fun i _ => hS_psd.diag_nonneg i) (fun i _ => hdiag_le i)
      constructor
      · rw [hdet_eq]
        exact mul_nonneg (le_of_lt ha_pos) hS_det_nn
      · rw [hdet_eq, Fin.prod_univ_succ]
        exact mul_le_mul_of_nonneg_left (le_trans hS_det_le hprod_le) (le_of_lt ha_pos)

/-- **Exact Equality Characterization in Hadamard's PSD Determinant Inequality**:
For a symmetric PSD matrix `G` with strictly positive diagonal entries `G i i > 0`,
`det G = ∏ i, G i i` **if and only if** `G` is diagonal (`∀ i j, i ≠ j → G i j = 0`). -/
theorem hadamard_psd_det_eq_iff_diagonal :
    ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ), IsSymmPSD G → (∀ i : Fin n, 0 < G i i) →
      (G.det = ∏ i : Fin n, G i i ↔ ∀ i j : Fin n, i ≠ j → G i j = 0)
  | 0, _, _, _ => by
      constructor
      · intro _ i; exact Fin.elim0 i
      · intro _; simp
  | n + 1, G, hG, hpos => by
      constructor
      · intro hdet_eq
        have ha_pos : 0 < G 0 0 := hpos 0
        have ⟨hS_psd, hschur_det⟩ := schur_complement_psd_and_det hG ha_pos
        let a := G 0 0
        let S : Matrix (Fin n) (Fin n) ℝ :=
          Matrix.of fun i j => G i.succ j.succ - a⁻¹ * G i.succ 0 * G 0 j.succ
        have ⟨_, hS_le⟩ := hadamard_psd_det_nonneg_and_le S hS_psd
        have hsym : ∀ p q : Fin (n + 1), G q p = G p q := fun p q => by
          have := congrFun (congrFun hG.1 p) q
          simpa [Matrix.transpose_apply] using this
        have hdiag_le : ∀ i : Fin n, S i i ≤ G i.succ i.succ := by
          intro i
          simp only [S, Matrix.of_apply, hsym i.succ 0]
          have : 0 ≤ a⁻¹ * (G i.succ 0 * G i.succ 0) :=
            mul_nonneg (inv_nonneg.mpr (le_of_lt ha_pos)) (mul_self_nonneg _)
          linarith
        have hprod_le : ∏ i : Fin n, S i i ≤ ∏ i : Fin n, G i.succ i.succ :=
          Finset.prod_le_prod (fun i _ => hS_psd.diag_nonneg i) (fun i _ => hdiag_le i)
        have hS_det_eq_Gprod : S.det = ∏ i : Fin n, G i.succ i.succ := by
          rw [hschur_det, Fin.prod_univ_succ] at hdet_eq
          exact mul_left_cancel₀ (ne_of_gt ha_pos) hdet_eq
        have hprod_eq : ∏ i : Fin n, S i i = ∏ i : Fin n, G i.succ i.succ :=
          le_antisymm hprod_le (hS_det_eq_Gprod ▸ hS_le)
        -- Every i must have S i i = G i.succ i.succ, forcing G i.succ 0 = 0!
        have hb0 : ∀ i : Fin n, G i.succ 0 = 0 := by
          intro i
          have hSi_eq : S i i = G i.succ i.succ := by
            by_contra hne
            have hlt : S i i < G i.succ i.succ := lt_of_le_of_ne (hdiag_le i) hne
            have hrest_le : ∏ k ∈ Finset.univ.erase i, S k k ≤
                ∏ k ∈ Finset.univ.erase i, G k.succ k.succ :=
              Finset.prod_le_prod (fun k _ => hS_psd.diag_nonneg k) (fun k _ => hdiag_le k)
            have hrest_pos : 0 < ∏ k ∈ Finset.univ.erase i, G k.succ k.succ :=
              Finset.prod_pos fun k _ => hpos k.succ
            have hlt_prod : ∏ k : Fin n, S k k < ∏ k : Fin n, G k.succ k.succ := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              calc
                S i i * ∏ k ∈ Finset.univ.erase i, S k k
                  ≤ S i i * ∏ k ∈ Finset.univ.erase i, G k.succ k.succ :=
                    mul_le_mul_of_nonneg_left hrest_le (hS_psd.diag_nonneg i)
                _ < G i.succ i.succ * ∏ k ∈ Finset.univ.erase i, G k.succ k.succ :=
                    mul_lt_mul_of_pos_right hlt hrest_pos
            linarith
          simp only [S, Matrix.of_apply, hsym i.succ 0] at hSi_eq
          have hsq0 : a⁻¹ * (G i.succ 0) ^ 2 = 0 := by
            have : a⁻¹ * G i.succ 0 * G i.succ 0 = 0 := by linarith
            simpa [sq, mul_assoc] using this
          rcases mul_eq_zero.mp hsq0 with hainv | hsq
          · exact absurd hainv (inv_ne_zero (ne_of_gt ha_pos))
          · exact sq_eq_zero_iff.mp hsq
        -- Now S i j = G i.succ j.succ for all i, j!
        have hS_eq_sub : ∀ i j : Fin n, S i j = G i.succ j.succ := by
          intro i j
          simp [S, hb0 i]
        have hS_pos : ∀ i : Fin n, 0 < S i i := fun i => by rw [hS_eq_sub i i]; exact hpos i.succ
        have hS_det_eq : S.det = ∏ i : Fin n, S i i := by
          rw [hS_det_eq_Gprod, hprod_eq]
        have hS_diag := (hadamard_psd_det_eq_iff_diagonal S hS_psd hS_pos).mp hS_det_eq
        intro p q hpq
        revert hpq
        refine Fin.cases ?_ (fun i => ?_) p
        · refine Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) q
          rw [hsym j.succ 0]
          exact hb0 j
        · refine Fin.cases (fun _ => hb0 i) (fun j hij => ?_) q
          have hij' : i ≠ j := fun h => hij (congrArg Fin.succ h)
          rw [← hS_eq_sub i j]
          exact hS_diag i j hij'
      · intro hdiag
        have hEq : G = Matrix.diagonal (fun i => G i i) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.diagonal, hij, hdiag i j hij]
        conv_lhs => rw [hEq]
        rw [Matrix.det_diagonal]

/-! ## Section 2: Hadamard's Maximal Determinant Inequality (1893) & `±1` / `{0, 1}` Bounds -/

/-- **Hadamard's Maximal Determinant Inequality (Squared Form)**:
For every real `n × n` matrix `A`, `(det A)² ≤ ∏ i, ∑ j, (A i j)²`. -/
theorem hadamard_det_sq_le_prod_row_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.det) ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  have hgram := (hadamard_psd_det_nonneg_and_le (A * Aᵀ) (mul_transpose_isSymmPSD A)).2
  have hdet_sq : (A * Aᵀ).det = (A.det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hdet_sq] at hgram
  refine le_trans hgram (le_of_eq ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- **Hadamard's Maximal Determinant Inequality (Euclidean Row-Norm Form)**:
For every real `n × n` matrix `A`, `|det A| ≤ ∏ i, √(∑ j, (A i j)²)`. -/
theorem hadamard_abs_det_le_prod_row_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2) := by
  have hsq := hadamard_det_sq_le_prod_row_norm_sq A
  have hprod_sq : (∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2)) ^ 2 =
      ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hrhs_nn : 0 ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2) :=
    Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  rw [← hprod_sq] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrhs_nn] at hsqrt

/-- **Hadamard Equality iff Pairwise Orthogonal Rows**:
For any matrix `A` with nonzero rows (`∀ i, 0 < ∑ j, (A i j)²`),
`(det A)² = ∏ i, ∑ j, (A i j)²` **iff** all distinct rows of `A` are orthogonal. -/
theorem hadamard_det_eq_iff_orthogonal_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, (A i j) ^ 2) :
    (A.det) ^ 2 = ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ↔
      ∀ i j : Fin n, i ≠ j → ∑ k : Fin n, A i k * A j k = 0 := by
  have hdiag : ∀ i : Fin n, (A * Aᵀ) i i = ∑ j : Fin n, (A i j) ^ 2 := fun i => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hGpos : ∀ i : Fin n, 0 < (A * Aᵀ) i i := fun i => by rw [hdiag i]; exact hpos i
  have hdet_sq : (A * Aᵀ).det = (A.det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hiff := hadamard_psd_det_eq_iff_diagonal (A * Aᵀ) (mul_transpose_isSymmPSD A) hGpos
  rw [hdet_sq] at hiff
  simp_rw [hdiag, Matrix.mul_apply, Matrix.transpose_apply] at hiff
  exact hiff

/-- A real `n × n` matrix `H` is a **Hadamard matrix** if all entries lie in `{-1, 1}` and
`H * Hᵀ = n • I_n`. -/
def IsHadamardMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, H i j = 1 ∨ H i j = -1) ∧
    H * Hᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- **Hadamard `[-1, 1]` Maximal Determinant Bound**:
Every `n × n` real matrix `A` with `|A i j| ≤ 1` satisfies `(det A)² ≤ n^n`. -/
theorem hadamard_pmOne_det_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hbound : ∀ i j : Fin n, |A i j| ≤ 1) :
    (A.det) ^ 2 ≤ (n : ℝ) ^ n := by
  have h1 := hadamard_det_sq_le_prod_row_norm_sq A
  have hrow : ∀ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ (n : ℝ) := by
    intro i
    calc
      ∑ j : Fin n, (A i j) ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have habs := hbound i j
          have hsq : (A i j) ^ 2 = |A i j| ^ 2 := (sq_abs (A i j)).symm
          rw [hsq]
          nlinarith [abs_nonneg (A i j)]
      _ = (n : ℝ) := by simp
  have hprod : ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ ∏ _i : Fin n, (n : ℝ) :=
    Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun i _ => hrow i)
  calc
    (A.det) ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := h1
    _ ≤ ∏ _i : Fin n, (n : ℝ) := hprod
    _ = (n : ℝ) ^ n := by simp

/-- **Hadamard Maximal Determinant Attained iff Hadamard Matrix**:
For any `n × n` real matrix `A` with `|A i j| ≤ 1`,
`(det A)² = n^n` **if and only if** `A` is a Hadamard matrix! -/
theorem hadamard_pmOne_det_eq_iff_hadamard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hbound : ∀ i j : Fin n, |A i j| ≤ 1) :
    (A.det) ^ 2 = (n : ℝ) ^ n ↔ IsHadamardMatrix A := by
  by_cases hn0 : n = 0
  · subst hn0
    constructor
    · intro _; refine ⟨fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
    · intro _; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    constructor
    · intro hdet_eq
      have h1 := hadamard_det_sq_le_prod_row_norm_sq A
      have hsq_le : ∀ i j : Fin n, (A i j) ^ 2 ≤ 1 := fun i j => by
        have habs := hbound i j
        have hsq : (A i j) ^ 2 = |A i j| ^ 2 := (sq_abs (A i j)).symm
        rw [hsq]; nlinarith [abs_nonneg (A i j)]
      have hrow_le : ∀ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ (n : ℝ) := fun i =>
        calc ∑ j : Fin n, (A i j) ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hsq_le i j
          _ = (n : ℝ) := by simp
      have hprod_le : ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ (n : ℝ) ^ n := by
        calc ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ ∏ _i : Fin n, (n : ℝ) :=
              Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun i _ => hrow_le i)
          _ = (n : ℝ) ^ n := by simp
      have hprod_eq : ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 = (n : ℝ) ^ n :=
        le_antisymm hprod_le (hdet_eq ▸ h1)
      -- Each row norm squared must equal n!
      have hrow_eq : ∀ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 = (n : ℝ) := by
        intro i
        by_contra hne
        have hlt : ∑ j : Fin n, (A i j) ^ 2 < (n : ℝ) := lt_of_le_of_ne (hrow_le i) hne
        have hrest_le : ∏ k ∈ Finset.univ.erase i, ∑ j : Fin n, (A k j) ^ 2 ≤
            ∏ _k ∈ Finset.univ.erase i, (n : ℝ) :=
          Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun k _ => hrow_le k)
        have hrest_pos : 0 < ∏ _k ∈ Finset.univ.erase i, (n : ℝ) :=
          Finset.prod_pos fun _ _ => hn_pos
        have hlt_prod : ∏ k : Fin n, ∑ j : Fin n, (A k j) ^ 2 < ∏ _k : Fin n, (n : ℝ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          calc
            (∑ j : Fin n, (A i j) ^ 2) * ∏ k ∈ Finset.univ.erase i, ∑ j : Fin n, (A k j) ^ 2
              ≤ (∑ j : Fin n, (A i j) ^ 2) * ∏ _k ∈ Finset.univ.erase i, (n : ℝ) :=
                mul_le_mul_of_nonneg_left hrest_le (Finset.sum_nonneg fun j _ => sq_nonneg _)
            _ < (n : ℝ) * ∏ _k ∈ Finset.univ.erase i, (n : ℝ) :=
                mul_lt_mul_of_pos_right hlt hrest_pos
        have hprod_n : ∏ _k : Fin n, (n : ℝ) = (n : ℝ) ^ n := by simp
        linarith
      -- Each entry has (A i j)² = 1, hence A i j = 1 ∨ A i j = -1!
      have hpm : ∀ i j : Fin n, A i j = 1 ∨ A i j = -1 := by
        intro i j
        have hsq1 : (A i j) ^ 2 = 1 := by
          by_contra hne
          have hlt : (A i j) ^ 2 < 1 := lt_of_le_of_ne (hsq_le i j) hne
          have hrest : ∑ k ∈ Finset.univ.erase j, (A i k) ^ 2 ≤ ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => hsq_le i k
          have hsum_lt : ∑ k : Fin n, (A i k) ^ 2 < ∑ _k : Fin n, (1 : ℝ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            linarith
          have h1n : ∑ _k : Fin n, (1 : ℝ) = (n : ℝ) := by simp
          linarith [hrow_eq i]
        have hfact : (A i j - 1) * (A i j + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h | h
        · left; linarith
        · right; linarith
      -- Rows are pairwise orthogonal by hadamard_det_eq_iff_orthogonal_rows!
      have horth := (hadamard_det_eq_iff_orthogonal_rows A
        (fun i => by rw [hrow_eq i]; exact hn_pos)).mp (by rw [hdet_eq, hprod_eq])
      refine ⟨hpm, ?_⟩
      ext i j
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.transpose_apply, ↓reduceIte, smul_eq_mul, mul_one]
        simpa [sq] using hrow_eq i
      · simp only [Matrix.transpose_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero]
        exact horth i j hij
    · intro hH
      have hdet_sq : (A.det) ^ 2 = (A * Aᵀ).det := by
        rw [Matrix.det_mul, Matrix.det_transpose, sq]
      rw [hdet_sq, hH.2, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- **Hadamard `{0, 1}` Matrix Maximal Determinant Bound**:
For EVERY `n × n` matrix `B` with entries in `{0, 1}` (in fact `[0, 1]`),
`((2 : ℝ)^n * det B)² ≤ (n + 1)^{n + 1}`!
Proved via bordered `(n + 1) × (n + 1)` `±1` embedding and unit lower-triangular elimination. -/
theorem zero_one_matrix_det_sq_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j : Fin n, 0 ≤ B i j ∧ B i j ≤ 1) :
    ((2 : ℝ) ^ n * B.det) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun p q =>
      Fin.cases (1 : ℝ) (fun i => Fin.cases (-1 : ℝ) (fun j => 2 * B i j - 1) q) p
  have hH_bound : ∀ p q : Fin (n + 1), |H p q| ≤ 1 := by
    intro p q
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [H]
    · refine Fin.cases ?_ (fun j => ?_) q
      · simp [H]
      · simp only [H, Matrix.of_apply, Fin.cases_succ]
        have ⟨h0, h1⟩ := hB i j
        rw [abs_le]
        constructor <;> linarith
  -- Unit lower triangular elimination: U * H has col 0 = (1, 0, ..., 0) and bottom-right = 2 • B!
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun p q => if p = q then 1 else if q = 0 then 1 else 0
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun p q =>
      Fin.cases (1 : ℝ) (fun i => Fin.cases (0 : ℝ) (fun j => 2 * B i j) q) p
  have hUH : U * H = M := by
    ext p q
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun i => ?_) p
    · rw [Finset.sum_eq_single 0
        (fun k _ hk0 => by simp [U, Ne.symm hk0, hk0])
        (fun h0 => absurd (Finset.mem_univ 0) h0)]
      simp [U, H, M]
    · have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i.succ⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase i.succ, U i.succ k * H k q = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k ≠ i.succ := Finset.ne_of_mem_erase hk
        have hk0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [U, Ne.symm hki, hk0]
      rw [hrest, add_zero]
      refine Fin.cases ?_ (fun j => ?_) q
      · simp [U, H, M, hi0]
      · simp only [U, H, M, Matrix.of_apply, hi0, ↓reduceIte, Fin.cases_zero, Fin.cases_succ, one_mul]
        ring
  have hU_tri : U.IsLowerTriangular := by
    intro p q hpq
    have hne : p ≠ q := ne_of_lt hpq
    have hq0 : q ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero p.val hpq
    simp [U, hne, hq0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun p _ => by simp [U]
  have hM_det : M.det = (2 : ℝ) ^ n * B.det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 0
      (fun p _ hp0 => by
        refine Fin.cases (fun h => absurd rfl h) (fun i _ => ?_) p hp0
        simp [M])
      (fun h0 => absurd (Finset.mem_univ 0) h0)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have hM00 : M 0 0 = 1 := by simp [M]
    have hMsub : M.submatrix Fin.succ Fin.succ = (2 : ℝ) • B := by
      ext i j; simp [M]
    rw [hM00, one_mul, hMsub, Matrix.det_smul, Fintype.card_fin]
  have hH_det : H.det = (2 : ℝ) ^ n * B.det := by
    have := congrArg Matrix.det hUH
    rw [Matrix.det_mul, hU_det, one_mul, hM_det] at this
    exact this
  rw [← hH_det]
  exact hadamard_pmOne_det_sq_le H hH_bound

/-! ## Section 3: Hadamard Order Divisibility & Spectral Optimality -/

/-- **Hadamard's Order Divisibility Theorem (1893)**:
Every Hadamard matrix of order `n` has `n = 0 ∨ n = 1 ∨ n = 2 ∨ 4 ∣ n`. -/
theorem hadamard_order_divisible_by_four {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsHadamardMatrix H) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  by_cases hn3 : n < 3
  · omega
  · right; right; right
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    have h2 : 2 < n := by omega
    let i0 : Fin n := ⟨0, h0⟩
    let i1 : Fin n := ⟨1, h1⟩
    let i2 : Fin n := ⟨2, h2⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
    -- Normalize row 0 to +1 by defining r₁ j = H 0 j * H 1 j, r₂ j = H 0 j * H 2 j (both in {-1, 1})!
    let r₁ : Fin n → ℝ := fun j => H i0 j * H i1 j
    let r₂ : Fin n → ℝ := fun j => H i0 j * H i2 j
    have horth : ∀ a b : Fin n, a ≠ b → ∑ j : Fin n, H a j * H b j = 0 := by
      intro a b hab
      have := congrFun (congrFun hH.2 a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, hab] using this
    have hr1_sum : ∑ j : Fin n, r₁ j = 0 := horth i0 i1 h01
    have hr2_sum : ∑ j : Fin n, r₂ j = 0 := horth i0 i2 h02
    have hr12_sum : ∑ j : Fin n, r₁ j * r₂ j = 0 := by
      have hsq : ∀ j : Fin n, r₁ j * r₂ j = H i1 j * H i2 j := by
        intro j
        unfold r₁ r₂
        rcases hH.1 i0 j with h | h <;> rw [h] <;> ring
      simp_rw [hsq]
      exact horth i1 i2 h12
    -- Sum of (1 + r₁ j)(1 + r₂ j) equals n, while each summand is 4 * indicator(r₁ j = 1 ∧ r₂ j = 1)!
    let S : Finset (Fin n) := Finset.univ.filter fun j => r₁ j = 1 ∧ r₂ j = 1
    have hterm : ∀ j : Fin n, (1 + r₁ j) * (1 + r₂ j) = if j ∈ S then (4 : ℝ) else 0 := by
      intro j
      have hpm1 : r₁ j = 1 ∨ r₁ j = -1 := by
        unfold r₁
        rcases hH.1 i0 j with h | h <;> rcases hH.1 i1 j with h' | h' <;> simp [h, h']
      have hpm2 : r₂ j = 1 ∨ r₂ j = -1 := by
        unfold r₂
        rcases hH.1 i0 j with h | h <;> rcases hH.1 i2 j with h' | h' <;> simp [h, h']
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hpm1 with h1' | h1' <;> rcases hpm2 with h2' | h2' <;> simp [h1', h2'] <;> norm_num
    have hsum_eq : ∑ j : Fin n, (1 + r₁ j) * (1 + r₂ j) = (n : ℝ) := by
      have hexp : ∀ j : Fin n, (1 + r₁ j) * (1 + r₂ j) = 1 + r₁ j + r₂ j + r₁ j * r₂ j := by
        intro j; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [hr1_sum, hr2_sum, hr12_sum]
      simp
    have hsum_4S : ∑ j : Fin n, (1 + r₁ j) * (1 + r₂ j) = 4 * (S.card : ℝ) := by
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by
        ext j; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hnat : n = 4 * S.card := by
      have hR : (n : ℝ) = ((4 * S.card : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    exact ⟨S.card, hnat⟩

/-- **Transpose Duality of Hadamard Matrices**:
If `H` is a Hadamard matrix of order `n`, then `Hᵀ * H = n • I_n` and `Hᵀ` is also Hadamard! -/
theorem hadamard_transpose_isHadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsHadamardMatrix H) :
    IsHadamardMatrix Hᵀ := by
  refine ⟨fun i j => hH.1 j i, ?_⟩
  rw [Matrix.transpose_transpose]
  by_cases hn0 : n = 0
  · subst hn0; ext i; exact Fin.elim0 i
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hmul_one : ((n : ℝ)⁻¹ • H) * Hᵀ = 1 := by
      rw [Matrix.smul_mul, hH.2, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    have hdet_mul : (((n : ℝ)⁻¹ • H).det) * Hᵀ.det = 1 := by
      rw [← Matrix.det_mul, hmul_one, Matrix.det_one]
    have hdet_unit : IsUnit (((n : ℝ)⁻¹ • H).det) :=
      isUnit_iff_exists_inv.mpr ⟨Hᵀ.det, hdet_mul⟩
    have hinv_left : ((n : ℝ)⁻¹ • H)⁻¹ * ((n : ℝ)⁻¹ • H) = 1 :=
      Matrix.nonsing_inv_mul _ hdet_unit
    have hHT_eq_inv : Hᵀ = ((n : ℝ)⁻¹ • H)⁻¹ := by
      calc
        Hᵀ = 1 * Hᵀ := (Matrix.one_mul _).symm
        _ = (((n : ℝ)⁻¹ • H)⁻¹ * ((n : ℝ)⁻¹ • H)) * Hᵀ := by rw [hinv_left]
        _ = ((n : ℝ)⁻¹ • H)⁻¹ * (((n : ℝ)⁻¹ • H) * Hᵀ) := Matrix.mul_assoc _ _ _
        _ = ((n : ℝ)⁻¹ • H)⁻¹ * 1 := by rw [hmul_one]
        _ = ((n : ℝ)⁻¹ • H)⁻¹ := Matrix.mul_one _
    have hcomm : Hᵀ * ((n : ℝ)⁻¹ • H) = 1 := by rw [hHT_eq_inv, hinv_left]
    rw [Matrix.mul_smul] at hcomm
    calc
      Hᵀ * H = (n : ℝ) • ((n : ℝ)⁻¹ • (Hᵀ * H)) := by rw [smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
      _ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hcomm]

/-- **Hadamard Spectral Isometry (Flat Singular-Value Optimality)**:
Every Hadamard matrix `H` of order `n` acts as an exact `√n`-isometry on `ℝ^n`:
`∑ i, (∑ j, H i j * x j)² = n * ∑ j, (x j)²`. -/
theorem hadamard_spectral_isometry {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsHadamardMatrix H) (x : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, H i j * x j) ^ 2 = (n : ℝ) * ∑ j : Fin n, (x j) ^ 2 := by
  have hHT := (hadamard_transpose_isHadamard hH).2
  rw [Matrix.transpose_transpose] at hHT
  have hcol : ∀ j k : Fin n, ∑ i : Fin n, H i j * H i k = if j = k then (n : ℝ) else 0 := by
    intro j k
    have := congrFun (congrFun hHT j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using this
  have hexp : ∑ i : Fin n, (∑ j : Fin n, H i j * x j) ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, (x j * x k) * (∑ i : Fin n, H i j * H i k) := by
    have hsq : ∀ i : Fin n, (∑ j : Fin n, H i j * x j) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, (x j * x k) * (H i j * H i k) := by
      intro i
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hsq]
    trans ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (x j * x k) * (H i j * H i k)
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  simp_rw [hcol]
  have hinner : ∀ j : Fin n,
      ∑ k : Fin n, (x j * x k) * (if j = k then (n : ℝ) else 0) = (n : ℝ) * (x j) ^ 2 := by
    intro j
    rw [Finset.sum_eq_single j
      (fun k _ hkj => by simp [Ne.symm hkj])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte, sq]
    ring
  simp_rw [hinner, ← Finset.mul_sum]

/-! ## Section 4: Sylvester–Kronecker Closure & Paley Type-I Infinite Family -/

/-- **Kronecker Product Closure of Hadamard Matrices**:
If `H₁` (order `m`) and `H₂` (order `n`) are Hadamard matrices, then their Kronecker product
is a Hadamard matrix of order `m * n`. -/
theorem hadamard_kronecker_closure {m n : ℕ}
    {H₁ : Matrix (Fin m) (Fin m) ℝ} {H₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : IsHadamardMatrix H₁) (h2 : IsHadamardMatrix H₂) :
    ∃ H : Matrix (Fin (m * n)) (Fin (m * n)) ℝ, IsHadamardMatrix H := by
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let H : Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
    Matrix.of fun p q => H₁ (e.symm p).1 (e.symm q).1 * H₂ (e.symm p).2 (e.symm q).2
  refine ⟨H, ?_, ?_⟩
  · intro p q
    simp only [H, Matrix.of_apply]
    rcases h1.1 (e.symm p).1 (e.symm q).1 with ha | ha <;>
      rcases h2.1 (e.symm p).2 (e.symm q).2 with hb | hb <;> simp [ha, hb]
  · ext p q
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [H, Matrix.transpose_apply, Matrix.of_apply]
    -- Reindex k : Fin (m * n) by (a, b) : Fin m × Fin n via e!
    have hreindex :
        ∑ k : Fin (m * n),
          H₁ (e.symm p).1 (e.symm k).1 * H₂ (e.symm p).2 (e.symm k).2 *
            (H₁ (e.symm q).1 (e.symm k).1 * H₂ (e.symm q).2 (e.symm k).2) =
        (∑ a : Fin m, H₁ (e.symm p).1 a * H₁ (e.symm q).1 a) *
          (∑ b : Fin n, H₂ (e.symm p).2 b * H₂ (e.symm q).2 b) := by
      have hbij :
          ∑ k : Fin (m * n),
            H₁ (e.symm p).1 (e.symm k).1 * H₂ (e.symm p).2 (e.symm k).2 *
              (H₁ (e.symm q).1 (e.symm k).1 * H₂ (e.symm q).2 (e.symm k).2) =
          ∑ ab : Fin m × Fin n,
            (H₁ (e.symm p).1 ab.1 * H₁ (e.symm q).1 ab.1) *
              (H₂ (e.symm p).2 ab.2 * H₂ (e.symm q).2 ab.2) := by
        refine Finset.sum_bij (fun k _ => e.symm k) (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ h => e.symm.injective h)
          (fun ab _ => ⟨e ab, Finset.mem_univ _, e.symm_apply_apply ab⟩)
          (fun k _ => by ring)
      rw [hbij, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hreindex]
    have hH1 : ∑ a : Fin m, H₁ (e.symm p).1 a * H₁ (e.symm q).1 a =
        if (e.symm p).1 = (e.symm q).1 then (m : ℝ) else 0 := by
      have := congrFun (congrFun h1.2 (e.symm p).1) (e.symm q).1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have hH2 : ∑ b : Fin n, H₂ (e.symm p).2 b * H₂ (e.symm q).2 b =
        if (e.symm p).2 = (e.symm q).2 then (n : ℝ) else 0 := by
      have := congrFun (congrFun h2.2 (e.symm p).2) (e.symm q).2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using this
    rw [hH1, hH2]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, smul_eq_mul, mul_one, Nat.cast_mul]
    · rw [if_neg hpq, smul_zero]
      have hne_pair : e.symm p ≠ e.symm q := fun h => hpq (e.symm.injective h)
      by_cases h1eq : (e.symm p).1 = (e.symm q).1
      · have h2ne : (e.symm p).2 ≠ (e.symm q).2 := fun h2eq => hne_pair (Prod.ext h1eq h2eq)
        simp [h1eq, h2ne]
      · simp [h1eq]

/-- **Sylvester's Hadamard Family (1867)**:
For EVERY `k : ℕ`, there exists a Hadamard matrix of order `2^k`. -/
theorem sylvester_hadamard_exists (k : ℕ) :
    ∃ H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, IsHadamardMatrix H := by
  have hH1 : ∃ H : Matrix (Fin 1) (Fin 1) ℝ, IsHadamardMatrix H := by
    refine ⟨Matrix.of fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hH2 : ∃ H : Matrix (Fin 2) (Fin 2) ℝ, IsHadamardMatrix H := by
    let H2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1
    refine ⟨H2, fun i j => by fin_cases i <;> fin_cases j <;> simp [H2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  induction k with
  | zero => simpa using hH1
  | succ k ih =>
    rcases ih with ⟨Hk, hHk⟩
    rcases hH2 with ⟨H2, hH2⟩
    rw [pow_succ]
    exact hadamard_kronecker_closure hHk hH2

/-- **Paley Type-I Infinite Family of Hadamard Matrices (Paley 1933)**:
For EVERY prime `p` with `p % 4 = 3`, there exists a Hadamard matrix of order `p + 1`!
Constructed explicitly from the quadratic character `χ : ZMod p → ℝ` (`χ = quadraticChar (ZMod p)`):
`H_{0,0} = 1`, `H_{0,j+1} = 1`, `H_{i+1,0} = -1`, `H_{i+1,j+1} = 1` if `i = j` else `χ(i - j)`. -/
theorem paley_type1_hadamard_exists {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) :
    ∃ H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ, IsHadamardMatrix H := by
  have : Fact p.Prime := ⟨hp⟩
  -- Quadratic character χ : ZMod p → ℝ
  let χ : ZMod p → ℝ := fun a => ((quadraticChar (ZMod p) a : ℤ) : ℝ)
  have hχ_zero : χ 0 = 0 := by simp [χ]
  have hχ_one : χ 1 = 1 := by simp [χ]
  have hχ_mul : ∀ a b : ZMod p, χ (a * b) = χ a * χ b := fun a b => by
    simp only [χ, map_mul, Int.cast_mul]
  have hχ_pm : ∀ a : ZMod p, a ≠ 0 → χ a = 1 ∨ χ a = -1 := by
    intro a ha
    have hval := quadraticChar_dichotomy ha
    rcases hval with h | h
    · left; simp only [χ, h, Int.cast_one]
    · right; simp only [χ, h, Int.cast_neg, Int.cast_one]
  have hχ_neg1 : χ (-1) = -1 := by
    have hnot_sq : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      exact not_not.mpr hp3
    have hq : quadraticChar (ZMod p) (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnot_sq
    simp only [χ, hq, Int.cast_neg, Int.cast_one]
  have hχ_neg : ∀ a : ZMod p, χ (-a) = -χ a := by
    intro a
    rw [neg_eq_neg_one_mul, hχ_mul, hχ_neg1]
    ring
  -- Character sum ∑_{a : ZMod p} χ a = 0 (3-line proof via a ↦ -a)!
  have hχ_sum : ∑ a : ZMod p, χ a = 0 := by
    have hneg_sum : ∑ a : ZMod p, χ a = -(∑ a : ZMod p, χ a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ => -a) (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => neg_inj.mp h)
        (fun a _ => ⟨-a, Finset.mem_univ _, neg_neg a⟩)
        (fun a _ => by linarith [hχ_neg a])
    linarith
  -- Autocorrelation identity: for b ≠ 0, ∑_{a : ZMod p} χ a * χ (a + b) = -1!
  have hχ_corr : ∀ b : ZMod p, b ≠ 0 → ∑ a : ZMod p, χ a * χ (a + b) = -1 := by
    intro b hb
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hχ_zero, zero_mul, zero_add]
    have hstep : ∀ a ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        χ a * χ (a + b) = χ (1 + b * a⁻¹) := by
      intro a ha
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      have hsq1 : χ a * χ a = 1 := by
        rcases hχ_pm a ha0 with h | h <;> rw [h] <;> norm_num
      have hfact : a * (a + b) = (a * a) * (1 + b * a⁻¹) := by
        field_simp [ha0]
      rw [← hχ_mul, hfact, hχ_mul, hχ_mul, hsq1, one_mul]
    rw [Finset.sum_congr rfl hstep]
    have hbij : ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, χ (1 + b * a⁻¹) =
        ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 1, χ u := by
      refine Finset.sum_bij (fun a _ => 1 + b * a⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hba : b * a⁻¹ = 0 := by
          have := congrArg (· - (1 : ZMod p)) heq
          simpa using this
        rcases mul_eq_zero.mp hba with hb0 | hainv0
        · exact hb hb0
        · exact ha0 (inv_eq_zero.mp hainv0)
      · intro a₁ ha₁ a₂ ha₂ heq
        have ha1 : a₁ ≠ 0 := Finset.ne_of_mem_erase ha₁
        have ha2 : a₂ ≠ 0 := Finset.ne_of_mem_erase ha₂
        have h1 : b * a₁⁻¹ = b * a₂⁻¹ := by
          have := congrArg (· - (1 : ZMod p)) heq
          simpa using this
        have h2 : a₁⁻¹ = a₂⁻¹ := mul_left_cancel₀ hb h1
        exact inv_injective h2
      · intro u hu
        have hu1 : u ≠ 1 := Finset.ne_of_mem_erase hu
        have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
        refine ⟨b * (u - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hb (inv_ne_zero hu_sub), Finset.mem_univ _⟩, ?_⟩
        field_simp [hb, hu_sub]
        ring
    rw [hbij]
    have hfull := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) χ (Finset.mem_univ (1 : ZMod p))
    rw [hχ_sum, hχ_one] at hfull
    linarith
  -- Reindex Fin p ↔ ZMod p via ZMod.finEquiv:
  let toZ : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.of fun r c =>
      Fin.cases (1 : ℝ)
        (fun i => Fin.cases (-1 : ℝ)
          (fun j => if i = j then (1 : ℝ) else χ (toZ i - toZ j)) c) r
  refine ⟨H, ?_, ?_⟩
  · -- All entries are ±1
    intro r c
    refine Fin.cases ?_ (fun i => ?_) r
    · left; simp [H]
    · refine Fin.cases ?_ (fun j => ?_) c
      · right; simp [H]
      · simp only [H, Matrix.of_apply, Fin.cases_succ]
        by_cases hij : i = j
        · left; simp [hij]
        · rw [if_neg hij]
          exact hχ_pm (toZ i - toZ j) (sub_ne_zero.mpr (fun h => hij (toZ.injective h)))
  · -- Orthogonality H * Hᵀ = (p + 1) • I
    ext r c
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) r
    · refine Fin.cases ?_ (fun j => ?_) c
      · -- (0, 0): 1*1 + ∑_{k : Fin p} 1*1 = p + 1
        simp [H, add_comm]
      · -- (0, j+1): 1*(-1) + ∑_{k : Fin p} 1 * (if j = k then 1 else χ(j - k)) = -1 + 1 + 0 = 0
        have h0j : (0 : Fin (p + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [H, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          one_mul, h0j, ↓reduceIte, smul_zero]
        have hsum_row : ∑ k : Fin p, (if j = k then (1 : ℝ) else χ (toZ j - toZ k)) = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          have hrest : ∑ k ∈ (Finset.univ : Finset (Fin p)).erase j,
              (if j = k then (1 : ℝ) else χ (toZ j - toZ k)) = 0 := by
            have hsimp : ∑ k ∈ (Finset.univ : Finset (Fin p)).erase j,
                (if j = k then (1 : ℝ) else χ (toZ j - toZ k)) =
                ∑ k : Fin p, χ (toZ j - toZ k) := by
              rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin p))
                (fun k => χ (toZ j - toZ k)) (Finset.mem_univ j), sub_self, hχ_zero, zero_add]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hk))]
            rw [hsimp]
            have hbij : ∑ k : Fin p, χ (toZ j - toZ k) = ∑ a : ZMod p, χ a :=
              Finset.sum_bij (fun k _ => toZ j - toZ k) (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ h => toZ.injective (sub_right_inj.mp h))
                (fun a _ => ⟨toZ.symm (toZ j - a), Finset.mem_univ _, by simp⟩)
                (fun _ _ => rfl)
            rw [hbij, hχ_sum]
          linarith
        linarith
    · refine Fin.cases ?_ (fun j => ?_) c
      · -- (i+1, 0): (-1)*1 + ∑_{k : Fin p} (if i = k then 1 else χ(i - k)) * 1 = 0
        simp only [H, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_one, Fin.succ_ne_zero, ↓reduceIte, smul_zero]
        have hsum_row : ∑ k : Fin p, (if i = k then (1 : ℝ) else χ (toZ i - toZ k)) = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : ∑ k ∈ (Finset.univ : Finset (Fin p)).erase i,
              (if i = k then (1 : ℝ) else χ (toZ i - toZ k)) = 0 := by
            have hsimp : ∑ k ∈ (Finset.univ : Finset (Fin p)).erase i,
                (if i = k then (1 : ℝ) else χ (toZ i - toZ k)) =
                ∑ k : Fin p, χ (toZ i - toZ k) := by
              rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin p))
                (fun k => χ (toZ i - toZ k)) (Finset.mem_univ i), sub_self, hχ_zero, zero_add]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hk))]
            rw [hsimp]
            have hbij : ∑ k : Fin p, χ (toZ i - toZ k) = ∑ a : ZMod p, χ a :=
              Finset.sum_bij (fun k _ => toZ i - toZ k) (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ h => toZ.injective (sub_right_inj.mp h))
                (fun a _ => ⟨toZ.symm (toZ i - a), Finset.mem_univ _, by simp⟩)
                (fun _ _ => rfl)
            rw [hbij, hχ_sum]
          linarith
        linarith
      · -- (i+1, j+1): diagonal gives p + 1; off-diagonal cancels χ(j-i) + χ(i-j) = 0 and leaves 1 + (-1) = 0!
        simp only [H, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          Fin.succ_inj]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
          have hsq : ∀ k : Fin p,
              (if i = k then (1 : ℝ) else χ (toZ i - toZ k)) *
                (if i = k then (1 : ℝ) else χ (toZ i - toZ k)) = 1 := by
            intro k
            by_cases hik : i = k
            · simp [hik]
            · rw [if_neg hik]
              rcases hχ_pm (toZ i - toZ k) (sub_ne_zero.mpr (fun h => hik (toZ.injective h))) with h | h <;>
                rw [h] <;> norm_num
          simp_rw [hsq]
          simp [add_comm]
        · simp only [hij, ↓reduceIte, smul_zero]
          -- Split k = i, k = j, and k ∉ {i, j}:
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          have hterm_i : (if i = i then (1 : ℝ) else χ (toZ i - toZ i)) *
              (if j = i then (1 : ℝ) else χ (toZ j - toZ i)) = χ (toZ j - toZ i) := by
            simp [Ne.symm hij]
          have hterm_j : (if i = j then (1 : ℝ) else χ (toZ i - toZ j)) *
              (if j = j then (1 : ℝ) else χ (toZ j - toZ j)) = χ (toZ i - toZ j) := by
            simp [hij]
          have hcancel : χ (toZ j - toZ i) + χ (toZ i - toZ j) = 0 := by
            have hneg_arg : toZ i - toZ j = -(toZ j - toZ i) := by ring
            rw [hneg_arg, hχ_neg]
            ring
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              (if i = k then (1 : ℝ) else χ (toZ i - toZ k)) *
                (if j = k then (1 : ℝ) else χ (toZ j - toZ k)) = -1 := by
            have hstep : ∑ k ∈ (Finset.univ.erase i).erase j,
                (if i = k then (1 : ℝ) else χ (toZ i - toZ k)) *
                  (if j = k then (1 : ℝ) else χ (toZ j - toZ k)) =
                ∑ k : Fin p, χ (toZ i - toZ k) * χ (toZ j - toZ k) := by
              rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin p))
                (fun k => χ (toZ i - toZ k) * χ (toZ j - toZ k)) (Finset.mem_univ i),
                sub_self, hχ_zero, zero_mul, zero_add]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
                sub_self, hχ_zero, mul_zero, zero_add]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              rw [if_neg (Ne.symm hki), if_neg (Ne.symm hkj)]
            rw [hstep]
            -- Substitute a = toZ i - toZ k, so toZ j - toZ k = a + (toZ j - toZ i)!
            have hbij : ∑ k : Fin p, χ (toZ i - toZ k) * χ (toZ j - toZ k) =
                ∑ a : ZMod p, χ a * χ (a + (toZ j - toZ i)) := by
              refine Finset.sum_bij (fun k _ => toZ i - toZ k) (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ h => toZ.injective (sub_right_inj.mp h))
                (fun a _ => ⟨toZ.symm (toZ i - a), Finset.mem_univ _, by simp⟩)
                (fun k _ => by congr 2; ring)
            rw [hbij]
            exact hχ_corr (toZ j - toZ i) (sub_ne_zero.mpr (fun h => hij (toZ.injective h).symm))
          rw [hterm_i, hterm_j, hrest]
          linarith

#print axioms mul_transpose_isSymmPSD
#print axioms IsSymmPSD.diag_nonneg
#print axioms IsSymmPSD.cauchy_schwarz
#print axioms schur_complement_psd_and_det
#print axioms hadamard_psd_det_nonneg_and_le
#print axioms hadamard_psd_det_eq_iff_diagonal
#print axioms hadamard_det_sq_le_prod_row_norm_sq
#print axioms hadamard_abs_det_le_prod_row_norm
#print axioms hadamard_det_eq_iff_orthogonal_rows
#print axioms hadamard_pmOne_det_sq_le
#print axioms hadamard_pmOne_det_eq_iff_hadamard
#print axioms zero_one_matrix_det_sq_le
#print axioms hadamard_order_divisible_by_four
#print axioms hadamard_transpose_isHadamard
#print axioms hadamard_spectral_isometry
#print axioms hadamard_kronecker_closure
#print axioms sylvester_hadamard_exists
#print axioms paley_type1_hadamard_exists

end Wave12.HadamardDeterminantAndSpectralBounds
