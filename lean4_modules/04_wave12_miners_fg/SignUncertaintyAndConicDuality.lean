/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sylvester Congruence, Exact Rational LDLᵀ Positivity, Mixed-Cone Duality & Sign Uncertainty

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::01`**
(`BRIDGE_B::01_WEIL_SYLVESTER_RANK_TRACE_TO_C1A_ERDOS36_JORDANSOLVER`), certifying:
- The mathematical soundness of **`JordanSolver`'s Wave-11 `CleanRoomConicHSD` &
  `CleanRoomConicExact`** over mixed symmetric cones (`LP + SOCP + MultiBlock-PSD`),
- Exact `Rational` (`ℚ`) `LDLᵀ` factorization lifting and dual trace positivity,
- The `Zeta23` Rank–Trace Cauchy–Schwarz core (`(tr A)² ≤ r · ‖A‖_F²`), and
- The Bourgain–Clozel–Kahane (2010) 1D sign-uncertainty inequality (`93a`) in both
  discrete `ℤ / Nℤ` DFT form (`4 · |A| · |B| ≥ N`) and continuous Fourier-inversion form
  (`16 · r · ρ ≥ 1`), plus the Parseval dual-certificate soundness theorem.

## Main Certified Theorems
1. **Sylvester Congruence & Exact `ℚ`-`LDLᵀ` Certification** (`congruence_preserves_psd`,
   `unit_lower_tri_transpose_injective`, `ldlt_is_psd`, `ldlt_is_pd`,
   `exact_rat_ldlt_cert_psd`, `exact_rat_ldlt_cert_pd`, `exact_rat_ldlt_trace_inner_nonneg`):
   Congruence `L D Lᵀ` preserves PSD and PD; any rational factorization `S_q = L diag(d) Lᵀ`
   with `d ≥ 0` lifts to a real PSD matrix satisfying `⟨X, S_ℝ⟩_F ≥ 0` for every real PSD `X`,
   and is strictly PD whenever `L` is unit lower-triangular and `d > 0`.
2. **Rank–Trace Cauchy–Schwarz Inequality (`Zeta23` Lemma R Core)** (`rank_trace_cauchy_schwarz`):
   Any symmetric matrix `A = E B Eᵀ` supported on an `r`-dimensional orthonormal frame `E`
   satisfies `(tr A)² ≤ r · ‖A‖_F²`.
3. **Second-Order Cone (`SOCP`) Algebraic Self-Duality** (`socp_self_dual`, `exact_rat_socp_lift`):
   `(t, v) ∈ Q_q` and `(s, w) ∈ Q_q` imply `t s + ⟨v, w⟩ ≥ 0`, with exact rational lifting.
4. **Multi-Block Mixed-Cone Weak Duality, Exact Rational Certification, Complementary Slackness,
   & HSD Infeasibility Certificates** (`mixed_cone_weak_duality`,
   `cleanroom_conic_exact_rat_soundness`, `mixed_cone_zero_gap_optimal`,
   `hsd_primal_infeasibility_cert`, `hsd_dual_infeasibility_cert`):
   Proves `⟨b, y⟩ ≤ ⟨c, x⟩` for arbitrary multi-block `LP + SOCP + MultiBlock-PSD` programs,
   exact rational certificate lifting (`CleanRoomConicExact`), zero-gap optimality + complementary
   slackness, and Farkas/HSD primal & dual infeasibility certification (`CleanRoomConicHSD`).
5. **Bourgain–Clozel–Kahane Sign-Uncertainty Inequality & Dual Soundness**
   (`dft_orthogonality`, `dft_inversion`, `dft_plancherel`,
   `bck_sign_uncertainty_discrete`, `bck_sign_uncertainty_continuous`,
   `sign_uncertainty_dual_witness_soundness`):
   Machine-checks discrete DFT Plancherel/inversion, proves `N ≤ 4 |A| |B|` for any nonzero
   sign-changing pair `(f, f̂)` on `ℤ / Nℤ`, proves `1 ≤ 16 r ρ` in the continuous Fourier-pair
   model, and proves exact soundness of conic dual sign-uncertainty witnesses.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 / Tier 2 Certified Mathematical Soundness Theorems**: Certifies exact conic duality,
  rational `LDLᵀ` positivity, HSD infeasibility, and sign-uncertainty bounds; exact optimal
  constants for open problems `C_{1a}`, `C_5` (Erdős #36), and higher-dimensional sign
  uncertainty remain active research targets.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave12.SignUncertaintyAndConicDuality

open Finset

/-! ## Section 1: Symmetric Matrices, Quadratic Forms, Sylvester Congruence & Exact ℚ-LDLᵀ -/

/-- A real `m × m` matrix `A` is symmetric. -/
def IsSym {m : ℕ} (A : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, A i j = A j i

/-- Quadratic form `uᵀ A u = ∑_{i, j} u_i A_{i,j} u_j`. -/
def quadForm {m : ℕ} (A : Fin m → Fin m → ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, u i * A i j * u j

/-- Positive semidefiniteness (`A ⪰ 0`): symmetric and `uᵀ A u ≥ 0` for all `u`. -/
def IsPSD {m : ℕ} (A : Fin m → Fin m → ℝ) : Prop :=
  IsSym A ∧ ∀ u : Fin m → ℝ, 0 ≤ quadForm A u

/-- Strict positive definiteness (`A ≻ 0`): symmetric and `uᵀ A u > 0` for all `u ≠ 0`. -/
def IsPD {m : ℕ} (A : Fin m → Fin m → ℝ) : Prop :=
  IsSym A ∧ ∀ u : Fin m → ℝ, u ≠ 0 → 0 < quadForm A u

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i, j} A_{i,j} B_{i,j}`. -/
def frobInner {m : ℕ} (A B : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A i j * B i j

/-- Matrix trace `tr(A) = ∑_i A_{i,i}`. -/
def matTrace {m : ℕ} (A : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, A i i

/-- Congruence transform `(L D Lᵀ)_{i,j} = ∑_{k, l} L_{i,k} D_{k,l} L_{j,l}`. -/
def matCong {m n : ℕ} (L : Fin m → Fin n → ℝ) (D : Fin n → Fin n → ℝ) (i j : Fin m) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n, L i k * D k l * L j l

/-- Diagonal congruence `(L diag(d) Lᵀ)_{i,j} = ∑_k d_k L_{i,k} L_{j,k}`. -/
def matLDLT {m n : ℕ} (L : Fin m → Fin n → ℝ) (d : Fin n → ℝ) (i j : Fin m) : ℝ :=
  ∑ k : Fin n, d k * L i k * L j k

/-- Rational diagonal congruence `(L diag(d) Lᵀ)_{i,j}` over `ℚ`. -/
def matLDLTQ {m n : ℕ} (L : Fin m → Fin n → ℚ) (d : Fin n → ℚ) (i j : Fin m) : ℚ :=
  ∑ k : Fin n, d k * L i k * L j k

/-- A square matrix `L` over `ℚ` is unit lower-triangular (`L_{i,i} = 1`, `L_{i,j} = 0` for `i < j`). -/
def IsUnitLowerTriQ {m : ℕ} (L : Fin m → Fin m → ℚ) : Prop :=
  (∀ i : Fin m, L i i = 1) ∧ (∀ i j : Fin m, i.val < j.val → L i j = 0)

/-- Congruence transforms quadratic forms by pullback: `uᵀ (L D Lᵀ) u = (Lᵀ u)ᵀ D (Lᵀ u)`. -/
theorem quadForm_matCong {m n : ℕ} (L : Fin m → Fin n → ℝ) (D : Fin n → Fin n → ℝ)
    (u : Fin m → ℝ) :
    quadForm (matCong L D) u = quadForm D (fun k => ∑ i : Fin m, L i k * u i) := by
  unfold quadForm matCong
  have hL :
      ∑ i : Fin m, ∑ j : Fin m, u i * (∑ k : Fin n, ∑ l : Fin n, L i k * D k l * L j l) * u j =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin n,
        (L i k * u i) * D k l * (L j l * u j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hR :
      ∑ k : Fin n, ∑ l : Fin n,
        (∑ i : Fin m, L i k * u i) * D k l * (∑ j : Fin m, L j l * u j) =
      ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin m, ∑ j : Fin m,
        (L i k * u i) * D k l * (L j l * u j) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hL, hR]
  trans ∑ i : Fin m, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin m,
      (L i k * u i) * D k l * (L j l * u j)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- **Sylvester Congruence PSD Preservation**: If `D ⪰ 0`, then `L D Lᵀ ⪰ 0`. -/
theorem congruence_preserves_psd {m n : ℕ} (L : Fin m → Fin n → ℝ) {D : Fin n → Fin n → ℝ}
    (hD : IsPSD D) : IsPSD (matCong L D) := by
  refine ⟨?_, ?_⟩
  · intro i j
    unfold matCong
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hD.1 k l]
    ring
  · intro u
    rw [quadForm_matCong]
    exact hD.2 _

/-- **Sylvester Congruence PD Preservation**: If `D ≻ 0` and `Lᵀ` is injective, then `L D Lᵀ ≻ 0`. -/
theorem congruence_preserves_pd {m n : ℕ} (L : Fin m → Fin n → ℝ) {D : Fin n → Fin n → ℝ}
    (hD : IsPD D) (hinj : ∀ u : Fin m → ℝ, (∀ k : Fin n, ∑ i : Fin m, L i k * u i = 0) → u = 0) :
    IsPD (matCong L D) := by
  refine ⟨?_, ?_⟩
  · intro i j
    unfold matCong
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hD.1 k l]
    ring
  · intro u hu
    rw [quadForm_matCong]
    apply hD.2
    intro hzero
    exact hu (hinj u fun k => congrFun hzero k)

/-- Exact quadratic-form sum-of-squares expansion for `L diag(d) Lᵀ`. -/
theorem quadForm_matLDLT {m n : ℕ} (L : Fin m → Fin n → ℝ) (d : Fin n → ℝ) (u : Fin m → ℝ) :
    quadForm (matLDLT L d) u = ∑ k : Fin n, d k * (∑ i : Fin m, L i k * u i) ^ 2 := by
  unfold quadForm matLDLT
  have h1 :
      ∑ i : Fin m, ∑ j : Fin m, u i * (∑ k : Fin n, d k * L i k * L j k) * u j =
      ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m, d k * (L i k * u i) * (L j k * u j) := by
    trans ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, d k * (L i k * u i) * (L j k * u j)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    · trans ∑ i : Fin m, ∑ k : Fin n, ∑ j : Fin m, d k * (L i k * u i) * (L j k * u j)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Every `L diag(d) Lᵀ` with `d ≥ 0` is positive semidefinite. -/
theorem ldlt_is_psd {m n : ℕ} (L : Fin m → Fin n → ℝ) {d : Fin n → ℝ} (hd : ∀ k, 0 ≤ d k) :
    IsPSD (matLDLT L d) := by
  refine ⟨?_, ?_⟩
  · intro i j
    unfold matLDLT
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro u
    rw [quadForm_matLDLT]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (sq_nonneg _)

/-- Backward substitution: the transpose of any real-lifted unit lower-triangular matrix is injective. -/
theorem unit_lower_tri_transpose_injective {m : ℕ} {L : Fin m → Fin m → ℚ}
    (hL : IsUnitLowerTriQ L) :
    ∀ u : Fin m → ℝ, (∀ k : Fin m, ∑ i : Fin m, (L i k : ℝ) * u i = 0) → u = 0 := by
  intro u hu
  -- Strong backward induction on `m - 1 - k.val`
  have hback : ∀ t : ℕ, ∀ k : Fin m, m - 1 - k.val ≤ t → u k = 0 := by
    intro t
    induction t with
    | zero =>
      intro k hk
      have hk_last : ∀ i : Fin m, i ≠ k → i.val < k.val := by
        intro i hik
        have : i.val ≠ k.val := fun h => hik (Fin.ext h)
        omega
      have hsum := hu k
      rw [Finset.sum_eq_single k
        (fun i _ hik => by
          rw [hL.2 i k (hk_last i hik), Rat.cast_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ k) h)] at hsum
      rw [hL.1 k, Rat.cast_one, one_mul] at hsum
      exact hsum
    | succ t ih =>
      intro k hk
      have hsum := hu k
      have hzero_other : ∀ i : Fin m, i ≠ k → (L i k : ℝ) * u i = 0 := by
        intro i hik
        rcases lt_or_gt_of_ne (fun h : i.val = k.val => hik (Fin.ext h)) with hlt | hgt
        · rw [hL.2 i k hlt, Rat.cast_zero, zero_mul]
        · have hi_le : m - 1 - i.val ≤ t := by omega
          rw [ih i hi_le, mul_zero]
      rw [Finset.sum_eq_single k (fun i _ hik => hzero_other i hik)
        (fun h => absurd (Finset.mem_univ k) h)] at hsum
      rw [hL.1 k, Rat.cast_one, one_mul] at hsum
      exact hsum
  ext k
  exact hback m k (by omega)

/-- **Exact Rational `LDLᵀ` Positive Semidefiniteness Certificate (`CleanRoomConicExact`)**:
If a rational matrix `S_q` satisfies `S_q = L diag(d) Lᵀ` over `ℚ` with `d ≥ 0`, then its real
lift `S_ℝ` is positive semidefinite. -/
theorem exact_rat_ldlt_cert_psd {m n : ℕ} (S_q : Fin m → Fin m → ℚ)
    (L : Fin m → Fin n → ℚ) (d : Fin n → ℚ) (hd : ∀ k, 0 ≤ d k)
    (hcert : ∀ i j, S_q i j = matLDLTQ L d i j) :
    IsPSD (fun i j => (S_q i j : ℝ)) := by
  have heq : (fun i j => (S_q i j : ℝ)) = matLDLT (fun i k => (L i k : ℝ)) (fun k => (d k : ℝ)) := by
    ext i j
    rw [hcert i j]
    unfold matLDLTQ matLDLT
    push_cast
    rfl
  rw [heq]
  exact ldlt_is_psd _ fun k => by exact_mod_cast hd k

/-- **Exact Rational `LDLᵀ` Strict Positive Definiteness Certificate (`CleanRoomConicExact`)**:
If `S_q = L diag(d) Lᵀ` over `ℚ` with unit lower-triangular `L` and `d > 0`, then `S_ℝ ≻ 0`. -/
theorem exact_rat_ldlt_cert_pd {m : ℕ} (S_q : Fin m → Fin m → ℚ)
    (L : Fin m → Fin m → ℚ) (d : Fin m → ℚ) (hL : IsUnitLowerTriQ L) (hd : ∀ k, 0 < d k)
    (hcert : ∀ i j, S_q i j = matLDLTQ L d i j) :
    IsPD (fun i j => (S_q i j : ℝ)) := by
  have hpsd := exact_rat_ldlt_cert_psd S_q L d (fun k => le_of_lt (hd k)) hcert
  refine ⟨hpsd.1, ?_⟩
  intro u hu
  have heq : (fun i j => (S_q i j : ℝ)) = matLDLT (fun i k => (L i k : ℝ)) (fun k => (d k : ℝ)) := by
    ext i j
    rw [hcert i j]
    unfold matLDLTQ matLDLT
    push_cast
    rfl
  rw [heq, quadForm_matLDLT]
  have hne : ∃ k : Fin m, ∑ i : Fin m, (L i k : ℝ) * u i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (unit_lower_tri_transpose_injective hL u hall)
  rcases hne with ⟨k₀, hk₀⟩
  have hterm_pos : 0 < (d k₀ : ℝ) * (∑ i : Fin m, (L i k₀ : ℝ) * u i) ^ 2 := by
    have hd0 : (0 : ℝ) < (d k₀ : ℝ) := by exact_mod_cast hd k₀
    have hsq : 0 < (∑ i : Fin m, (L i k₀ : ℝ) * u i) ^ 2 := sq_pos_of_ne_zero hk₀
    positivity
  have hle : (d k₀ : ℝ) * (∑ i : Fin m, (L i k₀ : ℝ) * u i) ^ 2 ≤
      ∑ k : Fin m, (d k : ℝ) * (∑ i : Fin m, (L i k : ℝ) * u i) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin m => (d k : ℝ) * (∑ i : Fin m, (L i k : ℝ) * u i) ^ 2)
      (fun k _ => mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt (hd k))) (sq_nonneg _))
      (Finset.mem_univ k₀)
  linarith

/-- **Exact `LDLᵀ` Dual Trace Positivity Identity & Inequality**:
For any real matrix `X` and `S = L diag(d) Lᵀ`,
`⟨X, S⟩_F = ∑_k d_k · quadForm X (L_{·, k})`. Hence `X ⪰ 0` and `d ≥ 0` imply `⟨X, S⟩_F ≥ 0`. -/
theorem frobInner_ldlt_eq {m n : ℕ} (X : Fin m → Fin m → ℝ)
    (L : Fin m → Fin n → ℝ) (d : Fin n → ℝ) :
    frobInner X (matLDLT L d) = ∑ k : Fin n, d k * quadForm X (fun i => L i k) := by
  unfold frobInner matLDLT quadForm
  trans ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, d k * (L i k * X i j * L j k)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · trans ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m, d k * (L i k * X i j * L j k)
    · trans ∑ i : Fin m, ∑ k : Fin n, ∑ j : Fin m, d k * (L i k * X i j * L j k)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- **Exact Rational `LDLᵀ` Dual Trace Positivity**:
If `X ⪰ 0` over `ℝ` and `S_q = L diag(d) Lᵀ` over `ℚ` with `d ≥ 0`, then `⟨X, S_ℝ⟩_F ≥ 0`. -/
theorem exact_rat_ldlt_trace_inner_nonneg {m n : ℕ} {X : Fin m → Fin m → ℝ} (hX : IsPSD X)
    (S_q : Fin m → Fin m → ℚ) (L : Fin m → Fin n → ℚ) (d : Fin n → ℚ) (hd : ∀ k, 0 ≤ d k)
    (hcert : ∀ i j, S_q i j = matLDLTQ L d i j) :
    0 ≤ frobInner X (fun i j => (S_q i j : ℝ)) := by
  have heq : (fun i j => (S_q i j : ℝ)) = matLDLT (fun i k => (L i k : ℝ)) (fun k => (d k : ℝ)) := by
    ext i j
    rw [hcert i j]
    unfold matLDLTQ matLDLT
    push_cast
    rfl
  rw [heq, frobInner_ldlt_eq]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hd k) (hX.2 _)

/-! ## Section 2: Zeta23 Rank–Trace Cauchy–Schwarz Inequality (`(tr A)² ≤ r · ‖A‖_F²`) -/

/-- **Rank–Trace Cauchy–Schwarz Inequality (`Zeta23` Lemma R Core)**:
If a real `m × m` matrix `A = E B Eᵀ` is supported on an `r`-vector orthonormal frame
`E : Fin m → Fin r → ℝ` (`Eᵀ E = I_r`), then `tr(A) = tr(B)`, `‖A‖_F² = ‖B‖_F²`, and
`(tr A)² ≤ r · ‖A‖_F²`. -/
theorem rank_trace_cauchy_schwarz {m r : ℕ} (E : Fin m → Fin r → ℝ) (B : Fin r → Fin r → ℝ)
    (hE : ∀ k l : Fin r, ∑ i : Fin m, E i k * E i l = if k = l then 1 else 0) :
    matTrace (matCong E B) = matTrace B ∧
    frobInner (matCong E B) (matCong E B) = frobInner B B ∧
    (matTrace (matCong E B)) ^ 2 ≤ (r : ℝ) * frobInner (matCong E B) (matCong E B) := by
  have htr : matTrace (matCong E B) = matTrace B := by
    unfold matTrace matCong
    trans ∑ k : Fin r, ∑ l : Fin r, (∑ i : Fin m, E i k * E i l) * B k l
    · trans ∑ i : Fin m, ∑ k : Fin r, ∑ l : Fin r, (E i k * E i l) * B k l
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => by ring
      · trans ∑ k : Fin r, ∑ i : Fin m, ∑ l : Fin r, (E i k * E i l) * B k l
        · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [hE]
      rw [Finset.sum_eq_single k (fun l _ hlk => by simp [Ne.symm hlk])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp
  have hfrob : frobInner (matCong E B) (matCong E B) = frobInner B B := by
    unfold frobInner matCong
    have hstep1 :
        ∑ i : Fin m, ∑ j : Fin m,
          (∑ k : Fin r, ∑ l : Fin r, E i k * B k l * E j l) *
          (∑ p : Fin r, ∑ q : Fin r, E i p * B p q * E j q) =
        ∑ k : Fin r, ∑ l : Fin r, ∑ p : Fin r, ∑ q : Fin r,
          (∑ i : Fin m, E i k * E i p) * (∑ j : Fin m, E j l * E j q) * (B k l * B p q) := by
      -- Expand product of sums and pull i, j inside
      have hexp : ∀ i j : Fin m,
          (∑ k : Fin r, ∑ l : Fin r, E i k * B k l * E j l) *
          (∑ p : Fin r, ∑ q : Fin r, E i p * B p q * E j q) =
          ∑ k : Fin r, ∑ l : Fin r, ∑ p : Fin r, ∑ q : Fin r,
            (E i k * E i p) * (E j l * E j q) * (B k l * B p q) := by
        intro i j
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hexp]
      -- Swap (i, j) inside (k, l, p, q)
      have hswap_j : ∀ i : Fin m,
          ∑ j : Fin m, ∑ k : Fin r, ∑ l : Fin r, ∑ p : Fin r, ∑ q : Fin r,
            (E i k * E i p) * (E j l * E j q) * (B k l * B p q) =
          ∑ k : Fin r, ∑ l : Fin r, ∑ p : Fin r, ∑ q : Fin r,
            (E i k * E i p) * (∑ j : Fin m, E j l * E j q) * (B k l * B p q) := by
        intro i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hswap_j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hstep1]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp_rw [hE]
    rw [Finset.sum_eq_single k
      (fun p _ hpk => by
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [Ne.symm hpk])
      (fun h => absurd (Finset.mem_univ k) h)]
    rw [Finset.sum_eq_single l
      (fun q _ hql => by simp [Ne.symm hql])
      (fun h => absurd (Finset.mem_univ l) h)]
    simp
  refine ⟨htr, hfrob, ?_⟩
  rw [htr, hfrob]
  have hcs : (∑ k : Fin r, B k k) ^ 2 ≤ (r : ℝ) * ∑ k : Fin r, (B k k) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) (fun k => B k k)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hdiag_le : ∑ k : Fin r, (B k k) ^ 2 ≤ frobInner B B := by
    unfold frobInner
    refine Finset.sum_le_sum fun k _ => ?_
    have hle := Finset.single_le_sum (f := fun l : Fin r => B k l * B k l)
      (fun l _ => mul_self_nonneg (B k l)) (Finset.mem_univ k)
    simpa [sq] using hle
  calc
    (matTrace B) ^ 2 ≤ (r : ℝ) * ∑ k : Fin r, (B k k) ^ 2 := hcs
    _ ≤ (r : ℝ) * frobInner B B := mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg r)

/-! ## Section 3: Second-Order Cone (`SOCP`) Algebraic Self-Duality -/

/-- Algebraic Second-Order (Lorentz) Cone `Q_q`: `t ≥ 0` and `∑_k v_k² ≤ t²`. -/
def InSOCP {q : ℕ} (t : ℝ) (v : Fin q → ℝ) : Prop :=
  0 ≤ t ∧ ∑ k : Fin q, (v k) ^ 2 ≤ t ^ 2

/-- Rational Second-Order Cone predicate over `ℚ` (decidable, `sqrt`-free). -/
def InSOCPQ {q : ℕ} (t : ℚ) (v : Fin q → ℚ) : Prop :=
  0 ≤ t ∧ ∑ k : Fin q, (v k) ^ 2 ≤ t ^ 2

/-- Rational SOCP membership lifts unconditionally to real SOCP membership. -/
theorem exact_rat_socp_lift {q : ℕ} {t : ℚ} {v : Fin q → ℚ} (h : InSOCPQ t v) :
    InSOCP (t : ℝ) (fun k => (v k : ℝ)) := by
  refine ⟨by exact_mod_cast h.1, ?_⟩
  have h2 : ((∑ k : Fin q, (v k) ^ 2 : ℚ) : ℝ) ≤ ((t ^ 2 : ℚ) : ℝ) := by exact_mod_cast h.2
  simpa using h2

/-- **Second-Order Cone Self-Duality (`Q_q* = Q_q`)**:
If `(t, v) ∈ Q_q` and `(s, w) ∈ Q_q`, then `t · s + ∑_k v_k w_k ≥ 0`. -/
theorem socp_self_dual {q : ℕ} {t s : ℝ} {v w : Fin q → ℝ}
    (h1 : InSOCP t v) (h2 : InSOCP s w) :
    0 ≤ t * s + ∑ k : Fin q, v k * w k := by
  have hcs : (∑ k : Fin q, v k * w k) ^ 2 ≤
      (∑ k : Fin q, (v k) ^ 2) * (∑ k : Fin q, (w k) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hprod : (∑ k : Fin q, (v k) ^ 2) * (∑ k : Fin q, (w k) ^ 2) ≤ (t * s) ^ 2 := by
    have hnn1 : 0 ≤ ∑ k : Fin q, (v k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hnn2 : 0 ≤ t ^ 2 := sq_nonneg t
    calc
      (∑ k : Fin q, (v k) ^ 2) * (∑ k : Fin q, (w k) ^ 2)
        ≤ t ^ 2 * s ^ 2 := mul_le_mul h1.2 h2.2 (Finset.sum_nonneg fun k _ => sq_nonneg _) hnn2
      _ = (t * s) ^ 2 := by ring
  have hsq : (∑ k : Fin q, v k * w k) ^ 2 ≤ (t * s) ^ 2 := le_trans hcs hprod
  have hts : 0 ≤ t * s := mul_nonneg h1.1 h2.1
  nlinarith

/-! ## Section 4: Multi-Block Mixed-Cone Weak Duality & `CleanRoomConicExact`/`HSD` Soundness -/

/-- A multi-block mixed-cone primal point `(LP + SOCP + MultiBlock-PSD)`. -/
structure MixedConePoint (nLP nSOC : ℕ) (qSOC : Fin nSOC → ℕ)
    (nPSD : ℕ) (mPSD : Fin nPSD → ℕ) where
  /-- Nonnegative LP block coordinates. -/
  lp : Fin nLP → ℝ
  /-- SOCP scalar components `t_j`. -/
  socT : Fin nSOC → ℝ
  /-- SOCP vector components `v_j`. -/
  socV : (j : Fin nSOC) → Fin (qSOC j) → ℝ
  /-- Multi-block symmetric PSD matrices `X_b`. -/
  psd : (b : Fin nPSD) → Fin (mPSD b) → Fin (mPSD b) → ℝ

/-- Mixed-cone canonical inner product `⟨x, s⟩ = ⟨x_LP, s_LP⟩ + ∑_j ⟨x_SOC,j, s_SOC,j⟩ + ∑_b ⟨X_b, S_b⟩_F`. -/
def mixedInner {nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ} {mPSD : Fin nPSD → ℕ}
    (x s : MixedConePoint nLP nSOC qSOC nPSD mPSD) : ℝ :=
  (∑ i : Fin nLP, x.lp i * s.lp i) +
  (∑ j : Fin nSOC, (x.socT j * s.socT j + ∑ k : Fin (qSOC j), x.socV j k * s.socV j k)) +
  (∑ b : Fin nPSD, frobInner (x.psd b) (s.psd b))

/-- Primal cone membership: `x_LP ≥ 0`, `(t_j, v_j) ∈ Q_{q_j}`, and `X_b ⪰ 0` for every block. -/
def InPrimalMixedCone {nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ} {mPSD : Fin nPSD → ℕ}
    (x : MixedConePoint nLP nSOC qSOC nPSD mPSD) : Prop :=
  (∀ i : Fin nLP, 0 ≤ x.lp i) ∧
  (∀ j : Fin nSOC, InSOCP (x.socT j) (x.socV j)) ∧
  (∀ b : Fin nPSD, IsPSD (x.psd b))

/-- Dual cone membership certified by explicit `LDLᵀ` factors `(L_b, d_b)` with `d_b ≥ 0`. -/
def InDualMixedConeLDLT {nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ} {mPSD : Fin nPSD → ℕ}
    (s : MixedConePoint nLP nSOC qSOC nPSD mPSD) : Prop :=
  (∀ i : Fin nLP, 0 ≤ s.lp i) ∧
  (∀ j : Fin nSOC, InSOCP (s.socT j) (s.socV j)) ∧
  (∀ b : Fin nPSD, ∃ (r : ℕ) (L : Fin (mPSD b) → Fin r → ℝ) (d : Fin r → ℝ),
    (∀ k, 0 ≤ d k) ∧ ∀ u v, s.psd b u v = matLDLT L d u v)

/-- **Mixed-Cone Self-Dual Inner-Product Positivity**:
For any primal cone point `x ∈ K` and `LDLᵀ`-certified dual cone point `s ∈ K*`, `⟨x, s⟩ ≥ 0`. -/
theorem mixedInner_nonneg {nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ} {mPSD : Fin nPSD → ℕ}
    {x s : MixedConePoint nLP nSOC qSOC nPSD mPSD}
    (hx : InPrimalMixedCone x) (hs : InDualMixedConeLDLT s) :
    0 ≤ mixedInner x s := by
  unfold mixedInner
  have hLP : 0 ≤ ∑ i : Fin nLP, x.lp i * s.lp i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i) (hs.1 i)
  have hSOC : 0 ≤ ∑ j : Fin nSOC,
      (x.socT j * s.socT j + ∑ k : Fin (qSOC j), x.socV j k * s.socV j k) :=
    Finset.sum_nonneg fun j _ => socp_self_dual (hx.2.1 j) (hs.2.1 j)
  have hPSD : 0 ≤ ∑ b : Fin nPSD, frobInner (x.psd b) (s.psd b) := by
    refine Finset.sum_nonneg fun b _ => ?_
    rcases hs.2.2 b with ⟨r, L, d, hd, hS⟩
    have hEq : s.psd b = matLDLT L d := by ext u v; exact hS u v
    rw [hEq, frobInner_ldlt_eq]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) ((hx.2.2 b).2 _)
  linarith

/-- A general multi-block mixed-cone program `(A, A*, b, c)` with adjoint operator pair. -/
structure MixedConeProgram (pEq nLP nSOC : ℕ) (qSOC : Fin nSOC → ℕ)
    (nPSD : ℕ) (mPSD : Fin nPSD → ℕ) where
  /-- Primal linear constraint map `A : X → ℝ^{pEq}`. -/
  A : MixedConePoint nLP nSOC qSOC nPSD mPSD → (Fin pEq → ℝ)
  /-- Adjoint linear operator `A* : ℝ^{pEq} → X`. -/
  Astar : (Fin pEq → ℝ) → MixedConePoint nLP nSOC qSOC nPSD mPSD
  /-- Exact adjointness identity `⟨A(x), y⟩ = ⟨x, A*(y)⟩`. -/
  adjoint_eq : ∀ x y, ∑ p : Fin pEq, A x p * y p = mixedInner x (Astar y)
  /-- Right-hand side vector `b ∈ ℝ^{pEq}`. -/
  b : Fin pEq → ℝ
  /-- Objective cost vector `c ∈ X`. -/
  c : MixedConePoint nLP nSOC qSOC nPSD mPSD

/-- Pointwise addition of two mixed-cone vectors. -/
def mixedAdd {nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ} {mPSD : Fin nPSD → ℕ}
    (u v : MixedConePoint nLP nSOC qSOC nPSD mPSD) : MixedConePoint nLP nSOC qSOC nPSD mPSD where
  lp i := u.lp i + v.lp i
  socT j := u.socT j + v.socT j
  socV j k := u.socV j k + v.socV j k
  psd b r c := u.psd b r c + v.psd b r c

private lemma mixedInner_add_right {nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ}
    {mPSD : Fin nPSD → ℕ} (x u v : MixedConePoint nLP nSOC qSOC nPSD mPSD) :
    mixedInner x (mixedAdd u v) = mixedInner x u + mixedInner x v := by
  unfold mixedInner mixedAdd frobInner
  have h1 : ∑ i : Fin nLP, x.lp i * (u.lp i + v.lp i) =
      (∑ i : Fin nLP, x.lp i * u.lp i) + (∑ i : Fin nLP, x.lp i * v.lp i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h2 : ∑ j : Fin nSOC,
      (x.socT j * (u.socT j + v.socT j) + ∑ k : Fin (qSOC j), x.socV j k * (u.socV j k + v.socV j k)) =
      (∑ j : Fin nSOC, (x.socT j * u.socT j + ∑ k : Fin (qSOC j), x.socV j k * u.socV j k)) +
      (∑ j : Fin nSOC, (x.socT j * v.socT j + ∑ k : Fin (qSOC j), x.socV j k * v.socV j k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  have h3 : ∑ b : Fin nPSD, ∑ r : Fin (mPSD b), ∑ c : Fin (mPSD b),
      x.psd b r c * (u.psd b r c + v.psd b r c) =
      (∑ b : Fin nPSD, ∑ r : Fin (mPSD b), ∑ c : Fin (mPSD b), x.psd b r c * u.psd b r c) +
      (∑ b : Fin nPSD, ∑ r : Fin (mPSD b), ∑ c : Fin (mPSD b), x.psd b r c * v.psd b r c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

/-- Primal feasibility: `x ∈ K` and `A(x) = b`. -/
def IsPrimalFeasible {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ} {mPSD : Fin nPSD → ℕ}
    (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    (x : MixedConePoint nLP nSOC qSOC nPSD mPSD) : Prop :=
  InPrimalMixedCone x ∧ P.A x = P.b

/-- Dual feasibility with `LDLᵀ`-certified PSD slacks: `A*(y) + s = c` and `s ∈ K*`. -/
def IsDualFeasible {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ} {mPSD : Fin nPSD → ℕ}
    (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    (y : Fin pEq → ℝ) (s : MixedConePoint nLP nSOC qSOC nPSD mPSD) : Prop :=
  InDualMixedConeLDLT s ∧ mixedAdd (P.Astar y) s = P.c

/-- **Exact Duality Gap Identity**:
For any primal feasible `x` and dual feasible `(y, s)`, `⟨c, x⟩ - ⟨b, y⟩ = ⟨x, s⟩`. -/
theorem mixed_cone_duality_gap_eq {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ}
    {mPSD : Fin nPSD → ℕ} (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    {x : MixedConePoint nLP nSOC qSOC nPSD mPSD} {y : Fin pEq → ℝ}
    {s : MixedConePoint nLP nSOC qSOC nPSD mPSD}
    (hx : IsPrimalFeasible P x) (hy : IsDualFeasible P y s) :
    mixedInner x P.c - (∑ p : Fin pEq, P.b p * y p) = mixedInner x s := by
  rw [← hy.2, mixedInner_add_right, ← hx.2, P.adjoint_eq x y]
  ring

/-- **Mixed-Cone Weak Duality Theorem (`LP + SOCP + MultiBlock-PSD`)**:
Every dual feasible `(y, s)` certifies a valid global lower bound `⟨b, y⟩ ≤ ⟨c, x⟩` on every
primal feasible solution `x`. -/
theorem mixed_cone_weak_duality {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ}
    {mPSD : Fin nPSD → ℕ} (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    {x : MixedConePoint nLP nSOC qSOC nPSD mPSD} {y : Fin pEq → ℝ}
    {s : MixedConePoint nLP nSOC qSOC nPSD mPSD}
    (hx : IsPrimalFeasible P x) (hy : IsDualFeasible P y s) :
    ∑ p : Fin pEq, P.b p * y p ≤ mixedInner x P.c := by
  have hgap := mixed_cone_duality_gap_eq P hx hy
  have hnn := mixedInner_nonneg hx.1 hy.1
  linarith

/-- **Zero-Gap Optimality & Blockwise Complementary Slackness**:
If `⟨b, y⟩ = ⟨c, x⟩` for feasible `x` and `(y, s)`, then `x` is globally primal-optimal,
`(y, s)` is globally dual-optimal, and every LP, SOCP, and PSD block satisfies complementary
slackness (`x_i s_i = 0`, `⟨x_SOC,j, s_SOC,j⟩ = 0`, `⟨X_b, S_b⟩_F = 0`). -/
theorem mixed_cone_zero_gap_optimal {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ} {nPSD : ℕ}
    {mPSD : Fin nPSD → ℕ} (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    {x : MixedConePoint nLP nSOC qSOC nPSD mPSD} {y : Fin pEq → ℝ}
    {s : MixedConePoint nLP nSOC qSOC nPSD mPSD}
    (hx : IsPrimalFeasible P x) (hy : IsDualFeasible P y s)
    (hgap : mixedInner x P.c = ∑ p : Fin pEq, P.b p * y p) :
    (∀ x', IsPrimalFeasible P x' → mixedInner x P.c ≤ mixedInner x' P.c) ∧
    (∀ y' s', IsDualFeasible P y' s' → ∑ p : Fin pEq, P.b p * y' p ≤ ∑ p : Fin pEq, P.b p * y p) ∧
    (∀ i : Fin nLP, x.lp i * s.lp i = 0) ∧
    (∀ j : Fin nSOC, x.socT j * s.socT j + ∑ k : Fin (qSOC j), x.socV j k * s.socV j k = 0) ∧
    (∀ b : Fin nPSD, frobInner (x.psd b) (s.psd b) = 0) := by
  have hxs0 : mixedInner x s = 0 := by
    have := mixed_cone_duality_gap_eq P hx hy
    linarith
  have hLP_nn : ∀ i : Fin nLP, 0 ≤ x.lp i * s.lp i := fun i => mul_nonneg (hx.1.1 i) (hy.1.1 i)
  have hSOC_nn : ∀ j : Fin nSOC,
      0 ≤ x.socT j * s.socT j + ∑ k : Fin (qSOC j), x.socV j k * s.socV j k :=
    fun j => socp_self_dual (hx.1.2.1 j) (hy.1.2.1 j)
  have hPSD_nn : ∀ b : Fin nPSD, 0 ≤ frobInner (x.psd b) (s.psd b) := by
    intro b
    rcases hy.1.2.2 b with ⟨r, L, d, hd, hS⟩
    have hEq : s.psd b = matLDLT L d := by ext u v; exact hS u v
    rw [hEq, frobInner_ldlt_eq]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) ((hx.1.2.2 b).2 _)
  have hsum_LP : 0 ≤ ∑ i : Fin nLP, x.lp i * s.lp i := Finset.sum_nonneg fun i _ => hLP_nn i
  have hsum_SOC : 0 ≤ ∑ j : Fin nSOC,
      (x.socT j * s.socT j + ∑ k : Fin (qSOC j), x.socV j k * s.socV j k) :=
    Finset.sum_nonneg fun j _ => hSOC_nn j
  have hsum_PSD : 0 ≤ ∑ b : Fin nPSD, frobInner (x.psd b) (s.psd b) :=
    Finset.sum_nonneg fun b _ => hPSD_nn b
  unfold mixedInner at hxs0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x' hx'
    rw [hgap]
    exact mixed_cone_weak_duality P hx' hy
  · intro y' s' hy'
    rw [← hgap]
    exact mixed_cone_weak_duality P hx hy'
  · intro i
    have h0 : ∑ i' : Fin nLP, x.lp i' * s.lp i' = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hLP_nn i').mp h0 i (Finset.mem_univ i)
  · intro j
    have h0 : ∑ j' : Fin nSOC,
        (x.socT j' * s.socT j' + ∑ k : Fin (qSOC j'), x.socV j' k * s.socV j' k) = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hSOC_nn j').mp h0 j (Finset.mem_univ j)
  · intro b
    have h0 : ∑ b' : Fin nPSD, frobInner (x.psd b') (s.psd b') = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hPSD_nn b').mp h0 b (Finset.mem_univ b)

/-- **`CleanRoomConicExact` End-to-End Rational Certificate Soundness**:
A purely rational dual certificate `(y_q, s_LP_q, s_SOC_q, L_q, d_q)` satisfying exact rational
positivity (`s_LP_q ≥ 0`, `InSOCPQ`, `d_q ≥ 0`) and dual stationarity `A*(y_q) + s_q = c`
rigorously proves `((∑ b_q · y_q : ℚ) : ℝ) ≤ ⟨c, x⟩` for EVERY real primal-feasible solution `x`. -/
theorem cleanroom_conic_exact_rat_soundness {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ}
    {nPSD : ℕ} {mPSD : Fin nPSD → ℕ} (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    (b_q : Fin pEq → ℚ) (hb : ∀ p, P.b p = (b_q p : ℝ))
    (y_q : Fin pEq → ℚ)
    (s_lp_q : Fin nLP → ℚ) (hs_lp : ∀ i, 0 ≤ s_lp_q i)
    (s_socT_q : Fin nSOC → ℚ) (s_socV_q : (j : Fin nSOC) → Fin (qSOC j) → ℚ)
    (hs_soc : ∀ j, InSOCPQ (s_socT_q j) (s_socV_q j))
    (rPSD : Fin nPSD → ℕ)
    (L_q : (b : Fin nPSD) → Fin (mPSD b) → Fin (rPSD b) → ℚ)
    (d_q : (b : Fin nPSD) → Fin (rPSD b) → ℚ)
    (hd : ∀ b k, 0 ≤ d_q b k)
    (hstat : mixedAdd (P.Astar (fun p => (y_q p : ℝ)))
      { lp := fun i => (s_lp_q i : ℝ)
        socT := fun j => (s_socT_q j : ℝ)
        socV := fun j k => (s_socV_q j k : ℝ)
        psd := fun b u v => (matLDLTQ (L_q b) (d_q b) u v : ℝ) } = P.c)
    {x : MixedConePoint nLP nSOC qSOC nPSD mPSD} (hx : IsPrimalFeasible P x) :
    ((∑ p : Fin pEq, b_q p * y_q p : ℚ) : ℝ) ≤ mixedInner x P.c := by
  let s : MixedConePoint nLP nSOC qSOC nPSD mPSD :=
    { lp := fun i => (s_lp_q i : ℝ)
      socT := fun j => (s_socT_q j : ℝ)
      socV := fun j k => (s_socV_q j k : ℝ)
      psd := fun b u v => (matLDLTQ (L_q b) (d_q b) u v : ℝ) }
  have hs_dual : InDualMixedConeLDLT s := by
    refine ⟨fun i => Rat.cast_nonneg.mpr (hs_lp i), fun j => exact_rat_socp_lift (hs_soc j), fun b => ?_⟩
    refine ⟨rPSD b, fun u k => (L_q b u k : ℝ), fun k => (d_q b k : ℝ),
      fun k => Rat.cast_nonneg.mpr (hd b k), fun u v => ?_⟩
    unfold s matLDLTQ matLDLT
    push_cast
    rfl
  have hwd := mixed_cone_weak_duality P hx ⟨hs_dual, hstat⟩
  have hcast : ((∑ p : Fin pEq, b_q p * y_q p : ℚ) : ℝ) =
      ∑ p : Fin pEq, P.b p * (y_q p : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun p _ => by rw [hb p]
  linarith

/-- **`CleanRoomConicHSD` Primal Infeasibility Certificate Soundness (Farkas Lemma)**:
If a dual ray `y` satisfies `A*(y) + s = 0` with `s ∈ K*` (i.e. `-A*(y) ∈ K*`) and `⟨b, y⟩ > 0`,
then the primal mixed-cone problem is strictly infeasible. -/
theorem hsd_primal_infeasibility_cert {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ}
    {nPSD : ℕ} {mPSD : Fin nPSD → ℕ} (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    (y : Fin pEq → ℝ) (s : MixedConePoint nLP nSOC qSOC nPSD mPSD)
    (hs : InDualMixedConeLDLT s)
    (hray : ∀ x, mixedInner x (mixedAdd (P.Astar y) s) = 0)
    (hpos : 0 < ∑ p : Fin pEq, P.b p * y p) :
    ¬ ∃ x, IsPrimalFeasible P x := by
  rintro ⟨x, hx⟩
  have h0 := hray x
  rw [mixedInner_add_right, ← P.adjoint_eq x y, hx.2] at h0
  have hnn := mixedInner_nonneg hx.1 hs
  linarith

/-- **`CleanRoomConicHSD` Dual Infeasibility Certificate Soundness (Farkas Lemma)**:
If a primal ray `x ∈ K` satisfies `A(x) = 0` and `⟨c, x⟩ < 0`, then the dual mixed-cone problem
is strictly infeasible. -/
theorem hsd_dual_infeasibility_cert {pEq nLP nSOC : ℕ} {qSOC : Fin nSOC → ℕ}
    {nPSD : ℕ} {mPSD : Fin nPSD → ℕ} (P : MixedConeProgram pEq nLP nSOC qSOC nPSD mPSD)
    (x : MixedConePoint nLP nSOC qSOC nPSD mPSD)
    (hxK : InPrimalMixedCone x) (hAx : P.A x = 0) (hneg : mixedInner x P.c < 0) :
    ¬ ∃ y s, IsDualFeasible P y s := by
  rintro ⟨y, s, hy⟩
  have hcs : mixedInner x P.c = mixedInner x s := by
    rw [← hy.2, mixedInner_add_right, ← P.adjoint_eq x y, hAx]
    simp
  have hnn := mixedInner_nonneg hxK hy.1
  linarith

/-! ## Section 5: 1D Discrete & Continuous Fourier Sign-Uncertainty (`93a`) -/

/-- Primitive `N`-th root of unity character `e^{2π i k / N}` on `ℂ`. -/
noncomputable def dftChar (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

/-- Discrete Fourier Transform on `ℤ / Nℤ`: `f̂(ξ) = ∑_{x : Fin N} f(x) · ω^{-x ξ}`. -/
noncomputable def dft {N : ℕ} (f : Fin N → ℂ) (ξ : Fin N) : ℂ :=
  ∑ x : Fin N, f x * dftChar N (-(x.val : ℤ) * (ξ.val : ℤ))

private lemma dftChar_add (N : ℕ) (a b : ℤ) :
    dftChar N (a + b) = dftChar N a * dftChar N b := by
  unfold dftChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma dftChar_zero (N : ℕ) : dftChar N 0 = 1 := by
  unfold dftChar
  simp

private lemma dftChar_mul_nat (N : ℕ) (m : ℕ) (k : ℤ) :
    dftChar N ((m : ℤ) * k) = (dftChar N k) ^ m := by
  induction m with
  | zero => simp [dftChar_zero]
  | succ m ih =>
    have h : ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k := by push_cast; ring
    rw [h, dftChar_add, ih, pow_succ]

private lemma dftChar_norm (N : ℕ) (k : ℤ) : ‖dftChar N k‖ = 1 := by
  unfold dftChar
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma dftChar_conj (N : ℕ) (k : ℤ) :
    star (dftChar N k) = dftChar N (-k) := by
  unfold dftChar
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_intCast, Int.cast_neg]
  ring

private lemma dftChar_eq_one_iff {N : ℕ} (hN : 0 < N) (k : ℤ) :
    dftChar N k = 1 ↔ (N : ℤ) ∣ k := by
  unfold dftChar
  rw [Complex.exp_eq_one_iff]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : 2 * Real.pi * Complex.I * (k : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
      have := congrArg (· * (N : ℂ)) hm
      simpa [div_mul_cancel₀ _ hNne] using this
    have h2 : (k : ℂ) = (m : ℂ) * (N : ℂ) := by
      have hfac : 2 * Real.pi * Complex.I ≠ 0 := mul_ne_zero h2pi Complex.I_ne_zero
      apply mul_left_cancel₀ hfac
      linear_combination h1
    have h3 : (k : ℤ) = (N : ℤ) * m := by
      have : ((k : ℤ) : ℂ) = (((N : ℤ) * m : ℤ) : ℂ) := by
        push_cast
        linear_combination h2
      exact_mod_cast this
    exact h3
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hNne]

/-- **Discrete Character Orthogonality on `ℤ / Nℤ`**:
`∑_{ξ : Fin N} ω^{ξ (x - y)} = N` if `x = y`, and `0` otherwise. -/
theorem dft_orthogonality {N : ℕ} (hN : 0 < N) (x y : Fin N) :
    ∑ ξ : Fin N, dftChar N ((ξ.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ))) =
      if x = y then (N : ℂ) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp [dftChar_zero]
  · rw [if_neg hxy]
    set d : ℤ := (x.val : ℤ) - (y.val : ℤ)
    have hndvd : ¬ (N : ℤ) ∣ d := by
      rintro ⟨m, hm⟩
      have h1 : -(N : ℤ) < d := by omega
      have h2 : d < (N : ℤ) := by omega
      have h3 : d ≠ 0 := by intro h0; exact hxy (Fin.ext (by omega))
      have h4 : m = 0 := by nlinarith
      subst h4
      simp at hm
      exact h3 hm
    set w : ℂ := dftChar N d
    have hw_ne : w ≠ 1 := by
      intro hw1
      exact hndvd ((dftChar_eq_one_iff hN d).mp hw1)
    have hwN : w ^ N = 1 := by
      rw [← dftChar_mul_nat]
      exact (dftChar_eq_one_iff hN _).mpr (dvd_mul_right (N : ℤ) d)
    have hgeom : ∑ ξ : Fin N, w ^ ξ.val = 0 := by
      have hmul : (w - 1) * ∑ ξ : Fin N, w ^ ξ.val = w ^ N - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k)]
        have := geom_sum_mul w N
        linear_combination this
      rw [hwN, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw_ne)
    refine Eq.trans ?_ hgeom
    refine Finset.sum_congr rfl fun ξ _ => dftChar_mul_nat N ξ.val d

/-- **Exact Discrete Fourier Inversion on `ℤ / Nℤ`**:
`∑_{ξ : Fin N} f̂(ξ) · ω^{x ξ} = N · f(x)`. -/
theorem dft_inversion {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) (x : Fin N) :
    ∑ ξ : Fin N, dft f ξ * dftChar N ((x.val : ℤ) * (ξ.val : ℤ)) = (N : ℂ) * f x := by
  unfold dft
  calc
    ∑ ξ : Fin N, (∑ y : Fin N, f y * dftChar N (-(y.val : ℤ) * (ξ.val : ℤ))) *
        dftChar N ((x.val : ℤ) * (ξ.val : ℤ))
      = ∑ ξ : Fin N, ∑ y : Fin N,
          f y * dftChar N ((ξ.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ))) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_assoc, ← dftChar_add]
            congr 2
            ring
    _ = ∑ y : Fin N, f y * ∑ ξ : Fin N,
          dftChar N ((ξ.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (N : ℂ) * f x := by
            simp_rw [dft_orthogonality hN]
            rw [Finset.sum_eq_single x (fun y _ hyx => by simp [Ne.symm hyx])
              (fun h => absurd (Finset.mem_univ x) h)]
            simp [mul_comm]

/-- **Exact Discrete Plancherel / Parseval Theorem on `ℤ / Nℤ`**:
`∑_{ξ : Fin N} f̂(ξ) · conj(ĝ(ξ)) = N · ∑_{x : Fin N} f(x) · conj(g(x))`. -/
theorem dft_plancherel {N : ℕ} (hN : 0 < N) (f g : Fin N → ℂ) :
    ∑ ξ : Fin N, dft f ξ * star (dft g ξ) = (N : ℂ) * ∑ x : Fin N, f x * star (g x) := by
  unfold dft
  calc
    ∑ ξ : Fin N, (∑ x : Fin N, f x * dftChar N (-(x.val : ℤ) * (ξ.val : ℤ))) *
        star (∑ y : Fin N, g y * dftChar N (-(y.val : ℤ) * (ξ.val : ℤ)))
      = ∑ ξ : Fin N, ∑ x : Fin N, ∑ y : Fin N,
          (f x * star (g y)) * dftChar N ((ξ.val : ℤ) * ((y.val : ℤ) - (x.val : ℤ))) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [star_mul, dftChar_conj]
            have hadd : dftChar N (-(x.val : ℤ) * (ξ.val : ℤ)) *
                dftChar N (-(-(y.val : ℤ) * (ξ.val : ℤ))) =
                dftChar N ((ξ.val : ℤ) * ((y.val : ℤ) - (x.val : ℤ))) := by
              rw [← dftChar_add]
              congr 1
              ring
            calc
              (f x * dftChar N (-(x.val : ℤ) * (ξ.val : ℤ))) *
                  (dftChar N (-(-(y.val : ℤ) * (ξ.val : ℤ))) * star (g y))
                = (f x * star (g y)) *
                    (dftChar N (-(x.val : ℤ) * (ξ.val : ℤ)) *
                      dftChar N (-(-(y.val : ℤ) * (ξ.val : ℤ)))) := by ring
              _ = (f x * star (g y)) *
                    dftChar N ((ξ.val : ℤ) * ((y.val : ℤ) - (x.val : ℤ))) := by rw [hadd]
    _ = ∑ x : Fin N, ∑ y : Fin N, (f x * star (g y)) *
          ∑ ξ : Fin N, dftChar N ((ξ.val : ℤ) * ((y.val : ℤ) - (x.val : ℤ))) := by
            trans ∑ x : Fin N, ∑ ξ : Fin N, ∑ y : Fin N,
                (f x * star (g y)) * dftChar N ((ξ.val : ℤ) * ((y.val : ℤ) - (x.val : ℤ)))
            · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (N : ℂ) * ∑ x : Fin N, f x * star (g x) := by
            simp_rw [dft_orthogonality hN]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single x (fun y _ hyx => by simp [hyx])
              (fun h => absurd (Finset.mem_univ x) h)]
            simp [mul_comm]

/-- **Bourgain–Clozel–Kahane Discrete Sign-Uncertainty Inequality on `ℤ / Nℤ` (`93a` Bridge)**:
Let `f : Fin N → ℝ` be not identically zero with real-valued DFT `f̂ : Fin N → ℝ`
(`∀ ξ, dft (fun x => (f x : ℂ)) ξ = (fhat ξ : ℂ)`).
If `f(0) ≤ 0`, `f̂(0) ≤ 0`, `f(x) ≥ 0` for all `x ∉ A`, and `f̂(ξ) ≥ 0` for all `ξ ∉ B`, then:
`N ≤ 4 · |A| · |B|`. -/
theorem bck_sign_uncertainty_discrete {N : ℕ} (hN : 0 < N)
    (f fhat : Fin N → ℝ)
    (hdft : ∀ ξ : Fin N, dft (fun x => (f x : ℂ)) ξ = (fhat ξ : ℂ))
    (hnonzero : ∃ x : Fin N, f x ≠ 0)
    (A B : Finset (Fin N))
    (hf0 : f ⟨0, hN⟩ ≤ 0) (hfhat0 : fhat ⟨0, hN⟩ ≤ 0)
    (hf_out : ∀ x : Fin N, x ∉ A → 0 ≤ f x)
    (hfhat_out : ∀ ξ : Fin N, ξ ∉ B → 0 ≤ fhat ξ) :
    (N : ℝ) ≤ 4 * (A.card : ℝ) * (B.card : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Step 1: ∑_x f(x) = f̂(0) ≤ 0 ⇒ ∑_x |f(x)| ≤ 2 ∑_{x ∈ A} |f(x)|
  have hsum_f : ∑ x : Fin N, f x = fhat ⟨0, hN⟩ := by
    have h0 := hdft ⟨0, hN⟩
    unfold dft at h0
    simp only [Int.ofNat_zero, mul_zero, dftChar_zero, mul_one,
      ← Complex.ofReal_sum] at h0
    exact_mod_cast h0
  have hsum_fhat : ∑ ξ : Fin N, fhat ξ = (N : ℝ) * f ⟨0, hN⟩ := by
    have h0 := dft_inversion hN (fun x => (f x : ℂ)) ⟨0, hN⟩
    simp_rw [hdft] at h0
    simp only [Int.ofNat_zero, zero_mul, dftChar_zero, mul_one,
      ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h0
    exact_mod_cast h0
  -- Step 2: Uniform L^∞ bounds via DFT and Inverse DFT triangle inequalities
  have hfhat_le_L1 : ∀ ξ : Fin N, |fhat ξ| ≤ ∑ x : Fin N, |f x| := by
    intro ξ
    have hnorm : |fhat ξ| = ‖dft (fun x => (f x : ℂ)) ξ‖ := by
      rw [hdft ξ, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    unfold dft
    calc
      ‖∑ x : Fin N, (f x : ℂ) * dftChar N (-(x.val : ℤ) * (ξ.val : ℤ))‖
        ≤ ∑ x : Fin N, ‖(f x : ℂ) * dftChar N (-(x.val : ℤ) * (ξ.val : ℤ))‖ :=
          norm_sum_le _ _
      _ = ∑ x : Fin N, |f x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, dftChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hf_le_L1hat : ∀ x : Fin N, (N : ℝ) * |f x| ≤ ∑ ξ : Fin N, |fhat ξ| := by
    intro x
    have hinv := dft_inversion hN (fun y => (f y : ℂ)) x
    simp_rw [hdft] at hinv
    have hnorm : (N : ℝ) * |f x| = ‖(N : ℂ) * (f x : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, ← hinv]
    calc
      ‖∑ ξ : Fin N, (fhat ξ : ℂ) * dftChar N ((x.val : ℤ) * (ξ.val : ℤ))‖
        ≤ ∑ ξ : Fin N, ‖(fhat ξ : ℂ) * dftChar N ((x.val : ℤ) * (ξ.val : ℤ))‖ :=
          norm_sum_le _ _
      _ = ∑ ξ : Fin N, |fhat ξ| := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [norm_mul, dftChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- Step 3: Sign-split L^1 inequalities:
  -- ∑_x |f(x)| = ∑_{x ∈ A} |f(x)| + ∑_{x ∉ A} f(x) ≤ 2 ∑_{x ∈ A} |f(x)|
  have hL1_f : ∑ x : Fin N, |f x| ≤ 2 * ∑ x ∈ A, |f x| := by
    have hsplit_abs : ∑ x : Fin N, |f x| = (∑ x ∈ A, |f x|) + ∑ x ∈ Aᶜ, |f x| :=
      (Finset.sum_add_sum_compl A (fun x => |f x|)).symm
    have hsplit_raw : ∑ x : Fin N, f x = (∑ x ∈ A, f x) + ∑ x ∈ Aᶜ, f x :=
      (Finset.sum_add_sum_compl A f).symm
    have hout_eq : ∑ x ∈ Aᶜ, |f x| = ∑ x ∈ Aᶜ, f x := by
      refine Finset.sum_congr rfl fun x hx => abs_of_nonneg (hf_out x (Finset.mem_compl.mp hx))
    have hin_le : -(∑ x ∈ A, f x) ≤ ∑ x ∈ A, |f x| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun x _ => neg_le_abs (f x)
    linarith
  have hL1_fhat : ∑ ξ : Fin N, |fhat ξ| ≤ 2 * ∑ ξ ∈ B, |fhat ξ| := by
    have hsplit_abs : ∑ ξ : Fin N, |fhat ξ| = (∑ ξ ∈ B, |fhat ξ|) + ∑ ξ ∈ Bᶜ, |fhat ξ| :=
      (Finset.sum_add_sum_compl B (fun ξ => |fhat ξ|)).symm
    have hsplit_raw : ∑ ξ : Fin N, fhat ξ = (∑ ξ ∈ B, fhat ξ) + ∑ ξ ∈ Bᶜ, fhat ξ :=
      (Finset.sum_add_sum_compl B fhat).symm
    have hout_eq : ∑ ξ ∈ Bᶜ, |fhat ξ| = ∑ ξ ∈ Bᶜ, fhat ξ := by
      refine Finset.sum_congr rfl fun ξ hξ => abs_of_nonneg (hfhat_out ξ (Finset.mem_compl.mp hξ))
    have hin_le : -(∑ ξ ∈ B, fhat ξ) ≤ ∑ ξ ∈ B, |fhat ξ| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun ξ _ => neg_le_abs (fhat ξ)
    have hsum_le0 : ∑ ξ : Fin N, fhat ξ ≤ 0 := by
      rw [hsum_fhat]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hNpos) hf0
    linarith
  -- Step 4: Chain the inequalities and cancel ∑_x |f(x)| > 0
  have hB_chain : ∑ ξ : Fin N, |fhat ξ| ≤ 2 * (B.card : ℝ) * ∑ x : Fin N, |f x| := by
    have h1 : ∑ ξ ∈ B, |fhat ξ| ≤ (B.card : ℝ) * ∑ x : Fin N, |f x| := by
      calc
        ∑ ξ ∈ B, |fhat ξ| ≤ ∑ _ξ ∈ B, (∑ x : Fin N, |f x|) :=
          Finset.sum_le_sum fun ξ _ => hfhat_le_L1 ξ
        _ = (B.card : ℝ) * ∑ x : Fin N, |f x| := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hA_chain : (N : ℝ) * ∑ x : Fin N, |f x| ≤ 2 * (A.card : ℝ) * ∑ ξ : Fin N, |fhat ξ| := by
    have h1 : (N : ℝ) * ∑ x ∈ A, |f x| ≤ (A.card : ℝ) * ∑ ξ : Fin N, |fhat ξ| := by
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ A, (N : ℝ) * |f x| ≤ ∑ _x ∈ A, (∑ ξ : Fin N, |fhat ξ|) :=
          Finset.sum_le_sum fun x _ => hf_le_L1hat x
        _ = (A.card : ℝ) * ∑ ξ : Fin N, |fhat ξ| := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (N : ℝ) * ∑ x : Fin N, |f x| ≤ 2 * ((N : ℝ) * ∑ x ∈ A, |f x|) := by
      have := mul_le_mul_of_nonneg_left hL1_f (le_of_lt hNpos)
      linarith
    linarith
  have hL1_pos : 0 < ∑ x : Fin N, |f x| := by
    rcases hnonzero with ⟨x₀, hx₀⟩
    have hpos : 0 < |f x₀| := abs_pos.mpr hx₀
    have hle : |f x₀| ≤ ∑ x : Fin N, |f x| :=
      Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (Finset.mem_univ x₀)
    linarith
  have hcomb : (N : ℝ) * ∑ x : Fin N, |f x| ≤
      4 * (A.card : ℝ) * (B.card : ℝ) * ∑ x : Fin N, |f x| := by
    have hA_nn : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    calc
      (N : ℝ) * ∑ x : Fin N, |f x|
        ≤ 2 * (A.card : ℝ) * ∑ ξ : Fin N, |fhat ξ| := hA_chain
      _ ≤ 2 * (A.card : ℝ) * (2 * (B.card : ℝ) * ∑ x : Fin N, |f x|) :=
          mul_le_mul_of_nonneg_left hB_chain (by positivity)
      _ = 4 * (A.card : ℝ) * (B.card : ℝ) * ∑ x : Fin N, |f x| := by ring
  exact le_of_mul_le_mul_right hcomb hL1_pos

/-- **Continuous 1D Bourgain–Clozel–Kahane Sign-Uncertainty Core (`93a`)**:
In any continuous 1D Fourier-pair setting (`L¹` norms `I_f, I_fhat`, `L^∞` norms `M_f, M_fhat`)
satisfying Hausdorff–Young (`M_f ≤ I_fhat`, `M_fhat ≤ I_f`) and sign-concentration
(`I_f ≤ 4 r M_f`, `I_fhat ≤ 4 ρ M_fhat` from `f(0) ≤ 0, f̂(0) ≤ 0` and nonnegativity outside
`[-r, r]` and `[-ρ, ρ]`), any nontrivial pair (`I_f > 0`) satisfies `1 ≤ 16 r ρ`. -/
theorem bck_sign_uncertainty_continuous {r ρ I_f I_fhat M_f M_fhat : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hIf_pos : 0 < I_f)
    (hHY_f : M_f ≤ I_fhat) (hHY_fhat : M_fhat ≤ I_f)
    (hconc_f : I_f ≤ 4 * r * M_f) (hconc_fhat : I_fhat ≤ 4 * ρ * M_fhat) :
    1 ≤ 16 * r * ρ := by
  have h1 : I_f ≤ 4 * r * I_fhat :=
    le_trans hconc_f (mul_le_mul_of_nonneg_left hHY_f (by positivity))
  have h2 : 4 * r * I_fhat ≤ 4 * r * (4 * ρ * M_fhat) :=
    mul_le_mul_of_nonneg_left hconc_fhat (by positivity)
  have h3 : 4 * r * (4 * ρ * M_fhat) ≤ 4 * r * (4 * ρ * I_f) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHY_fhat (by positivity)) (by positivity)
  have hcomb : 1 * I_f ≤ (16 * r * ρ) * I_f := by
    calc
      1 * I_f = I_f := one_mul _
      _ ≤ 4 * r * (4 * ρ * I_f) := le_trans (le_trans h1 h2) h3
      _ = (16 * r * ρ) * I_f := by ring
  exact le_of_mul_le_mul_right hcomb hIf_pos

/-- **Parseval Dual Witness Soundness for Discrete Sign Uncertainty**:
Suppose `f, f̂ : Fin N → ℝ` is a real DFT pair with `f(x) ≥ 0` outside `A`, `f̂(ξ) ≥ 0` outside `B`,
and `f(0) ≤ 0, f̂(0) ≤ 0`. If a real DFT dual witness `(g, ĝ)` satisfies:
- `g(x) = 0` on `A \ {0}`, `g(x) ≤ 0` outside `A`, `g(0) > 0`,
- `ĝ(ξ) = 0` on `B \ {0}`, `ĝ(ξ) ≥ 0` outside `B`, `ĝ(0) ≤ 0`,
then `f(0) = 0` (no strictly negative `f(0) < 0` can exist on `(A, B)`). -/
theorem sign_uncertainty_dual_witness_soundness {N : ℕ} (hN : 0 < N)
    (f fhat g ghat : Fin N → ℝ)
    (hdft_f : ∀ ξ, dft (fun x => (f x : ℂ)) ξ = (fhat ξ : ℂ))
    (hdft_g : ∀ ξ, dft (fun x => (g x : ℂ)) ξ = (ghat ξ : ℂ))
    (A B : Finset (Fin N))
    (hf0 : f ⟨0, hN⟩ ≤ 0) (hfhat0 : fhat ⟨0, hN⟩ ≤ 0)
    (hf_out : ∀ x, x ∉ A → 0 ≤ f x) (hfhat_out : ∀ ξ, ξ ∉ B → 0 ≤ fhat ξ)
    (hg0 : 0 < g ⟨0, hN⟩) (hg_in : ∀ x ∈ A, x ≠ ⟨0, hN⟩ → g x = 0)
    (hg_out : ∀ x, x ∉ A → g x ≤ 0)
    (hghat0 : ghat ⟨0, hN⟩ ≤ 0) (hghat_in : ∀ ξ ∈ B, ξ ≠ ⟨0, hN⟩ → ghat ξ = 0)
    (hghat_out : ∀ ξ, ξ ∉ B → 0 ≤ ghat ξ) :
    f ⟨0, hN⟩ = 0 := by
  -- Real Plancherel: ∑_ξ f̂(ξ) ĝ(ξ) = N ∑_x f(x) g(x)
  have hpl : ∑ ξ : Fin N, fhat ξ * ghat ξ = (N : ℝ) * ∑ x : Fin N, f x * g x := by
    have hC := dft_plancherel hN (fun x => (f x : ℂ)) (fun x => (g x : ℂ))
    simp_rw [hdft_f, hdft_g] at hC
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast] at hC
    exact_mod_cast hC
  have hRHS_nonneg : 0 ≤ ∑ ξ : Fin N, fhat ξ * ghat ξ := by
    refine Finset.sum_nonneg fun ξ _ => ?_
    by_cases hξB : ξ ∈ B
    · by_cases hξ0 : ξ = ⟨0, hN⟩
      · subst hξ0
        exact mul_nonneg_of_nonpos_of_nonpos hfhat0 hghat0
      · rw [hghat_in ξ hξB hξ0, mul_zero]
    · exact mul_nonneg (hfhat_out ξ hξB) (hghat_out ξ hξB)
  have hLHS_le : ∑ x : Fin N, f x * g x ≤ f ⟨0, hN⟩ * g ⟨0, hN⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hN⟩)]
    have hrest : ∑ x ∈ Finset.univ.erase ⟨0, hN⟩, f x * g x ≤ 0 := by
      refine Finset.sum_nonpos fun x hx => ?_
      have hx0 : x ≠ ⟨0, hN⟩ := Finset.ne_of_mem_erase hx
      by_cases hxA : x ∈ A
      · rw [hg_in x hxA hx0, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (hf_out x hxA) (hg_out x hxA)
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprod_nn : 0 ≤ f ⟨0, hN⟩ * g ⟨0, hN⟩ := by nlinarith
  have hprod_np : f ⟨0, hN⟩ * g ⟨0, hN⟩ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hf0 (le_of_lt hg0)
  have hprod0 : f ⟨0, hN⟩ * g ⟨0, hN⟩ = 0 := le_antisymm hprod_np hprod_nn
  exact (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hg0)

#print axioms quadForm_matCong
#print axioms congruence_preserves_psd
#print axioms congruence_preserves_pd
#print axioms quadForm_matLDLT
#print axioms ldlt_is_psd
#print axioms unit_lower_tri_transpose_injective
#print axioms exact_rat_ldlt_cert_psd
#print axioms exact_rat_ldlt_cert_pd
#print axioms frobInner_ldlt_eq
#print axioms exact_rat_ldlt_trace_inner_nonneg
#print axioms rank_trace_cauchy_schwarz
#print axioms exact_rat_socp_lift
#print axioms socp_self_dual
#print axioms mixedInner_nonneg
#print axioms mixed_cone_duality_gap_eq
#print axioms mixed_cone_weak_duality
#print axioms mixed_cone_zero_gap_optimal
#print axioms cleanroom_conic_exact_rat_soundness
#print axioms hsd_primal_infeasibility_cert
#print axioms hsd_dual_infeasibility_cert
#print axioms dft_orthogonality
#print axioms dft_inversion
#print axioms dft_plancherel
#print axioms bck_sign_uncertainty_discrete
#print axioms bck_sign_uncertainty_continuous
#print axioms sign_uncertainty_dual_witness_soundness

end Wave12.SignUncertaintyAndConicDuality
