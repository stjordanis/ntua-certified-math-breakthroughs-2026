import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-!
# Lih-Wang Permanent Convexity Conjecture & Order-3 Schur-Birkhoff Resolution

## Research Problem
**Lih-Wang Permanent Convexity Conjecture (1982)** (`FormalConjectures/Paper/LihWang.lean`,
live `main` commit `6c1210edb4`; Open Problems in Numerical Linear Algebra MI-17):
Let `A` be a doubly stochastic matrix of order `n ≥ 3`, and let `J` be the `n × n` all-`1/n`
matrix. For every `t ∈ [1 / 2, 1]`, is it always true that
`(t • J + (1 - t) • A).permanent ≤ t * J.permanent + (1 - t) * A.permanent`?

## Epistemic Status (`MATH-INV-01`: Tier 2)
The full Lih-Wang conjecture remains strictly open for general order `n ≥ 4`. This module delivers
a machine-checked algebraic, combinatorial, and infinite-family formalization establishing:
1. Verbatim upstream alignment (`JMat`, `LihWangConjecture`), double stochasticity of `JMat n`,
   exact permanent formula `(JMat n).permanent = n! / n^n`, permanent bounds `0 ≤ A.permanent ≤ 1`,
   and transpose / row-column permutation invariances.
2. Exact closed-form permanent expansion of `t • JMat n + (1 - t) • σ.permMatrix ℝ` for every
   order `n ≥ 1`, every permutation `σ : Equiv.Perm (Fin n)`, and every `t : ℝ`.
3. Bernstein convexity of `t ↦ (t • JMat n + (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ)).permanent`
   on `[0, 1]` for every `n ≥ 1`, giving unconditional resolution of Lih-Wang for:
   - All permutation matrices `σ.permMatrix ℝ` of every order `n ≥ 1` and all `t ∈ [0, 1]`,
   - The entire infinite ray family `(1 - α) • σ.permMatrix ℝ + α • JMat n` (`α ∈ [0, 1]`,
     all `n ≥ 1`, all `t ∈ [0, 1]`).
4. Closed-form, zero-induction Birkhoff-von Neumann decomposition for every `3 × 3` doubly
   stochastic matrix, exact Schur-Cauchy-Schwarz sum-of-squares decomposition
   `18 * A.permanent - 3 - ‖A‖_F^2 = 12 * Schur(λ) + 12 * Schur(μ) + 2*r*CS(λ) + 2*s*CS(μ) ≥ 0`,
   an immediate proof of van der Waerden's theorem at `n = 3` (`2 / 9 ≤ A.permanent`), and a
   complete unconditional resolution of the Lih-Wang conjecture at `n = 3` for all `t ∈ [1 / 2, 1]`.
5. Exact threshold sharpness at `t = 1 / 2`: for `A = (1/2) • (1 + cycle3)`,
   `t * J.permanent + (1 - t) * A.permanent - (t • J + (1 - t) • A).permanent = t*(1-t)*(2*t-1)/36`,
   which is strictly negative for every `t ∈ (0, 1 / 2)`.

## Scholarly Attribution
- K.-W. Lih and E. T. H. Wang, *A convexity inequality on the permanent of doubly stochastic
  matrices*, Congr. Numer. **36** (1982), 189-198.
- S. Udayan and K. Somasundaram, *A survey on the permanent inequalities of doubly stochastic
  matrices*, Spec. Matrices **12** (2024), 20240006.
- B. L. van der Waerden, *Aufgabe 45*, Jahresber. Dtsch. Math.-Ver. **35** (1926), 117.
-/

namespace LihWang.Track15

open Matrix Finset

/-- The `n × n` flat doubly stochastic matrix with every entry equal to `1 / n`. -/
noncomputable def JMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ (n : ℝ)⁻¹

/-- Full Lih-Wang permanent convexity conjecture for all orders `n ≥ 3`. -/
def LihWangConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ),
    A ∈ doublyStochastic ℝ (Fin n) → ∀ (t : ℝ), t ∈ Set.Icc (1 / 2) 1 →
      (t • JMat n + (1 - t) • A).permanent ≤
        t * (JMat n).permanent + (1 - t) * A.permanent

/-! ### 1. Verbatim Alignment, `JMat` API & Permanent Bounds -/

/-- Verbatim alignment with upstream `LihWang.permanent_convexity`. -/
theorem lihWang_statement_align :
    LihWangConjecture ↔
      ∀ (n : ℕ), 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        A ∈ doublyStochastic ℝ (Fin n) → ∀ (t : ℝ), t ∈ Set.Icc (1 / 2) 1 →
          let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (n : ℝ)⁻¹
          (t • J + (1 - t) • A).permanent ≤ t * J.permanent + (1 - t) * A.permanent :=
  Iff.rfl

/-- For every `n > 0`, `JMat n` is doubly stochastic. -/
theorem JMat_mem_doublyStochastic {n : ℕ} (hn : 0 < n) :
    JMat n ∈ doublyStochastic ℝ (Fin n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => inv_nonneg.mpr hn_pos.le, fun _ => ?_, fun _ => ?_⟩
  · simp [JMat, Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  · simp [JMat, Finset.sum_const, nsmul_eq_mul, hn_pos.ne']

/-- Exact permanent of the flat matrix: `(JMat n).permanent = n! / n^n`. -/
theorem permanent_JMat (n : ℕ) :
    (JMat n).permanent = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  simp only [Matrix.permanent, JMat, Matrix.of_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, inv_pow,
    div_eq_mul_inv]

/-- Every doubly stochastic matrix has nonnegative permanent. -/
theorem permanent_nonneg_of_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    0 ≤ A.permanent := by
  unfold Matrix.permanent
  exact Finset.sum_nonneg fun σ _ =>
    Finset.prod_nonneg fun i _ => nonneg_of_mem_doublyStochastic hA

/-- Every doubly stochastic matrix has permanent at most `1`. -/
theorem permanent_le_one_of_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    A.permanent ≤ 1 := by
  have hprod1 : (∏ i : Fin n, ∑ j : Fin n, A j i) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    exact sum_col_of_mem_doublyStochastic hA i
  rw [← hprod1, Fintype.prod_sum]
  unfold Matrix.permanent
  let emb : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) := ⟨fun σ => σ, Equiv.coe_fn_injective⟩
  have hsum :
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A (σ i) i =
        ∑ f ∈ Finset.univ.map emb, ∏ i : Fin n, A (f i) i := by
    rw [Finset.sum_map]
    rfl
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun f =>
    Finset.prod_nonneg fun i _ => nonneg_of_mem_doublyStochastic hA

/-- Convex combinations of `JMat n` and a doubly stochastic matrix remain doubly stochastic. -/
theorem convexComb_JMat_mem_doublyStochastic {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • JMat n + (1 - t) • A ∈ doublyStochastic ℝ (Fin n) :=
  convex_doublyStochastic (JMat_mem_doublyStochastic hn) hA ht0 (sub_nonneg.mpr ht1) (by ring)

/-- Boundary case `t = 1`: exact equality in Lih-Wang for every order and every matrix. -/
theorem lihWang_at_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((1 : ℝ) • JMat n + (1 - 1) • A).permanent =
      1 * (JMat n).permanent + (1 - 1) * A.permanent := by
  simp

/-- Flat-matrix case `A = JMat n`: exact equality in Lih-Wang for every order and every `t`. -/
theorem lihWang_at_JMat (n : ℕ) (t : ℝ) :
    (t • JMat n + (1 - t) • JMat n).permanent =
      t * (JMat n).permanent + (1 - t) * (JMat n).permanent := by
  have h : t • JMat n + (1 - t) • JMat n = JMat n := by
    rw [← add_smul]; norm_num
  rw [h]; ring

/-- Transpose invariance of the Lih-Wang inequality. -/
theorem lihWang_transpose_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    ((t • JMat n + (1 - t) • Aᵀ).permanent ≤ t * (JMat n).permanent + (1 - t) * Aᵀ.permanent) ↔
    ((t • JMat n + (1 - t) • A).permanent ≤ t * (JMat n).permanent + (1 - t) * A.permanent) := by
  have hJT : (JMat n)ᵀ = JMat n := by ext i j; rfl
  have hcomb : (t • JMat n + (1 - t) • A)ᵀ = t • JMat n + (1 - t) • Aᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hJT]
  rw [← hcomb, Matrix.permanent_transpose, Matrix.permanent_transpose]

/-- Independent row and column permutation invariance of the Lih-Wang inequality. -/
theorem lihWang_submatrix_perm_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ τ : Equiv.Perm (Fin n)) (t : ℝ) :
    ((t • JMat n + (1 - t) • A.submatrix σ τ).permanent ≤
        t * (JMat n).permanent + (1 - t) * (A.submatrix σ τ).permanent) ↔
    ((t • JMat n + (1 - t) • A).permanent ≤ t * (JMat n).permanent + (1 - t) * A.permanent) := by
  have hJs : (JMat n).submatrix σ τ = JMat n := by ext i j; rfl
  have hcomb : (t • JMat n + (1 - t) • A).submatrix σ τ =
      t • JMat n + (1 - t) • A.submatrix σ τ := by
    ext i j; simp [JMat]
  have hperm_sub : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (M.submatrix σ τ).permanent = M.permanent := fun M => by
    have h1 : M.submatrix σ τ = (M.submatrix σ id).submatrix id τ := by ext i j; rfl
    rw [h1, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]
  rw [← hcomb, hperm_sub, hperm_sub]

/-! ### 2. Exact Permutation-Matrix Expansion & Bernstein Convexity for All `n ≥ 1` -/

/-- Exact count of permutations of `Fin n` fixing every point of a subset `s : Finset (Fin n)`. -/
private lemma card_perm_fixing_subset {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i ∈ s, σ i = i).card =
      (n - s.card).factorial := by
  classical
  let e : {σ : Equiv.Perm (Fin n) // ∀ i ∈ s, σ i = i} ≃ Equiv.Perm {i : Fin n // i ∉ s} :=
    { toFun := fun ⟨σ, hσ⟩ =>
        { toFun := fun ⟨i, hi⟩ =>
            ⟨σ i, fun hmem => hi (by have := hσ (σ i) hmem; exact (σ.injective this) ▸ hmem)⟩
          invFun := fun ⟨i, hi⟩ =>
            ⟨σ.symm i, fun hmem => hi (by
              have h := hσ (σ.symm i) hmem
              rw [σ.apply_symm_apply] at h
              rw [h]
              exact hmem)⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i) }
      invFun := fun τ =>
        ⟨{ toFun := fun i => if hi : i ∈ s then i else (τ ⟨i, hi⟩).val
           invFun := fun i => if hi : i ∈ s then i else (τ.symm ⟨i, hi⟩).val
           left_inv := fun i => by
             by_cases hi : i ∈ s
             · simp [hi]
             · have hnot : (τ ⟨i, hi⟩).val ∉ s := (τ ⟨i, hi⟩).prop
               simp [hi, hnot]
           right_inv := fun i => by
             by_cases hi : i ∈ s
             · simp [hi]
             · have hnot : (τ.symm ⟨i, hi⟩).val ∉ s := (τ.symm ⟨i, hi⟩).prop
               simp [hi, hnot] },
         fun i hi => by simp [hi]⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext i
        by_cases hi : i ∈ s
        · simp [hi, hσ i hi]
        · simp [hi]
      right_inv := fun τ => by
        ext ⟨i, hi⟩
        simp [hi] }
  have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i ∈ s, σ i = i).card =
      Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i ∈ s, σ i = i} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_perm]
  have hcompl : Fintype.card {i : Fin n // i ∉ s} = n - s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hcompl]

/-- Closed-form permanent of `t • JMat n + (1 - t) • 1` for every order `n` and every `t : ℝ`. -/
theorem permanent_convexComb_JMat_one (n : ℕ) (t : ℝ) :
    (t • JMat n + (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ)).permanent =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (((n - j).factorial : ℝ) / (n : ℝ) ^ (n - j)) *
          (1 - t) ^ j * t ^ (n - j) := by
  classical
  unfold Matrix.permanent
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (t • JMat n + (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ)) (σ i) i =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          (if ∀ i ∈ s, σ i = i then (1 - t) ^ s.card * (t * (n : ℝ)⁻¹) ^ (n - s.card) else 0) := by
    intro σ
    have hsplit : ∀ i : Fin n,
        (t • JMat n + (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ)) (σ i) i =
          (if σ i = i then 1 - t else 0) + t * (n : ℝ)⁻¹ := fun i => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, JMat, Matrix.of_apply,
        Matrix.one_apply]
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcard_sdiff : (Finset.univ \ s).card = n - s.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
    have hprod2 : ∏ _i ∈ Finset.univ \ s, (t * (n : ℝ)⁻¹) = (t * (n : ℝ)⁻¹) ^ (n - s.card) := by
      rw [Finset.prod_const, hcard_sdiff]
    rw [hprod2]
    by_cases hall : ∀ i ∈ s, σ i = i
    · rw [if_pos hall]
      have hprod1 : ∏ i ∈ s, (if σ i = i then (1 - t) else 0) = (1 - t) ^ s.card := by
        rw [Finset.prod_congr rfl fun i hi => if_pos (hall i hi), Finset.prod_const]
      rw [hprod1]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨i₀, hi₀, hne⟩ := hall
      have hzero : ∏ i ∈ s, (if σ i = i then (1 - t) else 0) = 0 :=
        Finset.prod_eq_zero hi₀ (if_neg hne)
      rw [hzero, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ s : Finset (Fin n),
      ∑ σ : Equiv.Perm (Fin n),
        (if ∀ i ∈ s, σ i = i then (1 - t) ^ s.card * (t * (n : ℝ)⁻¹) ^ (n - s.card) else 0) =
      ((n - s.card).factorial : ℝ) * (1 - t) ^ s.card * (t * (n : ℝ)⁻¹) ^ (n - s.card) := by
    intro s
    rw [← Finset.sum_filter, Finset.sum_const, card_perm_fixing_subset s, nsmul_eq_mul]
    ring
  simp_rw [hinner]
  rw [Finset.sum_powerset_apply_card (f := fun j =>
    ((n - j).factorial : ℝ) * (1 - t) ^ j * (t * (n : ℝ)⁻¹) ^ (n - j))]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, inv_pow]
  ring

/-- Identical closed-form permanent for any permutation matrix `σ.permMatrix ℝ`. -/
theorem permanent_convexComb_JMat_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    (t • JMat n + (1 - t) • σ.permMatrix ℝ).permanent =
      (t • JMat n + (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ)).permanent := by
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ id = σ.permMatrix ℝ :=
    (PEquiv.toMatrix_toPEquiv_eq σ).symm
  have hcomb : (t • JMat n + (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix σ id =
      t • JMat n + (1 - t) • σ.permMatrix ℝ := by
    ext i j
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) j = σ.permMatrix ℝ i j := by
      have h0 := congrFun (congrFun hsub i) j
      rw [Matrix.submatrix_apply] at h0
      exact h0
    simp only [Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      JMat, Matrix.of_apply]
    rw [h1]
  rw [← hcomb, Matrix.permanent_permute_cols]

/-- Convexity of the Bernstein sequence `a_j = (n - j)! / n^(n - j)` in `j`. -/
private lemma coeff_sec_diff_nonneg {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j + 2 ≤ n) :
    let a : ℕ → ℝ := fun k => ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k)
    a j + a (j + 2) ≥ 2 * a (j + 1) := by
  intro a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : n - j = (n - (j + 1)) + 1 := by omega
  have h2 : n - (j + 1) = (n - (j + 2)) + 1 := by omega
  let m : ℕ := n - (j + 2)
  have hm_eq : m + 2 = n - j := by omega
  have ha2 : a (j + 2) = (m.factorial : ℝ) / (n : ℝ) ^ m := rfl
  have ha1 : a (j + 1) = ((m + 1 : ℕ) : ℝ) / (n : ℝ) * a (j + 2) := by
    rw [ha2]
    dsimp only [a]
    rw [h2, show n - (j + 2) = m from rfl, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hn_pos.ne']
  have ha0 : a j = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 * a (j + 2) := by
    rw [ha2]
    dsimp only [a]
    rw [← hm_eq, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    field_simp [hn_pos.ne']
    ring
  have ha2_nonneg : 0 ≤ a (j + 2) := by dsimp only [a]; positivity
  have hm_le : (m + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n)
  have hquad :
      0 ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2 -
        2 * (n : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    push_cast
    have hdiff : ((m : ℝ) + 2) * ((m : ℝ) + 1) + (n : ℝ) ^ 2 - 2 * (n : ℝ) * ((m : ℝ) + 1) =
        ((n : ℝ) - ((m : ℝ) + 1)) ^ 2 + ((m : ℝ) + 1) := by ring
    rw [hdiff]
    positivity
  have hratio :
      2 * (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 + 1 := by
    rw [div_add_one (pow_ne_zero 2 hn_pos.ne')]
    rw [le_div_iff₀ (pow_pos hn_pos 2)]
    have : 2 * (((m + 1 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 =
        2 * (n : ℝ) * ((m + 1 : ℕ) : ℝ) := by field_simp [hn_pos.ne']
    linarith
  rw [ha0, ha1]
  nlinarith

/-- Discrete convexity bound: `a_j ≤ ((n - j) / n) * a_0 + (j / n) * a_n` for all `0 ≤ j ≤ n`. -/
private lemma coeff_le_linear_interp {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j ≤ n) :
    let a : ℕ → ℝ := fun k => ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k)
    a j ≤ ((n - j : ℕ) : ℝ) / (n : ℝ) * a 0 + (j : ℝ) / (n : ℝ) * a n := by
  intro a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- First differences d_k = a(k+1) - a(k) are monotone nondecreasing in k
  have hd_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ + 1 ≤ n →
      a (k₁ + 1) - a k₁ ≤ a (k₂ + 1) - a k₂ := by
    intro k₁ k₂ hle hbound
    induction hle with
    | refl => exact le_rfl
    | @step m hkm ih =>
      have hsec := coeff_sec_diff_nonneg hn m hbound
      have ih' := ih (by omega)
      linarith
  have hsum_left : ∀ r : ℕ, r ≤ n →
      a r - a 0 = ∑ k ∈ Finset.range r, (a (k + 1) - a k) := by
    intro r _
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      ring
  have hsum_right : ∀ r : ℕ, r ≤ n →
      a n - a r = ∑ k ∈ Finset.Ico r n, (a (k + 1) - a k) := by
    intro r hr
    have hfull := hsum_left n le_rfl
    have hpart := hsum_left r hr
    have hsplit := Finset.sum_range_add_sum_Ico (fun k => a (k + 1) - a k) hr
    linarith
  by_cases hj0 : j = 0
  · subst hj0
    simp [hn_pos.ne']
  by_cases hjn : j = n
  · subst hjn
    simp [hn_pos.ne']
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
  have hj_lt : j < n := lt_of_le_of_ne hj hjn
  -- Every left increment ≤ a(j) - a(j-1) ≤ every right increment
  have hleft_le : a j - a 0 ≤ (j : ℝ) * (a j - a (j - 1)) := by
    rw [hsum_left j hj]
    calc ∑ k ∈ Finset.range j, (a (k + 1) - a k)
        ≤ ∑ _k ∈ Finset.range j, (a j - a (j - 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k < j := Finset.mem_range.mp hk
          have h1 := hd_mono k (j - 1) (by omega) (by omega)
          rwa [Nat.sub_add_cancel hj_pos] at h1
      _ = (j : ℝ) * (a j - a (j - 1)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hright_ge : ((n - j : ℕ) : ℝ) * (a j - a (j - 1)) ≤ a n - a j := by
    rw [hsum_right j hj]
    calc ((n - j : ℕ) : ℝ) * (a j - a (j - 1))
        = ∑ _k ∈ Finset.Ico j n, (a j - a (j - 1)) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico j n, (a (k + 1) - a k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (Finset.mem_Ico.mp hk).1
          have hk2 := (Finset.mem_Ico.mp hk).2
          have h1 := hd_mono (j - 1) k (by omega) (by omega)
          rwa [Nat.sub_add_cancel hj_pos] at h1
  have hcross : ((n - j : ℕ) : ℝ) * (a j - a 0) ≤ (j : ℝ) * (a n - a j) := by
    have h1 := mul_le_mul_of_nonneg_left hleft_le (Nat.cast_nonneg (n - j))
    have h2 := mul_le_mul_of_nonneg_left hright_ge (Nat.cast_nonneg j)
    linarith
  have hnj : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hn_pos]
  have hrearr : ((n - j : ℕ) : ℝ) * a j + (j : ℝ) * a j = a j * (n : ℝ) := by
    rw [← add_mul, hnj, mul_comm]
  linarith

/-- Binomial first-moment identities used in the Bernstein convexity bound. -/
private lemma bernstein_moments {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j) = t) ∧
    (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j) = 1 - t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum1 :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (1 - t) ^ j * t ^ (n - j) = 1 := by
    have h := add_pow (1 - t) t n
    have h1 : (1 - t + t) ^ n = 1 := by norm_num
    rw [h1] at h
    trans (∑ j ∈ Finset.range (n + 1), (1 - t) ^ j * t ^ (n - j) * (n.choose j : ℝ))
    · refine Finset.sum_congr rfl fun j _ => by ring
    · exact h.symm
  have hmoment_j :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (j : ℝ) * (1 - t) ^ j * t ^ (n - j) =
        (n : ℝ) * (1 - t) := by
    rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 - t) ^ (k + 1) *
            t ^ (m + 1 - (k + 1)) =
          ((m + 1 : ℕ) : ℝ) * (1 - t) * ((m.choose k : ℝ) * (1 - t) ^ k * t ^ (m - k)) := by
      intro k _
      have hch : (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq m k
      have hchR : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by exact_mod_cast hch.symm
      rw [hchR, pow_succ, show m + 1 - (k + 1) = m - k by omega]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hm_sum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 - t) ^ k * t ^ (m - k) = 1 := by
      have h := add_pow (1 - t) t m
      have h1 : (1 - t + t) ^ m = 1 := by norm_num
      rw [h1] at h
      trans (∑ k ∈ Finset.range (m + 1), (1 - t) ^ k * t ^ (m - k) * (m.choose k : ℝ))
      · refine Finset.sum_congr rfl fun k _ => by ring
      · exact h.symm
    rw [hm_sum, mul_one]
  have h2 :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j) = 1 - t := by
    have hrew : ∀ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j) =
          (n : ℝ)⁻¹ * ((n.choose j : ℝ) * (j : ℝ) * (1 - t) ^ j * t ^ (n - j)) := fun j _ => by
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hmoment_j]
    field_simp [hn_pos.ne']
  have h1 :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j) = t := by
    have hadd :
        (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j)) +
        (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j)) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j) +
            (n.choose j : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j) =
          (n.choose j : ℝ) * (1 - t) ^ j * t ^ (n - j) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hnj : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hjn
        have hfrac : (((n - j : ℕ) : ℝ) / (n : ℝ)) + ((j : ℝ) / (n : ℝ)) = 1 := by
          rw [← add_div, hnj, div_self hn_pos.ne']
        calc _ = (n.choose j : ℝ) * ((((n - j : ℕ) : ℝ) / (n : ℝ)) + ((j : ℝ) / (n : ℝ))) *
              (1 - t) ^ j * t ^ (n - j) := by ring
          _ = (n.choose j : ℝ) * (1 - t) ^ j * t ^ (n - j) := by rw [hfrac, mul_one]
      rw [Finset.sum_congr rfl hcomb, hsum1]
    linarith
  exact ⟨h1, h2⟩

/-- **Infinite-Family Resolution (All Permutation Matrices, All Orders `n ≥ 1`, All `t ∈ [0, 1]`):**
Lih-Wang permanent convexity holds unconditionally for every permutation matrix of every order
over the entire unit interval `[0, 1]`. -/
theorem lihWang_permMatrix {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • JMat n + (1 - t) • σ.permMatrix ℝ).permanent ≤
      t * (JMat n).permanent + (1 - t) * (σ.permMatrix ℝ).permanent := by
  have hperm_one : (σ.permMatrix ℝ).permanent = 1 := by
    have h := permanent_convexComb_JMat_permMatrix σ 0
    simpa [Matrix.permanent_one] using h
  rw [permanent_convexComb_JMat_permMatrix, permanent_convexComb_JMat_one, hperm_one,
    permanent_JMat, mul_one]
  let a : ℕ → ℝ := fun k => ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k)
  have ha0 : a 0 = (n.factorial : ℝ) / (n : ℝ) ^ n := by simp [a]
  have han : a n = 1 := by simp [a]
  obtain ⟨hm1, hm2⟩ := bernstein_moments hn t
  calc ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * a j * (1 - t) ^ j * t ^ (n - j)
      ≤ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) *
            ((((n - j : ℕ) : ℝ) / (n : ℝ)) * a 0 + ((j : ℝ) / (n : ℝ)) * a n) *
            (1 - t) ^ j * t ^ (n - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle := coeff_le_linear_interp hn j hjn
        have hfac : 0 ≤ (n.choose j : ℝ) * (1 - t) ^ j * t ^ (n - j) := by
          have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
          positivity
        nlinarith
    _ = a 0 * (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j)) +
        a n * (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - t) ^ j * t ^ (n - j)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = t * ((n.factorial : ℝ) / (n : ℝ) ^ n) + (1 - t) := by
        rw [hm1, hm2, ha0, han]; ring

/-- Bernstein second-derivative nonnegativity: `s ↦ (s • JMat n + (1 - s) • 1).permanent` is
convex on `[0, 1]` for every `n ≥ 1`. -/
theorem convexOn_permanent_JMat_one {n : ℕ} (hn : 0 < n) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun s : ℝ => (s • JMat n + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℝ)).permanent) := by
  let a : ℕ → ℝ := fun k => ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k)
  let f : ℝ → ℝ := fun s =>
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j * (1 - s) ^ j * s ^ (n - j)
  have hf_eq : (fun s : ℝ => (s • JMat n + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℝ)).permanent) = f := by
    funext s; exact permanent_convexComb_JMat_one n s
  rw [hf_eq]
  -- Express f'' via explicit Bernstein second derivative formula and apply convexOn_of_deriv2_nonneg
  by_cases hn1 : n = 1
  · subst hn1
    have hlin : f = fun _ => (1 : ℝ) := by
      funext s; simp [f, a, Finset.sum_range_succ]
    rw [hlin]
    exact convexOn_const 1 (convex_Icc 0 1)
  have hn2 : 2 ≤ n := by omega
  let m : ℕ := n - 2
  have hnm : n = m + 2 := by omega
  -- Explicit first derivative f' and second derivative f''
  let f1 : ℝ → ℝ := fun s =>
    (n : ℝ) * ∑ j ∈ Finset.range n,
      ((n - 1).choose j : ℝ) * (a j - a (j + 1)) * (1 - s) ^ j * s ^ (n - 1 - j)
  let f2 : ℝ → ℝ := fun s =>
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n - 1),
      ((n - 2).choose j : ℝ) * (a j - 2 * a (j + 1) + a (j + 2)) *
        (1 - s) ^ j * s ^ (n - 2 - j)
  have hbern_deriv : ∀ (k : ℕ) (c : ℕ → ℝ) (s : ℝ),
      HasDerivAt
        (fun x : ℝ => ∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℝ) * c j * (1 - x) ^ j * x ^ (k + 1 - j))
        (((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (c j - c (j + 1)) * (1 - s) ^ j * s ^ (k - j)) s := by
    intro k c s
    have hterm : ∀ j ∈ Finset.range (k + 2),
        HasDerivAt
          (fun x : ℝ => ((k + 1).choose j : ℝ) * c j * (1 - x) ^ j * x ^ (k + 1 - j))
          (((k + 1).choose j : ℝ) * c j *
            (-(j : ℝ) * (1 - s) ^ (j - 1) * s ^ (k + 1 - j) +
              (1 - s) ^ j * (((k + 1 - j : ℕ) : ℝ) * s ^ (k + 1 - j - 1)))) s := by
      intro j _
      have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ j)
          ((j : ℝ) * (1 - s) ^ (j - 1) * (-1)) s := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
          (hasDerivAt_id s).const_sub (1 : ℝ)
        exact (hasDerivAt_pow j (1 - s)).comp s hsub
      have h2 : HasDerivAt (fun x : ℝ => x ^ (k + 1 - j))
          (((k + 1 - j : ℕ) : ℝ) * s ^ (k + 1 - j - 1)) s := hasDerivAt_pow (k + 1 - j) s
      have h3 := (h1.mul h2).const_mul (((k + 1).choose j : ℝ) * c j)
      refine h3.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring) |>.congr_deriv ?_
      ring
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    -- Split the sum into the negative-j part (shifted by j+1) and positive-(k+1-j) part
    have hsplit :
        ∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℝ) * c j *
            (-(j : ℝ) * (1 - s) ^ (j - 1) * s ^ (k + 1 - j) +
              (1 - s) ^ j * (((k + 1 - j : ℕ) : ℝ) * s ^ (k + 1 - j - 1))) =
        (∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℝ) * c j * (1 - s) ^ j *
            (((k + 1 - j : ℕ) : ℝ) * s ^ (k + 1 - j - 1))) -
        (∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℝ) * c j * (j : ℝ) * (1 - s) ^ (j - 1) * s ^ (k + 1 - j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hpart1 :
        ∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℝ) * c j * (1 - s) ^ j *
            (((k + 1 - j : ℕ) : ℝ) * s ^ (k + 1 - j - 1)) =
        ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * c j * (1 - s) ^ j * s ^ (k - j) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hch : (k + 1).choose j * (k + 1 - j) = (k + 1) * k.choose j := by
        rw [← Nat.choose_mul_succ_eq k j, Nat.mul_comm]
      have hchR : ((k + 1).choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by exact_mod_cast hch
      rw [show k + 1 - j - 1 = k - j by omega]
      calc ((k + 1).choose j : ℝ) * c j * (1 - s) ^ j *
              (((k + 1 - j : ℕ) : ℝ) * s ^ (k - j))
          = (((k + 1).choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ)) *
              (c j * (1 - s) ^ j * s ^ (k - j)) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) *
              (c j * (1 - s) ^ j * s ^ (k - j)) := by rw [hchR]
        _ = ((k + 1 : ℕ) : ℝ) * ((k.choose j : ℝ) * c j * (1 - s) ^ j * s ^ (k - j)) := by ring
    have hpart2 :
        ∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℝ) * c j * (j : ℝ) * (1 - s) ^ (j - 1) * s ^ (k + 1 - j) =
        ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * c (j + 1) * (1 - s) ^ j * s ^ (k - j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hch : (k + 1).choose (j + 1) * (j + 1) = (k + 1) * k.choose j :=
        (Nat.add_one_mul_choose_eq k j).symm
      have hchR : ((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by exact_mod_cast hch
      rw [show j + 1 - 1 = j by omega, show k + 1 - (j + 1) = k - j by omega]
      calc ((k + 1).choose (j + 1) : ℝ) * c (j + 1) * ((j + 1 : ℕ) : ℝ) *
              (1 - s) ^ j * s ^ (k - j)
          = (((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (c (j + 1) * (1 - s) ^ j * s ^ (k - j)) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) *
              (c (j + 1) * (1 - s) ^ j * s ^ (k - j)) := by rw [hchR]
        _ = ((k + 1 : ℕ) : ℝ) *
              ((k.choose j : ℝ) * c (j + 1) * (1 - s) ^ j * s ^ (k - j)) := by ring
    rw [hpart1, hpart2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hf1_deriv : ∀ s : ℝ, HasDerivAt f (f1 s) s := by
    intro s
    have h := hbern_deriv (m + 1) a s
    simpa only [f, f1, hnm, show m + 2 - 1 = m + 1 by omega] using h
  have hf2_deriv : ∀ s : ℝ, HasDerivAt f1 (f2 s) s := by
    intro s
    have h := (hbern_deriv m (fun j => a j - a (j + 1)) s).const_mul (n : ℝ)
    have h1 : (fun x : ℝ => (n : ℝ) * ∑ j ∈ Finset.range (m + 2),
        ((m + 1).choose j : ℝ) * (a j - a (j + 1)) * (1 - x) ^ j * x ^ (m + 1 - j)) = f1 := by
      funext x
      simp only [f1, hnm, show m + 2 - 1 = m + 1 by omega]
    rw [h1] at h
    refine h.congr_deriv ?_
    simp only [f2, hnm, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hderiv_f : deriv f = f1 := funext fun s => (hf1_deriv s).deriv
  have hderiv2_f : deriv (deriv f) = f2 := by
    rw [hderiv_f]
    exact funext fun s => (hf2_deriv s).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    (fun s _ => (hf1_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => (hf1_deriv s).differentiableAt.differentiableWithinAt)
    (fun s _ => by rw [hderiv_f]; exact (hf2_deriv s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  change 0 ≤ deriv (deriv f) s
  rw [hderiv2_f]
  dsimp only [f2]
  have hs0 : 0 ≤ s := hs.1.le
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => ?_)
  have hjn : j + 2 ≤ n := by
    have h1 := Finset.mem_range.mp hj
    omega
  have hsec := coeff_sec_diff_nonneg hn j hjn
  have hterm_nonneg : 0 ≤ a j - 2 * a (j + 1) + a (j + 2) := by linarith
  positivity

/-- **Infinite-Family Resolution (Ray Mixtures `(1 - α) • P_σ + α • J_n`):**
For every `n ≥ 1`, every permutation `σ`, every `α ∈ [0, 1]`, and every `t ∈ [0, 1]`, the
Lih-Wang inequality holds unconditionally for `A = (1 - α) • σ.permMatrix ℝ + α • JMat n`. -/
theorem lihWang_permMatrix_JMat_mixture {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let A := (1 - α) • σ.permMatrix ℝ + α • JMat n
    (t • JMat n + (1 - t) • A).permanent ≤
      t * (JMat n).permanent + (1 - t) * A.permanent := by
  intro A
  have hA_eq : A = α • JMat n + (1 - α) • σ.permMatrix ℝ := by
    dsimp only [A]; rw [add_comm]
  have hcomb_eq : t • JMat n + (1 - t) • A =
      (t + (1 - t) * α) • JMat n + (1 - (t + (1 - t) * α)) • σ.permMatrix ℝ := by
    rw [hA_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 2
    ring
  rw [hcomb_eq, hA_eq, permanent_convexComb_JMat_permMatrix,
    permanent_convexComb_JMat_permMatrix]
  have hconv := (convexOn_permanent_JMat_one hn).2
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    (show α ∈ Set.Icc (0 : ℝ) 1 from ⟨hα0, hα1⟩)
    ht0 (sub_nonneg.mpr ht1) (by ring)
  dsimp only at hconv
  simp only [one_smul, sub_self, zero_smul, add_zero, smul_eq_mul, mul_one] at hconv
  exact hconv

/-! ### 3. Order-3 Closed-Form Birkhoff Decomposition, Schur SOS, Van der Waerden & Lih-Wang -/

/-- Exact Frobenius squared norm of a `3 × 3` real matrix. -/
def frobSq3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

/-- Closed-form `3 × 3` permanent as an explicit 6-term sum. -/
theorem permanent_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.permanent =
      A 0 0 * A 1 1 * A 2 2 + A 1 0 * A 2 1 * A 0 2 + A 2 0 * A 0 1 * A 1 2 +
      A 0 0 * A 2 1 * A 1 2 + A 1 0 * A 0 1 * A 2 2 + A 2 0 * A 1 1 * A 0 2 := by
  unfold Matrix.permanent
  have hall : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
       Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 2} := by
    decide
  rw [hall]
  have hne :
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ Equiv.swap 1 2 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ Equiv.swap 0 1 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ Equiv.swap 0 2 ∧
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) ≠ Equiv.swap 1 2 ∧
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) ≠ Equiv.swap 0 1 ∧
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) ≠ Equiv.swap 0 2 ∧
      (Equiv.swap (1 : Fin 3) 2) ≠ Equiv.swap 0 1 ∧
      (Equiv.swap (1 : Fin 3) 2) ≠ Equiv.swap 0 2 ∧
      (Equiv.swap (0 : Fin 3) 1) ≠ Equiv.swap 0 2 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton, hne, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Fin.prod_univ_three]
  have hev :
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0 = 1) ∧
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 1 = 2) ∧
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 2 = 0) ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 0 = 2) ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 1 = 0) ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 2 = 1) ∧
      ((Equiv.swap (1 : Fin 3) 2) 0 = 0) ∧
      ((Equiv.swap (1 : Fin 3) 2) 1 = 2) ∧
      ((Equiv.swap (1 : Fin 3) 2) 2 = 1) ∧
      ((Equiv.swap (0 : Fin 3) 1) 0 = 1) ∧
      ((Equiv.swap (0 : Fin 3) 1) 1 = 0) ∧
      ((Equiv.swap (0 : Fin 3) 1) 2 = 2) ∧
      ((Equiv.swap (0 : Fin 3) 2) 0 = 2) ∧
      ((Equiv.swap (0 : Fin 3) 2) 1 = 1) ∧
      ((Equiv.swap (0 : Fin 3) 2) 2 = 0) := by decide
  simp only [Equiv.Perm.one_apply, hev]
  ring

/-- **Closed-Form `3 × 3` Birkhoff Decomposition:** Every `3 × 3` doubly stochastic matrix can be
explicitly decomposed into nonnegative weights `λ₀, λ₁, λ₂` (even permutations) and `μ₀, μ₁, μ₂`
(odd permutations) summing to `1`. -/
theorem birkhoff_decomp_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    ∃ (l0 l1 l2 m0 m1 m2 : ℝ),
      0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ m0 ∧ 0 ≤ m1 ∧ 0 ≤ m2 ∧
      l0 + l1 + l2 + m0 + m1 + m2 = 1 ∧
      A 0 0 = l0 + m0 ∧ A 0 1 = l1 + m1 ∧ A 0 2 = l2 + m2 ∧
      A 1 0 = l2 + m1 ∧ A 1 1 = l0 + m2 ∧ A 1 2 = l1 + m0 ∧
      A 2 0 = l1 + m2 ∧ A 2 1 = l2 + m0 ∧ A 2 2 = l0 + m1 := by
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => nonneg_of_mem_doublyStochastic hA
  have hr0 : A 0 0 + A 0 1 + A 0 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 0
  have hr1 : A 1 0 + A 1 1 + A 1 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 1
  have hr2 : A 2 0 + A 2 1 + A 2 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 2
  have hc0 : A 0 0 + A 1 0 + A 2 0 = 1 := by
    simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA 0
  have hc1 : A 0 1 + A 1 1 + A 2 1 = 1 := by
    simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA 1
  have hc2 : A 0 2 + A 1 2 + A 2 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA 2
  let t : ℝ := min (A 0 0) (min (A 1 1) (A 2 2))
  have ht0 : 0 ≤ t := le_min (hnn 0 0) (le_min (hnn 1 1) (hnn 2 2))
  have ht_00 : t ≤ A 0 0 := min_le_left _ _
  have ht_11 : t ≤ A 1 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_22 : t ≤ A 2 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hl1 : 0 ≤ t + A 0 1 - A 2 2 := by
    dsimp only [t]
    rcases le_total (A 1 1) (A 2 2) with h12 | h21
    · rw [min_eq_left h12]
      rcases le_total (A 0 0) (A 1 1) with h01 | h10
      · rw [min_eq_left h01]; linarith [hnn 1 2]
      · rw [min_eq_right h10]; linarith [hnn 2 0]
    · rw [min_eq_right h21]
      rcases le_total (A 0 0) (A 2 2) with h02 | h20
      · rw [min_eq_left h02]; linarith [hnn 1 2]
      · rw [min_eq_right h20]; linarith [hnn 0 1]
  have hl2 : 0 ≤ t + A 0 2 - A 1 1 := by
    dsimp only [t]
    rcases le_total (A 1 1) (A 2 2) with h12 | h21
    · rw [min_eq_left h12]
      rcases le_total (A 0 0) (A 1 1) with h01 | h10
      · rw [min_eq_left h01]; linarith [hnn 2 1]
      · rw [min_eq_right h10]; linarith [hnn 0 2]
    · rw [min_eq_right h21]
      rcases le_total (A 0 0) (A 2 2) with h02 | h20
      · rw [min_eq_left h02]; linarith [hnn 2 1]
      · rw [min_eq_right h20]; linarith [hnn 1 0]
  refine ⟨t, t + A 0 1 - A 2 2, t + A 0 2 - A 1 1, A 0 0 - t, A 2 2 - t, A 1 1 - t,
    ht0, hl1, hl2, sub_nonneg.mpr ht_00, sub_nonneg.mpr ht_22, sub_nonneg.mpr ht_11,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- Degree-3 Schur inequality: `x(x - y)(x - z) + y(y - x)(y - z) + z(z - x)(z - y) ≥ 0`
for all `x, y, z ≥ 0`. -/
theorem schur_ineq_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
  have hord : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ b → b ≤ c →
      0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
    intro a b c ha hb _ hab hbc
    have hrew :
        a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) =
          a * (b - a) * (c - a) + (c - b) * (c * (c - a) - b * (b - a)) := by ring
    rw [hrew]
    have h1 : 0 ≤ a * (b - a) * (c - a) := by
      have : 0 ≤ b - a := sub_nonneg.mpr hab
      have : 0 ≤ c - a := sub_nonneg.mpr (hab.trans hbc)
      positivity
    have h2 : 0 ≤ (c - b) * (c * (c - a) - b * (b - a)) := by
      have hcb : 0 ≤ c - b := sub_nonneg.mpr hbc
      have hdiff : b * (b - a) ≤ c * (c - a) := by nlinarith
      exact mul_nonneg hcb (sub_nonneg.mpr hdiff)
    linarith
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact hord x y z hx hy hz hxy hyz
    · rcases le_total x z with hxz | hzx
      · have h := hord x z y hx hz hy hxz hzy; linarith
      · have h := hord z x y hz hx hy hzx hxy; linarith
  · rcases le_total x z with hxz | hzx
    · have h := hord y x z hy hx hz hyx hxz; linarith
    · rcases le_total y z with hyz | hzy
      · have h := hord y z x hy hz hx hyz hzx; linarith
      · have h := hord z y x hz hy hx hzy hyx; linarith

/-- **Exact Order-3 Master Algebraic Identity:**
For every `3 × 3` doubly stochastic matrix `A` and every `t : ℝ`,
`t * per(J_3) + (1 - t) * per(A) - per(t J_3 + (1 - t) A) =
  t * (1 - t) * ((2 - t) * per(A) + (2 - 4 * t) / 9 - (3 + ‖A‖_F^2) * (1 - t) / 6)`. -/
theorem lihWang_three_master_identity {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) (t : ℝ) :
    t * (JMat 3).permanent + (1 - t) * A.permanent - (t • JMat 3 + (1 - t) • A).permanent =
      t * (1 - t) * ((2 - t) * A.permanent + (2 - 4 * t) / 9 -
        (3 + frobSq3 A) * (1 - t) / 6) := by
  have hr0 : A 0 0 + A 0 1 + A 0 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 0
  have hr1 : A 1 0 + A 1 1 + A 1 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 1
  have hr2 : A 2 0 + A 2 1 + A 2 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 2
  have hc0 : A 0 0 + A 1 0 + A 2 0 = 1 := by
    simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA 0
  have hc1 : A 0 1 + A 1 1 + A 2 1 = 1 := by
    simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA 1
  have hc2 : A 0 2 + A 1 2 + A 2 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hA 2
  have hJ3 : (JMat 3).permanent = 2 / 9 := by
    rw [permanent_JMat]; norm_num
  rw [hJ3, permanent_fin_three A, permanent_fin_three (t • JMat 3 + (1 - t) • A)]
  simp only [frobSq3, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    JMat, Matrix.of_apply, Nat.cast_ofNat]
  -- Eliminate A 0 2, A 1 2, A 2 0, A 2 1, A 2 2 via row/column sum identities
  have e02 : A 0 2 = 1 - A 0 0 - A 0 1 := by linarith
  have e12 : A 1 2 = 1 - A 1 0 - A 1 1 := by linarith
  have e20 : A 2 0 = 1 - A 0 0 - A 1 0 := by linarith
  have e21 : A 2 1 = 1 - A 0 1 - A 1 1 := by linarith
  have e22 : A 2 2 = A 0 0 + A 0 1 + A 1 0 + A 1 1 - 1 := by linarith
  rw [e02, e12, e20, e21, e22]
  ring

/-- **Sharp Order-3 Schur-Cauchy-Schwarz Permanent Inequality:**
For every `3 × 3` doubly stochastic matrix `A`, `3 + ‖A‖_F^2 ≤ 18 * A.permanent`. -/
theorem eighteen_permanent_ge_three_add_frobSq {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    3 + frobSq3 A ≤ 18 * A.permanent := by
  obtain ⟨l0, l1, l2, m0, m1, m2, hl0, hl1, hl2, hm0, hm1, hm2, hsum,
    h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := birkhoff_decomp_three hA
  have hS1 := schur_ineq_three hl0 hl1 hl2
  have hS2 := schur_ineq_three hm0 hm1 hm2
  have hs_nonneg : 0 ≤ l0 + l1 + l2 := by linarith
  have hr_nonneg : 0 ≤ m0 + m1 + m2 := by linarith
  have hcs1 : 0 ≤ (l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l2 - l0) ^ 2 := by positivity
  have hcs2 : 0 ≤ (m0 - m1) ^ 2 + (m1 - m2) ^ 2 + (m2 - m0) ^ 2 := by positivity
  have hid :
      18 * A.permanent - 3 - frobSq3 A =
        12 * (l0 * (l0 - l1) * (l0 - l2) + l1 * (l1 - l0) * (l1 - l2) +
              l2 * (l2 - l0) * (l2 - l1)) +
        12 * (m0 * (m0 - m1) * (m0 - m2) + m1 * (m1 - m0) * (m1 - m2) +
              m2 * (m2 - m0) * (m2 - m1)) +
        2 * (m0 + m1 + m2) * ((l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l2 - l0) ^ 2) +
        2 * (l0 + l1 + l2) * ((m0 - m1) ^ 2 + (m1 - m2) ^ 2 + (m2 - m0) ^ 2) +
        (1 - (l0 + l1 + l2 + m0 + m1 + m2)) * 0 := by
    rw [permanent_fin_three A]
    simp only [frobSq3, Fin.sum_univ_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    have hsum1 : l0 + l1 + l2 + m0 + m1 + m2 = 1 := hsum
    -- Substitute 1 = (l0+l1+l2+m0+m1+m2) homogeneously via linear_combination / nlinarith
    have hhom :
        18 * ((l0 + m0) * (l0 + m2) * (l0 + m1) + (l2 + m1) * (l2 + m0) * (l2 + m2) +
              (l1 + m2) * (l1 + m1) * (l1 + m0) + (l0 + m0) * (l2 + m0) * (l1 + m0) +
              (l2 + m1) * (l1 + m1) * (l0 + m1) + (l1 + m2) * (l0 + m2) * (l2 + m2)) -
          3 * (l0 + l1 + l2 + m0 + m1 + m2) ^ 3 -
          ((l0 + m0) ^ 2 + (l1 + m1) ^ 2 + (l2 + m2) ^ 2 +
           (l2 + m1) ^ 2 + (l0 + m2) ^ 2 + (l1 + m0) ^ 2 +
           (l1 + m2) ^ 2 + (l2 + m0) ^ 2 + (l0 + m1) ^ 2) *
            (l0 + l1 + l2 + m0 + m1 + m2) =
        12 * (l0 * (l0 - l1) * (l0 - l2) + l1 * (l1 - l0) * (l1 - l2) +
              l2 * (l2 - l0) * (l2 - l1)) +
        12 * (m0 * (m0 - m1) * (m0 - m2) + m1 * (m1 - m0) * (m1 - m2) +
              m2 * (m2 - m0) * (m2 - m1)) +
        2 * (m0 + m1 + m2) * ((l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l2 - l0) ^ 2) +
        2 * (l0 + l1 + l2) * ((m0 - m1) ^ 2 + (m1 - m2) ^ 2 + (m2 - m0) ^ 2) := by ring
    rw [hsum1] at hhom
    linarith
  have hnonneg :
      0 ≤ 12 * (l0 * (l0 - l1) * (l0 - l2) + l1 * (l1 - l0) * (l1 - l2) +
                l2 * (l2 - l0) * (l2 - l1)) +
          12 * (m0 * (m0 - m1) * (m0 - m2) + m1 * (m1 - m0) * (m1 - m2) +
                m2 * (m2 - m0) * (m2 - m1)) +
          2 * (m0 + m1 + m2) * ((l0 - l1) ^ 2 + (l1 - l2) ^ 2 + (l2 - l0) ^ 2) +
          2 * (l0 + l1 + l2) * ((m0 - m1) ^ 2 + (m1 - m2) ^ 2 + (m2 - m0) ^ 2) := by
    nlinarith
  linarith

/-- **Van der Waerden's Theorem at Order `n = 3`:** Every `3 × 3` doubly stochastic matrix has
permanent at least `2 / 9 = (JMat 3).permanent`. -/
theorem van_der_waerden_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    (JMat 3).permanent ≤ A.permanent := by
  have hJ3 : (JMat 3).permanent = 2 / 9 := by rw [permanent_JMat]; norm_num
  have h18 := eighteen_permanent_ge_three_add_frobSq hA
  have hfrob1 : 1 ≤ frobSq3 A := by
    have hr0 : A 0 0 + A 0 1 + A 0 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 0
    have hr1 : A 1 0 + A 1 1 + A 1 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 1
    have hr2 : A 2 0 + A 2 1 + A 2 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hA 2
    have hcs : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have h0 := hcs (A 0 0) (A 0 1) (A 0 2)
    have h1 := hcs (A 1 0) (A 1 1) (A 1 2)
    have h2 := hcs (A 2 0) (A 2 1) (A 2 2)
    rw [hr0] at h0
    rw [hr1] at h1
    rw [hr2] at h2
    simp only [frobSq3, Fin.sum_univ_three]
    linarith
  rw [hJ3]
  linarith

/-- **Complete Unconditional Resolution of Lih-Wang at Order `n = 3`:**
For every `3 × 3` doubly stochastic matrix `A` and every `t ∈ [1 / 2, 1]`,
`(t • JMat 3 + (1 - t) • A).permanent ≤ t * (JMat 3).permanent + (1 - t) * A.permanent`. -/
theorem lihWang_three {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin 3))
    {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (t • JMat 3 + (1 - t) • A).permanent ≤
      t * (JMat 3).permanent + (1 - t) * A.permanent := by
  have hid := lihWang_three_master_identity hA t
  have hvdw := van_der_waerden_three hA
  have hJ3 : (JMat 3).permanent = 2 / 9 := by rw [permanent_JMat]; norm_num
  rw [hJ3] at hvdw
  have h18 := eighteen_permanent_ge_three_add_frobSq hA
  have ht_half : 1 / 2 ≤ t := ht.1
  have ht_one : t ≤ 1 := ht.2
  have hlin :
      (2 - t) * A.permanent + (2 - 4 * t) / 9 - (3 + frobSq3 A) * (1 - t) / 6 =
        (2 * t - 1) * (A.permanent - 2 / 9) +
          (1 - t) / 6 * (18 * A.permanent - 3 - frobSq3 A) := by ring
  have hfac_nonneg : 0 ≤ (2 - t) * A.permanent + (2 - 4 * t) / 9 -
      (3 + frobSq3 A) * (1 - t) / 6 := by
    rw [hlin]
    have h1 : 0 ≤ (2 * t - 1) * (A.permanent - 2 / 9) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - t) / 6 * (18 * A.permanent - 3 - frobSq3 A) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have ht1t : 0 ≤ t * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have hdiff : 0 ≤ t * (JMat 3).permanent + (1 - t) * A.permanent -
      (t • JMat 3 + (1 - t) • A).permanent := by
    rw [hid]
    exact mul_nonneg ht1t hfac_nonneg
  linarith

/-! ### 4. Exact Sharpness of the `t = 1 / 2` Threshold -/

/-- The `3 × 3` doubly stochastic sharpness matrix `A = (1/2) • (I + P_cycle)`. -/
noncomputable def sharpWitnessThree : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 / 2 : ℝ), 1 / 2, 0;
     0, 1 / 2, 1 / 2;
     1 / 2, 0, 1 / 2]

/-- `sharpWitnessThree` is doubly stochastic. -/
theorem sharpWitnessThree_mem_doublyStochastic :
    sharpWitnessThree ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [sharpWitnessThree]
  · fin_cases i <;> simp [sharpWitnessThree, Fin.sum_univ_three] <;> norm_num
  · fin_cases j <;> simp [sharpWitnessThree, Fin.sum_univ_three] <;> norm_num

/-- Exact closed-form gap on `sharpWitnessThree`: `t*(1 - t)*(2*t - 1)/36`. -/
theorem lihWang_three_sharp_witness_identity (t : ℝ) :
    t * (JMat 3).permanent + (1 - t) * sharpWitnessThree.permanent -
        (t • JMat 3 + (1 - t) • sharpWitnessThree).permanent =
      t * (1 - t) * (2 * t - 1) / 36 := by
  have hid := lihWang_three_master_identity sharpWitnessThree_mem_doublyStochastic t
  have hp : sharpWitnessThree.permanent = 1 / 4 := by
    rw [permanent_fin_three]
    simp [sharpWitnessThree]
    norm_num
  have hf : frobSq3 sharpWitnessThree = 3 / 2 := by
    simp [frobSq3, sharpWitnessThree, Fin.sum_univ_three]
    norm_num
  rw [hid, hp, hf]
  ring

/-- **Exact Sharpness of `t = 1 / 2`:** For every `t ∈ (0, 1 / 2)`, the Lih-Wang inequality
strictly fails for `sharpWitnessThree ∈ doublyStochastic ℝ (Fin 3)`. -/
theorem lihWang_fails_below_half {t : ℝ} (ht0 : 0 < t) (ht_half : t < 1 / 2) :
    ∃ A ∈ doublyStochastic ℝ (Fin 3),
      t * (JMat 3).permanent + (1 - t) * A.permanent <
        (t • JMat 3 + (1 - t) • A).permanent := by
  refine ⟨sharpWitnessThree, sharpWitnessThree_mem_doublyStochastic, ?_⟩
  have h := lihWang_three_sharp_witness_identity t
  have hneg : t * (1 - t) * (2 * t - 1) / 36 < 0 := by
    have h1 : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have h2 : 2 * t - 1 < 0 := by linarith
    nlinarith
  linarith

end LihWang.Track15
