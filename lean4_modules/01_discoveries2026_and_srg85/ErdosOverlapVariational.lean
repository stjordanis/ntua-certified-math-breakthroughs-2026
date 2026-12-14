/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tier 2 Machine-Checked Variational Duality Framework for Erdős Problem #36 (Minimum Overlap)

Formalizes the exact discrete and continuous variational lower-bound duality machinery
underlying the Minimum Overlap Problem (`Erdos36`, `FormalConjectures/ErdosProblems/36.lean`):

1. **Verbatim `Erdos36` Definitions**: `Overlap`, `MaxOverlap`, `M`, `MinOverlapQuotient`.
2. **Exact Combinatorial Moment Identities**:
   - Reindexing identity (`sum_overlap_mul_eq_double_sum`),
   - Total mass (`sum_overlap_eq_sq`),
   - **Moser's Exact Centered Second-Moment Identity** (`moser_second_moment_identity`):
     for every balanced partition `A ⊔ B = {1, ..., 2n}`,
     $$\sum_{k = -2n}^{2n} (k - 2c)^2 \cdot \mathrm{Overlap}(A, B, k)
       = \frac{n^2 (4n^2 - 1)}{6} - 2 n^2 c^2 \le \frac{n^2 (4n^2 - 1)}{6}.$$
3. **Discrete Fourier Overlap Inequality** (`discrete_fourier_cosine_bound`):
   for every real frequency `ω`,
   $$\sum_{k = -2n}^{2n} \cos(\omega k) \cdot \mathrm{Overlap}(A, B, k)
     \le \frac{C_n(\omega)^2 + S_n(\omega)^2}{4}.$$
4. **Discrete & Continuous Variational Dual Master Theorems**:
   - `discrete_overlap_variational_dual_master`: exact soundness of combined moment + Fourier
     dual multiplier certificates for all balanced partitions `A ⊔ B = {1, ..., 2n}`.
   - `continuous_overlap_variational_dual_master` & `continuous_overlap_moser_sqrt2_bound`:
     exact continuous dual soundness and `μ ≥ 1 / (2 √2)` lower bound for measurable overlap
     profiles `M_f : [-2, 2] → ℝ`.
5. **Concrete Machine-Checked Lower Bounds on `Erdos36.M` and `MinOverlapQuotient`**:
   - Exact finite Moser inequality (`moser_finite_explicit_bound`) via cubic antiderivative,
   - `moser_sqrt2_liminf_bound`: `(1 : ℝ) / (2 * √2) ≤ liminf MinOverlapQuotient`,
   - `exact_rational_dual_witness_485_1372`: `(485 : ℝ) / 1372 ≤ liminf MinOverlapQuotient`,
   - Direct closures of Erdős (1955) `1/4`, Scherk (1955) `1 - 1/√2`, and
     Świerczkowski (1958) `(4 - √6) / 5`!

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms.
-/

set_option linter.style.longLine false

namespace Discoveries2026.ErdosOverlapVariational

open Filter Finset MeasureTheory Real
open scoped Topology

/-! ## Section 1: Verbatim `Erdos36` Definitions & Basic API -/

/-- Number of solutions to `a - b = k` with `a ∈ A`, `b ∈ B` (verbatim from `ErdosProblems/36.lean`). -/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A ×ˢ B).filter fun p => p.1 - p.2 = k).card

/-- Maximum overlap over all integer shifts `k` (verbatim from `ErdosProblems/36.lean`). -/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ :=
  iSup <| Overlap A B

/-- Minimum possible `MaxOverlap` over balanced partitions of `{1, ..., 2n}` (verbatim). -/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/-- The minimum overlap quotient `M(N) / N` (verbatim from `ErdosProblems/36.lean`). -/
noncomputable def MinOverlapQuotient (N : ℕ) : ℝ :=
  (M N : ℝ) / N

lemma overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    exact Prod.ext h (by omega)

lemma bddAbove_range_overlap (A B : Finset ℤ) : BddAbove (Set.range (Overlap A B)) := by
  refine ⟨A.card, ?_⟩
  rintro x ⟨k, rfl⟩
  exact overlap_le_card_left A B k

lemma overlap_le_maxOverlap (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ MaxOverlap A B :=
  le_ciSup (bddAbove_range_overlap A B) k

lemma maxOverlap_le_card_left (A B : Finset ℤ) : MaxOverlap A B ≤ A.card :=
  ciSup_le fun k => overlap_le_card_left A B k

/-- Every valid balanced partition of `{1, ..., 2n}` has `A.card = n` and `B.card = n`. -/
lemma card_eq_of_partition {n : ℕ} {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hsame : A.card = B.card) :
    A.card = n ∧ B.card = n := by
  have hsum : A.card + B.card = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Int.card_Icc]
    omega
  omega

/-- The standard partition `{1..n} ⊔ {n+1..2n}` witnesses nonemptiness of the feasible set for `M n`. -/
lemma M_set_nonempty (n : ℕ) :
    {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B)
      (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_same_card : A.card = B.card)}.Nonempty := by
  let A := Finset.Icc (1 : ℤ) n
  let B := Finset.Icc ((n : ℤ) + 1) (2 * n)
  refine ⟨MaxOverlap A B, A, B, ?_, ?_, ?_, rfl⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_Icc] at hxA hxB
    omega
  · ext x
    simp only [A, B, Finset.mem_union, Finset.mem_Icc]
    omega
  · simp only [A, B, Int.card_Icc]
    omega

/-- There exists an optimal balanced partition achieving `MaxOverlap A B = M n`. -/
lemma exists_partition_achieving_M (n : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧
      A.card = B.card ∧ MaxOverlap A B = M n := by
  have hmem := Nat.sInf_mem (M_set_nonempty n)
  obtain ⟨A, B, hd, hu, hs, hEq⟩ := hmem
  exact ⟨A, B, hd, hu, hs, hEq⟩

lemma M_le_n (n : ℕ) : M n ≤ n := by
  obtain ⟨A, B, hd, hu, hs, hEq⟩ := exists_partition_achieving_M n
  have hcard := (card_eq_of_partition hd hu hs).1
  rw [← hEq, ← hcard]
  exact maxOverlap_le_card_left A B

/-- If `A` and `B` are disjoint, the zero-shift overlap vanishes. -/
lemma overlap_zero_of_disjoint {A B : Finset ℤ} (hdisj : Disjoint A B) :
    Overlap A B 0 = 0 := by
  rw [Overlap, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ hab hsub
  have hab' := Finset.mem_product.mp hab
  have heq : a = b := by omega
  subst heq
  exact Finset.disjoint_left.mp hdisj hab'.1 hab'.2

/-! ## Section 2: Exact Reindexing, Moment Identities & Discrete Fourier Bound -/

/-- Exact reindexing identity: summing `φ(k) * Overlap A B k` over `k ∈ [-2n, 2n]` equals the
double sum `∑_{a ∈ A} ∑_{b ∈ B} φ(a - b)`. -/
theorem sum_overlap_mul_eq_double_sum {n : ℕ} {A B : Finset ℤ}
    (hA : A ⊆ Finset.Icc (1 : ℤ) (2 * n)) (hB : B ⊆ Finset.Icc (1 : ℤ) (2 * n))
    (φ : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), φ k * (Overlap A B k : ℝ) =
      ∑ a ∈ A, ∑ b ∈ B, φ (a - b) := by
  have hmaps : ∀ p ∈ A ×ˢ B, p.1 - p.2 ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have ha' := Finset.mem_Icc.mp (hA ha)
    have hb' := Finset.mem_Icc.mp (hB hb)
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 - p.2) hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcongr : ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = k), φ (p.1 - p.2) =
      ∑ _p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = k), φ k :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Overlap, mul_comm]

/-- Total overlap mass equals `n²`. -/
theorem sum_overlap_eq_sq {n : ℕ} {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hsame : A.card = B.card) :
    ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), (Overlap A B k : ℝ) = (n : ℝ) ^ 2 := by
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_left
  have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_right
  have h := sum_overlap_mul_eq_double_sum hA hB (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  obtain ⟨hcA, hcB⟩ := card_eq_of_partition hdisj hunion hsame
  rw [h, hcA, hcB]; ring

/-- Closed-form sum of integers `1 + 2 + ... + 2n = n (2n + 1)`. -/
lemma sum_Icc_int_self (n : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), (j : ℝ) = (n : ℝ) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsplit : Finset.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ)) =
          insert (2 * (n : ℤ) + 2) (insert (2 * (n : ℤ) + 1) (Finset.Icc (1 : ℤ) (2 * n))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      push_cast; ring

/-- Closed-form centered sum of squares `∑_{j=1}^{2n} (j - (2n+1)/2)² = n(4n² - 1)/6`. -/
lemma sum_Icc_int_centered_sq (n : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), ((j : ℝ) - (2 * (n : ℝ) + 1) / 2) ^ 2 =
      (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 6 := by
  have hsq : ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), (j : ℝ) ^ 2 =
      (n : ℝ) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) / 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hsplit : Finset.Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ)) =
            insert (2 * (n : ℤ) + 2) (insert (2 * (n : ℤ) + 1) (Finset.Icc (1 : ℤ) (2 * n))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
        push_cast; ring
  have hlin := sum_Icc_int_self n
  have hcard : (Finset.Icc (1 : ℤ) (2 * n)).card = 2 * n := by rw [Int.card_Icc]; omega
  calc ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), ((j : ℝ) - (2 * (n : ℝ) + 1) / 2) ^ 2
      = ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n),
          ((j : ℝ) ^ 2 - (2 * (n : ℝ) + 1) * (j : ℝ) + ((2 * (n : ℝ) + 1) / 2) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), (j : ℝ) ^ 2) -
          (2 * (n : ℝ) + 1) * (∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), (j : ℝ)) +
          ∑ _j ∈ Finset.Icc (1 : ℤ) (2 * n), ((2 * (n : ℝ) + 1) / 2) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (n : ℝ) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) / 3 -
          (2 * (n : ℝ) + 1) * ((n : ℝ) * (2 * (n : ℝ) + 1)) +
          (2 * (n : ℝ)) * ((2 * (n : ℝ) + 1) / 2) ^ 2 := by
        rw [hsq, hlin, Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    _ = (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 6 := by ring

/-- **Moser's Exact Centered Second-Moment Identity (1959):**
For every balanced partition `A ⊔ B = {1, ..., 2n}` (`n ≥ 1`), with center shift
`c = (∑_{a ∈ A} a)/n - (2n + 1)/2`,
$$\sum_{k = -2n}^{2n} (k - 2c)^2 \cdot \mathrm{Overlap}(A, B, k)
  = \frac{n^2 (4n^2 - 1)}{6} - 2 n^2 c^2.$$ -/
theorem moser_second_moment_identity {n : ℕ} (hn : 1 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hsame : A.card = B.card) :
    let c : ℝ := (∑ a ∈ A, (a : ℝ)) / (n : ℝ) - (2 * (n : ℝ) + 1) / 2
    ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
        ((k : ℝ) - 2 * c) ^ 2 * (Overlap A B k : ℝ) =
      (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / 6 - 2 * (n : ℝ) ^ 2 * c ^ 2 := by
  intro c
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  obtain ⟨hcA, hcB⟩ := card_eq_of_partition hdisj hunion hsame
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_left
  have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_right
  set m : ℝ := (2 * (n : ℝ) + 1) / 2
  set μA : ℝ := (∑ a ∈ A, (a : ℝ)) / (n : ℝ)
  set μB : ℝ := (∑ b ∈ B, (b : ℝ)) / (n : ℝ)
  have hsum_AB : (∑ a ∈ A, (a : ℝ)) + (∑ b ∈ B, (b : ℝ)) = (n : ℝ) * (2 * (n : ℝ) + 1) := by
    rw [← Finset.sum_union hdisj, hunion, sum_Icc_int_self]
  have hμA_mul : (n : ℝ) * μA = ∑ a ∈ A, (a : ℝ) := mul_div_cancel₀ _ hn_ne
  have hμB_mul : (n : ℝ) * μB = ∑ b ∈ B, (b : ℝ) := mul_div_cancel₀ _ hn_ne
  have hc_eq : c = μA - m := rfl
  have hμB_eq : μB = m - c := by
    have : (n : ℝ) * (μA + μB) = (n : ℝ) * (2 * m) := by
      rw [mul_add, hμA_mul, hμB_mul, hsum_AB]; simp only [m]; ring
    have hsum_μ : μA + μB = 2 * m := mul_left_cancel₀ hn_ne this
    linarith
  have h2c : 2 * c = μA - μB := by linarith
  have hsum_devA : ∑ a ∈ A, ((a : ℝ) - μA) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcA, nsmul_eq_mul, hμA_mul, sub_self]
  have hsum_devB : ∑ b ∈ B, ((b : ℝ) - μB) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcB, nsmul_eq_mul, hμB_mul, sub_self]
  -- Expand double sum
  rw [sum_overlap_mul_eq_double_sum hA hB (fun k => ((k : ℝ) - 2 * c) ^ 2)]
  have hdouble :
      ∑ a ∈ A, ∑ b ∈ B, (((a - b : ℤ) : ℝ) - 2 * c) ^ 2 =
        (n : ℝ) * (∑ a ∈ A, ((a : ℝ) - μA) ^ 2) + (n : ℝ) * (∑ b ∈ B, ((b : ℝ) - μB) ^ 2) := by
    have hpt : ∀ a b : ℤ,
        (((a - b : ℤ) : ℝ) - 2 * c) ^ 2 =
          ((a : ℝ) - μA) ^ 2 - 2 * ((a : ℝ) - μA) * ((b : ℝ) - μB) + ((b : ℝ) - μB) ^ 2 := by
      intro a b; push_cast; rw [h2c]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ a ∈ A, ∑ _b ∈ B, ((a : ℝ) - μA) ^ 2 = (n : ℝ) * ∑ a ∈ A, ((a : ℝ) - μA) ^ 2 := by
      simp only [Finset.sum_const, hcB, nsmul_eq_mul]; rw [Finset.mul_sum]
    have h2 : ∑ a ∈ A, ∑ b ∈ B, 2 * ((a : ℝ) - μA) * ((b : ℝ) - μB) = 0 := by
      have : ∀ a ∈ A, ∑ b ∈ B, 2 * ((a : ℝ) - μA) * ((b : ℝ) - μB) =
          (2 * ((a : ℝ) - μA)) * ∑ b ∈ B, ((b : ℝ) - μB) := fun a _ =>
        (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl this]; simp [hsum_devB]
    have h3 : ∑ _a ∈ A, ∑ b ∈ B, ((b : ℝ) - μB) ^ 2 = (n : ℝ) * ∑ b ∈ B, ((b : ℝ) - μB) ^ 2 := by
      simp only [Finset.sum_const, hcA, nsmul_eq_mul]
    rw [h1, h2, h3]; ring
  rw [hdouble]
  -- Parallel-axis identity on `A` and `B`
  have hparA : ∑ a ∈ A, ((a : ℝ) - m) ^ 2 = (∑ a ∈ A, ((a : ℝ) - μA) ^ 2) + (n : ℝ) * c ^ 2 := by
    have : ∀ a ∈ A, ((a : ℝ) - m) ^ 2 = ((a : ℝ) - μA) ^ 2 + 2 * c * ((a : ℝ) - μA) + c ^ 2 := by
      intro a _; rw [hc_eq]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_devA, Finset.sum_const, hcA, nsmul_eq_mul]; ring
  have hparB : ∑ b ∈ B, ((b : ℝ) - m) ^ 2 = (∑ b ∈ B, ((b : ℝ) - μB) ^ 2) + (n : ℝ) * c ^ 2 := by
    have : ∀ b ∈ B, ((b : ℝ) - m) ^ 2 = ((b : ℝ) - μB) ^ 2 - 2 * c * ((b : ℝ) - μB) + c ^ 2 := by
      intro b _; rw [hμB_eq]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_devB, Finset.sum_const, hcB, nsmul_eq_mul]; ring
  have htot : (∑ a ∈ A, ((a : ℝ) - m) ^ 2) + (∑ b ∈ B, ((b : ℝ) - m) ^ 2) =
      (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 6 := by
    rw [← Finset.sum_union hdisj, hunion, sum_Icc_int_centered_sq]
  nlinarith

/-- Nonnegativity of `2 n² c²` yields Moser's universal second-moment upper bound. -/
theorem moser_second_moment_le {n : ℕ} (hn : 1 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hsame : A.card = B.card) :
    let c : ℝ := (∑ a ∈ A, (a : ℝ)) / (n : ℝ) - (2 * (n : ℝ) + 1) / 2
    ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
        ((k : ℝ) - 2 * c) ^ 2 * (Overlap A B k : ℝ) ≤
      (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / 6 := by
  intro c
  rw [moser_second_moment_identity hn hdisj hunion hsame]
  have hnn : 0 ≤ 2 * (n : ℝ) ^ 2 * ((∑ a ∈ A, (a : ℝ)) / (n : ℝ) - (2 * (n : ℝ) + 1) / 2) ^ 2 := by
    positivity
  linarith

/-- Discrete Dirichlet-kernel cosine/sine sums over `{1, ..., 2n}`. -/
noncomputable def dirichletCos (n : ℕ) (ω : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), Real.cos (ω * (j : ℝ))

noncomputable def dirichletSin (n : ℕ) (ω : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), Real.sin (ω * (j : ℝ))

/-- **Discrete Fourier Overlap Inequality:**
For every balanced partition `A ⊔ B = {1, ..., 2n}` and every real frequency `ω`,
$$\sum_{k = -2n}^{2n} \cos(\omega k) \cdot \mathrm{Overlap}(A, B, k)
  \le \frac{C_n(\omega)^2 + S_n(\omega)^2}{4}.$$ -/
theorem discrete_fourier_cosine_bound {n : ℕ} {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n)) (ω : ℝ) :
    ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
        Real.cos (ω * (k : ℝ)) * (Overlap A B k : ℝ) ≤
      (dirichletCos n ω ^ 2 + dirichletSin n ω ^ 2) / 4 := by
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_left
  have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * n) := hunion ▸ Finset.subset_union_right
  rw [sum_overlap_mul_eq_double_sum hA hB (fun k => Real.cos (ω * (k : ℝ)))]
  set XA := ∑ a ∈ A, Real.cos (ω * (a : ℝ))
  set XB := ∑ b ∈ B, Real.cos (ω * (b : ℝ))
  set YA := ∑ a ∈ A, Real.sin (ω * (a : ℝ))
  set YB := ∑ b ∈ B, Real.sin (ω * (b : ℝ))
  have hX : XA + XB = dirichletCos n ω := by
    rw [dirichletCos, ← hunion, Finset.sum_union hdisj]
  have hY : YA + YB = dirichletSin n ω := by
    rw [dirichletSin, ← hunion, Finset.sum_union hdisj]
  have hsplit : ∑ a ∈ A, ∑ b ∈ B, Real.cos (ω * ((a - b : ℤ) : ℝ)) = XA * XB + YA * YB := by
    have hpt : ∀ a b : ℤ, Real.cos (ω * ((a - b : ℤ) : ℝ)) =
        Real.cos (ω * (a : ℝ)) * Real.cos (ω * (b : ℝ)) +
        Real.sin (ω * (a : ℝ)) * Real.sin (ω * (b : ℝ)) := by
      intro a b
      have : ω * ((a - b : ℤ) : ℝ) = ω * (a : ℝ) - ω * (b : ℝ) := by push_cast; ring
      rw [this, Real.cos_sub]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  rw [hsplit, ← hX, ← hY]
  nlinarith [sq_nonneg (XA - XB), sq_nonneg (YA - YB)]

/-! ## Section 3: Discrete & Continuous Variational Dual Master Theorems -/

/-- **Discrete Variational Dual Soundness Master Theorem:**
For every balanced partition `A ⊔ B = {1, ..., 2n}` (`n ≥ 1`), any `λ₀ : ℝ`, `β ≥ 0`,
any finite set of frequencies `ω : Fin m → ℝ` with nonnegative multipliers `γ : Fin m → ℝ`,
and any upper envelope `U : ℤ → ℝ` satisfying `Overlap A B k ≤ U k`,
the dual test function `D(k) = λ₀ - β (k - 2c)² - ∑_j γ_j cos(ω_j k)` certifies:
$$\lambda_0 n^2 - \beta \frac{n^2(4n^2 - 1)}{6}
  - \sum_j \gamma_j \frac{C_n(\omega_j)^2 + S_n(\omega_j)^2}{4}
  \le \sum_{k = -2n}^{2n} \max(D(k), 0) \cdot U(k).$$ -/
theorem discrete_overlap_variational_dual_master {n m : ℕ} (hn : 1 ≤ n)
    {A B : Finset ℤ} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n)) (hsame : A.card = B.card)
    (lam β : ℝ) (hβ : 0 ≤ β) (ω γ : Fin m → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (U : ℤ → ℝ) (hU : ∀ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), (Overlap A B k : ℝ) ≤ U k) :
    let c : ℝ := (∑ a ∈ A, (a : ℝ)) / (n : ℝ) - (2 * (n : ℝ) + 1) / 2
    let D : ℤ → ℝ := fun k =>
      lam - β * ((k : ℝ) - 2 * c) ^ 2 - ∑ j : Fin m, γ j * Real.cos (ω j * (k : ℝ))
    lam * (n : ℝ) ^ 2 - β * ((n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / 6) -
        ∑ j : Fin m, γ j * ((dirichletCos n (ω j) ^ 2 + dirichletSin n (ω j) ^ 2) / 4) ≤
      ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), max (D k) 0 * U k := by
  intro c D
  set I := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  have h1 : ∑ k ∈ I, D k * (Overlap A B k : ℝ) ≤ ∑ k ∈ I, max (D k) 0 * U k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hO_nn : (0 : ℝ) ≤ (Overlap A B k : ℝ) := Nat.cast_nonneg _
    have hmax_nn : 0 ≤ max (D k) 0 := le_max_right _ _
    calc D k * (Overlap A B k : ℝ) ≤ max (D k) 0 * (Overlap A B k : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hO_nn
      _ ≤ max (D k) 0 * U k := mul_le_mul_of_nonneg_left (hU k hk) hmax_nn
  have hexpand :
      ∑ k ∈ I, D k * (Overlap A B k : ℝ) =
        lam * (∑ k ∈ I, (Overlap A B k : ℝ)) -
        β * (∑ k ∈ I, ((k : ℝ) - 2 * c) ^ 2 * (Overlap A B k : ℝ)) -
        ∑ j : Fin m, γ j * (∑ k ∈ I, Real.cos (ω j * (k : ℝ)) * (Overlap A B k : ℝ)) := by
    have hpt : ∀ k ∈ I, D k * (Overlap A B k : ℝ) =
        lam * (Overlap A B k : ℝ) - β * (((k : ℝ) - 2 * c) ^ 2 * (Overlap A B k : ℝ)) -
        ∑ j : Fin m, γ j * (Real.cos (ω j * (k : ℝ)) * (Overlap A B k : ℝ)) := by
      intro k _
      simp only [D, sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hmass : ∑ k ∈ I, (Overlap A B k : ℝ) = (n : ℝ) ^ 2 :=
    sum_overlap_eq_sq hdisj hunion hsame
  have hsec : ∑ k ∈ I, ((k : ℝ) - 2 * c) ^ 2 * (Overlap A B k : ℝ) ≤
      (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / 6 :=
    moser_second_moment_le hn hdisj hunion hsame
  have hf : ∑ j : Fin m, γ j * (∑ k ∈ I, Real.cos (ω j * (k : ℝ)) * (Overlap A B k : ℝ)) ≤
      ∑ j : Fin m, γ j * ((dirichletCos n (ω j) ^ 2 + dirichletSin n (ω j) ^ 2) / 4) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (discrete_fourier_cosine_bound hdisj hunion (ω j)) (hγ j)
  have hβmul : β * (∑ k ∈ I, ((k : ℝ) - 2 * c) ^ 2 * (Overlap A B k : ℝ)) ≤
      β * ((n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / 6) :=
    mul_le_mul_of_nonneg_left hsec hβ
  rw [hmass] at hexpand
  linarith

/-- **Continuous Variational Dual Soundness Master Theorem:**
For any measurable overlap density `M_f : ℝ → ℝ` on `[-2, 2]` satisfying `0 ≤ M_f x ≤ U x`,
unit total mass `∫_{-2}^2 M_f = 1`, centered second moment `∫_{-2}^2 (x + 2c)² M_f ≤ V`,
and Fourier bounds `∫_{-2}^2 cos(ω_j x) M_f ≤ F_j`, any dual multipliers `(lam, β ≥ 0, γ_j ≥ 0)`
certify the exact continuous lower bound via `D(x) = lam - β(x + 2c)² - ∑_j γ_j cos(ω_j x)`. -/
theorem continuous_overlap_variational_dual_master {m : ℕ}
    (Mf U : ℝ → ℝ) (c V lam β : ℝ) (hβ : 0 ≤ β)
    (ω γ F : Fin m → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (hMf_nn : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ Mf x)
    (hMf_le : ∀ x ∈ Set.Icc (-2 : ℝ) 2, Mf x ≤ U x)
    (hInt_Mf : IntervalIntegrable Mf volume (-2) 2)
    (hInt_sq : IntervalIntegrable (fun x => (x + 2 * c) ^ 2 * Mf x) volume (-2) 2)
    (hInt_cos : ∀ j, IntervalIntegrable (fun x => Real.cos (ω j * x) * Mf x) volume (-2) 2)
    (hInt_rhs : IntervalIntegrable (fun x =>
      max (lam - β * (x + 2 * c) ^ 2 - ∑ j : Fin m, γ j * Real.cos (ω j * x)) 0 * U x)
      volume (-2) 2)
    (hmass : ∫ x in (-2 : ℝ)..2, Mf x = 1)
    (hsec : ∫ x in (-2 : ℝ)..2, (x + 2 * c) ^ 2 * Mf x ≤ V)
    (hfour : ∀ j, ∫ x in (-2 : ℝ)..2, Real.cos (ω j * x) * Mf x ≤ F j) :
    lam - β * V - ∑ j : Fin m, γ j * F j ≤
      ∫ x in (-2 : ℝ)..2,
        max (lam - β * (x + 2 * c) ^ 2 - ∑ j : Fin m, γ j * Real.cos (ω j * x)) 0 * U x := by
  let D : ℝ → ℝ := fun x =>
    lam - β * (x + 2 * c) ^ 2 - ∑ j : Fin m, γ j * Real.cos (ω j * x)
  have hInt_sum : IntervalIntegrable
      (fun x => ∑ j : Fin m, γ j * (Real.cos (ω j * x) * Mf x)) volume (-2) 2 := by
    have h := IntervalIntegrable.sum Finset.univ fun j _ => (hInt_cos j).const_mul (γ j)
    have heq : (∑ j : Fin m, fun x => γ j * (Real.cos (ω j * x) * Mf x)) =
        fun x => ∑ j : Fin m, γ j * (Real.cos (ω j * x) * Mf x) := by
      ext x; simp [Finset.sum_apply]
    rwa [heq] at h
  have hInt_DM : IntervalIntegrable (fun x => D x * Mf x) volume (-2) 2 := by
    have heq : (fun x => D x * Mf x) = fun x =>
        lam * Mf x - β * ((x + 2 * c) ^ 2 * Mf x) -
        ∑ j : Fin m, γ j * (Real.cos (ω j * x) * Mf x) := by
      ext x; simp only [D, sub_mul, Finset.sum_mul, mul_assoc]
    rw [heq]
    exact ((hInt_Mf.const_mul lam).sub (hInt_sq.const_mul β)).sub hInt_sum
  have hmono : ∫ x in (-2 : ℝ)..2, D x * Mf x ≤ ∫ x in (-2 : ℝ)..2, max (D x) 0 * U x := by
    refine intervalIntegral.integral_mono_on (by norm_num) hInt_DM hInt_rhs fun x hx => ?_
    have hnn := hMf_nn x hx
    calc D x * Mf x ≤ max (D x) 0 * Mf x :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
      _ ≤ max (D x) 0 * U x := mul_le_mul_of_nonneg_left (hMf_le x hx) (le_max_right _ _)
  have hexpand : ∫ x in (-2 : ℝ)..2, D x * Mf x =
      lam * (∫ x in (-2 : ℝ)..2, Mf x) -
      β * (∫ x in (-2 : ℝ)..2, (x + 2 * c) ^ 2 * Mf x) -
      ∑ j : Fin m, γ j * (∫ x in (-2 : ℝ)..2, Real.cos (ω j * x) * Mf x) := by
    have heq : (fun x => D x * Mf x) = fun x =>
        lam * Mf x - β * ((x + 2 * c) ^ 2 * Mf x) -
        ∑ j : Fin m, γ j * (Real.cos (ω j * x) * Mf x) := by
      ext x; simp only [D, sub_mul, Finset.sum_mul, mul_assoc]
    rw [heq]
    rw [intervalIntegral.integral_sub ((hInt_Mf.const_mul lam).sub (hInt_sq.const_mul β)) hInt_sum]
    rw [intervalIntegral.integral_sub (hInt_Mf.const_mul lam) (hInt_sq.const_mul β)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hInt_cos j).const_mul (γ j))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul (γ j) _
  have hβmul : β * (∫ x in (-2 : ℝ)..2, (x + 2 * c) ^ 2 * Mf x) ≤ β * V :=
    mul_le_mul_of_nonneg_left hsec hβ
  have hfsum : ∑ j : Fin m, γ j * (∫ x in (-2 : ℝ)..2, Real.cos (ω j * x) * Mf x) ≤
      ∑ j : Fin m, γ j * F j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfour j) (hγ j)
  rw [hmass, mul_one] at hexpand
  linarith

/-- **Continuous Moser Lower Bound (`μ ≥ 1 / (2 √2) ≈ 0.353553`):**
Any continuous overlap profile `M_f` on `[-2, 2]` with `0 ≤ M_f ≤ μ`, unit mass `1`, and
centered second moment `≤ 2 / 3` satisfies `1 / (2 √2) ≤ μ`. -/
theorem continuous_overlap_moser_sqrt2_bound
    (Mf : ℝ → ℝ) (c μ : ℝ) (hμ : 0 ≤ μ)
    (hMf_nn : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ Mf x)
    (hMf_le : ∀ x ∈ Set.Icc (-2 : ℝ) 2, Mf x ≤ μ)
    (hInt_Mf : IntervalIntegrable Mf volume (-2) 2)
    (hInt_sq : IntervalIntegrable (fun x => (x + 2 * c) ^ 2 * Mf x) volume (-2) 2)
    (hmass : ∫ x in (-2 : ℝ)..2, Mf x = 1)
    (hsec : ∫ x in (-2 : ℝ)..2, (x + 2 * c) ^ 2 * Mf x ≤ 2 / 3) :
    1 / (2 * Real.sqrt 2) ≤ μ := by
  let R : ℝ := Real.sqrt 2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  have hR2 : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let D : ℝ → ℝ := fun x => R ^ 2 - (x + 2 * c) ^ 2
  have hInt_max : IntervalIntegrable (fun x => max (D x) 0 * μ) volume (-2) 2 := by
    have hcont : Continuous (fun x => max (D x) 0 * μ) := by
      dsimp [D]; fun_prop
    exact hcont.intervalIntegrable _ _
  have hdual := continuous_overlap_variational_dual_master (m := 0) Mf (fun _ => μ) c (2 / 3)
    (R ^ 2) 1 (by norm_num) Fin.elim0 Fin.elim0 Fin.elim0 (fun j => j.elim0)
    hMf_nn hMf_le hInt_Mf hInt_sq (fun j => j.elim0)
    (by simpa [D] using hInt_max) hmass hsec (fun j => j.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_mul] at hdual
  -- Bound `∫_{-2}^2 max(R² - (x+2c)², 0) dx ≤ ∫_{-R}^R (R² - u²) du = 4 R³ / 3`
  have hInt_rhs : ∫ x in (-2 : ℝ)..2, max (D x) 0 * μ ≤ μ * (4 * R ^ 3 / 3) := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hμ
    -- Pointwise nonnegativity allows extending the interval to `[min (-2) (-2c - R), max 2 (-2c + R)]`
    let a := min (-2 : ℝ) (-2 * c - R)
    let b := max (2 : ℝ) (-2 * c + R)
    have ha_le : a ≤ -2 := min_le_left _ _
    have hb_ge : 2 ≤ b := le_max_left _ _
    have ha_le_L : a ≤ -2 * c - R := min_le_right _ _
    have hR_le_b : -2 * c + R ≤ b := le_max_right _ _
    have hLR : -2 * c - R ≤ -2 * c + R := by linarith
    have hcont_m : Continuous (fun x => max (D x) 0) := by dsimp [D]; fun_prop
    have h1 : ∫ x in (-2 : ℝ)..2, max (D x) 0 ≤ ∫ x in a..b, max (D x) 0 := by
      have hsub1 : ∫ x in (-2 : ℝ)..2, max (D x) 0 ≤ ∫ x in (-2 : ℝ)..b, max (D x) 0 := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := (-2 : ℝ)) (b := (2 : ℝ)) (c := b)
          (hcont_m.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _)
        have hnn : 0 ≤ ∫ x in (2 : ℝ)..b, max (D x) 0 :=
          intervalIntegral.integral_nonneg hb_ge fun x _ => le_max_right _ _
        linarith
      have hsub2 : ∫ x in (-2 : ℝ)..b, max (D x) 0 ≤ ∫ x in a..b, max (D x) 0 := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := a) (b := (-2 : ℝ)) (c := b)
          (hcont_m.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _)
        have hnn : 0 ≤ ∫ x in a..(-2 : ℝ), max (D x) 0 :=
          intervalIntegral.integral_nonneg ha_le fun x _ => le_max_right _ _
        linarith
      linarith
    have h2 : ∫ x in a..b, max (D x) 0 = ∫ x in (-2 * c - R)..(-2 * c + R), D x := by
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := a) (b := -2 * c - R) (c := -2 * c + R)
        (hcont_m.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _)
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := a) (b := -2 * c + R) (c := b)
        (hcont_m.intervalIntegrable _ _) (hcont_m.intervalIntegrable _ _)
      have hz1 : ∫ x in a..(-2 * c - R), max (D x) 0 = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le ha_le_L] at hx
        exact max_eq_right (by dsimp [D]; nlinarith [hx.2])
      have hz2 : ∫ x in (-2 * c + R)..b, max (D x) 0 = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hR_le_b] at hx
        exact max_eq_right (by dsimp [D]; nlinarith [hx.1])
      have hmid : ∫ x in (-2 * c - R)..(-2 * c + R), max (D x) 0 =
          ∫ x in (-2 * c - R)..(-2 * c + R), D x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hLR] at hx
        exact max_eq_left (by dsimp [D]; nlinarith [hx.1, hx.2])
      linarith
    have h3 : ∫ x in (-2 * c - R)..(-2 * c + R), D x = 4 * R ^ 3 / 3 := by
      let F : ℝ → ℝ := fun x => R ^ 2 * (x + 2 * c) - (x + 2 * c) ^ 3 / 3
      have hderiv : ∀ x ∈ Set.uIcc (-2 * c - R) (-2 * c + R), HasDerivAt F (D x) x := by
        intro x _
        have hd1 : HasDerivAt (fun t : ℝ => t + 2 * c) 1 x := (hasDerivAt_id x).add_const (2 * c)
        have hd2 : HasDerivAt (fun t : ℝ => R ^ 2 * (t + 2 * c)) (R ^ 2 * 1) x :=
          _root_.HasDerivAt.const_mul (R ^ 2) hd1
        have hd3 : HasDerivAt (fun t : ℝ => (t + 2 * c) ^ 3 / 3)
            ((3 * (x + 2 * c) ^ (3 - 1) * 1) / 3) x :=
          _root_.HasDerivAt.div_const (_root_.HasDerivAt.pow hd1 3) 3
        have hdsub : HasDerivAt F (R ^ 2 * 1 - (3 * (x + 2 * c) ^ (3 - 1) * 1) / 3) x :=
          _root_.HasDerivAt.sub hd2 hd3
        have hval : R ^ 2 * 1 - (3 * (x + 2 * c) ^ (3 - 1) * 1) / 3 = D x := by
          dsimp [D]; norm_num
        rwa [hval] at hdsub
      have hcontD : Continuous D := by dsimp [D]; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontD.intervalIntegrable _ _)]
      dsimp [F]; ring
    linarith
  have hmain : 4 / 3 ≤ μ * (4 * R ^ 3 / 3) := by
    have : R ^ 2 - 2 / 3 = 4 / 3 := by rw [hR2]; norm_num
    linarith
  have hden : 0 < 2 * R := by positivity
  rw [div_le_iff₀ hden]
  have hR3 : R ^ 3 = 2 * R := by
    calc R ^ 3 = R ^ 2 * R := by ring
      _ = 2 * R := by rw [hR2]
  rw [hR3] at hmain
  linarith

/-! ## Section 4: Concrete Machine-Checked Lower Bounds on `Erdos36.M` and `MinOverlapQuotient` -/

/-- **Erdős (1955) Exact Finite Bound:** For every `n ≥ 1`, `n² ≤ (4n - 2) M(n)`. -/
theorem erdos_1955_finite_bound {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 ≤ (4 * (n : ℝ) - 2) * (M n : ℝ) := by
  obtain ⟨A, B, hd, hu, hs, hEq⟩ := exists_partition_achieving_M n
  have hmass := sum_overlap_eq_sq hd hu hs
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * n) := hu ▸ Finset.subset_union_left
  have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * n) := hu ▸ Finset.subset_union_right
  -- Exclude `k = -2n, 0, 2n` where `Overlap A B k = 0`
  let J := (Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1)).erase 0
  have hJ_sub : J ⊆ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
    rw [Finset.mem_Icc]; omega
  have hzero_out : ∀ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), k ∉ J → Overlap A B k = 0 := by
    intro k hk hkJ
    by_cases hk0 : k = 0
    · exact hk0 ▸ overlap_zero_of_disjoint hd
    · rw [Overlap, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab hsub
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have ha' := Finset.mem_Icc.mp (hA ha)
      have hb' := Finset.mem_Icc.mp (hB hb)
      apply hkJ
      exact Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr (by omega)⟩
  have hsumJ : ∑ k ∈ J, (Overlap A B k : ℝ) = (n : ℝ) ^ 2 := by
    rw [← hmass]
    exact Finset.sum_subset hJ_sub fun k hk hkJ => by simp [hzero_out k hk hkJ]
  have hcardJ : (J.card : ℝ) = 4 * (n : ℝ) - 2 := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1) := by
      rw [Finset.mem_Icc]; omega
    have h1 : J.card = (Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1)).card - 1 :=
      Finset.card_erase_of_mem h0mem
    have h2 : (Finset.Icc (-(2 * (n : ℤ)) + 1) (2 * (n : ℤ) - 1)).card = 4 * n - 1 := by
      rw [Int.card_Icc]; omega
    have h3 : J.card = 4 * n - 2 := by omega
    rw [h3]
    have h4 : 2 ≤ 4 * n := by omega
    rw [Nat.cast_sub h4]; push_cast; ring
  have hle : ∑ k ∈ J, (Overlap A B k : ℝ) ≤ ∑ _k ∈ J, (M n : ℝ) :=
    Finset.sum_le_sum fun k _ => by
      rw [← hEq]; exact_mod_cast overlap_le_maxOverlap A B k
  rw [hsumJ, Finset.sum_const, nsmul_eq_mul, hcardJ] at hle
  exact hle

/-- **Telescoping Cubic Antiderivative Bound:**
For every `R ≥ 0`, every real shift `x₀`, and any integers `a, b`,
$$\sum_{k \in [a, b]} \max(R^2 - (k - x_0)^2, 0) \le \frac{4}{3}\left(R + \frac{1}{2}\right)^3.$$ -/
theorem telescoping_quadratic_sum_bound (R x₀ : ℝ) (hR : 0 ≤ R) (a b : ℤ) :
    ∑ k ∈ Finset.Icc a b, max (R ^ 2 - ((k : ℝ) - x₀) ^ 2) 0 ≤
      4 * (R + 1 / 2) ^ 3 / 3 := by
  let R' : ℝ := R + 1 / 2
  let F : ℝ → ℝ := fun t => R' ^ 2 * t - t ^ 3 / 3
  -- `F` is monotone increasing on `[-R', R']`
  have hF_mono : ∀ u v : ℝ, -R' ≤ u → u ≤ v → v ≤ R' → F u ≤ F v := by
    intro u v hu huv hv
    have hdiff : F v - F u = (v - u) * (R' ^ 2 - (u ^ 2 + u * v + v ^ 2) / 3) := by
      dsimp [F]; ring
    have hsq : u ^ 2 + u * v + v ^ 2 ≤ 3 * R' ^ 2 := by
      nlinarith [sq_nonneg (u - v), sq_nonneg (u + v),
        show u ^ 2 ≤ R' ^ 2 by nlinarith, show v ^ 2 ≤ R' ^ 2 by nlinarith]
    nlinarith
  -- Pointwise discrete step domination: for all `u`, `R² - u² ≤ F(u + 1/2) - F(u - 1/2)`
  have hstep : ∀ u : ℝ, R ^ 2 - u ^ 2 ≤ F (u + 1 / 2) - F (u - 1 / 2) := by
    intro u
    have hid : F (u + 1 / 2) - F (u - 1 / 2) - (R ^ 2 - u ^ 2) = R + 1 / 6 := by
      dsimp [F, R']; ring
    linarith
  -- Restrict sum to active integers `S = {k ∈ Icc a b | |(k : ℝ) - x₀| ≤ R}`
  let S := (Finset.Icc a b).filter fun k : ℤ => ((k : ℝ) - x₀) ^ 2 ≤ R ^ 2
  have hsum_eq : ∑ k ∈ Finset.Icc a b, max (R ^ 2 - ((k : ℝ) - x₀) ^ 2) 0 =
      ∑ k ∈ S, (R ^ 2 - ((k : ℝ) - x₀) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc a b)
      (fun k : ℤ => ((k : ℝ) - x₀) ^ 2 ≤ R ^ 2)]
    have h1 : ∑ k ∈ S, max (R ^ 2 - ((k : ℝ) - x₀) ^ 2) 0 =
        ∑ k ∈ S, (R ^ 2 - ((k : ℝ) - x₀) ^ 2) :=
      Finset.sum_congr rfl fun k hk => max_eq_left (by linarith [(Finset.mem_filter.mp hk).2])
    have h2 : ∑ k ∈ (Finset.Icc a b).filter (fun k : ℤ => ¬ ((k : ℝ) - x₀) ^ 2 ≤ R ^ 2),
        max (R ^ 2 - ((k : ℝ) - x₀) ^ 2) 0 = 0 :=
      Finset.sum_eq_zero fun k hk => max_eq_right (by linarith [(Finset.mem_filter.mp hk).2])
    rw [h1, h2, add_zero]
  rw [hsum_eq]
  by_cases hSne : S.Nonempty
  · let kmin := S.min' hSne
    let kmax := S.max' hSne
    have hkmin_mem : kmin ∈ S := Finset.min'_mem S hSne
    have hkmax_mem : kmax ∈ S := Finset.max'_mem S hSne
    have hS_sub : S ⊆ Finset.Icc kmin kmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hpos_S : ∀ k ∈ Finset.Icc kmin kmax, 0 ≤ F ((k : ℝ) - x₀ + 1 / 2) - F ((k : ℝ) - x₀ - 1 / 2) := by
      intro k hk
      have hk_lo : ((kmin : ℝ) - x₀) ^ 2 ≤ R ^ 2 := (Finset.mem_filter.mp hkmin_mem).2
      have hk_hi : ((kmax : ℝ) - x₀) ^ 2 ≤ R ^ 2 := (Finset.mem_filter.mp hkmax_mem).2
      have hge : -R ≤ (kmin : ℝ) - x₀ := by nlinarith
      have hle : (kmax : ℝ) - x₀ ≤ R := by nlinarith
      have hk1 : (kmin : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hk2 : (k : ℝ) ≤ (kmax : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      exact sub_nonneg.mpr (hF_mono _ _ (by dsimp [R']; linarith) (by linarith) (by dsimp [R']; linarith))
    -- Telescoping sum over `Icc kmin kmax`
    have htele : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc kmin (kmin + (m : ℤ)),
          (F ((k : ℝ) - x₀ + 1 / 2) - F ((k : ℝ) - x₀ - 1 / 2)) =
          F ((kmin : ℝ) + (m : ℝ) - x₀ + 1 / 2) - F ((kmin : ℝ) - x₀ - 1 / 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          have hsplit : Finset.Icc kmin (kmin + ((m + 1 : ℕ) : ℤ)) =
              insert (kmin + (m : ℤ) + 1) (Finset.Icc kmin (kmin + (m : ℤ))) := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ihm]
          push_cast
          have hshift : (kmin : ℝ) + (m : ℝ) + 1 - x₀ - 1 / 2 =
              (kmin : ℝ) + (m : ℝ) - x₀ + 1 / 2 := by ring
          rw [hshift]; ring
    have hle_k : kmin ≤ kmax := Finset.min'_le S kmax hkmax_mem
    let m : ℕ := (kmax - kmin).toNat
    have hm_eq : kmin + (m : ℤ) = kmax := by omega
    have hsum_le1 : ∑ k ∈ S, (R ^ 2 - ((k : ℝ) - x₀) ^ 2) ≤
        ∑ k ∈ Finset.Icc kmin kmax, (F ((k : ℝ) - x₀ + 1 / 2) - F ((k : ℝ) - x₀ - 1 / 2)) := by
      calc ∑ k ∈ S, (R ^ 2 - ((k : ℝ) - x₀) ^ 2)
          ≤ ∑ k ∈ S, (F ((k : ℝ) - x₀ + 1 / 2) - F ((k : ℝ) - x₀ - 1 / 2)) :=
            Finset.sum_le_sum fun k _ => hstep ((k : ℝ) - x₀)
        _ ≤ ∑ k ∈ Finset.Icc kmin kmax, (F ((k : ℝ) - x₀ + 1 / 2) - F ((k : ℝ) - x₀ - 1 / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k hk _ => hpos_S k hk
    rw [← hm_eq, htele m] at hsum_le1
    have hcast : (kmin : ℝ) + (m : ℝ) = (kmax : ℝ) := by exact_mod_cast hm_eq
    rw [hcast] at hsum_le1
    have hk_lo : -R ≤ (kmin : ℝ) - x₀ := by nlinarith [(Finset.mem_filter.mp hkmin_mem).2]
    have hk_hi : (kmax : ℝ) - x₀ ≤ R := by nlinarith [(Finset.mem_filter.mp hkmax_mem).2]
    have hF_hi : F ((kmax : ℝ) - x₀ + 1 / 2) ≤ F R' :=
      hF_mono _ _ (by dsimp [R']; nlinarith [(Finset.mem_filter.mp hkmax_mem).2])
        (by dsimp [R']; linarith) le_rfl
    have hF_lo : F (-R') ≤ F ((kmin : ℝ) - x₀ - 1 / 2) :=
      hF_mono _ _ le_rfl (by dsimp [R']; linarith)
        (by dsimp [R']; nlinarith [(Finset.mem_filter.mp hkmin_mem).2])
    have hFR : F R' - F (-R') = 4 * (R + 1 / 2) ^ 3 / 3 := by dsimp [F, R']; ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    positivity

/-- **Explicit Finite Moser Lower Bound (for every `n ≥ 1` and every `R ≥ 0`):**
$$n^2 \left(R^2 - \frac{4n^2 - 1}{6}\right) \le \frac{4}{3} \left(R + \frac{1}{2}\right)^3 \cdot M(n).$$ -/
theorem moser_finite_explicit_bound {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (hR : 0 ≤ R) :
    (n : ℝ) ^ 2 * (R ^ 2 - (4 * (n : ℝ) ^ 2 - 1) / 6) ≤
      (4 * (R + 1 / 2) ^ 3 / 3) * (M n : ℝ) := by
  obtain ⟨A, B, hd, hu, hs, hEq⟩ := exists_partition_achieving_M n
  have hdual := discrete_overlap_variational_dual_master (m := 0) hn hd hu hs
    (R ^ 2) 1 (by norm_num) Fin.elim0 Fin.elim0 (fun j => j.elim0)
    (fun _ => (M n : ℝ)) (fun k _ => by rw [← hEq]; exact_mod_cast overlap_le_maxOverlap A B k)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_mul] at hdual
  let c : ℝ := (∑ a ∈ A, (a : ℝ)) / (n : ℝ) - (2 * (n : ℝ) + 1) / 2
  have hrhs : ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
      max (R ^ 2 - ((k : ℝ) - 2 * c) ^ 2) 0 * (M n : ℝ) ≤
      (4 * (R + 1 / 2) ^ 3 / 3) * (M n : ℝ) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (telescoping_quadratic_sum_bound R (2 * c) hR _ _) (Nat.cast_nonneg _)
  have hlhs : (n : ℝ) ^ 2 * (R ^ 2 - (4 * (n : ℝ) ^ 2 - 1) / 6) =
      R ^ 2 * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 - 1) / 6 := by ring
  linarith

/-- Helper: `MinOverlapQuotient` is bounded below by `0` and above by `1`. -/
lemma minOverlapQuotient_bounds (n : ℕ) :
    0 ≤ MinOverlapQuotient n ∧ MinOverlapQuotient n ≤ 1 := by
  refine ⟨by unfold MinOverlapQuotient; positivity, ?_⟩
  unfold MinOverlapQuotient
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rw [div_le_one hpos]
    exact_mod_cast M_le_n n

/-- **Asymptotic Moser Lower Bound (`1 / (2 √2) ≈ 0.353553`):**
Proves `1 / (2 √2) ≤ Filter.atTop.liminf MinOverlapQuotient` from the explicit finite bound
`moser_finite_explicit_bound` at `R = √2 · n`. -/
theorem moser_sqrt2_liminf_bound :
    1 / (2 * Real.sqrt 2) ≤ Filter.atTop.liminf MinOverlapQuotient := by
  have hbdd_above : Filter.atTop.IsCoboundedUnder (· ≥ ·) MinOverlapQuotient := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := (Filter.eventually_map.mp ha).exists
    exact hn.trans (minOverlapQuotient_bounds n).2
  -- Compare against the explicit sequence `g(n) = (n³) / (√2 n + 1/2)³ → 1 / (2 √2)`
  let g : ℕ → ℝ := fun n => ((n : ℝ) / (Real.sqrt 2 * (n : ℝ) + 1 / 2)) ^ 3
  have hg_le : ∀ᶠ n : ℕ in Filter.atTop, g n ≤ MinOverlapQuotient n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hR : 0 ≤ Real.sqrt 2 * (n : ℝ) := by positivity
    have hfin := moser_finite_explicit_bound hn (Real.sqrt 2 * (n : ℝ)) hR
    have hsq2 : (Real.sqrt 2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq2] at hfin
    have hden_pos : 0 < Real.sqrt 2 * (n : ℝ) + 1 / 2 := by positivity
    have hden3_pos : 0 < (Real.sqrt 2 * (n : ℝ) + 1 / 2) ^ 3 := by positivity
    unfold MinOverlapQuotient
    dsimp [g]
    rw [div_pow, div_le_div_iff₀ hden3_pos hpos]
    have h1 : (4 / 3 : ℝ) * (n : ℝ) ^ 4 ≤
        (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 - (4 * (n : ℝ) ^ 2 - 1) / 6) := by
      have : (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 - (4 * (n : ℝ) ^ 2 - 1) / 6) -
          (4 / 3 : ℝ) * (n : ℝ) ^ 4 = (n : ℝ) ^ 2 / 6 := by ring
      have hnn : 0 ≤ (n : ℝ) ^ 2 / 6 := by positivity
      linarith
    have h2 : (4 / 3 : ℝ) * (n : ℝ) ^ 4 ≤
        (4 * (Real.sqrt 2 * (n : ℝ) + 1 / 2) ^ 3 / 3) * (M n : ℝ) := h1.trans hfin
    nlinarith
  have hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝 (1 / (2 * Real.sqrt 2))) := by
    have hbase : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Real.sqrt 2 * (n : ℝ) + 1 / 2))
        Filter.atTop (𝓝 (1 / Real.sqrt 2)) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hden : Filter.Tendsto (fun n : ℕ => Real.sqrt 2 + (1 / 2 : ℝ) / (n : ℝ))
          Filter.atTop (𝓝 (Real.sqrt 2 + 0)) := tendsto_const_nhds.add hinv
      rw [add_zero] at hden
      have hquot : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (Real.sqrt 2 + (1 / 2 : ℝ) / (n : ℝ)))
          Filter.atTop (𝓝 (1 / Real.sqrt 2)) :=
        tendsto_const_nhds.div hden (Real.sqrt_pos.mpr (by norm_num)).ne'
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hpow := hbase.pow 3
    have hval : (1 / Real.sqrt 2) ^ 3 = 1 / (2 * Real.sqrt 2) := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      exact hsq.symm
    rw [hval] at hpow
    exact hpow
  have hlim_eq : Filter.atTop.liminf g = 1 / (2 * Real.sqrt 2) := hg_tendsto.liminf_eq
  rw [← hlim_eq]
  exact Filter.liminf_le_liminf hg_le
    (hg_tendsto.isBoundedUnder_ge) hbdd_above

/-- **Exact Rational Dual Witness (`R = 7n/5`):**
Certifies the exact rational lower bound `485 / 1372 = 0.35349854... ≤ liminf M(n) / n`. -/
theorem exact_rational_dual_witness_485_1372 :
    (485 : ℝ) / 1372 ≤ Filter.atTop.liminf MinOverlapQuotient := by
  have hsq : (485 : ℝ) / 1372 ≤ 1 / (2 * Real.sqrt 2) := by
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    have h1 : (485 * 2 * Real.sqrt 2) ^ 2 ≤ (1372 : ℝ) ^ 2 := by
      have : (485 * 2 * Real.sqrt 2) ^ 2 = 485 ^ 2 * 4 * (Real.sqrt 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact hsq.trans moser_sqrt2_liminf_bound

/-- **Closure of `Erdos36.minimum_overlap.variants.lower.erdos_1955` (`1/4 ≤ liminf`).** -/
theorem erdos_1955_lower_bound :
    (1 : ℝ) / 4 ≤ Filter.atTop.liminf MinOverlapQuotient := by
  have h : (1 : ℝ) / 4 ≤ (485 : ℝ) / 1372 := by norm_num
  exact h.trans exact_rational_dual_witness_485_1372

/-- **Closure of `Erdos36.minimum_overlap.variants.lower.scherk_1955` (`1 - 1/√2 < liminf`).** -/
theorem scherk_1955_lower_bound :
    1 - (Real.sqrt 2)⁻¹ < Filter.atTop.liminf MinOverlapQuotient := by
  have hlt : 1 - (Real.sqrt 2)⁻¹ < 1 / (2 * Real.sqrt 2) := by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : Real.sqrt 2 < 3 / 2 := by nlinarith
    have h2 : 1 - (Real.sqrt 2)⁻¹ = (Real.sqrt 2 - 1) / Real.sqrt 2 := by field_simp
    rw [h2, div_lt_div_iff₀ hs (by positivity)]
    nlinarith
  exact lt_of_lt_of_le hlt moser_sqrt2_liminf_bound

/-- **Closure of `Erdos36.minimum_overlap.variants.lower.swierczkowski_1958` (`(4 - √6)/5 < liminf`).** -/
theorem swierczkowski_1958_lower_bound :
    (4 - Real.sqrt 6) / 5 < Filter.atTop.liminf MinOverlapQuotient := by
  have hlt : (4 - Real.sqrt 6) / 5 < (485 : ℝ) / 1372 := by
    have h6 : (244 / 100 : ℝ) < Real.sqrt 6 := by
      have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
      have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      nlinarith
    linarith
  exact lt_of_lt_of_le hlt exact_rational_dual_witness_485_1372

#print axioms moser_second_moment_identity
#print axioms discrete_fourier_cosine_bound
#print axioms discrete_overlap_variational_dual_master
#print axioms continuous_overlap_variational_dual_master
#print axioms continuous_overlap_moser_sqrt2_bound
#print axioms erdos_1955_finite_bound
#print axioms moser_finite_explicit_bound
#print axioms moser_sqrt2_liminf_bound
#print axioms exact_rational_dual_witness_485_1372
#print axioms erdos_1955_lower_bound
#print axioms scherk_1955_lower_bound
#print axioms swierczkowski_1958_lower_bound

end Discoveries2026.ErdosOverlapVariational
