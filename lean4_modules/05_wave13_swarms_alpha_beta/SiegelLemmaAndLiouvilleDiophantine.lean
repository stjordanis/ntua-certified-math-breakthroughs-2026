/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thue–Siegel's Lemma, Dirichlet Approximation & Liouville's Irrationality-Measure Bound (`BRIDGE_B::05`)

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::05`**
(`BRIDGE_B::05_BOST_SLOPE_INTERPOLATION_DET_TO_ZETA5_CATALAN_EULER_GAMMA_SCHANUEL`),
formalizing the exact discrete pigeonhole and auxiliary-polynomial foundations underlying
transcendence and irrationality proofs (`ζ(5)`, Catalan's `G`, Euler–Mascheroni `γ`,
Schanuel's conjecture, and Dobrowolski/Voutier auxiliary polynomials).

## Main Certified Theorems
1. **Thue–Siegel's Lemma (`siegel_lemma_pigeonhole`)**:
   For ANY integer matrix `A : Matrix (Fin m) (Fin n) ℤ` with entry bound `|A i j| ≤ B`
   and box size `H : ℕ` satisfying `(n * B * H + 1) ^ m < (H + 1) ^ n`, there exists a
   **nonzero** integer vector `x : Fin n → ℤ` with `∀ j, |x j| ≤ H` and `A.mulVec x = 0`.
2. **Effective Explicit Height Corollaries (`siegel_lemma_explicit_height`,
   `siegel_lemma_double_vars`)**:
   - Whenever `0 < m < n` and `(n * B + 1) ^ m < (H + 1) ^ (n - m)` (with `B ≥ 1`),
     a nonzero kernel vector `A.mulVec x = 0` with `|x j| ≤ H` exists unconditionally.
   - In particular, `H = (n * B + 1) ^ m` always works for every `0 < m < n`, and
     `H = n * B + 1` suffices whenever `2 * m < n`.
3. **Dirichlet's Diophantine Approximation Theorem (`dirichlet_diophantine_approximation`,
   `dirichlet_rational_approximation`)**:
   For EVERY real number `α : ℝ` and EVERY positive integer `Q ≥ 1`, there exist integers
   `p : ℤ` and `q : ℕ` with `1 ≤ q ≤ Q`, `|q * α - p| < 1 / Q`, and `|α - p / q| < 1 / (q * Q)`.
4. **Liouville's Irrationality-Measure Bound (`liouville_diophantine_bound`,
   `liouville_irrational_root_lower_bound`)**:
   For ANY integer polynomial `P : ℤ[X]` of degree `d` with a real root `α : ℝ`
   (`P.eval₂ (Int.castRingHom ℝ) α = 0`), and ANY rational `p / q` (`q > 0`) with
   `P(p / q) ≠ 0` and `|α - p / q| ≤ 1`,
   $$1 \le q^d \cdot |\alpha - p/q| \cdot \sum_{k=0}^{d} |P_k| \cdot k \cdot (|\alpha| + 1)^k.$$
   Proved completely algebraically via the geometric-sum identity `a^k - b^k = (a - b) ∑ a^j b^{k-1-j}`
   (zero calculus imports required!).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 Certified Classical Theorems**: Siegel's Lemma, Dirichlet's Approximation Theorem,
  and Liouville's Irrationality-Measure Theorem are unconditionally machine-checked with
  zero `sorry`, zero `native_decide`, and standard axioms only.
- **Open-Problem Caveat**: Irrationality of `ζ(5)`, Catalan's constant `G`, Euler–Mascheroni `γ`,
  and Schanuel's conjecture remain strictly open (or under external community audit).
-/

set_option linter.style.longLine false

namespace Wave13.SiegelLemmaAndLiouvilleDiophantine

open Finset Matrix Polynomial

/-! ## Section 1: Thue–Siegel's Lemma via Dirichlet Pigeonhole -/

/-- For each row `i`, the positive part `P_i = ∑_{j : A i j > 0} A i j` and negative part
`N_i = ∑_{j : A i j < 0} (-A i j)` bound `∑_j A i j * y j` inside `[-N_i * H, P_i * H]`,
an interval of length `(P_i + N_i) * H = (∑_j |A i j|) * H ≤ n * B * H`. -/
lemma mulVec_box_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B H : ℕ)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (y : Fin n → Fin (H + 1)) (i : Fin m) :
    let N_i : ℤ := ∑ j : Fin n, max (-A i j) 0
    0 ≤ (A.mulVec (fun j => (y j : ℤ)) i) + N_i * (H : ℤ) ∧
    (A.mulVec (fun j => (y j : ℤ)) i) + N_i * (H : ℤ) ≤ (n * B * H : ℕ) := by
  intro N_i
  let P_i : ℤ := ∑ j : Fin n, max (A i j) 0
  have hy_nonneg : ∀ j : Fin n, (0 : ℤ) ≤ (y j : ℤ) := fun j => Int.natCast_nonneg _
  have hy_le : ∀ j : Fin n, (y j : ℤ) ≤ (H : ℤ) := fun j => by
    exact_mod_cast Nat.le_of_lt_succ (y j).isLt
  have hlower : -N_i * (H : ℤ) ≤ A.mulVec (fun j => (y j : ℤ)) i := by
    simp only [Matrix.mulVec, dotProduct, N_i, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : -max (-A i j) 0 ≤ A i j := by
      rcases le_total (-A i j) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h2 : -max (-A i j) 0 ≤ 0 := by linarith [le_max_right (-A i j) 0]
    calc
      -(max (-A i j) 0 * (H : ℤ)) = (-max (-A i j) 0) * (H : ℤ) := by ring
      _ ≤ (-max (-A i j) 0) * (y j : ℤ) := by
        nlinarith [hy_le j, h2]
      _ ≤ A i j * (y j : ℤ) := by
        exact mul_le_mul_of_nonneg_right h1 (hy_nonneg j)
  have hupper : A.mulVec (fun j => (y j : ℤ)) i ≤ P_i * (H : ℤ) := by
    simp only [Matrix.mulVec, dotProduct, P_i, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : A i j ≤ max (A i j) 0 := le_max_left _ _
    have h2 : 0 ≤ max (A i j) 0 := le_max_right _ _
    calc
      A i j * (y j : ℤ) ≤ max (A i j) 0 * (y j : ℤ) :=
        mul_le_mul_of_nonneg_right h1 (hy_nonneg j)
      _ ≤ max (A i j) 0 * (H : ℤ) :=
        mul_le_mul_of_nonneg_left (hy_le j) h2
  have hsum_abs : P_i + N_i = ∑ j : Fin n, |A i j| := by
    simp only [P_i, N_i, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_total (A i j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -A i j), abs_of_nonpos h]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith : -A i j ≤ 0), abs_of_nonneg h]
      ring
  have hsum_le : P_i + N_i ≤ (n : ℤ) * (B : ℤ) := by
    rw [hsum_abs]
    calc
      ∑ j : Fin n, |A i j| ≤ ∑ _j : Fin n, (B : ℤ) := Finset.sum_le_sum fun j _ => hA i j
      _ = (n : ℤ) * (B : ℤ) := by simp
  constructor
  · linarith
  · have hH : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
    have hmul : (P_i + N_i) * (H : ℤ) ≤ (n : ℤ) * (B : ℤ) * (H : ℤ) :=
      mul_le_mul_of_nonneg_right hsum_le hH
    push_cast
    linarith

/-- **Thue–Siegel's Lemma (Pigeonhole Form, Tier 1):**
Let `A : Matrix (Fin m) (Fin n) ℤ` have `|A i j| ≤ B` for all `i, j`. For any `H : ℕ` with
`(n * B * H + 1) ^ m < (H + 1) ^ n`, there exists a **nonzero** integer vector `x : Fin n → ℤ`
satisfying `∀ j, |x j| ≤ H` and `A.mulVec x = 0`. -/
theorem siegel_lemma_pigeonhole {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B H : ℕ)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ))
    (hpig : (n * B * H + 1) ^ m < (H + 1) ^ n) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j : Fin n, |x j| ≤ (H : ℤ)) ∧ A.mulVec x = 0 := by
  let N_row : Fin m → ℤ := fun i => ∑ j : Fin n, max (-A i j) 0
  let f : (Fin n → Fin (H + 1)) → (Fin m → Fin (n * B * H + 1)) := fun y i =>
    ⟨(A.mulVec (fun j => (y j : ℤ)) i + N_row i * (H : ℤ)).toNat, by
      have hb := mulVec_box_bounds A B H hA y i
      dsimp only at hb
      change (A.mulVec (fun j => (y j : ℤ)) i + (∑ j : Fin n, max (-A i j) 0) * (H : ℤ)).toNat <
        n * B * H + 1
      omega⟩
  have hcard : Fintype.card (Fin m → Fin (n * B * H + 1)) <
      Fintype.card (Fin n → Fin (H + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact hpig
  obtain ⟨y₁, y₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · intro hx0
    apply hne
    funext j
    have hj : (y₁ j : ℤ) - (y₂ j : ℤ) = 0 := congrFun hx0 j
    apply Fin.ext
    omega
  · intro j
    dsimp only
    have h1 : (y₁ j : ℕ) ≤ H := Nat.le_of_lt_succ (y₁ j).isLt
    have h2 : (y₂ j : ℕ) ≤ H := Nat.le_of_lt_succ (y₂ j).isLt
    rw [abs_le]
    constructor <;> omega
  · funext i
    have hval := congrArg (fun g => (g i).val) hfeq
    dsimp only [f] at hval
    have hb₁ := (mulVec_box_bounds A B H hA y₁ i).1
    have hb₂ := (mulVec_box_bounds A B H hA y₂ i).1
    have hEqInt :
        A.mulVec (fun j => (y₁ j : ℤ)) i + N_row i * (H : ℤ) =
        A.mulVec (fun j => (y₂ j : ℤ)) i + N_row i * (H : ℤ) := by
      dsimp only [N_row] at hval ⊢
      have h1 := Int.toNat_of_nonneg hb₁
      have h2 := Int.toNat_of_nonneg hb₂
      omega
    have hmulEq : A.mulVec (fun j => (y₁ j : ℤ)) i = A.mulVec (fun j => (y₂ j : ℤ)) i := by
      linarith
    have hsub :
        A.mulVec (fun j => (y₁ j : ℤ) - (y₂ j : ℤ)) i =
        A.mulVec (fun j => (y₁ j : ℤ)) i - A.mulVec (fun j => (y₂ j : ℤ)) i := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    simp only [Pi.zero_apply]
    linarith

/-- **Effective Siegel Height Theorem:**
Whenever `m < n`, `B ≥ 1`, and `(n * B) ^ m < (H + 1) ^ (n - m)` (with `H ≥ 1`),
the pigeonhole hypothesis `(n * B * H + 1) ^ m < (H + 1) ^ n` holds automatically,
yielding a nonzero kernel vector bounded by `H`. -/
theorem siegel_lemma_effective_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B H : ℕ)
    (hmn : m < n) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ))
    (hbound : (n * B) ^ m < (H + 1) ^ (n - m)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j : Fin n, |x j| ≤ (H : ℤ)) ∧ A.mulVec x = 0 := by
  have hn : 1 ≤ n := by omega
  have hnB : 1 ≤ n * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hstep : n * B * H + 1 ≤ n * B * (H + 1) := by
    have : 1 ≤ n * B := hnB
    nlinarith
  have hpow1 : (n * B * H + 1) ^ m ≤ (n * B * (H + 1)) ^ m :=
    Nat.pow_le_pow_left hstep m
  have hpow2 : (n * B * (H + 1)) ^ m = (n * B) ^ m * (H + 1) ^ m := mul_pow _ _ _
  have hpow3 : (H + 1) ^ (n - m) * (H + 1) ^ m = (H + 1) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
  have hpig : (n * B * H + 1) ^ m < (H + 1) ^ n := by
    calc
      (n * B * H + 1) ^ m ≤ (n * B) ^ m * (H + 1) ^ m := by rw [← hpow2]; exact hpow1
      _ < (H + 1) ^ (n - m) * (H + 1) ^ m :=
        Nat.mul_lt_mul_of_pos_right hbound (pow_pos (by omega) m)
      _ = (H + 1) ^ n := hpow3
  exact siegel_lemma_pigeonhole A B H hA hpig

/-- **Unconditional Explicit Height `H = (n * B) ^ m`:**
For EVERY `m < n` and `B ≥ 1`, `A.mulVec x = 0` has a nonzero integer solution with
`|x j| ≤ (n * B) ^ m`. -/
theorem siegel_lemma_explicit_height {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : ℕ)
    (hmn : m < n) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j : Fin n, |x j| ≤ ((n * B) ^ m : ℤ)) ∧ A.mulVec x = 0 := by
  let H : ℕ := (n * B) ^ m
  have hH_pos : 1 ≤ H := Nat.one_le_pow m (n * B) (Nat.mul_pos (by omega) hB)
  have hbound : (n * B) ^ m < (H + 1) ^ (n - m) := by
    have h1 : 1 ≤ n - m := by omega
    calc
      (n * B) ^ m < H + 1 := Nat.lt_succ_self H
      _ = (H + 1) ^ 1 := (pow_one _).symm
      _ ≤ (H + 1) ^ (n - m) := Nat.pow_le_pow_right (by omega) h1
  simpa [H] using siegel_lemma_effective_bound A B H hmn hB hH_pos hA hbound

/-- **Linear-Height Corollary when `2 * m ≤ n`:**
When `n ≥ 2 * m` and `m ≥ 1`, `H = n * B` suffices! -/
theorem siegel_lemma_double_vars {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : ℕ)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j : Fin n, |x j| ≤ (n * B : ℤ)) ∧ A.mulVec x = 0 := by
  have hmn : m < n := by omega
  have hH : 1 ≤ n * B := Nat.mul_pos (by omega) hB
  have hbound : (n * B) ^ m < (n * B + 1) ^ (n - m) := by
    have hnm : m ≤ n - m := by omega
    calc
      (n * B) ^ m < (n * B + 1) ^ m := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
      _ ≤ (n * B + 1) ^ (n - m) := Nat.pow_le_pow_right (by omega) hnm
  simpa using siegel_lemma_effective_bound A B (n * B) hmn hB hH hA hbound

/-! ## Section 2: Dirichlet's Diophantine Approximation Theorem -/

/-- **Dirichlet's Approximation Theorem (1842, Tier 1):**
For EVERY real number `α : ℝ` and EVERY positive integer `Q ≥ 1`, there exist `q : ℕ`
and `p : ℤ` with `1 ≤ q ≤ Q` and `|q * α - p| < 1 / Q`. -/
theorem dirichlet_diophantine_approximation (α : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ Q ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  -- Map each k ∈ {0, ..., Q} to the bucket ⌊Q * frac(k * α)⌋ ∈ Fin Q
  let frac : Fin (Q + 1) → ℝ := fun k => Int.fract ((k.val : ℝ) * α)
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * frac k⌋.toNat, by
      have hf0 : 0 ≤ frac k := Int.fract_nonneg _
      have hf1 : frac k < 1 := Int.fract_lt_one _
      have hmul0 : 0 ≤ (Q : ℝ) * frac k := mul_nonneg (le_of_lt hQ_pos) hf0
      have hmul1 : (Q : ℝ) * frac k < (Q : ℝ) := by
        simpa [mul_one] using mul_lt_mul_of_pos_left hf1 hQ_pos
      have hfl0 : 0 ≤ ⌊(Q : ℝ) * frac k⌋ := Int.floor_nonneg.mpr hmul0
      have hfl1 : ⌊(Q : ℝ) * frac k⌋ < (Q : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hmul1)
      omega⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by
    simp
  obtain ⟨k₁, k₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- Order k₁, k₂ so that a < b
  obtain ⟨a, b, hab, hba_eq⟩ :
      ∃ a b : Fin (Q + 1), a.val < b.val ∧ bucket a = bucket b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hbeq⟩
    · exact ⟨k₂, k₁, hgt, hbeq.symm⟩
  let q : ℕ := b.val - a.val
  let p : ℤ := ⌊(b.val : ℝ) * α⌋ - ⌊(a.val : ℝ) * α⌋
  refine ⟨q, p, ?_, ?_, ?_⟩
  · omega
  · have hb_le : b.val ≤ Q := Nat.le_of_lt_succ b.isLt
    omega
  · -- Both Q * frac a and Q * frac b lie in [m, m + 1) for the same integer m
    have hfl_eq : ⌊(Q : ℝ) * frac a⌋ = ⌊(Q : ℝ) * frac b⌋ := by
      have hval := congrArg Fin.val hba_eq
      dsimp only [bucket] at hval
      have ha0 : 0 ≤ ⌊(Q : ℝ) * frac a⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg _))
      have hb0 : 0 ≤ ⌊(Q : ℝ) * frac b⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg _))
      omega
    have ha_lo : (⌊(Q : ℝ) * frac a⌋ : ℝ) ≤ (Q : ℝ) * frac a := Int.floor_le _
    have ha_hi : (Q : ℝ) * frac a < (⌊(Q : ℝ) * frac a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hb_lo : (⌊(Q : ℝ) * frac a⌋ : ℝ) ≤ (Q : ℝ) * frac b := by
      rw [hfl_eq]; exact Int.floor_le _
    have hb_hi : (Q : ℝ) * frac b < (⌊(Q : ℝ) * frac a⌋ : ℝ) + 1 := by
      rw [hfl_eq]; exact Int.lt_floor_add_one _
    have hdiff_scaled : |(Q : ℝ) * frac b - (Q : ℝ) * frac a| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hdiff_eq : (q : ℝ) * α - (p : ℝ) = frac b - frac a := by
      have hq_cast : (q : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
        simp only [q, Nat.cast_sub (le_of_lt hab)]
      simp only [p, frac, Int.fract, hq_cast, Int.cast_sub]
      ring
    rw [hdiff_eq]
    have hfactor : |(Q : ℝ) * (frac b - frac a)| < 1 := by
      simpa [mul_sub] using hdiff_scaled
    rw [abs_mul, abs_of_pos hQ_pos] at hfactor
    rw [lt_div_iff₀ hQ_pos, mul_comm]
    exact hfactor

/-- Standard rational form of Dirichlet's Approximation Theorem:
`|α - p / q| < 1 / (q * Q)` (and hence `< 1 / q^2`). -/
theorem dirichlet_rational_approximation (α : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ Q ∧
      |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ)) := by
  obtain ⟨q, p, hq1, hqQ, hlt⟩ := dirichlet_diophantine_approximation α Q hQ
  refine ⟨q, p, hq1, hqQ, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hrew : α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos]
  calc
    |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ) := hlt
    _ = 1 / ((q : ℝ) * (Q : ℝ)) * (q : ℝ) := by field_simp

/-! ## Section 3: Liouville's Irrationality-Measure Bound (Purely Algebraic Proof) -/

/-- Exact geometric-sum factorization `a^k - b^k = (a - b) * ∑_{j < k} a^j * b^{k - 1 - j}`. -/
lemma pow_sub_pow_eq_mul_sum (a b : ℝ) :
    ∀ k : ℕ, a ^ k - b ^ k = (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ j ∈ Finset.range k, a ^ j * b ^ (k - j) =
        b * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift]
    have ih := pow_sub_pow_eq_mul_sum a b k
    calc
      a ^ (k + 1) - b ^ (k + 1)
          = b * (a ^ k - b ^ k) + (a - b) * a ^ k := by ring
      _ = b * ((a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) + (a - b) * a ^ k := by
        rw [ih]
      _ = (a - b) * (b * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) + a ^ k) := by ring

/-- Upper bound `|a^k - b^k| ≤ |a - b| * k * R^k` whenever `|a| ≤ R`, `|b| ≤ R`, and `1 ≤ R`. -/
lemma abs_pow_sub_pow_le {a b R : ℝ} (hR : 1 ≤ R) (ha : |a| ≤ R) (hb : |b| ≤ R) (k : ℕ) :
    |a ^ k - b ^ k| ≤ |a - b| * (k : ℝ) * R ^ k := by
  rw [pow_sub_pow_eq_mul_sum a b k, abs_mul]
  have hsum : |∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)| ≤ (k : ℝ) * R ^ k := by
    calc
      |∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)|
          ≤ ∑ j ∈ Finset.range k, |a ^ j * b ^ (k - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, R ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < k := Finset.mem_range.mp hj
        rw [abs_mul, abs_pow, abs_pow]
        have hR0 : 0 ≤ R := by linarith
        calc
          |a| ^ j * |b| ^ (k - 1 - j)
              ≤ R ^ j * R ^ (k - 1 - j) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg a) ha j)
              (pow_le_pow_left₀ (abs_nonneg b) hb (k - 1 - j))
              (pow_nonneg (abs_nonneg b) _) (pow_nonneg hR0 _)
          _ = R ^ (j + (k - 1 - j)) := (pow_add R _ _).symm
          _ = R ^ (k - 1) := by
            congr 1
            omega
          _ ≤ R ^ k := pow_le_pow_right₀ hR (Nat.sub_le k 1)
      _ = (k : ℝ) * R ^ k := by simp
  calc
    |a - b| * |∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)|
        ≤ |a - b| * ((k : ℝ) * R ^ k) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |a - b| * (k : ℝ) * R ^ k := by ring

/-- Scaled integer evaluation of `P ∈ ℤ[X]` at `p / q`: `q^d * P(p / q)` is an exact integer! -/
lemma cleared_denom_eval_eq_int (P : ℤ[X]) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (q : ℝ) ^ P.natDegree * Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P =
    ((∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p ^ k * (q : ℤ) ^ (P.natDegree - k) : ℤ) : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (q : ℝ) ^ P.natDegree = (q : ℝ) ^ (P.natDegree - k) * (q : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [div_pow, hpow]
  simp only [Int.coe_castRingHom]
  field_simp

/-- Explicit computable Liouville derivative-majorant constant `M(P, α)`. -/
noncomputable def liouvilleConstant (P : ℤ[X]) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    |(P.coeff k : ℝ)| * (k : ℝ) * (|α| + 1) ^ k

lemma liouvilleConstant_nonneg (P : ℤ[X]) (α : ℝ) : 0 ≤ liouvilleConstant P α := by
  unfold liouvilleConstant
  refine Finset.sum_nonneg fun k _ => ?_
  positivity

/-- **Liouville's Diophantine Approximation Bound (1844, Tier 1):**
Let `P ∈ ℤ[X]` have a real root `α : ℝ` (`eval₂ (Int.castRingHom ℝ) α P = 0`).
For EVERY rational `p / q` (`q > 0`) such that `P(p / q) ≠ 0` and `|α - p / q| ≤ 1`,
$$1 \le q^{\deg P} \cdot |\alpha - p / q| \cdot M(P, \alpha).$$ -/
theorem liouville_diophantine_bound (P : ℤ[X]) (α : ℝ)
    (hroot : Polynomial.eval₂ (Int.castRingHom ℝ) α P = 0)
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hneq : Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P ≠ 0)
    (hclose : |α - (p : ℝ) / (q : ℝ)| ≤ 1) :
    1 ≤ (q : ℝ) ^ P.natDegree * |α - (p : ℝ) / (q : ℝ)| * liouvilleConstant P α := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  -- Step 1: Lower bound |P(p / q)| ≥ 1 / q^d via integrality of cleared denominator
  set N : ℤ := ∑ k ∈ Finset.range (P.natDegree + 1),
    P.coeff k * p ^ k * (q : ℤ) ^ (P.natDegree - k)
  have hclear : (q : ℝ) ^ P.natDegree *
      Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P = (N : ℝ) :=
    cleared_denom_eval_eq_int P p q hq
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hmul0 : (q : ℝ) ^ P.natDegree *
        Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P = 0 := by
      rw [hclear, hN0]; simp
    rcases mul_eq_zero.mp hmul0 with hq0 | hp0
    · exact absurd hq0 (pow_ne_zero _ (ne_of_gt hq_pos))
    · exact hneq hp0
  have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have habs : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast habs
  have hlower : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree *
      |Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P| := by
    calc
      (1 : ℝ) ≤ |(N : ℝ)| := hN_ge1
      _ = |(q : ℝ) ^ P.natDegree *
            Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P| := by
        rw [hclear]
      _ = (q : ℝ) ^ P.natDegree *
            |Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P| := by
        rw [abs_mul, abs_of_pos (pow_pos hq_pos _)]
  -- Step 2: Upper bound |P(p/q)| = |P(α) - P(p/q)| ≤ |α - p/q| * liouvilleConstant P α
  have hR_ge1 : 1 ≤ |α| + 1 := by linarith [abs_nonneg α]
  have ha_le : |α| ≤ |α| + 1 := by linarith
  have hb_le : |(p : ℝ) / (q : ℝ)| ≤ |α| + 1 := by
    have htri : |(p : ℝ) / (q : ℝ)| ≤ |α| + |α - (p : ℝ) / (q : ℝ)| := by
      have heq : (p : ℝ) / (q : ℝ) = α - (α - (p : ℝ) / (q : ℝ)) := by ring
      calc
        |(p : ℝ) / (q : ℝ)| = |α - (α - (p : ℝ) / (q : ℝ))| := congrArg abs heq
        _ ≤ |α| + |α - (p : ℝ) / (q : ℝ)| := abs_sub α (α - (p : ℝ) / (q : ℝ))
    linarith
  have hupper :
      |Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P| ≤
      |α - (p : ℝ) / (q : ℝ)| * liouvilleConstant P α := by
    have hdiff :
        Polynomial.eval₂ (Int.castRingHom ℝ) α P -
        Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k : ℝ) * (α ^ k - ((p : ℝ) / (q : ℝ)) ^ k) := by
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_sub]
    have habs_eq :
        |Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P| =
        |Polynomial.eval₂ (Int.castRingHom ℝ) α P -
          Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P| := by
      rw [hroot, zero_sub, abs_neg]
    rw [habs_eq, hdiff]
    calc
      |∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k : ℝ) * (α ^ k - ((p : ℝ) / (q : ℝ)) ^ k)|
          ≤ ∑ k ∈ Finset.range (P.natDegree + 1),
              |(P.coeff k : ℝ) * (α ^ k - ((p : ℝ) / (q : ℝ)) ^ k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1),
            |(P.coeff k : ℝ)| * (|α - (p : ℝ) / (q : ℝ)| * (k : ℝ) * (|α| + 1) ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le hR_ge1 ha_le hb_le k) (abs_nonneg _)
      _ = |α - (p : ℝ) / (q : ℝ)| * liouvilleConstant P α := by
        unfold liouvilleConstant
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
  -- Step 3: Combine lower and upper bounds
  calc
    (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree *
        |Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P| := hlower
    _ ≤ (q : ℝ) ^ P.natDegree * (|α - (p : ℝ) / (q : ℝ)| * liouvilleConstant P α) :=
      mul_le_mul_of_nonneg_left hupper (pow_nonneg (le_of_lt hq_pos) _)
    _ = (q : ℝ) ^ P.natDegree * |α - (p : ℝ) / (q : ℝ)| * liouvilleConstant P α := by ring

/-- **Liouville's Unconditional Distance Corollary (for ALL rationals `p / q`):**
Even without assuming `|α - p/q| ≤ 1`, setting `c = min 1 (1 / max 1 (liouvilleConstant P α))`
yields `c / q^d ≤ |α - p / q|` for EVERY rational `p / q` with `P(p / q) ≠ 0`. -/
theorem liouville_irrational_root_lower_bound (P : ℤ[X]) (α : ℝ)
    (hroot : Polynomial.eval₂ (Int.castRingHom ℝ) α P = 0)
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hneq : Polynomial.eval₂ (Int.castRingHom ℝ) ((p : ℝ) / (q : ℝ)) P ≠ 0) :
    1 / ((q : ℝ) ^ P.natDegree * max 1 (liouvilleConstant P α)) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqd_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact one_le_pow₀ hq1
  have hM_pos : (0 : ℝ) < max 1 (liouvilleConstant P α) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ P.natDegree * max 1 (liouvilleConstant P α) :=
    mul_pos (pow_pos hq_pos _) hM_pos
  by_cases hclose : |α - (p : ℝ) / (q : ℝ)| ≤ 1
  · have hb := liouville_diophantine_bound P α hroot p q hq hneq hclose
    rw [div_le_iff₀ hden_pos]
    calc
      (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree * |α - (p : ℝ) / (q : ℝ)| * liouvilleConstant P α := hb
      _ ≤ (q : ℝ) ^ P.natDegree * |α - (p : ℝ) / (q : ℝ)| * max 1 (liouvilleConstant P α) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = |α - (p : ℝ) / (q : ℝ)| * ((q : ℝ) ^ P.natDegree * max 1 (liouvilleConstant P α)) := by ring
  · push Not at hclose
    have hden_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree * max 1 (liouvilleConstant P α) := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (q : ℝ) ^ P.natDegree * max 1 (liouvilleConstant P α) :=
          mul_le_mul hqd_ge1 (le_max_left _ _) zero_le_one (by linarith)
    have hfrac_le1 : 1 / ((q : ℝ) ^ P.natDegree * max 1 (liouvilleConstant P α)) ≤ 1 :=
      div_le_one_of_le₀ hden_ge1 (le_of_lt hden_pos)
    linarith

#print axioms siegel_lemma_pigeonhole
#print axioms siegel_lemma_effective_bound
#print axioms siegel_lemma_explicit_height
#print axioms siegel_lemma_double_vars
#print axioms dirichlet_diophantine_approximation
#print axioms dirichlet_rational_approximation
#print axioms liouville_diophantine_bound
#print axioms liouville_irrational_root_lower_bound

end Wave13.SiegelLemmaAndLiouvilleDiophantine
