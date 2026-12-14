/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Johnson Bounds, Elias–Bassalygo Averaging & General Kravchuk Orthogonality

Machine-checked Lean 4.33.1 formalization of the constant-weight coding bounds and
discrete Fourier / Hamming-scheme Kravchuk orthogonality engine backing Delsarte LP
and Grassl BKLC bounds (`GRASSL-BKLC-*`).

## Main Certified Theorems
1. **Binary Restricted Johnson Bound** (`restricted_johnson_bound`):
   For any constant-weight binary code `C ⊆ (Fin n → Bool)` where every codeword has
   exact weight `w` and every pair of distinct codewords has Hamming distance `≥ 2 * δ`
   (equivalently pairwise overlap `≤ w - δ`), exact double-counting of column sums
   `k_i = |{x ∈ C | x i = true}|` + integer Cauchy–Schwarz yields
   `(w² - n * (w - δ)) * |C| ≤ n * δ` whenever `n * (w - δ) < w²`!
2. **Elias–Bassalygo Translation-Averaging Extraction** (`elias_bassalygo_constant_weight_subcode`):
   For ANY binary block code `C ⊆ (Fin n → Bool)` of minimum distance `≥ d` and ANY
   weight `w ≤ n`, averaging over all `2^n` binary translates `y ∈ (Fin n → Bool)` proves
   the existence of a constant-weight subcode `C_w` of weight `w` and minimum distance `≥ d`
   satisfying `|C| * n.choose w ≤ 2 ^ n * |C_w|`.
3. **Combined Elias–Bassalygo Bound** (`elias_bassalygo_bound`):
   Combines translation averaging with the Restricted Johnson Bound to certify for any
   binary code of distance `≥ 2 * δ` and any `w ≤ n` with `n * (w - δ) < w²`:
   `|C| * n.choose w * (w² - n * (w - δ)) ≤ 2 ^ n * n * δ`.
4. **General Binary Kravchuk Polynomials & Exact Discrete Orthogonality for ALL `n`**
   (`kravchuk_zero_left`, `kravchuk_at_zero`, `kravchuk_eq_charSum`,
   `kravchuk_symmetry`, `kravchuk_orthogonality`):
   Defines `kravchuk n r x = ∑ j ∈ range (r + 1), (-1)^j * C(x, j) * C(n - x, r - j)`
   over `ℤ`, proves it equals the exact Walsh–Hadamard character sum over the weight-`r`
   Hamming sphere in `Fin n → ZMod 2`, and derives in full generality for ALL `n, r, s : ℕ`:
   - **Symmetry:** `(n.choose i : ℤ) * kravchuk n r i = (n.choose r : ℤ) * kravchuk n i r`
   - **Discrete Orthogonality:**
     `∑ i ∈ range (n + 1), (n.choose i : ℤ) * kravchuk n r i * kravchuk n s i = if r = s then (2 : ℤ) ^ n * (n.choose r : ℤ) else 0`!

## Epistemic Classification (MATH-INV-01)
- **Tier 1 / Tier 2 Certified General Combinatorial & Harmonic-Analysis Theorems**:
  Every theorem holds for arbitrary `n, r, s, w, δ : ℕ` with zero `sorry`, zero
  `native_decide`, and standard Lean axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace SwarmBeta.JohnsonAndKravchukCodingBounds

open Finset

/-! ### 1. Binary Restricted Johnson Bound & Elias–Bassalygo Bound -/

/-- Support of a binary word `x : Fin n → Bool`. -/
def bSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => x i = true

/-- Hamming weight of a binary word `x : Fin n → Bool`. -/
def bWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (bSupp x).card

/-- Pairwise overlap (inner product over `ℕ`) of two binary words: number of coordinates
    where both are `true`. -/
def bOverlap {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (bSupp x ∩ bSupp y).card

/-- Fundamental weight–distance–overlap identity for binary words:
    `hammingDist x y + 2 * bOverlap x y = bWeight x + bWeight y`. -/
lemma hammingDist_add_two_overlap {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y + 2 * bOverlap x y = bWeight x + bWeight y := by
  have h1 : bWeight x + bWeight y = (bSupp x ∪ bSupp y).card + (bSupp x ∩ bSupp y).card :=
    (Finset.card_union_add_card_inter (bSupp x) (bSupp y)).symm
  have h2 : hammingDist x y + (bSupp x ∩ bSupp y).card = (bSupp x ∪ bSupp y).card := by
    have hdisj : Disjoint (univ.filter fun i : Fin n => x i ≠ y i) (bSupp x ∩ bSupp y) := by
      rw [Finset.disjoint_left]
      intro i hne hinter
      simp only [mem_filter, mem_univ, true_and, mem_inter, bSupp] at hne hinter
      exact hne (hinter.1.trans hinter.2.symm)
    have hunion : (univ.filter fun i : Fin n => x i ≠ y i) ∪ (bSupp x ∩ bSupp y) =
        bSupp x ∪ bSupp y := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_inter, bSupp]
      cases hx : x i <;> cases hy : y i <;> decide
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this
    exact this.symm
  unfold bOverlap
  omega

/-- Integer Cauchy–Schwarz on `Fin n`: `(∑ i, k i)^2 ≤ n * ∑ i, (k i)^2`. -/
lemma sq_sum_fin_le {n : ℕ} (k : Fin n → ℕ) :
    (∑ i : Fin n, k i) ^ 2 ≤ n * ∑ i : Fin n, (k i) ^ 2 := by
  have hZ : (∑ i : Fin n, (k i : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ i : Fin n, (k i : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ i : Fin n, ∑ j : Fin n, ((k i : ℤ) - (k j : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i : Fin n, ∑ j : Fin n, ((k i : ℤ) - (k j : ℤ)) ^ 2 =
        2 * ((n : ℤ) * ∑ i : Fin n, (k i : ℤ) ^ 2 - (∑ i : Fin n, (k i : ℤ)) ^ 2) := by
      have hrow : ∀ i : Fin n, ∑ j : Fin n, ((k i : ℤ) - (k j : ℤ)) ^ 2 =
          (n : ℤ) * (k i : ℤ) ^ 2 - 2 * (k i : ℤ) * (∑ j : Fin n, (k j : ℤ)) +
            ∑ j : Fin n, (k j : ℤ) ^ 2 := by
        intro i
        calc ∑ j : Fin n, ((k i : ℤ) - (k j : ℤ)) ^ 2
            = ∑ j : Fin n, ((k i : ℤ) ^ 2 - 2 * (k i : ℤ) * (k j : ℤ) + (k j : ℤ) ^ 2) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ _j : Fin n, (k i : ℤ) ^ 2) - (∑ j : Fin n, 2 * (k i : ℤ) * (k j : ℤ)) +
                ∑ j : Fin n, (k j : ℤ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (n : ℤ) * (k i : ℤ) ^ 2 - 2 * (k i : ℤ) * (∑ j : Fin n, (k j : ℤ)) +
                ∑ j : Fin n, (k j : ℤ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, ((k i : ℤ) - (k j : ℤ)) ^ 2
          = ∑ i : Fin n, ((n : ℤ) * (k i : ℤ) ^ 2 - 2 * (k i : ℤ) * (∑ j : Fin n, (k j : ℤ)) +
              ∑ j : Fin n, (k j : ℤ) ^ 2) := Finset.sum_congr rfl fun i _ => hrow i
        _ = (n : ℤ) * (∑ i : Fin n, (k i : ℤ) ^ 2) -
              2 * (∑ i : Fin n, (k i : ℤ)) * (∑ j : Fin n, (k j : ℤ)) +
              (n : ℤ) * (∑ j : Fin n, (k j : ℤ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hmid : ∑ i : Fin n, 2 * (k i : ℤ) * (∑ j : Fin n, (k j : ℤ)) =
                2 * (∑ i : Fin n, (k i : ℤ)) * (∑ j : Fin n, (k j : ℤ)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [hmid]
        _ = 2 * ((n : ℤ) * ∑ i : Fin n, (k i : ℤ) ^ 2 - (∑ i : Fin n, (k i : ℤ)) ^ 2) := by ring
    linarith
  exact_mod_cast hZ

/-- **Restricted Binary Johnson Bound**:
    Let `C ⊆ (Fin n → Bool)` be a constant-weight-`w` binary code with pairwise Hamming
    distance `≥ 2 * δ` (`δ ≤ w`). Then:
    `C.card * w ^ 2 ≤ n * (w + (C.card - 1) * (w - δ))` (unconditional form),
    and whenever `n * (w - δ) < w ^ 2`,
    `C.card * (w ^ 2 - n * (w - δ)) ≤ n * δ`. -/
theorem restricted_johnson_bound {n w δ : ℕ} (hδw : δ ≤ w)
    (C : Finset (Fin n → Bool))
    (hwt : ∀ x ∈ C, bWeight x = w)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * δ ≤ hammingDist x y) :
    C.card ^ 2 * w ^ 2 ≤ n * (C.card * w + C.card * (C.card - 1) * (w - δ)) := by
  let col : Fin n → ℕ := fun i => (C.filter fun x => x i = true).card
  have hsum_col : ∑ i : Fin n, col i = C.card * w := by
    calc ∑ i : Fin n, col i
        = ∑ i : Fin n, ∑ x ∈ C, (if x i = true then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro i _; unfold col; rw [Finset.card_filter]
      _ = ∑ x ∈ C, ∑ i : Fin n, (if x i = true then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ x ∈ C, bWeight x := by
          apply Finset.sum_congr rfl; intro x _; unfold bWeight bSupp; rw [Finset.card_filter]
      _ = ∑ _x ∈ C, w := Finset.sum_congr rfl fun x hx => hwt x hx
      _ = C.card * w := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_sq : ∑ i : Fin n, (col i) ^ 2 = ∑ x ∈ C, ∑ y ∈ C, bOverlap x y := by
    have hcoord : ∀ i : Fin n, (col i) ^ 2 =
        ∑ x ∈ C, ∑ y ∈ C, (if x i = true ∧ y i = true then (1 : ℕ) else 0) := by
      intro i
      rw [sq]
      unfold col
      rw [Finset.card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy]
    calc ∑ i : Fin n, (col i) ^ 2
        = ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C, (if x i = true ∧ y i = true then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun i _ => hcoord i
      _ = ∑ x ∈ C, ∑ i : Fin n, ∑ y ∈ C, (if x i = true ∧ y i = true then (1 : ℕ) else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ C, ∑ y ∈ C, ∑ i : Fin n, (if x i = true ∧ y i = true then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro x _
          exact Finset.sum_comm
      _ = ∑ x ∈ C, ∑ y ∈ C, bOverlap x y := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          unfold bOverlap bSupp
          have hmem : ∀ i : Fin n, (i ∈ univ.filter (fun j => x j = true) ∩
              univ.filter (fun j => y j = true)) ↔ (x i = true ∧ y i = true) := fun i => by
            simp [mem_inter]
          have hfilt : (univ.filter (fun j => x j = true) ∩ univ.filter (fun j => y j = true)) =
              univ.filter (fun i : Fin n => x i = true ∧ y i = true) := by
            ext i; simp [hmem]
          rw [hfilt, Finset.card_filter]
  have hov_ub : ∑ x ∈ C, ∑ y ∈ C, bOverlap x y ≤ C.card * w + C.card * (C.card - 1) * (w - δ) := by
    have hinner : ∀ x ∈ C, ∑ y ∈ C, bOverlap x y ≤ w + (C.card - 1) * (w - δ) := by
      intro x hx
      rw [← Finset.add_sum_erase C _ hx]
      have hdiag : bOverlap x x = w := by
        unfold bOverlap; rw [Finset.inter_self]; exact hwt x hx
      have hoff : ∑ y ∈ C.erase x, bOverlap x y ≤ (C.card - 1) * (w - δ) := by
        calc ∑ y ∈ C.erase x, bOverlap x y
            ≤ ∑ _y ∈ C.erase x, (w - δ) := by
              apply Finset.sum_le_sum
              intro y hy
              have hyC : y ∈ C := Finset.mem_of_mem_erase hy
              have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
              have hd := hdist x hx y hyC hne
              have hid := hammingDist_add_two_overlap x y
              rw [hwt x hx, hwt y hyC] at hid
              omega
          _ = (C.card - 1) * (w - δ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
      omega
    calc ∑ x ∈ C, ∑ y ∈ C, bOverlap x y
        ≤ ∑ _x ∈ C, (w + (C.card - 1) * (w - δ)) := Finset.sum_le_sum hinner
      _ = C.card * (w + (C.card - 1) * (w - δ)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = C.card * w + C.card * (C.card - 1) * (w - δ) := by ring
  have hcs := sq_sum_fin_le col
  rw [hsum_col, hsum_sq, mul_pow] at hcs
  exact hcs.trans (Nat.mul_le_mul_left n hov_ub)

/-- Explicit division-free **Restricted Johnson Bound**:
    whenever `n * (w - δ) < w ^ 2`, `C.card * (w ^ 2 - n * (w - δ)) ≤ n * δ`. -/
theorem restricted_johnson_explicit {n w δ : ℕ} (hδw : δ ≤ w)
    (C : Finset (Fin n → Bool))
    (hwt : ∀ x ∈ C, bWeight x = w)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * δ ≤ hammingDist x y)
    (hreg : n * (w - δ) < w ^ 2) :
    C.card * (w ^ 2 - n * (w - δ)) ≤ n * δ := by
  have h := restricted_johnson_bound hδw C hwt hdist
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · simp [h0]
  · have hcancel : C.card * w ^ 2 ≤ n * (w + (C.card - 1) * (w - δ)) := by
      have hmul : C.card * (C.card * w ^ 2) ≤ C.card * (n * (w + (C.card - 1) * (w - δ))) := by
        calc C.card * (C.card * w ^ 2) = C.card ^ 2 * w ^ 2 := by ring
          _ ≤ n * (C.card * w + C.card * (C.card - 1) * (w - δ)) := h
          _ = C.card * (n * (w + (C.card - 1) * (w - δ))) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
    have hZ : (C.card : ℤ) * ((w : ℤ) ^ 2 - (n : ℤ) * ((w - δ : ℕ) : ℤ)) ≤ (n : ℤ) * (δ : ℤ) := by
      have hc1 : ((C.card - 1 : ℕ) : ℤ) = (C.card : ℤ) - 1 := Nat.cast_sub hpos
      have hwδ : ((w - δ : ℕ) : ℤ) = (w : ℤ) - (δ : ℤ) := Nat.cast_sub hδw
      have h1 : (C.card : ℤ) * (w : ℤ) ^ 2 ≤
          (n : ℤ) * ((w : ℤ) + ((C.card : ℤ) - 1) * ((w - δ : ℕ) : ℤ)) := by
        rw [← hc1]
        exact_mod_cast hcancel
      nlinarith [hwδ]
    have hsub : ((w ^ 2 - n * (w - δ) : ℕ) : ℤ) = (w : ℤ) ^ 2 - (n : ℤ) * ((w - δ : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hreg)]
      push_cast
      ring
    have : ((C.card * (w ^ 2 - n * (w - δ)) : ℕ) : ℤ) ≤ ((n * δ : ℕ) : ℤ) := by
      push_cast [hsub]
      exact hZ
    exact_mod_cast this

/-- Coordinatewise XOR on `Fin n → Bool`. -/
def bXor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)

lemma bXor_involutive {n : ℕ} (x y : Fin n → Bool) : bXor (bXor x y) y = x := by
  funext i; unfold bXor; cases x i <;> cases y i <;> rfl

lemma hammingDist_bXor {n : ℕ} (x y z : Fin n → Bool) :
    hammingDist (bXor x z) (bXor y z) = hammingDist x y := by
  unfold hammingDist bXor
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  cases x i <;> cases y i <;> cases z i <;> decide

/-- Exact number of binary words of length `n` and weight `w`: `n.choose w`. -/
lemma card_bWeight (n w : ℕ) :
    (univ.filter fun x : Fin n → Bool => bWeight x = w).card = n.choose w := by
  classical
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := bSupp
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun x => by
        funext i; simp only [bSupp, mem_filter, mem_univ, true_and]; cases x i <;> decide
      right_inv := fun s => by
        ext i; simp [bSupp] }
  have h1 : (univ.filter fun x : Fin n → Bool => bWeight x = w).card =
      (powersetCard w (univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => bSupp x) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter] at hx
      exact mem_powersetCard.mpr ⟨subset_univ _, hx.2⟩
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro s hs
      have hsc := (mem_powersetCard.mp hs).2
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      change (bSupp (e.symm s)).card = w
      have : bSupp (e.symm s) = s := e.apply_symm_apply s
      rw [this, hsc]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Elias–Bassalygo Translation-Averaging Subcode Extraction**:
    Every binary code `C ⊆ (Fin n → Bool)` of minimum distance `≥ d` admits a constant-weight
    subcode `C_w` of weight `w` and minimum distance `≥ d` with
    `C.card * n.choose w ≤ 2 ^ n * C_w.card`. -/
theorem elias_bassalygo_constant_weight_subcode {n d w : ℕ}
    (C : Finset (Fin n → Bool))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    ∃ Cw : Finset (Fin n → Bool),
      (∀ x ∈ Cw, bWeight x = w) ∧
      (∀ x ∈ Cw, ∀ y ∈ Cw, x ≠ y → d ≤ hammingDist x y) ∧
      C.card * n.choose w ≤ 2 ^ n * Cw.card := by
  let sub : (Fin n → Bool) → Finset (Fin n → Bool) :=
    fun z => (C.image (fun x => bXor x z)).filter fun v => bWeight v = w
  -- Sum of `(sub z).card` over all `2^n` translates `z` equals `C.card * n.choose w`:
  have hsum : ∑ z : Fin n → Bool, (sub z).card = C.card * n.choose w := by
    have hinj : ∀ z : Fin n → Bool, Function.Injective (fun x : Fin n → Bool => bXor x z) := by
      intro z x y hxy
      have := congrArg (fun u => bXor u z) hxy
      simpa [bXor_involutive] using this
    calc ∑ z : Fin n → Bool, (sub z).card
        = ∑ z : Fin n → Bool, (C.filter fun x => bWeight (bXor x z) = w).card := by
          apply Finset.sum_congr rfl
          intro z _
          refine (Finset.card_bij (fun x _ => bXor x z) ?_ ?_ ?_).symm
          · intro x hx
            simp only [mem_filter] at hx
            exact mem_filter.mpr ⟨mem_image_of_mem _ hx.1, hx.2⟩
          · intro x1 _ x2 _ h; exact hinj z h
          · intro v hv
            simp only [sub, mem_filter, mem_image] at hv
            rcases hv.1 with ⟨x, hxC, rfl⟩
            exact ⟨x, mem_filter.mpr ⟨hxC, hv.2⟩, rfl⟩
      _ = ∑ z : Fin n → Bool, ∑ x ∈ C, (if bWeight (bXor x z) = w then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro z _; rw [Finset.card_filter]
      _ = ∑ x ∈ C, ∑ z : Fin n → Bool, (if bWeight (bXor x z) = w then (1 : ℕ) else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ C, (univ.filter fun z : Fin n → Bool => bWeight (bXor x z) = w).card := by
          apply Finset.sum_congr rfl; intro x _; rw [Finset.card_filter]
      _ = ∑ _x ∈ C, n.choose w := by
          apply Finset.sum_congr rfl; intro x _
          rw [← card_bWeight n w]
          refine Finset.card_bij (fun z _ => bXor x z) ?_ ?_ ?_
          · intro z hz
            simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz
          · intro z1 _ z2 _ h
            funext i
            have hi := congrFun h i
            simp only [bXor] at hi
            cases hx : x i <;> cases h1 : z1 i <;> cases h2 : z2 i <;> simp_all
          · intro v hv
            refine ⟨bXor x v, ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and] at hv ⊢
              have hxx : bXor x (bXor x v) = v := by
                funext i; simp only [bXor]; cases x i <;> cases v i <;> rfl
              rwa [hxx]
            · funext i; simp only [bXor]; cases x i <;> cases v i <;> rfl
      _ = C.card * n.choose w := by rw [Finset.sum_const, smul_eq_mul]
  have hne : (univ : Finset (Fin n → Bool)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  obtain ⟨z0, _, hz0max⟩ := (univ : Finset (Fin n → Bool)).exists_max_image (fun z => (sub z).card) hne
  refine ⟨sub z0, ?_, ?_, ?_⟩
  · intro v hv; exact (mem_filter.mp hv).2
  · intro u hu v hv huv
    have hu_im := (mem_filter.mp hu).1
    have hv_im := (mem_filter.mp hv).1
    rcases mem_image.mp hu_im with ⟨x, hxC, rfl⟩
    rcases mem_image.mp hv_im with ⟨y, hyC, rfl⟩
    rw [hammingDist_bXor]
    exact hdist x hxC y hyC (fun hxy => huv (by rw [hxy]))
  · calc C.card * n.choose w
        = ∑ z : Fin n → Bool, (sub z).card := hsum.symm
      _ ≤ ∑ _z : Fin n → Bool, (sub z0).card := Finset.sum_le_sum fun z hz => hz0max z hz
      _ = (univ : Finset (Fin n → Bool)).card * (sub z0).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ n * (sub z0).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Combined Elias–Bassalygo Bound**:
    For any binary code `C ⊆ (Fin n → Bool)` of minimum distance `≥ 2 * δ` and any `w` with
    `δ ≤ w` and `n * (w - δ) < w ^ 2`:
    `C.card * n.choose w * (w ^ 2 - n * (w - δ)) ≤ 2 ^ n * n * δ`. -/
theorem elias_bassalygo_bound {n w δ : ℕ} (hδw : δ ≤ w) (hreg : n * (w - δ) < w ^ 2)
    (C : Finset (Fin n → Bool))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * δ ≤ hammingDist x y) :
    C.card * n.choose w * (w ^ 2 - n * (w - δ)) ≤ 2 ^ n * (n * δ) := by
  obtain ⟨Cw, hwt, hCw_dist, havg⟩ := elias_bassalygo_constant_weight_subcode (w := w) C hdist
  have hj := restricted_johnson_explicit hδw Cw hwt hCw_dist hreg
  calc C.card * n.choose w * (w ^ 2 - n * (w - δ))
      ≤ (2 ^ n * Cw.card) * (w ^ 2 - n * (w - δ)) := Nat.mul_le_mul_right _ havg
    _ = 2 ^ n * (Cw.card * (w ^ 2 - n * (w - δ))) := by ring
    _ ≤ 2 ^ n * (n * δ) := Nat.mul_le_mul_left _ hj

/-! ### 2. General Binary Kravchuk Polynomials & Discrete Orthogonality for ALL `n` -/

/-- Binary Kravchuk polynomial `K_r(x; n) = ∑_{j=0}^r (-1)^j C(x, j) C(n - x, r - j)`. -/
def kravchuk (n r x : ℕ) : ℤ :=
  ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (x.choose j : ℤ) * ((n - x).choose (r - j) : ℤ)

theorem kravchuk_zero_left (n x : ℕ) : kravchuk n 0 x = 1 := by
  simp [kravchuk]

theorem kravchuk_at_zero (n r : ℕ) : kravchuk n r 0 = (n.choose r : ℤ) := by
  rw [kravchuk, Finset.sum_range_succ']
  simp [Nat.choose_zero_succ]

/-- Signed binary Walsh–Hadamard character `χ(x, y) = (-1)^{|supp(x) ∩ supp(y)|} ∈ {±1} ⊂ ℤ`. -/
def walshChar {n : ℕ} (x y : Fin n → Bool) : ℤ :=
  (-1 : ℤ) ^ bOverlap x y

lemma walshChar_symm {n : ℕ} (x y : Fin n → Bool) : walshChar x y = walshChar y x := by
  unfold walshChar bOverlap
  rw [Finset.inter_comm]

/-- Character orthogonality on `(Fin n → Bool)`:
    `∑_z χ(x, z) * χ(y, z) = if x = y then 2^n else 0`. -/
lemma walsh_orthogonality {n : ℕ} (x y : Fin n → Bool) :
    ∑ z : Fin n → Bool, walshChar x z * walshChar y z =
      if x = y then (2 : ℤ) ^ n else 0 := by
  -- Express `walshChar x z * walshChar y z` as a coordinatewise product over `i : Fin n`:
  have hprod : ∀ z : Fin n → Bool,
      walshChar x z * walshChar y z =
        ∏ i : Fin n, (if (x i != y i) && z i then (-1 : ℤ) else 1) := by
    intro z
    have hfactor : ∀ u : Fin n → Bool,
        walshChar u z = ∏ i : Fin n, (if u i && z i then (-1 : ℤ) else 1) := by
      intro u
      unfold walshChar bOverlap bSupp
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      apply congrArg Finset.card
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_inter]
      cases u i <;> cases z i <;> decide
    rw [hfactor x, hfactor y, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases x i <;> cases y i <;> cases z i <;> decide
  simp_rw [hprod]
  -- Swap sum over `z : Fin n → Bool` and product over `i : Fin n` via `Fintype.prod_sum`!
  have hswap : (∑ z : Fin n → Bool, ∏ i : Fin n, (if (x i != y i) && z i then (-1 : ℤ) else 1)) =
      ∏ i : Fin n, ∑ b : Bool, (if (x i != y i) && b then (-1 : ℤ) else 1) :=
    (Fintype.prod_sum (fun i b => if (x i != y i) && b then (-1 : ℤ) else 1)).symm
  rw [hswap]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    apply Finset.prod_eq_zero (mem_univ i0)
    have hbne : (x i0 != y i0) = true := bne_iff_ne.mpr hi0
    simp [hbne]

/-- **Kravchuk-as-Character-Sum Identity**:
    For ANY binary word `x : Fin n → Bool` of Hamming weight `i = bWeight x`, the sum of
    Walsh characters over all weight-`r` words equals `kravchuk n r i`! -/
theorem kravchuk_eq_walsh_sphere_sum {n r : ℕ} (x : Fin n → Bool) :
    ∑ y ∈ univ.filter (fun y : Fin n → Bool => bWeight y = r), walshChar x y =
      kravchuk n r (bWeight x) := by
  classical
  -- Partition weight-`r` words `y` by overlap size `j = |(bSupp x) ∩ (bSupp y)| ∈ range (r + 1)`.
  have hpart : (univ.filter fun y : Fin n → Bool => bWeight y = r) =
      (range (r + 1)).biUnion
        (fun j => univ.filter fun y : Fin n → Bool => bWeight y = r ∧ bOverlap x y = j) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Nat.lt_succ_iff]
    constructor
    · intro hy
      refine ⟨bOverlap x y, ?_, hy, rfl⟩
      unfold bOverlap
      have : (bSupp x ∩ bSupp y).card ≤ (bSupp y).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hwy : (bSupp y).card = r := hy
      omega
    · rintro ⟨_, _, hy, _⟩; exact hy
  rw [hpart, Finset.sum_biUnion]
  · unfold kravchuk
    apply Finset.sum_congr rfl
    intro j hj_range
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj_range)
    have hconst : ∑ y ∈ univ.filter (fun y : Fin n → Bool => bWeight y = r ∧ bOverlap x y = j),
          walshChar x y =
        ((univ.filter (fun y : Fin n → Bool => bWeight y = r ∧ bOverlap x y = j)).card : ℤ) *
          (-1 : ℤ) ^ j := by
      have h1 : ∀ y ∈ univ.filter (fun y : Fin n → Bool => bWeight y = r ∧ bOverlap x y = j),
          walshChar x y = (-1 : ℤ) ^ j := fun y hy => by
        unfold walshChar; rw [(mem_filter.mp hy).2.2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    -- Count `{y | bWeight y = r ∧ bOverlap x y = j} = C(bWeight x, j) * C(n - bWeight x, r - j)`
    have hcnt : (univ.filter fun y : Fin n → Bool => bWeight y = r ∧ bOverlap x y = j).card =
        (bWeight x).choose j * (n - bWeight x).choose (r - j) := by
      let Sx := bSupp x
      let T := powersetCard j Sx ×ˢ powersetCard (r - j) Sxᶜ
      have hTcard : T.card = (bWeight x).choose j * (n - bWeight x).choose (r - j) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_compl, Fintype.card_fin]
        rfl
      rw [← hTcard]
      refine Finset.card_bij (fun y _ => (bSupp y ∩ Sx, bSupp y \ Sx)) ?_ ?_ ?_
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        rw [Finset.mem_product, mem_powersetCard, mem_powersetCard]
        have hinter_card : (bSupp y ∩ Sx).card = j := by
          rw [Finset.inter_comm]; exact hy.2
        have hsdiff_sub : bSupp y \ Sx ⊆ Sxᶜ := by
          intro i hi; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
        have hsdiff_card : (bSupp y \ Sx).card = r - j := by
          have := Finset.card_sdiff_add_card_inter (bSupp y) Sx
          have hwy : (bSupp y).card = r := hy.1
          omega
        exact ⟨⟨Finset.inter_subset_right, hinter_card⟩, ⟨hsdiff_sub, hsdiff_card⟩⟩
      · intro y1 _ y2 _ heq
        have h1 : bSupp y1 ∩ Sx = bSupp y2 ∩ Sx := congrArg Prod.fst heq
        have h2 : bSupp y1 \ Sx = bSupp y2 \ Sx := congrArg Prod.snd heq
        have hsupp : bSupp y1 = bSupp y2 := by
          rw [← Finset.sdiff_union_inter (bSupp y1) Sx, ← Finset.sdiff_union_inter (bSupp y2) Sx,
            h1, h2]
        funext i
        have hi : i ∈ bSupp y1 ↔ i ∈ bSupp y2 := by rw [hsupp]
        simp only [bSupp, mem_filter, mem_univ, true_and] at hi
        cases h1i : y1 i <;> cases h2i : y2 i <;> simp_all
      · rintro ⟨A, B⟩ hAB
        rw [Finset.mem_product, mem_powersetCard, mem_powersetCard] at hAB
        rcases hAB with ⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩
        let y : Fin n → Bool := fun i => decide (i ∈ A ∪ B)
        have hySupp : bSupp y = A ∪ B := by
          ext i; simp [bSupp, y]
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro i hiA hiB
          exact (Finset.mem_compl.mp (hBsub hiB)) (hAsub hiA)
        have hAinter : (A ∪ B) ∩ Sx = A := by
          ext i
          simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨hiA | hiB, hiSx⟩
            · exact hiA
            · exact False.elim ((Finset.mem_compl.mp (hBsub hiB)) hiSx)
          · intro hiA; exact ⟨Or.inl hiA, hAsub hiA⟩
        have hBsdiff : (A ∪ B) \ Sx = B := by
          ext i
          simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨hiA | hiB, hiNSx⟩
            · exact False.elim (hiNSx (hAsub hiA))
            · exact hiB
          · intro hiB; exact ⟨Or.inr hiB, Finset.mem_compl.mp (hBsub hiB)⟩
        refine ⟨y, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, ?_, ?_⟩
          · unfold bWeight; rw [hySupp, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
          · unfold bOverlap; rw [hySupp, Finset.inter_comm, hAinter, hAcard]
        · ext1 <;> simp [hySupp, hAinter, hBsdiff]
    rw [hcnt]
    push_cast
    ring
  · intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hne ((mem_filter.mp hy1).2.2.symm.trans (mem_filter.mp hy2).2.2)

/-- **General Kravchuk Symmetry Identity** for ALL `n, r, i : ℕ`:
    `C(n, i) * K_r(i; n) = C(n, r) * K_i(r; n)`. -/
theorem kravchuk_symmetry (n r i : ℕ) :
    (n.choose i : ℤ) * kravchuk n r i = (n.choose r : ℤ) * kravchuk n i r := by
  let Si := univ.filter fun x : Fin n → Bool => bWeight x = i
  let Sr := univ.filter fun y : Fin n → Bool => bWeight y = r
  have hLHS : ∑ x ∈ Si, ∑ y ∈ Sr, walshChar x y = (n.choose i : ℤ) * kravchuk n r i := by
    have h1 : ∀ x ∈ Si, ∑ y ∈ Sr, walshChar x y = kravchuk n r i := fun x hx => by
      rw [kravchuk_eq_walsh_sphere_sum, (mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_bWeight]
  have hRHS : ∑ y ∈ Sr, ∑ x ∈ Si, walshChar y x = (n.choose r : ℤ) * kravchuk n i r := by
    have h1 : ∀ y ∈ Sr, ∑ x ∈ Si, walshChar y x = kravchuk n i r := fun y hy => by
      rw [kravchuk_eq_walsh_sphere_sum, (mem_filter.mp hy).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_bWeight]
  rw [← hLHS, ← hRHS, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact walshChar_symm x y

/-- **General Binary Kravchuk Discrete Orthogonality Theorem** for ALL `n, r, s : ℕ` (`r, s ≤ n`):
    `∑_{i=0}^n C(n, i) * K_r(i; n) * K_s(i; n) = if r = s then 2^n * C(n, r) else 0`. -/
theorem kravchuk_orthogonality (n r s : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℤ) * kravchuk n r i * kravchuk n s i =
      if r = s then (2 : ℤ) ^ n * (n.choose r : ℤ) else 0 := by
  let Sr := univ.filter fun x : Fin n → Bool => bWeight x = r
  let Ss := univ.filter fun y : Fin n → Bool => bWeight y = s
  -- Compute `∑ z : Fin n → Bool, (∑ x ∈ Sr, χ(x, z)) * (∑ y ∈ Ss, χ(y, z))` in two ways!
  have hLHS : ∑ z : Fin n → Bool, (∑ x ∈ Sr, walshChar x z) * (∑ y ∈ Ss, walshChar y z) =
      ∑ i ∈ range (n + 1), (n.choose i : ℤ) * kravchuk n r i * kravchuk n s i := by
    have hpart : (univ : Finset (Fin n → Bool)) =
        (range (n + 1)).biUnion (fun i => univ.filter fun z : Fin n → Bool => bWeight z = i) := by
      ext z
      simp only [mem_univ, mem_biUnion, mem_range, Nat.lt_succ_iff, mem_filter, true_and, true_iff]
      refine ⟨bWeight z, ?_, rfl⟩
      calc bWeight z = (bSupp z).card := rfl
        _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      have hterm : ∀ z ∈ univ.filter (fun z : Fin n → Bool => bWeight z = i),
          (∑ x ∈ Sr, walshChar x z) * (∑ y ∈ Ss, walshChar y z) =
            kravchuk n r i * kravchuk n s i := by
        intro z hz
        have hwr : ∑ x ∈ Sr, walshChar x z = kravchuk n r i := by
          have hsym : ∑ x ∈ Sr, walshChar x z = ∑ x ∈ Sr, walshChar z x :=
            Finset.sum_congr rfl fun x _ => walshChar_symm x z
          rw [hsym, kravchuk_eq_walsh_sphere_sum, (mem_filter.mp hz).2]
        have hws : ∑ y ∈ Ss, walshChar y z = kravchuk n s i := by
          have hsym : ∑ y ∈ Ss, walshChar y z = ∑ y ∈ Ss, walshChar z y :=
            Finset.sum_congr rfl fun y _ => walshChar_symm y z
          rw [hsym, kravchuk_eq_walsh_sphere_sum, (mem_filter.mp hz).2]
        rw [hwr, hws]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_bWeight]
      ring
    · intro i1 _ i2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact hne ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
  have hRHS : ∑ z : Fin n → Bool, (∑ x ∈ Sr, walshChar x z) * (∑ y ∈ Ss, walshChar y z) =
      if r = s then (2 : ℤ) ^ n * (n.choose r : ℤ) else 0 := by
    have hexp : ∑ z : Fin n → Bool, (∑ x ∈ Sr, walshChar x z) * (∑ y ∈ Ss, walshChar y z) =
        ∑ x ∈ Sr, ∑ y ∈ Ss, ∑ z : Fin n → Bool, walshChar x z * walshChar y z := by
      calc ∑ z : Fin n → Bool, (∑ x ∈ Sr, walshChar x z) * (∑ y ∈ Ss, walshChar y z)
          = ∑ z : Fin n → Bool, ∑ x ∈ Sr, ∑ y ∈ Ss, walshChar x z * walshChar y z := by
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
        _ = ∑ x ∈ Sr, ∑ z : Fin n → Bool, ∑ y ∈ Ss, walshChar x z * walshChar y z :=
            Finset.sum_comm
        _ = ∑ x ∈ Sr, ∑ y ∈ Ss, ∑ z : Fin n → Bool, walshChar x z * walshChar y z := by
            apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
    rw [hexp]
    simp_rw [walsh_orthogonality]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      have hinner : ∀ x ∈ Sr, ∑ y ∈ Sr, (if x = y then (2 : ℤ) ^ n else 0) = (2 : ℤ) ^ n := by
        intro x hx
        rw [Finset.sum_ite_eq, if_pos hx]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_bWeight]
      ring
    · rw [if_neg hrs]
      apply Finset.sum_eq_zero; intro x hx
      apply Finset.sum_eq_zero; intro y hy
      have hne : x ≠ y := by
        intro hxy; subst hxy
        exact hrs ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
      rw [if_neg hne]
  rw [← hLHS, hRHS]

end SwarmBeta.JohnsonAndKravchukCodingBounds
