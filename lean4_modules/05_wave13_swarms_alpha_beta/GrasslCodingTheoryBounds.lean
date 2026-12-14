/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical & Linear Coding-Theory Bounds for the Grassl BKLC Campaign

Machine-checked Lean 4.33.1 formalization of the five foundational algebraic and
combinatorial bounds governing finite block codes over any finite alphabet `α` of size
`q = Fintype.card α` and linear `[n, k, d]_q` codes over finite fields `F`, directly
backing our Grassl `codetables.de` BKLC/QECC campaign (`GRASSL-BKLC-*`, `WP13G`).

## Main Certified Theorems
1. **q-ary Singleton Bound** (`singleton_bound`, `linear_singleton_bound`):
   For any block code `C ⊆ αⁿ` of minimum Hamming distance `d` (`1 ≤ d ≤ n`),
   `|C| ≤ q ^ (n - d + 1)`. For an `F`-linear subspace `C ≤ (Fin n → F)` with
   nonzero minimum weight `≥ d`, `Module.finrank F C ≤ n - d + 1`.
2. **Exact Hamming Ball Cardinality** (`card_hammingSphere`, `card_hammingBall`):
   For every center `c : Fin n → α`, the Hamming sphere of radius `r` has exact size
   `n.choose r * (q - 1) ^ r`, and the closed Hamming ball of radius `t` has exact size
   `∑ r ∈ Finset.range (t + 1), n.choose r * (q - 1) ^ r`.
3. **q-ary Sphere-Packing (Hamming) Bound** (`hamming_sphere_packing_bound`):
   For any block code `C ⊆ αⁿ` with minimum distance `≥ d` and `2 * t + 1 ≤ d`,
   `|C| * (∑ r ∈ Finset.range (t + 1), n.choose r * (q - 1) ^ r) ≤ q ^ n`.
4. **q-ary Gilbert–Varshamov Existence Bound** (`gilbert_varshamov_bound`):
   For every `n, d : ℕ` with `1 ≤ d` and finite alphabet `α` (`q = |α|`),
   there exists a code `C ⊆ αⁿ` with pairwise Hamming distance `≥ d` satisfying
   `q ^ n ≤ |C| * (∑ r ∈ Finset.range d, n.choose r * (q - 1) ^ r)`.
5. **General q-ary Plotkin Bound** (`plotkin_double_count`, `plotkin_bound_qary`,
   `plotkin_bound_explicit`):
   Via exact coordinatewise Cauchy–Schwarz / double-counting over all ordered pairs
   of distinct codewords in `C ⊆ αⁿ`,
   `q * d * |C| * (|C| - 1) ≤ (q - 1) * n * |C| ^ 2`,
   hence whenever `(q - 1) * n < q * d`,
   `|C| * (q * d - (q - 1) * n) ≤ q * d`.
6. **Griesmer Bound for Linear Codes** (`residual_code_distance`, `griesmer_bound_linear`):
   For any `F`-linear code `C ≤ (Fin n → F)` of dimension `k = finrank F C` and minimum
   Hamming weight `d ≥ 1` over a finite field `F` with `q = Fintype.card F`,
   puncturing onto the zero-support of a minimum-weight codeword yields a residual linear
   code of length `n - d`, dimension `k - 1`, and minimum distance `≥ ⌈d / q⌉`, proving by
   induction on `k` the full Griesmer bound:
   `n ≥ ∑ i ∈ Finset.range k, (d + q ^ i - 1) / q ^ i`.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 / Tier 2 Certified General Structural Theorems**: Every bound is proved in full
  generality for arbitrary parameters `(n, k, d, q)` with zero `sorry`, zero `native_decide`,
  and standard Lean axioms `{propext, Classical.choice, Quot.sound}` only. Open Grassl
  table gaps remain strictly open until concrete SAT/SDP witnesses settle them.
-/

namespace SwarmBeta.GrasslCodingTheoryBounds

open Finset

/-! ### 1. q-ary Singleton Bound (Arbitrary & Linear Codes) -/

/-- The set of the last `d - 1` coordinates of `Fin n` has exact cardinality `d - 1`. -/
theorem card_tail_coords {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (univ.filter fun i : Fin n => n - d + 1 ≤ i.val).card = d - 1 := by
  have hmap : (univ.filter fun i : Fin n => n - d + 1 ≤ i.val).map Fin.valEmbedding =
      Finset.Ico (n - d + 1) n := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
  omega

/-- **q-ary Singleton Bound** for arbitrary block codes `C ⊆ αⁿ`. -/
theorem singleton_bound {α : Type*} [Fintype α] [DecidableEq α] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (C : Finset (Fin n → α))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card ≤ Fintype.card α ^ (n - d + 1) := by
  have hle : n - d + 1 ≤ n := by omega
  let f : (Fin n → α) → (Fin (n - d + 1) → α) := fun x i => x (Fin.castLE hle i)
  have hinj : Set.InjOn f C := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hC x hx y hy hne
    have hsub : (univ.filter fun i : Fin n => x i ≠ y i) ⊆
        (univ.filter fun i : Fin n => n - d + 1 ≤ i.val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      have hlt' : i.val < n - d + 1 := Nat.lt_of_not_ge hlt
      apply hi
      have := congrFun hxy ⟨i.val, hlt'⟩
      simpa [f, Fin.castLE] using this
    have h2 : hammingDist x y ≤ d - 1 := by
      have := Finset.card_le_card hsub
      rw [card_tail_coords hd hdn] at this
      exact this
    omega
  calc C.card = (C.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (n - d + 1) → α)).card := Finset.card_le_univ _
    _ = Fintype.card α ^ (n - d + 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **Linear Singleton Bound**: for a linear code `C ≤ (Fin n → F)` over a finite field `F`
    with minimum nonzero Hamming weight `≥ d` (`1 ≤ d ≤ n`), `finrank F C ≤ n - d + 1`. -/
theorem linear_singleton_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (C : Submodule F (Fin n → F))
    (hC : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    Module.finrank F C ≤ n - d + 1 := by
  classical
  have hcard_C : Fintype.card C = Fintype.card F ^ Module.finrank F C :=
    Module.card_eq_pow_finrank (K := F) (V := C)
  let S : Finset (Fin n → F) := univ.filter (· ∈ C)
  have hScard : S.card = Fintype.card C := by
    rw [Fintype.card_subtype]
  have hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y := by
    intro x hx y hy hxy
    simp only [S, mem_filter, mem_univ, true_and] at hx hy
    have hsub : x - y ∈ C := C.sub_mem hx hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hnorm := hC (x - y) hsub hne
    have heq : hammingDist x y = hammingNorm (x - y) := by
      simp only [hammingDist, hammingNorm, Pi.sub_apply, sub_ne_zero]
    rw [heq]
    exact hnorm
  have hsing := singleton_bound hd hdn S hdist
  rw [hScard, hcard_C] at hsing
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact (Nat.pow_le_pow_iff_right hq).mp hsing

/-! ### 2. Exact Hamming Sphere & Ball Volume Formulae -/

/-- Exact cardinality of the Hamming sphere `{y : αⁿ | hammingDist x y = r}`. -/
theorem card_hammingSphere {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (r : ℕ) :
    (univ.filter fun y : Fin n → α => hammingDist x y = r).card =
      n.choose r * (Fintype.card α - 1) ^ r := by
  classical
  let supp : (Fin n → α) → Finset (Fin n) := fun y => univ.filter (fun i => x i ≠ y i)
  have hpart : (univ.filter fun y : Fin n → α => hammingDist x y = r) =
      (powersetCard r (univ : Finset (Fin n))).biUnion
        (fun s => univ.filter fun y : Fin n → α => supp y = s) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard,
      subset_univ, hammingDist, supp]
    exact ⟨fun h => ⟨univ.filter (fun i => x i ≠ y i), h, rfl⟩, fun ⟨s, hs, hys⟩ => hys.symm ▸ hs⟩
  rw [hpart, Finset.card_biUnion]
  · have hfiber : ∀ s ∈ powersetCard r (univ : Finset (Fin n)),
        (univ.filter fun y : Fin n → α => supp y = s).card = (Fintype.card α - 1) ^ r := by
      intro s hs
      have hscard : s.card = r := (mem_powersetCard.mp hs).2
      -- Map `{y | supp y = s}` bijectively to `∀ i : s, {a : α // a ≠ x i.1}` (zero dependent `if`!).
      let e : {y : Fin n → α // supp y = s} ≃ ∀ i : s, {a : α // a ≠ x i.1} :=
        { toFun := fun ⟨y, hy⟩ i =>
            ⟨y i.1, by
              have hi : i.1 ∈ supp y := hy.symm ▸ i.2
              exact (mem_filter.mp hi).2.symm⟩
          invFun := fun f =>
            ⟨fun i => if hi : i ∈ s then (f ⟨i, hi⟩).1 else x i, by
              ext i
              simp only [supp, mem_filter, mem_univ, true_and]
              by_cases hi : i ∈ s
              · simp [hi, (f ⟨i, hi⟩).2.symm]
              · simp [hi]⟩
          left_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ s
            · simp [hi]
            · have hni : i ∉ supp y := hy.symm ▸ hi
              simp only [supp, mem_filter, mem_univ, true_and, not_not] at hni
              simp [hi, hni]
          right_inv := fun f => by
            funext ⟨i, hi⟩
            apply Subtype.ext
            simp [hi] }
      have h1 : (univ.filter fun y : Fin n → α => supp y = s).card =
          Fintype.card {y : Fin n → α // supp y = s} := by
        rw [Fintype.card_subtype]
      rw [h1, Fintype.card_congr e, Fintype.card_pi]
      have hprod : ∏ i : s, Fintype.card {a : α // a ≠ x i.1} =
          ∏ _i : s, (Fintype.card α - 1) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hscard]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro s1 _ s2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_filter, mem_univ, true_and] at hy1 hy2
    exact hne (hy1.symm.trans hy2)

/-- Exact volume of the closed Hamming ball of radius `t` in `αⁿ`. -/
def hammingBallVolume (q n t : ℕ) : ℕ :=
  ∑ r ∈ range (t + 1), n.choose r * (q - 1) ^ r

/-- Every closed Hamming ball `{y : αⁿ | hammingDist x y ≤ t}` has cardinality
    `hammingBallVolume (Fintype.card α) n t`. -/
theorem card_hammingBall {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (t : ℕ) :
    (univ.filter fun y : Fin n → α => hammingDist x y ≤ t).card =
      hammingBallVolume (Fintype.card α) n t := by
  have hpart : (univ.filter fun y : Fin n → α => hammingDist x y ≤ t) =
      (range (t + 1)).biUnion (fun r => univ.filter fun y : Fin n → α => hammingDist x y = r) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨hammingDist x y, h, rfl⟩, fun ⟨r, hr, heq⟩ => heq ▸ hr⟩
  rw [hpart, Finset.card_biUnion]
  · unfold hammingBallVolume
    apply Finset.sum_congr rfl
    intro r _
    exact card_hammingSphere x r
  · intro r1 _ r2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_filter, mem_univ, true_and] at hy1 hy2
    exact hne (hy1.symm.trans hy2)

/-! ### 3. q-ary Sphere-Packing (Hamming) Bound -/

/-- **Sphere-Packing (Hamming) Bound**: If `C ⊆ αⁿ` has minimum Hamming distance `≥ d`
    and `2 * t + 1 ≤ d`, then `|C| * hammingBallVolume q n t ≤ q ^ n`. -/
theorem hamming_sphere_packing_bound {α : Type*} [Fintype α] [DecidableEq α] {n d t : ℕ}
    (ht : 2 * t + 1 ≤ d) (C : Finset (Fin n → α))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card * hammingBallVolume (Fintype.card α) n t ≤ Fintype.card α ^ n := by
  let B : (Fin n → α) → Finset (Fin n → α) :=
    fun x => univ.filter fun y => hammingDist x y ≤ t
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α)) B := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [B, mem_filter, mem_univ, true_and] at hzx hzy
    have htri := hammingDist_triangle x z y
    have hsym : hammingDist z y = hammingDist y z := hammingDist_comm z y
    have hmin := hC x hx y hy hxy
    omega
  calc C.card * hammingBallVolume (Fintype.card α) n t
      = ∑ _x ∈ C, hammingBallVolume (Fintype.card α) n t := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ x ∈ C, (B x).card := by
        apply Finset.sum_congr rfl
        intro x _
        exact (card_hammingBall x t).symm
    _ = (C.biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (univ : Finset (Fin n → α)).card := Finset.card_le_univ _
    _ = Fintype.card α ^ n := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-! ### 4. q-ary Gilbert–Varshamov Existence Bound -/

/-- **Gilbert–Varshamov Existence Bound**: For every `n ≥ 0`, `d ≥ 1`, and finite alphabet `α`,
    there exists a block code `C ⊆ αⁿ` of pairwise minimum distance `≥ d` with
    `q ^ n ≤ |C| * hammingBallVolume q n (d - 1)`. -/
theorem gilbert_varshamov_bound {α : Type*} [Fintype α] [DecidableEq α] {n d : ℕ}
    (hd : 1 ≤ d) :
    ∃ C : Finset (Fin n → α),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      Fintype.card α ^ n ≤ C.card * hammingBallVolume (Fintype.card α) n (d - 1) := by
  let valid : Finset (Finset (Fin n → α)) :=
    univ.filter fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y
  have hne : valid.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro x hx
    exact False.elim (Finset.notMem_empty x hx)
  obtain ⟨C, hCmem, hCmax⟩ := valid.exists_max_image Finset.card hne
  have hCvalid : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y :=
    (mem_filter.mp hCmem).2
  refine ⟨C, hCvalid, ?_⟩
  let B : (Fin n → α) → Finset (Fin n → α) :=
    fun x => univ.filter fun y => hammingDist x y ≤ d - 1
  have hcov : (univ : Finset (Fin n → α)) ⊆ C.biUnion B := by
    intro y _
    by_contra hnot
    have hfar : ∀ x ∈ C, d ≤ hammingDist x y := by
      intro x hx
      by_contra hlt
      apply hnot
      rw [mem_biUnion]
      exact ⟨x, hx, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    have hy_not_in : y ∉ C := by
      intro hyC
      have := hfar y hyC
      rw [hammingDist_self] at this
      omega
    have hvalid_ins : insert y C ∈ valid := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | huC <;> rcases mem_insert.mp hv with rfl | hvC
      · exact False.elim (huv rfl)
      · rw [hammingDist_comm]; exact hfar v hvC
      · exact hfar u huC
      · exact hCvalid u huC v hvC huv
    have hle := hCmax (insert y C) hvalid_ins
    rw [Finset.card_insert_of_notMem hy_not_in] at hle
    omega
  calc Fintype.card α ^ n
      = (univ : Finset (Fin n → α)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    _ ≤ (C.biUnion B).card := Finset.card_le_card hcov
    _ ≤ ∑ x ∈ C, (B x).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ C, hammingBallVolume (Fintype.card α) n (d - 1) := by
        apply Finset.sum_congr rfl
        intro x _
        exact card_hammingBall x (d - 1)
    _ = C.card * hammingBallVolume (Fintype.card α) n (d - 1) := by
        rw [Finset.sum_const, smul_eq_mul]

/-! ### 5. General q-ary Plotkin Bound (Coordinatewise Double-Counting + Cauchy–Schwarz) -/

/-- Exact integer Cauchy–Schwarz inequality for non-negative integers over a finite type:
    `(∑ a, f a) ^ 2 ≤ Fintype.card α * ∑ a, (f a) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} [Fintype α] (f : α → ℕ) :
    (∑ a : α, f a) ^ 2 ≤ Fintype.card α * ∑ a : α, (f a) ^ 2 := by
  have hZ : ((∑ a : α, (f a : ℤ)) ^ 2) ≤ (Fintype.card α : ℤ) * ∑ a : α, (f a : ℤ) ^ 2 := by
    have hdiff : (0 : ℤ) ≤ ∑ a : α, ∑ b : α, ((f a : ℤ) - (f b : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp : ∑ a : α, ∑ b : α, ((f a : ℤ) - (f b : ℤ)) ^ 2 =
        2 * ((Fintype.card α : ℤ) * ∑ a : α, (f a : ℤ) ^ 2 - (∑ a : α, (f a : ℤ)) ^ 2) := by
      have h1 : ∀ a : α, ∑ b : α, ((f a : ℤ) - (f b : ℤ)) ^ 2 =
          (Fintype.card α : ℤ) * (f a : ℤ) ^ 2 - 2 * (f a : ℤ) * (∑ b : α, (f b : ℤ)) +
            ∑ b : α, (f b : ℤ) ^ 2 := by
        intro a
        calc ∑ b : α, ((f a : ℤ) - (f b : ℤ)) ^ 2
            = ∑ b : α, ((f a : ℤ) ^ 2 - 2 * (f a : ℤ) * (f b : ℤ) + (f b : ℤ) ^ 2) := by
              apply Finset.sum_congr rfl; intro b _; ring
          _ = (∑ _b : α, (f a : ℤ) ^ 2) - (∑ b : α, 2 * (f a : ℤ) * (f b : ℤ)) +
                ∑ b : α, (f b : ℤ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (Fintype.card α : ℤ) * (f a : ℤ) ^ 2 - 2 * (f a : ℤ) * (∑ b : α, (f b : ℤ)) +
                ∑ b : α, (f b : ℤ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      calc ∑ a : α, ∑ b : α, ((f a : ℤ) - (f b : ℤ)) ^ 2
          = ∑ a : α, ((Fintype.card α : ℤ) * (f a : ℤ) ^ 2 -
              2 * (f a : ℤ) * (∑ b : α, (f b : ℤ)) + ∑ b : α, (f b : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun a _ => h1 a
        _ = (∑ a : α, (Fintype.card α : ℤ) * (f a : ℤ) ^ 2) -
              (∑ a : α, 2 * (f a : ℤ) * (∑ b : α, (f b : ℤ))) +
              (∑ _a : α, ∑ b : α, (f b : ℤ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (Fintype.card α : ℤ) * (∑ a : α, (f a : ℤ) ^ 2) -
              2 * (∑ a : α, (f a : ℤ)) * (∑ b : α, (f b : ℤ)) +
              (Fintype.card α : ℤ) * (∑ b : α, (f b : ℤ) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hmid : ∑ a : α, 2 * (f a : ℤ) * (∑ b : α, (f b : ℤ)) =
                2 * (∑ a : α, (f a : ℤ)) * (∑ b : α, (f b : ℤ)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [hmid]
        _ = 2 * ((Fintype.card α : ℤ) * ∑ a : α, (f a : ℤ) ^ 2 - (∑ a : α, (f a : ℤ)) ^ 2) := by
            ring
    linarith
  exact_mod_cast hZ

/-- Coordinatewise double-counting upper bound for pairwise Hamming distances in `C ⊆ αⁿ`:
    `q * ∑_{x ∈ C} ∑_{y ∈ C} hammingDist x y ≤ (q - 1) * n * |C| ^ 2`. -/
theorem plotkin_double_count {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (C : Finset (Fin n → α)) :
    Fintype.card α * (∑ x ∈ C, ∑ y ∈ C, hammingDist x y) ≤
      (Fintype.card α - 1) * n * C.card ^ 2 := by
  have hswap : ∑ x ∈ C, ∑ y ∈ C, hammingDist x y =
      ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0) := by
    calc ∑ x ∈ C, ∑ y ∈ C, hammingDist x y
        = ∑ x ∈ C, ∑ y ∈ C, ∑ i : Fin n, (if x i ≠ y i then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          unfold hammingDist
          rw [Finset.card_filter]
      _ = ∑ x ∈ C, ∑ i : Fin n, ∑ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro x _
          exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0) :=
          Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  have hcoord : ∀ i : Fin n,
      Fintype.card α * (∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0)) ≤
        (Fintype.card α - 1) * C.card ^ 2 := by
    intro i
    let cnt : α → ℕ := fun a => (C.filter fun x => x i = a).card
    have hsum_cnt : ∑ a : α, cnt a = C.card := by
      have hpart : C = univ.biUnion (fun a : α => C.filter fun x => x i = a) := by
        ext x
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hx => ⟨x i, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
      conv_rhs => rw [hpart]
      rw [Finset.card_biUnion]
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hab ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
    have heq_pairs : (∑ x ∈ C, ∑ y ∈ C, (if x i = y i then (1 : ℕ) else 0)) =
        ∑ a : α, (cnt a) ^ 2 := by
      have h1 : ∀ x ∈ C, ∑ y ∈ C, (if x i = y i then (1 : ℕ) else 0) = cnt (x i) := by
        intro x _
        unfold cnt
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro y _
        by_cases h : x i = y i <;> simp [h, eq_comm]
      rw [Finset.sum_congr rfl h1]
      have hpart : C = univ.biUnion (fun a : α => C.filter fun x => x i = a) := by
        ext x; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hx => ⟨x i, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro a _
        have hconst : ∑ x ∈ C.filter (fun x => x i = a), cnt (x i) =
            ∑ _x ∈ C.filter (fun x => x i = a), cnt a :=
          Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, sq]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hab ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
    have htot : (∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0)) +
        (∑ x ∈ C, ∑ y ∈ C, (if x i = y i then (1 : ℕ) else 0)) = C.card ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have h2 : ∀ x ∈ C, (∑ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0)) +
          (∑ y ∈ C, (if x i = y i then (1 : ℕ) else 0)) = C.card := by
        intro x _
        rw [← Finset.sum_add_distrib]
        have : ∀ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0) +
            (if x i = y i then (1 : ℕ) else 0) = 1 := by
          intro y _; by_cases h : x i = y i <;> simp [h]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, sq]
    rw [heq_pairs] at htot
    have hcs := sq_sum_le_card_mul_sum_sq cnt
    rw [hsum_cnt] at hcs
    rcases Nat.eq_zero_or_pos (Fintype.card α) with hq0 | hqpos
    · simp [hq0]
    · have hq1 : Fintype.card α = (Fintype.card α - 1) + 1 := (Nat.sub_add_cancel hqpos).symm
      nlinarith
  calc ∑ i : Fin n, Fintype.card α * ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℕ) else 0)
      ≤ ∑ _i : Fin n, (Fintype.card α - 1) * C.card ^ 2 :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = n * ((Fintype.card α - 1) * C.card ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = (Fintype.card α - 1) * n * C.card ^ 2 := by ring

/-- **General q-ary Plotkin Bound**: If `C ⊆ αⁿ` has minimum distance `≥ d`, then
    `q * d * |C| * (|C| - 1) ≤ (q - 1) * n * |C| ^ 2`. -/
theorem plotkin_bound_qary {α : Type*} [Fintype α] [DecidableEq α] {n d : ℕ}
    (C : Finset (Fin n → α))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    Fintype.card α * d * C.card * (C.card - 1) ≤ (Fintype.card α - 1) * n * C.card ^ 2 := by
  have hlow : C.card * (C.card - 1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
    have hinner : ∀ x ∈ C, (C.card - 1) * d ≤ ∑ y ∈ C, hammingDist x y := by
      intro x hx
      have h1 : ∑ y ∈ C.erase x, d ≤ ∑ y ∈ C.erase x, hammingDist x y :=
        Finset.sum_le_sum fun y hy => hC x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      have h2 : ∑ y ∈ C.erase x, hammingDist x y ≤ ∑ y ∈ C, hammingDist x y :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset x C)
      rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul] at h1
      exact h1.trans h2
    calc C.card * (C.card - 1) * d
        = ∑ _x ∈ C, (C.card - 1) * d := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := Finset.sum_le_sum hinner
  have hup := plotkin_double_count C
  have hmul : Fintype.card α * (C.card * (C.card - 1) * d) ≤
      Fintype.card α * (∑ x ∈ C, ∑ y ∈ C, hammingDist x y) :=
    Nat.mul_le_mul_left _ hlow
  calc Fintype.card α * d * C.card * (C.card - 1)
      = Fintype.card α * (C.card * (C.card - 1) * d) := by ring
    _ ≤ (Fintype.card α - 1) * n * C.card ^ 2 := hmul.trans hup

/-- Explicit division-free form of the **q-ary Plotkin Bound** when `(q - 1) * n < q * d`. -/
theorem plotkin_bound_explicit {α : Type*} [Fintype α] [DecidableEq α] {n d : ℕ}
    (C : Finset (Fin n → α))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hreg : (Fintype.card α - 1) * n < Fintype.card α * d) :
    C.card * (Fintype.card α * d - (Fintype.card α - 1) * n) ≤ Fintype.card α * d := by
  have h := plotkin_bound_qary C hC
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · simp [h0]
  · have hstep : C.card * (Fintype.card α * d * (C.card - 1)) ≤
        C.card * ((Fintype.card α - 1) * n * C.card) := by
      calc C.card * (Fintype.card α * d * (C.card - 1))
          = Fintype.card α * d * C.card * (C.card - 1) := by ring
        _ ≤ (Fintype.card α - 1) * n * C.card ^ 2 := h
        _ = C.card * ((Fintype.card α - 1) * n * C.card) := by ring
    have hcancel := Nat.le_of_mul_le_mul_left hstep hpos
    have hZ : (C.card : ℤ) * ((Fintype.card α : ℤ) * d - ((Fintype.card α - 1 : ℕ) : ℤ) * n) ≤
        (Fintype.card α : ℤ) * d := by
      have h1 : (Fintype.card α : ℤ) * d * ((C.card : ℤ) - 1) ≤
          ((Fintype.card α - 1 : ℕ) : ℤ) * n * (C.card : ℤ) := by
        have hc1 : ((C.card - 1 : ℕ) : ℤ) = (C.card : ℤ) - 1 := Nat.cast_sub hpos
        rw [← hc1]
        exact_mod_cast hcancel
      linarith
    have hsub : ((Fintype.card α * d - (Fintype.card α - 1) * n : ℕ) : ℤ) =
        (Fintype.card α : ℤ) * d - ((Fintype.card α - 1 : ℕ) : ℤ) * n := by
      rw [Nat.cast_sub (le_of_lt hreg)]
      push_cast
      ring
    have : ((C.card * (Fintype.card α * d - (Fintype.card α - 1) * n) : ℕ) : ℤ) ≤
        ((Fintype.card α * d : ℕ) : ℤ) := by
      push_cast [hsub]
      exact hZ
    exact_mod_cast this

/-! ### 6. Residual Code & Griesmer Bound for Linear Codes over Finite Fields -/

/-- Ceiling division `⌈a / b⌉` for natural numbers (`b ≥ 1`). -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma mul_ceilDiv_ge {a b : ℕ} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

lemma ceilDiv_le_of_mul_ge {a b m : ℕ} (hb : 0 < b) (h : a ≤ b * m) : ceilDiv a b ≤ m := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  omega

/-- **Residual-Code Minimum Distance Lemma**: If `C ≤ (Fin n → F)` is a linear code over a finite
    field `F` (`q = |F|`) with minimum nonzero weight `≥ d`, `c ∈ C` has exact Hamming weight `d`,
    and `x ∈ C` is NOT a scalar multiple of `c`, then the restriction of `x` to the zero-support
    `{i | c i = 0}` has Hamming weight `≥ ⌈d / q⌉`. -/
theorem residual_code_distance {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (C : Submodule F (Fin n → F))
    (hC : ∀ v ∈ C, v ≠ 0 → d ≤ hammingNorm v)
    (c : Fin n → F) (hcC : c ∈ C) (hcwt : hammingNorm c = d)
    (x : Fin n → F) (hxC : x ∈ C) (hx_indep : ∀ a : F, x - a • c ≠ 0) :
    ceilDiv d (Fintype.card F) ≤
      (univ.filter fun i : Fin n => c i = 0 ∧ x i ≠ 0).card := by
  classical
  have hqpos : 0 < Fintype.card F := Fintype.card_pos
  apply ceilDiv_le_of_mul_ge hqpos
  have hsum_lb : Fintype.card F * d ≤ ∑ a : F, hammingNorm (x - a • c) := by
    calc Fintype.card F * d
        = ∑ _a : F, d := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ a : F, hammingNorm (x - a • c) := by
          apply Finset.sum_le_sum
          intro a _
          exact hC (x - a • c) (C.sub_mem hxC (C.smul_mem a hcC)) (hx_indep a)
  have hsum_eq : ∑ a : F, hammingNorm (x - a • c) =
      (Fintype.card F - 1) * d +
        Fintype.card F * (univ.filter fun i : Fin n => c i = 0 ∧ x i ≠ 0).card := by
    calc ∑ a : F, hammingNorm (x - a • c)
        = ∑ a : F, ∑ i : Fin n, (if x i - a * c i ≠ 0 then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro a _
          unfold hammingNorm
          rw [Finset.card_filter]
          rfl
      _ = ∑ i : Fin n, ∑ a : F, (if x i - a * c i ≠ 0 then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ i : Fin n,
            (if c i ≠ 0 then Fintype.card F - 1
             else if x i ≠ 0 then Fintype.card F else 0) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hci : c i = 0
          · simp only [hci, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, sub_zero]
            by_cases hxi : x i = 0
            · simp [hxi]
            · simp [hxi, Finset.sum_const, Finset.card_univ]
          · simp only [hci, ne_eq, not_false_eq_true, ↓reduceIte]
            have huniq : (univ.filter fun a : F => x i - a * c i = 0) = {x i * (c i)⁻¹} := by
              ext a
              simp only [mem_filter, mem_univ, true_and, mem_singleton]
              constructor
              · intro h
                have h1 : a * c i = x i := (sub_eq_zero.mp h).symm
                calc a = (a * c i) * (c i)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hci, mul_one]
                  _ = x i * (c i)⁻¹ := by rw [h1]
              · rintro rfl
                rw [mul_assoc, inv_mul_cancel₀ hci, mul_one, sub_self]
            have hfilt : (univ.filter fun a : F => x i - a * c i = 0).card +
                (univ.filter fun a : F => x i - a * c i ≠ 0).card = Fintype.card F := by
              have hsp := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
                (p := fun a : F => x i - a * c i = 0)
              simpa [Finset.card_univ] using hsp
            rw [huniq, Finset.card_singleton, Finset.card_filter] at hfilt
            have hgoal : (∑ a : F, if x i - a * c i ≠ 0 then (1 : ℕ) else 0) =
                (∑ a : F, if ¬x i - a * c i = 0 then (1 : ℕ) else 0) := rfl
            omega
      _ = (∑ i : Fin n, if c i ≠ 0 then Fintype.card F - 1 else 0) +
          (∑ i : Fin n, if c i = 0 ∧ x i ≠ 0 then Fintype.card F else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          by_cases hci : c i = 0 <;> by_cases hxi : x i = 0 <;> simp [hci, hxi]
      _ = (Fintype.card F - 1) * d +
          Fintype.card F * (univ.filter fun i : Fin n => c i = 0 ∧ x i ≠ 0).card := by
          have hA : (∑ i : Fin n, if c i ≠ 0 then Fintype.card F - 1 else 0) =
              (Fintype.card F - 1) * d := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            exact congrArg ((Fintype.card F - 1) * ·) hcwt
          have hB : (∑ i : Fin n, if c i = 0 ∧ x i ≠ 0 then Fintype.card F else 0) =
              Fintype.card F * (univ.filter fun i : Fin n => c i = 0 ∧ x i ≠ 0).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          rw [hA, hB]
  rw [hsum_eq] at hsum_lb
  have hq1 : Fintype.card F = (Fintype.card F - 1) + 1 := (Nat.sub_add_cancel hqpos).symm
  nlinarith

/-- Griesmer sum `G(q, k, d) = ∑_{i=0}^{k-1} ⌈d / q^i⌉`. -/
def griesmerSum (q k d : ℕ) : ℕ :=
  ∑ i ∈ range k, ceilDiv d (q ^ i)

lemma ceilDiv_ceilDiv {d q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    ceilDiv (ceilDiv d q) m = ceilDiv d (q * m) := by
  apply le_antisymm
  · apply ceilDiv_le_of_mul_ge hm
    apply ceilDiv_le_of_mul_ge hq
    calc d ≤ (q * m) * ceilDiv d (q * m) := mul_ceilDiv_ge (Nat.mul_pos hq hm)
      _ = q * (m * ceilDiv d (q * m)) := by ring
  · apply ceilDiv_le_of_mul_ge (Nat.mul_pos hq hm)
    calc d ≤ q * ceilDiv d q := mul_ceilDiv_ge hq
      _ ≤ q * (m * ceilDiv (ceilDiv d q) m) := Nat.mul_le_mul_left q (mul_ceilDiv_ge hm)
      _ = (q * m) * ceilDiv (ceilDiv d q) m := by ring

lemma griesmerSum_succ {q k d : ℕ} (hq : 0 < q) :
    griesmerSum q (k + 1) d = d + griesmerSum q k (ceilDiv d q) := by
  unfold griesmerSum
  rw [Finset.sum_range_succ']
  have h0 : ceilDiv d (q ^ 0) = d := by
    simp [ceilDiv]
  rw [h0, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ', ceilDiv_ceilDiv hq (pow_pos hq i)]

/-- **Griesmer Bound for Linear Codes over Finite Fields**:
    Every `F`-linear `[n, k, d]_q` code (`q = |F|`, `k = finrank F C`, minimum nonzero
    Hamming weight `≥ d`, `d ≥ 1`) satisfies `griesmerSum q k d ≤ n`. -/
theorem griesmer_bound_linear {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ (k : ℕ) {n d : ℕ} (C : Submodule F (Fin n → F)),
      Module.finrank F C = k →
      1 ≤ d →
      (∀ v ∈ C, v ≠ 0 → d ≤ hammingNorm v) →
      griesmerSum (Fintype.card F) k d ≤ n := by
  intro k
  induction k with
  | zero =>
    intro n d C _ _ _
    simp [griesmerSum]
  | succ k ih =>
    intro n d C hdim hd hmin
    classical
    have hqpos : 0 < Fintype.card F := Fintype.card_pos
    let nz : Finset (Fin n → F) := univ.filter fun v => v ∈ C ∧ v ≠ 0
    have hnz_ne : nz.Nonempty := by
      have hcard_pos : 1 < Fintype.card C := by
        rw [Module.card_eq_pow_finrank (K := F) (V := C), hdim]
        have hq : 1 < Fintype.card F := Fintype.one_lt_card
        exact one_lt_pow₀ hq (Nat.succ_ne_zero k)
      have hne0 : ∃ v : C, v ≠ 0 := by
        by_contra hall
        push Not at hall
        have : Fintype.card C ≤ 1 := by
          refine Fintype.card_le_one_iff.mpr fun a b => ?_
          rw [hall a, hall b]
        omega
      obtain ⟨⟨v, hvC⟩, hvne⟩ := hne0
      refine ⟨v, mem_filter.mpr ⟨mem_univ _, hvC, ?_⟩⟩
      intro h0
      exact hvne (Subtype.ext h0)
    obtain ⟨c, hc_mem, hc_min⟩ := nz.exists_min_image hammingNorm hnz_ne
    have hcC : c ∈ C := (mem_filter.mp hc_mem).2.1
    have hcne : c ≠ 0 := (mem_filter.mp hc_mem).2.2
    set d0 := hammingNorm c
    have hd_le_d0 : d ≤ d0 := hmin c hcC hcne
    have hd0_le_n : d0 ≤ n := by
      calc d0 = (univ.filter fun i : Fin n => c i ≠ 0).card := rfl
        _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    have hmin_d0 : ∀ v ∈ C, v ≠ 0 → d0 ≤ hammingNorm v := by
      intro v hvC hvne
      exact hc_min v (mem_filter.mpr ⟨mem_univ _, hvC, hvne⟩)
    let Z : Finset (Fin n) := univ.filter fun i => c i = 0
    have hZcard : Z.card = n - d0 := by
      have hsplit : Z.card + (univ.filter fun i : Fin n => c i ≠ 0).card = n := by
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (p := fun i => c i = 0)
        simpa [Z, Finset.card_univ, Fintype.card_fin] using this
      change Z.card + d0 = n at hsplit
      omega
    let eZ : Fin (n - d0) ≃ Z := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZcard])).symm
    let π : C →ₗ[F] (Fin (n - d0) → F) :=
      { toFun := fun v j => v.1 (eZ j).1
        map_add' := fun u v => by funext j; rfl
        map_smul' := fun a v => by funext j; rfl }
    have hker : LinearMap.ker π = Submodule.span F {(⟨c, hcC⟩ : C)} := by
      apply le_antisymm
      · intro v hv
        rw [LinearMap.mem_ker] at hv
        by_contra hnot
        have hindep : ∀ a : F, v.1 - a • c ≠ 0 := by
          intro a ha
          apply hnot
          rw [Submodule.mem_span_singleton]
          refine ⟨a, Subtype.ext ?_⟩
          exact (sub_eq_zero.mp ha).symm
        have hres := residual_code_distance C hmin_d0 c hcC rfl v.1 v.2 hindep
        have hzero_wt : (univ.filter fun i : Fin n => c i = 0 ∧ v.1 i ≠ 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          have hiZ : i ∈ Z := mem_filter.mpr ⟨mem_univ _, hi.1⟩
          have hpi := congrFun hv (eZ.symm ⟨i, hiZ⟩)
          have : v.1 i = 0 := by
            simpa [π] using hpi
          exact hi.2 this
        rw [hzero_wt] at hres
        have hpos : 1 ≤ ceilDiv d0 (Fintype.card F) := by
          have hd0_pos : 1 ≤ d0 := le_trans hd hd_le_d0
          have hmul := mul_ceilDiv_ge (a := d0) hqpos
          by_contra h0
          have hcz : ceilDiv d0 (Fintype.card F) = 0 := by omega
          rw [hcz, mul_zero] at hmul
          omega
        omega
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        funext j
        have hjZ : (eZ j).1 ∈ Z := (eZ j).2
        exact (mem_filter.mp hjZ).2
    have hker_dim : Module.finrank F (LinearMap.ker π) = 1 := by
      rw [hker, finrank_span_singleton]
      intro h0
      exact hcne (congrArg Subtype.val h0)
    have hrange_dim : Module.finrank F (LinearMap.range π) = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker π
      rw [hdim, hker_dim] at hrn
      omega
    have hrange_min : ∀ w ∈ LinearMap.range π, w ≠ 0 →
        ceilDiv d (Fintype.card F) ≤ hammingNorm w := by
      rintro w ⟨v, rfl⟩ hwne
      have hindep : ∀ a : F, v.1 - a • c ≠ 0 := by
        intro a ha
        apply hwne
        have hvmem : v ∈ LinearMap.ker π := by
          rw [hker, Submodule.mem_span_singleton]
          exact ⟨a, Subtype.ext (sub_eq_zero.mp ha).symm⟩
        exact LinearMap.mem_ker.mp hvmem
      have hres := residual_code_distance C hmin_d0 c hcC rfl v.1 v.2 hindep
      have hwt_eq : hammingNorm (π v) = (univ.filter fun i : Fin n => c i = 0 ∧ v.1 i ≠ 0).card := by
        unfold hammingNorm
        have hbij : (univ.filter fun j : Fin (n - d0) => (π v) j ≠ 0).card =
            (Z.filter fun i : Fin n => v.1 i ≠ 0).card := by
          refine Finset.card_bij (fun j _ => (eZ j).1) ?_ ?_ ?_
          · intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact ⟨(eZ j).2, hj⟩
          · intro j1 _ j2 _ heq
            exact eZ.injective (Subtype.ext heq)
          · intro i hi
            simp only [mem_filter] at hi
            refine ⟨eZ.symm ⟨i, hi.1⟩, ?_, ?_⟩
            · simp [π, hi.2]
            · simp
        rw [hbij]
        congr 1
        ext i
        simp [Z]
      have hmono : ceilDiv d (Fintype.card F) ≤ ceilDiv d0 (Fintype.card F) := by
        apply ceilDiv_le_of_mul_ge hqpos
        exact le_trans hd_le_d0 (mul_ceilDiv_ge hqpos)
      rw [hwt_eq]
      exact le_trans hmono hres
    have hcd_pos : 1 ≤ ceilDiv d (Fintype.card F) := by
      have hmul := mul_ceilDiv_ge (a := d) hqpos
      by_contra h0
      have hcz : ceilDiv d (Fintype.card F) = 0 := by omega
      rw [hcz, mul_zero] at hmul
      omega
    have hind := ih (LinearMap.range π) hrange_dim hcd_pos hrange_min
    rw [griesmerSum_succ hqpos]
    omega

end SwarmBeta.GrasslCodingTheoryBounds
