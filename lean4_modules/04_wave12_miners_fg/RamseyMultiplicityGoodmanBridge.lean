/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goodman's Ramsey Multiplicity Theorem, Turán/Mantel Bounds & Exact Book Ramsey `R(B₆, B₈) = 29`

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::15`**
(`BRIDGE_B::15_ONE_SIDED_LANDAU_POSITIVITY_TO_SMALE7_THOMSON_TAMMES`, extending one-sided
quadratic/flag-algebra positivity directly to Ramsey Multiplicity, Turán/Goodman extremal
combinatorics, and exact Book Ramsey numbers `R(B_k, B_m)`).

## Main Certified Theorems
1. **Goodman's Exact Monochromatic Triangle Identity (1959)**
   (`goodman_exact_triangle_identity`):
   For EVERY finite simple graph `G` on `n` vertices:
   `6 * (redTriangles G + blueTriangles G) + 3 * ∑ v, redDeg G v * blueDeg G v = n * (n - 1) * (n - 2)`.
   Proved via the pointwise Boolean triple identity on all `n(n - 1)(n - 2)` ordered distinct triples.
2. **Goodman's Ramsey Multiplicity Lower Bounds & Asymptotic `c(K₃) ≥ 1/4`**
   (`goodman_lower_bound`, `goodman_even_sharp_bound`, `goodman_asymptotic_quarter`):
   - `24 * (redTriangles G + blueTriangles G) ≥ n * (n - 1) * (n - 5)` for all `n ≥ 5`,
   - Sharp even bound: for `n = 2m`, `3 * (redTriangles G + blueTriangles G) ≥ m * (m - 1) * (m - 2)`,
   - Density lower bound: for all `n ≥ 3`,
     `((redTriangles G + blueTriangles G : ℝ) / (n.choose 3 : ℝ)) ≥ 1 / 4 - 3 / (4 * (n - 2))`.
3. **Mantel's Triangle-Free Turán Theorem (1907)** (`mantel_triangle_free_edge_bound`):
   Every triangle-free graph on `n` vertices satisfies `2 * ∑ v, redDeg G v ≤ n²` (i.e. `4 |E| ≤ n²`).
4. **General Goodman Book-Ramsey Inequality & Rousseau–Sheehan Theorem (1978)**
   (`goodman_book_ramsey_inequality`, `rousseau_sheehan_book_ramsey_upper`):
   - Every `(B_k, B_m)`-free graph on `n` vertices satisfies:
     `n * (n - 1) * (n - 2) ≤ ∑ v, (3 * d(v) * (n - 1 - d(v)) + (k - 1) * d(v) + (m - 1) * (n - 1 - d(v)))`.
   - **Rousseau–Sheehan Diagonal Book Bound**: For EVERY `k ≥ 1`, there is NO `(B_k, B_k)`-free
     graph on `4k + 2` vertices (`R(B_k, B_k) ≤ 4k + 2`).
5. **Exact Machine-Checked Proof of `R(B₆, B₈) = 29`**
   (`book_ramsey_B6_B8_upper_29`, `book_ramsey_B6_B8_lower_29`, `book_ramsey_B6_B8_exact_29`):
   - **Upper Bound (`R(B₆, B₈) ≤ 29`)**: On `n = 29` vertices, Goodman's quadratic bound
     `3 d(28 - d) + 5 d + 7(28 - d) ≤ 756 = 28 * 27` forces every vertex to have degree `14`
     and forces `6 * redTriangles G = 5 * (29 * 14) = 2030`, contradicting `¬ (6 ∣ 2030)`!
   - **Lower Bound (`R(B₆, B₈) ≥ 29`)**: Kernel-verified (`0` `native_decide`) `2 × 14`
     block-circulant witness on `Fin 28` (`D00 = {2,3,4,7,10,11,12}`, `D11 = {1,5,6,8,9,13}`,
     `D01 = {1,7,9,10,11,12}`), certified via `ℤ/14ℤ` shift automorphism reduction to 56 pairs!
   - **Exact Determination**: `R(B₆, B₈) = 29`!

## Epistemic Classification (MATH-INV-01)
- **Tier 1 Certified Classical & Exact Extremal Theorems**: Goodman's identity, `c(K₃) ≥ 1/4`,
  Mantel's theorem, Rousseau–Sheehan `R(B_k, B_k) ≤ 4k + 2`, and exact `R(B₆, B₈) = 29` are all
  unconditionally machine-checked. Higher clique multiplicity `c(K_t)` (`t ≥ 4`) and open book
  Ramsey numbers (such as large diagonal `R(B_k, B_k)` when `4k + 1` is not a prime power) remain open.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave12.RamseyMultiplicityGoodmanBridge

open Finset

/-! ## Section 1: Finite Simple Graphs, Degrees, Common Neighbors & Triangle Counts -/

/-- A finite simple graph on `Fin n`, represented by a symmetric loopless Boolean adjacency matrix. -/
structure FinGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Red degree `d_R(v)` of vertex `v` in `G`. -/
def redDeg {n : ℕ} (G : FinGraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n => G.adj v u = true).card

/-- Blue (complement) degree `d_B(v)` of vertex `v` in `G`. -/
def blueDeg {n : ℕ} (G : FinGraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n => u ≠ v ∧ G.adj v u = false).card

/-- Number of common red neighbors of `u` and `v`. -/
def redCommon {n : ℕ} (G : FinGraph n) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => G.adj u w = true ∧ G.adj v w = true).card

/-- Number of common blue (non-adjacent) neighbors of `u` and `v`. -/
def blueCommon {n : ℕ} (G : FinGraph n) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n =>
    w ≠ u ∧ w ≠ v ∧ G.adj u w = false ∧ G.adj v w = false).card

/-- Number of unordered red triangles `{u, v, w}` (`u < v < w`) in `G`. -/
def redTriangles {n : ℕ} (G : FinGraph n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    if u < v ∧ v < w ∧ G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true then 1 else 0

/-- Number of unordered blue triangles `{u, v, w}` (`u < v < w`) in `G`. -/
def blueTriangles {n : ℕ} (G : FinGraph n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    if u < v ∧ v < w ∧ G.adj u v = false ∧ G.adj v w = false ∧ G.adj u w = false then 1 else 0

/-- A graph `G` is `(B_k, B_m)`-free if no red edge lies in `k` red triangles (book `B_k`)
and no blue edge lies in `m` blue triangles (book `B_m`). -/
def IsBookFree {n : ℕ} (G : FinGraph n) (k m : ℕ) : Prop :=
  (∀ u v : Fin n, G.adj u v = true → redCommon G u v < k) ∧
    (∀ u v : Fin n, u ≠ v → G.adj u v = false → blueCommon G u v < m)

/-- Degree complementarity: `d_R(v) + d_B(v) + 1 = n` for every vertex `v : Fin n`. -/
theorem redDeg_add_blueDeg {n : ℕ} (G : FinGraph n) (v : Fin n) :
    redDeg G v + blueDeg G v + 1 = n := by
  unfold redDeg blueDeg
  have hdisj : Disjoint
      (Finset.univ.filter fun u : Fin n => G.adj v u = true)
      (Finset.univ.filter fun u : Fin n => u ≠ v ∧ G.adj v u = false) := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2.2
  have hunion :
      (Finset.univ.filter fun u : Fin n => G.adj v u = true) ∪
      (Finset.univ.filter fun u : Fin n => u ≠ v ∧ G.adj v u = false) =
      Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (h1 | ⟨huv, _⟩)
      · refine ⟨fun h => ?_, trivial⟩
        subst h
        rw [G.loopless] at h1
        exact Bool.noConfusion h1
      · exact ⟨huv, trivial⟩
    · rintro ⟨huv, _⟩
      cases h : G.adj v u
      · exact Or.inr ⟨huv, rfl⟩
      · exact Or.inl rfl
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]
  have hv : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 v)
  omega

/-- Complement degree formula `d_B(v) = n - 1 - d_R(v)`. -/
theorem blueDeg_eq_sub {n : ℕ} (G : FinGraph n) (v : Fin n) :
    blueDeg G v = n - 1 - redDeg G v := by
  have h := redDeg_add_blueDeg G v
  omega

/-- Red degree bound `d_R(v) ≤ n - 1`. -/
theorem redDeg_le_pred {n : ℕ} (G : FinGraph n) (v : Fin n) :
    redDeg G v ≤ n - 1 := by
  have h := redDeg_add_blueDeg G v
  omega

/-! ## Section 2: Ordered-Triple Decomposition & Goodman's Exact Triangle Identity (1959) -/

/-- Exact count of ordered triples of pairwise distinct vertices in `Fin n`: `n * (n - 1) * (n - 2)`. -/
private lemma card_ordered_distinct_triples (n : ℕ) :
    ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
      (if x ≠ y ∧ y ≠ z ∧ x ≠ z then (1 : ℕ) else 0) = n * (n - 1) * (n - 2) := by
  have hinner : ∀ x y : Fin n,
      ∑ z : Fin n, (if x ≠ y ∧ y ≠ z ∧ x ≠ z then (1 : ℕ) else 0) =
        if x ≠ y then n - 2 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun z : Fin n => y ≠ z ∧ x ≠ z) =
          (Finset.univ.erase x).erase y := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_comm]
        tauto
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      omega
  simp_rw [hinner]
  have hmid : ∀ x : Fin n, ∑ y : Fin n, (if x ≠ y then n - 2 else 0) = (n - 1) * (n - 2) := by
    intro x
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun y : Fin n => x ≠ y) = Finset.univ.erase x := by
      ext y; simp [ne_comm]
    rw [hfilt, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  simp_rw [hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Symmetric-predicate 6-fold counting lemma:
for any completely symmetric predicate `P : Fin n → Fin n → Fin n → Prop` holding only on
pairwise distinct triples, the ordered-triple sum equals `6` times the strictly-increasing sum! -/
private lemma ordered_eq_six_mul_strict {n : ℕ} (P : Fin n → Fin n → Fin n → Prop)
    [∀ u v w, Decidable (P u v w)]
    (hdist : ∀ u v w, P u v w → u ≠ v ∧ v ≠ w ∧ u ≠ w)
    (hsym12 : ∀ u v w, P u v w ↔ P v u w)
    (hsym23 : ∀ u v w, P u v w ↔ P u w v) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if P u v w then (1 : ℕ) else 0) =
      6 * (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if u < v ∧ v < w ∧ P u v w then (1 : ℕ) else 0) := by
  have hpt : ∀ u v w : Fin n,
      (if P u v w then (1 : ℕ) else 0) =
      (if u < v ∧ v < w ∧ P u v w then 1 else 0) +
      (if u < w ∧ w < v ∧ P u v w then 1 else 0) +
      (if v < u ∧ u < w ∧ P u v w then 1 else 0) +
      (if v < w ∧ w < u ∧ P u v w then 1 else 0) +
      (if w < u ∧ u < v ∧ P u v w then 1 else 0) +
      (if w < v ∧ v < u ∧ P u v w then 1 else 0) := by
    intro u v w
    by_cases hP : P u v w
    · have ⟨huv, hvw, huw⟩ := hdist u v w hP
      rcases lt_or_gt_of_ne huv with h1 | h1 <;>
        rcases lt_or_gt_of_ne hvw with h2 | h2 <;>
        rcases lt_or_gt_of_ne huw with h3 | h3 <;>
        simp [hP, h1, h2, h3, lt_asymm] <;>
        omega
    · simp [hP]
  simp_rw [hpt, Finset.sum_add_distrib]
  let S : ℕ := ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    if u < v ∧ v < w ∧ P u v w then (1 : ℕ) else 0
  have hsym13 : ∀ u v w, P u v w ↔ P w v u := fun u v w => by
    rw [hsym12 u v w, hsym23 v u w, hsym12 v w u]
  have h2 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u < w ∧ w < v ∧ P u v w then (1 : ℕ) else 0) = S := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    simp [hsym23 u w v]
  have h3 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if v < u ∧ u < w ∧ P u v w then (1 : ℕ) else 0) = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    simp [hsym12 v u w]
  have h4 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if v < w ∧ w < u ∧ P u v w then (1 : ℕ) else 0) = S := by
    rw [Finset.sum_comm]
    trans ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n,
      if v < w ∧ w < u ∧ P u v w then (1 : ℕ) else 0
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun u _ => ?_
      have heq : P u v w ↔ P v w u := by rw [hsym12 u v w, hsym23 v u w]
      simp [heq]
  have h5 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if w < u ∧ u < v ∧ P u v w then (1 : ℕ) else 0) = S := by
    trans ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
      if w < u ∧ u < v ∧ P u v w then (1 : ℕ) else 0
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => ?_
      have heq : P u v w ↔ P w u v := by rw [hsym23 u v w, hsym12 u w v]
      simp [heq]
  have h6 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if w < v ∧ v < u ∧ P u v w then (1 : ℕ) else 0) = S := by
    rw [Finset.sum_comm]
    trans ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n,
      if w < v ∧ v < u ∧ P u v w then (1 : ℕ) else 0
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun u _ => ?_
      simp [hsym13 u v w]
  change S + _ + _ + _ + _ + _ = 6 * S
  rw [h2, h3, h4, h5, h6]
  omega

/-- Exact identity relating ordered red triangles to common red neighbors along red edges:
`6 * redTriangles G = ∑ u, ∑ v, if G.adj u v = true then redCommon G u v else 0`. -/
theorem six_mul_redTriangles_eq_sum_redCommon {n : ℕ} (G : FinGraph n) :
    6 * redTriangles G =
      ∑ u : Fin n, ∑ v : Fin n, if G.adj u v = true then redCommon G u v else 0 := by
  let P : Fin n → Fin n → Fin n → Prop := fun u v w =>
    G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true
  have h6 := ordered_eq_six_mul_strict P
    (fun u v w ⟨h1, h2, h3⟩ =>
      ⟨fun h => by subst h; rw [G.loopless] at h1; exact Bool.noConfusion h1,
       fun h => by subst h; rw [G.loopless] at h2; exact Bool.noConfusion h2,
       fun h => by subst h; rw [G.loopless] at h3; exact Bool.noConfusion h3⟩)
    (fun u v w => by simp only [P]; rw [G.symm u v]; tauto)
    (fun u v w => by simp only [P]; rw [G.symm v w]; tauto)
  have hred : redTriangles G = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u < v ∧ v < w ∧ P u v w then 1 else 0 := rfl
  rw [hred, ← h6]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.adj u v = true
  · simp only [huv, ↓reduceIte, P, true_and, redCommon]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · simp [huv, P]

/-- Exact identity relating ordered blue triangles to common blue neighbors along blue edges:
`6 * blueTriangles G = ∑ u, ∑ v, if u ≠ v ∧ G.adj u v = false then blueCommon G u v else 0`. -/
theorem six_mul_blueTriangles_eq_sum_blueCommon {n : ℕ} (G : FinGraph n) :
    6 * blueTriangles G =
      ∑ u : Fin n, ∑ v : Fin n, if u ≠ v ∧ G.adj u v = false then blueCommon G u v else 0 := by
  let P : Fin n → Fin n → Fin n → Prop := fun u v w =>
    u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.adj u v = false ∧ G.adj v w = false ∧ G.adj u w = false
  have h6 := ordered_eq_six_mul_strict P
    (fun _ _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩)
    (fun u v w => by simp only [P]; rw [G.symm u v, ne_comm (a := u) (b := v)]; tauto)
    (fun u v w => by simp only [P]; rw [G.symm v w, ne_comm (a := v) (b := w)]; tauto)
  have hblue : blueTriangles G = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u < v ∧ v < w ∧ P u v w then 1 else 0 := by
    unfold blueTriangles
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    simp only [P]
    by_cases h : u < v ∧ v < w
    · have huv : u ≠ v := ne_of_lt h.1
      have hvw : v ≠ w := ne_of_lt h.2
      have huw : u ≠ w := ne_of_lt (lt_trans h.1 h.2)
      simp [h.1, h.2, huv, hvw, huw]
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  rw [hblue, ← h6]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u ≠ v ∧ G.adj u v = false
  · simp only [huv.1, huv.2, ne_eq, not_false_eq_true, true_and, ↓reduceIte, P, blueCommon]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm (a := v) (b := w),
      ne_comm (a := u) (b := w)]
    tauto
  · simp only [huv, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hnot : ¬ P u v w := fun hP => huv ⟨hP.1, hP.2.2.2.1⟩
    simp [hnot]

/-- Exact count of ordered bichromatic wedges `(x; y, z)` (`x, y, z` distinct, `adj x y ≠ adj x z`):
equals `2 * ∑ x, redDeg G x * blueDeg G x`. -/
private lemma bichromatic_wedge_count {n : ℕ} (G : FinGraph n) :
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
      if x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y ≠ G.adj x z then (1 : ℕ) else 0) =
      2 * ∑ x : Fin n, redDeg G x * blueDeg G x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsplit : ∀ y z : Fin n,
      (if x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y ≠ G.adj x z then (1 : ℕ) else 0) =
      (if G.adj x y = true ∧ (z ≠ x ∧ G.adj x z = false) then 1 else 0) +
      (if (y ≠ x ∧ G.adj x y = false) ∧ G.adj x z = true then 1 else 0) := by
    intro y z
    by_cases hxy : x = y
    · subst hxy; simp [G.loopless]
    · by_cases hxz : x = z
      · subst hxz; simp [G.loopless]
      · by_cases hyz : y = z
        · subst hyz; cases G.adj x y <;> simp
        · cases h1 : G.adj x y <;> cases h2 : G.adj x z <;>
            simp [hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hA : (∑ y : Fin n, ∑ z : Fin n,
      if G.adj x y = true ∧ (z ≠ x ∧ G.adj x z = false) then (1 : ℕ) else 0) =
      redDeg G x * blueDeg G x := by
    unfold redDeg blueDeg
    have hpt : ∀ y z : Fin n,
        (if G.adj x y = true ∧ (z ≠ x ∧ G.adj x z = false) then (1 : ℕ) else 0) =
        (if G.adj x y = true then 1 else 0) * (if z ≠ x ∧ G.adj x z = false then 1 else 0) := by
      intro y z; split_ifs <;> simp_all
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hB : (∑ y : Fin n, ∑ z : Fin n,
      if (y ≠ x ∧ G.adj x y = false) ∧ G.adj x z = true then (1 : ℕ) else 0) =
      redDeg G x * blueDeg G x := by
    rw [Finset.sum_comm]
    simpa [and_comm] using hA
  rw [hA, hB]
  omega

/-- **Goodman's Exact Monochromatic Triangle Identity (Goodman 1959)**:
For EVERY finite simple graph `G` on `n` vertices:
`6 * (redTriangles G + blueTriangles G) + 3 * ∑ v, redDeg G v * blueDeg G v = n * (n - 1) * (n - 2)`. -/
theorem goodman_exact_triangle_identity {n : ℕ} (G : FinGraph n) :
    6 * (redTriangles G + blueTriangles G) + 3 * ∑ v : Fin n, redDeg G v * blueDeg G v =
      n * (n - 1) * (n - 2) := by
  let mono : Fin n → Fin n → Fin n → ℕ := fun x y z =>
    if x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y = G.adj y z ∧ G.adj y z = G.adj x z then 1 else 0
  let bich : Fin n → Fin n → Fin n → ℕ := fun x y z =>
    if x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y ≠ G.adj x z then 1 else 0
  -- Pointwise identity on every ordered triple (x, y, z):
  -- 2 * mono(x,y,z) + bich(x,y,z) + bich(y,z,x) + bich(z,x,y) = 2 * [x,y,z distinct]!
  have hpt : ∀ x y z : Fin n,
      2 * mono x y z + bich x y z + bich y z x + bich z x y =
        2 * (if x ≠ y ∧ y ≠ z ∧ x ≠ z then 1 else 0) := by
    intro x y z
    by_cases hdist : x ≠ y ∧ y ≠ z ∧ x ≠ z
    · rcases hdist with ⟨hxy, hyz, hxz⟩
      simp only [mono, bich, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz,
        ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      rw [G.symm y x, G.symm z y, G.symm z x]
      cases G.adj x y <;> cases G.adj y z <;> cases G.adj x z <;> decide
    · have h1 : ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z) := hdist
      have h1m : ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y = G.adj y z ∧ G.adj y z = G.adj x z) :=
        fun ⟨a, b, c, _⟩ => hdist ⟨a, b, c⟩
      have h1b : ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y ≠ G.adj x z) :=
        fun ⟨a, b, c, _⟩ => hdist ⟨a, b, c⟩
      have h2b : ¬ (y ≠ z ∧ z ≠ x ∧ y ≠ x ∧ G.adj y z ≠ G.adj y x) :=
        fun ⟨a, b, c, _⟩ => hdist ⟨c.symm, a, b.symm⟩
      have h3b : ¬ (z ≠ x ∧ x ≠ y ∧ z ≠ y ∧ G.adj z x ≠ G.adj z y) :=
        fun ⟨a, b, c, _⟩ => hdist ⟨b, c.symm, a.symm⟩
      simp only [mono, bich, if_neg h1, if_neg h1m, if_neg h1b, if_neg h2b, if_neg h3b]
  -- Sum the pointwise identity over all (x, y, z) ∈ (Fin n)³:
  have hsum :
      (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (2 * mono x y z + bich x y z + bich y z x + bich z x y)) =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, 2 * (if x ≠ y ∧ y ≠ z ∧ x ≠ z then 1 else 0) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => hpt x y z
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  -- Evaluate the 3 cyclic shifts of bich: all equal 2 * ∑ redDeg * blueDeg!
  have hbich1 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, bich x y z =
      2 * ∑ v : Fin n, redDeg G v * blueDeg G v := bichromatic_wedge_count G
  have hbich2 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, bich y z x =
      2 * ∑ v : Fin n, redDeg G v * blueDeg G v := by
    rw [Finset.sum_comm]
    trans ∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n, bich y z x
    · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    · exact hbich1
  have hbich3 : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, bich z x y =
      2 * ∑ v : Fin n, redDeg G v * blueDeg G v := by
    trans ∑ x : Fin n, ∑ z : Fin n, ∑ y : Fin n, bich z x y
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      exact hbich1
  -- Evaluate ∑ mono = 6 * redTriangles + 6 * blueTriangles!
  have hmono : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, mono x y z =
      6 * (redTriangles G + blueTriangles G) := by
    have hsplit_m : ∀ x y z : Fin n,
        mono x y z =
        (if G.adj x y = true ∧ G.adj y z = true ∧ G.adj x z = true then 1 else 0) +
        (if x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y = false ∧ G.adj y z = false ∧ G.adj x z = false
          then 1 else 0) := by
      intro x y z
      unfold mono
      by_cases hd : x ≠ y ∧ y ≠ z ∧ x ≠ z
      · rcases hd with ⟨h1, h2, h3⟩
        cases G.adj x y <;> cases G.adj y z <;> cases G.adj x z <;> simp [h1, h2, h3]
      · have hnotM : ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y = G.adj y z ∧ G.adj y z = G.adj x z) :=
          fun ⟨a, b, c, _⟩ => hd ⟨a, b, c⟩
        have hnotR : ¬ (G.adj x y = true ∧ G.adj y z = true ∧ G.adj x z = true) := by
          intro ⟨ha, hb, hc⟩
          apply hd
          exact ⟨fun h => by subst h; rw [G.loopless] at ha; exact Bool.noConfusion ha,
                 fun h => by subst h; rw [G.loopless] at hb; exact Bool.noConfusion hb,
                 fun h => by subst h; rw [G.loopless] at hc; exact Bool.noConfusion hc⟩
        have hnotB : ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y = false ∧ G.adj y z = false ∧ G.adj x z = false) := by
          intro ⟨h1, h2, h3, _⟩; exact hd ⟨h1, h2, h3⟩
        simp [hnotM, hnotR, hnotB]
    simp_rw [hsplit_m, Finset.sum_add_distrib]
    have hR : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if G.adj x y = true ∧ G.adj y z = true ∧ G.adj x z = true then (1 : ℕ) else 0) =
        6 * redTriangles G := by
      rw [six_mul_redTriangles_eq_sum_redCommon]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.adj u v = true
      · simp only [huv, ↓reduceIte, true_and, redCommon]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · simp [huv]
    have hB : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.adj x y = false ∧ G.adj y z = false ∧ G.adj x z = false
          then (1 : ℕ) else 0) = 6 * blueTriangles G := by
      rw [six_mul_blueTriangles_eq_sum_blueCommon]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u ≠ v ∧ G.adj u v = false
      · simp only [huv.1, huv.2, ne_eq, not_false_eq_true, true_and, ↓reduceIte, blueCommon]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm (a := v) (b := w),
          ne_comm (a := u) (b := w)]
        tauto
      · rw [if_neg huv]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hn : ¬ (u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.adj u v = false ∧ G.adj v w = false ∧ G.adj u w = false) :=
          fun h => huv ⟨h.1, h.2.2.2.1⟩
        simp [hn]
    rw [hR, hB, Nat.mul_add]
  rw [hmono, hbich1, hbich2, hbich3, card_ordered_distinct_triples] at hsum
  omega

/-! ## Section 3: Goodman's Lower Bounds (`c(K₃) ≥ 1/4`) & Mantel's Turán Theorem -/

/-- **Goodman's Monochromatic Triangle Lower Bound (1959)**:
For EVERY graph `G` on `n ≥ 5` vertices:
`n * (n - 1) * (n - 5) ≤ 24 * (redTriangles G + blueTriangles G)`. -/
theorem goodman_lower_bound {n : ℕ} (hn : 5 ≤ n) (G : FinGraph n) :
    n * (n - 1) * (n - 5) ≤ 24 * (redTriangles G + blueTriangles G) := by
  have hid := goodman_exact_triangle_identity G
  have hdeg_bound : ∀ v : Fin n, 4 * (redDeg G v * blueDeg G v) ≤ (n - 1) ^ 2 := by
    intro v
    have hsum := redDeg_add_blueDeg G v
    have h1 : redDeg G v + blueDeg G v = n - 1 := by omega
    rw [← h1]
    have hsq : (redDeg G v : ℤ) ^ 2 + (blueDeg G v : ℤ) ^ 2 ≥ 2 * (redDeg G v : ℤ) * (blueDeg G v : ℤ) := by
      nlinarith [sq_nonneg ((redDeg G v : ℤ) - (blueDeg G v : ℤ))]
    zify
    nlinarith
  have hsum_bound : 4 * ∑ v : Fin n, redDeg G v * blueDeg G v ≤ n * (n - 1) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ v : Fin n, 4 * (redDeg G v * blueDeg G v)
        ≤ ∑ _v : Fin n, (n - 1) ^ 2 := Finset.sum_le_sum fun v _ => hdeg_bound v
      _ = n * (n - 1) ^ 2 := by simp
  have hcast : ((n * (n - 1) * (n - 5) : ℕ) : ℤ) ≤
      ((24 * (redTriangles G + blueTriangles G) : ℕ) : ℤ) := by
    have h1 : (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 5) =
        4 * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2)) - 3 * ((n : ℤ) * ((n : ℤ) - 1) ^ 2) := by ring
    have hidZ : 6 * ((redTriangles G : ℤ) + (blueTriangles G : ℤ)) +
        3 * ∑ v : Fin n, (redDeg G v : ℤ) * (blueDeg G v : ℤ) =
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
      have := congrArg (Nat.cast (R := ℤ)) hid
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at this
      exact this
    have hsbZ : 4 * ∑ v : Fin n, (redDeg G v : ℤ) * (blueDeg G v : ℤ) ≤
        (n : ℤ) * ((n : ℤ) - 1) ^ 2 := by
      have := Nat.cast_le (α := ℤ).mpr hsum_bound
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
      exact this
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 5 ≤ n)]
    linarith
  exact_mod_cast hcast

/-- **Goodman's Sharp Even-Order Bound**:
For EVERY graph `G` on `n = 2m` vertices:
`m * (m - 1) * (m - 2) ≤ 3 * (redTriangles G + blueTriangles G)`. -/
theorem goodman_even_sharp_bound {m : ℕ} (G : FinGraph (2 * m)) :
    m * (m - 1) * (m - 2) ≤ 3 * (redTriangles G + blueTriangles G) := by
  by_cases hm : m < 2
  · have : m * (m - 1) * (m - 2) = 0 := by
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> norm_num
    rw [this]; exact Nat.zero_le _
  · have hid := goodman_exact_triangle_identity G
    have hdeg : ∀ v : Fin (2 * m), redDeg G v * blueDeg G v ≤ m * (m - 1) := by
      intro v
      have hs := redDeg_add_blueDeg G v
      have h1 : redDeg G v + blueDeg G v = 2 * m - 1 := by omega
      have hZ : ((redDeg G v * blueDeg G v : ℕ) : ℤ) ≤ ((m * (m - 1) : ℕ) : ℤ) := by
        have hsZ : (redDeg G v : ℤ) + (blueDeg G v : ℤ) = 2 * (m : ℤ) - 1 := by omega
        -- Since a + b = 2m - 1, |a - b| ≥ 1, so (a - b)² ≥ 1!
        have hdiff_odd : (redDeg G v : ℤ) - (blueDeg G v : ℤ) ≠ 0 := by omega
        have hdiff_sq : 1 ≤ ((redDeg G v : ℤ) - (blueDeg G v : ℤ)) ^ 2 := by
          have : 1 ≤ |(redDeg G v : ℤ) - (blueDeg G v : ℤ)| :=
            Int.one_le_abs hdiff_odd
          nlinarith [sq_abs ((redDeg G v : ℤ) - (blueDeg G v : ℤ))]
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
        nlinarith
      exact_mod_cast hZ
    have hsum : ∑ v : Fin (2 * m), redDeg G v * blueDeg G v ≤ 2 * m * (m * (m - 1)) :=
      calc ∑ v : Fin (2 * m), redDeg G v * blueDeg G v
          ≤ ∑ _v : Fin (2 * m), m * (m - 1) := Finset.sum_le_sum fun v _ => hdeg v
        _ = 2 * m * (m * (m - 1)) := by simp
    have hZ : ((m * (m - 1) * (m - 2) : ℕ) : ℤ) ≤
        ((3 * (redTriangles G + blueTriangles G) : ℕ) : ℤ) := by
      have hidZ := congrArg (Nat.cast (R := ℤ)) hid
      have hsumZ := Nat.cast_le (α := ℤ).mpr hsum
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_sub (by omega : 2 ≤ 2 * m),
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)] at hidZ hsumZ ⊢
      nlinarith
    exact_mod_cast hZ

/-- **Ramsey Multiplicity Density Bound (`c(K₃) ≥ 1/4`)**:
For EVERY `n ≥ 3` and EVERY graph `G` on `n` vertices, the fraction of monochromatic triangles
satisfies `((redTriangles G + blueTriangles G : ℝ) / (n.choose 3 : ℝ)) ≥ 1 / 4 - 3 / (4 * (n - 2))`. -/
theorem goodman_asymptotic_quarter {n : ℕ} (hn : 3 ≤ n) (G : FinGraph n) :
    (1 / 4 : ℝ) - 3 / (4 * ((n : ℝ) - 2)) ≤
      ((redTriangles G + blueTriangles G : ℕ) : ℝ) / (n.choose 3 : ℝ) := by
  have hchoose : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := 3) hn
    have hfac : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hs1 : k + 3 - 1 = k + 2 := by omega
      have hs2 : k + 3 - 2 = k + 1 := by omega
      have hs3 : k + 3 - 3 = k := by omega
      rw [hs1, hs2, hs3]
      simp only [Nat.factorial_succ]
      ring
    rw [hfac] at h1
    have hpos : 0 < (n - 3).factorial := Nat.factorial_pos _
    have h3 : Nat.factorial 3 = 6 := by decide
    rw [h3] at h1
    nlinarith
  have hcR : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have hZ : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have := congrArg (Nat.cast (R := ℝ)) hchoose
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at this
      exact this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hc_pos : (0 : ℝ) < (n.choose 3 : ℝ) := by rw [hcR]; positivity
  -- Prove 24 * (T_R + T_B) ≥ n(n-1)(n-5) directly over ℝ (works even for n = 3, 4!):
  have h24 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5) ≤
      24 * ((redTriangles G + blueTriangles G : ℕ) : ℝ) := by
    have hid := goodman_exact_triangle_identity G
    have hdeg : ∀ v : Fin n, 4 * ((redDeg G v : ℝ) * (blueDeg G v : ℝ)) ≤ ((n : ℝ) - 1) ^ 2 := by
      intro v
      have hs : (redDeg G v : ℝ) + (blueDeg G v : ℝ) = (n : ℝ) - 1 := by
        have := congrArg (Nat.cast (R := ℝ)) (redDeg_add_blueDeg G v)
        push_cast at this; linarith
      nlinarith [sq_nonneg ((redDeg G v : ℝ) - (blueDeg G v : ℝ))]
    have hsum : 4 * ((∑ v : Fin n, redDeg G v * blueDeg G v : ℕ) : ℝ) ≤
        (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
      push_cast
      rw [Finset.mul_sum]
      calc
        ∑ v : Fin n, 4 * ((redDeg G v : ℝ) * (blueDeg G v : ℝ))
          ≤ ∑ _v : Fin n, ((n : ℝ) - 1) ^ 2 := Finset.sum_le_sum fun v _ => hdeg v
        _ = (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by simp
    have hidR := congrArg (Nat.cast (R := ℝ)) hid
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hidR hsum ⊢
    nlinarith
  rw [le_div_iff₀ hc_pos, hcR]
  have hident : ((1 / 4 : ℝ) - 3 / (4 * ((n : ℝ) - 2))) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5) / 24 := by
    field_simp [ne_of_gt hn2_pos]
    ring
  rw [hident]
  linarith

/-- **Mantel's Triangle-Free Turán Theorem (1907)**:
Every triangle-free graph `G` on `n` vertices (`redTriangles G = 0`) satisfies
`2 * ∑ v, redDeg G v ≤ n ^ 2` (equivalently `4 * |E(G)| ≤ n²`). -/
theorem mantel_triangle_free_edge_bound {n : ℕ} (G : FinGraph n)
    (htf : redTriangles G = 0) :
    2 * ∑ v : Fin n, redDeg G v ≤ n ^ 2 := by
  -- For every red edge (u, v), neighborhoods of u and v are disjoint ⇒ d(u) + d(v) ≤ n!
  have hno_common : ∀ u v : Fin n, G.adj u v = true → redCommon G u v = 0 := by
    intro u v huv
    have hsum0 := six_mul_redTriangles_eq_sum_redCommon G
    rw [htf, mul_zero] at hsum0
    have hrow0 : (∑ w : Fin n, if G.adj u w = true then redCommon G u w else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0.symm) u (Finset.mem_univ u)
    have hterm0 : (if G.adj u v = true then redCommon G u v else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hrow0) v (Finset.mem_univ v)
    simpa [huv] using hterm0
  have hedge_deg : ∀ u v : Fin n, G.adj u v = true → redDeg G u + redDeg G v ≤ n := by
    intro u v huv
    have hdisj : Disjoint
        (Finset.univ.filter fun w : Fin n => G.adj u w = true)
        (Finset.univ.filter fun w : Fin n => G.adj v w = true) := by
      rw [Finset.disjoint_filter]
      intro w _ huw hvw
      have hpos : 0 < redCommon G u v := Finset.card_pos.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw, hvw⟩⟩
      have hzero := hno_common u v huv
      omega
    unfold redDeg
    rw [← Finset.card_union_of_disjoint hdisj]
    calc
      ((Finset.univ.filter fun w : Fin n => G.adj u w = true) ∪
        (Finset.univ.filter fun w : Fin n => G.adj v w = true)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
  -- Sum d(u) + d(v) ≤ n over all directed red edges (u, v): gives 2 ∑ d(u)² ≤ n ∑ d(u)!
  have hsum_sq : 2 * ∑ u : Fin n, (redDeg G u) ^ 2 ≤ n * ∑ u : Fin n, redDeg G u := by
    have hLHS : ∑ u : Fin n, ∑ v : Fin n,
        (if G.adj u v = true then redDeg G u + redDeg G v else 0) =
        2 * ∑ u : Fin n, (redDeg G u) ^ 2 := by
      have hsplit : ∀ u v : Fin n,
          (if G.adj u v = true then redDeg G u + redDeg G v else 0) =
          (if G.adj u v = true then redDeg G u else 0) +
          (if G.adj u v = true then redDeg G v else 0) := by
        intro u v; split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, (if G.adj u v = true then redDeg G u else 0) =
          ∑ u : Fin n, (redDeg G u) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
        rfl
      have h2 : ∑ u : Fin n, ∑ v : Fin n, (if G.adj u v = true then redDeg G v else 0) =
          ∑ u : Fin n, (redDeg G u) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsym_f : ∀ u : Fin n, (if G.adj u v = true then redDeg G v else 0) =
            (if G.adj v u = true then redDeg G v else 0) := fun u => by rw [G.symm u v]
        simp_rw [hsym_f]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
        rfl
      rw [h1, h2]; omega
    have hRHS : ∑ u : Fin n, ∑ v : Fin n, (if G.adj u v = true then n else 0) =
        n * ∑ u : Fin n, redDeg G u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    rw [← hLHS, ← hRHS]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with huv
    · exact hedge_deg u v huv
    · exact le_rfl
  -- Cauchy–Schwarz: (∑ d(u))² ≤ n * ∑ d(u)² via 0 ≤ ∑_u ∑_v (d(u) - d(v))²!
  have hcs : (∑ u : Fin n, redDeg G u) ^ 2 ≤ n * ∑ u : Fin n, (redDeg G u) ^ 2 := by
    have hZ : ((∑ u : Fin n, redDeg G u : ℕ) : ℤ) ^ 2 ≤
        (n : ℤ) * ((∑ u : Fin n, (redDeg G u) ^ 2 : ℕ) : ℤ) := by
      have hnn : (0 : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n, ((redDeg G u : ℤ) - (redDeg G v : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
      have hexp : ∑ u : Fin n, ∑ v : Fin n, ((redDeg G u : ℤ) - (redDeg G v : ℤ)) ^ 2 =
          2 * (n : ℤ) * (∑ u : Fin n, (redDeg G u : ℤ) ^ 2) -
            2 * (∑ u : Fin n, (redDeg G u : ℤ)) ^ 2 := by
        have hpt : ∀ u v : Fin n,
            ((redDeg G u : ℤ) - (redDeg G v : ℤ)) ^ 2 =
            (redDeg G u : ℤ) ^ 2 - 2 * ((redDeg G u : ℤ) * (redDeg G v : ℤ)) + (redDeg G v : ℤ) ^ 2 := by
          intro u v; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring
      rw [hexp] at hnn
      push_cast
      linarith
    exact_mod_cast hZ
  -- Combine: 2 * (∑ d)² ≤ 2 * n * ∑ d² ≤ n² * ∑ d ⇒ 2 * ∑ d ≤ n²!
  by_cases hE0 : ∑ u : Fin n, redDeg G u = 0
  · rw [hE0]; omega
  · have hpos : 0 < ∑ u : Fin n, redDeg G u := Nat.pos_of_ne_zero hE0
    have hmul : (2 * ∑ u : Fin n, redDeg G u) * (∑ u : Fin n, redDeg G u) ≤
        n ^ 2 * (∑ u : Fin n, redDeg G u) := by
      calc
        (2 * ∑ u : Fin n, redDeg G u) * (∑ u : Fin n, redDeg G u)
          = 2 * (∑ u : Fin n, redDeg G u) ^ 2 := by ring
        _ ≤ 2 * (n * ∑ u : Fin n, (redDeg G u) ^ 2) := Nat.mul_le_mul_left 2 hcs
        _ = n * (2 * ∑ u : Fin n, (redDeg G u) ^ 2) := by ring
        _ ≤ n * (n * ∑ u : Fin n, redDeg G u) := Nat.mul_le_mul_left n hsum_sq
        _ = n ^ 2 * (∑ u : Fin n, redDeg G u) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-! ## Section 4: General Goodman Book-Ramsey Inequality & Rousseau–Sheehan `R(B_k, B_k) ≤ 4k + 2` -/

/-- **General Goodman Book-Ramsey Edge-Degree Inequality**:
Every `(B_k, B_m)`-free graph `G` on `n` vertices satisfies:
1. `6 * redTriangles G ≤ (k - 1) * ∑ v, redDeg G v`,
2. `6 * blueTriangles G ≤ (m - 1) * ∑ v, blueDeg G v`,
3. `n * (n - 1) * (n - 2) ≤ ∑ v, (3 * redDeg G v * blueDeg G v + (k - 1) * redDeg G v + (m - 1) * blueDeg G v)`. -/
theorem goodman_book_ramsey_inequality {n k m : ℕ} (G : FinGraph n)
    (hfree : IsBookFree G k m) :
    6 * redTriangles G ≤ (k - 1) * ∑ v : Fin n, redDeg G v ∧
    6 * blueTriangles G ≤ (m - 1) * ∑ v : Fin n, blueDeg G v ∧
    n * (n - 1) * (n - 2) ≤
      ∑ v : Fin n, (3 * (redDeg G v * blueDeg G v) + (k - 1) * redDeg G v + (m - 1) * blueDeg G v) := by
  have hR : 6 * redTriangles G ≤ (k - 1) * ∑ v : Fin n, redDeg G v := by
    rw [six_mul_redTriangles_eq_sum_redCommon, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc
      ∑ v : Fin n, (if G.adj u v = true then redCommon G u v else 0)
        ≤ ∑ v : Fin n, (if G.adj u v = true then k - 1 else 0) := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with huv
          · have hlt := hfree.1 u v huv; omega
          · exact le_rfl
      _ = (k - 1) * redDeg G u := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hB : 6 * blueTriangles G ≤ (m - 1) * ∑ v : Fin n, blueDeg G v := by
    rw [six_mul_blueTriangles_eq_sum_blueCommon, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc
      ∑ v : Fin n, (if u ≠ v ∧ G.adj u v = false then blueCommon G u v else 0)
        ≤ ∑ v : Fin n, (if u ≠ v ∧ G.adj u v = false then m - 1 else 0) := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with huv
          · have hlt := hfree.2 u v huv.1 huv.2; omega
          · exact le_rfl
      _ = (m - 1) * blueDeg G u := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          congr 2; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
  refine ⟨hR, hB, ?_⟩
  have hid := goodman_exact_triangle_identity G
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

/-- **Rousseau–Sheehan Diagonal Book Ramsey Upper Bound (1978)**:
For EVERY `k ≥ 1`, there exists NO `(B_k, B_k)`-free graph on `4 * k + 2` vertices!
That is, `R(B_k, B_k) ≤ 4k + 2` unconditionally for all `k ≥ 1`. -/
theorem rousseau_sheehan_book_ramsey_upper {k : ℕ} (hk : 1 ≤ k)
    (G : FinGraph (4 * k + 2)) : ¬ IsBookFree G k k := by
  intro hfree
  have hIneq := (goodman_book_ramsey_inequality G hfree).2.2
  have hpt : ∀ v : Fin (4 * k + 2),
      3 * (redDeg G v * blueDeg G v) + (k - 1) * redDeg G v + (k - 1) * blueDeg G v ≤
        16 * k ^ 2 + 3 * k - 1 := by
    intro v
    have hs := redDeg_add_blueDeg G v
    have hsum : redDeg G v + blueDeg G v = 4 * k + 1 := by omega
    have hprod : redDeg G v * blueDeg G v ≤ 2 * k * (2 * k + 1) := by
      have hZ : ((redDeg G v * blueDeg G v : ℕ) : ℤ) ≤ ((2 * k * (2 * k + 1) : ℕ) : ℤ) := by
        have h1 : (redDeg G v : ℤ) + (blueDeg G v : ℤ) = 4 * (k : ℤ) + 1 := by omega
        have hne : (redDeg G v : ℤ) - (blueDeg G v : ℤ) ≠ 0 := by omega
        have hsq : 1 ≤ ((redDeg G v : ℤ) - (blueDeg G v : ℤ)) ^ 2 := by
          have : 1 ≤ |(redDeg G v : ℤ) - (blueDeg G v : ℤ)| := Int.one_le_abs hne
          nlinarith [sq_abs ((redDeg G v : ℤ) - (blueDeg G v : ℤ))]
        push_cast
        nlinarith
      exact_mod_cast hZ
    have hZ : ((3 * (redDeg G v * blueDeg G v) + (k - 1) * redDeg G v + (k - 1) * blueDeg G v : ℕ) : ℤ) ≤
        ((16 * k ^ 2 + 3 * k - 1 : ℕ) : ℤ) := by
      have hpZ := Nat.cast_le (α := ℤ).mpr hprod
      have hsZ : (redDeg G v : ℤ) + (blueDeg G v : ℤ) = 4 * (k : ℤ) + 1 := by omega
      push_cast [Nat.cast_sub hk, Nat.cast_sub (by nlinarith : 1 ≤ 16 * k ^ 2 + 3 * k)] at hpZ ⊢
      nlinarith
    exact_mod_cast hZ
  have hsum_le :
      ∑ v : Fin (4 * k + 2),
        (3 * (redDeg G v * blueDeg G v) + (k - 1) * redDeg G v + (k - 1) * blueDeg G v) ≤
      (4 * k + 2) * (16 * k ^ 2 + 3 * k - 1) :=
    calc
      _ ≤ ∑ _v : Fin (4 * k + 2), (16 * k ^ 2 + 3 * k - 1) :=
            Finset.sum_le_sum fun v _ => hpt v
      _ = (4 * k + 2) * (16 * k ^ 2 + 3 * k - 1) := by simp
  have hcomb : (4 * k + 2) * (4 * k + 1) * (4 * k) ≤ (4 * k + 2) * (16 * k ^ 2 + 3 * k - 1) := by
    have h1 : 4 * k + 2 - 1 = 4 * k + 1 := by omega
    have h2 : 4 * k + 2 - 2 = 4 * k := by omega
    rw [h1, h2] at hIneq
    exact le_trans hIneq hsum_le
  have hcancel : (4 * k + 1) * (4 * k) ≤ 16 * k ^ 2 + 3 * k - 1 := by
    have hpos : 0 < 4 * k + 2 := by omega
    have hmul : (4 * k + 2) * ((4 * k + 1) * (4 * k)) ≤ (4 * k + 2) * (16 * k ^ 2 + 3 * k - 1) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hZ := Nat.cast_le (α := ℤ).mpr hcancel
  push_cast [Nat.cast_sub (by nlinarith : 1 ≤ 16 * k ^ 2 + 3 * k)] at hZ
  nlinarith

/-! ## Section 5: Exact Machine-Checked Proof of `R(B₆, B₈) = 29` -/

/-- **Exact Upper Bound `R(B₆, B₈) ≤ 29`**:
There is NO `(B₆, B₈)`-free graph on `29` vertices!
Proof: Goodman's quadratic bound `3 d(28 - d) + 5 d + 7(28 - d) ≤ 756 = 28 * 27` holds with
strict inequality unless `d = 14`, forcing every vertex to have red degree `14` and forcing
`6 * redTriangles G = 5 * (29 * 14) = 2030`, which is impossible modulo `6` (`2030 % 6 = 2`)! -/
theorem book_ramsey_B6_B8_upper_29 (G : FinGraph 29) : ¬ IsBookFree G 6 8 := by
  intro hfree
  have ⟨hR, hB, _⟩ := goodman_book_ramsey_inequality G hfree
  have hid := goodman_exact_triangle_identity G
  let q : Fin 29 → ℕ := fun v =>
    3 * (redDeg G v * blueDeg G v) + 5 * redDeg G v + 7 * blueDeg G v
  -- Pointwise quadratic bound: q(v) ≤ 756, and q(v) ≤ 755 whenever redDeg G v ≠ 14!
  have hq_le : ∀ v : Fin 29, q v ≤ 756 := by
    intro v
    have hs := redDeg_add_blueDeg G v
    have hZ : ((q v : ℕ) : ℤ) ≤ 756 := by
      simp only [q]
      push_cast
      have h1 : (redDeg G v : ℤ) + (blueDeg G v : ℤ) = 28 := by omega
      have hcases : (redDeg G v : ℤ) ≤ 13 ∨ (redDeg G v : ℤ) = 14 ∨ 15 ≤ (redDeg G v : ℤ) := by omega
      rcases hcases with hle | heq | hge <;> nlinarith
    exact_mod_cast hZ
  have hq_strict : ∀ v : Fin 29, redDeg G v ≠ 14 → q v ≤ 755 := by
    intro v hne
    have hs := redDeg_add_blueDeg G v
    have hZ : ((q v : ℕ) : ℤ) ≤ 755 := by
      simp only [q]
      push_cast
      have h1 : (redDeg G v : ℤ) + (blueDeg G v : ℤ) = 28 := by omega
      have hd : (redDeg G v : ℤ) ≤ 13 ∨ 15 ≤ (redDeg G v : ℤ) := by omega
      rcases hd with hle | hge <;> nlinarith
    exact_mod_cast hZ
  -- Show ∑ q v = 29 * 756 = 21924!
  have hsum_q_ge : 21924 ≤ ∑ v : Fin 29, q v := by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum]
    omega
  have hsum_q_le : ∑ v : Fin 29, q v ≤ 21924 := by
    calc ∑ v : Fin 29, q v ≤ ∑ _v : Fin 29, 756 := Finset.sum_le_sum fun v _ => hq_le v
      _ = 21924 := by norm_num
  have hsum_q_eq : ∑ v : Fin 29, q v = 21924 := le_antisymm hsum_q_le hsum_q_ge
  -- Therefore EVERY vertex has redDeg G v = 14!
  have hall14 : ∀ v : Fin 29, redDeg G v = 14 := by
    intro v
    by_contra hne
    have hlt : ∑ u : Fin 29, q u ≤ 21923 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hrest : ∑ u ∈ Finset.univ.erase v, q u ≤ ∑ _u ∈ Finset.univ.erase v, 756 :=
        Finset.sum_le_sum fun u _ => hq_le u
      have hcard : (Finset.univ.erase v : Finset (Fin 29)).card = 28 := by simp
      rw [Finset.sum_const, hcard, smul_eq_mul] at hrest
      have hv := hq_strict v hne
      omega
    omega
  -- Plug redDeg G v = 14 into hR, hB, and hid:
  have hsumR : ∑ v : Fin 29, redDeg G v = 406 := by
    rw [Finset.sum_congr rfl fun v _ => hall14 v]
    norm_num
  have hsumB : ∑ v : Fin 29, blueDeg G v = 406 := by
    have hallB : ∀ v : Fin 29, blueDeg G v = 14 := fun v => by
      have := redDeg_add_blueDeg G v; have := hall14 v; omega
    rw [Finset.sum_congr rfl fun v _ => hallB v]
    norm_num
  have hsumRB : ∑ v : Fin 29, redDeg G v * blueDeg G v = 5684 := by
    have hallRB : ∀ v : Fin 29, redDeg G v * blueDeg G v = 196 := fun v => by
      have h1 := redDeg_add_blueDeg G v
      have h2 := hall14 v
      have h3 : blueDeg G v = 14 := by omega
      rw [h2, h3]
    rw [Finset.sum_congr rfl fun v _ => hallRB v]
    norm_num
  -- Now 6 * redTriangles G ≤ 5 * 406 = 2030, 6 * blueTriangles G ≤ 7 * 406 = 2842,
  -- and 6 * redTriangles G + 6 * blueTriangles G = 21924 - 3 * 5684 = 4872 = 2030 + 2842!
  -- Hence 6 * redTriangles G = 2030, IMPOSSIBLE modulo 6!
  rw [hsumR] at hR
  rw [hsumB] at hB
  rw [hsumRB] at hid
  omega

/-! ### Exact 28-Vertex `2 × 14` Block-Circulant Witness for `R(B₆, B₈) ≥ 29` (Zero `native_decide`) -/

/-- Exact `2 × 14` block-circulant adjacency predicate on `Fin 28`:
- `D00 = {2, 3, 4, 7, 10, 11, 12}` (mod 14, symmetric),
- `D11 = {1, 5, 6, 8, 9, 13}` (mod 14, symmetric),
- `D01 = {1, 7, 9, 10, 11, 12}` (mod 14),
- `D10 = {2, 3, 4, 5, 7, 13}` (`-D01 mod 14`). -/
def inD00 (d : ℕ) : Bool :=
  d == 2 || d == 3 || d == 4 || d == 7 || d == 10 || d == 11 || d == 12

def inD11 (d : ℕ) : Bool :=
  d == 1 || d == 5 || d == 6 || d == 8 || d == 9 || d == 13

def inD01 (d : ℕ) : Bool :=
  d == 1 || d == 7 || d == 9 || d == 10 || d == 11 || d == 12

def inD10 (d : ℕ) : Bool :=
  d == 2 || d == 3 || d == 4 || d == 5 || d == 7 || d == 13

/-- Block-circulant adjacency on `Fin 28`. -/
def witnessB6B8Adj (u v : Fin 28) : Bool :=
  let bu := u.val / 14
  let bv := v.val / 14
  let d := (v.val % 14 + 14 - u.val % 14) % 14
  if bu == 0 then
    if bv == 0 then inD00 d else inD01 d
  else
    if bv == 0 then inD10 d else inD11 d

private lemma witnessB6B8Adj_loopless : ∀ v : Fin 28, witnessB6B8Adj v v = false := by
  decide

private lemma witnessB6B8Adj_symm : ∀ u v : Fin 28, witnessB6B8Adj u v = witnessB6B8Adj v u := by
  decide

/-- The certified 28-vertex `(B₆, B₈)`-free graph witness. -/
def witnessB6B8 : FinGraph 28 where
  adj := witnessB6B8Adj
  loopless := witnessB6B8Adj_loopless
  symm := witnessB6B8Adj_symm

/-- `ℤ/14ℤ` block-preserving cyclic shift automorphism on `Fin 28`. -/
def shift28 (s : ℕ) (u : Fin 28) : Fin 28 :=
  ⟨(u.val / 14) * 14 + (u.val % 14 + s) % 14, by omega⟩

private lemma shift28_block (s : ℕ) (u : Fin 28) :
    (shift28 s u).val / 14 = u.val / 14 := by
  simp only [shift28]
  omega

private lemma shift28_rem (s : ℕ) (u : Fin 28) :
    (shift28 s u).val % 14 = (u.val % 14 + s) % 14 := by
  simp only [shift28]
  omega

private lemma shift28_add (s t : ℕ) (u : Fin 28) :
    shift28 s (shift28 t u) = shift28 (t + s) u := by
  apply Fin.ext
  simp only [shift28]
  have h1 : ((u.val / 14) * 14 + (u.val % 14 + t) % 14) / 14 = u.val / 14 := by omega
  have h2 : ((u.val / 14) * 14 + (u.val % 14 + t) % 14) % 14 = (u.val % 14 + t) % 14 := by omega
  rw [h1, h2]
  congr 1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma shift28_zero (u : Fin 28) : shift28 0 u = u := by
  apply Fin.ext; simp only [shift28]; omega

private lemma shift28_fourteen (u : Fin 28) : shift28 14 u = u := by
  apply Fin.ext; simp only [shift28]; omega

private lemma shift28_bij (s : ℕ) : Function.Bijective (shift28 s) := by
  let inv : Fin 28 → Fin 28 := shift28 (14 - s % 14)
  have hleft : Function.LeftInverse inv (shift28 s) := by
    intro u
    change shift28 (14 - s % 14) (shift28 s u) = u
    rw [shift28_add]
    apply Fin.ext; simp only [shift28]; omega
  have hright : Function.RightInverse inv (shift28 s) := by
    intro u
    change shift28 s (shift28 (14 - s % 14) u) = u
    rw [shift28_add]
    apply Fin.ext; simp only [shift28]; omega
  exact ⟨hleft.injective, hright.surjective⟩

/-- `shift28 s` is an automorphism of `witnessB6B8` for every `s : ℕ`. -/
private lemma witnessB6B8_shift_adj (s : ℕ) (u v : Fin 28) :
    witnessB6B8.adj (shift28 s u) (shift28 s v) = witnessB6B8.adj u v := by
  change witnessB6B8Adj (shift28 s u) (shift28 s v) = witnessB6B8Adj u v
  unfold witnessB6B8Adj
  rw [shift28_block, shift28_block, shift28_rem, shift28_rem]
  have hdiff :
      ((v.val % 14 + s) % 14 + 14 - (u.val % 14 + s) % 14) % 14 =
        (v.val % 14 + 14 - u.val % 14) % 14 := by
    omega
  rw [hdiff]

/-- `shift28 s` preserves `redCommon` on `witnessB6B8`. -/
private lemma witnessB6B8_shift_redCommon (s : ℕ) (u v : Fin 28) :
    redCommon witnessB6B8 (shift28 s u) (shift28 s v) = redCommon witnessB6B8 u v := by
  unfold redCommon
  refine Finset.card_bij (fun w _ => shift28 (14 - s % 14) w) ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have := witnessB6B8_shift_adj (14 - s % 14) (shift28 s u) w
      rw [shift28_add] at this
      have hu : shift28 (s + (14 - s % 14)) u = u := by
        apply Fin.ext; simp only [shift28]; omega
      rw [hu] at this
      rw [this, h1]
    · have := witnessB6B8_shift_adj (14 - s % 14) (shift28 s v) w
      rw [shift28_add] at this
      have hv : shift28 (s + (14 - s % 14)) v = v := by
        apply Fin.ext; simp only [shift28]; omega
      rw [hv] at this
      rw [this, h2]
  · intro w₁ _ w₂ _ h
    exact (shift28_bij (14 - s % 14)).1 h
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
    refine ⟨shift28 s w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [witnessB6B8_shift_adj]; exact h1
    · rw [witnessB6B8_shift_adj]; exact h2
    · rw [shift28_add]; apply Fin.ext; simp only [shift28]; omega

/-- `shift28 s` preserves `blueCommon` on `witnessB6B8`. -/
private lemma witnessB6B8_shift_blueCommon (s : ℕ) (u v : Fin 28) :
    blueCommon witnessB6B8 (shift28 s u) (shift28 s v) = blueCommon witnessB6B8 u v := by
  unfold blueCommon
  have hinj_inv := (shift28_bij (14 - s % 14)).1
  have hinj_s := (shift28_bij s).1
  refine Finset.card_bij (fun w _ => shift28 (14 - s % 14) w) ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwu, hwv, h1, h2⟩
    have hu : shift28 (14 - s % 14) (shift28 s u) = u := by
      rw [shift28_add]; apply Fin.ext; simp only [shift28]; omega
    have hv : shift28 (14 - s % 14) (shift28 s v) = v := by
      rw [shift28_add]; apply Fin.ext; simp only [shift28]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro h; exact hwu (hinj_inv (h.trans hu.symm))
    · intro h; exact hwv (hinj_inv (h.trans hv.symm))
    · have := witnessB6B8_shift_adj (14 - s % 14) (shift28 s u) w
      rw [hu] at this; rw [this, h1]
    · have := witnessB6B8_shift_adj (14 - s % 14) (shift28 s v) w
      rw [hv] at this; rw [this, h2]
  · intro w₁ _ w₂ _ h
    exact hinj_inv h
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwu, hwv, h1, h2⟩
    refine ⟨shift28 s w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro h; exact hwu (hinj_s h)
    · intro h; exact hwv (hinj_s h)
    · rw [witnessB6B8_shift_adj]; exact h1
    · rw [witnessB6B8_shift_adj]; exact h2
    · rw [shift28_add]; apply Fin.ext; simp only [shift28]; omega

/-- Pure kernel-checked orbit representatives (`u = 0` and `u = 14` against all `v : Fin 28`):
only 56 pairs total, verified instantaneously by `decide` (ZERO `native_decide`!). -/
private lemma witnessB6B8_red_orbit0 :
    ∀ v : Fin 28, witnessB6B8.adj ⟨0, by omega⟩ v = true →
      redCommon witnessB6B8 ⟨0, by omega⟩ v < 6 := by
  decide

private lemma witnessB6B8_red_orbit14 :
    ∀ v : Fin 28, witnessB6B8.adj ⟨14, by omega⟩ v = true →
      redCommon witnessB6B8 ⟨14, by omega⟩ v < 6 := by
  decide

private lemma witnessB6B8_blue_orbit0 :
    ∀ v : Fin 28, ⟨0, by omega⟩ ≠ v → witnessB6B8.adj ⟨0, by omega⟩ v = false →
      blueCommon witnessB6B8 ⟨0, by omega⟩ v < 8 := by
  decide

private lemma witnessB6B8_blue_orbit14 :
    ∀ v : Fin 28, ⟨14, by omega⟩ ≠ v → witnessB6B8.adj ⟨14, by omega⟩ v = false →
      blueCommon witnessB6B8 ⟨14, by omega⟩ v < 8 := by
  decide

/-- **Exact Lower Bound `R(B₆, B₈) ≥ 29`**:
The 28-vertex `2 × 14` block-circulant graph `witnessB6B8` is `(B₆, B₈)`-free! -/
theorem book_ramsey_B6_B8_lower_29 : IsBookFree witnessB6B8 6 8 := by
  have horb : ∀ u : Fin 28,
      shift28 (14 - u.val % 14) u = ⟨0, by omega⟩ ∨
        shift28 (14 - u.val % 14) u = ⟨14, by omega⟩ := by
    intro u
    by_cases hu : u.val < 14
    · left; apply Fin.ext; simp only [shift28]; omega
    · right; apply Fin.ext; simp only [shift28]; omega
  constructor
  · intro u v huv
    let s := 14 - u.val % 14
    rw [← witnessB6B8_shift_redCommon s u v]
    have huv' : witnessB6B8.adj (shift28 s u) (shift28 s v) = true := by
      rw [witnessB6B8_shift_adj]; exact huv
    rcases horb u with h0 | h14
    · rw [h0] at huv' ⊢
      exact witnessB6B8_red_orbit0 (shift28 s v) huv'
    · rw [h14] at huv' ⊢
      exact witnessB6B8_red_orbit14 (shift28 s v) huv'
  · intro u v huv hadj
    let s := 14 - u.val % 14
    rw [← witnessB6B8_shift_blueCommon s u v]
    have huv' : shift28 s u ≠ shift28 s v := fun h => huv ((shift28_bij s).1 h)
    have hadj' : witnessB6B8.adj (shift28 s u) (shift28 s v) = false := by
      rw [witnessB6B8_shift_adj]; exact hadj
    rcases horb u with h0 | h14
    · rw [h0] at huv' hadj' ⊢
      exact witnessB6B8_blue_orbit0 (shift28 s v) huv' hadj'
    · rw [h14] at huv' hadj' ⊢
      exact witnessB6B8_blue_orbit14 (shift28 s v) huv' hadj'

/-- **Exact Determination of the Book Ramsey Number `R(B₆, B₈) = 29`**:
There exists a `(B₆, B₈)`-free graph on `28` vertices, and NO `(B₆, B₈)`-free graph exists on
`29` vertices! -/
theorem book_ramsey_B6_B8_exact_29 :
    (∃ G : FinGraph 28, IsBookFree G 6 8) ∧ (∀ G : FinGraph 29, ¬ IsBookFree G 6 8) :=
  ⟨⟨witnessB6B8, book_ramsey_B6_B8_lower_29⟩, book_ramsey_B6_B8_upper_29⟩

#print axioms redDeg_add_blueDeg
#print axioms blueDeg_eq_sub
#print axioms redDeg_le_pred
#print axioms six_mul_redTriangles_eq_sum_redCommon
#print axioms six_mul_blueTriangles_eq_sum_blueCommon
#print axioms goodman_exact_triangle_identity
#print axioms goodman_lower_bound
#print axioms goodman_even_sharp_bound
#print axioms goodman_asymptotic_quarter
#print axioms mantel_triangle_free_edge_bound
#print axioms goodman_book_ramsey_inequality
#print axioms rousseau_sheehan_book_ramsey_upper
#print axioms book_ramsey_B6_B8_upper_29
#print axioms book_ramsey_B6_B8_lower_29
#print axioms book_ramsey_B6_B8_exact_29

end Wave12.RamseyMultiplicityGoodmanBridge
