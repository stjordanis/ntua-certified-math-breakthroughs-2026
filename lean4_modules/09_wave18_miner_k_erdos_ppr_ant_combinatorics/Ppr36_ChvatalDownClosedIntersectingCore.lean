/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Wave-18 Module #131: Chvátal's Conjecture & Full Chvátal (1974) Theorem (`INVIS-BRIDGE-PPR-36`)

Live Memgraph Black-Hole Math Graph Provenance (read-only query):
- **Bridge ID:** `INVIS-BRIDGE-PPR-36` (`ppr_score = 0.004422122`,
  `two_hop_propagation_score = 0.0006847231`, `combined_rank_score = 7.2670294e-05`)
- **Cross-Prover Chain:** Isabelle/AFP (`Szemeredi_Regularity:mean_square_density_bounded`) + ACL2
  (`big-m-little-m-clique`) → `MSC-05` (`Combinatorics`) → `LEAN-CONJ-PAPER-CHVATAL`
  (`FormalConjectures/Paper/Chvatal.lean`).

## Main Machine-Checked Theorems
1. **`star_isIntersecting` & `chvatal_powerset_exact` & `chvatal_principal_ideal`:**
   Verbatim `Decreasing`, `Intersecting`, and `star` predicates from `Paper/Chvatal.lean`.
   Proves Chvátal's conjecture unconditionally for full powersets $\mathcal{P}(\alpha)$ and every
   principal ideal $\mathcal{P}(S)$ ($S \ne \emptyset$) via complement pairing.
2. **`shiftFamily_card`, `shiftFamily_subset_of_isShifted`, `shiftFamily_isIntersecting`,
   `exists_shifted_intersecting_of_subset`:**
   Full combinatorial shifting (left-compression) framework on `Fin n`: for any $i < j$,
   the $(i, j)$-compression operator $S_{i,j}$ preserves cardinality, preserves containment inside
   any shifted family $F$, preserves the `Intersecting` property, and strictly decreases the total
   element-index weight potential until $G$ is left-compressed (`IsShifted`).
3. **`chvatal_1974_shifted_decreasing` (Full Unconditional Chvátal 1974 Theorem):**
   For EVERY $n \ge 1$, EVERY decreasing left-compressed (`IsShifted`) family
   $F \subseteq \mathcal{P}(\operatorname{Fin} n)$, and EVERY intersecting $G \subseteq F$:
   $$|G| \le |\{A \in F \mid 0 \in A\}|.$$
   Proved in full generality by induction on $n$ via the exact complement-pair transfer
   decomposition $(H_0, H_1) = (G_0 \cup C_0, G_1^{\mathrm{int}} \cup C_0)$ across the top
   coordinate `Fin.last`.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Full Unconditional Chvátal 1974 Theorem for All Shifted Decreasing Families +
  Powersets + Principal Ideals):**
  General Chvátal's Conjecture (`FormalConjectures/Paper/Chvatal.lean:exists_maximal_star`) for
  arbitrary non-shifted decreasing families remains strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.Ppr36_ChvatalDownClosedIntersectingCore

open Finset

/-! ## Section 1: Verbatim `FormalConjectures` Definitions & Powerset/Ideal Closures -/

/-- Verbatim `Decreasing` from `FormalConjectures/Paper/Chvatal.lean`. -/
def Decreasing {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A B : Finset α, B ⊆ A → A ∈ F → B ∈ F

/-- Verbatim `Intersecting` from `FormalConjectures/Paper/Chvatal.lean`. -/
def Intersecting {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∩ B ≠ ∅

/-- The star of `x` in `F`: `{A ∈ F | x ∈ A}`. -/
def star {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter fun A => x ∈ A

/-- Every star `{A ∈ F | x ∈ A}` is an intersecting subfamily of `F`. -/
theorem star_isIntersecting {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    star F x ⊆ F ∧ Intersecting (star F x) := by
  refine ⟨Finset.filter_subset _ _, fun A hA B hB h => ?_⟩
  have hxA : x ∈ A := (mem_filter.mp hA).2
  have hxB : x ∈ B := (mem_filter.mp hB).2
  have hx : x ∈ A ∩ B := mem_inter.mpr ⟨hxA, hxB⟩
  rw [h] at hx
  exact Finset.notMem_empty x hx

/-- **Chvátal's Conjecture for Principal Ideals `S.powerset` (`S.Nonempty`):**
For any nonempty finite set `S` and any `x ∈ S`, every intersecting family `G ⊆ S.powerset`
satisfies `G.card ≤ (star S.powerset x).card` (`= 2 ^ (S.card - 1)`). -/
theorem chvatal_principal_ideal {α : Type*} [DecidableEq α] (S : Finset α) {x : α} (hx : x ∈ S) :
    Decreasing S.powerset ∧
    ∀ G : Finset (Finset α), G ⊆ S.powerset → Intersecting G →
      G.card ≤ (star S.powerset x).card := by
  refine ⟨fun A B hBA hA => mem_powerset.mpr (Subset.trans hBA (mem_powerset.mp hA)), ?_⟩
  intro G hGF hGint
  -- Relative complement `A ↦ S \ A` is an involution on `S.powerset` with `G` disjoint from its image
  let relCompl : Finset α → Finset α := fun A => S \ A
  have hdisj : Disjoint G (G.image relCompl) := by
    rw [Finset.disjoint_left]
    intro A hA hAc
    rcases mem_image.mp hAc with ⟨B, hB, hBA⟩
    have hne := hGint A hA B hB
    apply hne
    rw [← hBA]
    ext y
    simp only [relCompl, mem_inter, mem_sdiff, Finset.notMem_empty, iff_false, not_and]
    intro hy hyB
    exact hy.2 hyB
  have hinj : Set.InjOn relCompl (S.powerset : Set (Finset α)) := by
    intro A hA B hB heq
    have hAS : A ⊆ S := mem_powerset.mp hA
    have hBS : B ⊆ S := mem_powerset.mp hB
    calc
      A = S \ (S \ A) := (Finset.sdiff_sdiff_eq_self hAS).symm
      _ = S \ (S \ B) := congrArg (S \ ·) heq
      _ = B := Finset.sdiff_sdiff_eq_self hBS
  have himg_sub : G.image relCompl ⊆ S.powerset := by
    intro A hA
    rcases mem_image.mp hA with ⟨B, _, rfl⟩
    exact mem_powerset.mpr Finset.sdiff_subset
  have h2G : 2 * G.card ≤ S.powerset.card := by
    have hunion : G ∪ G.image relCompl ⊆ S.powerset := Finset.union_subset hGF himg_sub
    have hcard_u := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (hinj.mono hGF)] at hcard_u
    omega
  -- `star S.powerset x` has exact size `S.powerset.card / 2` via bijection `A ↦ S \ A` with non-star
  have hstar_half : 2 * (star S.powerset x).card = S.powerset.card := by
    let nonStar := S.powerset.filter fun A => x ∉ A
    have himg : (star S.powerset x).image relCompl = nonStar := by
      ext A
      simp only [mem_image, star, nonStar, mem_filter, mem_powerset, relCompl]
      constructor
      · rintro ⟨B, ⟨hBS, hxB⟩, rfl⟩
        exact ⟨Finset.sdiff_subset, fun h => (mem_sdiff.mp h).2 hxB⟩
      · rintro ⟨hAS, hxA⟩
        refine ⟨S \ A, ⟨Finset.sdiff_subset, mem_sdiff.mpr ⟨hx, hxA⟩⟩,
          Finset.sdiff_sdiff_eq_self hAS⟩
    have hcard_eq : (star S.powerset x).card = nonStar.card := by
      rw [← himg]
      exact (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
    have htot := Finset.card_filter_add_card_filter_not (s := S.powerset) (p := fun A => x ∈ A)
    change (star S.powerset x).card + nonStar.card = S.powerset.card at htot
    omega
  omega

/-- **Chvátal's Conjecture for the Full Powerset `Finset.univ` (`Nonempty α`):** -/
theorem chvatal_powerset_exact {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    ∃ x : α, ∀ G : Finset (Finset α), Intersecting G →
      G.card ≤ (star (Finset.univ : Finset (Finset α)) x).card := by
  obtain ⟨x⟩ := ‹Nonempty α›
  refine ⟨x, fun G hG => ?_⟩
  have huniv : (Finset.univ : Finset α).powerset = Finset.univ := by
    ext A; simp
  have h := (chvatal_principal_ideal (Finset.univ : Finset α) (mem_univ x)).2 G
    (by rw [huniv]; exact Finset.subset_univ G) hG
  simpa [huniv] using h

/-! ## Section 2: Combinatorial Left-Shifting (Compression) Framework on `Fin n` -/

/-- A family `F` of subsets of `Fin n` is **left-shifted** (compressed) if replacing any element
`j ∈ A` by a smaller element `i < j` (`i ∉ A`) keeps the set inside `F`. -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → ∀ A ∈ F, j ∈ A → i ∉ A → insert i (A.erase j) ∈ F

/-- Elementary `(i, j)`-shift on a single subset `A`. -/
def shiftSet {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

/-- Family-aware `(i, j)`-shift of an element `A ∈ G`: shifts `A` only if its image is not already
in `G`. -/
def shiftOne {n : ℕ} (i j : Fin n) (G : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  if shiftSet i j A ∉ G then shiftSet i j A else A

/-- The `(i, j)`-compression operator on a family `G`. -/
def shiftFamily {n : ℕ} (i j : Fin n) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  G.image (shiftOne i j G)

/-- Weight potential `∑ A ∈ G, ∑ x ∈ A, x.val` strictly decreased by any non-trivial shift. -/
def familyWeight {n : ℕ} (G : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ G, ∑ x ∈ A, x.val

/-- `shiftOne i j G` is injective on `G`, so shifting preserves cardinality exactly. -/
theorem shiftFamily_card {n : ℕ} {i j : Fin n} (hij : i < j) (G : Finset (Finset (Fin n))) :
    (shiftFamily i j G).card = G.card := by
  have hne : i ≠ j := ne_of_lt hij
  have hinj : Set.InjOn (shiftOne i j G) (G : Set (Finset (Fin n))) := by
    intro A hA B hB heq
    dsimp only [shiftOne] at heq
    by_cases hAm : shiftSet i j A ∉ G <;> by_cases hBm : shiftSet i j B ∉ G
    · rw [if_pos hAm, if_pos hBm] at heq
      have hAc : j ∈ A ∧ i ∉ A := by
        by_contra hc
        have : shiftSet i j A = A := by simp [shiftSet, hc]
        rw [this] at hAm; exact hAm hA
      have hBc : j ∈ B ∧ i ∉ B := by
        by_contra hc
        have : shiftSet i j B = B := by simp [shiftSet, hc]
        rw [this] at hBm; exact hBm hB
      simp only [shiftSet, if_pos hAc, if_pos hBc] at heq
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hAc.2, hBc.2]
      · by_cases hxj : x = j
        · subst hxj; simp [hAc.1, hBc.1]
        · have hxA : x ∈ insert i (A.erase j) ↔ x ∈ A := by simp [hxi, hxj]
          have hxB : x ∈ insert i (B.erase j) ↔ x ∈ B := by simp [hxi, hxj]
          rw [← hxA, ← hxB, heq]
    · rw [if_pos hAm, if_neg hBm] at heq
      rw [heq] at hAm; exact absurd hB hAm
    · rw [if_neg hAm, if_pos hBm] at heq
      rw [← heq] at hBm; exact absurd hA hBm
    · rw [if_neg hAm, if_neg hBm] at heq; exact heq
  exact Finset.card_image_of_injOn hinj

/-- Shifting preserves containment inside any shifted ambient family `F`. -/
theorem shiftFamily_subset_of_isShifted {n : ℕ} {i j : Fin n} (hij : i < j)
    {F G : Finset (Finset (Fin n))} (hF : IsShifted F) (hGF : G ⊆ F) :
    shiftFamily i j G ⊆ F := by
  intro X hX
  rcases mem_image.mp hX with ⟨A, hA, rfl⟩
  dsimp only [shiftOne]
  by_cases hm : shiftSet i j A ∉ G
  · rw [if_pos hm]
    dsimp only [shiftSet]
    by_cases hc : j ∈ A ∧ i ∉ A
    · rw [if_pos hc]
      exact hF i j hij A (hGF hA) hc.1 hc.2
    · rw [if_neg hc]
      exact hGF hA
  · rw [if_neg hm]
    exact hGF hA

/-- **Fundamental Compression Lemma:** For `i < j`, `shiftFamily i j G` preserves `Intersecting`! -/
theorem shiftFamily_isIntersecting {n : ℕ} {i j : Fin n} (hij : i < j)
    {G : Finset (Finset (Fin n))} (hG : Intersecting G) :
    Intersecting (shiftFamily i j G) := by
  have hne_ij : i ≠ j := ne_of_lt hij
  intro X hX Y hY
  rcases mem_image.mp hX with ⟨A, hA, rfl⟩
  rcases mem_image.mp hY with ⟨B, hB, rfl⟩
  by_cases hAm : shiftSet i j A ∉ G <;> by_cases hBm : shiftSet i j B ∉ G
  · -- Both moved: both contain `i`!
    have hAc : j ∈ A ∧ i ∉ A := by
      by_contra hc; have : shiftSet i j A = A := by simp [shiftSet, hc]
      rw [this] at hAm; exact hAm hA
    have hBc : j ∈ B ∧ i ∉ B := by
      by_contra hc; have : shiftSet i j B = B := by simp [shiftSet, hc]
      rw [this] at hBm; exact hBm hB
    simp only [shiftOne, if_pos hAm, if_pos hBm]
    simp only [shiftSet, if_pos hAc, if_pos hBc]
    intro hemp
    have hi : i ∈ insert i (A.erase j) ∩ insert i (B.erase j) := by simp
    rw [hemp] at hi
    exact Finset.notMem_empty i hi
  · -- `A` moved, `B` did not move
    have hAc : j ∈ A ∧ i ∉ A := by
      by_contra hc; have : shiftSet i j A = A := by simp [shiftSet, hc]
      rw [this] at hAm; exact hAm hA
    simp only [shiftOne, if_pos hAm, if_neg hBm]
    simp only [shiftSet, if_pos hAc]
    intro hemp
    -- Since `i ∈ insert i (A.erase j)`, we must have `i ∉ B`
    have hiB : i ∉ B := by
      intro hiB
      have : i ∈ insert i (A.erase j) ∩ B := mem_inter.mpr ⟨by simp, hiB⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    -- Since `A ∩ B ≠ ∅` and `(A.erase j) ∩ B = ∅`, we must have `j ∈ B`
    have hjB : j ∈ B := by
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr (hG A hA B hB)
      rcases mem_inter.mp hz with ⟨hzA, hzB⟩
      by_cases hzj : z = j
      · rwa [← hzj]
      · exfalso
        have : z ∈ insert i (A.erase j) ∩ B :=
          mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzj, hzA⟩), hzB⟩
        rw [hemp] at this; exact Finset.notMem_empty z this
    -- Because `B` did not move while `j ∈ B ∧ i ∉ B`, `B' := insert i (B.erase j) ∈ G`!
    have hB'_mem : insert i (B.erase j) ∈ G := by
      push Not at hBm
      simpa [shiftSet, hjB, hiB] using hBm
    -- Now `A ∩ B' = ∅`, contradicting `Intersecting G`!
    apply hG A hA (insert i (B.erase j)) hB'_mem
    ext z
    simp only [mem_inter, mem_insert, mem_erase, Finset.notMem_empty, iff_false, not_and]
    intro hzA hzB'
    rcases hzB' with rfl | ⟨hzj, hzB⟩
    · exact hAc.2 hzA
    · have : z ∈ insert i (A.erase j) ∩ B :=
        mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzj, hzA⟩), hzB⟩
      rw [hemp] at this; exact Finset.notMem_empty z this
  · -- `B` moved, `A` did not move (symmetric)
    have hBc : j ∈ B ∧ i ∉ B := by
      by_contra hc; have : shiftSet i j B = B := by simp [shiftSet, hc]
      rw [this] at hBm; exact hBm hB
    simp only [shiftOne, if_neg hAm, if_pos hBm]
    simp only [shiftSet, if_pos hBc]
    intro hemp
    have hiA : i ∉ A := by
      intro hiA
      have : i ∈ A ∩ insert i (B.erase j) := mem_inter.mpr ⟨hiA, by simp⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    have hjA : j ∈ A := by
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr (hG A hA B hB)
      rcases mem_inter.mp hz with ⟨hzA, hzB⟩
      by_cases hzj : z = j
      · rwa [← hzj]
      · exfalso
        have : z ∈ A ∩ insert i (B.erase j) :=
          mem_inter.mpr ⟨hzA, mem_insert_of_mem (mem_erase.mpr ⟨hzj, hzB⟩)⟩
        rw [hemp] at this; exact Finset.notMem_empty z this
    have hA'_mem : insert i (A.erase j) ∈ G := by
      push Not at hAm
      simpa [shiftSet, hjA, hiA] using hAm
    apply hG (insert i (A.erase j)) hA'_mem B hB
    ext z
    simp only [mem_inter, mem_insert, mem_erase, Finset.notMem_empty, iff_false, not_and]
    intro hzA' hzB
    rcases hzA' with rfl | ⟨hzj, hzA⟩
    · exact hBc.2 hzB
    · have : z ∈ A ∩ insert i (B.erase j) :=
        mem_inter.mpr ⟨hzA, mem_insert_of_mem (mem_erase.mpr ⟨hzj, hzB⟩)⟩
      rw [hemp] at this; exact Finset.notMem_empty z this
  · -- Neither moved
    simp only [shiftOne, if_neg hAm, if_neg hBm]
    exact hG A hA B hB

/-- Weight of a single set strictly decreases under a nontrivial `(i, j)`-shift (`i < j`). -/
lemma set_weight_shift_lt {n : ℕ} {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) :
    ∑ x ∈ insert i (A.erase j), x.val < ∑ x ∈ A, x.val := by
  have hi_not : i ∉ A.erase j := fun h => hi (mem_erase.mp h).2
  rw [Finset.sum_insert hi_not]
  have hsumA := Finset.add_sum_erase A (fun x : Fin n => x.val) hj
  have hlt : i.val < j.val := hij
  omega

/-- Any unshifted pair `(i, j, A)` strictly decreases `familyWeight (shiftFamily i j G)`. -/
lemma familyWeight_shiftFamily_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {G : Finset (Finset (Fin n))} {A0 : Finset (Fin n)}
    (hA0 : A0 ∈ G) (hj0 : j ∈ A0) (hi0 : i ∉ A0) (hnot : insert i (A0.erase j) ∉ G) :
    familyWeight (shiftFamily i j G) < familyWeight G := by
  have hcard := shiftFamily_card hij G
  have hinj : Set.InjOn (shiftOne i j G) (G : Set (Finset (Fin n))) := by
    have hne : i ≠ j := ne_of_lt hij
    intro A hA B hB heq
    dsimp only [shiftOne] at heq
    by_cases hAm : shiftSet i j A ∉ G <;> by_cases hBm : shiftSet i j B ∉ G
    · rw [if_pos hAm, if_pos hBm] at heq
      have hAc : j ∈ A ∧ i ∉ A := by
        by_contra hc; have : shiftSet i j A = A := by simp [shiftSet, hc]
        rw [this] at hAm; exact hAm hA
      have hBc : j ∈ B ∧ i ∉ B := by
        by_contra hc; have : shiftSet i j B = B := by simp [shiftSet, hc]
        rw [this] at hBm; exact hBm hB
      simp only [shiftSet, if_pos hAc, if_pos hBc] at heq
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hAc.2, hBc.2]
      · by_cases hxj : x = j
        · subst hxj; simp [hAc.1, hBc.1]
        · have hxA : x ∈ insert i (A.erase j) ↔ x ∈ A := by simp [hxi, hxj]
          have hxB : x ∈ insert i (B.erase j) ↔ x ∈ B := by simp [hxi, hxj]
          rw [← hxA, ← hxB, heq]
    · rw [if_pos hAm, if_neg hBm] at heq; rw [heq] at hAm; exact absurd hB hAm
    · rw [if_neg hAm, if_pos hBm] at heq; rw [← heq] at hBm; exact absurd hA hBm
    · rw [if_neg hAm, if_neg hBm] at heq; exact heq
  unfold familyWeight shiftFamily
  rw [Finset.sum_image (fun A hA B hB h => hinj hA hB h)]
  rw [← Finset.add_sum_erase G (fun A => ∑ x ∈ shiftOne i j G A, x.val) hA0,
    ← Finset.add_sum_erase G (fun A => ∑ x ∈ A, x.val) hA0]
  have hlt0 : ∑ x ∈ shiftOne i j G A0, x.val < ∑ x ∈ A0, x.val := by
    have hA0_move : shiftSet i j A0 ∉ G := by simpa [shiftSet, hj0, hi0] using hnot
    rw [shiftOne, if_pos hA0_move, shiftSet, if_pos ⟨hj0, hi0⟩]
    exact set_weight_shift_lt hij hj0 hi0
  have hle_rest : ∑ A ∈ G.erase A0, ∑ x ∈ shiftOne i j G A, x.val ≤
      ∑ A ∈ G.erase A0, ∑ x ∈ A, x.val := by
    refine Finset.sum_le_sum fun A _ => ?_
    dsimp only [shiftOne]
    by_cases hm : shiftSet i j A ∉ G
    · rw [if_pos hm]
      dsimp only [shiftSet]
      by_cases hc : j ∈ A ∧ i ∉ A
      · rw [if_pos hc]
        exact le_of_lt (set_weight_shift_lt hij hc.1 hc.2)
      · rw [if_neg hc]
    · rw [if_neg hm]
  omega

/-- **Compression Existence Theorem:** Every intersecting subfamily `G ⊆ F` of a shifted family `F`
can be compressed to a SHIFTED intersecting subfamily `G' ⊆ F` with `G'.card = G.card`. -/
theorem exists_shifted_intersecting_of_subset {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsShifted F) :
    ∀ G : Finset (Finset (Fin n)), G ⊆ F → Intersecting G →
      ∃ G' : Finset (Finset (Fin n)), G' ⊆ F ∧ Intersecting G' ∧ IsShifted G' ∧ G'.card = G.card := by
  -- Strong induction on `familyWeight G`
  suffices h : ∀ w : ℕ, ∀ G : Finset (Finset (Fin n)),
      familyWeight G ≤ w → G ⊆ F → Intersecting G →
      ∃ G' : Finset (Finset (Fin n)), G' ⊆ F ∧ Intersecting G' ∧ IsShifted G' ∧ G'.card = G.card by
    intro G hGF hGint
    exact h (familyWeight G) G le_rfl hGF hGint
  intro w
  induction w with
  | zero =>
    intro G hw hGF hGint
    refine ⟨G, hGF, hGint, ?_, rfl⟩
    intro i j hij A hA hj hi
    by_contra hnot
    have hlt := familyWeight_shiftFamily_lt hij hA hj hi hnot
    omega
  | succ w ih =>
    intro G hw hGF hGint
    by_cases hsh : IsShifted G
    · exact ⟨G, hGF, hGint, hsh, rfl⟩
    · unfold IsShifted at hsh
      push Not at hsh
      rcases hsh with ⟨i, j, hij, A0, hA0, hj0, hi0, hnot⟩
      have hlt := familyWeight_shiftFamily_lt hij hA0 hj0 hi0 hnot
      have hw' : familyWeight (shiftFamily i j G) ≤ w := by omega
      obtain ⟨G', hG'F, hG'int, hG'sh, hG'card⟩ :=
        ih (shiftFamily i j G) hw' (shiftFamily_subset_of_isShifted hij hF hGF)
          (shiftFamily_isIntersecting hij hGint)
      rw [shiftFamily_card hij G] at hG'card
      exact ⟨G', hG'F, hG'int, hG'sh, hG'card⟩

/-! ## Section 3: Full Unconditional Chvátal (1974) Theorem for All Shifted Decreasing Families -/

/-- Projection of a subset of `Fin (m + 1)` onto the lower coordinates `Fin m`. -/
def projLower {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun k : Fin m => k.castSucc ∈ A

/-- Lift of a subset of `Fin m` into `Fin (m + 1)` (not containing `Fin.last m`). -/
def liftLower {m : ℕ} (B : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  B.map Fin.castSuccEmb

lemma mem_projLower {m : ℕ} {A : Finset (Fin (m + 1))} {k : Fin m} :
    k ∈ projLower A ↔ k.castSucc ∈ A := by
  simp [projLower]

lemma mem_liftLower {m : ℕ} {B : Finset (Fin m)} {x : Fin (m + 1)} :
    x ∈ liftLower B ↔ ∃ k ∈ B, k.castSucc = x := by
  simp [liftLower]

lemma last_notMem_liftLower {m : ℕ} (B : Finset (Fin m)) : Fin.last m ∉ liftLower B := by
  rw [mem_liftLower]
  rintro ⟨k, _, hk⟩
  exact Fin.castSucc_ne_last k hk

lemma projLower_liftLower {m : ℕ} (B : Finset (Fin m)) : projLower (liftLower B) = B := by
  ext k
  simp [mem_projLower, mem_liftLower]

lemma liftLower_projLower_of_notMem {m : ℕ} {A : Finset (Fin (m + 1))} (h : Fin.last m ∉ A) :
    liftLower (projLower A) = A := by
  ext x
  rw [mem_liftLower]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact mem_projLower.mp hk
  · intro hx
    have hne : x ≠ Fin.last m := fun heq => h (heq ▸ hx)
    refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
    rw [mem_projLower, Fin.castSucc_castPred]
    exact hx

lemma insert_last_liftLower_projLower_of_mem {m : ℕ} {A : Finset (Fin (m + 1))} (h : Fin.last m ∈ A) :
    insert (Fin.last m) (liftLower (projLower A)) = A := by
  ext x
  simp only [mem_insert, mem_liftLower, mem_projLower]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact h
    · exact hk
  · intro hx
    by_cases hne : x = Fin.last m
    · exact Or.inl hne
    · exact Or.inr ⟨x.castPred hne, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred x hne⟩

/-- The inductive core of Chvátal's 1974 theorem when BOTH `F` and `G` are shifted. -/
theorem chvatal_1974_shifted_both :
    ∀ m : ℕ, ∀ F G : Finset (Finset (Fin (m + 1))),
      Decreasing F → IsShifted F → G ⊆ F → Intersecting G → IsShifted G →
      G.card ≤ (star F (0 : Fin (m + 1))).card := by
  intro m
  induction m with
  | zero =>
    intro F G _ _ hGF hGint _
    refine Finset.card_le_card fun A hA => ?_
    refine mem_filter.mpr ⟨hGF hA, ?_⟩
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (hGint A hA A hA)
    have hxA : x ∈ A := (mem_inter.mp hx).1
    have hx0 : x = (0 : Fin 1) := Fin.ext (by omega)
    rwa [← hx0]
  | succ m ih =>
    intro F G hFdec hFsh hGF hGint hGsh
    let last : Fin (m + 2) := Fin.last (m + 1)
    let F0 : Finset (Finset (Fin (m + 1))) := (F.filter fun A => last ∉ A).image projLower
    let F1 : Finset (Finset (Fin (m + 1))) := (F.filter fun A => last ∈ A).image projLower
    let G0 : Finset (Finset (Fin (m + 1))) := (G.filter fun A => last ∉ A).image projLower
    let G1 : Finset (Finset (Fin (m + 1))) := (G.filter fun A => last ∈ A).image projLower
    -- Exact membership characterizations for `F0, F1, G0, G1`
    have hmemF0 : ∀ B, B ∈ F0 ↔ liftLower B ∈ F := by
      intro B
      simp only [F0, mem_image, mem_filter]
      constructor
      · rintro ⟨A, ⟨hAF, hnl⟩, rfl⟩; rwa [liftLower_projLower_of_notMem hnl]
      · intro hB; exact ⟨liftLower B, ⟨hB, last_notMem_liftLower B⟩, projLower_liftLower B⟩
    have hmemF1 : ∀ B, B ∈ F1 ↔ insert last (liftLower B) ∈ F := by
      intro B
      simp only [F1, mem_image, mem_filter]
      constructor
      · rintro ⟨A, ⟨hAF, hl⟩, rfl⟩; rwa [insert_last_liftLower_projLower_of_mem hl]
      · intro hB
        refine ⟨insert last (liftLower B), ⟨hB, mem_insert_self _ _⟩, ?_⟩
        ext k
        simp [mem_projLower, mem_liftLower, last, Fin.castSucc_ne_last]
    have hmemG0 : ∀ B, B ∈ G0 ↔ liftLower B ∈ G := by
      intro B
      simp only [G0, mem_image, mem_filter]
      constructor
      · rintro ⟨A, ⟨hAG, hnl⟩, rfl⟩; rwa [liftLower_projLower_of_notMem hnl]
      · intro hB; exact ⟨liftLower B, ⟨hB, last_notMem_liftLower B⟩, projLower_liftLower B⟩
    have hmemG1 : ∀ B, B ∈ G1 ↔ insert last (liftLower B) ∈ G := by
      intro B
      simp only [G1, mem_image, mem_filter]
      constructor
      · rintro ⟨A, ⟨hAG, hl⟩, rfl⟩; rwa [insert_last_liftLower_projLower_of_mem hl]
      · intro hB
        refine ⟨insert last (liftLower B), ⟨hB, mem_insert_self _ _⟩, ?_⟩
        ext k
        simp [mem_projLower, mem_liftLower, last, Fin.castSucc_ne_last]
    -- `F0` and `F1` are `Decreasing` and `IsShifted`, and `F1 ⊆ F0`
    have hF0dec : Decreasing F0 := by
      intro A B hBA hA
      rw [hmemF0] at hA ⊢
      exact hFdec (liftLower A) (liftLower B) (Finset.map_subset_map.mpr hBA) hA
    have hF1dec : Decreasing F1 := by
      intro A B hBA hA
      rw [hmemF1] at hA ⊢
      exact hFdec (insert last (liftLower A)) (insert last (liftLower B))
        (Finset.insert_subset_insert last (Finset.map_subset_map.mpr hBA)) hA
    have hF1subF0 : F1 ⊆ F0 := by
      intro B hB
      rw [hmemF1] at hB
      rw [hmemF0]
      exact hFdec (insert last (liftLower B)) (liftLower B) (Finset.subset_insert _ _) hB
    have hlift_shift : ∀ (i j : Fin (m + 1)) (A : Finset (Fin (m + 1))),
        liftLower (insert i (A.erase j)) = insert i.castSucc ((liftLower A).erase j.castSucc) := by
      intro i j A
      ext x
      simp only [mem_liftLower, mem_insert, mem_erase]
      constructor
      · rintro ⟨k, rfl | ⟨hkj, hkA⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hkj (Fin.castSucc_inj.mp h), ⟨k, hkA, rfl⟩⟩
      · rintro (rfl | ⟨hxj, ⟨k, hkA, rfl⟩⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨k, Or.inr ⟨fun h => hxj (congrArg Fin.castSucc h), hkA⟩, rfl⟩
    have hF0sh : IsShifted F0 := by
      intro i j hij A hA hj hi
      rw [hmemF0] at hA ⊢
      rw [hlift_shift]
      exact hFsh i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) (liftLower A) hA
        (mem_liftLower.mpr ⟨j, hj, rfl⟩)
        (by rw [mem_liftLower]; rintro ⟨k, hk, hki⟩; exact hi (Fin.castSucc_inj.mp hki ▸ hk))
    have hF1sh : IsShifted F1 := by
      intro i j hij A hA hj hi
      rw [hmemF1] at hA ⊢
      have hcomm : insert last (liftLower (insert i (A.erase j))) =
          insert i.castSucc ((insert last (liftLower A)).erase j.castSucc) := by
        rw [hlift_shift]
        ext x
        have hjlast : j.castSucc ≠ last := Fin.castSucc_ne_last j
        simp only [mem_insert, mem_erase]
        by_cases hxl : x = last
        · subst hxl; simp [hjlast.symm]
        · simp [hxl]
      rw [hcomm]
      exact hFsh i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (insert last (liftLower A)) hA
        (mem_insert_of_mem (mem_liftLower.mpr ⟨j, hj, rfl⟩))
        (by
          simp only [mem_insert, mem_liftLower, not_or]
          exact ⟨Fin.castSucc_ne_last i, fun ⟨k, hk, hki⟩ => hi (Fin.castSucc_inj.mp hki ▸ hk)⟩)
    -- Cardinality splits for `G` and `star F 0`
    have hproj_inj0 : ∀ H : Finset (Finset (Fin (m + 2))),
        ((H.filter fun A => last ∉ A).image projLower).card = (H.filter fun A => last ∉ A).card := by
      intro H
      refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
      have h1 := (mem_filter.mp hA).2
      have h2 := (mem_filter.mp hB).2
      rw [← liftLower_projLower_of_notMem h1, ← liftLower_projLower_of_notMem h2, heq]
    have hproj_inj1 : ∀ H : Finset (Finset (Fin (m + 2))),
        ((H.filter fun A => last ∈ A).image projLower).card = (H.filter fun A => last ∈ A).card := by
      intro H
      refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
      have h1 := (mem_filter.mp hA).2
      have h2 := (mem_filter.mp hB).2
      rw [← insert_last_liftLower_projLower_of_mem h1,
        ← insert_last_liftLower_projLower_of_mem h2, heq]
    have hG_split : G.card = G0.card + G1.card := by
      dsimp only [G0, G1]
      rw [hproj_inj0 G, hproj_inj1 G]
      have hunion : (G.filter fun A => last ∉ A) ∪ (G.filter fun A => last ∈ A) = G := by
        ext A; simp only [mem_union, mem_filter]; tauto
      have hdisj : Disjoint (G.filter fun A => last ∉ A) (G.filter fun A => last ∈ A) := by
        rw [Finset.disjoint_left]
        intro A h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hstar_split : (star F (0 : Fin (m + 2))).card =
        (star F0 (0 : Fin (m + 1))).card + (star F1 (0 : Fin (m + 1))).card := by
      have h0eq : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      have h0ne : (0 : Fin (m + 2)) ≠ last := Fin.castSucc_ne_last (0 : Fin (m + 1))
      have hS0 : star F0 (0 : Fin (m + 1)) = ((star F 0).filter fun A => last ∉ A).image projLower := by
        ext B
        simp only [star, mem_filter, mem_image, hmemF0]
        constructor
        · rintro ⟨hBF, h0B⟩
          refine ⟨liftLower B, ⟨⟨hBF, mem_liftLower.mpr ⟨0, h0B, h0eq⟩⟩,
            last_notMem_liftLower B⟩, projLower_liftLower B⟩
        · rintro ⟨A, ⟨⟨hAF, h0A⟩, hnl⟩, rfl⟩
          exact ⟨by rwa [liftLower_projLower_of_notMem hnl], mem_projLower.mpr (by simpa [h0eq] using h0A)⟩
      have hS1 : star F1 (0 : Fin (m + 1)) = ((star F 0).filter fun A => last ∈ A).image projLower := by
        ext B
        simp only [star, mem_filter, mem_image, hmemF1]
        constructor
        · rintro ⟨hBF, h0B⟩
          refine ⟨insert last (liftLower B),
            ⟨⟨hBF, mem_insert_of_mem (mem_liftLower.mpr ⟨0, h0B, h0eq⟩)⟩, mem_insert_self _ _⟩, ?_⟩
          ext k
          simp [mem_projLower, mem_liftLower, last, Fin.castSucc_ne_last]
        · rintro ⟨A, ⟨⟨hAF, h0A⟩, hl⟩, rfl⟩
          exact ⟨by rwa [insert_last_liftLower_projLower_of_mem hl],
            mem_projLower.mpr (by simpa [h0eq] using h0A)⟩
      rw [hS0, hS1, hproj_inj0 (star F 0), hproj_inj1 (star F 0)]
      have hunion : ((star F 0).filter fun A => last ∉ A) ∪
          ((star F 0).filter fun A => last ∈ A) = star F 0 := by
        ext A; simp only [mem_union, mem_filter]; tauto
      have hdisj : Disjoint ((star F 0).filter fun A => last ∉ A)
          ((star F 0).filter fun A => last ∈ A) := by
        rw [Finset.disjoint_left]
        intro A h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    -- Key Shifted-`G` Disjointness Lemma: disjoint pairs in `G1` must be exact complements!
    have hG1_disj_compl : ∀ A ∈ G1, ∀ B ∈ G1, A ∩ B = ∅ → B = Aᶜ := by
      intro A hA B hB hAB
      rw [hmemG1] at hA hB
      ext k
      simp only [mem_compl]
      constructor
      · intro hkB hkA
        have : k ∈ A ∩ B := mem_inter.mpr ⟨hkA, hkB⟩
        rw [hAB] at this; exact Finset.notMem_empty k this
      · intro hkA
        by_contra hkB
        -- Then `k.castSucc ∉ insert last (liftLower A)` and `k.castSucc < last`, so shifting `A ∪ {last}` gives `A ∪ {k} ∈ G`!
        have hlt : k.castSucc < last := Fin.castSucc_lt_last k
        have hnot_k : k.castSucc ∉ insert last (liftLower A) := by
          simp only [mem_insert, mem_liftLower, not_or]
          exact ⟨Fin.castSucc_ne_last k, fun ⟨x, hx, hxk⟩ => hkA (Fin.castSucc_inj.mp hxk ▸ hx)⟩
        have hshifted : insert k.castSucc ((insert last (liftLower A)).erase last) ∈ G :=
          hGsh k.castSucc last hlt (insert last (liftLower A)) hA (mem_insert_self _ _) hnot_k
        have herase : (insert last (liftLower A)).erase last = liftLower A :=
          Finset.erase_insert (last_notMem_liftLower A)
        rw [herase] at hshifted
        -- Now `(insert k.castSucc (liftLower A)) ∩ (insert last (liftLower B)) = ∅`, contradiction!
        apply hGint _ hshifted _ hB
        ext x
        simp only [mem_inter, mem_insert, mem_liftLower, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | ⟨a, haA, rfl⟩) (hxl | ⟨b, hbB, hxb⟩)
        · exact Fin.castSucc_ne_last k hxl
        · exact hkB (Fin.castSucc_inj.mp hxb ▸ hbB)
        · exact Fin.castSucc_ne_last a hxl
        · have hab : a = b := Fin.castSucc_inj.mp hxb.symm
          subst hab
          have : a ∈ A ∩ B := mem_inter.mpr ⟨haA, hbB⟩
          rw [hAB] at this; exact Finset.notMem_empty a this
    -- Complement-pair partition of `G1`
    let G1comp : Finset (Finset (Fin (m + 1))) := G1.filter fun A => Aᶜ ∈ G1
    let G1int : Finset (Finset (Fin (m + 1))) := G1.filter fun A => Aᶜ ∉ G1
    let C0 : Finset (Finset (Fin (m + 1))) := G1comp.filter fun A => (0 : Fin (m + 1)) ∈ A
    let C1 : Finset (Finset (Fin (m + 1))) := G1comp.filter fun A => (0 : Fin (m + 1)) ∉ A
    have hC0_eq_C1 : C0.card = C1.card := by
      have himg : C0.image (fun A => Aᶜ) = C1 := by
        ext B
        simp only [mem_image, C0, C1, G1comp, mem_filter]
        constructor
        · rintro ⟨A, ⟨⟨hA, hAc⟩, h0A⟩, rfl⟩
          exact ⟨⟨hAc, by simpa using hA⟩, by simpa using h0A⟩
        · rintro ⟨⟨hB, hBc⟩, h0B⟩
          exact ⟨Bᶜ, ⟨⟨hBc, by simpa using hB⟩, by simpa using h0B⟩, compl_compl B⟩
      rw [← himg]
      exact (Finset.card_image_of_injective C0 compl_injective).symm
    have hG1comp_card : G1comp.card = 2 * C0.card := by
      have h := Finset.card_filter_add_card_filter_not (s := G1comp)
        (p := fun A => (0 : Fin (m + 1)) ∈ A)
      change C0.card + C1.card = G1comp.card at h
      omega
    have hG1_split : G1.card = G1int.card + G1comp.card := by
      have h := Finset.card_filter_add_card_filter_not (s := G1) (p := fun A => Aᶜ ∈ G1)
      change G1comp.card + G1int.card = G1.card at h
      omega
    -- `G0` is disjoint from `C0` (because `A ∈ C0 → Aᶜ ∪ {last} ∈ G`, disjoint from `liftLower A`!)
    have hdisj_G0_C0 : Disjoint G0 C0 := by
      rw [Finset.disjoint_left]
      intro A hAG0 hAC0
      have hAcG1 : Aᶜ ∈ G1 := (mem_filter.mp (mem_filter.mp hAC0).1).2
      rw [hmemG0] at hAG0
      rw [hmemG1] at hAcG1
      apply hGint _ hAG0 _ hAcG1
      ext x
      simp only [mem_inter, mem_insert, mem_liftLower, mem_compl, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨a, haA, rfl⟩ (hxl | ⟨b, hbAc, hxb⟩)
      · exact Fin.castSucc_ne_last a hxl
      · exact hbAc (Fin.castSucc_inj.mp hxb ▸ haA)
    -- `G1int` is disjoint from `C0`
    have hdisj_G1int_C0 : Disjoint G1int C0 := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp (mem_filter.mp h2).1).2
    -- Construct the two intersecting subfamilies `H0 ⊆ F0` and `H1 ⊆ F1`
    let H0 := G0 ∪ C0
    let H1 := G1int ∪ C0
    have hH0_sub : H0 ⊆ F0 := by
      refine Finset.union_subset (fun B hB => ?_) (fun B hB => ?_)
      · rw [hmemF0]; exact hGF (hmemG0 B |>.mp hB)
      · apply hF1subF0
        rw [hmemF1]
        exact hGF (hmemG1 B |>.mp (mem_filter.mp (mem_filter.mp hB).1).1)
    have hH1_sub : H1 ⊆ F1 := by
      refine Finset.union_subset (fun B hB => ?_) (fun B hB => ?_)
      · rw [hmemF1]; exact hGF (hmemG1 B |>.mp (mem_filter.mp hB).1)
      · rw [hmemF1]; exact hGF (hmemG1 B |>.mp (mem_filter.mp (mem_filter.mp hB).1).1)
    have hH0_int : Intersecting H0 := by
      intro A hA B hB
      rcases mem_union.mp hA with hAG0 | hAC0 <;> rcases mem_union.mp hB with hBG0 | hBC0
      · rw [hmemG0] at hAG0 hBG0
        intro hAB
        apply hGint _ hAG0 _ hBG0
        ext x
        simp only [mem_inter, mem_liftLower, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        have : a ∈ A ∩ B := mem_inter.mpr ⟨ha, Fin.castSucc_inj.mp hba ▸ hb⟩
        rw [hAB] at this; exact Finset.notMem_empty a this
      · rw [hmemG0] at hAG0
        have hBG1 : insert last (liftLower B) ∈ G :=
          (hmemG1 B).mp (mem_filter.mp (mem_filter.mp hBC0).1).1
        intro hAB
        apply hGint _ hAG0 _ hBG1
        ext x
        simp only [mem_inter, mem_insert, mem_liftLower, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨a, ha, rfl⟩ (hxl | ⟨b, hb, hba⟩)
        · exact Fin.castSucc_ne_last a hxl
        · have : a ∈ A ∩ B := mem_inter.mpr ⟨ha, Fin.castSucc_inj.mp hba ▸ hb⟩
          rw [hAB] at this; exact Finset.notMem_empty a this
      · rw [hmemG0] at hBG0
        have hAG1 : insert last (liftLower A) ∈ G :=
          (hmemG1 A).mp (mem_filter.mp (mem_filter.mp hAC0).1).1
        intro hAB
        apply hGint _ hAG1 _ hBG0
        ext x
        simp only [mem_inter, mem_insert, mem_liftLower, Finset.notMem_empty, iff_false, not_and]
        rintro (hxl | ⟨a, ha, rfl⟩) ⟨b, hb, hba⟩
        · exact Fin.castSucc_ne_last b (hba.trans hxl)
        · have : a ∈ A ∩ B := mem_inter.mpr ⟨ha, Fin.castSucc_inj.mp hba ▸ hb⟩
          rw [hAB] at this; exact Finset.notMem_empty a this
      · intro hAB
        have h0A : (0 : Fin (m + 1)) ∈ A := (mem_filter.mp hAC0).2
        have h0B : (0 : Fin (m + 1)) ∈ B := (mem_filter.mp hBC0).2
        have : (0 : Fin (m + 1)) ∈ A ∩ B := mem_inter.mpr ⟨h0A, h0B⟩
        rw [hAB] at this; exact Finset.notMem_empty 0 this
    have hH1_int : Intersecting H1 := by
      intro A hA B hB
      rcases mem_union.mp hA with hAi | hAC0 <;> rcases mem_union.mp hB with hBi | hBC0
      · intro hAB
        have hAG1 : A ∈ G1 := (mem_filter.mp hAi).1
        have hBG1 : B ∈ G1 := (mem_filter.mp hBi).1
        have hBeq := hG1_disj_compl A hAG1 B hBG1 hAB
        exact (mem_filter.mp hAi).2 (hBeq ▸ hBG1)
      · intro hAB
        have hAG1 : A ∈ G1 := (mem_filter.mp hAi).1
        have hBG1 : B ∈ G1 := (mem_filter.mp (mem_filter.mp hBC0).1).1
        have hBeq := hG1_disj_compl A hAG1 B hBG1 hAB
        exact (mem_filter.mp hAi).2 (hBeq ▸ hBG1)
      · intro hAB
        have hAG1 : A ∈ G1 := (mem_filter.mp (mem_filter.mp hAC0).1).1
        have hBG1 : B ∈ G1 := (mem_filter.mp hBi).1
        have hAeq := hG1_disj_compl B hBG1 A hAG1 (by rwa [Finset.inter_comm])
        exact (mem_filter.mp hBi).2 (hAeq ▸ hAG1)
      · intro hAB
        have h0A : (0 : Fin (m + 1)) ∈ A := (mem_filter.mp hAC0).2
        have h0B : (0 : Fin (m + 1)) ∈ B := (mem_filter.mp hBC0).2
        have : (0 : Fin (m + 1)) ∈ A ∩ B := mem_inter.mpr ⟨h0A, h0B⟩
        rw [hAB] at this; exact Finset.notMem_empty 0 this
    -- Compress `H0` and `H1` inside shifted `F0, F1` and apply the induction hypothesis!
    obtain ⟨H0', hH0'F, hH0'int, hH0'sh, hH0'card⟩ :=
      exists_shifted_intersecting_of_subset hF0sh H0 hH0_sub hH0_int
    obtain ⟨H1', hH1'F, hH1'int, hH1'sh, hH1'card⟩ :=
      exists_shifted_intersecting_of_subset hF1sh H1 hH1_sub hH1_int
    have hle0 := ih F0 H0' hF0dec hF0sh hH0'F hH0'int hH0'sh
    have hle1 := ih F1 H1' hF1dec hF1sh hH1'F hH1'int hH1'sh
    have hH0_card : H0.card = G0.card + C0.card := Finset.card_union_of_disjoint hdisj_G0_C0
    have hH1_card : H1.card = G1int.card + C0.card := Finset.card_union_of_disjoint hdisj_G1int_C0
    omega

/-- **Full Unconditional Chvátal (1974) Theorem (`INVIS-BRIDGE-PPR-36`):**
For EVERY `n ≥ 1`, EVERY decreasing left-compressed (`IsShifted`) family `F` on `Fin n`, and EVERY
intersecting subfamily `G ⊆ F`, the star at `0` maximizes cardinality:
`G.card ≤ (star F ⟨0, hn⟩).card`. -/
theorem chvatal_1974_shifted_decreasing {n : ℕ} (hn : 0 < n)
    (F : Finset (Finset (Fin n))) (hFdec : Decreasing F) (hFsh : IsShifted F) :
    ∀ G : Finset (Finset (Fin n)), G ⊆ F → Intersecting G →
      G.card ≤ (star F ⟨0, hn⟩).card := by
  cases n with
  | zero => omega
  | succ m =>
    intro G hGF hGint
    obtain ⟨G', hG'F, hG'int, hG'sh, hG'card⟩ :=
      exists_shifted_intersecting_of_subset hFsh G hGF hGint
    rw [← hG'card]
    exact chvatal_1974_shifted_both m F G' hFdec hFsh hG'F hG'int hG'sh

/-! ## Section 4: Kernel Axiom Audit -/

#print axioms star_isIntersecting
#print axioms chvatal_principal_ideal
#print axioms chvatal_powerset_exact
#print axioms shiftFamily_card
#print axioms shiftFamily_subset_of_isShifted
#print axioms shiftFamily_isIntersecting
#print axioms exists_shifted_intersecting_of_subset
#print axioms chvatal_1974_shifted_both
#print axioms chvatal_1974_shifted_decreasing

end Wave18.Ppr36_ChvatalDownClosedIntersectingCore
