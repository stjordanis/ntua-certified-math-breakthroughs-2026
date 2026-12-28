import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Theory, Woodall Two-Replication Theorem, Near-Uniform Characterization, and `λ = 1` Resolution for the Ryser--Woodall Design Conjecture

This module develops a machine-checked structural and infinite-family theory for the open
Ryser--Woodall design conjecture formalized in
`FormalConjectures/Arxiv/1907.12482/RyserDesign.lean`
(`Arxiv.«1907.12482».every_ryser_design_type_one`), originating in:
* N. G. de Bruijn and P. Erdős, *On a combinatioral problem*, Indag. Math. **10** (1948), 421--423.
* H. J. Ryser, *An extension of a theorem of de Bruijn and Erdős on combinatorial designs*,
  J. Algebra **10** (1968), 246--261.
* D. R. Woodall, *Square `λ`-linked designs*, Proc. London Math. Soc. (3) **20** (1970), 669--687.
* W. G. Bridges, *Some results on `λ`-designs*, J. Combin. Theory **8** (1970), 350--360.
* E. S. Kramer, *On `λ`-designs*, Ph.D. dissertation, Univ. of Michigan (1969) / J. Combin. Theory
  Ser. A **16** (1974), 57--75.
* T. D. Parulekar and S. S. Sane, *Some results on the Ryser design conjecture*,
  J. Combin. Designs **28** (2020), 349--357 (`arXiv:1907.12482`).

A *Ryser design* (or *`λ`-design*) on `v` points is a family `D` of `v` subsets of `Fin v`, all of
cardinality strictly greater than `λ > 0`, with nonconstant block sizes and every pair of distinct
blocks intersecting in `λ` points. The Ryser--Woodall conjecture asserts that every Ryser design is
of *Type-1*, meaning that complementing all other blocks with respect to one distinguished base
block `A ∈ D` produces a symmetric `(v, k, λ')`-design.

## Epistemic Classification (Tier 2 Structural & Infinite-Family Theory; General Conjecture Open)

The general Ryser--Woodall conjecture `every_ryser_design_type_one` for arbitrary `(v, λ)` remains
strictly open. Using pure kernel deductions in Lean `4.33.1`, we establish `18` public theorems:

1. **Verbatim Definitional Alignment (`everyRyserDesignTypeOne_statement_align`):**
   Exact `rfl` alignment with the upstream open conjecture statement on `main`.
2. **Symmetric-Difference Involutivity & Complete Complementation Dichotomy
   (`complementAt_involutive`, `isSymmetricDesign_three_le_v`,
   `isSymmetricDesign_complementAt_of_two_mul`, `isRyserDesign_complementAt_of_ne_two_mul`,
   `isRyserDesign_complementAt_iff`):**
   Proves involutivity `complementAt (complementAt D A) A = D` for any nonempty-block family, and
   establishes the exact converse of the Ryser--Woodall conjecture: complementing any symmetric
   `(v, k, λ)`-design at `A ∈ S` yields another symmetric `(v, 2λ, λ)`-design when `k = 2λ`
   (Hadamard parameter line), and yields a Type-1 Ryser design of index `k - λ` if and only if
   `k ≠ 2λ`.
3. **Sharp Order Threshold & Block-Size Criterion for Type-1 Designs (`ryser_block_card_lt_v`,
   `ryser_four_le_v`, `not_exists_ryser_design_le_three`,
   `isTypeOne_iff_exists_off_block_card_two_mul`):**
   Proves `|B| < v` for every block, proves the sharp threshold `4 ≤ v` (`¬ IsRyserDesign` for
   `v ≤ 3`), and characterizes Type-1 Ryser designs of index `λ` by the existence of `A ∈ D` such
   that every other block has size `2λ`.
4. **Sherman--Morrison Incidence Invertibility & The Ryser--Woodall Two-Replication Theorem
   (`ryser_incidence_injective`, `ryser_woodall_point_identities`,
   `ryser_woodall_distinct_points_identity`, `ryser_woodall_two_replications`,
   `ryser_cross_class_harmonic_sum_eq_one`):**
   Constructs the explicit Sherman--Morrison inverse of `Mᵀ M` over `ℚ`, deduces `M K Mᵀ = I_v` via
   `mul_eq_one_comm`, proves nonsingularity of the `v × v` incidence operator, derives Woodall's
   affine-harmonic and quadratic point equations, and proves the celebrated Ryser (1968) -- Woodall
   (1970) theorem: every Ryser design on `v` points has exactly two distinct point replication
   numbers `2 ≤ r₁ < r₂ < v` satisfying `r₁ + r₂ = v + 1`, with unit cross-class harmonic sum.
5. **Bridges--Kramer Near-Uniform Theorem, De Bruijn--Erdős `λ = 1` Resolution, and Infinite
   Near-Pencil Family (`every_ryser_design_type_one_of_near_uniform`,
   `every_ryser_design_type_one_of_lam_one`, `exists_ryser_design_lam_one`):**
   Proves that any Ryser design of arbitrary index `λ` whose blocks outside one base block `A ∈ D`
   have any common cardinality `k'` automatically satisfies `k' = 2λ` and is of Type-1; resolves
   `every_ryser_design_type_one` completely for `λ = 1`; and constructs the infinite near-pencil
   family realizing `λ = 1` for every `v ≥ 4`.
-/

namespace Arxiv.«1907.12482».Track11

open scoped symmDiff

section VerbatimDefinitions

/-- A symmetric `(v, k, lam)` design, specified by its blocks on `v` points.
Verbatim from `FormalConjectures/Arxiv/1907.12482/RyserDesign.lean`. -/
def IsSymmetricDesign {v : ℕ} (k lam : ℕ) (D : Finset (Finset (Fin v))) : Prop :=
  0 < lam ∧ lam < k ∧ D.card = v ∧
    (∀ B ∈ D, B.card = k) ∧
    ∀ B ∈ D, ∀ C ∈ D, B ≠ C → (B ∩ C).card = lam

/-- A Ryser design has constant block intersections and nonconstant block sizes.
Verbatim from `FormalConjectures/Arxiv/1907.12482/RyserDesign.lean`. -/
def IsRyserDesign {v : ℕ} (lam : ℕ) (D : Finset (Finset (Fin v))) : Prop :=
  0 < lam ∧ D.card = v ∧ (∀ B ∈ D, lam < B.card) ∧
    (∀ B ∈ D, ∀ C ∈ D, B ≠ C → (B ∩ C).card = lam) ∧
    ∃ B ∈ D, ∃ C ∈ D, B.card ≠ C.card

/-- Retain `A` and replace each other block `B` by `A ∆ B`.
Verbatim from `FormalConjectures/Arxiv/1907.12482/RyserDesign.lean`. -/
def complementAt {v : ℕ} (D : Finset (Finset (Fin v))) (A : Finset (Fin v)) :
    Finset (Finset (Fin v)) :=
  D.image fun B => if B = A then A else A ∆ B

/-- Complementing at a suitable block produces a symmetric design.
Verbatim from `FormalConjectures/Arxiv/1907.12482/RyserDesign.lean`. -/
def IsTypeOne {v : ℕ} (D : Finset (Finset (Fin v))) : Prop :=
  ∃ A ∈ D, ∃ k lam : ℕ, IsSymmetricDesign k lam (complementAt D A)

/-- Proposition encoding the upstream open conjecture
`Arxiv.«1907.12482».every_ryser_design_type_one`. -/
def EveryRyserDesignTypeOneConjecture : Prop :=
  ∀ (v lam : ℕ) (D : Finset (Finset (Fin v))), IsRyserDesign lam D → IsTypeOne D

/-- Kernel `rfl` definitional alignment with `Arxiv.«1907.12482».every_ryser_design_type_one`. -/
theorem everyRyserDesignTypeOne_statement_align :
    EveryRyserDesignTypeOneConjecture =
      (∀ (v lam : ℕ) (D : Finset (Finset (Fin v))), IsRyserDesign lam D → IsTypeOne D) := rfl

end VerbatimDefinitions

/-! ### Part 1: Set-Algebraic Identities & Universal Involutivity of `complementAt` -/

section SetAlgebraAndComplement

private lemma card_inter_add_sdiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t).card + (s \ t).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
  congr 1
  ext x
  by_cases h : x ∈ t <;> simp [h]

private lemma card_symmDiff_add {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h1 := card_inter_add_sdiff s t
  have h2 := card_inter_add_sdiff t s
  rw [Finset.inter_comm t s] at h2
  have hd : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  rw [show s ∆ t = (s \ t) ∪ (t \ s) by ext x; simp [Finset.mem_symmDiff],
    Finset.card_union_of_disjoint hd]
  omega

private lemma card_symmDiff_inter_symmDiff {α : Type*} [DecidableEq α] (A B C : Finset α) :
    ((A ∆ B) ∩ (A ∆ C)).card + (A ∩ B).card + (A ∩ C).card = A.card + (B ∩ C).card := by
  let U := A ∪ B ∪ C
  have h1 : ∀ n : ℕ, n • (1 : ℕ) = n := fun _ => by simp
  have hs : ∀ s : Finset α, s ⊆ U → s.card = ∑ x ∈ U, if x ∈ s then (1 : ℕ) else 0 := fun s h => by
    rw [← Finset.sum_filter, Finset.sum_const, h1]
    apply congrArg Finset.card
    ext x
    exact ⟨fun hx => Finset.mem_filter.mpr ⟨h hx, hx⟩, fun hx => (Finset.mem_filter.mp hx).2⟩
  rw [hs _ fun x hx => (Finset.mem_symmDiff.mp (Finset.mem_inter.mp hx).1).elim
        (fun h => Finset.mem_union_left C (Finset.mem_union_left B h.1))
        (fun h => Finset.mem_union_left C (Finset.mem_union_right A h.1)),
      hs _ fun x hx => Finset.mem_union_left C (Finset.mem_union_left B (Finset.mem_inter.mp hx).1),
      hs _ fun x hx => Finset.mem_union_left C (Finset.mem_union_left B (Finset.mem_inter.mp hx).1),
      hs _ fun x hx => Finset.mem_union_left C (Finset.mem_union_left B hx),
      hs _ fun x hx => Finset.mem_union_right (A ∪ B) (Finset.mem_inter.mp hx).2]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;>
      simp [Finset.mem_symmDiff, ha, hb, hc]

private lemma symmDiff_cancel_left {α : Type*} [DecidableEq α] (A B : Finset α) :
    A ∆ (A ∆ B) = B := by
  ext x
  simp only [Finset.mem_symmDiff]
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

private lemma symmDiff_eq_self_iff {α : Type*} [DecidableEq α] (A B : Finset α) :
    A ∆ B = A ↔ B = ∅ := by
  constructor
  · intro h
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have h' := Finset.ext_iff.mp h x
    by_cases ha : x ∈ A <;> simp [Finset.mem_symmDiff, ha, hx] at h'
  · rintro rfl
    simp

private lemma inter_symmDiff_right {α : Type*} [DecidableEq α] (A B : Finset α) :
    A ∩ (A ∆ B) = A \ B := by
  ext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [Finset.mem_symmDiff, ha, hb]

private def compStep {v : ℕ} (A B : Finset (Fin v)) : Finset (Fin v) :=
  if B = A then A else A ∆ B

private lemma compStep_involutive {v : ℕ} {A B : Finset (Fin v)} (hB : B ≠ ∅) :
    compStep A (compStep A B) = B := by
  unfold compStep
  by_cases hBA : B = A
  · simp [hBA]
  · rw [if_neg hBA]
    have hne : A ∆ B ≠ A := fun h => hB ((symmDiff_eq_self_iff A B).mp h)
    rw [if_neg hne]
    exact symmDiff_cancel_left A B

private lemma compStep_injOn {v : ℕ} {D : Finset (Finset (Fin v))} (hemp : ∅ ∉ D)
    (A : Finset (Fin v)) : Set.InjOn (compStep A) D := by
  intro B hB C hC hEq
  have hB0 : B ≠ ∅ := fun h => hemp (h ▸ hB)
  have hC0 : C ≠ ∅ := fun h => hemp (h ▸ hC)
  have := congrArg (compStep A) hEq
  rwa [compStep_involutive hB0, compStep_involutive hC0] at this

/-- Universal involutivity of `complementAt` on any block family not containing `∅`. -/
theorem complementAt_involutive {v : ℕ} {D : Finset (Finset (Fin v))} (hemp : ∅ ∉ D)
    (A : Finset (Fin v)) : complementAt (complementAt D A) A = D := by
  ext X
  simp only [complementAt, Finset.mem_image]
  constructor
  · rintro ⟨Y, ⟨B, hB, rfl⟩, rfl⟩
    have hB0 : B ≠ ∅ := fun h => hemp (h ▸ hB)
    have hinv : compStep A (compStep A B) = B := compStep_involutive hB0
    change compStep A (compStep A B) ∈ D
    rw [hinv]
    exact hB
  · intro hX
    have hX0 : X ≠ ∅ := fun h => hemp (h ▸ hX)
    refine ⟨compStep A X, ⟨X, hX, rfl⟩, ?_⟩
    exact compStep_involutive hX0

end SetAlgebraAndComplement

/-! ### Part 2: Converse of Ryser--Woodall & Symmetric-Design Complementation Dichotomy -/

section ConverseAndDichotomy

/-- Every nonempty symmetric `(v, k, lam)`-design satisfies `3 ≤ v` and `k < v`. -/
theorem isSymmetricDesign_three_le_v {v k lam : ℕ} {S : Finset (Finset (Fin v))}
    (hS : IsSymmetricDesign k lam S) (hne : S.Nonempty) : 3 ≤ v ∧ k < v := by
  obtain ⟨hlam, hlk, hcard, hk, hinter⟩ := hS
  obtain ⟨A, hA⟩ := hne
  have hkle : k ≤ v := by
    rw [← hk A hA]
    simpa using Finset.card_le_univ A
  have hv2 : 2 ≤ v := by omega
  have hexists : ∃ B ∈ S, B ≠ A := by
    by_contra hno
    have hsub : S ⊆ {A} := fun B hB =>
      Finset.mem_singleton.mpr (by_contra fun hBA => hno ⟨B, hB, hBA⟩)
    have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨B, hB, hBA⟩ := hexists
  have hklt : k < v := by
    refine lt_of_le_of_ne hkle fun heq => ?_
    have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by rw [hk A hA]; simpa using heq)
    have hBu : B = Finset.univ := Finset.eq_univ_of_card B (by rw [hk B hB]; simpa using heq)
    exact hBA (hBu.trans hAu.symm)
  exact ⟨by omega, hklt⟩

/-- Along the Hadamard line `k = 2 * lam`, complementing a symmetric `(v, 2*lam, lam)`-design at
any block `A ∈ S` yields another symmetric `(v, 2*lam, lam)`-design rather than a Ryser design. -/
theorem isSymmetricDesign_complementAt_of_two_mul {v lam : ℕ} {S : Finset (Finset (Fin v))}
    (hS : IsSymmetricDesign (2 * lam) lam S) {A : Finset (Fin v)} (hA : A ∈ S) :
    IsSymmetricDesign (2 * lam) lam (complementAt S A) := by
  obtain ⟨hlam, hlk, hcard, hk, hinter⟩ := hS
  have hemp : ∅ ∉ S := fun h0 => by have := hk ∅ h0; simp at this; omega
  refine ⟨hlam, hlk, ?_, ?_, ?_⟩
  · change (S.image (compStep A)).card = v
    rw [Finset.card_image_of_injOn (compStep_injOn hemp A), hcard]
  · intro X hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
    by_cases hBA : B = A
    · rw [if_pos hBA, hk A hA]
    · rw [if_neg hBA]
      have hs := card_symmDiff_add A B
      rw [hk A hA, hk B hB, hinter A hA B hB (Ne.symm hBA)] at hs
      omega
  · intro X hX Y hY hXY
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hY
    have hBC : B ≠ C := fun h => hXY (h ▸ rfl)
    by_cases hBA : B = A <;> by_cases hCA : C = A
    · exact (hBC (hBA.trans hCA.symm)).elim
    · rw [if_pos hBA, if_neg hCA, inter_symmDiff_right]
      have h1 := card_inter_add_sdiff A C
      rw [hk A hA, hinter A hA C hC (Ne.symm hCA)] at h1
      omega
    · rw [if_neg hBA, if_pos hCA, Finset.inter_comm, inter_symmDiff_right]
      have h1 := card_inter_add_sdiff A B
      rw [hk A hA, hinter A hA B hB (Ne.symm hBA)] at h1
      omega
    · rw [if_neg hBA, if_neg hCA]
      have hs := card_symmDiff_inter_symmDiff A B C
      rw [hinter A hA B hB (Ne.symm hBA), hinter A hA C hC (Ne.symm hCA),
        hinter B hB C hC hBC, hk A hA] at hs
      omega

/-- **Converse of the Ryser--Woodall Conjecture:** for any symmetric `(v, k, lam)`-design `S` with
`k ≠ 2 * lam` and any block `A ∈ S`, `complementAt S A` is a Type-1 Ryser design of index
`k - lam`. -/
theorem isRyserDesign_complementAt_of_ne_two_mul {v k lam : ℕ} {S : Finset (Finset (Fin v))}
    (hS : IsSymmetricDesign k lam S) {A : Finset (Fin v)} (hA : A ∈ S) (hne : k ≠ 2 * lam) :
    IsRyserDesign (k - lam) (complementAt S A) ∧ IsTypeOne (complementAt S A) := by
  have ⟨hv3, _⟩ := isSymmetricDesign_three_le_v hS ⟨A, hA⟩
  obtain ⟨hlam, hlk, hcard, hk, hinter⟩ := hS
  have hemp : ∅ ∉ S := fun h0 => by have := hk ∅ h0; simp at this; omega
  have hB_ex : ∃ B ∈ S, B ≠ A := by
    by_contra hno
    have hsub : S ⊆ {A} := fun B hB =>
      Finset.mem_singleton.mpr (by_contra fun hBA => hno ⟨B, hB, hBA⟩)
    have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨B₀, hB₀, hB₀A⟩ := hB_ex
  have hA_mem : A ∈ complementAt S A :=
    Finset.mem_image.mpr ⟨A, hA, by simp⟩
  have hB₀_mem : A ∆ B₀ ∈ complementAt S A :=
    Finset.mem_image.mpr ⟨B₀, hB₀, by simp [hB₀A]⟩
  have hB₀_card : (A ∆ B₀).card = 2 * (k - lam) := by
    have hs := card_symmDiff_add A B₀
    rw [hk A hA, hk B₀ hB₀, hinter A hA B₀ hB₀ (Ne.symm hB₀A)] at hs
    omega
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (S.image (compStep A)).card = v
    rw [Finset.card_image_of_injOn (compStep_injOn hemp A), hcard]
  · intro X hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
    by_cases hBA : B = A
    · rw [if_pos hBA, hk A hA]; omega
    · rw [if_neg hBA]
      have hs := card_symmDiff_add A B
      rw [hk A hA, hk B hB, hinter A hA B hB (Ne.symm hBA)] at hs
      omega
  · intro X hX Y hY hXY
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hY
    have hBC : B ≠ C := fun h => hXY (h ▸ rfl)
    by_cases hBA : B = A <;> by_cases hCA : C = A
    · exact (hBC (hBA.trans hCA.symm)).elim
    · rw [if_pos hBA, if_neg hCA, inter_symmDiff_right]
      have h1 := card_inter_add_sdiff A C
      rw [hk A hA, hinter A hA C hC (Ne.symm hCA)] at h1
      omega
    · rw [if_neg hBA, if_pos hCA, Finset.inter_comm, inter_symmDiff_right]
      have h1 := card_inter_add_sdiff A B
      rw [hk A hA, hinter A hA B hB (Ne.symm hBA)] at h1
      omega
    · rw [if_neg hBA, if_neg hCA]
      have hs := card_symmDiff_inter_symmDiff A B C
      rw [hinter A hA B hB (Ne.symm hBA), hinter A hA C hC (Ne.symm hCA),
        hinter B hB C hC hBC, hk A hA] at hs
      omega
  · refine ⟨A, hA_mem, A ∆ B₀, hB₀_mem, ?_⟩
    rw [hk A hA, hB₀_card]
    omega
  · refine ⟨A, hA_mem, k, lam, ?_⟩
    rw [complementAt_involutive hemp A]
    exact ⟨hlam, hlk, hcard, hk, hinter⟩

/-- Exact necessary and sufficient condition for `complementAt S A` of a symmetric `(v, k, lam)`
design to be a Ryser design: `(∃ lam', IsRyserDesign lam' (complementAt S A)) ↔ k ≠ 2 * lam`. -/
theorem isRyserDesign_complementAt_iff {v k lam : ℕ} {S : Finset (Finset (Fin v))}
    (hS : IsSymmetricDesign k lam S) {A : Finset (Fin v)} (hA : A ∈ S) :
    (∃ lam' : ℕ, IsRyserDesign lam' (complementAt S A)) ↔ k ≠ 2 * lam := by
  constructor
  · rintro ⟨lam', hR⟩ hEq
    subst hEq
    have hSym := isSymmetricDesign_complementAt_of_two_mul hS hA
    obtain ⟨_, _, _, _, B, hB, C, hC, hne⟩ := hR
    exact hne ((hSym.2.2.2.1 B hB).trans (hSym.2.2.2.1 C hC).symm)
  · intro hne
    exact ⟨k - lam, (isRyserDesign_complementAt_of_ne_two_mul hS hA hne).1⟩

end ConverseAndDichotomy

/-! ### Part 3: Sharp Order Threshold (`4 ≤ v`) & Type-1 Off-Block Size Characterization -/

section OrderThresholdAndTypeOneCriterion

/-- Every block of a Ryser design on `v` points has cardinality strictly less than `v`. -/
theorem ryser_block_card_lt_v {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) : ∀ B ∈ D, B.card < v := by
  obtain ⟨_, _, hgt, hinter, B0, hB0, C0, hC0, hne0⟩ := h
  have hB0C0 : B0 ≠ C0 := fun he => hne0 (he ▸ rfl)
  intro B hB
  refine lt_of_le_of_ne (by simpa using Finset.card_le_univ B) fun he => ?_
  have ⟨C, hC, hCB⟩ : ∃ C ∈ D, C ≠ B := by
    by_cases h1 : B0 = B
    · exact ⟨C0, hC0, fun h2 => hB0C0 (h1.trans h2.symm)⟩
    · exact ⟨B0, hB0, h1⟩
  have hi := hinter C hC B hB hCB
  rw [Finset.eq_univ_of_card B (by simpa using he), Finset.inter_univ] at hi
  have := hgt C hC
  omega

/-- Every Ryser design satisfies the sharp point-count lower bound `4 ≤ v`. -/
theorem ryser_four_le_v {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) : 4 ≤ v := by
  have hlt := ryser_block_card_lt_v h
  obtain ⟨hlam, _, hgt, _, B, hB, C, hC, hne⟩ := h
  have := hgt B hB
  have := hgt C hC
  have := hlt B hB
  have := hlt C hC
  omega

/-- No Ryser design exists on `v ≤ 3` points for any index `lam`. -/
theorem not_exists_ryser_design_le_three {v : ℕ} (hv : v ≤ 3) (lam : ℕ)
    (D : Finset (Finset (Fin v))) : ¬ IsRyserDesign lam D := by
  intro h
  have := ryser_four_le_v h
  omega

/-- Exact block-size characterization of Type-1 Ryser designs: a Ryser design `D` of index `lam` is
of Type-1 if and only if there exists a block `A ∈ D` such that every other block `B ∈ D \ {A}` has
cardinality `2 * lam`. -/
theorem isTypeOne_iff_exists_off_block_card_two_mul {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) :
    IsTypeOne D ↔ ∃ A ∈ D, ∀ B ∈ D, B ≠ A → B.card = 2 * lam := by
  obtain ⟨hlam, hcard, hgt, hinter, _⟩ := h
  have hemp : ∅ ∉ D := fun h0 => by have := hgt ∅ h0; simp at this
  constructor
  · rintro ⟨A, hA, k₀, lam₀, _, _, _, hk₀, hinter₀⟩
    refine ⟨A, hA, fun B hB hBA => ?_⟩
    have hA_mem : A ∈ complementAt D A := Finset.mem_image.mpr ⟨A, hA, by simp⟩
    have hB_mem : A ∆ B ∈ complementAt D A := Finset.mem_image.mpr ⟨B, hB, by simp [hBA]⟩
    have hA_card : A.card = k₀ := hk₀ A hA_mem
    have hAB_card : (A ∆ B).card = k₀ := hk₀ (A ∆ B) hB_mem
    have hs := card_symmDiff_add A B
    rw [hAB_card, hA_card, hinter A hA B hB (Ne.symm hBA)] at hs
    omega
  · rintro ⟨A, hA, hoff⟩
    have hA_gt : lam < A.card := hgt A hA
    refine ⟨A, hA, A.card, A.card - lam, by omega, by omega, ?_, ?_, ?_⟩
    · change (D.image (compStep A)).card = v
      rw [Finset.card_image_of_injOn (compStep_injOn hemp A), hcard]
    · intro X hX
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
      by_cases hBA : B = A
      · rw [if_pos hBA]
      · rw [if_neg hBA]
        have hs := card_symmDiff_add A B
        rw [hoff B hB hBA, hinter A hA B hB (Ne.symm hBA)] at hs
        omega
    · intro X hX Y hY hXY
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hY
      have hBC : B ≠ C := fun he => hXY (he ▸ rfl)
      by_cases hBA : B = A <;> by_cases hCA : C = A
      · exact (hBC (hBA.trans hCA.symm)).elim
      · rw [if_pos hBA, if_neg hCA, inter_symmDiff_right]
        have h1 := card_inter_add_sdiff A C
        rw [hinter A hA C hC (Ne.symm hCA)] at h1
        omega
      · rw [if_neg hBA, if_pos hCA, Finset.inter_comm, inter_symmDiff_right]
        have h1 := card_inter_add_sdiff A B
        rw [hinter A hA B hB (Ne.symm hBA)] at h1
        omega
      · rw [if_neg hBA, if_neg hCA]
        have hs := card_symmDiff_inter_symmDiff A B C
        rw [hinter A hA B hB (Ne.symm hBA), hinter A hA C hC (Ne.symm hCA),
          hinter B hB C hC hBC] at hs
        omega

end OrderThresholdAndTypeOneCriterion

/-! ### Part 4: Sherman--Morrison Incidence Invertibility & The Ryser--Woodall Theorem -/

section WoodallShermanMorrison

/-- Replication number (degree) of a point `p` in a block family `D`. -/
def pointDeg {v : ℕ} (D : Finset (Finset (Fin v))) (p : Fin v) : ℕ :=
  (D.filter (p ∈ ·)).card

/-- Block excess `|B| - lam` over `ℚ`. -/
def blockGap {v : ℕ} (lam : ℕ) (B : Finset (Fin v)) : ℚ :=
  (B.card : ℚ) - (lam : ℚ)

/-- Woodall's global harmonic invariant `ρ = 1 + lam * ∑_{B ∈ D} (|B| - lam)⁻¹`. -/
def woodallRho {v : ℕ} (lam : ℕ) (D : Finset (Finset (Fin v))) : ℚ :=
  1 + (lam : ℚ) * ∑ B ∈ D, (blockGap lam B)⁻¹

/-- Woodall's point harmonic weight `s(p) = ∑_{B ∈ D, p ∈ B} (|B| - lam)⁻¹`. -/
def harmonicWeight {v : ℕ} (lam : ℕ) (D : Finset (Finset (Fin v))) (p : Fin v) : ℚ :=
  ∑ B ∈ D, if p ∈ B then (blockGap lam B)⁻¹ else 0

private lemma blockGap_pos {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) {B : Finset (Fin v)} (hB : B ∈ D) :
    0 < blockGap lam B := by
  unfold blockGap
  have : (lam : ℚ) < (B.card : ℚ) := Nat.cast_lt.mpr (h.2.2.1 B hB)
  linarith

private lemma woodallRho_gt_one {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) : 1 < woodallRho lam D := by
  have hv4 := ryser_four_le_v h
  have hne : D.Nonempty := Finset.card_pos.mp (by rw [h.2.1]; omega)
  have hsum_pos : 0 < ∑ B ∈ D, (blockGap lam B)⁻¹ :=
    Finset.sum_pos (fun B hB => inv_pos.mpr (blockGap_pos h hB)) hne
  have hlam_pos : (0 : ℚ) < (lam : ℚ) := Nat.cast_pos.mpr h.1
  unfold woodallRho
  nlinarith

/-- **Fisher--Ryser Incidence Injectivity:** the `v × v` block-point incidence operator of any
Ryser design has trivial kernel over `ℚ`. -/
theorem ryser_incidence_injective {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) (x : Finset (Fin v) → ℚ)
    (hx : ∀ p : Fin v, ∑ B ∈ D, (if p ∈ B then x B else 0) = 0) :
    ∀ B ∈ D, x B = 0 := by
  have ⟨_, _, _, hinter, _⟩ := h
  have hquad_zero : ∑ p : Fin v, (∑ B ∈ D, if p ∈ B then x B else 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [hx p]; ring
  have hexpand :
      ∑ p : Fin v, (∑ B ∈ D, if p ∈ B then x B else 0) ^ 2 =
        ∑ B ∈ D, blockGap lam B * (x B) ^ 2 + (lam : ℚ) * (∑ B ∈ D, x B) ^ 2 := by
    have h1 : ∀ p : Fin v,
        (∑ B ∈ D, if p ∈ B then x B else 0) ^ 2 =
          ∑ B ∈ D, ∑ C ∈ D, (if p ∈ B ∧ p ∈ C then x B * x C else 0) := fun p => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases hpB : p ∈ B <;> by_cases hpC : p ∈ C <;> simp [hpB, hpC]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 :
        ∑ B ∈ D, ∑ p : Fin v, ∑ C ∈ D, (if p ∈ B ∧ p ∈ C then x B * x C else 0) =
          ∑ B ∈ D, ∑ C ∈ D, ((B ∩ C).card : ℚ) * (x B * x C) := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hcard_inter :
          ∑ p : Fin v, (if p ∈ B ∧ p ∈ C then (1 : ℚ) else 0) = ((B ∩ C).card : ℚ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext p
        simp
      calc ∑ p : Fin v, (if p ∈ B ∧ p ∈ C then x B * x C else 0)
        _ = (∑ p : Fin v, if p ∈ B ∧ p ∈ C then (1 : ℚ) else 0) * (x B * x C) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
        _ = ((B ∩ C).card : ℚ) * (x B * x C) := by rw [hcard_inter]
    rw [h2]
    have h3 : ∀ B ∈ D, ∀ C ∈ D,
        ((B ∩ C).card : ℚ) * (x B * x C) =
          (if B = C then blockGap lam B * (x B) ^ 2 else 0) + (lam : ℚ) * (x B * x C) := by
      intro B hB C hC
      by_cases hBC : B = C
      · subst hBC
        simp only [Finset.inter_self, ↓reduceIte, blockGap]
        ring
      · rw [if_neg hBC, hinter B hB C hC hBC]
        ring
    calc ∑ B ∈ D, ∑ C ∈ D, ((B ∩ C).card : ℚ) * (x B * x C)
      _ = ∑ B ∈ D, ∑ C ∈ D,
            ((if B = C then blockGap lam B * (x B) ^ 2 else 0) + (lam : ℚ) * (x B * x C)) :=
          Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun C hC => h3 B hB C hC
      _ = ∑ B ∈ D, (∑ C ∈ D, if B = C then blockGap lam B * (x B) ^ 2 else 0) +
            ∑ B ∈ D, ∑ C ∈ D, (lam : ℚ) * (x B * x C) := by
          simp_rw [Finset.sum_add_distrib]
      _ = ∑ B ∈ D, blockGap lam B * (x B) ^ 2 + (lam : ℚ) * (∑ B ∈ D, x B) ^ 2 := by
          congr 1
          · refine Finset.sum_congr rfl fun B hB => ?_
            simp [hB]
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand] at hquad_zero
  have hterm1_nonneg : ∀ B ∈ D, 0 ≤ blockGap lam B * (x B) ^ 2 := fun B hB =>
    mul_nonneg (blockGap_pos h hB).le (sq_nonneg _)
  have hsum1_nonneg : 0 ≤ ∑ B ∈ D, blockGap lam B * (x B) ^ 2 :=
    Finset.sum_nonneg hterm1_nonneg
  have hterm2_nonneg : 0 ≤ (lam : ℚ) * (∑ B ∈ D, x B) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg lam) (sq_nonneg _)
  have hsum1_zero : ∑ B ∈ D, blockGap lam B * (x B) ^ 2 = 0 := by linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm1_nonneg).mp hsum1_zero
  intro B hB
  have hB0 := hall_zero B hB
  have hpos := blockGap_pos h hB
  have hsq0 : (x B) ^ 2 = 0 := (mul_eq_zero.mp hB0).resolve_left hpos.ne'
  exact sq_eq_zero_iff.mp hsq0

/-- Master Sherman--Morrison dual-Gram identity `(M K Mᵀ)_{p, q} = δ_{p, q}` on points of a Ryser
design, derived via explicit matrix inversion of `Mᵀ M` and `mul_eq_one_comm`. -/
private lemma ryser_dual_gram_entry {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) (p q : Fin v) :
    (∑ B ∈ D, if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0) -
      ((lam : ℚ) / woodallRho lam D) * harmonicWeight lam D p * harmonicWeight lam D q =
      if p = q then 1 else 0 := by
  have ⟨_, hcard, _, hinter, _⟩ := h
  have hrho_pos : 0 < woodallRho lam D := lt_trans zero_lt_one (woodallRho_gt_one h)
  have hrho_ne : woodallRho lam D ≠ 0 := hrho_pos.ne'
  have hcard_coe : Fintype.card {B // B ∈ D} = v := by
    rw [Fintype.card_coe, hcard]
  let e : Fin v ≃ {B // B ∈ D} := (Fintype.equivFinOfCardEq hcard_coe).symm
  let d : Fin v → ℚ := fun i => blockGap lam (e i).1
  have hd_ne : ∀ i : Fin v, d i ≠ 0 := fun i => (blockGap_pos h (e i).2).ne'
  let M : Matrix (Fin v) (Fin v) ℚ := fun x i => if x ∈ (e i).1 then 1 else 0
  let K : Matrix (Fin v) (Fin v) ℚ := fun i j =>
    (if i = j then (d i)⁻¹ else 0) - ((lam : ℚ) / woodallRho lam D) * (d i)⁻¹ * (d j)⁻¹
  have hsum_dinv : ∑ k : Fin v, (d k)⁻¹ = ∑ B ∈ D, (blockGap lam B)⁻¹ := by
    rw [← Finset.sum_coe_sort D (fun B => (blockGap lam B)⁻¹)]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hMtM : ∀ i j : Fin v,
      (M.transpose * M) i j = (if i = j then d i else 0) + (lam : ℚ) := by
    intro i j
    rw [Matrix.mul_apply]
    change ∑ x : Fin v, (if x ∈ (e i).1 then (1 : ℚ) else 0) * (if x ∈ (e j).1 then 1 else 0) =
      (if i = j then d i else 0) + (lam : ℚ)
    have hcnt :
        ∑ x : Fin v, (if x ∈ (e i).1 then (1 : ℚ) else 0) * (if x ∈ (e j).1 then 1 else 0) =
          (((e i).1 ∩ (e j).1).card : ℚ) := by
      have hmul : ∀ x : Fin v,
          (if x ∈ (e i).1 then (1 : ℚ) else 0) * (if x ∈ (e j).1 then 1 else 0) =
            if x ∈ (e i).1 ∧ x ∈ (e j).1 then 1 else 0 := fun x => by
        by_cases h1 : x ∈ (e i).1 <;> by_cases h2 : x ∈ (e j).1 <;> simp [h1, h2]
      simp_rw [hmul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext x
      simp
    rw [hcnt]
    by_cases hij : i = j
    · subst hij
      simp only [Finset.inter_self, ↓reduceIte, d, blockGap]
      ring
    · have hneB : (e i).1 ≠ (e j).1 := fun hEq => hij (e.injective (Subtype.ext hEq))
      rw [if_neg hij, hinter (e i).1 (e i).2 (e j).1 (e j).2 hneB, zero_add]
  have hRightInv : (M.transpose * M) * K = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hMtM, K]
    have hsplit : ∀ k : Fin v,
        ((if i = k then d i else 0) + (lam : ℚ)) *
          ((if k = j then (d k)⁻¹ else 0) -
            ((lam : ℚ) / woodallRho lam D) * (d k)⁻¹ * (d j)⁻¹) =
        (if i = k then d i * (if k = j then (d k)⁻¹ else 0) else 0) -
          (if i = k then ((lam : ℚ) / woodallRho lam D) * (d i * (d k)⁻¹) * (d j)⁻¹ else 0) +
          (if k = j then (lam : ℚ) * (d k)⁻¹ else 0) -
          ((lam : ℚ) ^ 2 / woodallRho lam D * (d j)⁻¹) * (d k)⁻¹ := fun k => by
      by_cases hik : i = k
      · subst hik
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          ring
        · simp only [↓reduceIte, if_neg hij]
          ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte, if_neg hik]
          ring
        · simp only [if_neg hik, if_neg hkj]
          ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_inv_cancel₀ (hd_ne i), hsum_dinv]
    have hrho_def : (lam : ℚ) * ∑ B ∈ D, (blockGap lam B)⁻¹ = woodallRho lam D - 1 := by
      unfold woodallRho; ring
    have hrew_sq :
        (lam : ℚ) ^ 2 / woodallRho lam D * (d j)⁻¹ * ∑ B ∈ D, (blockGap lam B)⁻¹ =
          (lam : ℚ) / woodallRho lam D * (d j)⁻¹ * ((lam : ℚ) * ∑ B ∈ D, (blockGap lam B)⁻¹) := by
      ring
    rw [hrew_sq, hrho_def]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [mul_inv_cancel₀ (hd_ne i)]
      field_simp [hrho_ne]
      ring
    · rw [if_neg hij, if_neg hij, mul_zero]
      field_simp [hrho_ne]
      ring
  have hMt_MK : M.transpose * (M * K) = 1 := by rwa [← Matrix.mul_assoc]
  have hMK_Mt : (M * K) * M.transpose = 1 := mul_eq_one_comm.mp hMt_MK
  have hentry := congrArg (fun X : Matrix (Fin v) (Fin v) ℚ => X p q) hMK_Mt
  simp only [Matrix.one_apply] at hentry
  rw [← hentry]
  have hunfold :
      (M * K * M.transpose) p q =
        ∑ j : Fin v, (∑ i : Fin v, (if p ∈ (e i).1 then (1 : ℚ) else 0) *
          ((if i = j then (d i)⁻¹ else 0) -
            ((lam : ℚ) / woodallRho lam D) * (d i)⁻¹ * (d j)⁻¹)) *
          (if q ∈ (e j).1 then 1 else 0) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hunfold]
  symm
  have hs_eq : ∀ x : Fin v,
      ∑ i : Fin v, (if x ∈ (e i).1 then (1 : ℚ) else 0) * (d i)⁻¹ = harmonicWeight lam D x := by
    intro x
    unfold harmonicWeight
    rw [← Finset.sum_coe_sort D (fun B => if x ∈ B then (blockGap lam B)⁻¹ else 0)]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    by_cases hx : x ∈ (e i).1 <;> simp [hx, d]
  have hdiag_eq :
      ∑ i : Fin v, (if p ∈ (e i).1 then (1 : ℚ) else 0) * (if q ∈ (e i).1 then 1 else 0) * (d i)⁻¹ =
        ∑ B ∈ D, if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0 := by
    rw [← Finset.sum_coe_sort D (fun B => if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0)]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    by_cases hp : p ∈ (e i).1 <;> by_cases hq : q ∈ (e i).1 <;> simp [hp, hq, d]
  rw [← hdiag_eq, ← hs_eq p, ← hs_eq q]
  calc
    ∑ j : Fin v, (∑ i : Fin v, (if p ∈ (e i).1 then (1 : ℚ) else 0) *
        ((if i = j then (d i)⁻¹ else 0) -
          (lam : ℚ) / woodallRho lam D * (d i)⁻¹ * (d j)⁻¹)) *
        (if q ∈ (e j).1 then 1 else 0)
    _ = ∑ j : Fin v,
          ((if p ∈ (e j).1 then (1 : ℚ) else 0) * (d j)⁻¹ *
              (if q ∈ (e j).1 then 1 else 0) -
            (lam : ℚ) / woodallRho lam D *
              (∑ i : Fin v, (if p ∈ (e i).1 then (1 : ℚ) else 0) * (d i)⁻¹) *
              ((if q ∈ (e j).1 then (1 : ℚ) else 0) * (d j)⁻¹)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hinner :
            ∑ i : Fin v, (if p ∈ (e i).1 then (1 : ℚ) else 0) *
                ((if i = j then (d i)⁻¹ else 0) -
                  (lam : ℚ) / woodallRho lam D * (d i)⁻¹ * (d j)⁻¹) =
              (if p ∈ (e j).1 then (1 : ℚ) else 0) * (d j)⁻¹ -
                (lam : ℚ) / woodallRho lam D *
                  (∑ i : Fin v, (if p ∈ (e i).1 then (1 : ℚ) else 0) * (d i)⁻¹) * (d j)⁻¹ := by
          have hterm : ∀ i : Fin v,
              (if p ∈ (e i).1 then (1 : ℚ) else 0) *
                  ((if i = j then (d i)⁻¹ else 0) -
                    (lam : ℚ) / woodallRho lam D * (d i)⁻¹ * (d j)⁻¹) =
                (if i = j then (if p ∈ (e i).1 then (1 : ℚ) else 0) * (d i)⁻¹ else 0) -
                  ((lam : ℚ) / woodallRho lam D * (d j)⁻¹) *
                    ((if p ∈ (e i).1 then (1 : ℚ) else 0) * (d i)⁻¹) := fun i => by
            by_cases hij : i = j
            · subst hij
              by_cases hp : p ∈ (e i).1
              · rw [if_pos rfl, if_pos rfl, if_pos hp]; ring
              · rw [if_pos rfl, if_pos rfl, if_neg hp]; ring
            · by_cases hp : p ∈ (e i).1
              · rw [if_neg hij, if_neg hij, if_pos hp]; ring
              · rw [if_neg hij, if_neg hij, if_neg hp]; ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [hinner]
        ring
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring

/-- **Woodall's Fundamental Point Identities (1970):** in any Ryser design `D` of index `lam` on
`v` points, every point `p : Fin v` satisfies the affine degree-harmonic law
`lam * (v - 1) * s(p) = ρ * (r(p) - 1)` and the fixed quadratic equation
`lam * s(p)^2 - ρ * s(p) + ρ = 0`. -/
theorem ryser_woodall_point_identities {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) (p : Fin v) :
    (lam : ℚ) * ((v : ℚ) - 1) * harmonicWeight lam D p =
        woodallRho lam D * ((pointDeg D p : ℚ) - 1) ∧
      (lam : ℚ) * (harmonicWeight lam D p) ^ 2 -
        woodallRho lam D * harmonicWeight lam D p + woodallRho lam D = 0 := by
  have hrho_pos : 0 < woodallRho lam D := lt_trans zero_lt_one (woodallRho_gt_one h)
  have hrho_ne : woodallRho lam D ≠ 0 := hrho_pos.ne'
  have hdiag := ryser_dual_gram_entry h p p
  simp only [and_self, ↓reduceIte] at hdiag
  have hquad :
      (lam : ℚ) * (harmonicWeight lam D p) ^ 2 -
        woodallRho lam D * harmonicWeight lam D p + woodallRho lam D = 0 := by
    have h1 : woodallRho lam D * (harmonicWeight lam D p -
        ((lam : ℚ) / woodallRho lam D) * harmonicWeight lam D p * harmonicWeight lam D p) =
        woodallRho lam D * 1 := congrArg (woodallRho lam D * ·) hdiag
    have h2 : woodallRho lam D * (harmonicWeight lam D p -
        ((lam : ℚ) / woodallRho lam D) * harmonicWeight lam D p * harmonicWeight lam D p) =
        woodallRho lam D * harmonicWeight lam D p - (lam : ℚ) * (harmonicWeight lam D p) ^ 2 := by
      field_simp [hrho_ne]
    linarith
  refine ⟨?_, hquad⟩
  -- Sum `ryser_dual_gram_entry h p q` over all `q : Fin v`!
  have hsum_q :
      ∑ q : Fin v,
        ((∑ B ∈ D, if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0) -
          ((lam : ℚ) / woodallRho lam D) * harmonicWeight lam D p * harmonicWeight lam D q) =
        (1 : ℚ) := by
    simp_rw [ryser_dual_gram_entry h p]
    simp
  have hsum_first :
      ∑ q : Fin v, ∑ B ∈ D, (if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0) =
        (pointDeg D p : ℚ) + (lam : ℚ) * harmonicWeight lam D p := by
    rw [Finset.sum_comm]
    have hB_sum : ∀ B ∈ D,
        ∑ q : Fin v, (if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0) =
          if p ∈ B then 1 + (lam : ℚ) * (blockGap lam B)⁻¹ else 0 := by
      intro B hB
      by_cases hp : p ∈ B
      · simp only [hp, true_and, ↓reduceIte]
        have hq_card :
            ∑ q : Fin v, (if q ∈ B then (blockGap lam B)⁻¹ else 0) =
              (B.card : ℚ) * (blockGap lam B)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hflt : (Finset.univ.filter (· ∈ B)) = B := by ext q; simp
          rw [hflt]
        rw [hq_card]
        have hd_ne : blockGap lam B ≠ 0 := (blockGap_pos h hB).ne'
        have hB_eq : (B.card : ℚ) = blockGap lam B + (lam : ℚ) := by unfold blockGap; ring
        rw [hB_eq, add_mul, mul_inv_cancel₀ hd_ne]
      · simp [hp]
    rw [Finset.sum_congr rfl fun B hB => hB_sum B hB]
    have hsplit_B : ∀ B : Finset (Fin v),
        (if p ∈ B then (1 : ℚ) + (lam : ℚ) * (blockGap lam B)⁻¹ else 0) =
          (if p ∈ B then (1 : ℚ) else 0) + (lam : ℚ) * (if p ∈ B then (blockGap lam B)⁻¹ else 0) := by
      intro B
      by_cases hp : p ∈ B
      · rw [if_pos hp, if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp, if_neg hp]; ring
    simp_rw [hsplit_B, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hsum_s :
      ∑ q : Fin v, harmonicWeight lam D q =
        (v : ℚ) + (lam : ℚ) * ∑ B ∈ D, (blockGap lam B)⁻¹ := by
    unfold harmonicWeight
    rw [Finset.sum_comm]
    have hB_all : ∀ B ∈ D,
        ∑ q : Fin v, (if q ∈ B then (blockGap lam B)⁻¹ else 0) =
          1 + (lam : ℚ) * (blockGap lam B)⁻¹ := by
      intro B hB
      have hq_card :
          ∑ q : Fin v, (if q ∈ B then (blockGap lam B)⁻¹ else 0) =
            (B.card : ℚ) * (blockGap lam B)⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hflt : (Finset.univ.filter (· ∈ B)) = B := by ext q; simp
        rw [hflt]
      rw [hq_card]
      have hd_ne : blockGap lam B ≠ 0 := (blockGap_pos h hB).ne'
      have hB_eq : (B.card : ℚ) = blockGap lam B + (lam : ℚ) := by unfold blockGap; ring
      rw [hB_eq, add_mul, mul_inv_cancel₀ hd_ne]
    rw [Finset.sum_congr rfl fun B hB => hB_all B hB, Finset.sum_add_distrib,
      Finset.sum_const, h.2.1, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, hsum_first, ← Finset.mul_sum, hsum_s] at hsum_q
  have hrho_sum : (lam : ℚ) * ∑ B ∈ D, (blockGap lam B)⁻¹ = woodallRho lam D - 1 := by
    unfold woodallRho; ring
  rw [hrho_sum] at hsum_q
  have hmul_rho := congrArg (woodallRho lam D * ·) hsum_q
  field_simp [hrho_ne] at hmul_rho
  linarith

/-- Off-diagonal Woodall harmonic identity for any two distinct points `p ≠ q` in a Ryser design. -/
theorem ryser_woodall_distinct_points_identity {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) {p q : Fin v} (hpq : p ≠ q) :
    woodallRho lam D * (∑ B ∈ D, if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0) =
      (lam : ℚ) * harmonicWeight lam D p * harmonicWeight lam D q := by
  have hrho_ne : woodallRho lam D ≠ 0 := (lt_trans zero_lt_one (woodallRho_gt_one h)).ne'
  have hoff := ryser_dual_gram_entry h p q
  rw [if_neg hpq] at hoff
  have hEq :
      (∑ B ∈ D, if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0) =
        ((lam : ℚ) / woodallRho lam D) * harmonicWeight lam D p * harmonicWeight lam D q :=
    sub_eq_zero.mp hoff
  rw [hEq]
  field_simp [hrho_ne]

/-- **The Ryser (1968) -- Woodall (1970) Two-Replication-Number Theorem:** in every Ryser design `D`
on `v` points, there exist two distinct point replication numbers `2 ≤ r₁ < r₂ < v` satisfying
`r₁ + r₂ = v + 1` such that every point has degree `r₁` or `r₂`, with both point classes nonempty. -/
theorem ryser_woodall_two_replications {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) :
    ∃ r₁ r₂ : ℕ, 2 ≤ r₁ ∧ r₁ < r₂ ∧ r₂ < v ∧ r₁ + r₂ = v + 1 ∧
      (∀ p : Fin v, pointDeg D p = r₁ ∨ pointDeg D p = r₂) ∧
      (∃ p : Fin v, pointDeg D p = r₁) ∧ (∃ q : Fin v, pointDeg D q = r₂) := by
  have hv4 := ryser_four_le_v h
  have hrho_gt1 := woodallRho_gt_one h
  have hrho_pos : 0 < woodallRho lam D := lt_trans zero_lt_one hrho_gt1
  have hlam_pos : (0 : ℚ) < (lam : ℚ) := Nat.cast_pos.mpr h.1
  have hv1_pos : (0 : ℚ) < (v : ℚ) - 1 := by
    have : (4 : ℚ) ≤ (v : ℚ) := Nat.cast_le.mpr hv4
    linarith
  -- Every point has replication number `≥ 2`.
  have hdeg_ge_two : ∀ p : Fin v, 2 ≤ pointDeg D p := by
    intro p
    obtain ⟨haff, hquad⟩ := ryser_woodall_point_identities h p
    have hs_nonneg : 0 ≤ harmonicWeight lam D p :=
      Finset.sum_nonneg fun B hB => by
        by_cases hp : p ∈ B
        · rw [if_pos hp]; exact inv_nonneg.mpr (blockGap_pos h hB).le
        · rw [if_neg hp]
    by_contra hlt2
    have hcase : pointDeg D p = 0 ∨ pointDeg D p = 1 := by omega
    rcases hcase with h0 | h1
    · rw [h0] at haff
      simp only [Nat.cast_zero, zero_sub, mul_neg, mul_one] at haff
      have hlhs_nonneg : 0 ≤ (lam : ℚ) * ((v : ℚ) - 1) * harmonicWeight lam D p :=
        mul_nonneg (mul_nonneg hlam_pos.le hv1_pos.le) hs_nonneg
      linarith
    · rw [h1] at haff
      simp only [Nat.cast_one, sub_self, mul_zero] at haff
      have hcoef_pos : 0 < (lam : ℚ) * ((v : ℚ) - 1) := mul_pos hlam_pos hv1_pos
      have hs0 : harmonicWeight lam D p = 0 := (mul_eq_zero.mp haff).resolve_left hcoef_pos.ne'
      rw [hs0] at hquad
      linarith
  -- Point degrees cannot all be equal, otherwise `ryser_incidence_injective` forces uniform blocks.
  let p₀ : Fin v := ⟨0, by omega⟩
  have hexists_ne : ∃ q : Fin v, pointDeg D q ≠ pointDeg D p₀ := by
    by_contra hno
    have hall_eq : ∀ q : Fin v, pointDeg D q = pointDeg D p₀ :=
      fun q => by_contra fun hne => hno ⟨q, hne⟩
    have hs_eq : ∀ q : Fin v, harmonicWeight lam D q = harmonicWeight lam D p₀ := by
      intro q
      have hq := (ryser_woodall_point_identities h q).1
      have hp0 := (ryser_woodall_point_identities h p₀).1
      rw [hall_eq q] at hq
      have hcoef_ne : (lam : ℚ) * ((v : ℚ) - 1) ≠ 0 := (mul_pos hlam_pos hv1_pos).ne'
      exact mul_left_cancel₀ hcoef_ne (hq.trans hp0.symm)
    let r₀ := pointDeg D p₀
    let s₀ := harmonicWeight lam D p₀
    let x : Finset (Fin v) → ℚ := fun B => (r₀ : ℚ) * (blockGap lam B)⁻¹ - s₀
    have hx_ker : ∀ p : Fin v, ∑ B ∈ D, (if p ∈ B then x B else 0) = 0 := by
      intro p
      have hsplit : ∀ B ∈ D,
          (if p ∈ B then x B else 0) =
            (r₀ : ℚ) * (if p ∈ B then (blockGap lam B)⁻¹ else 0) -
              s₀ * (if p ∈ B then (1 : ℚ) else 0) := fun B _ => by
        by_cases hp : p ∈ B <;> simp [hp, x]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hdeg_p : ∑ B ∈ D, (if p ∈ B then (1 : ℚ) else 0) = (pointDeg D p : ℚ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      change (r₀ : ℚ) * harmonicWeight lam D p - s₀ * ∑ B ∈ D, (if p ∈ B then (1 : ℚ) else 0) = 0
      rw [hs_eq p, hdeg_p, hall_eq p]
      dsimp only [r₀, s₀]
      ring
    have hx_zero := ryser_incidence_injective h x hx_ker
    obtain ⟨B₁, hB₁, B₂, hB₂, hne12⟩ := h.2.2.2.2
    have h1 : (r₀ : ℚ) * (blockGap lam B₁)⁻¹ = s₀ := sub_eq_zero.mp (hx_zero B₁ hB₁)
    have h2 : (r₀ : ℚ) * (blockGap lam B₂)⁻¹ = s₀ := sub_eq_zero.mp (hx_zero B₂ hB₂)
    have hr₀_ne : (r₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg_ge_two p₀; omega)
    have hd_eq : blockGap lam B₁ = blockGap lam B₂ :=
      inv_injective (mul_left_cancel₀ hr₀_ne (h1.trans h2.symm))
    unfold blockGap at hd_eq
    have hcard_eq_q : (B₁.card : ℚ) = (B₂.card : ℚ) := by linarith
    exact hne12 (Nat.cast_injective hcard_eq_q)
  obtain ⟨q₀, hq₀⟩ := hexists_ne
  obtain ⟨p₁, p₂, hlt12⟩ : ∃ p₁ p₂ : Fin v, pointDeg D p₁ < pointDeg D p₂ := by
    rcases lt_or_gt_of_ne hq₀ with hlt | hgt
    · exact ⟨q₀, p₀, hlt⟩
    · exact ⟨p₀, q₀, hgt⟩
  let r₁ := pointDeg D p₁
  let r₂ := pointDeg D p₂
  obtain ⟨haff1, hquad1⟩ := ryser_woodall_point_identities h p₁
  obtain ⟨haff2, hquad2⟩ := ryser_woodall_point_identities h p₂
  have hs_ne : harmonicWeight lam D p₁ ≠ harmonicWeight lam D p₂ := by
    intro hsEq
    rw [hsEq] at haff1
    have hEq := mul_left_cancel₀ hrho_pos.ne' (haff1.symm.trans haff2)
    have hrEq : (r₁ : ℚ) = (r₂ : ℚ) := by linarith
    have : r₁ = r₂ := Nat.cast_injective hrEq
    omega
  have hvieta_sum :
      (lam : ℚ) * (harmonicWeight lam D p₁ + harmonicWeight lam D p₂) = woodallRho lam D := by
    have hdiff :
        (harmonicWeight lam D p₁ - harmonicWeight lam D p₂) *
          ((lam : ℚ) * (harmonicWeight lam D p₁ + harmonicWeight lam D p₂) - woodallRho lam D) = 0 := by
      linarith [hquad1, hquad2]
    have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hs_ne)
    linarith
  have hr_sum_q : ((r₁ : ℚ) - 1) + ((r₂ : ℚ) - 1) = (v : ℚ) - 1 := by
    have hadd :
        woodallRho lam D * (((r₁ : ℚ) - 1) + ((r₂ : ℚ) - 1)) =
          woodallRho lam D * ((v : ℚ) - 1) := by
      calc woodallRho lam D * (((r₁ : ℚ) - 1) + ((r₂ : ℚ) - 1))
        _ = (lam : ℚ) * ((v : ℚ) - 1) *
              (harmonicWeight lam D p₁ + harmonicWeight lam D p₂) := by
            dsimp only [r₁, r₂]
            linarith [haff1, haff2]
        _ = ((v : ℚ) - 1) * ((lam : ℚ) *
              (harmonicWeight lam D p₁ + harmonicWeight lam D p₂)) := by ring
        _ = woodallRho lam D * ((v : ℚ) - 1) := by rw [hvieta_sum]; ring
    exact mul_left_cancel₀ hrho_pos.ne' hadd
  have hr_sum : r₁ + r₂ = v + 1 := by
    have hq_eq : ((r₁ + r₂ : ℕ) : ℚ) = ((v + 1 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_injective hq_eq
  have hr₁_ge2 : 2 ≤ r₁ := hdeg_ge_two p₁
  refine ⟨r₁, r₂, hr₁_ge2, hlt12, by omega, hr_sum, ?_, ⟨p₁, rfl⟩, ⟨p₂, rfl⟩⟩
  intro p
  obtain ⟨haff_p, hquad_p⟩ := ryser_woodall_point_identities h p
  by_cases hsp1 : harmonicWeight lam D p = harmonicWeight lam D p₁
  · left
    rw [hsp1] at haff_p
    have hEq := mul_left_cancel₀ hrho_pos.ne' (haff_p.symm.trans haff1)
    have hrEq : (pointDeg D p : ℚ) = (r₁ : ℚ) := by dsimp only [r₁]; linarith
    exact Nat.cast_injective hrEq
  · right
    have hdiff_p :
        (harmonicWeight lam D p - harmonicWeight lam D p₁) *
          ((lam : ℚ) * (harmonicWeight lam D p + harmonicWeight lam D p₁) - woodallRho lam D) = 0 := by
      linarith [hquad_p, hquad1]
    have hsum_p :
        (lam : ℚ) * (harmonicWeight lam D p + harmonicWeight lam D p₁) = woodallRho lam D := by
      have hfac := (mul_eq_zero.mp hdiff_p).resolve_left (sub_ne_zero.mpr hsp1)
      linarith
    have hsp2 : harmonicWeight lam D p = harmonicWeight lam D p₂ := by
      have hEq := mul_left_cancel₀ hlam_pos.ne' (hsum_p.trans hvieta_sum.symm)
      linarith
    rw [hsp2] at haff_p
    have hEq := mul_left_cancel₀ hrho_pos.ne' (haff_p.symm.trans haff2)
    have hrEq : (pointDeg D p : ℚ) = (r₂ : ℚ) := by dsimp only [r₂]; linarith
    exact Nat.cast_injective hrEq

/-- Cross-class harmonic sum identity: for any two points `p, q` in distinct replication-number
classes of a Ryser design, the harmonic sum over blocks containing both `p` and `q` equals `1`. -/
theorem ryser_cross_class_harmonic_sum_eq_one {v lam : ℕ} {D : Finset (Finset (Fin v))}
    (h : IsRyserDesign lam D) {p q : Fin v} (hdeg : pointDeg D p ≠ pointDeg D q) :
    (∑ B ∈ D, if p ∈ B ∧ q ∈ B then (blockGap lam B)⁻¹ else 0) = 1 := by
  have hpq : p ≠ q := fun he => hdeg (he ▸ rfl)
  have hrho_pos : 0 < woodallRho lam D := lt_trans zero_lt_one (woodallRho_gt_one h)
  have hlam_pos : (0 : ℚ) < (lam : ℚ) := Nat.cast_pos.mpr h.1
  have hv4 := ryser_four_le_v h
  have hv1_pos : (0 : ℚ) < (v : ℚ) - 1 := by
    have : (4 : ℚ) ≤ (v : ℚ) := Nat.cast_le.mpr hv4
    linarith
  obtain ⟨haff_p, hquad_p⟩ := ryser_woodall_point_identities h p
  obtain ⟨haff_q, hquad_q⟩ := ryser_woodall_point_identities h q
  have hs_ne : harmonicWeight lam D p ≠ harmonicWeight lam D q := by
    intro hsEq
    rw [hsEq] at haff_p
    have hEq := mul_left_cancel₀ hrho_pos.ne' (haff_p.symm.trans haff_q)
    have hrEq : (pointDeg D p : ℚ) = (pointDeg D q : ℚ) := by linarith
    exact hdeg (Nat.cast_injective hrEq)
  have hdiff :
      (harmonicWeight lam D p - harmonicWeight lam D q) *
        ((lam : ℚ) * (harmonicWeight lam D p + harmonicWeight lam D q) - woodallRho lam D) = 0 := by
    linarith [hquad_p, hquad_q]
  have hvieta_sum :
      (lam : ℚ) * (harmonicWeight lam D p + harmonicWeight lam D q) = woodallRho lam D := by
    have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hs_ne)
    linarith
  have hvieta_prod :
      (lam : ℚ) * harmonicWeight lam D p * harmonicWeight lam D q = woodallRho lam D := by
    have hsub := hquad_p
    rw [← hvieta_sum] at hsub
    linarith
  have hoff := ryser_woodall_distinct_points_identity h hpq
  rw [hvieta_prod] at hoff
  exact mul_left_cancel₀ hrho_pos.ne' (hoff.trans (mul_one _).symm)

end WoodallShermanMorrison

/-! ### Part 5: Bridges--Kramer Near-Uniform Theorem, `λ = 1` Resolution & Infinite Family -/

section NearUniformAndLambdaOne

/-- **Bridges--Kramer Near-Uniform Theorem:** if all blocks of a Ryser design `D` of arbitrary
index `lam` outside a single distinguished block `A ∈ D` have any common cardinality `k'`, then
`k' = 2 * lam` and `D` is of Type-1 (`IsTypeOne D`). -/
theorem every_ryser_design_type_one_of_near_uniform {v lam k' : ℕ}
    {D : Finset (Finset (Fin v))} (h : IsRyserDesign lam D)
    {A : Finset (Fin v)} (hA : A ∈ D) (hoff : ∀ B ∈ D, B ≠ A → B.card = k') :
    k' = 2 * lam ∧ IsTypeOne D := by
  have hv4 := ryser_four_le_v h
  have hlt_v := ryser_block_card_lt_v h
  have ⟨hlam, hcard, hgt, _, B₁, hB₁, B₂, hB₂, hne12⟩ := h
  -- `A.card ≠ k'`, otherwise every block in `D` has size `k'`.
  have hAk' : A.card ≠ k' := by
    intro hEq
    have hall : ∀ B ∈ D, B.card = k' := fun B hB => by
      by_cases hBA : B = A
      · exact hBA ▸ hEq
      · exact hoff B hB hBA
    exact hne12 ((hall B₁ hB₁).trans (hall B₂ hB₂).symm)
  -- Some `B₀ ∈ D \ {A}` exists since `D.card = v ≥ 4`, so `lam < k'`.
  have hDA_card : (D.erase A).card = v - 1 := by
    rw [Finset.card_erase_of_mem hA, hcard]
  have hB₀_ex : ∃ B₀ ∈ D, B₀ ≠ A := by
    obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (by rw [hDA_card]; omega)
    exact ⟨B₀, Finset.mem_of_mem_erase hB₀, (Finset.mem_erase.mp hB₀).1⟩
  obtain ⟨B₀, hB₀, hB₀A⟩ := hB₀_ex
  have hk'_gt : lam < k' := hoff B₀ hB₀ hB₀A ▸ hgt B₀ hB₀
  -- Both `A` and `Finset.univ \ A` are nonempty since `0 < lam < A.card < v`.
  obtain ⟨p, hpA⟩ := Finset.card_pos.mp (lt_trans hlam (hgt A hA))
  have hcompl_card : (Finset.univ \ A).card = v - A.card := by
    have h1 := card_inter_add_sdiff Finset.univ A
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
    have := hlt_v A hA
    omega
  obtain ⟨q, hq_sdiff⟩ := Finset.card_pos.mp (by rw [hcompl_card]; have := hlt_v A hA; omega)
  have hqA : q ∉ A := (Finset.mem_sdiff.mp hq_sdiff).2
  let dA : ℚ := blockGap lam A
  let d' : ℚ := (k' : ℚ) - (lam : ℚ)
  have hdA_pos : 0 < dA := blockGap_pos h hA
  have hd'_pos : 0 < d' := by
    dsimp only [d']
    have : (lam : ℚ) < (k' : ℚ) := Nat.cast_lt.mpr hk'_gt
    linarith
  have hd_ne : dA ≠ d' := by
    intro hdEq
    dsimp only [dA, d', blockGap] at hdEq
    have hEq_q : (A.card : ℚ) = (k' : ℚ) := by linarith
    exact hAk' (Nat.cast_injective hEq_q)
  have hoff_gap : ∀ B ∈ D, B ≠ A → blockGap lam B = d' := fun B hB hBA => by
    dsimp only [blockGap, d']
    rw [hoff B hB hBA]
  -- Evaluate `harmonicWeight` at `p ∈ A` and `q ∉ A`, plus `woodallRho`.
  have hsp : harmonicWeight lam D p = dA⁻¹ + ((pointDeg D p : ℚ) - 1) * d'⁻¹ := by
    unfold harmonicWeight
    rw [← Finset.add_sum_erase D _ hA, if_pos hpA]
    congr 1
    have hrew : ∀ B ∈ D.erase A,
        (if p ∈ B then (blockGap lam B)⁻¹ else 0) = (if p ∈ B then (1 : ℚ) else 0) * d'⁻¹ := by
      intro B hBe
      rw [hoff_gap B (Finset.mem_of_mem_erase hBe) (Finset.mem_erase.mp hBe).1]
      by_cases hpB : p ∈ B <;> simp [hpB]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    congr 1
    have hcnt :
        ∑ B ∈ D.erase A, (if p ∈ B then (1 : ℚ) else 0) = ((pointDeg D p : ℚ) - 1) := by
      have htot := Finset.add_sum_erase D (fun B => if p ∈ B then (1 : ℚ) else 0) hA
      have htot2 : ∑ B ∈ D, (if p ∈ B then (1 : ℚ) else 0) = (pointDeg D p : ℚ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      rw [htot2, if_pos hpA] at htot
      linarith
    exact hcnt
  have hsq : harmonicWeight lam D q = (pointDeg D q : ℚ) * d'⁻¹ := by
    unfold harmonicWeight
    rw [← Finset.add_sum_erase D _ hA, if_neg hqA, zero_add]
    have hrew : ∀ B ∈ D.erase A,
        (if q ∈ B then (blockGap lam B)⁻¹ else 0) = (if q ∈ B then (1 : ℚ) else 0) * d'⁻¹ := by
      intro B hBe
      rw [hoff_gap B (Finset.mem_of_mem_erase hBe) (Finset.mem_erase.mp hBe).1]
      by_cases hqB : q ∈ B <;> simp [hqB]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    congr 1
    have htot := Finset.add_sum_erase D (fun B => if q ∈ B then (1 : ℚ) else 0) hA
    have htot2 : ∑ B ∈ D, (if q ∈ B then (1 : ℚ) else 0) = (pointDeg D q : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [htot2, if_neg hqA, zero_add] at htot
    exact htot
  have hrho_val : woodallRho lam D = 1 + (lam : ℚ) * (dA⁻¹ + ((v : ℚ) - 1) * d'⁻¹) := by
    unfold woodallRho
    congr 1
    congr 1
    rw [← Finset.add_sum_erase D _ hA]
    congr 1
    have hrew : ∀ B ∈ D.erase A, (blockGap lam B)⁻¹ = d'⁻¹ := fun B hBe => by
      rw [hoff_gap B (Finset.mem_of_mem_erase hBe) (Finset.mem_erase.mp hBe).1]
    rw [Finset.sum_congr rfl hrew, Finset.sum_const, hDA_card, nsmul_eq_mul]
    have hv1 : ((v - 1 : ℕ) : ℚ) = (v : ℚ) - 1 := Nat.cast_sub (by omega)
    rw [hv1]
  -- `p` and `q` cannot share the same replication number, else `s(p) = s(q)` forces `dA = d'`.
  have hdeg_ne : pointDeg D p ≠ pointDeg D q := by
    intro hdegEq
    have hlam_pos : (0 : ℚ) < (lam : ℚ) := Nat.cast_pos.mpr hlam
    have hv1_pos : (0 : ℚ) < (v : ℚ) - 1 := by
      have : (4 : ℚ) ≤ (v : ℚ) := Nat.cast_le.mpr hv4
      linarith
    have haff_p := (ryser_woodall_point_identities h p).1
    have haff_q := (ryser_woodall_point_identities h q).1
    rw [hdegEq] at haff_p
    have hsEq : harmonicWeight lam D p = harmonicWeight lam D q :=
      mul_left_cancel₀ (mul_pos hlam_pos hv1_pos).ne' (haff_p.trans haff_q.symm)
    rw [hsp, hsq, hdegEq] at hsEq
    have hinvEq : dA⁻¹ = d'⁻¹ := by linarith
    exact hd_ne (inv_injective hinvEq)
  -- By Woodall's two-replication theorem, `r(p) + r(q) = v + 1` and `lam * (s(p) + s(q)) = ρ`.
  obtain ⟨r₁, r₂, _, _, _, hr_sum, hclasses, _, _⟩ := ryser_woodall_two_replications h
  have hpq_sum : pointDeg D p + pointDeg D q = v + 1 := by
    rcases hclasses p with hp1 | hp2 <;> rcases hclasses q with hq1 | hq2
    · exact (hdeg_ne (hp1.trans hq1.symm)).elim
    · rw [hp1, hq2, hr_sum]
    · rw [hp2, hq1, add_comm, hr_sum]
    · exact (hdeg_ne (hp2.trans hq2.symm)).elim
  have hpq_sum_q : ((pointDeg D p : ℚ) - 1) + (pointDeg D q : ℚ) = (v : ℚ) := by
    have hcast : ((pointDeg D p + pointDeg D q : ℕ) : ℚ) = ((v + 1 : ℕ) : ℚ) :=
      congrArg Nat.cast hpq_sum
    push_cast at hcast
    linarith
  obtain ⟨_, hquad_p⟩ := ryser_woodall_point_identities h p
  obtain ⟨_, hquad_q⟩ := ryser_woodall_point_identities h q
  have hs_ne : harmonicWeight lam D p ≠ harmonicWeight lam D q := by
    intro hsEq
    have hrho_ne : woodallRho lam D ≠ 0 := (lt_trans zero_lt_one (woodallRho_gt_one h)).ne'
    have haff_p := (ryser_woodall_point_identities h p).1
    have haff_q := (ryser_woodall_point_identities h q).1
    rw [hsEq] at haff_p
    have hEq := mul_left_cancel₀ hrho_ne (haff_p.symm.trans haff_q)
    have hrEq : (pointDeg D p : ℚ) = (pointDeg D q : ℚ) := by linarith
    exact hdeg_ne (Nat.cast_injective hrEq)
  have hdiff :
      (harmonicWeight lam D p - harmonicWeight lam D q) *
        ((lam : ℚ) * (harmonicWeight lam D p + harmonicWeight lam D q) - woodallRho lam D) = 0 := by
    linarith [hquad_p, hquad_q]
  have hvieta_sum :
      (lam : ℚ) * (harmonicWeight lam D p + harmonicWeight lam D q) = woodallRho lam D := by
    have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hs_ne)
    linarith
  rw [hsp, hsq, hrho_val] at hvieta_sum
  have hsum_simp :
      dA⁻¹ + ((pointDeg D p : ℚ) - 1) * d'⁻¹ + (pointDeg D q : ℚ) * d'⁻¹ =
        dA⁻¹ + (v : ℚ) * d'⁻¹ := by
    calc dA⁻¹ + ((pointDeg D p : ℚ) - 1) * d'⁻¹ + (pointDeg D q : ℚ) * d'⁻¹
      _ = dA⁻¹ + (((pointDeg D p : ℚ) - 1) + (pointDeg D q : ℚ)) * d'⁻¹ := by ring
      _ = dA⁻¹ + (v : ℚ) * d'⁻¹ := by rw [hpq_sum_q]
  rw [hsum_simp] at hvieta_sum
  have hlam_d' : (lam : ℚ) * d'⁻¹ = 1 := by linarith
  have hd'_eq_lam : d' = (lam : ℚ) := by
    have hmul := congrArg (· * d') hlam_d'
    rw [mul_assoc, inv_mul_cancel₀ hd'_pos.ne', mul_one, one_mul] at hmul
    exact hmul.symm
  have hk'_eq : k' = 2 * lam := by
    dsimp only [d'] at hd'_eq_lam
    have hq_eq : (k' : ℚ) = ((2 * lam : ℕ) : ℚ) := by push_cast; linarith
    exact Nat.cast_injective hq_eq
  refine ⟨hk'_eq, ?_⟩
  rw [isTypeOne_iff_exists_off_block_card_two_mul h]
  exact ⟨A, hA, fun B hB hBA => (hoff B hB hBA).trans hk'_eq⟩

/-- **De Bruijn--Erdős Resolution (`λ = 1`):** every Ryser design with intersection index `1` is of
Type-1 (`IsTypeOne D`). -/
theorem every_ryser_design_type_one_of_lam_one (v : ℕ) (D : Finset (Finset (Fin v)))
    (h : IsRyserDesign 1 D) : IsTypeOne D := by
  have hB_lt := ryser_block_card_lt_v h
  have ⟨_, hcard, hgt, hinter, B0, hB0, C0, hC0, hne0⟩ := h
  have ⟨B1, hB1, B2, hB2, hlt⟩ : ∃ B1 ∈ D, ∃ B2 ∈ D, B1.card < B2.card :=
    (lt_or_gt_of_ne hne0).elim (fun h1 => ⟨B0, hB0, C0, hC0, h1⟩) (fun h1 => ⟨C0, hC0, B0, hB0, h1⟩)
  have hB12 : B1 ≠ B2 := fun he => by subst he; exact lt_irrefl _ hlt
  have huniq : ∀ (C1 C2 : Finset (Fin v)) (p x : Fin v), C1 ∈ D → C2 ∈ D → C1 ≠ C2 →
      p ∈ C1 → p ∈ C2 → x ∈ C1 → x ∈ C2 → p ≠ x → False :=
    fun C1 C2 p x h1 h2 h12 hp1 hp2 hx1 hx2 hpx => by
      have hs := Finset.card_le_card (show ({p, x} : Finset (Fin v)) ⊆ C1 ∩ C2 from fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_inter.mpr ⟨hp1, hp2⟩
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_singleton.mp hz) ▸ hx1, (Finset.mem_singleton.mp hz) ▸ hx2⟩)
      rw [Finset.card_pair hpx, hinter C1 h1 C2 h2 h12] at hs
      omega
  let r (p : Fin v) : ℕ := (D.filter (p ∈ ·)).card
  have hr_lt : ∀ p : Fin v, r p < v := fun p =>
    lt_of_le_of_ne ((Finset.card_filter_le D _).trans hcard.le) fun he => by
      have hfeq : D.filter (p ∈ ·) = D :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard]; exact he.ge)
      have hmem : ∀ B ∈ D, p ∈ B := fun B hB => by
        have hBf : B ∈ D.filter (p ∈ ·) := by rw [hfeq]; exact hB
        exact (Finset.mem_filter.mp hBf).2
      have hd : Set.PairwiseDisjoint (D : Set (Finset (Fin v))) (fun B => B.erase p) :=
        fun B hB C hC hBC => Finset.disjoint_left.mpr fun x hx hy =>
          huniq B C p x hB hC hBC (hmem B hB) (hmem C hC)
            (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hx).1.symm
      have h1 : D.card ≤ ∑ B ∈ D, (B.erase p).card :=
        calc D.card = ∑ _B ∈ D, 1 := by simp
          _ ≤ ∑ B ∈ D, (B.erase p).card := Finset.sum_le_sum fun B hB => by
            rw [Finset.card_erase_of_mem (hmem B hB)]; have := hgt B hB; omega
      have h2 := Finset.card_le_card (show D.biUnion (fun B => B.erase p) ⊆ Finset.univ.erase p from
        fun x hx =>
          let ⟨_, _, hB⟩ := Finset.mem_biUnion.mp hx
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hB).1, Finset.mem_univ _⟩)
      rw [Finset.card_biUnion hd, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ, Fintype.card_fin] at h2
      have := hgt B1 hB1
      have := hB_lt B2 hB2
      omega
  have hr_le : ∀ (p : Fin v), ∀ B ∈ D, p ∉ B → r p ≤ B.card := fun p B hB hpB => by
    let F := D.filter (p ∈ ·)
    have hd : Set.PairwiseDisjoint (F : Set (Finset (Fin v))) (fun C => C ∩ B) :=
      fun C1 h1 C2 h2 h12 => Finset.disjoint_left.mpr fun x hx hy =>
        huniq C1 C2 p x (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h12
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
          fun he => hpB (he ▸ (Finset.mem_inter.mp hx).2)
    calc r p = ∑ _C ∈ F, 1 := by simp [r, F]
      _ = ∑ C ∈ F, (C ∩ B).card := Finset.sum_congr rfl fun C hC =>
          (hinter C (Finset.mem_filter.mp hC).1 B hB
            fun he => hpB (he ▸ (Finset.mem_filter.mp hC).2)).symm
      _ = (F.biUnion fun C => C ∩ B).card := (Finset.card_biUnion hd).symm
      _ ≤ B.card := Finset.card_le_card fun x hx =>
          let ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx; (Finset.mem_inter.mp h).2
  have hr_eq : ∀ (p : Fin v), ∀ B ∈ D, p ∉ B → r p = B.card := fun p B hB hpB => by
    let S := (Finset.univ ×ˢ D).filter fun x : Fin v × Finset (Fin v) => x.1 ∉ x.2
    let f (x : Fin v × Finset (Fin v)) : ℚ := ((v - r x.1 : ℕ) : ℚ)⁻¹
    let g (x : Fin v × Finset (Fin v)) : ℚ := ((v - x.2.card : ℕ) : ℚ)⁻¹
    have hfg : ∀ x ∈ S, f x ≤ g x := fun x hx => by
      obtain ⟨hxP, hxN⟩ := Finset.mem_filter.mp hx
      have hxB := (Finset.mem_product.mp hxP).2
      have := hr_le x.1 x.2 hxB hxN
      have := hB_lt x.2 hxB
      exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    have hrow : ∀ q : Fin v, ∑ C ∈ D, (if q ∉ C then ((v - r q : ℕ) : ℚ)⁻¹ else 0) = 1 := fun q => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hu := Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1 :
        Disjoint (D.filter (q ∈ ·)) (D.filter (q ∉ ·)))
      rw [show D.filter (q ∈ ·) ∪ D.filter (q ∉ ·) = D by
        ext C; by_cases hc : q ∈ C <;> simp [hc]] at hu
      have := hr_lt q
      rw [show (D.filter (q ∉ ·)).card = v - r q by dsimp only [r]; omega,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have hcol : ∀ C ∈ D, ∑ q : Fin v, (if q ∉ C then ((v - C.card : ℕ) : ℚ)⁻¹ else 0) = 1 :=
      fun C hC => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h1 := card_inter_add_sdiff Finset.univ C
        rw [Finset.univ_inter, show Finset.univ \ C = Finset.univ.filter (· ∉ C) by ext q; simp,
          Finset.card_univ, Fintype.card_fin] at h1
        have := hB_lt C hC
        rw [show (Finset.univ.filter (· ∉ C)).card = v - C.card by omega,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have hsf : ∑ x ∈ S, f x = (v : ℚ) := by
      simp only [S, f, Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_congr rfl fun q _ => hrow q, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsg : ∑ x ∈ S, g x = (v : ℚ) := by
      simp only [S, g, Finset.sum_filter, Finset.sum_product_right]
      rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have he := (Finset.sum_eq_sum_iff_of_le hfg).mp (hsf.trans hsg.symm) (p, B)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ p, hB⟩, hpB⟩)
    have he' : v - r p = v - B.card := Nat.cast_injective (inv_injective he)
    have := hr_lt p
    have := hB_lt B hB
    omega
  have hunion : B1 ∪ B2 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_contra hp
    have := (hr_eq p B1 hB1 fun h1 => hp (Or.inl h1)).symm.trans
      (hr_eq p B2 hB2 fun h2 => hp (Or.inr h2))
    omega
  have hsum12 : B1.card + B2.card = v + 1 := by
    have hu := Finset.card_union_add_card_inter B1 B2
    rw [hunion, Finset.card_univ, Fintype.card_fin, hinter B1 hB1 B2 hB2 hB12] at hu
    omega
  have hB1_two : B1.card = 2 := by
    have hge := hgt B1 hB1
    by_contra hne
    have ⟨C, hC, hCB1, hCB2⟩ : ∃ C ∈ D, C ≠ B1 ∧ C ≠ B2 := by
      by_contra hno
      have hs : D ⊆ {B1, B2} := fun C hC => by
        by_cases h1 : C = B1
        · simp [h1]
        · by_cases h2 : C = B2
          · simp [h2]
          · exact (hno ⟨C, hC, h1, h2⟩).elim
      have hDle : D.card ≤ 2 := (Finset.card_le_card hs).trans (by rw [Finset.card_pair hB12])
      omega
    have hmiss : ∀ X ∈ D, ∀ Y ∈ D, ∀ Z ∈ D, 3 ≤ X.card → X ≠ Y → X ≠ Z → ∃ p : Fin v, p ∉ Y ∧ p ∉ Z :=
      fun X hX Y hY Z hZ hX3 hXY hXZ => by
        have h1 := card_inter_add_sdiff X (Y ∪ Z)
        have h2 : (X ∩ (Y ∪ Z)).card ≤ (X ∩ Y).card + (X ∩ Z).card := by
          rw [show X ∩ (Y ∪ Z) = (X ∩ Y) ∪ (X ∩ Z) by
            ext x; by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> by_cases hz : x ∈ Z <;>
              simp [hx, hy, hz]]
          exact Finset.card_union_le (X ∩ Y) (X ∩ Z)
        rw [hinter X hX Y hY hXY, hinter X hX Z hZ hXZ] at h2
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (X \ (Y ∪ Z)).card by omega)
        exact ⟨p, fun hy => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left Z hy),
          fun hz => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right Y hz)⟩
    obtain ⟨p1, h12, h1c⟩ := hmiss B1 hB1 B2 hB2 C hC (by omega) hB12 hCB1.symm
    obtain ⟨p2, h21, h2c⟩ := hmiss B2 hB2 B1 hB1 C hC (by omega) hB12.symm hCB2.symm
    have hC2 := (hr_eq p1 B2 hB2 h12).symm.trans (hr_eq p1 C hC h1c)
    have hC1 := (hr_eq p2 B1 hB1 h21).symm.trans (hr_eq p2 C hC h2c)
    omega
  have hB2_card : B2.card = v - 1 := by omega
  have hB_two : ∀ B ∈ D, B ≠ B2 → B.card = 2 := fun B hB hBB => by
    have h1 := card_inter_add_sdiff Finset.univ B2
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := card_inter_add_sdiff B B2
    rw [hinter B hB B2 hB2 hBB] at h2
    have h3 : (B \ B2).card ≤ (Finset.univ \ B2).card :=
      Finset.card_le_card fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    have hBgt := hgt B hB
    omega
  exact (isTypeOne_iff_exists_off_block_card_two_mul h).mpr
    ⟨B2, hB2, fun B hB hBB => by rw [hB_two B hB hBB]⟩

/-- Explicit near-pencil family on `Fin v` (`v ≥ 4`): the `(v - 1)`-point line `Finset.univ \ {0}`
together with all `v - 1` pairs `{0, i}` (`i ≠ 0`). -/
def nearPencil (v : ℕ) (hv : 4 ≤ v) : Finset (Finset (Fin v)) :=
  let o : Fin v := ⟨0, by omega⟩
  insert (Finset.univ.erase o) ((Finset.univ.erase o).image fun i => ({o, i} : Finset (Fin v)))

/-- **Infinite Family Realization (`v ≥ 4`):** for every `v ≥ 4`, `nearPencil v hv` is a Type-1
Ryser design of index `1`, proving that the order threshold `4 ≤ v` is globally sharp. -/
theorem exists_ryser_design_lam_one (v : ℕ) (hv : 4 ≤ v) :
    IsRyserDesign 1 (nearPencil v hv) ∧ IsTypeOne (nearPencil v hv) := by
  let o : Fin v := ⟨0, by omega⟩
  let L : Finset (Fin v) := Finset.univ.erase o
  have hL_card : L.card = v - 1 := by
    dsimp only [L]
    rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_fin]
  have ho_not_L : o ∉ L := Finset.notMem_erase o Finset.univ
  have hpair_card : ∀ i ∈ L, ({o, i} : Finset (Fin v)).card = 2 := fun i hi => by
    have hne : o ≠ i := fun hEq => ho_not_L (hEq ▸ hi)
    exact Finset.card_pair hne
  have hL_not_img : L ∉ L.image (fun i => ({o, i} : Finset (Fin v))) := by
    intro hmem
    obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hmem
    have h1 := hpair_card i hi
    rw [hEq, hL_card] at h1
    omega
  have himg_inj : Set.InjOn (fun i : Fin v => ({o, i} : Finset (Fin v))) L := by
    intro i hi j hj hEq
    dsimp only at hEq
    have hj_mem : j ∈ ({o, i} : Finset (Fin v)) := by
      rw [hEq]
      simp
    rcases Finset.mem_insert.mp hj_mem with hjo | hji
    · exact (ho_not_L (hjo ▸ hj)).elim
    · exact (Finset.mem_singleton.mp hji).symm
  have hRyser : IsRyserDesign 1 (nearPencil v hv) := by
    refine ⟨Nat.zero_lt_one, ?_, ?_, ?_, ?_⟩
    · change (insert L (L.image fun i => ({o, i} : Finset (Fin v)))).card = v
      rw [Finset.card_insert_of_notMem hL_not_img, Finset.card_image_of_injOn himg_inj, hL_card]
      omega
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBi
      · rw [hL_card]; omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hBi
        rw [hpair_card i hi]; omega
    · intro B hB C hC hBC
      rcases Finset.mem_insert.mp hB with rfl | hBi <;>
        rcases Finset.mem_insert.mp hC with rfl | hCj
      · exact (hBC rfl).elim
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hCj
        have hinter_eq : L ∩ {o, j} = {j} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxL, hxo | hxj⟩
            · exact (ho_not_L (hxo ▸ hxL)).elim
            · exact hxj
          · rintro rfl
            exact ⟨hj, Or.inr rfl⟩
        rw [hinter_eq, Finset.card_singleton]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hBi
        rw [Finset.inter_comm]
        have hinter_eq : L ∩ {o, i} = {i} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxL, hxo | hxi⟩
            · exact (ho_not_L (hxo ▸ hxL)).elim
            · exact hxi
          · rintro rfl
            exact ⟨hi, Or.inr rfl⟩
        rw [hinter_eq, Finset.card_singleton]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hBi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hCj
        have hij : i ≠ j := fun hEq => hBC (hEq ▸ rfl)
        have hinter_eq : ({o, i} : Finset (Fin v)) ∩ {o, j} = {o} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxo | hxi, hxo2 | hxj⟩
            · exact hxo
            · exact hxo
            · exact hxo2
            · exact (hij (hxi.symm.trans hxj)).elim
          · rintro rfl
            exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hinter_eq, Finset.card_singleton]
    · let p1 : Fin v := ⟨1, by omega⟩
      have hp1 : p1 ∈ L := Finset.mem_erase.mpr ⟨by simp [p1, o, Fin.ext_iff], Finset.mem_univ p1⟩
      refine ⟨L, Finset.mem_insert_self L _, {o, p1},
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp1), ?_⟩
      rw [hL_card, hpair_card p1 hp1]
      omega
  exact ⟨hRyser, every_ryser_design_type_one_of_lam_one v (nearPencil v hv) hRyser⟩

end NearUniformAndLambdaOne

end Arxiv.«1907.12482».Track11
