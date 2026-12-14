import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.Group.End
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.Sylow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Structural Automorphism Theorems for `srg(85, 42, 20, 21)`

Machine-checked Lean 4.33.1 / Mathlib formalization of the structural automorphism
theorems (Theorems T1–T6, T8–T9, Propositions B.1–B.2, Theorems B.4–B.5) for any
strongly regular conference graph `G : SimpleGraph V` satisfying
`G.IsSRGWith 85 42 20 21`.

Every definition uses Mathlib's genuine `SimpleGraph.IsSRGWith` and `SimpleGraph.Iso`
(`G ≃g G`) with zero `sorry`, zero `native_decide`, and zero custom axioms.
-/

set_option linter.unusedSectionVars false

open Finset SimpleGraph Matrix Polynomial

namespace Srg85

section BasicSRG

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The set of vertices fixed by an automorphism `g : G ≃g G`. -/
def fixSet (g : G ≃g G) : Finset V :=
  Finset.univ.filter (fun v => g v = v)

/-- The number of fixed points of an automorphism `g : G ≃g G`. -/
def fixCard (g : G ≃g G) : ℕ :=
  (fixSet g).card

/-- The number of vertices adjacent to their own image under `g : G ≃g G`. -/
def adjImageCard (g : G ≃g G) : ℕ :=
  (Finset.univ.filter (fun v => G.Adj v (g v))).card

/-- All-ones matrix `J` on `V`. -/
def allOnesMatrix (R : Type*) [One R] : Matrix V V R :=
  Matrix.of (fun _ _ => (1 : R))

@[simp] lemma allOnesMatrix_apply (R : Type*) [One R] (u v : V) :
    allOnesMatrix (V := V) R u v = 1 := rfl

/-- Parameter identity `42 * (42 - 20 - 1) = (85 - 42 - 1) * 21`. -/
theorem srg85_param_eq (hG : G.IsSRGWith 85 42 20 21) :
    42 * (42 - 20 - 1) = (85 - 42 - 1) * 21 :=
  SimpleGraph.IsSRGWith.param_eq G hG (by decide)

/-- Self-complementary parameter set: `Gᶜ` is also `srg(85, 42, 20, 21)`. -/
theorem srg85_compl (hG : G.IsSRGWith 85 42 20 21) :
    Gᶜ.IsSRGWith 85 42 20 21 := by
  simpa using hG.compl

/-- Fundamental adjacency-matrix equation `A^2 + A = 21 I + 21 J` over any commutative ring `R`. -/
theorem srg85_adjMatrix_sq (R : Type*) [CommRing R] (hG : G.IsSRGWith 85 42 20 21) :
    G.adjMatrix R ^ 2 + G.adjMatrix R =
      (21 : R) • (1 : Matrix V V R) + (21 : R) • allOnesMatrix R := by
  have hm := hG.matrix_eq (α := R)
  ext u v
  have huv := congr_fun (congr_fun hm u) v
  simp only [Matrix.add_apply, Matrix.smul_apply] at huv ⊢
  simp only [nsmul_eq_mul, smul_eq_mul, allOnesMatrix_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj] at huv ⊢
  by_cases hne : u = v
  · subst hne
    simp only [Matrix.one_apply_eq, SimpleGraph.irrefl, ite_false,
      mul_zero, add_zero, mul_one] at huv ⊢
    rw [huv]
    norm_num
  · simp only [Matrix.one_apply_ne hne, ne_eq, hne, not_false_eq_true, true_and,
      mul_zero, zero_add] at huv ⊢
    by_cases hadj : G.Adj u v
    · simp only [hadj, ite_true, not_true_eq_false, ite_false, mul_one, mul_zero, add_zero] at huv ⊢
      rw [huv]
      norm_num
    · simp only [hadj, ite_false, not_false_eq_true, ite_true, mul_zero, zero_add, add_zero,
        mul_one] at huv ⊢
      rw [huv]
      norm_num

/-- Regularity in matrix form: `A * J = 42 • J`. -/
theorem srg85_adjMatrix_mul_J (R : Type*) [CommRing R] (hG : G.IsSRGWith 85 42 20 21) :
    G.adjMatrix R * allOnesMatrix R = (42 : R) • allOnesMatrix R := by
  ext u v
  simp only [Matrix.mul_apply, allOnesMatrix_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply]
  have hsum : (∑ x : V, if G.Adj u x then (1 : R) else 0) = ((G.neighborFinset u).card : R) := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [hsum, SimpleGraph.card_neighborFinset_eq_degree, hG.regular u]
  norm_num

/-- Regularity in matrix form: `J * A = 42 • J`. -/
theorem srg85_J_mul_adjMatrix (R : Type*) [CommRing R] (hG : G.IsSRGWith 85 42 20 21) :
    allOnesMatrix R * G.adjMatrix R = (42 : R) • allOnesMatrix R := by
  ext u v
  simp only [Matrix.mul_apply, allOnesMatrix_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply]
  have hsum : (∑ x : V, if G.Adj x v then (1 : R) else 0) = ((G.neighborFinset v).card : R) := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rw [hsum, SimpleGraph.card_neighborFinset_eq_degree, hG.regular v]
  norm_num

theorem srg85_J_mul_J (R : Type*) [CommRing R] (hG : G.IsSRGWith 85 42 20 21) :
    allOnesMatrix (V := V) R * allOnesMatrix R = (85 : R) • allOnesMatrix R := by
  ext u v
  simp only [Matrix.mul_apply, allOnesMatrix_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hG.card]
  norm_num

theorem srg85_adjMatrix_trace (R : Type*) [CommRing R] :
    (G.adjMatrix R).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, SimpleGraph.adjMatrix_apply]

theorem srg85_J_trace (R : Type*) [CommRing R] (hG : G.IsSRGWith 85 42 20 21) :
    (allOnesMatrix (V := V) R).trace = (85 : R) := by
  simp [Matrix.trace, Matrix.diag, allOnesMatrix_apply, hG.card]

lemma card_inter_neighborFinset_eq_commonNeighbors (a b : V) :
    (G.neighborFinset a ∩ G.neighborFinset b).card = Fintype.card (G.commonNeighbors a b) := by
  symm
  refine Fintype.card_of_subtype (G.neighborFinset a ∩ G.neighborFinset b) (fun v => ?_)
  simp [SimpleGraph.commonNeighbors, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet]

end BasicSRG

section TheoremT2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem T2 (General SRG symmetric-difference fixed-point bound):**
For any nontrivial automorphism `g ≠ 1` of an `srg(n, k, ℓ, μ)`, the fixed-point set
is disjoint from `{x, g x}` and from `(N(x) △ N(g x)) \ {x, g x}`, yielding
`fixCard g + 2 + 2 * (k - max (ℓ + 1) μ) ≤ n`. -/
theorem srg_fixCard_le_general {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (g : G ≃g G) (hg : g ≠ 1) :
    fixCard g + 2 + 2 * (k - max (ℓ + 1) μ) ≤ n := by
  have hex : ∃ x : V, g x ≠ x := by
    by_contra h
    push Not at h
    exact hg (RelIso.ext h)
  obtain ⟨x, hgx⟩ := hex
  set y : V := g x
  have hne : x ≠ y := hgx.symm
  let S₁ : Finset V := G.neighborFinset x \ (G.neighborFinset y ∪ {y})
  let S₂ : Finset V := G.neighborFinset y \ (G.neighborFinset x ∪ {x})
  let S₀ : Finset V := {x, y}
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hv1 hv2
    exact hv1.2 (Or.inl hv2.1)
  have hdisj10 : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv0
    simp only [S₁, S₀, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert] at hv1 hv0
    rcases hv0 with rfl | rfl
    · exact G.notMem_neighborFinset_self _ hv1.1
    · exact hv1.2 (Or.inr rfl)
  have hdisj20 : Disjoint S₂ S₀ := by
    rw [Finset.disjoint_left]
    intro v hv2 hv0
    simp only [S₂, S₀, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert] at hv2 hv0
    rcases hv0 with rfl | rfl
    · exact hv2.2 (Or.inr rfl)
    · exact G.notMem_neighborFinset_self _ hv2.1
  have hdisjF : Disjoint (fixSet g) (S₀ ∪ (S₁ ∪ S₂)) := by
    rw [Finset.disjoint_left]
    intro z hz hS
    simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hiff : G.Adj x z ↔ G.Adj y z := by
      have := g.map_rel_iff (a := x) (b := z)
      rw [hz] at this
      exact this.symm
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hS
    rcases hS with (rfl | rfl) | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact hgx hz
    · exact hgx (g.injective (hz.trans rfl))
    · exact hy (Or.inl (hiff.mp hx))
    · exact hx (Or.inl (hiff.mpr hy))
  have hcard_S0 : S₀.card = 2 := Finset.card_pair hne
  have hcard_side : ∀ a b : V, a ≠ b →
      k - max (ℓ + 1) μ ≤ (G.neighborFinset a \ (G.neighborFinset b ∪ {b})).card := by
    intro a b hab
    have hsub : G.neighborFinset a \ (G.neighborFinset b ∪ {b}) =
        G.neighborFinset a \ ((G.neighborFinset a ∩ G.neighborFinset b) ∪
          (if G.Adj a b then {b} else ∅)) := by
      ext v
      by_cases h : G.Adj a b
      · simp only [h, ite_true, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
          Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        tauto
      · simp only [h, ite_false, Finset.union_empty, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨ha, hnot⟩
          exact ⟨ha, fun ⟨_, hb⟩ => hnot (Or.inl hb)⟩
        · rintro ⟨ha, hnot⟩
          refine ⟨ha, ?_⟩
          rintro (hb | rfl)
          · exact hnot ⟨ha, hb⟩
          · exact h ha
    rw [hsub, Finset.card_sdiff_of_subset]
    · have hdeg : (G.neighborFinset a).card = k := hG.regular a
      rw [hdeg]
      have hcn : (G.neighborFinset a ∩ G.neighborFinset b).card =
          Fintype.card (G.commonNeighbors a b) :=
        card_inter_neighborFinset_eq_commonNeighbors a b
      by_cases h : G.Adj a b
      · simp only [h, ite_true]
        have hdisj_b : Disjoint (G.neighborFinset a ∩ G.neighborFinset b) ({b} : Finset V) := by
          simp [SimpleGraph.mem_neighborFinset]
        rw [Finset.card_union_of_disjoint hdisj_b, Finset.card_singleton, hcn, hG.of_adj a b h]
        omega
      · simp only [h, ite_false, Finset.union_empty, hcn, hG.of_not_adj hab h]
        omega
    · intro v hv
      by_cases h : G.Adj a b
      · simp only [h, ite_true, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
          SimpleGraph.mem_neighborFinset] at hv ⊢
        rcases hv with ⟨h1, _⟩ | rfl
        · exact h1
        · exact h
      · simp only [h, ite_false, Finset.union_empty, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset] at hv ⊢
        exact hv.1
  have hcard_S1 : k - max (ℓ + 1) μ ≤ S₁.card := hcard_side x y hne
  have hcard_S2 : k - max (ℓ + 1) μ ≤ S₂.card := hcard_side y x hne.symm
  have htot : (fixSet g ∪ (S₀ ∪ (S₁ ∪ S₂))).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisjF,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj10.symm, hdisj20.symm⟩),
      Finset.card_union_of_disjoint hdisj12, hcard_S0, hG.card] at htot
  change fixCard g + (2 + (S₁.card + S₂.card)) ≤ n at htot
  omega

/-- **Theorem T2 (`srg(85,42,20,21)` fixed-point bound):**
Every nontrivial automorphism `g ≠ 1` of an `srg(85,42,20,21)` fixes at most `41` vertices. -/
theorem srg85_fixCard_le_41_T2 (hG : G.IsSRGWith 85 42 20 21) (g : G ≃g G) (hg : g ≠ 1) :
    fixCard g ≤ 41 := by
  have h := srg_fixCard_le_general hG g hg
  omega

end TheoremT2

section TheoremT9

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Auxiliary involution parity lemma: for any finite set `S` preserved by an involution `h`,
`|S|` has the same parity as `|{z ∈ S | h z = z}|`. -/
lemma card_involution_mod_two {S : Finset V} (h : V → V) (hh : ∀ v, h (h v) = v)
    (hS : ∀ v, v ∈ S → h v ∈ S) :
    S.card % 2 = (S.filter (fun v => h v = v)).card % 2 := by
  have hinj : Function.Injective h := Function.LeftInverse.injective hh
  have hsplit : (S.filter (fun v => h v = v)).card + (S.filter (fun v => h v ≠ v)).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun v => h v = v)
  rw [← hsplit]
  set T := S.filter (fun v => h v ≠ v)
  have hT_even : Even T.card := by
    have hmem : ∀ v ∈ T, h v ∈ T := by
      intro v hv
      simp only [T, Finset.mem_filter] at hv ⊢
      exact ⟨hS v hv.1, fun hhv => hv.2 (hinj hhv)⟩
    have hne : ∀ v ∈ T, h v ≠ v := fun v hv => (Finset.mem_filter.mp hv).2
    suffices ∀ (A : Finset V), (∀ v ∈ A, h v ∈ A) → (∀ v ∈ A, h v ≠ v) → Even A.card from
      this T hmem hne
    intro A
    induction A using Finset.strongInduction with
    | H A ih =>
      intro hA_closed hA_ne
      by_cases hemp : A = ∅
      · subst hemp; exact ⟨0, rfl⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hhx : h x ∈ A := hA_closed x hx
        have hxhx : h x ≠ x := hA_ne x hx
        let B := (A.erase x).erase (h x)
        have hB_ss : B ⊂ A := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          · intro hEq
            have : x ∈ B := hEq ▸ hx
            simp [B] at this
        have hB_closed : ∀ v ∈ B, h v ∈ B := by
          intro v hv
          simp only [B, Finset.mem_erase] at hv ⊢
          refine ⟨?_, ?_, hA_closed v hv.2.2⟩
          · intro heq; exact hv.2.1 (hinj heq)
          · intro heq; exact hv.1 (by rw [← hh v, heq])
        have hB_ne : ∀ v ∈ B, h v ≠ v := fun v hv =>
          hA_ne v ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _) hv)
        obtain ⟨k, hk⟩ := ih B hB_ss hB_closed hB_ne
        have hcardA : A.card = B.card + 2 := by
          have hhx' : h x ∈ A.erase x := Finset.mem_erase.mpr ⟨hxhx, hhx⟩
          have h1 : (A.erase x).card = B.card + 1 := (Finset.card_erase_add_one hhx').symm
          have h2 : A.card = (A.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
          omega
        exact ⟨k + 1, by omega⟩
  obtain ⟨k, hk⟩ := hT_even
  omega

/-- **Theorem T9 (Involution Parity Lemma, general SRG with `ℓ` even and `μ` odd):**
For any involution `h` (`h * h = 1`) of `G.IsSRGWith n k ℓ μ` with `Even ℓ` and `Odd μ`,
and any non-fixed vertex `x` (`h x ≠ x`):
`[x ~ h x] ≡ 1 + |N(x) ∩ Fix(h)| (mod 2)`. -/
theorem srg_involution_parity_T9 {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hℓ : Even ℓ) (hμ : Odd μ) (h : G ≃g G) (hh : h * h = 1)
    {x : V} (hx : h x ≠ x) :
    (if G.Adj x (h x) then 1 else 0) % 2 =
      (1 + (G.neighborFinset x ∩ fixSet h).card) % 2 := by
  have hhh : ∀ v, h (h v) = v := fun v => by
    have := DFunLike.congr_fun hh v
    simpa [RelIso.mul_apply, RelIso.one_apply] using this
  let C : Finset V := G.neighborFinset x ∩ G.neighborFinset (h x)
  have hC_closed : ∀ v ∈ C, h v ∈ C := by
    intro v hv
    simp only [C, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv ⊢
    refine ⟨?_, ?_⟩
    · have := (h.map_rel_iff (a := h x) (b := v)).mpr hv.2
      rwa [hhh x] at this
    · exact (h.map_rel_iff (a := x) (b := v)).mpr hv.1
  have hC_fix : C.filter (fun v => h v = v) = G.neighborFinset x ∩ fixSet h := by
    ext v
    simp only [C, fixSet, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨h1, _⟩, hv⟩
      exact ⟨h1, hv⟩
    · rintro ⟨h1, hv⟩
      refine ⟨⟨h1, ?_⟩, hv⟩
      have := (h.map_rel_iff (a := x) (b := v)).mpr h1
      rwa [hv] at this
  have hpar := card_involution_mod_two (fun v => h v) hhh hC_closed
  rw [hC_fix] at hpar
  have hC_card : C.card = Fintype.card (G.commonNeighbors x (h x)) :=
    card_inter_neighborFinset_eq_commonNeighbors x (h x)
  rw [hC_card] at hpar
  obtain ⟨a, ha⟩ := hℓ
  obtain ⟨b, hb⟩ := hμ
  by_cases hadj : G.Adj x (h x)
  · simp only [hadj, ite_true]
    rw [hG.of_adj x (h x) hadj] at hpar
    omega
  · simp only [hadj, ite_false]
    rw [hG.of_not_adj hx.symm hadj] at hpar
    omega

/-- Specialization of Theorem T9 to `srg(85, 42, 20, 21)`. -/
theorem srg85_involution_parity_T9 (hG : G.IsSRGWith 85 42 20 21)
    (h : G ≃g G) (hh : h * h = 1) {x : V} (hx : h x ≠ x) :
    (if G.Adj x (h x) then 1 else 0) % 2 =
      (1 + (G.neighborFinset x ∩ fixSet h).card) % 2 :=
  srg_involution_parity_T9 hG ⟨10, rfl⟩ ⟨10, rfl⟩ h hh hx

end TheoremT9

section CyclotomicDescent

/-- If a polynomial `F : ℤ[X]` reduces to `0` modulo `q`, then `F = C q * F₁` in `ℤ[X]`. -/
lemma exists_mul_C_of_map_zmod_eq_zero {q : ℕ} {F : ℤ[X]}
    (hF : F.map (Int.castRingHom (ZMod q)) = 0) :
    ∃ F₁ : ℤ[X], F = Polynomial.C (q : ℤ) * F₁ := by
  have hcoeff : ∀ i, (q : ℤ) ∣ F.coeff i := by
    intro i
    have h0 := congr_arg (fun p => p.coeff i) hF
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (F.coeff i) q).mp h0
  refine ⟨∑ i ∈ F.support, Polynomial.monomial i (F.coeff i / (q : ℤ)), ?_⟩
  ext i
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ F.support
  · simp only [hi, ite_true]
    exact (Int.mul_ediv_cancel' (hcoeff i)).symm
  · simp only [hi, ite_false, mul_zero]
    exact Polynomial.notMem_support_iff.mp hi

/-- Elementary infinite-descent lemma in `ℤ[X]` / `(ZMod q)[X]`:
if `q` is prime, `q ∤ n`, and `q ∤ m`, then `Φ_n(X) ∣ (P(X)^2 - q*m*c^2)` implies `c = 0`.
This proves `√(q*m) ∉ ℚ(ζ_n)` without Dedekind ramification or Kronecker-Weber. -/
lemma cyclotomic_no_sqrt_mul {n q m : ℕ} [Fact q.Prime] (hn : 0 < n)
    (hqn : ¬ q ∣ n) (hqm : ¬ q ∣ m)
    (P : ℤ[X]) (c : ℤ)
    (hdiv : Polynomial.cyclotomic n ℤ ∣ (P ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c ^ 2))) :
    c = 0 := by
  induction hN : c.natAbs using Nat.strong_induction_on generalizing P c with
  | h N ih =>
    by_cases hc : c = 0
    · exact hc
    exfalso
    set Φ : ℤ[X] := Polynomial.cyclotomic n ℤ
    set φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
    have hq_prime : q.Prime := Fact.out
    have hq_ge_two : 2 ≤ q := hq_prime.two_le
    have hq_ne_zero : (q : ℤ) ≠ 0 := by exact_mod_cast hq_prime.ne_zero
    have hCq_ne_zero : Polynomial.C (q : ℤ) ≠ (0 : ℤ[X]) := by
      simpa using hq_ne_zero
    have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic n ℤ
    have hmapΦ_eq : Φ.map φ = Polynomial.cyclotomic n (ZMod q) := Polynomial.map_cyclotomic n φ
    have hmapΦ_monic : (Φ.map φ).Monic := by
      rw [hmapΦ_eq]; exact Polynomial.cyclotomic.monic n (ZMod q)
    have hmapΦ_ne : Φ.map φ ≠ 0 := hmapΦ_monic.ne_zero
    have hmapΦ_deg : 0 < (Φ.map φ).natDegree := by
      rw [hmapΦ_eq, Polynomial.natDegree_cyclotomic]
      exact Nat.totient_pos.mpr hn
    have hmapΦ_sqfree : Squarefree (Φ.map φ) := by
      rw [hmapΦ_eq]
      have hsep : (X ^ n - Polynomial.C (1 : ZMod q)).Separable :=
        Polynomial.separable_X_pow_sub_C' q n 1 hqn one_ne_zero
      have hdvd : Polynomial.cyclotomic n (ZMod q) ∣ X ^ n - Polynomial.C (1 : ZMod q) := by
        simpa using Polynomial.cyclotomic.dvd_X_pow_sub_one n (ZMod q)
      exact hsep.squarefree.squarefree_of_dvd hdvd
    -- Step 1: reduce P modulo monic Φ so R.degree < Φ.degree
    set R : ℤ[X] := P %ₘ Φ
    set D : ℤ[X] := P /ₘ Φ
    have hPR : P = R + Φ * D := (Polynomial.modByMonic_add_div P Φ).symm
    have hR_div : Φ ∣ (R ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c ^ 2)) := by
      obtain ⟨Q₀, hQ₀⟩ := hdiv
      refine ⟨Q₀ - D * (2 * R + Φ * D), ?_⟩
      have hdiff : P ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c ^ 2) =
          (R ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c ^ 2)) +
            Φ * (D * (2 * R + Φ * D)) := by
        rw [hPR]; ring
      rw [hQ₀] at hdiff
      linear_combination -hdiff
    obtain ⟨Q, hRQ⟩ := hR_div
    -- Step 2: reduce modulo q; squarefreeness of Φ mod q gives (Φ.map φ) ∣ (R.map φ)
    have hφq : φ (q : ℤ) = 0 := by simp [φ]
    have hRQ_mod : (R.map φ) ^ 2 = (Φ.map φ) * (Q.map φ) := by
      have hm := congr_arg (Polynomial.map φ) hRQ
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_mul,
        map_mul, hφq, map_zero, zero_mul, sub_zero] at hm
      exact hm
    have hΦ_dvd_Rmod : Φ.map φ ∣ R.map φ := by
      rw [← hmapΦ_sqfree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)]
      exact ⟨Q.map φ, hRQ_mod⟩
    -- Step 3: degree bound forces R.map φ = 0, so R = C q * P₁
    have hRmod_zero : R.map φ = 0 := by
      by_contra hRne
      have hle1 : (Φ.map φ).degree ≤ (R.map φ).degree :=
        Polynomial.degree_le_of_dvd hΦ_dvd_Rmod hRne
      have hle2 : (R.map φ).degree ≤ R.degree := Polynomial.degree_map_le
      have hlt3 : R.degree < Φ.degree := Polynomial.degree_modByMonic_lt P hΦ_monic
      have heq4 : (Φ.map φ).degree = Φ.degree := by
        rw [Polynomial.degree_eq_natDegree hmapΦ_monic.ne_zero,
          Polynomial.degree_eq_natDegree hΦ_monic.ne_zero,
          hmapΦ_eq, Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic]
      rw [heq4] at hle1
      exact not_lt_of_ge (hle1.trans hle2) hlt3
    obtain ⟨P₁, hP₁⟩ := exists_mul_C_of_map_zmod_eq_zero hRmod_zero
    -- Step 4: Q.map φ = 0, so Q = C q * Q₁; divide by C q
    have hQmod_zero : Q.map φ = 0 := by
      have hm := hRQ_mod
      rw [hRmod_zero, zero_pow (by decide : 2 ≠ 0)] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left hmapΦ_ne
    obtain ⟨Q₁, hQ₁⟩ := exists_mul_C_of_map_zmod_eq_zero hQmod_zero
    have hStep4 : Polynomial.C (q : ℤ) * P₁ ^ 2 - Polynomial.C ((m : ℤ) * c ^ 2) = Φ * Q₁ := by
      have h1 : Polynomial.C (q : ℤ) * (Polynomial.C (q : ℤ) * P₁ ^ 2 -
          Polynomial.C ((m : ℤ) * c ^ 2)) = Polynomial.C (q : ℤ) * (Φ * Q₁) := by
        calc
          Polynomial.C (q : ℤ) * (Polynomial.C (q : ℤ) * P₁ ^ 2 -
              Polynomial.C ((m : ℤ) * c ^ 2))
              = (Polynomial.C (q : ℤ) * P₁) ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c ^ 2) := by
                simp only [map_mul]; ring
          _ = R ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c ^ 2) := by rw [← hP₁]
          _ = Φ * Q := hRQ
          _ = Φ * (Polynomial.C (q : ℤ) * Q₁) := by rw [hQ₁]
          _ = Polynomial.C (q : ℤ) * (Φ * Q₁) := by ring
      exact mul_left_cancel₀ hCq_ne_zero h1
    -- Step 5: reduce Step 4 mod q; degree forces Q₁.map φ = 0 and q ∣ c
    have hStep4_mod : -Polynomial.C (φ ((m : ℤ) * c ^ 2)) = (Φ.map φ) * (Q₁.map φ) := by
      have hm := congr_arg (Polynomial.map φ) hStep4
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        hφq, map_zero, zero_mul, zero_sub] at hm
      exact hm
    have hQ1mod_zero : Q₁.map φ = 0 := by
      by_contra hQ1ne
      have hdeg_rhs : ((Φ.map φ) * (Q₁.map φ)).natDegree =
          (Φ.map φ).natDegree + (Q₁.map φ).natDegree :=
        Polynomial.natDegree_mul hmapΦ_ne hQ1ne
      have hdeg_lhs : (-Polynomial.C (φ ((m : ℤ) * c ^ 2))).natDegree = 0 := by
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]
      rw [← hStep4_mod] at hdeg_rhs
      omega
    obtain ⟨Q₂, hQ₂⟩ := exists_mul_C_of_map_zmod_eq_zero hQ1mod_zero
    have hCmc_zero : φ ((m : ℤ) * c ^ 2) = 0 := by
      have hm := hStep4_mod
      rw [hQ1mod_zero, mul_zero, neg_eq_zero] at hm
      exact Polynomial.C_eq_zero.mp hm
    have hφm_ne : φ (m : ℤ) ≠ 0 := by
      intro h0
      have hdvd : (q : ℤ) ∣ (m : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) q).mp h0
      exact hqm (Int.ofNat_dvd.mp hdvd)
    have hφc_zero : φ c = 0 := by
      rw [map_mul, map_pow] at hCmc_zero
      have hsq : (φ c) ^ 2 = 0 := (mul_eq_zero.mp hCmc_zero).resolve_left hφm_ne
      exact sq_eq_zero_iff.mp hsq
    have hq_dvd_c : (q : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp hφc_zero
    obtain ⟨c₁, hc₁⟩ := hq_dvd_c
    -- Step 6: divide by q again and apply strong induction on c.natAbs
    have hStep6 : P₁ ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c₁ ^ 2) = Φ * Q₂ := by
      have h1 : Polynomial.C (q : ℤ) * (P₁ ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c₁ ^ 2)) =
          Polynomial.C (q : ℤ) * (Φ * Q₂) := by
        calc
          Polynomial.C (q : ℤ) * (P₁ ^ 2 - Polynomial.C ((q : ℤ) * (m : ℤ) * c₁ ^ 2))
              = Polynomial.C (q : ℤ) * P₁ ^ 2 - Polynomial.C ((m : ℤ) * ((q : ℤ) * c₁) ^ 2) := by
                simp only [map_mul, map_pow]; ring
          _ = Polynomial.C (q : ℤ) * P₁ ^ 2 - Polynomial.C ((m : ℤ) * c ^ 2) := by rw [← hc₁]
          _ = Φ * Q₁ := hStep4
          _ = Φ * (Polynomial.C (q : ℤ) * Q₂) := by rw [hQ₂]
          _ = Polynomial.C (q : ℤ) * (Φ * Q₂) := by ring
      exact mul_left_cancel₀ hCq_ne_zero h1
    have hc1_ne : c₁ ≠ 0 := by
      intro h0; subst h0; simp at hc₁; exact hc hc₁
    have hc1_lt : c₁.natAbs < N := by
      rw [← hN, hc₁, Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 0 < c₁.natAbs := Int.natAbs_pos.mpr hc1_ne
      nlinarith
    have hc1_eq := ih c₁.natAbs hc1_lt P₁ c₁ ⟨Q₂, hStep6⟩ rfl
    exact hc1_ne hc1_eq

/-- Key cyclotomic non-containment theorem for `85 = 5 * 17`:
if `85 ∤ n`, then `Φ_n(X) ∣ (P(X)^2 - 85 c^2)` in `ℤ[X]` forces `c = 0`. -/
theorem cyclotomic_no_sqrt85 {n : ℕ} (hn : 0 < n) (h85 : ¬ 85 ∣ n)
    (P : ℤ[X]) (c : ℤ)
    (hdiv : Polynomial.cyclotomic n ℤ ∣ (P ^ 2 - Polynomial.C (85 * c ^ 2))) :
    c = 0 := by
  have hor : ¬ 5 ∣ n ∨ ¬ 17 ∣ n := by
    by_contra h
    push Not at h
    exact h85 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 17) h.1 h.2)
  rcases hor with h5 | h17
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact cyclotomic_no_sqrt_mul (q := 5) (m := 17) hn h5 (by decide) P c
      (by simpa [show ((5 : ℤ) * (17 : ℤ)) = 85 by norm_num] using hdiv)
  · have : Fact (Nat.Prime 17) := ⟨by decide⟩
    exact cyclotomic_no_sqrt_mul (q := 17) (m := 5) hn h17 (by decide) P c
      (by simpa [show ((17 : ℤ) * (5 : ℤ)) = 85 by norm_num] using hdiv)

end CyclotomicDescent

section SpectralAndT1T8

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Permutation matrix `(P_σ)_{u, v} = 1` iff `σ u = v`. -/
def permMatrix (R : Type*) [Zero R] [One R] (σ : V ≃ V) : Matrix V V R :=
  Matrix.of (fun u v => if σ u = v then 1 else 0)

@[simp] lemma permMatrix_apply (R : Type*) [Zero R] [One R] (σ : V ≃ V) (u v : V) :
    permMatrix R σ u v = if σ u = v then 1 else 0 := rfl

lemma permMatrix_one (R : Type*) [Zero R] [One R] :
    permMatrix (V := V) R (1 : Equiv.Perm V) = (1 : Matrix V V R) := by
  ext u v
  by_cases huv : u = v <;> simp [Matrix.one_apply, huv]

lemma permMatrix_mul (R : Type*) [Semiring R] (σ τ : V ≃ V) :
    permMatrix R σ * permMatrix R τ = permMatrix R (σ.trans τ) := by
  ext u w
  simp only [Matrix.mul_apply, permMatrix_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (σ u)]
  · by_cases h : τ (σ u) = w <;> simp [h]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMatrix_pow (R : Type*) [Semiring R] (g : G ≃g G) :
    ∀ k : ℕ, (permMatrix R g.toEquiv) ^ k = permMatrix R (g ^ k).toEquiv
  | 0 => by
    simp only [pow_zero]
    ext u v
    by_cases huv : u = v <;> simp [Matrix.one_apply, permMatrix_apply, RelIso.one_apply, huv]
  | k + 1 => by
    rw [pow_succ, permMatrix_pow R g k, permMatrix_mul]
    ext u v
    simp only [permMatrix_apply, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
    have hcomm : (g ^ (k + 1)) u = g ((g ^ k) u) := by
      rw [pow_succ']
      rfl
    by_cases h : g ((g ^ k) u) = v <;> simp [h, hcomm]

lemma permMatrix_comm_adjMatrix (R : Type*) [CommRing R] (g : G ≃g G) :
    permMatrix R g.toEquiv * G.adjMatrix R = G.adjMatrix R * permMatrix R g.toEquiv := by
  ext u w
  simp only [Matrix.mul_apply, permMatrix_apply, SimpleGraph.adjMatrix_apply]
  rw [Finset.sum_eq_single (g u)]
  swap
  · intro v _ hv; simp [Ne.symm hv]
  swap
  · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_eq_single (g⁻¹ w)]
  swap
  · intro v _ hv
    have : g v ≠ w := fun heq => hv (by rw [← heq]; simp)
    simp [this]
  swap
  · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [RelIso.coe_fn_toEquiv, ite_true, one_mul, mul_one, RelIso.apply_inv_self]
  have hiff : G.Adj (g u) w ↔ G.Adj u (g⁻¹ w) := by
    have := g.map_rel_iff (a := u) (b := g⁻¹ w)
    simpa using this
  simp [hiff]

lemma permMatrix_mul_J (R : Type*) [CommRing R] (σ : V ≃ V) :
    permMatrix R σ * allOnesMatrix R = allOnesMatrix R := by
  ext u w
  simp only [Matrix.mul_apply, permMatrix_apply, allOnesMatrix_apply, mul_one]
  rw [Finset.sum_eq_single (σ u)]
  · simp
  · intro v _ hv; simp [Ne.symm hv]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma J_mul_permMatrix (R : Type*) [CommRing R] (σ : V ≃ V) :
    allOnesMatrix R * permMatrix R σ = allOnesMatrix R := by
  ext u w
  simp only [Matrix.mul_apply, permMatrix_apply, allOnesMatrix_apply, one_mul]
  rw [Finset.sum_eq_single (σ.symm w)]
  · simp
  · intro v _ hv
    have : σ v ≠ w := fun heq => hv (by rw [← heq]; simp)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permMatrix_trace (R : Type*) [CommRing R] (g : G ≃g G) :
    (permMatrix R g.toEquiv).trace = (fixCard g : R) := by
  simp only [Matrix.trace, Matrix.diag, permMatrix_apply, fixCard, fixSet,
    RelIso.coe_fn_toEquiv, Finset.sum_boole]

lemma permMatrix_mul_adjMatrix_trace (R : Type*) [CommRing R] (g : G ≃g G) :
    (permMatrix R g.toEquiv * G.adjMatrix R).trace = (adjImageCard g : R) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMatrix_apply,
    SimpleGraph.adjMatrix_apply, adjImageCard, RelIso.coe_fn_toEquiv]
  have hterm : ∀ u : V,
      (∑ x : V, (if g u = x then (1 : R) else 0) * if G.Adj x u then 1 else 0) =
        if G.Adj u (g u) then 1 else 0 := by
    intro u
    rw [Finset.sum_eq_single (g u)]
    · simp [SimpleGraph.adj_comm]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm, Finset.sum_boole]

/-- Spectral idempotents `E₀`, `E_r`, `E_s` of `srg(85, 42, 20, 21)` over `ℂ`,
via the signed Seidel matrix `B = 2A + I - J` satisfying `B^2 = 85 (I - E₀)`. -/
noncomputable def seidelB (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℂ :=
  (2 : ℂ) • G.adjMatrix ℂ + 1 - allOnesMatrix ℂ

noncomputable def projE0 : Matrix V V ℂ :=
  ((85 : ℂ)⁻¹) • allOnesMatrix ℂ

noncomputable def projEr (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix V V ℂ) - projE0) +
    ((2 * (Real.sqrt 85 : ℂ))⁻¹) • seidelB G

noncomputable def projEs (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix V V ℂ) - projE0) -
    ((2 * (Real.sqrt 85 : ℂ))⁻¹) • seidelB G

lemma sqrt85_sq : ((Real.sqrt 85 : ℂ)) ^ 2 = (85 : ℂ) := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 85)

lemma sqrt85_ne_zero : ((Real.sqrt 85 : ℂ)) ≠ 0 := by
  intro h
  have hsq := sqrt85_sq
  rw [h] at hsq
  norm_num at hsq

lemma projE0_sq (hG : G.IsSRGWith 85 42 20 21) :
    projE0 (V := V) * projE0 = projE0 := by
  simp only [projE0, Matrix.smul_mul, Matrix.mul_smul, srg85_J_mul_J ℂ hG, smul_smul]
  congr 1
  norm_num

lemma seidelB_mul_J (hG : G.IsSRGWith 85 42 20 21) :
    seidelB G * allOnesMatrix ℂ = 0 := by
  simp only [seidelB, sub_mul, add_mul, Matrix.smul_mul, one_mul,
    srg85_adjMatrix_mul_J ℂ hG, srg85_J_mul_J ℂ hG, smul_smul]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Matrix.zero_apply]
  norm_num

lemma J_mul_seidelB (hG : G.IsSRGWith 85 42 20 21) :
    allOnesMatrix ℂ * seidelB G = 0 := by
  simp only [seidelB, mul_sub, mul_add, Matrix.mul_smul, mul_one,
    srg85_J_mul_adjMatrix ℂ hG, srg85_J_mul_J ℂ hG, smul_smul]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Matrix.zero_apply]
  norm_num

lemma seidelB_mul_projE0 (hG : G.IsSRGWith 85 42 20 21) :
    seidelB G * projE0 = 0 := by
  simp [projE0, seidelB_mul_J hG]

lemma projE0_mul_seidelB (hG : G.IsSRGWith 85 42 20 21) :
    projE0 * seidelB G = 0 := by
  simp [projE0, J_mul_seidelB hG]

lemma seidelB_sq (hG : G.IsSRGWith 85 42 20 21) :
    seidelB G * seidelB G = (85 : ℂ) • ((1 : Matrix V V ℂ) - projE0) := by
  have hAsq : G.adjMatrix ℂ * G.adjMatrix ℂ =
      (21 : ℂ) • (1 : Matrix V V ℂ) - G.adjMatrix ℂ + (21 : ℂ) • allOnesMatrix ℂ := by
    have h := srg85_adjMatrix_sq ℂ hG
    rw [pow_two] at h
    ext u v
    have huv := congr_fun (congr_fun h u) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at huv ⊢
    linear_combination huv
  have hAJ := srg85_adjMatrix_mul_J ℂ hG
  have hJA := srg85_J_mul_adjMatrix ℂ hG
  have hJJ := srg85_J_mul_J ℂ hG
  simp only [seidelB, projE0, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, hAsq, hAJ, hJA, hJJ, smul_smul]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma projEr_sq (hG : G.IsSRGWith 85 42 20 21) :
    projEr G * projEr G = projEr G := by
  have hE0sq := projE0_sq hG
  have h1E0sq : ((1 : Matrix V V ℂ) - projE0) * (1 - projE0) = 1 - projE0 := by
    simp [sub_mul, mul_sub, hE0sq]
  have hBE0 := seidelB_mul_projE0 hG
  have hE0B := projE0_mul_seidelB hG
  have hB1 : seidelB G * (1 - projE0) = seidelB G := by simp [mul_sub, hBE0]
  have h1B : (1 - projE0) * seidelB G = seidelB G := by simp [sub_mul, hE0B]
  have hBsq := seidelB_sq hG
  simp only [projEr, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    h1E0sq, hB1, h1B, hBsq, smul_smul]
  have hs := sqrt85_sq
  have hne := sqrt85_ne_zero
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hne]
  linear_combination -((1 - projE0 (V := V)) u v) * hs

lemma projEr_comm_permMatrix (g : G ≃g G) :
    permMatrix ℂ g.toEquiv * projEr G = projEr G * permMatrix ℂ g.toEquiv := by
  have hPA := permMatrix_comm_adjMatrix ℂ g
  have hPJ := permMatrix_mul_J ℂ g.toEquiv
  have hJP := J_mul_permMatrix ℂ g.toEquiv
  have hPE0 : permMatrix ℂ g.toEquiv * projE0 = projE0 * permMatrix ℂ g.toEquiv := by
    simp [projE0, hPJ, hJP]
  have hPB : permMatrix ℂ g.toEquiv * seidelB G = seidelB G * permMatrix ℂ g.toEquiv := by
    simp only [seidelB, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, hPA, hPJ, hJP]
  simp only [projEr, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    mul_one, one_mul, hPE0, hPB]

/-- Exact spectral decomposition & eigenvalue multiplicities `(1, 42, 42)` for `srg(85,42,20,21)`. -/
theorem srg85_spectral_decomp (hG : G.IsSRGWith 85 42 20 21) :
    projE0 (V := V) + projEr G + projEs G = 1 ∧
    (projE0 (V := V)).trace = 1 ∧
    (projEr G).trace = 42 ∧
    (projEs G).trace = 42 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u v
    simp only [projEr, projEs, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [projE0, Matrix.trace_smul, smul_eq_mul, srg85_J_trace ℂ hG]
    norm_num
  · simp only [projEr, seidelB, projE0, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, hG.card, srg85_adjMatrix_trace ℂ, srg85_J_trace ℂ hG]
    norm_num
  · simp only [projEs, seidelB, projE0, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, hG.card, srg85_adjMatrix_trace ℂ, srg85_J_trace ℂ hG]
    norm_num

/-- Exact trace of `P_g * E_r` in terms of `fixCard g` and `adjImageCard g`. -/
lemma permMatrix_mul_projEr_trace (hG : G.IsSRGWith 85 42 20 21) (g : G ≃g G) :
    (permMatrix ℂ g.toEquiv * projEr G).trace =
      ((fixCard g : ℂ) - 1) / 2 +
        (2 * (adjImageCard g : ℂ) + (fixCard g : ℂ) - 85) / (2 * (Real.sqrt 85 : ℂ)) := by
  have hPJ := permMatrix_mul_J ℂ g.toEquiv
  have hP := permMatrix_trace ℂ g
  have hPA := permMatrix_mul_adjMatrix_trace ℂ g
  have hJ := srg85_J_trace ℂ hG
  have hPE0 : (permMatrix ℂ g.toEquiv * projE0).trace = 1 := by
    simp only [projE0, Matrix.mul_smul, hPJ, Matrix.trace_smul, smul_eq_mul, hJ]
    norm_num
  have hPB : (permMatrix ℂ g.toEquiv * seidelB G).trace =
      2 * (adjImageCard g : ℂ) + (fixCard g : ℂ) - 85 := by
    simp only [seidelB, mul_sub, mul_add, Matrix.mul_smul, mul_one, hPJ,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hPA, hP, hJ]
  simp only [projEr, mul_add, Matrix.mul_smul, mul_sub, mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, hP, hPE0, hPB]
  ring

/-- Every root of `M.charpoly` is an eigenvalue of `M`, hence satisfies any polynomial
annihilating `M`. -/
lemma charpoly_root_pow_eq_of_matrix_pow_eq {M : Matrix V V ℂ} {k m : ℕ}
    (hM : M ^ k = M ^ m) {μ : ℂ} (hμ : M.charpoly.IsRoot μ) :
    μ ^ k = μ ^ m := by
  have hdet : (Matrix.scalar V μ - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hμ
  obtain ⟨v, hv0, hvv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : M *ᵥ v = μ • v := by
    have h1 : (Matrix.scalar V μ) *ᵥ v - M *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hvv
    have h2 : (Matrix.scalar V μ) *ᵥ v = μ • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [h2] at h1
    exact (sub_eq_zero.mp h1).symm
  have hpow : ∀ r : ℕ, (M ^ r) *ᵥ v = μ ^ r • v := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, ← pow_succ]
  have heq : μ ^ k • v = μ ^ m • v := by
    rw [← hpow k, ← hpow m, hM]
  have hsub : (μ ^ k - μ ^ m) • v = 0 := by rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact (hv0 h0).elim

/-- If every element of a multiset of complex numbers is `0` or an `n`-th root of unity,
then its sum lies in `ℤ[ζ_n]`. -/
lemma multiset_sum_mem_int_poly_eval {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (s : Multiset ℂ) (hs : ∀ μ ∈ s, μ = 0 ∨ μ ^ n = 1) :
    ∃ P : ℤ[X], s.sum = Polynomial.aeval ζ P := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    obtain ⟨Pt, hPt⟩ := ih (fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
    rcases ha with rfl | hpow
    · exact ⟨Pt, by simp [hPt]⟩
    · have : NeZero n := ⟨hn.ne'⟩
      obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hpow
      refine ⟨X ^ k + Pt, ?_⟩
      simp [hPt]

/-- If every element of a multiset of complex numbers is `0` or `1`, then its sum is a natural number. -/
lemma multiset_sum_eq_nat_of_zero_or_one (s : Multiset ℂ) (hs : ∀ μ ∈ s, μ = 0 ∨ μ = 1) :
    ∃ d : ℕ, s.sum = (d : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    obtain ⟨d, hd⟩ := ih (fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
    rcases ha with rfl | rfl
    · exact ⟨d, by simp [hd]⟩
    · exact ⟨d + 1, by simp [hd]; ring⟩

/-- Every automorphism group of a finite graph is finite. -/
lemma finite_aut (G : SimpleGraph V) : Finite (G ≃g G) :=
  Finite.of_injective (fun f : G ≃g G => (f : V → V)) DFunLike.coe_injective

/-- Every automorphism of a finite graph has finite positive order. -/
lemma orderOf_aut_pos (g : G ≃g G) : 0 < orderOf g := by
  have : Finite (G ≃g G) := finite_aut G
  exact orderOf_pos g

/-- **Theorem T8 (Trace Identity):**
For any automorphism `g` of `srg(85, 42, 20, 21)` whose order is not divisible by `85`,
`2 * #{v : v ~ g(v)} + |Fix(g)| = 85`, i.e., `#{v : v ~ g(v)} = 42 - (|Fix(g)| - 1) / 2`. -/
theorem srg85_trace_identity_T8 (hG : G.IsSRGWith 85 42 20 21) (g : G ≃g G)
    (h85 : ¬ 85 ∣ orderOf g) :
    2 * adjImageCard g + fixCard g = 85 := by
  set n := orderOf g
  have hn : 0 < n := orderOf_aut_pos g
  set P : Matrix V V ℂ := permMatrix ℂ g.toEquiv
  set E : Matrix V V ℂ := projEr G
  set M : Matrix V V ℂ := P * E
  have hPE : P * E = E * P := projEr_comm_permMatrix g
  have hE2 : E * E = E := projEr_sq hG
  have hPn : P ^ n = 1 := by
    rw [permMatrix_pow, pow_orderOf_eq_one]
    ext u v
    by_cases huv : u = v <;> simp [permMatrix_apply, Matrix.one_apply, RelIso.one_apply, huv]
  have hEpow : ∀ k : ℕ, 0 < k → E ^ k = E := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k => rw [pow_succ, ih (by omega), hE2]
  have hMpow : M ^ (n + 1) = M ^ 1 := by
    have hcomm : Commute P E := hPE
    rw [hcomm.mul_pow, pow_succ, hPn, one_mul, hEpow (n + 1) (by omega), pow_one]
  -- Every charpoly root of M is 0 or an n-th root of unity
  have hroots : ∀ μ ∈ M.charpoly.roots, μ = 0 ∨ μ ^ n = 1 := by
    intro μ hμ
    have hisroot : M.charpoly.IsRoot μ := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hμ
    have hpow := charpoly_root_pow_eq_of_matrix_pow_eq hMpow hisroot
    rw [pow_succ, pow_one] at hpow
    by_cases h0 : μ = 0
    · exact Or.inl h0
    · right
      exact mul_right_cancel₀ h0 (by simpa using hpow)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨P₀, hP₀⟩ := multiset_sum_mem_int_poly_eval hn hζ M.charpoly.roots hroots
  rw [← Matrix.trace_eq_sum_roots_charpoly M] at hP₀
  have htr := permMatrix_mul_projEr_trace hG g
  change M.trace = _ at htr
  rw [hP₀] at htr
  -- Build polynomial P_poly ∈ ℤ[X] with aeval ζ (P_poly^2 - 85 c^2) = 0
  set c : ℤ := 2 * (adjImageCard g : ℤ) + (fixCard g : ℤ) - 85
  set Q : ℤ[X] := 2 * P₀ - Polynomial.C ((fixCard g : ℤ) - 1)
  have hQ_eval : Polynomial.aeval ζ Q = (c : ℂ) / (Real.sqrt 85 : ℂ) := by
    simp only [Q, c, map_sub, map_mul, map_ofNat, map_natCast, map_one,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [htr]
    have hne := sqrt85_ne_zero
    field_simp [hne]
    ring
  set Ppoly : ℤ[X] := Polynomial.C 85 * Q
  have hroot : Polynomial.aeval ζ (Ppoly ^ 2 - Polynomial.C (85 * c ^ 2)) = 0 := by
    have hC85c : Polynomial.aeval ζ (Polynomial.C (85 * c ^ 2)) = (85 : ℂ) * (c : ℂ) ^ 2 := by
      rw [Polynomial.aeval_C]
      simp
    have hC85 : Polynomial.aeval ζ (Polynomial.C (85 : ℤ)) = (85 : ℂ) := by
      rw [Polynomial.aeval_C]
      norm_num
    rw [map_sub, map_pow, hC85c]
    simp only [Ppoly, map_mul, hC85, hQ_eval]
    have hne := sqrt85_ne_zero
    have hsq := sqrt85_sq
    field_simp [hne]
    rw [hsq]
    ring
  have hdiv : Polynomial.cyclotomic n ℤ ∣ (Ppoly ^ 2 - Polynomial.C (85 * c ^ 2)) := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hn]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) hroot
  have hc0 : c = 0 := cyclotomic_no_sqrt85 hn h85 Ppoly c hdiv
  have hc0' : (2 * (adjImageCard g : ℤ) + (fixCard g : ℤ)) = 85 := by linarith
  exact_mod_cast hc0'

/-- **Theorem T1 (Part a — Galois Parity):**
For any automorphism `g` of `srg(85, 42, 20, 21)` whose order is not divisible by `85`,
the number of fixed points `fixCard g` is ODD. -/
theorem srg85_fixCard_odd_T1 (hG : G.IsSRGWith 85 42 20 21) (g : G ≃g G)
    (h85 : ¬ 85 ∣ orderOf g) :
    Odd (fixCard g) := by
  have h := srg85_trace_identity_T8 hG g h85
  refine ⟨42 - adjImageCard g, ?_⟩
  omega

/-- Corollary of T8: exact trace of `P_g * E_r` equals `(fixCard g - 1) / 2` whenever `85 ∤ ord(g)`. -/
lemma permMatrix_mul_projEr_trace_of_not_dvd85 (hG : G.IsSRGWith 85 42 20 21) (g : G ≃g G)
    (h85 : ¬ 85 ∣ orderOf g) :
    (permMatrix ℂ g.toEquiv * projEr G).trace = ((fixCard g : ℂ) - 1) / 2 := by
  rw [permMatrix_mul_projEr_trace hG g]
  have h := srg85_trace_identity_T8 hG g h85
  have h0 : 2 * (adjImageCard g : ℂ) + (fixCard g : ℂ) - 85 = 0 := by
    have : (2 * adjImageCard g + fixCard g : ℂ) = 85 := by exact_mod_cast h
    linear_combination this
  rw [h0, zero_div, add_zero]

/-- No prime `p` is divisible by `85 = 5 * 17`. -/
lemma not_85_dvd_prime {p : ℕ} (hp : p.Prime) : ¬ 85 ∣ p := by
  intro h
  have h5 : 5 ∣ p := dvd_trans (by decide : 5 ∣ 85) h
  have h17 : 17 ∣ p := dvd_trans (by decide : 17 ∣ 85) h
  have hp5 : p = 5 := (hp.eq_one_or_self_of_dvd 5 h5).resolve_left (by decide) |>.symm
  subst hp5
  exact (by decide : ¬ 17 ∣ 5) h17

/-- For an element `g` of prime order `p` and `1 ≤ k < p`, `orderOf (g ^ k) = p` and
`fixSet (g ^ k) = fixSet g`. -/
lemma prime_order_pow_props {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    orderOf (g ^ k) = p ∧ fixSet (g ^ k) = fixSet g := by
  have : Finite (G ≃g G) := finite_aut G
  have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)
  have hordk : orderOf (g ^ k) = p := by
    rw [orderOf_pow, hord, hcop.gcd_eq_one, Nat.div_one]
  refine ⟨hordk, ?_⟩
  ext v
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hgk
    -- Find u with k * u ≡ 1 [MOD p]
    obtain ⟨u, hu⟩ : ∃ u : ℕ, k * u % p = 1 := by
      refine ⟨(k : ZMod p)⁻¹.val, ?_⟩
      have : Fact p.Prime := ⟨hp⟩
      have hk_ne : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hk0 hkp
      have hmul : ((k * (k : ZMod p)⁻¹.val : ℕ) : ZMod p) = 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hk_ne]
      have h1 : (k * (k : ZMod p)⁻¹.val) % p = 1 % p :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by simpa using hmul)
      rwa [Nat.mod_eq_of_lt hp.one_lt] at h1
    have hfix_pow : ∀ r : ℕ, ((g ^ k) ^ r) v = v := by
      intro r
      induction r with
      | zero => simp [RelIso.one_apply]
      | succ r ih =>
        rw [pow_succ', RelIso.mul_apply, ih, hgk]
    have hku := hfix_pow u
    rw [← pow_mul] at hku
    have hmod : g ^ (k * u) = g ^ ((k * u) % p) := by
      rw [← hord, pow_eq_pow_iff_modEq]
      exact (Nat.mod_modEq (k * u) (orderOf g)).symm
    rw [hmod, hu, pow_one] at hku
    exact hku
  · intro hg
    induction k with
    | zero => simp [RelIso.one_apply]
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply]
      by_cases hk' : k = 0
      · subst hk'; simpa [RelIso.one_apply] using hg
      · have := ih (by omega) (by omega)
        -- Actually simpler: prove directly for all r!
        clear this
        have hall : ∀ r : ℕ, (g ^ r) v = v := by
          intro r
          induction r with
          | zero => simp [RelIso.one_apply]
          | succ r ihr => rw [pow_succ', RelIso.mul_apply, ihr, hg]
        rw [hall k, hg]

/-- **Theorem T1 (Part b — Even Number of `p`-Cycles for Prime Order `p`):**
For any automorphism `g` of `srg(85, 42, 20, 21)` of prime order `p`,
if `fixCard g + p * m = 85`, then `Odd (fixCard g)` and `Even m`. -/
theorem srg85_prime_order_even_cycles_T1 (hG : G.IsSRGWith 85 42 20 21)
    {g : G ≃g G} {p m : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    (hm : fixCard g + p * m = 85) :
    Odd (fixCard g) ∧ Even m := by
  have h85 : ¬ 85 ∣ orderOf g := by rw [hord]; exact not_85_dvd_prime hp
  have hf_odd : Odd (fixCard g) := srg85_fixCard_odd_T1 hG g h85
  refine ⟨hf_odd, ?_⟩
  set P : Matrix V V ℂ := permMatrix ℂ g.toEquiv
  set E : Matrix V V ℂ := projEr G
  have hPE : P * E = E * P := projEr_comm_permMatrix g
  have hE2 : E * E = E := projEr_sq hG
  have hPp : P ^ p = 1 := by
    rw [permMatrix_pow, ← hord, pow_orderOf_eq_one]
    ext u v
    by_cases huv : u = v <;> simp [permMatrix_apply, Matrix.one_apply, RelIso.one_apply, huv]
  -- Averaging projection `Avg = (1/p) * ∑_{k<p} P^k` satisfies `Avg^2 = Avg`
  set S : Matrix V V ℂ := ∑ k ∈ Finset.range p, P ^ k
  have hPS : ∀ j : ℕ, P ^ j * S = S := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => (j + k) % p) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_range.mp hk₁
      have h2 := Finset.mem_range.mp hk₂
      have hmod : (j + k₁) ≡ (j + k₂) [MOD p] := heq
      have hkmod : k₁ ≡ k₂ [MOD p] := Nat.ModEq.add_left_cancel' j hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hkmod
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      refine ⟨(r + p - j % p) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
      have hjm : j % p < p := Nat.mod_lt j hp.pos
      have h1 : (j + (r + p - j % p) % p) % p = (j % p + (r + p - j % p)) % p := by
        simp [Nat.add_mod]
      rw [h1]
      have h2 : j % p + (r + p - j % p) = r + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr']
    · intro k _
      rw [← pow_add]
      have hdiv : j + k = p * ((j + k) / p) + (j + k) % p := (Nat.div_add_mod (j + k) p).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hPp, one_pow, one_mul]
  have hS2 : S * S = (p : ℂ) • S := by
    calc
      S * S = ∑ j ∈ Finset.range p, P ^ j * S := Finset.sum_mul _ _ _
      _ = ∑ _j ∈ Finset.range p, S := Finset.sum_congr rfl (fun j _ => hPS j)
      _ = (p : ℂ) • S := by
        rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hSE : S * E = E * S := by
    simp only [S, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => (Commute.pow_left hPE k).eq)
  set Q : Matrix V V ℂ := ((p : ℂ)⁻¹ • S) * E
  have hQ2 : Q ^ 2 = Q ^ 1 := by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [pow_two, pow_one]
    calc
      (((p : ℂ)⁻¹ • S) * E) * (((p : ℂ)⁻¹ • S) * E)
          = ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) • ((S * E) * (S * E)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) • ((S * S) * (E * E)) := by
            congr 1
            calc
              S * E * (S * E) = S * (E * S) * E := by simp [Matrix.mul_assoc]
              _ = S * (S * E) * E := by rw [← hSE]
              _ = (S * S) * (E * E) := by simp [Matrix.mul_assoc]
      _ = ((p : ℂ)⁻¹ * (p : ℂ)⁻¹ * (p : ℂ)) • (S * E) := by
            rw [hS2, hE2, Matrix.smul_mul, smul_smul]
      _ = Q := by
            simp only [Q, Matrix.smul_mul]
            congr 1
            field_simp [hp0]
  -- Therefore Q.trace is a natural number d
  have hQroots : ∀ μ ∈ Q.charpoly.roots, μ = 0 ∨ μ = 1 := by
    intro μ hμ
    have hisroot : Q.charpoly.IsRoot μ := (Polynomial.mem_roots Q.charpoly_monic.ne_zero).mp hμ
    have hpow := charpoly_root_pow_eq_of_matrix_pow_eq hQ2 hisroot
    rw [pow_two, pow_one] at hpow
    have hfac : μ * (μ - 1) = 0 := by linear_combination hpow
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  obtain ⟨d, hd⟩ := multiset_sum_eq_nat_of_zero_or_one Q.charpoly.roots hQroots
  rw [← Matrix.trace_eq_sum_roots_charpoly Q] at hd
  -- Compute Q.trace explicitly
  have hQtr : Q.trace = ((p : ℂ)⁻¹) * (42 + ((p - 1 : ℕ) : ℂ) * (((fixCard g : ℂ) - 1) / 2)) := by
    simp only [Q, S, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
      Matrix.trace_sum]
    congr 1
    have hsplit : Finset.range p = insert 0 ((Finset.range p).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr hp.pos)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have h0term : (P ^ 0 * E).trace = 42 := by
      rw [pow_zero, one_mul]
      exact (srg85_spectral_decomp hG).2.2.1
    rw [h0term]
    congr 1
    have hrest : ∀ k ∈ (Finset.range p).erase 0, (P ^ k * E).trace = ((fixCard g : ℂ) - 1) / 2 := by
      intro k hk
      have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hkp : k < p := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      have ⟨hordk, hfixk⟩ := prime_order_pow_props hp hord (Nat.pos_of_ne_zero hkne) hkp
      have h85k : ¬ 85 ∣ orderOf (g ^ k) := by rw [hordk]; exact not_85_dvd_prime hp
      rw [permMatrix_pow, permMatrix_mul_projEr_trace_of_not_dvd85 hG (g ^ k) h85k]
      simp only [fixCard, hfixk]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range,
      nsmul_eq_mul]
  rw [hQtr] at hd
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hEqC : (2 * p * d : ℂ) = 84 + ((p - 1 : ℕ) : ℂ) * ((fixCard g : ℂ) - 1) := by
    have h1 := congr_arg (fun z => (2 : ℂ) * (p : ℂ) * z) hd
    field_simp [hp0] at h1
    linear_combination -h1
  have h1le_f : 1 ≤ fixCard g := by
    obtain ⟨t, ht⟩ := hf_odd; omega
  have h1le_p : 1 ≤ p := hp.one_le
  have hEqN : 2 * p * d = 84 + (p - 1) * (fixCard g - 1) := by
    have hEqC' : ((2 * p * d : ℕ) : ℂ) = ((84 + (p - 1) * (fixCard g - 1) : ℕ) : ℂ) := by
      push_cast [Nat.cast_sub h1le_f]
      exact hEqC
    exact_mod_cast hEqC'
  have hEq2 : p * (2 * d) = p * (m + (fixCard g - 1)) := by
    have h1 : 84 + (p - 1) * (fixCard g - 1) = (85 - fixCard g) + p * (fixCard g - 1) := by
      have : (p - 1) * (fixCard g - 1) + (fixCard g - 1) = p * (fixCard g - 1) := by
        cases p with
        | zero => omega
        | succ p' => simp [add_mul]
      omega
    have h2 : 85 - fixCard g = p * m := by omega
    rw [h1, h2] at hEqN
    linarith
  have hEq3 : 2 * d = m + (fixCard g - 1) := Nat.eq_of_mul_eq_mul_left hp.pos hEq2
  obtain ⟨t, ht⟩ := hf_odd
  refine ⟨d - t, ?_⟩
  omega

end SpectralAndT1T8

section OrbitsAndT3T4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The `⟨g⟩`-orbit of a vertex `x` under an automorphism `g` of order `p`. -/
def gOrbit (g : G ≃g G) (p : ℕ) (x : V) : Finset V :=
  (Finset.range p).image (fun k => (g ^ k) x)

/-- The set of all non-fixed `⟨g⟩`-orbits on `V`. -/
def nonFixOrbits (g : G ≃g G) (p : ℕ) : Finset (Finset V) :=
  (Finset.univ \ fixSet g).image (gOrbit g p)

lemma mem_gOrbit_self {g : G ≃g G} {p : ℕ} (hp : 0 < p) (x : V) :
    x ∈ gOrbit g p x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp [RelIso.one_apply]⟩

lemma gOrbit_closed {g : G ≃g G} {p : ℕ} (hord : orderOf g = p) (hp : 0 < p) (x : V) :
    ∀ y ∈ gOrbit g p x, g y ∈ gOrbit g p x := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨(k + 1) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
  have hmod : g ^ ((k + 1) % p) = g ^ (k + 1) := by
    rw [← hord, pow_eq_pow_iff_modEq]
    exact Nat.mod_modEq (k + 1) (orderOf g)
  rw [hmod, pow_succ', RelIso.mul_apply]

lemma gOrbit_pow_mem {g : G ≃g G} {p : ℕ} (hord : orderOf g = p) (hp : 0 < p) (x : V)
    {y : V} (hy : y ∈ gOrbit g p x) : ∀ r : ℕ, (g ^ r) y ∈ gOrbit g p x := by
  intro r
  induction r with
  | zero => simpa [RelIso.one_apply] using hy
  | succ r ih =>
    rw [pow_succ', RelIso.mul_apply]
    exact gOrbit_closed hord hp x _ ih

lemma gOrbit_not_mem_fixSet {g : G ≃g G} {p : ℕ} (_hp : p.Prime) (_hord : orderOf g = p)
    {x : V} (hx : x ∉ fixSet g) : Disjoint (gOrbit g p x) (fixSet g) := by
  rw [Finset.disjoint_left]
  intro y hy hfix
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfix hx
  have h1 : (g ^ k) (g x) = (g ^ k) x := by
    have hcomm : g * g ^ k = g ^ k * g := (Commute.pow_right rfl k).eq
    calc
      (g ^ k) (g x) = (g ^ k * g) x := rfl
      _ = (g * g ^ k) x := by rw [hcomm]
      _ = g ((g ^ k) x) := rfl
      _ = (g ^ k) x := hfix
  exact hx ((g ^ k).injective h1)

lemma gOrbit_card {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {x : V} (hx : x ∉ fixSet g) : (gOrbit g p x).card = p := by
  unfold gOrbit
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range p
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ < p := Finset.mem_range.mp hk₁
    have h2 : k₂ < p := Finset.mem_range.mp hk₂
    by_contra hne
    have hdiff : ∀ a b : ℕ, a < b → b < p → (g ^ a) x = (g ^ b) x → False := by
      intro a b hab hbp hab_eq
      have hd0 : 0 < b - a := by omega
      have hdp : b - a < p := by omega
      have hfixd : (g ^ (b - a)) x = x := by
        apply (g ^ a).injective
        have : g ^ a * g ^ (b - a) = g ^ b := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
        calc
          (g ^ a) ((g ^ (b - a)) x) = (g ^ a * g ^ (b - a)) x := rfl
          _ = (g ^ b) x := by rw [this]
          _ = (g ^ a) x := hab_eq.symm
      have hmem : x ∈ fixSet (g ^ (b - a)) := by simp [fixSet, hfixd]
      rw [(prime_order_pow_props hp hord hd0 hdp).2] at hmem
      exact hx hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdiff k₁ k₂ hlt h2 heq
    · exact hdiff k₂ k₁ hgt h1 heq.symm

lemma gOrbit_eq_of_mem {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {x y : V} (hx : x ∉ fixSet g) (hy : y ∈ gOrbit g p x) :
    gOrbit g p y = gOrbit g p x := by
  have hy_not_fix : y ∉ fixSet g := Finset.disjoint_left.mp (gOrbit_not_mem_fixSet hp hord hx) hy
  have hsub : gOrbit g p y ⊆ gOrbit g p x := by
    intro z hz
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    exact gOrbit_pow_mem hord hp.pos x hy r
  exact Finset.eq_of_subset_of_card_le hsub (by rw [gOrbit_card hp hord hx, gOrbit_card hp hord hy_not_fix])

lemma nonFixOrbits_props {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p) :
    (∀ O ∈ nonFixOrbits g p, O.card = p ∧ Disjoint O (fixSet g) ∧
      (∀ y ∈ O, g y ∈ O) ∧ (∀ u ∈ O, ∀ v ∈ O, ∃ k < p, (g ^ k) u = v)) ∧
    (nonFixOrbits g p : Set (Finset V)).PairwiseDisjoint id ∧
    (nonFixOrbits g p).biUnion id = Finset.univ \ fixSet g := by
  refine ⟨?_, ?_, ?_⟩
  · intro O hO
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    have hx' : x ∉ fixSet g := (Finset.mem_sdiff.mp hx).2
    refine ⟨gOrbit_card hp hord hx', gOrbit_not_mem_fixSet hp hord hx',
      gOrbit_closed hord hp.pos x, ?_⟩
    intro u hu v hv
    have hu_eq : gOrbit g p u = gOrbit g p x := gOrbit_eq_of_mem hp hord hx' hu
    rw [← hu_eq] at hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨k, Finset.mem_range.mp hk, rfl⟩
  · intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hO₂
    have h1 := gOrbit_eq_of_mem hp hord (Finset.mem_sdiff.mp hx₁).2 hz1
    have h2 := gOrbit_eq_of_mem hp hord (Finset.mem_sdiff.mp hx₂).2 hz2
    exact hne (h1.symm.trans h2)
  · ext v
    simp only [Finset.mem_biUnion, id_eq, nonFixOrbits, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨O, ⟨x, hx, rfl⟩, hv⟩
      exact Finset.disjoint_left.mp (gOrbit_not_mem_fixSet hp hord hx) hv
    · intro hv
      exact ⟨gOrbit g p v, ⟨v, hv, rfl⟩, mem_gOrbit_self hp.pos v⟩

/-- Fundamental orbit-decomposition equation for a prime-order automorphism of `srg(85,42,20,21)`:
`fixCard g + p * (nonFixOrbits g p).card = 85`, with `Odd (fixCard g)` and `Even (nonFixOrbits g p).card`. -/
theorem srg85_prime_order_orbit_decomp (hG : G.IsSRGWith 85 42 20 21)
    {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p) :
    fixCard g + p * (nonFixOrbits g p).card = 85 ∧
    Odd (fixCard g) ∧
    Even (nonFixOrbits g p).card ∧
    2 ≤ (nonFixOrbits g p).card := by
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp hord
  have hcard_sdiff : (Finset.univ \ fixSet g).card = p * (nonFixOrbits g p).card := by
    rw [← hbiU, Finset.card_biUnion hpw]
    have hsum : ∑ O ∈ nonFixOrbits g p, (id O).card = ∑ _O ∈ nonFixOrbits g p, p :=
      Finset.sum_congr rfl (fun O hO => (hprops O hO).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have htot : fixCard g + p * (nonFixOrbits g p).card = 85 := by
    have hsub : fixSet g ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, hG.card, hcard_sdiff] at hs
    change p * (nonFixOrbits g p).card + fixCard g = 85 at hs
    omega
  have ⟨hodd, heven⟩ := srg85_prime_order_even_cycles_T1 hG hp hord htot
  have hm_ge2 : 2 ≤ (nonFixOrbits g p).card := by
    have hgne : g ≠ 1 := by
      intro h1; subst h1; simp at hord; exact hp.ne_one hord.symm
    have hle41 := srg85_fixCard_le_41_T2 hG g hgne
    have hpm_pos : 0 < p * (nonFixOrbits g p).card := by omega
    have hm_pos : 0 < (nonFixOrbits g p).card := Nat.pos_of_mul_pos_left hpm_pos
    obtain ⟨t, ht⟩ := heven
    omega
  exact ⟨htot, hodd, heven, hm_ge2⟩

/-- Invariance of neighbor counts from vertices in `O₁` to an orbit `O₂`. -/
lemma orbit_neighbor_card_const {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {O₁ O₂ : Finset V} (hO₁ : O₁ ∈ nonFixOrbits g p) (hO₂ : O₂ ∈ nonFixOrbits g p)
    {u v : V} (hu : u ∈ O₁) (hv : v ∈ O₁) :
    (G.neighborFinset u ∩ O₂).card = (G.neighborFinset v ∩ O₂).card := by
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp hord
  obtain ⟨k, _, rfl⟩ := (hprops O₁ hO₁).2.2.2 u hu v hv
  have hclosed2 : ∀ w ∈ O₂, (g ^ k) w ∈ O₂ := by
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    intro w hw; exact gOrbit_pow_mem hord hp.pos x₂ hw k
  have hclosed2_inv : ∀ w ∈ O₂, (g ^ (p - k % p)) w ∈ O₂ := by
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    intro w hw; exact gOrbit_pow_mem hord hp.pos x₂ hw (p - k % p)
  refine Finset.card_bij (fun w _ => (g ^ k) w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw ⊢
    exact ⟨((g ^ k).map_rel_iff).mpr hw.1, hclosed2 w hw.2⟩
  · intro w₁ _ w₂ _ heq; exact (g ^ k).injective heq
  · intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    refine ⟨(g ^ (p - k % p)) w, ?_, ?_⟩
    · have hpow_eq : (g ^ k) ((g ^ (p - k % p)) w) = w := by
        have h1 : g ^ k * g ^ (p - k % p) = 1 := by
          rw [← pow_add, ← hord, orderOf_dvd_iff_pow_eq_one.mp]
          rw [hord]
          have hmod : k % p ≤ p := le_of_lt (Nat.mod_lt k hp.pos)
          have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
          refine ⟨k / p + 1, ?_⟩
          rw [mul_add, mul_one]
          omega
        change (g ^ k * g ^ (p - k % p)) w = w
        rw [h1]; rfl
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      refine ⟨?_, hclosed2_inv w hw.2⟩
      have hadj := hw.1
      rw [← hpow_eq] at hadj
      exact ((g ^ k).map_rel_iff).mp hadj
    · have h1 : g ^ k * g ^ (p - k % p) = 1 := by
        rw [← pow_add, ← hord, orderOf_dvd_iff_pow_eq_one.mp]
        rw [hord]
        have hmod : k % p ≤ p := le_of_lt (Nat.mod_lt k hp.pos)
        have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
        refine ⟨k / p + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      change (g ^ k * g ^ (p - k % p)) w = w
      rw [h1]; rfl

/-- Bi-regularity between two equal-sized `p`-orbits: `|N(u) ∩ O₂| = |N(v) ∩ O₁|`. -/
lemma orbit_neighbor_card_symm {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {O₁ O₂ : Finset V} (hO₁ : O₁ ∈ nonFixOrbits g p) (hO₂ : O₂ ∈ nonFixOrbits g p)
    {u v : V} (hu : u ∈ O₁) (hv : v ∈ O₂) :
    (G.neighborFinset u ∩ O₂).card = (G.neighborFinset v ∩ O₁).card := by
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp hord
  have h1 : ∑ x ∈ O₁, (G.neighborFinset x ∩ O₂).card =
      ∑ y ∈ O₂, (G.neighborFinset y ∩ O₁).card := by
    calc
      ∑ x ∈ O₁, (G.neighborFinset x ∩ O₂).card
          = ∑ x ∈ O₁, ∑ y ∈ O₂, if G.Adj x y then 1 else 0 := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp only [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext y
            simp [SimpleGraph.mem_neighborFinset, and_comm]
      _ = ∑ y ∈ O₂, ∑ x ∈ O₁, if G.Adj y x then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
            simp [SimpleGraph.adj_comm]
      _ = ∑ y ∈ O₂, (G.neighborFinset y ∩ O₁).card := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            simp only [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext x
            simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hL : ∑ x ∈ O₁, (G.neighborFinset x ∩ O₂).card = p * (G.neighborFinset u ∩ O₂).card := by
    rw [Finset.sum_congr rfl (fun x hx => orbit_neighbor_card_const hp hord hO₁ hO₂ hx hu),
      Finset.sum_const, (hprops O₁ hO₁).1, smul_eq_mul]
  have hR : ∑ y ∈ O₂, (G.neighborFinset y ∩ O₁).card = p * (G.neighborFinset v ∩ O₁).card := by
    rw [Finset.sum_congr rfl (fun y hy => orbit_neighbor_card_const hp hord hO₂ hO₁ hy hv),
      Finset.sum_const, (hprops O₂ hO₂).1, smul_eq_mul]
  rw [hL, hR] at h1
  exact Nat.eq_of_mul_eq_mul_left hp.pos h1

/-- A fixed vertex `z ∈ fixSet g` is adjacent either to ALL vertices of a `p`-orbit `O`
or to NONE of them. -/
lemma fix_adj_orbit_all_or_none {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {z : V} (hz : z ∈ fixSet g) {O : Finset V} (hO : O ∈ nonFixOrbits g p)
    {x : V} (hx : x ∈ O) :
    (G.Adj z x → O ⊆ G.neighborFinset z) ∧ (¬ G.Adj z x → Disjoint O (G.neighborFinset z)) := by
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp hord
  have hgz : g z = z := (Finset.mem_filter.mp hz).2
  have hgpowz : ∀ k : ℕ, (g ^ k) z = z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hgz]
  constructor
  · intro hadj y hy
    obtain ⟨k, _, rfl⟩ := (hprops O hO).2.2.2 x hx y hy
    rw [SimpleGraph.mem_neighborFinset]
    have := ((g ^ k).map_rel_iff (a := z) (b := x)).mpr hadj
    rwa [hgpowz k] at this
  · intro hnadj
    rw [Finset.disjoint_left]
    intro y hy hny
    obtain ⟨k, _, rfl⟩ := (hprops O hO).2.2.2 x hx y hy
    rw [SimpleGraph.mem_neighborFinset] at hny
    have hny' : G.Adj ((g ^ k) z) ((g ^ k) x) := by rwa [hgpowz k]
    exact hnadj (((g ^ k).map_rel_iff (a := z) (b := x)).mp hny')

/-- **Theorem T3 (Exact Non-Fixed Orbit Prototype Equations):**
For any prime-order automorphism `g` (`orderOf g = p`), any non-fixed orbit `Oₐ`, and any `x ∈ Oₐ`,
setting `e = |N(x) ∩ Fix(g)|` and `q(O) = |N(x) ∩ O|`:
1. `e + ∑_{O} q(O) = 42`
2. `p * e + q(Oₐ) + ∑_{O} q(O)^2 = 21 + 21 * p`. -/
theorem srg85_orbit_prototype_eqs (hG : G.IsSRGWith 85 42 20 21)
    {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {Oₐ : Finset V} (hOₐ : Oₐ ∈ nonFixOrbits g p) {x : V} (hx : x ∈ Oₐ) :
    (G.neighborFinset x ∩ fixSet g).card +
      ∑ O ∈ nonFixOrbits g p, (G.neighborFinset x ∩ O).card = 42 ∧
    p * (G.neighborFinset x ∩ fixSet g).card + (G.neighborFinset x ∩ Oₐ).card +
      ∑ O ∈ nonFixOrbits g p, ((G.neighborFinset x ∩ O).card) ^ 2 = 21 + 21 * p := by
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp hord
  -- Partition of N(x) into N(x) ∩ fixSet g and ⋃_{O} (N(x) ∩ O)
  have hpart : ∀ (f : V → ℕ),
      ∑ z ∈ G.neighborFinset x, f z =
        (∑ z ∈ G.neighborFinset x ∩ fixSet g, f z) +
          ∑ O ∈ nonFixOrbits g p, ∑ z ∈ G.neighborFinset x ∩ O, f z := by
    intro f
    have hdisj_top : Disjoint (G.neighborFinset x ∩ fixSet g)
        ((nonFixOrbits g p).biUnion (fun O => G.neighborFinset x ∩ O)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_biUnion] at hz2
      obtain ⟨O, hO, hzO⟩ := hz2
      exact Finset.disjoint_left.mp (hprops O hO).2.1 (Finset.mem_inter.mp hzO).2
        (Finset.mem_inter.mp hz1).2
    have hunion : G.neighborFinset x = (G.neighborFinset x ∩ fixSet g) ∪
        (nonFixOrbits g p).biUnion (fun O => G.neighborFinset x ∩ O) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · intro hz
        by_cases hzf : z ∈ fixSet g
        · exact Or.inl ⟨hz, hzf⟩
        · right
          have hzs : z ∈ Finset.univ \ fixSet g := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzf⟩
          rw [← hbiU, Finset.mem_biUnion] at hzs
          obtain ⟨O, hO, hzO⟩ := hzs
          exact ⟨O, hO, hz, hzO⟩
      · rintro (⟨hz, _⟩ | ⟨_, _, hz, _⟩) <;> exact hz
    have hpw' : (nonFixOrbits g p : Set (Finset V)).PairwiseDisjoint
        (fun O => G.neighborFinset x ∩ O) := by
      intro O₁ hO₁ O₂ hO₂ hne
      exact (hpw hO₁ hO₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj_top, Finset.sum_biUnion hpw']
  -- Equation 1: f z = 1
  have hEq1 : (G.neighborFinset x ∩ fixSet g).card +
      ∑ O ∈ nonFixOrbits g p, (G.neighborFinset x ∩ O).card = 42 := by
    have h1 := hpart (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree, hG.regular x] at h1
    exact h1.symm
  -- Equation 2: double-count ∑_{y ∈ Oₐ} |N(x) ∩ N(y)|
  have hDC_eq : ∑ y ∈ Oₐ, (G.neighborFinset x ∩ G.neighborFinset y).card =
      ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ Oₐ).card := by
    calc
      ∑ y ∈ Oₐ, (G.neighborFinset x ∩ G.neighborFinset y).card
          = ∑ y ∈ Oₐ, ∑ z ∈ G.neighborFinset x, if G.Adj y z then 1 else 0 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            simp only [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext z
            simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ z ∈ G.neighborFinset x, ∑ y ∈ Oₐ, if G.Adj z y then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
            simp [SimpleGraph.adj_comm]
      _ = ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ Oₐ).card := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            simp only [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext y
            simp [SimpleGraph.mem_neighborFinset, and_comm]
  -- Evaluate LHS of double count by splitting y ∈ Oₐ into {x}, N(x) ∩ Oₐ, rest
  have hLHS : ∑ y ∈ Oₐ, (G.neighborFinset x ∩ G.neighborFinset y).card +
      (G.neighborFinset x ∩ Oₐ).card = 21 + 21 * p := by
    have hterm : ∀ y ∈ Oₐ, (G.neighborFinset x ∩ G.neighborFinset y).card +
        (if G.Adj x y then 1 else 0) = if y = x then 42 else 21 := by
      intro y _
      by_cases hyx : y = x
      · subst hyx
        simp [SimpleGraph.irrefl, SimpleGraph.card_neighborFinset_eq_degree, hG.regular y]
      · simp only [hyx, ite_false]
        have hcn : (G.neighborFinset x ∩ G.neighborFinset y).card =
            Fintype.card (G.commonNeighbors x y) :=
          card_inter_neighborFinset_eq_commonNeighbors x y
        rw [hcn]
        by_cases hadj : G.Adj x y
        · simp [hadj, hG.of_adj x y hadj]
        · simp [hadj, hG.of_not_adj (Ne.symm hyx) hadj]
    have hsum := Finset.sum_congr rfl hterm
    rw [Finset.sum_add_distrib] at hsum
    have hqa : (∑ y ∈ Oₐ, if G.Adj x y then 1 else 0) = (G.neighborFinset x ∩ Oₐ).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hsum_rhs : (∑ y ∈ Oₐ, if y = x then 42 else 21) = 21 + 21 * p := by
      have hsplit : Oₐ = insert x (Oₐ.erase x) := (Finset.insert_erase hx).symm
      conv_lhs => rw [hsplit]
      rw [Finset.sum_insert (Finset.notMem_erase x Oₐ)]
      simp only [ite_true]
      have hrest : ∑ y ∈ Oₐ.erase x, (if y = x then 42 else 21) = ∑ _y ∈ Oₐ.erase x, 21 :=
        Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_erase.mp hy).1])
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hx, (hprops Oₐ hOₐ).1, smul_eq_mul]
      have hp1 : 1 ≤ p := hp.one_le
      omega
    rw [hqa, hsum_rhs] at hsum
    exact hsum
  -- Evaluate RHS of double count using hpart
  have hRHS : ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ Oₐ).card =
      p * (G.neighborFinset x ∩ fixSet g).card +
        ∑ O ∈ nonFixOrbits g p, ((G.neighborFinset x ∩ O).card) ^ 2 := by
    rw [hpart (fun z => (G.neighborFinset z ∩ Oₐ).card)]
    congr 1
    · have hfix : ∀ z ∈ G.neighborFinset x ∩ fixSet g, (G.neighborFinset z ∩ Oₐ).card = p := by
        intro z hz
        obtain ⟨hzx, hzf⟩ := Finset.mem_inter.mp hz
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] at hzx
        have hsub := (fix_adj_orbit_all_or_none hp hord hzf hOₐ hx).1 hzx
        rw [Finset.inter_eq_right.mpr hsub, (hprops Oₐ hOₐ).1]
      rw [Finset.sum_congr rfl hfix, Finset.sum_const, smul_eq_mul, mul_comm]
    · refine Finset.sum_congr rfl (fun O hO => ?_)
      have hconst : ∀ z ∈ G.neighborFinset x ∩ O,
          (G.neighborFinset z ∩ Oₐ).card = (G.neighborFinset x ∩ O).card := by
        intro z hz
        exact (orbit_neighbor_card_symm hp hord hOₐ hO hx (Finset.mem_inter.mp hz).2).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sq]
  rw [hDC_eq, hRHS] at hLHS
  exact ⟨hEq1, by omega⟩

/-- **Universal Odd-Prime Inequality for `srg(85, 42, 20, 21)`:**
For EVERY odd prime `p` and EVERY `g : G ≃g G` of order `p`,
the fixed-point count `f` and orbit count `m` satisfy `f + 1 ≤ m`.
(Proof: summing `(q_b - k)(q_b - k - 1) ≥ 0` with `p = 2k + 1` eliminates `e` identically!) -/
theorem srg85_odd_prime_fix_lt_orbits (hG : G.IsSRGWith 85 42 20 21)
    {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hord : orderOf g = p) :
    fixCard g + 1 ≤ (nonFixOrbits g p).card := by
  have ⟨htot, hodd, heven, hm_ge2⟩ := srg85_prime_order_orbit_decomp hG hp hord
  set m := (nonFixOrbits g p).card
  -- Pick a non-fixed orbit Oₐ and a vertex x ∈ Oₐ
  have hne_orbits : (nonFixOrbits g p).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Oₐ, hOₐ⟩ := hne_orbits
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp hord
  have hx_ne : Oₐ.Nonempty := Finset.card_pos.mp (by rw [(hprops Oₐ hOₐ).1]; exact hp.pos)
  obtain ⟨x, hx⟩ := hx_ne
  obtain ⟨hEq1, hEq2⟩ := srg85_orbit_prototype_eqs hG hp hord hOₐ hx
  -- Write p = 2k + 1 with k ≥ 1
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    rcases this with rfl | h
    · exact (hp2 rfl).elim
    · exact h
  set k : ℕ := p / 2
  have hk_eq : p = 2 * k + 1 := by omega
  have hk_pos : 1 ≤ k := by have := hp.two_le; omega
  -- Split sums into Oₐ and rest = (nonFixOrbits g p).erase Oₐ
  set rest := (nonFixOrbits g p).erase Oₐ
  have hrest_card : rest.card = m - 1 := Finset.card_erase_of_mem hOₐ
  set e : ℤ := ((G.neighborFinset x ∩ fixSet g).card : ℤ)
  set qa : ℤ := ((G.neighborFinset x ∩ Oₐ).card : ℤ)
  set S : ℤ := ∑ O ∈ rest, ((G.neighborFinset x ∩ O).card : ℤ)
  set Q : ℤ := ∑ O ∈ rest, (((G.neighborFinset x ∩ O).card : ℤ)) ^ 2
  have hS_eq : e + qa + S = 42 := by
    have hsplit := Finset.add_sum_erase (nonFixOrbits g p)
      (fun O => (G.neighborFinset x ∩ O).card) hOₐ
    rw [← hsplit] at hEq1
    have h1 : (e : ℤ) + qa + S = ((G.neighborFinset x ∩ fixSet g).card +
        ((G.neighborFinset x ∩ Oₐ).card + ∑ O ∈ rest, (G.neighborFinset x ∩ O).card) : ℕ) := by
      simp only [e, qa, S, rest, Nat.cast_add, Nat.cast_sum]
      ring
    rw [h1]
    exact_mod_cast hEq1
  have hQ_eq : (p : ℤ) * e + qa + qa ^ 2 + Q = 21 + 21 * (p : ℤ) := by
    have hsplit := Finset.add_sum_erase (nonFixOrbits g p)
      (fun O => ((G.neighborFinset x ∩ O).card) ^ 2) hOₐ
    rw [← hsplit] at hEq2
    have h2 : (p : ℤ) * e + qa + qa ^ 2 + Q =
        ((p * (G.neighborFinset x ∩ fixSet g).card + (G.neighborFinset x ∩ Oₐ).card +
          (((G.neighborFinset x ∩ Oₐ).card) ^ 2 +
            ∑ O ∈ rest, ((G.neighborFinset x ∩ O).card) ^ 2) : ℕ) : ℤ) := by
      simp only [e, qa, Q, rest, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
      ring
    rw [h2]
    exact_mod_cast hEq2
  -- Key integer convexity sum: ∑_{O ∈ rest} (q_O - k)(q_O - k - 1) ≥ 0
  have hsum_nonneg : 0 ≤ ∑ O ∈ rest, (((G.neighborFinset x ∩ O).card : ℤ) - (k : ℤ)) *
      (((G.neighborFinset x ∩ O).card : ℤ) - (k : ℤ) - 1) := by
    refine Finset.sum_nonneg (fun O _ => ?_)
    rcases le_or_gt ((G.neighborFinset x ∩ O).card : ℤ) (k : ℤ) with hle | hgt
    · nlinarith
    · nlinarith
  have hsum_expand : (∑ O ∈ rest, (((G.neighborFinset x ∩ O).card : ℤ) - (k : ℤ)) *
      (((G.neighborFinset x ∩ O).card : ℤ) - (k : ℤ) - 1)) =
      Q - (2 * (k : ℤ) + 1) * S + (k : ℤ) * ((k : ℤ) + 1) * ((m : ℤ) - 1) := by
    have hterm : ∀ O ∈ rest,
        (((G.neighborFinset x ∩ O).card : ℤ) - (k : ℤ)) *
          (((G.neighborFinset x ∩ O).card : ℤ) - (k : ℤ) - 1) =
        (((G.neighborFinset x ∩ O).card : ℤ)) ^ 2 -
          (2 * (k : ℤ) + 1) * ((G.neighborFinset x ∩ O).card : ℤ) +
          (k : ℤ) * ((k : ℤ) + 1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, hrest_card, nsmul_eq_mul]
    have hm1 : 1 ≤ m := by omega
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub hm1
    rw [hcast]
    simp only [Q, S]
    ring
  rw [hsum_expand] at hsum_nonneg
  have hpZ : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk_eq
  have htotZ : (fixCard g : ℤ) + (p : ℤ) * (m : ℤ) = 85 := by exact_mod_cast htot
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
  have hq_quad : qa * (2 * (k : ℤ) - qa) ≤ (k : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (qa - (k : ℤ))]
  have hcomb : 0 ≤ (k : ℤ) * (-42 + (k : ℤ) + ((k : ℤ) + 1) * ((m : ℤ) - 1)) := by
    nlinarith
  have hdivk : 0 ≤ -42 + (k : ℤ) + ((k : ℤ) + 1) * ((m : ℤ) - 1) := by
    nlinarith
  have hfinalZ : (fixCard g : ℤ) + 1 ≤ (m : ℤ) := by
    nlinarith
  exact_mod_cast hfinalZ

/-- **Theorem T3 (Complete Classification of Prime-Order Automorphisms of `srg(85,42,20,21)`):**
If `g : G ≃g G` has prime order `p`, then `(p, fixCard g)` MUST lie in:
- `p = 2` with `fixCard g % 4 = 1` and `fixCard g ≤ 41` (11 cases),
- `p = 3` with `fixCard g ∈ {1, 7, 13, 19}` (4 cases),
- `p = 5` with `fixCard g = 5` (1 case), or
- `p = 7` with `fixCard g = 1` (1 case).
Every prime `p ≥ 11` is unconditionally impossible. -/
theorem srg85_prime_order_classification_T3 (hG : G.IsSRGWith 85 42 20 21)
    {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p) :
    (p = 2 ∧ fixCard g % 4 = 1 ∧ fixCard g ≤ 41) ∨
    (p = 3 ∧ fixCard g ∈ ({1, 7, 13, 19} : Finset ℕ)) ∨
    (p = 5 ∧ fixCard g = 5) ∨
    (p = 7 ∧ fixCard g = 1) := by
  have ⟨htot, hodd, heven, hm_ge2⟩ := srg85_prime_order_orbit_decomp hG hp hord
  set m := (nonFixOrbits g p).card
  set f := fixCard g
  have hgne : g ≠ 1 := by
    intro h1; subst h1; simp at hord; exact hp.ne_one hord.symm
  have hf_le41 : f ≤ 41 := srg85_fixCard_le_41_T2 hG g hgne
  by_cases hp2 : p = 2
  · left
    subst hp2
    obtain ⟨t, ht⟩ := heven
    refine ⟨rfl, by omega, hf_le41⟩
  · right
    have hfm : f + 1 ≤ m := srg85_odd_prime_fix_lt_orbits hG hp hp2 hord
    obtain ⟨t, ht⟩ := heven
    obtain ⟨u, hu⟩ := hodd
    have hpm_le : p * m ≤ 84 := by omega
    have hpm_ge : 86 ≤ (p + 1) * m := by nlinarith
    have hm_ge8 : 8 ≤ m := by
      by_contra hlt
      have hm_cases : m = 2 ∨ m = 4 ∨ m = 6 := by omega
      rcases hm_cases with hm2 | hm4 | hm6
      · have hp42 : p = 42 := by nlinarith
        subst hp42; exact (by decide : ¬ Nat.Prime 42) hp
      · have hp21 : p = 21 := by nlinarith
        subst hp21; exact (by decide : ¬ Nat.Prime 21) hp
      · have hp14 : p = 14 := by nlinarith
        subst hp14; exact (by decide : ¬ Nat.Prime 14) hp
    have hp_le10 : p ≤ 10 := by nlinarith
    have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 := by
      have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      interval_cases p
      · exact Or.inl rfl
      · exact absurd hp (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp (by decide)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
    rcases hp_cases with rfl | rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hm_range : m = 22 ∨ m = 24 ∨ m = 26 ∨ m = 28 := by omega
      rcases hm_range with hm' | hm' | hm' | hm' <;>
        · have : f = 85 - 3 * m := by omega
          simp [this, hm']
    · right; left
      refine ⟨rfl, by omega⟩
    · right; right
      refine ⟨rfl, by omega⟩

/-- **Corollary of T3:** No `srg(85, 42, 20, 21)` has an automorphism of ANY prime order `p ≥ 11`. -/
theorem srg85_no_prime_ge_11 (hG : G.IsSRGWith 85 42 20 21)
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    ¬ ∃ g : G ≃g G, orderOf g = p := by
  rintro ⟨g, hord⟩
  rcases srg85_prime_order_classification_T3 hG hp hord with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- **Corollary of T3:** Every automorphism of order `2` fixes `f ≡ 1 (mod 4)` vertices with `f ≤ 41`. -/
theorem srg85_involution_fix_mod4 (hG : G.IsSRGWith 85 42 20 21)
    {g : G ≃g G} (hord : orderOf g = 2) :
    fixCard g % 4 = 1 ∧ fixCard g ≤ 41 := by
  rcases srg85_prime_order_classification_T3 hG (by decide : Nat.Prime 2) hord with
    ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨h1, h2⟩
  all_goals omega

/-- **Theorem T4 (Direct Combinatorial 2-Line Proof that Order 17 is Impossible):**
Formalizes the exact hand proof from `LOG.md` (T4) independently of the non-fixed prototype bound:
T1 + T2 force `f = 17` and `m = 4`; every fixed vertex is adjacent to `2` of the `4` orbits
and any two distinct fixed vertices share exactly `1` adjacent orbit, giving an injection
from `17` fixed vertices into the `C(4, 2) = 6` two-element subsets of the `4` orbits — contradiction. -/
theorem srg85_no_order_17_T4_direct (hG : G.IsSRGWith 85 42 20 21) :
    ¬ ∃ g : G ≃g G, orderOf g = 17 := by
  rintro ⟨g, hord⟩
  have hp17 : Nat.Prime 17 := by decide
  have ⟨htot, hodd, heven, hm_ge2⟩ := srg85_prime_order_orbit_decomp hG hp17 hord
  have hgne : g ≠ 1 := by intro h1; subst h1; simp at hord
  have hf_le41 : fixCard g ≤ 41 := srg85_fixCard_le_41_T2 hG g hgne
  have hf17 : fixCard g = 17 := by obtain ⟨t, ht⟩ := heven; obtain ⟨u, hu⟩ := hodd; omega
  have hm4 : (nonFixOrbits g 17).card = 4 := by omega
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp17 hord
  -- For each fixed vertex z, let adjOrbits z be the set of 17-orbits adjacent to z
  let adjOrbits : V → Finset (Finset V) := fun z =>
    (nonFixOrbits g 17).filter (fun O => O ⊆ G.neighborFinset z)
  -- Every fixed vertex z has deg_F(z) + 17 * |adjOrbits z| = 42, with deg_F(z) ≤ 16, forcing |adjOrbits z| = 2
  have hadj_card : ∀ z ∈ fixSet g, (adjOrbits z).card = 2 := by
    intro z hz
    have hdeg_split : (G.neighborFinset z ∩ fixSet g).card + 17 * (adjOrbits z).card = 42 := by
      have hunion : G.neighborFinset z = (G.neighborFinset z ∩ fixSet g) ∪
          (adjOrbits z).biUnion id := by
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, id_eq, adjOrbits,
          Finset.mem_filter]
        constructor
        · intro hv
          by_cases hvf : v ∈ fixSet g
          · exact Or.inl ⟨hv, hvf⟩
          · right
            have hvs : v ∈ Finset.univ \ fixSet g := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvf⟩
            rw [← hbiU, Finset.mem_biUnion] at hvs
            obtain ⟨O, hO, hvO⟩ := hvs
            have hsub := (fix_adj_orbit_all_or_none hp17 hord hz hO hvO).1
              ((SimpleGraph.mem_neighborFinset G z v).mp hv)
            exact ⟨O, ⟨hO, hsub⟩, hvO⟩
        · rintro (⟨hv, _⟩ | ⟨O, ⟨_, hsub⟩, hvO⟩)
          · exact hv
          · exact hsub hvO
      have hdisj : Disjoint (G.neighborFinset z ∩ fixSet g) ((adjOrbits z).biUnion id) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_biUnion] at hv2
        obtain ⟨O, hO, hvO⟩ := hv2
        exact Finset.disjoint_left.mp (hprops O (Finset.mem_filter.mp hO).1).2.1 hvO
          (Finset.mem_inter.mp hv1).2
      have hpw_sub : (adjOrbits z : Set (Finset V)).PairwiseDisjoint id :=
        hpw.subset (fun O hO => (Finset.mem_filter.mp hO).1)
      have hcard := congr_arg Finset.card hunion
      rw [SimpleGraph.card_neighborFinset_eq_degree, hG.regular z,
        Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpw_sub] at hcard
      have hsum : ∑ O ∈ adjOrbits z, (id O).card = 17 * (adjOrbits z).card := by
        simp only [id_eq]
        rw [Finset.sum_congr rfl (fun O hO => (hprops O (Finset.mem_filter.mp hO).1).1),
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum] at hcard
      exact hcard.symm
    have hdegF_le : (G.neighborFinset z ∩ fixSet g).card ≤ 16 := by
      have hsub : G.neighborFinset z ∩ fixSet g ⊆ (fixSet g).erase z := by
        intro v hv
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase] at hv ⊢
        exact ⟨(G.ne_of_adj hv.1).symm, hv.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hz] at hle
      change _ ≤ fixCard g - 1 at hle
      omega
    omega
  -- Two distinct fixed vertices cannot have the exact same 2 adjacent orbits (would give ≥ 34 > 21 common neighbors!)
  have hinj : Set.InjOn adjOrbits (fixSet g) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hsub : (adjOrbits z₁).biUnion id ⊆ G.neighborFinset z₁ ∩ G.neighborFinset z₂ := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨O, hO, hvO⟩ := hv
      have hO2 : O ∈ adjOrbits z₂ := heq ▸ hO
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hO).2 hvO, (Finset.mem_filter.mp hO2).2 hvO⟩
    have hpw_sub : (adjOrbits z₁ : Set (Finset V)).PairwiseDisjoint id :=
      hpw.subset (fun O hO => (Finset.mem_filter.mp hO).1)
    have hcard_ge : 34 ≤ (G.neighborFinset z₁ ∩ G.neighborFinset z₂).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_biUnion hpw_sub] at hle
      have hsum : ∑ O ∈ adjOrbits z₁, (id O).card = 17 * (adjOrbits z₁).card := by
        simp only [id_eq]
        rw [Finset.sum_congr rfl (fun O hO => (hprops O (Finset.mem_filter.mp hO).1).1),
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum, hadj_card z₁ hz₁] at hle
      exact hle
    have hcn : (G.neighborFinset z₁ ∩ G.neighborFinset z₂).card =
        Fintype.card (G.commonNeighbors z₁ z₂) :=
      card_inter_neighborFinset_eq_commonNeighbors z₁ z₂
    rw [hcn] at hcard_ge
    by_cases hadj : G.Adj z₁ z₂
    · rw [hG.of_adj z₁ z₂ hadj] at hcard_ge; omega
    · rw [hG.of_not_adj hne hadj] at hcard_ge; omega
  -- Map fixSet g injectively into powersetCard 2 (nonFixOrbits g 17), which has card C(4, 2) = 6
  have hmaps : ∀ z ∈ fixSet g, adjOrbits z ∈ (nonFixOrbits g 17).powersetCard 2 := by
    intro z hz
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.filter_subset _ _, hadj_card z hz⟩
  have hle6 : (fixSet g).card ≤ ((nonFixOrbits g 17).powersetCard 2).card :=
    Finset.card_le_card_of_injOn adjOrbits hmaps hinj
  rw [Finset.card_powersetCard, hm4] at hle6
  change fixCard g ≤ Nat.choose 4 2 at hle6
  norm_num [Nat.choose] at hle6
  omega

end OrbitsAndT3T4

section Order5StructureT5B1B2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Fixed-orbit incidence indicator `e_{z, O} ∈ {0, 1}`: `1` if `O ⊆ N(z)`, `0` otherwise. -/
def eInd (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (O : Finset V) : ℕ :=
  if O ⊆ G.neighborFinset z then 1 else 0

/-- The set of `p`-orbits of `g` completely adjacent to a vertex `z`. -/
def adjOrbits (g : G ≃g G) (p : ℕ) (z : V) : Finset (Finset V) :=
  (nonFixOrbits g p).filter (fun O => O ⊆ G.neighborFinset z)

/-- The quotient orbit-matrix entry `q_{O₁, O₂}` defined canonically without choice. -/
def orbitQ (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (O₁ O₂ : Finset V) : ℕ :=
  (∑ x ∈ O₁, (G.neighborFinset x ∩ O₂).card) / p

lemma orbitQ_eq_card {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {O₁ O₂ : Finset V} (hO₁ : O₁ ∈ nonFixOrbits g p) (hO₂ : O₂ ∈ nonFixOrbits g p)
    {x : V} (hx : x ∈ O₁) :
    orbitQ G p O₁ O₂ = (G.neighborFinset x ∩ O₂).card := by
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp hord
  unfold orbitQ
  rw [Finset.sum_congr rfl (fun y hy => orbit_neighbor_card_const hp hord hO₁ hO₂ hy hx),
    Finset.sum_const, (hprops O₁ hO₁).1, smul_eq_mul, Nat.mul_div_cancel_left _ hp.pos]

lemma orbitQ_symm {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {O₁ O₂ : Finset V} (hO₁ : O₁ ∈ nonFixOrbits g p) (hO₂ : O₂ ∈ nonFixOrbits g p) :
    orbitQ G p O₁ O₂ = orbitQ G p O₂ O₁ := by
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp hord
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by rw [(hprops O₁ hO₁).1]; exact hp.pos)
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by rw [(hprops O₂ hO₂).1]; exact hp.pos)
  rw [orbitQ_eq_card hp hord hO₁ hO₂ hx₁, orbitQ_eq_card hp hord hO₂ hO₁ hx₂]
  exact orbit_neighbor_card_symm hp hord hO₁ hO₂ hx₁ hx₂

lemma orbitQ_le_p {g : G ≃g G} {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    {O₁ O₂ : Finset V} (hO₁ : O₁ ∈ nonFixOrbits g p) (hO₂ : O₂ ∈ nonFixOrbits g p) :
    orbitQ G p O₁ O₂ ≤ p := by
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp hord
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by rw [(hprops O₁ hO₁).1]; exact hp.pos)
  rw [orbitQ_eq_card hp hord hO₁ hO₂ hx₁]
  exact (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq (hprops O₂ hO₂).1)

/-- For an order-5 automorphism `σ`, `fixCard σ = 5` and `(nonFixOrbits σ 5).card = 16`. -/
theorem srg85_order5_counts (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hord : orderOf σ = 5) :
    fixCard σ = 5 ∧ (nonFixOrbits σ 5).card = 16 := by
  have hp5 : Nat.Prime 5 := by decide
  have ⟨htot, _, _, _⟩ := srg85_prime_order_orbit_decomp hG hp5 hord
  have hf5 : fixCard σ = 5 := by
    rcases srg85_prime_order_classification_T3 hG hp5 hord with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hf⟩ | ⟨h, _⟩
    · omega
    · omega
    · exact hf
    · omega
  exact ⟨hf5, by omega⟩

/-- **Theorem T5 (Part 1 — Fixed-set degree and fixed-orbit counts):**
For any order-5 automorphism `σ`, every fixed vertex `z ∈ fixSet σ` has exactly `2` neighbors
inside `fixSet σ` and is adjacent to exactly `8` of the `16` non-fixed orbits. -/
theorem srg85_order5_fix_deg_and_orbits (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hord : orderOf σ = 5) {z : V} (hz : z ∈ fixSet σ) :
    (G.neighborFinset z ∩ fixSet σ).card = 2 ∧ (adjOrbits σ 5 z).card = 8 := by
  have hp5 : Nat.Prime 5 := by decide
  have ⟨hf5, _⟩ := srg85_order5_counts hG hord
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp5 hord
  have hdeg_split : (G.neighborFinset z ∩ fixSet σ).card + 5 * (adjOrbits σ 5 z).card = 42 := by
    have hunion : G.neighborFinset z = (G.neighborFinset z ∩ fixSet σ) ∪
        (adjOrbits σ 5 z).biUnion id := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, id_eq, adjOrbits,
        Finset.mem_filter]
      constructor
      · intro hv
        by_cases hvf : v ∈ fixSet σ
        · exact Or.inl ⟨hv, hvf⟩
        · right
          have hvs : v ∈ Finset.univ \ fixSet σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvf⟩
          rw [← hbiU, Finset.mem_biUnion] at hvs
          obtain ⟨O, hO, hvO⟩ := hvs
          have hsub := (fix_adj_orbit_all_or_none hp5 hord hz hO hvO).1
            ((SimpleGraph.mem_neighborFinset G z v).mp hv)
          exact ⟨O, ⟨hO, hsub⟩, hvO⟩
      · rintro (⟨hv, _⟩ | ⟨O, ⟨_, hsub⟩, hvO⟩)
        · exact hv
        · exact hsub hvO
    have hdisj : Disjoint (G.neighborFinset z ∩ fixSet σ) ((adjOrbits σ 5 z).biUnion id) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_biUnion] at hv2
      obtain ⟨O, hO, hvO⟩ := hv2
      exact Finset.disjoint_left.mp (hprops O (Finset.mem_filter.mp hO).1).2.1 hvO
        (Finset.mem_inter.mp hv1).2
    have hpw_sub : (adjOrbits σ 5 z : Set (Finset V)).PairwiseDisjoint id :=
      hpw.subset (fun O hO => (Finset.mem_filter.mp hO).1)
    have hcard := congr_arg Finset.card hunion
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG.regular z,
      Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpw_sub] at hcard
    have hsum : ∑ O ∈ adjOrbits σ 5 z, (id O).card = 5 * (adjOrbits σ 5 z).card := by
      simp only [id_eq]
      have hcardO : ∀ O ∈ adjOrbits σ 5 z, O.card = 5 := fun O hO =>
        (hprops O (Finset.mem_filter.mp hO).1).1
      rw [Finset.sum_congr rfl hcardO, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum] at hcard
    exact hcard.symm
  have hdegF_le : (G.neighborFinset z ∩ fixSet σ).card ≤ 4 := by
    have hsub : G.neighborFinset z ∩ fixSet σ ⊆ (fixSet σ).erase z := by
      intro v hv
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase] at hv ⊢
      exact ⟨(G.ne_of_adj hv.1).symm, hv.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hz] at hle
    change _ ≤ fixCard σ - 1 at hle
    omega
  omega

/-- Pure 5-vertex 2-regular graph lemma: any 2-regular induced subgraph on 5 vertices
satisfies the `C₅` strong-regularity parameters `srg(5, 2, 0, 1)`. -/
lemma five_vertex_two_regular_srg {F : Finset V} (hF5 : F.card = 5)
    (hreg : ∀ z ∈ F, (G.neighborFinset z ∩ F).card = 2)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ F) (hz₂ : z₂ ∈ F) (hne : z₁ ≠ z₂) :
    (G.Adj z₁ z₂ → (G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ F).card = 0) ∧
    (¬ G.Adj z₁ z₂ → (G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ F).card = 1) := by
  constructor
  · intro hadj
    by_contra hne0
    have hpos : 0 < (G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ F).card := Nat.pos_of_ne_zero hne0
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨⟨hw1, hw2⟩, hwF⟩ := hw
    have hw_ne1 : w ≠ z₁ := (G.ne_of_adj hw1).symm
    have hw_ne2 : w ≠ z₂ := (G.ne_of_adj hw2).symm
    let T : Finset V := {z₁, z₂, w}
    have hT_sub : T ⊆ F := by
      intro v hv
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hT_card : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hw_ne2.symm]
      simp [hne, hw_ne1.symm]
    let R : Finset V := F \ T
    have hR_card : R.card = 2 := by
      rw [Finset.card_sdiff_of_subset hT_sub, hF5, hT_card]
    obtain ⟨a, haR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have haF : a ∈ F := (Finset.mem_sdiff.mp haR).1
    have ha_notT : a ∉ T := (Finset.mem_sdiff.mp haR).2
    -- Every vertex of T already has its 2 F-neighbors inside T
    have hN_z1 : G.neighborFinset z₁ ∩ F = {z₂, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hz₂⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw1, hwF⟩
      · rw [hreg z₁ hz₁, Finset.card_pair hw_ne2.symm]
    have hN_z2 : G.neighborFinset z₂ ∩ F = {z₁, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm, hz₁⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw2, hwF⟩
      · rw [hreg z₂ hz₂, Finset.card_pair hw_ne1.symm]
    have hN_w : G.neighborFinset w ∩ F = {z₁, z₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw1.symm, hz₁⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw2.symm, hz₂⟩
      · rw [hreg w hwF, Finset.card_pair hne]
    -- Hence N(a) ∩ F ⊆ R.erase a (size 1), contradicting deg_F(a) = 2
    have hNa_sub : G.neighborFinset a ∩ F ⊆ R.erase a := by
      intro v hv
      obtain ⟨hav, hvF⟩ := Finset.mem_inter.mp hv
      rw [SimpleGraph.mem_neighborFinset] at hav
      refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hav).symm, Finset.mem_sdiff.mpr ⟨hvF, ?_⟩⟩
      intro hvT
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · have : a ∈ G.neighborFinset v ∩ F :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hav.symm, haF⟩
        rw [hN_z1] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> exact ha_notT (by simp [T])
      · have : a ∈ G.neighborFinset v ∩ F :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hav.symm, haF⟩
        rw [hN_z2] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> exact ha_notT (by simp [T])
      · have : a ∈ G.neighborFinset v ∩ F :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hav.symm, haF⟩
        rw [hN_w] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> exact ha_notT (by simp [T])
    have hle := Finset.card_le_card hNa_sub
    rw [hreg a haF, Finset.card_erase_of_mem haR, hR_card] at hle
    omega
  · intro hnadj
    let A := G.neighborFinset z₁ ∩ F
    let B := G.neighborFinset z₂ ∩ F
    let U := F \ {z₁, z₂}
    have hpair_sub : ({z₁, z₂} : Finset V) ⊆ F := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hU_card : U.card = 3 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, hF5, Finset.card_pair hne]
    have hA_sub : A ⊆ U := by
      intro v hv
      obtain ⟨h1, hvF⟩ := Finset.mem_inter.mp hv
      rw [SimpleGraph.mem_neighborFinset] at h1
      refine Finset.mem_sdiff.mpr ⟨hvF, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact G.irrefl h1
      · exact hnadj h1
    have hB_sub : B ⊆ U := by
      intro v hv
      obtain ⟨h2, hvF⟩ := Finset.mem_inter.mp hv
      rw [SimpleGraph.mem_neighborFinset] at h2
      refine Finset.mem_sdiff.mpr ⟨hvF, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hnadj h2.symm
      · exact G.irrefl h2
    have hAB_eq : G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ F = A ∩ B := by
      ext v; simp [A, B]
    rw [hAB_eq]
    have hIE := Finset.card_union_add_card_inter A B
    have hU_ge : (A ∪ B).card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset hA_sub hB_sub)).trans (le_of_eq hU_card)
    have hA2 : A.card = 2 := hreg z₁ hz₁
    have hB2 : B.card = 2 := hreg z₂ hz₂
    have hge1 : 1 ≤ (A ∩ B).card := by omega
    have hle2 : (A ∩ B).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hA2)
    -- Exclude |A ∩ B| = 2: then A = B, leaving the 5th vertex w ∈ U \ A with 0 neighbors in F
    by_contra hne1
    have hAB2 : (A ∩ B).card = 2 := by omega
    have hA_eq_B : A = B := by
      have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h1.symm.trans h2
    have hUA_card : (U \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset hA_sub, hU_card, hA2]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (U \ A).card)
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    have hw_notA : w ∉ A := (Finset.mem_sdiff.mp hw).2
    have hwF : w ∈ F := (Finset.mem_sdiff.mp hwU).1
    have hw_not12 : w ≠ z₁ ∧ w ≠ z₂ := by
      have h := (Finset.mem_sdiff.mp hwU).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact h
    -- Every u ∈ A is adjacent to BOTH z₁ and z₂, so N(u) ∩ F = {z₁, z₂}
    have hNu : ∀ u ∈ A, G.neighborFinset u ∩ F = {z₁, z₂} := by
      intro u huA
      have huB : u ∈ B := hA_eq_B ▸ huA
      have huF : u ∈ F := (Finset.mem_inter.mp huA).2
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
            ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp huA).1).symm, hz₁⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
            ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp huB).1).symm, hz₂⟩
      · rw [hreg u huF, Finset.card_pair hne]
    -- Therefore N(w) ∩ F = ∅ (cannot contain z₁, z₂, any u ∈ A, or w itself)
    have hNw_empty : G.neighborFinset w ∩ F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hwv, hvF⟩ := Finset.mem_inter.mp hv
      rw [SimpleGraph.mem_neighborFinset] at hwv
      by_cases hv1 : v = z₁
      · subst hv1
        exact hw_notA (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hwv.symm, hwF⟩)
      by_cases hv2 : v = z₂
      · subst hv2
        have : w ∈ B := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hwv.symm, hwF⟩
        exact hw_notA (hA_eq_B ▸ this)
      by_cases hvA : v ∈ A
      · have : w ∈ G.neighborFinset v ∩ F :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hwv.symm, hwF⟩
        rw [hNu v hvA] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hw_not12.1 rfl
        · exact hw_not12.2 rfl
      · -- v ∈ U \ A, which is singleton {w}, so v = w, impossible by irrefl
        have hvUA : v ∈ U \ A := Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hvF, by simp [hv1, hv2]⟩, hvA⟩
        have hsing : U \ A = {w} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw)
            (by rw [hUA_card, Finset.card_singleton])).symm
        rw [hsing, Finset.mem_singleton] at hvUA
        subst hvUA
        exact G.irrefl hwv
    have h2eq0 := hreg w hwF
    rw [hNw_empty, Finset.card_empty] at h2eq0
    omega

/-- **Theorem T5 (Part 2 — Induced subgraph on `fixSet σ` is `srg(5, 2, 0, 1)`, i.e., `C₅`):** -/
theorem srg85_order5_fix_srg5 (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hord : orderOf σ = 5)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ fixSet σ) (hz₂ : z₂ ∈ fixSet σ) (hne : z₁ ≠ z₂) :
    (G.Adj z₁ z₂ → (G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ fixSet σ).card = 0) ∧
    (¬ G.Adj z₁ z₂ → (G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ fixSet σ).card = 1) :=
  five_vertex_two_regular_srg (srg85_order5_counts hG hord).1
    (fun _ hz => (srg85_order5_fix_deg_and_orbits hG hord hz).1) hz₁ hz₂ hne

/-- **Theorem T5 / Prop. B.1 (Fixed-orbit overlap equation `e eᵀ = 4 I₅ + 4 J₅`):**
Every fixed vertex is adjacent to `8` orbits, and any two distinct fixed vertices share
exactly `4` adjacent orbits. -/
theorem srg85_order5_fixed_orbit_overlap (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hord : orderOf σ = 5)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ fixSet σ) (hz₂ : z₂ ∈ fixSet σ) (hne : z₁ ≠ z₂) :
    (adjOrbits σ 5 z₁ ∩ adjOrbits σ 5 z₂).card = 4 := by
  have hp5 : Nat.Prime 5 := by decide
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp5 hord
  have hunion : G.neighborFinset z₁ ∩ G.neighborFinset z₂ =
      (G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ fixSet σ) ∪
      (adjOrbits σ 5 z₁ ∩ adjOrbits σ 5 z₂).biUnion id := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, id_eq, adjOrbits,
      Finset.mem_filter]
    constructor
    · rintro ⟨hv1, hv2⟩
      by_cases hvf : v ∈ fixSet σ
      · exact Or.inl ⟨⟨hv1, hv2⟩, hvf⟩
      · right
        have hvs : v ∈ Finset.univ \ fixSet σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvf⟩
        rw [← hbiU, Finset.mem_biUnion] at hvs
        obtain ⟨O, hO, hvO⟩ := hvs
        have hs1 := (fix_adj_orbit_all_or_none hp5 hord hz₁ hO hvO).1
          ((SimpleGraph.mem_neighborFinset G z₁ v).mp hv1)
        have hs2 := (fix_adj_orbit_all_or_none hp5 hord hz₂ hO hvO).1
          ((SimpleGraph.mem_neighborFinset G z₂ v).mp hv2)
        exact ⟨O, ⟨⟨hO, hs1⟩, ⟨hO, hs2⟩⟩, hvO⟩
    · rintro (⟨⟨hv1, hv2⟩, _⟩ | ⟨O, ⟨⟨_, hs1⟩, ⟨_, hs2⟩⟩, hvO⟩)
      · exact ⟨hv1, hv2⟩
      · exact ⟨hs1 hvO, hs2 hvO⟩
  have hdisj : Disjoint (G.neighborFinset z₁ ∩ G.neighborFinset z₂ ∩ fixSet σ)
      ((adjOrbits σ 5 z₁ ∩ adjOrbits σ 5 z₂).biUnion id) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_biUnion] at hv2
    obtain ⟨O, hO, hvO⟩ := hv2
    have hOm : O ∈ nonFixOrbits σ 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hO).1).1
    exact Finset.disjoint_left.mp (hprops O hOm).2.1 hvO (Finset.mem_inter.mp hv1).2
  have hpw_sub : ((adjOrbits σ 5 z₁ ∩ adjOrbits σ 5 z₂ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    rw [Finset.coe_inter]
    exact hpw.subset (fun O hO => (Finset.mem_filter.mp (Finset.mem_coe.mp hO.1)).1)
  have hcard := congr_arg Finset.card hunion
  rw [card_inter_neighborFinset_eq_commonNeighbors z₁ z₂,
    Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpw_sub] at hcard
  have hsum : ∑ O ∈ adjOrbits σ 5 z₁ ∩ adjOrbits σ 5 z₂, (id O).card =
      5 * (adjOrbits σ 5 z₁ ∩ adjOrbits σ 5 z₂).card := by
    simp only [id_eq]
    have hcardO : ∀ O ∈ adjOrbits σ 5 z₁ ∩ adjOrbits σ 5 z₂, O.card = 5 := fun O hO =>
      (hprops O (Finset.mem_filter.mp (Finset.mem_inter.mp hO).1).1).1
    rw [Finset.sum_congr rfl hcardO, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum] at hcard
  have ⟨h0, h1⟩ := srg85_order5_fix_srg5 hG hord hz₁ hz₂ hne
  by_cases hadj : G.Adj z₁ z₂
  · rw [hG.of_adj z₁ z₂ hadj, h0 hadj] at hcard; omega
  · rw [hG.of_not_adj hne hadj, h1 hadj] at hcard; omega

/-- **Proposition B.1 Equation (B2) — Fixed-Orbit Quotient Equation `(A_F + I₅) e + e Q = 21 J`:**
For every fixed vertex `z ∈ fixSet σ` and every `5`-orbit `O_b ∈ nonFixOrbits σ 5`:
`e_{z, O_b} + ∑_{z' ∈ N_F(z)} e_{z', O_b} + ∑_{O_a} e_{z, O_a} * q_{O_a, O_b} = 21`. -/
theorem srg85_order5_fixed_orbit_eq_B2 (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hord : orderOf σ = 5)
    {z : V} (hz : z ∈ fixSet σ) {Ob : Finset V} (hOb : Ob ∈ nonFixOrbits σ 5) :
    eInd G z Ob + (∑ z' ∈ G.neighborFinset z ∩ fixSet σ, eInd G z' Ob) +
      ∑ Oa ∈ nonFixOrbits σ 5, eInd G z Oa * orbitQ G 5 Oa Ob = 21 := by
  have hp5 : Nat.Prime 5 := by decide
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp5 hord
  obtain ⟨xb, hxb⟩ := Finset.card_pos.mp (by rw [(hprops Ob hOb).1]; exact hp5.pos)
  have hzne : z ≠ xb := by
    intro h; subst h
    exact Finset.disjoint_left.mp (hprops Ob hOb).2.1 hxb hz
  -- Total common neighbors + [z ~ xb] = 21
  have h21 : (G.neighborFinset z ∩ G.neighborFinset xb).card + eInd G z Ob = 21 := by
    rw [card_inter_neighborFinset_eq_commonNeighbors z xb]
    have he_iff : Ob ⊆ G.neighborFinset z ↔ G.Adj z xb := by
      constructor
      · intro hsub; exact (SimpleGraph.mem_neighborFinset G z xb).mp (hsub hxb)
      · intro hadj; exact (fix_adj_orbit_all_or_none hp5 hord hz hOb hxb).1 hadj
    unfold eInd
    by_cases hadj : G.Adj z xb
    · rw [if_pos (he_iff.mpr hadj), hG.of_adj z xb hadj]
    · rw [if_neg (fun h => hadj (he_iff.mp h)), hG.of_not_adj hzne hadj]
  -- Partition N(z) ∩ N(xb) into (N(z) ∩ F ∩ N(xb)) and ⋃_{Oa ∈ adjOrbits z} (Oa ∩ N(xb))
  have hunion : G.neighborFinset z ∩ G.neighborFinset xb =
      ((G.neighborFinset z ∩ fixSet σ) ∩ G.neighborFinset xb) ∪
      (adjOrbits σ 5 z).biUnion (fun Oa => G.neighborFinset xb ∩ Oa) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, adjOrbits, Finset.mem_filter]
    constructor
    · rintro ⟨hvz, hvx⟩
      by_cases hvf : v ∈ fixSet σ
      · exact Or.inl ⟨⟨hvz, hvf⟩, hvx⟩
      · right
        have hvs : v ∈ Finset.univ \ fixSet σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvf⟩
        rw [← hbiU, Finset.mem_biUnion] at hvs
        obtain ⟨Oa, hOa, hvOa⟩ := hvs
        have hsub := (fix_adj_orbit_all_or_none hp5 hord hz hOa hvOa).1
          ((SimpleGraph.mem_neighborFinset G z v).mp hvz)
        exact ⟨Oa, ⟨hOa, hsub⟩, hvx, hvOa⟩
    · rintro (⟨⟨hvz, _⟩, hvx⟩ | ⟨Oa, ⟨_, hsub⟩, hvx, hvOa⟩)
      · exact ⟨hvz, hvx⟩
      · exact ⟨hsub hvOa, hvx⟩
  have hdisj : Disjoint ((G.neighborFinset z ∩ fixSet σ) ∩ G.neighborFinset xb)
      ((adjOrbits σ 5 z).biUnion (fun Oa => G.neighborFinset xb ∩ Oa)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_biUnion] at hv2
    obtain ⟨Oa, hOa, hvOa⟩ := hv2
    exact Finset.disjoint_left.mp (hprops Oa (Finset.mem_filter.mp hOa).1).2.1
      (Finset.mem_inter.mp hvOa).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hv1).1).2
  have hpw_sub : (adjOrbits σ 5 z : Set (Finset V)).PairwiseDisjoint
      (fun Oa => G.neighborFinset xb ∩ Oa) := by
    intro O₁ hO₁ O₂ hO₂ hne
    exact (hpw (Finset.mem_filter.mp hO₁).1 (Finset.mem_filter.mp hO₂).1 hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpw_sub] at hcard
  have hfix_part : ((G.neighborFinset z ∩ fixSet σ) ∩ G.neighborFinset xb).card =
      ∑ z' ∈ G.neighborFinset z ∩ fixSet σ, eInd G z' Ob := by
    have hterm : ∀ z' ∈ G.neighborFinset z ∩ fixSet σ,
        eInd G z' Ob = if z' ∈ G.neighborFinset xb then 1 else 0 := by
      intro z' hz'
      have hz'f : z' ∈ fixSet σ := (Finset.mem_inter.mp hz').2
      have hiff : Ob ⊆ G.neighborFinset z' ↔ z' ∈ G.neighborFinset xb := by
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        exact ⟨fun h => (SimpleGraph.mem_neighborFinset G z' xb).mp (h hxb),
               fun h => (fix_adj_orbit_all_or_none hp5 hord hz'f hOb hxb).1 h⟩
      unfold eInd
      by_cases h : z' ∈ G.neighborFinset xb
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun hs => h (hiff.mp hs)), if_neg h]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1
  have horb_part : ∑ Oa ∈ adjOrbits σ 5 z, (G.neighborFinset xb ∩ Oa).card =
      ∑ Oa ∈ nonFixOrbits σ 5, eInd G z Oa * orbitQ G 5 Oa Ob := by
    have h1 : ∑ Oa ∈ adjOrbits σ 5 z, (G.neighborFinset xb ∩ Oa).card =
        ∑ Oa ∈ adjOrbits σ 5 z, orbitQ G 5 Oa Ob := by
      refine Finset.sum_congr rfl (fun Oa hOa => ?_)
      have hOa' := (Finset.mem_filter.mp hOa).1
      rw [orbitQ_symm hp5 hord hOa' hOb, orbitQ_eq_card hp5 hord hOb hOa' hxb]
    rw [h1, adjOrbits, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun Oa _ => ?_)
    unfold eInd
    by_cases h : Oa ⊆ G.neighborFinset z <;> simp [h]
  rw [hfix_part, horb_part] at hcard
  omega

/-- Internal circulant structure of a `5`-orbit `O`: every `x ∈ O` has
`|N(x) ∩ O| = 2 * [x ~ σ x] + 2 * [x ~ σ² x] ∈ {0, 2, 4}`. -/
lemma order5_orbit_diag_circulant {σ : G ≃g G} (hord : orderOf σ = 5)
    {O : Finset V} (hO : O ∈ nonFixOrbits σ 5) {x : V} (hx : x ∈ O) :
    orbitQ G 5 O O =
      2 * (if G.Adj x (σ x) then 1 else 0) + 2 * (if G.Adj x ((σ ^ 2) x) then 1 else 0) ∧
    (∀ y ∈ O, (G.Adj y (σ y) ↔ G.Adj x (σ x)) ∧ (G.Adj y ((σ ^ 2) y) ↔ G.Adj x ((σ ^ 2) x))) := by
  have hp5 : Nat.Prime 5 := by decide
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp5 hord
  have hOeq : O = gOrbit σ 5 x := by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hO
    exact (gOrbit_eq_of_mem hp5 hord (Finset.mem_sdiff.mp hx₀).2 hx).symm
  have h5_1 : σ ^ 5 = 1 := by rw [← hord, pow_orderOf_eq_one]
  -- Pairwise distinctness of x, σ x, σ² x, σ³ x, σ⁴ x
  have hx_not_fix : x ∉ fixSet σ := Finset.disjoint_left.mp (hprops O hO).2.1 hx
  have hinj : Set.InjOn (fun k => (σ ^ k) x) (Finset.range 5) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_range.mp hk₁
    have h2 := Finset.mem_range.mp hk₂
    by_contra hne
    have hdiff : ∀ a b : ℕ, a < b → b < 5 → (σ ^ a) x = (σ ^ b) x → False := by
      intro a b hab hb5 he
      have hfixd : (σ ^ (b - a)) x = x := by
        apply (σ ^ a).injective
        have hadd : σ ^ a * σ ^ (b - a) = σ ^ b := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
        change (σ ^ a * σ ^ (b - a)) x = (σ ^ a) x
        rw [hadd]; exact he.symm
      have hmem : x ∈ fixSet (σ ^ (b - a)) := by simp [fixSet, hfixd]
      rw [(prime_order_pow_props hp5 hord (by omega) (by omega)).2] at hmem
      exact hx_not_fix hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdiff k₁ k₂ hlt h2 heq
    · exact hdiff k₂ k₁ hgt h1 heq.symm
  -- Symmetries: x ~ σ⁴ x ↔ x ~ σ x, and x ~ σ³ x ↔ x ~ σ² x
  have h14 : G.Adj x ((σ ^ 4) x) ↔ G.Adj x (σ x) := by
    have hmap := σ.map_rel_iff (a := x) (b := (σ ^ 4) x)
    have h41 : σ ((σ ^ 4) x) = x := by
      change (σ * σ ^ 4) x = x
      rw [← pow_succ', h5_1]; rfl
    rw [h41] at hmap
    exact hmap.symm.trans (SimpleGraph.adj_comm G _ _)
  have h23 : G.Adj x ((σ ^ 3) x) ↔ G.Adj x ((σ ^ 2) x) := by
    have hmap := (σ ^ 2).map_rel_iff (a := x) (b := (σ ^ 3) x)
    have h32 : (σ ^ 2) ((σ ^ 3) x) = x := by
      change (σ ^ 2 * σ ^ 3) x = x
      rw [← pow_add, show 2 + 3 = 5 by rfl, h5_1]; rfl
    rw [h32] at hmap
    exact hmap.symm.trans (SimpleGraph.adj_comm G _ _)
  constructor
  · rw [orbitQ_eq_card hp5 hord hO hO hx]
    have hsum : (G.neighborFinset x ∩ O).card =
        ∑ k ∈ Finset.range 5, if G.Adj x ((σ ^ k) x) then 1 else 0 := by
      rw [hOeq, gOrbit]
      have h1 : (G.neighborFinset x ∩ (Finset.range 5).image (fun k => (σ ^ k) x)).card =
          ∑ y ∈ (Finset.range 5).image (fun k => (σ ^ k) x), if G.Adj x y then 1 else 0 := by
        simp only [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext y
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [h1, Finset.sum_image hinj]
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      RelIso.one_apply, SimpleGraph.irrefl, ite_false, h14, h23]
    omega
  · intro y hy
    obtain ⟨k, _, rfl⟩ := (hprops O hO).2.2.2 x hx y hy
    constructor
    · have hcomm : σ ((σ ^ k) x) = (σ ^ k) (σ x) := by
        change (σ * σ ^ k) x = (σ ^ k * σ) x
        rw [(Commute.pow_right rfl k).eq]
      rw [hcomm]
      exact (σ ^ k).map_rel_iff
    · have hcomm : (σ ^ 2) ((σ ^ k) x) = (σ ^ k) ((σ ^ 2) x) := by
        change (σ ^ 2 * σ ^ k) x = (σ ^ k * σ ^ 2) x
        rw [← pow_add, ← pow_add, add_comm]
      rw [hcomm]
      exact (σ ^ k).map_rel_iff

/-- **Theorem T5 & Theorem B.2 (Part 1 — `8 + 8` shift split, `tr(Q) = 32`, `m₀ = m₄`):**
For any order-5 automorphism `σ`:
1. Exactly `8` of the `16` orbits contain internal shift `±1`, and exactly `8` contain shift `±2`.
2. Every diagonal entry satisfies `q_{aa} ∈ {0, 2, 4}` and `∑_{O} q_{O, O} = 32`.
3. The counts of diagonal `0`s and `4`s are equal: `m₀ = m₄`. -/
theorem srg85_order5_shift_counts_and_trace_T5_B2 (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hord : orderOf σ = 5) :
    (∀ O ∈ nonFixOrbits σ 5, orbitQ G 5 O O = 0 ∨ orbitQ G 5 O O = 2 ∨ orbitQ G 5 O O = 4) ∧
    ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x (σ x))).card = 8 ∧
    ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x ((σ ^ 2) x))).card = 8 ∧
    ∑ O ∈ nonFixOrbits σ 5, orbitQ G 5 O O = 32 ∧
    ((nonFixOrbits σ 5).filter (fun O => orbitQ G 5 O O = 0)).card =
      ((nonFixOrbits σ 5).filter (fun O => orbitQ G 5 O O = 4)).card := by
  have hp5 : Nat.Prime 5 := by decide
  have ⟨hf5, hm16⟩ := srg85_order5_counts hG hord
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp5 hord
  have hdiag_vals : ∀ O ∈ nonFixOrbits σ 5,
      orbitQ G 5 O O = 0 ∨ orbitQ G 5 O O = 2 ∨ orbitQ G 5 O O = 4 := by
    intro O hO
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(hprops O hO).1]; exact hp5.pos)
    have hq := (order5_orbit_diag_circulant hord hO hx).1
    by_cases h1 : G.Adj x (σ x) <;> by_cases h2 : G.Adj x ((σ ^ 2) x) <;> simp [h1, h2] at hq <;> omega
  -- Apply T8 to σ and σ²
  have hadj1 : adjImageCard σ = 40 := by
    have h85 : ¬ 85 ∣ orderOf σ := by rw [hord]; decide
    have h := srg85_trace_identity_T8 hG σ h85
    omega
  have hadj2 : adjImageCard (σ ^ 2) = 40 := by
    have ⟨hord2, hfix2⟩ := prime_order_pow_props hp5 hord (k := 2) (by decide) (by decide)
    have h85 : ¬ 85 ∣ orderOf (σ ^ 2) := by rw [hord2]; decide
    have h := srg85_trace_identity_T8 hG (σ ^ 2) h85
    have hf2 : fixCard (σ ^ 2) = 5 := by simp only [fixCard, hfix2]; exact hf5
    omega
  -- Express adjImageCard (σ^r) as 5 * #{O | ∀ x ∈ O, x ~ σ^r x} for r ∈ {1, 2}
  have hshift1 : 5 * ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x (σ x))).card =
      adjImageCard σ := by
    unfold adjImageCard
    have hfilt : Finset.univ.filter (fun v => G.Adj v (σ v)) =
        ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x (σ x))).biUnion id := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
      constructor
      · intro hv
        have hvnf : v ∉ fixSet σ := by
          intro hvf
          have hgv : σ v = v := (Finset.mem_filter.mp hvf).2
          rw [hgv] at hv; exact G.irrefl hv
        have hvs : v ∈ Finset.univ \ fixSet σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnf⟩
        rw [← hbiU, Finset.mem_biUnion] at hvs
        obtain ⟨O, hO, hvO⟩ := hvs
        refine ⟨O, ⟨hO, fun y hy => ?_⟩, hvO⟩
        exact ((order5_orbit_diag_circulant hord hO hvO).2 y hy).1.mpr hv
      · rintro ⟨O, ⟨_, hall⟩, hvO⟩
        exact hall v hvO
    rw [hfilt, Finset.card_biUnion (hpw.subset (fun O hO => (Finset.mem_filter.mp hO).1))]
    simp only [id_eq]
    rw [Finset.sum_congr rfl (fun O hO => (hprops O (Finset.mem_filter.mp hO).1).1),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hshift2 : 5 * ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x ((σ ^ 2) x))).card =
      adjImageCard (σ ^ 2) := by
    unfold adjImageCard
    have hfilt : Finset.univ.filter (fun v => G.Adj v ((σ ^ 2) v)) =
        ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x ((σ ^ 2) x))).biUnion id := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
      constructor
      · intro hv
        have hvnf : v ∉ fixSet σ := by
          intro hvf
          have hgv : σ v = v := (Finset.mem_filter.mp hvf).2
          have h2v : (σ ^ 2) v = v := by
            rw [pow_two, RelIso.mul_apply, hgv, hgv]
          rw [h2v] at hv; exact G.irrefl hv
        have hvs : v ∈ Finset.univ \ fixSet σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnf⟩
        rw [← hbiU, Finset.mem_biUnion] at hvs
        obtain ⟨O, hO, hvO⟩ := hvs
        refine ⟨O, ⟨hO, fun y hy => ?_⟩, hvO⟩
        exact ((order5_orbit_diag_circulant hord hO hvO).2 y hy).2.mpr hv
      · rintro ⟨O, ⟨_, hall⟩, hvO⟩
        exact hall v hvO
    rw [hfilt, Finset.card_biUnion (hpw.subset (fun O hO => (Finset.mem_filter.mp hO).1))]
    simp only [id_eq]
    rw [Finset.sum_congr rfl (fun O hO => (hprops O (Finset.mem_filter.mp hO).1).1),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hd1_8 : ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x (σ x))).card = 8 := by omega
  have hd2_8 : ((nonFixOrbits σ 5).filter (fun O => ∀ x ∈ O, G.Adj x ((σ ^ 2) x))).card = 8 := by omega
  have htr32 : ∑ O ∈ nonFixOrbits σ 5, orbitQ G 5 O O = 32 := by
    have hterm : ∀ O ∈ nonFixOrbits σ 5,
        orbitQ G 5 O O =
          2 * (if ∀ x ∈ O, G.Adj x (σ x) then 1 else 0) +
          2 * (if ∀ x ∈ O, G.Adj x ((σ ^ 2) x) then 1 else 0) := by
      intro O hO
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(hprops O hO).1]; exact hp5.pos)
      obtain ⟨hq, hall⟩ := order5_orbit_diag_circulant hord hO hx
      have h1iff : (∀ y ∈ O, G.Adj y (σ y)) ↔ G.Adj x (σ x) :=
        ⟨fun h => h x hx, fun h y hy => (hall y hy).1.mpr h⟩
      have h2iff : (∀ y ∈ O, G.Adj y ((σ ^ 2) y)) ↔ G.Adj x ((σ ^ 2) x) :=
        ⟨fun h => h x hx, fun h y hy => (hall y hy).2.mpr h⟩
      rw [hq]
      simp only [h1iff, h2iff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_boole, Nat.cast_id, hd1_8, hd2_8]
    norm_num
  -- m₀ = m₄ from 0*m₀ + 2*m₂ + 4*m₄ = 32 and m₀ + m₂ + m₄ = 16
  have hm0m4 : ((nonFixOrbits σ 5).filter (fun O => orbitQ G 5 O O = 0)).card =
      ((nonFixOrbits σ 5).filter (fun O => orbitQ G 5 O O = 4)).card := by
    set S := nonFixOrbits σ 5
    set m0 := (S.filter (fun O => orbitQ G 5 O O = 0)).card
    set m2 := (S.filter (fun O => orbitQ G 5 O O = 2)).card
    set m4 := (S.filter (fun O => orbitQ G 5 O O = 4)).card
    have hsum1 : m0 + m2 + m4 = 16 := by
      have hterm : ∀ O ∈ S, (1 : ℕ) =
          (if orbitQ G 5 O O = 0 then 1 else 0) +
          (if orbitQ G 5 O O = 2 then 1 else 0) +
          (if orbitQ G 5 O O = 4 then 1 else 0) := by
        intro O hO
        rcases hdiag_vals O hO with h | h | h <;> simp [h]
      have hs := Finset.sum_congr rfl hterm
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hm16, Finset.sum_add_distrib,
        Finset.sum_boole, Nat.cast_id] at hs
      exact hs.symm
    have hsum2 : 2 * m2 + 4 * m4 = 32 := by
      have hterm : ∀ O ∈ S, orbitQ G 5 O O =
          2 * (if orbitQ G 5 O O = 2 then 1 else 0) +
          4 * (if orbitQ G 5 O O = 4 then 1 else 0) := by
        intro O hO
        rcases hdiag_vals O hO with h | h | h <;> simp [h]
      have hs := Finset.sum_congr rfl hterm
      rw [htr32, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
      simp only [Finset.sum_boole, Nat.cast_id] at hs
      exact hs.symm
    omega
  exact ⟨hdiag_vals, hd1_8, hd2_8, htr32, hm0m4⟩

/-- **Theorem T5 & Theorem B.2 (Part 2 — Exact Row Block-Size Multisets `(n₀₅, n₁₄, n₂₃)`):**
For every `5`-orbit `Oₐ ∈ nonFixOrbits σ 5`, let `n₀₅, n₁₄, n₂₃` count the off-diagonal entries
`q_{Oₐ, O}` in `{0, 5}`, `{1, 4}`, `{2, 3}` respectively. Then:
- If `q_{Oₐ, Oₐ} ∈ {0, 4}`, `(n₀₅, n₁₄, n₂₃) ∈ {(0, 3, 12), (1, 0, 14)}`.
- If `q_{Oₐ, Oₐ} = 2`, `(n₀₅, n₁₄, n₂₃) ∈ {(0, 5, 10), (1, 2, 12)}`. -/
theorem srg85_order5_row_block_counts_T5_B2 (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hord : orderOf σ = 5)
    {Oa : Finset V} (hOa : Oa ∈ nonFixOrbits σ 5) :
    let rest := (nonFixOrbits σ 5).erase Oa
    let n05 := (rest.filter (fun O => orbitQ G 5 Oa O = 0 ∨ orbitQ G 5 Oa O = 5)).card
    let n14 := (rest.filter (fun O => orbitQ G 5 Oa O = 1 ∨ orbitQ G 5 Oa O = 4)).card
    let n23 := (rest.filter (fun O => orbitQ G 5 Oa O = 2 ∨ orbitQ G 5 Oa O = 3)).card
    ((orbitQ G 5 Oa Oa = 0 ∨ orbitQ G 5 Oa Oa = 4) →
      (n05 = 0 ∧ n14 = 3 ∧ n23 = 12) ∨ (n05 = 1 ∧ n14 = 0 ∧ n23 = 14)) ∧
    (orbitQ G 5 Oa Oa = 2 →
      (n05 = 0 ∧ n14 = 5 ∧ n23 = 10) ∨ (n05 = 1 ∧ n14 = 2 ∧ n23 = 12)) := by
  intro rest n05 n14 n23
  have hp5 : Nat.Prime 5 := by decide
  have ⟨_, hm16⟩ := srg85_order5_counts hG hord
  have ⟨hprops, _, _⟩ := nonFixOrbits_props hp5 hord
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(hprops Oa hOa).1]; exact hp5.pos)
  obtain ⟨hEq1, hEq2⟩ := srg85_orbit_prototype_eqs hG hp5 hord hOa hx
  have hrest_card : rest.card = 15 := by rw [Finset.card_erase_of_mem hOa, hm16]
  -- Rewrite sums in terms of orbitQ
  have hq_eq : ∀ O ∈ nonFixOrbits σ 5, (G.neighborFinset x ∩ O).card = orbitQ G 5 Oa O :=
    fun O hO => (orbitQ_eq_card hp5 hord hOa hO hx).symm
  have h1' : (G.neighborFinset x ∩ fixSet σ).card + orbitQ G 5 Oa Oa +
      ∑ O ∈ rest, orbitQ G 5 Oa O = 42 := by
    have hs := Finset.add_sum_erase (nonFixOrbits σ 5) (fun O => (G.neighborFinset x ∩ O).card) hOa
    rw [← hs, hq_eq Oa hOa] at hEq1
    have hcongr : ∑ O ∈ rest, (G.neighborFinset x ∩ O).card = ∑ O ∈ rest, orbitQ G 5 Oa O :=
      Finset.sum_congr rfl (fun O hO => hq_eq O (Finset.mem_of_mem_erase hO))
    rw [hcongr] at hEq1
    omega
  have h2' : 5 * (G.neighborFinset x ∩ fixSet σ).card + orbitQ G 5 Oa Oa +
      (orbitQ G 5 Oa Oa) ^ 2 + ∑ O ∈ rest, (orbitQ G 5 Oa O) ^ 2 = 126 := by
    have hs := Finset.add_sum_erase (nonFixOrbits σ 5)
      (fun O => ((G.neighborFinset x ∩ O).card) ^ 2) hOa
    rw [← hs, hq_eq Oa hOa] at hEq2
    have hcongr : ∑ O ∈ rest, ((G.neighborFinset x ∩ O).card) ^ 2 =
        ∑ O ∈ rest, (orbitQ G 5 Oa O) ^ 2 :=
      Finset.sum_congr rfl (fun O hO => by rw [hq_eq O (Finset.mem_of_mem_erase hO)])
    rw [hcongr] at hEq2
    omega
  -- Sum of counts: n05 + n14 + n23 = 15
  have hsum_cnt : n05 + n14 + n23 = 15 := by
    have hterm : ∀ O ∈ rest, (1 : ℕ) =
        (if orbitQ G 5 Oa O = 0 ∨ orbitQ G 5 Oa O = 5 then 1 else 0) +
        (if orbitQ G 5 Oa O = 1 ∨ orbitQ G 5 Oa O = 4 then 1 else 0) +
        (if orbitQ G 5 Oa O = 2 ∨ orbitQ G 5 Oa O = 3 then 1 else 0) := by
      intro O hO
      have hle := orbitQ_le_p hp5 hord hOa (Finset.mem_of_mem_erase hO)
      interval_cases (orbitQ G 5 Oa O) <;> decide
    have hs := Finset.sum_congr rfl hterm
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hrest_card, Finset.sum_add_distrib,
      Finset.sum_boole, Nat.cast_id] at hs
    exact hs.symm
  -- Key identity: ∑_{O ∈ rest} (5*q - q^2) = 4 * n14 + 6 * n23
  have hsum_quad : ∑ O ∈ rest, (5 * orbitQ G 5 Oa O - (orbitQ G 5 Oa O) ^ 2) =
      4 * n14 + 6 * n23 := by
    have hterm : ∀ O ∈ rest, 5 * orbitQ G 5 Oa O - (orbitQ G 5 Oa O) ^ 2 =
        4 * (if orbitQ G 5 Oa O = 1 ∨ orbitQ G 5 Oa O = 4 then 1 else 0) +
        6 * (if orbitQ G 5 Oa O = 2 ∨ orbitQ G 5 Oa O = 3 then 1 else 0) := by
      intro O hO
      have hle := orbitQ_le_p hp5 hord hOa (Finset.mem_of_mem_erase hO)
      interval_cases (orbitQ G 5 Oa O) <;> decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_boole, Nat.cast_id]
    rfl
  -- Relate ∑ (5*q - q^2) to 5*(∑ q) - ∑ q^2 using q^2 ≤ 5*q for q ≤ 5
  have hsum_split : (∑ O ∈ rest, (orbitQ G 5 Oa O) ^ 2) + (4 * n14 + 6 * n23) =
      5 * (∑ O ∈ rest, orbitQ G 5 Oa O) := by
    rw [← hsum_quad, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun O hO => ?_)
    have hle := orbitQ_le_p hp5 hord hOa (Finset.mem_of_mem_erase hO)
    have hq2_le : (orbitQ G 5 Oa O) ^ 2 ≤ 5 * orbitQ G 5 Oa O := by nlinarith
    omega
  -- Eliminate e and ∑ q and ∑ q^2: 4*n14 + 6*n23 = 84 + qa*(qa - 4) = 84 (for qa=0,4) or 80 (for qa=2)
  constructor
  · rintro (hqa | hqa)
    · rw [hqa] at h1' h2'; omega
    · rw [hqa] at h1' h2'; omega
  · intro hqa
    rw [hqa] at h1' h2'; omega

end Order5StructureT5B1B2

section CompositeAndSylow5T6

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `τ` commutes with `σ`, then `τ` preserves `fixSet σ`. -/
lemma commute_preserves_fixSet {σ τ : G ≃g G} (hcomm : σ * τ = τ * σ)
    {z : V} (hz : z ∈ fixSet σ) : τ z ∈ fixSet σ := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  calc
    σ (τ z) = (σ * τ) z := rfl
    _ = (τ * σ) z := by rw [hcomm]
    _ = τ (σ z) := rfl
    _ = τ z := by rw [hz]

/-- If `τ` commutes with an order-5 element `σ` and fixes `fixSet σ` pointwise, then
`5 ∣ (fixCard τ - 5)` (in particular `fixCard τ % 5 = 0`). -/
lemma commute_order5_fixCard_mod5 (hG : G.IsSRGWith 85 42 20 21)
    {σ τ : G ≃g G} (hordσ : orderOf σ = 5) (hcomm : σ * τ = τ * σ)
    (hsub : fixSet σ ⊆ fixSet τ) :
    fixCard τ % 5 = 0 := by
  have hp5 : Nat.Prime 5 := by decide
  have ⟨hf5, _⟩ := srg85_order5_counts hG hordσ
  have ⟨hprops, hpw, hbiU⟩ := nonFixOrbits_props hp5 hordσ
  -- Every σ-orbit intersecting fixSet τ is wholly contained in fixSet τ
  let fixOrbs := (nonFixOrbits σ 5).filter (fun O => O ⊆ fixSet τ)
  have hpart : fixSet τ \ fixSet σ = fixOrbs.biUnion id := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq, fixOrbs, Finset.mem_filter]
    constructor
    · rintro ⟨hvτ, hvσ⟩
      have hvs : v ∈ Finset.univ \ fixSet σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvσ⟩
      rw [← hbiU, Finset.mem_biUnion] at hvs
      obtain ⟨O, hO, hvO⟩ := hvs
      refine ⟨O, ⟨hO, fun y hy => ?_⟩, hvO⟩
      obtain ⟨k, _, rfl⟩ := (hprops O hO).2.2.2 v hvO y hy
      have hcommk : σ ^ k * τ = τ * σ ^ k := (Commute.pow_left hcomm k).eq
      have hvτ' : τ v = v := (Finset.mem_filter.mp hvτ).2
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      calc
        τ ((σ ^ k) v) = (τ * σ ^ k) v := rfl
        _ = (σ ^ k * τ) v := by rw [← hcommk]
        _ = (σ ^ k) (τ v) := rfl
        _ = (σ ^ k) v := by rw [hvτ']
    · rintro ⟨O, ⟨hO, hOsub⟩, hvO⟩
      exact ⟨hOsub hvO, Finset.disjoint_left.mp (hprops O hO).2.1 hvO⟩
  have hcard := congr_arg Finset.card hpart
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_biUnion
    (hpw.subset (fun O hO => (Finset.mem_filter.mp hO).1))] at hcard
  have hsum : ∑ O ∈ fixOrbs, (id O).card = 5 * fixOrbs.card := by
    simp only [id_eq]
    have hc : ∀ O ∈ fixOrbs, O.card = 5 := fun O hO => (hprops O (Finset.mem_filter.mp hO).1).1
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum] at hcard
  change fixCard τ - fixCard σ = 5 * fixOrbs.card at hcard
  have hle : fixCard σ ≤ fixCard τ := Finset.card_le_card hsub
  omega

/-- **Theorem T6 (Part 1 — No Element of Order 15):**
No `srg(85, 42, 20, 21)` has an automorphism of order `15`. -/
theorem srg85_no_order_15_T6 (hG : G.IsSRGWith 85 42 20 21) :
    ¬ ∃ h : G ≃g G, orderOf h = 15 := by
  rintro ⟨h, hord⟩
  have : Finite (G ≃g G) := finite_aut G
  set σ : G ≃g G := h ^ 3
  set τ : G ≃g G := h ^ 5
  have hordσ : orderOf σ = 5 := by rw [orderOf_pow, hord]; decide
  have hordτ : orderOf τ = 3 := by rw [orderOf_pow, hord]; decide
  have hcomm : σ * τ = τ * σ := by simp only [σ, τ, ← pow_add, add_comm]
  have hp3 : Nat.Prime 3 := by decide
  have ⟨hf5, _⟩ := srg85_order5_counts hG hordσ
  -- Step 1: τ must fix fixSet σ pointwise (no order-3 automorphism of C₅)
  have hsub : fixSet σ ⊆ fixSet τ := by
    by_contra hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨z, hzσ, hz_not_τ⟩ := hnsub
    have hτ_closed : ∀ v ∈ fixSet σ, τ v ∈ fixSet σ := fun v hv => commute_preserves_fixSet hcomm hv
    have hτ_pow_closed : ∀ v ∈ fixSet σ, ∀ k : ℕ, (τ ^ k) v ∈ fixSet σ := by
      intro v hv k
      induction k with
      | zero => simpa [RelIso.one_apply] using hv
      | succ k ih => rw [pow_succ', RelIso.mul_apply]; exact hτ_closed _ ih
    have hO_sub : gOrbit τ 3 z ⊆ fixSet σ := by
      intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact hτ_pow_closed z hzσ k
    have hO_card : (gOrbit τ 3 z).card = 3 := gOrbit_card hp3 hordτ hz_not_τ
    set R := fixSet σ \ gOrbit τ 3 z
    have hR_card : R.card = 2 := by
      unfold fixCard at hf5
      rw [Finset.card_sdiff_of_subset hO_sub, hf5, hO_card]
    -- τ preserves R (size 2) and has order 3, so τ fixes every element of R
    have hR_closed : ∀ v ∈ R, τ v ∈ R := by
      intro v hv
      obtain ⟨hvσ, hvnotO⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨hτ_closed v hvσ, fun hτvO => hvnotO ?_⟩
      have h1 : (τ ^ 2) (τ v) ∈ gOrbit τ 3 z := gOrbit_pow_mem hordτ hp3.pos z hτvO 2
      have h3 : (τ ^ 2) (τ v) = v := by
        change (τ ^ 2 * τ) v = v
        rw [← pow_succ, show 2 + 1 = 3 by rfl, ← hordτ, pow_orderOf_eq_one]; rfl
      rwa [h3] at h1
    have hR_fix : ∀ w ∈ R, w ∈ fixSet τ := by
      intro w hwR
      by_contra hwnf
      have hOw_sub : gOrbit τ 3 w ⊆ R := by
        intro v hv
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
        clear hk hv
        induction k with
        | zero => simpa [RelIso.one_apply] using hwR
        | succ k ih => rw [pow_succ', RelIso.mul_apply]; exact hR_closed _ ih
      have hle := Finset.card_le_card hOw_sub
      rw [gOrbit_card hp3 hordτ hwnf, hR_card] at hle
      omega
    -- Pick w ∈ R: its 2 neighbors in fixSet σ cannot meet the 3-orbit gOrbit τ 3 z
    obtain ⟨w, hwR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hwσ : w ∈ fixSet σ := (Finset.mem_sdiff.mp hwR).1
    have hwτ : w ∈ fixSet τ := hR_fix w hwR
    have hdisj_Nw : Disjoint (G.neighborFinset w ∩ fixSet σ) (gOrbit τ 3 z) := by
      rw [Finset.disjoint_left]
      intro u huN huO
      have hOin : gOrbit τ 3 z ∈ nonFixOrbits τ 3 :=
        Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_τ⟩, rfl⟩
      have hsub_u := (fix_adj_orbit_all_or_none hp3 hordτ hwτ hOin huO).1
        ((SimpleGraph.mem_neighborFinset G w u).mp (Finset.mem_inter.mp huN).1)
      have hO_sub_Nw : gOrbit τ 3 z ⊆ G.neighborFinset w ∩ fixSet σ :=
        Finset.subset_inter hsub_u hO_sub
      have hle := Finset.card_le_card hO_sub_Nw
      rw [hO_card, (srg85_order5_fix_deg_and_orbits hG hordσ hwσ).1] at hle
      omega
    have hNw_sub : G.neighborFinset w ∩ fixSet σ ⊆ R.erase w := by
      intro u hu
      obtain ⟨huw, huσ⟩ := Finset.mem_inter.mp hu
      have hunotO : u ∉ gOrbit τ 3 z := Finset.disjoint_left.mp hdisj_Nw hu
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G w u).mp huw)).symm,
        Finset.mem_sdiff.mpr ⟨huσ, hunotO⟩⟩
    have hle := Finset.card_le_card hNw_sub
    rw [(srg85_order5_fix_deg_and_orbits hG hordσ hwσ).1, Finset.card_erase_of_mem hwR, hR_card] at hle
    omega
  -- Step 2: fixCard τ % 5 = 0 contradicts T3 (fixCard τ ∈ {1, 7, 13, 19})
  have hmod5 := commute_order5_fixCard_mod5 hG hordσ hcomm hsub
  rcases srg85_prime_order_classification_T3 hG hp3 hordτ with
    ⟨h, _⟩ | ⟨_, hmem⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h7 | h13 | h19 <;> omega
  · omega
  · omega

/-- **Theorem T6 (Part 2 — No Element of Order 35):**
No `srg(85, 42, 20, 21)` has an automorphism of order `35`. -/
theorem srg85_no_order_35_T6 (hG : G.IsSRGWith 85 42 20 21) :
    ¬ ∃ h : G ≃g G, orderOf h = 35 := by
  rintro ⟨h, hord⟩
  have : Finite (G ≃g G) := finite_aut G
  set σ : G ≃g G := h ^ 7
  set τ : G ≃g G := h ^ 5
  have hordσ : orderOf σ = 5 := by rw [orderOf_pow, hord]; decide
  have hordτ : orderOf τ = 7 := by rw [orderOf_pow, hord]; decide
  have hcomm : σ * τ = τ * σ := by simp only [σ, τ, ← pow_add, add_comm]
  have hp7 : Nat.Prime 7 := by decide
  have ⟨hf5, _⟩ := srg85_order5_counts hG hordσ
  -- τ preserves fixSet σ (size 5) and has prime order 7 > 5, so τ fixes fixSet σ pointwise
  have hsub : fixSet σ ⊆ fixSet τ := by
    intro z hzσ
    by_contra hz_not_τ
    have hO_sub : gOrbit τ 7 z ⊆ fixSet σ := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      clear hk hv
      induction k with
      | zero => simpa [RelIso.one_apply] using hzσ
      | succ k ih => rw [pow_succ', RelIso.mul_apply]; exact commute_preserves_fixSet hcomm ih
    have hle := Finset.card_le_card hO_sub
    unfold fixCard at hf5
    rw [gOrbit_card hp7 hordτ hz_not_τ, hf5] at hle
    omega
  have hge5 : 5 ≤ fixCard τ := by
    have hle := Finset.card_le_card hsub
    change fixCard σ ≤ fixCard τ at hle
    omega
  rcases srg85_prime_order_classification_T3 hG hp7 hordτ with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hf1⟩ <;> omega

/-- **Theorem T6 (Part 3 — No Element of Order 25):**
No `srg(85, 42, 20, 21)` has an automorphism of order `25`. -/
theorem srg85_no_order_25_T6 (hG : G.IsSRGWith 85 42 20 21) :
    ¬ ∃ h : G ≃g G, orderOf h = 25 := by
  rintro ⟨h, hord⟩
  have : Finite (G ≃g G) := finite_aut G
  set σ : G ≃g G := h ^ 5
  have hordσ : orderOf σ = 5 := by rw [orderOf_pow, hord]; decide
  have hcomm : σ * h = h * σ := by simp only [σ, ← pow_succ, ← pow_succ']
  have ⟨hf5, _⟩ := srg85_order5_counts hG hordσ
  have hfix_sub : fixSet h ⊆ fixSet σ := by
    intro v hv
    have hv' : h v = v := (Finset.mem_filter.mp hv).2
    simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, σ]
    have hall : ∀ k : ℕ, (h ^ k) v = v := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hv']
    exact hall 5
  by_cases hact : ∃ z ∈ fixSet σ, h z ≠ z
  · -- Case 1: h acts nontrivially on fixSet σ (size 5), forming a single 5-cycle -> fixCard h = 0 (even!), contradicting T1
    obtain ⟨z, hzσ, hhz⟩ := hact
    have h5z : (h ^ 5) z = z := (Finset.mem_filter.mp hzσ).2
    have hpow5_z : ∀ q : ℕ, (h ^ (5 * q)) z = z := by
      intro q
      induction q with
      | zero => simp [RelIso.one_apply]
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, RelIso.mul_apply, h5z, ih]
    set S := (Finset.range 5).image (fun k => (h ^ k) z)
    have hS_sub : S ⊆ fixSet σ := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      clear hk hv
      induction k with
      | zero => simpa [RelIso.one_apply] using hzσ
      | succ k ih => rw [pow_succ', RelIso.mul_apply]; exact commute_preserves_fixSet hcomm ih
    have hS_card : S.card = 5 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range 5
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        by_contra hne
        have hdiff : ∀ a b : ℕ, a < b → b < 5 → (h ^ a) z = (h ^ b) z → False := by
          intro a b hab hb5 hab_eq
          set d := b - a
          have hd0 : 0 < d := by omega
          have hd5 : d < 5 := by omega
          have hdz : (h ^ d) z = z := by
            apply (h ^ a).injective
            have : h ^ a * h ^ d = h ^ b := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
            change (h ^ a * h ^ d) z = (h ^ a) z
            rw [this]; exact hab_eq.symm
          have hdu_fix : ∀ r : ℕ, (h ^ (d * r)) z = z := by
            intro r
            induction r with
            | zero => simp [RelIso.one_apply]
            | succ r ih => rw [Nat.mul_succ, pow_add, RelIso.mul_apply, hdz, ih]
          -- Find u < 5 with d * u % 5 = 1
          have hex_u : ∃ u : ℕ, d * u % 5 = 1 := by
            interval_cases d
            · exact ⟨1, by decide⟩
            · exact ⟨3, by decide⟩
            · exact ⟨2, by decide⟩
            · exact ⟨4, by decide⟩
          obtain ⟨u, hu⟩ := hex_u
          have hdiv : d * u = 5 * (d * u / 5) + 1 := by omega
          have hz1 := hdu_fix u
          rw [hdiv, pow_add, pow_one] at hz1
          have hhz1 : h z = z := by
            have : (h ^ (5 * (d * u / 5)) * h) z = (h * h ^ (5 * (d * u / 5))) z := by
              rw [(Commute.pow_left rfl _).eq]
            change (h ^ (5 * (d * u / 5)) * h) z = z at hz1
            rw [this] at hz1
            change h ((h ^ (5 * (d * u / 5))) z) = z at hz1
            rwa [hpow5_z] at hz1
          exact hhz hhz1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hdiff k₁ k₂ hlt h2 heq
        · exact hdiff k₂ k₁ hgt h1 heq.symm
    have hS_eq : S = fixSet σ := by
      unfold fixCard at hf5
      exact Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, hf5])
    have hfix_empty : fixSet h = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hvS : v ∈ S := hS_eq ▸ hfix_sub hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvS
      have hgv : h ((h ^ k) z) = (h ^ k) z := (Finset.mem_filter.mp hv).2
      have hcommk : h * h ^ k = h ^ k * h := (Commute.pow_right rfl k).eq
      have h1 : (h ^ k) (h z) = (h ^ k) z := by
        calc
          (h ^ k) (h z) = (h ^ k * h) z := rfl
          _ = (h * h ^ k) z := by rw [← hcommk]
          _ = h ((h ^ k) z) := rfl
          _ = (h ^ k) z := hgv
      exact hhz ((h ^ k).injective h1)
    have hf0 : fixCard h = 0 := by simp [fixCard, hfix_empty]
    have hodd := srg85_fixCard_odd_T1 hG h (by rw [hord]; decide)
    rw [hf0] at hodd
    exact (by decide : ¬ Odd 0) hodd
  · -- Case 2: h fixes fixSet σ pointwise; every x ∉ fixSet σ has h-orbit of size 25 -> 25 ∣ 80, impossible
    push Not at hact
    have h25_1 : h ^ 25 = 1 := by rw [← hord, pow_orderOf_eq_one]
    have h25_orbit_card : ∀ x ∉ fixSet σ, (gOrbit h 25 x).card = 25 := by
      intro x hx
      unfold gOrbit
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range 25
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        by_contra hne
        have hdiff : ∀ a b : ℕ, a < b → b < 25 → (h ^ a) x = (h ^ b) x → False := by
          intro a b hab hb25 hab_eq
          set d := b - a
          have hd0 : 0 < d := by omega
          have hd25 : d < 25 := by omega
          have hdx : (h ^ d) x = x := by
            apply (h ^ a).injective
            have : h ^ a * h ^ d = h ^ b := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
            change (h ^ a * h ^ d) x = (h ^ a) x
            rw [this]; exact hab_eq.symm
          -- Since 0 < d < 25, there exists u < 25 with (d * u) % 25 = 5
          have hex_u_all : ∀ a : Fin 25, a.val ≠ 0 → ∃ u : Fin 25, (a.val * u.val) % 25 = 5 := by
            decide
          obtain ⟨u, hu⟩ := hex_u_all ⟨d, hd25⟩ (ne_of_gt hd0)
          set m : ℕ := d * u.val
          have hm5 : m % 25 = 5 := hu
          have hdu_x : (h ^ m) x = x := by
            have hall : ∀ r : ℕ, (h ^ (d * r)) x = x := by
              intro r
              induction r with
              | zero => simp [RelIso.one_apply]
              | succ r ih => rw [Nat.mul_succ, pow_add, RelIso.mul_apply, hdx, ih]
            exact hall u.val
          have hmod : h ^ m = h ^ (m % 25) := by
            rw [← hord, pow_eq_pow_iff_modEq]
            exact (Nat.mod_modEq m (orderOf h)).symm
          rw [hmod, hm5] at hdu_x
          exact hx (by simp [fixSet, σ, hdu_x])
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hdiff k₁ k₂ hlt h2 heq
        · exact hdiff k₂ k₁ hgt h1 heq.symm
    -- Partition univ \ fixSet σ (size 80) into disjoint 25-orbits
    set O25 := (Finset.univ \ fixSet σ).image (gOrbit h 25)
    have hdisj_fix : ∀ x ∉ fixSet σ, Disjoint (gOrbit h 25 x) (fixSet σ) := by
      intro x hx
      rw [Finset.disjoint_left]
      intro y hy hyσ
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      have hσy : σ ((h ^ k) x) = (h ^ k) x := (Finset.mem_filter.mp hyσ).2
      have hcommk : σ * h ^ k = h ^ k * σ := (Commute.pow_right hcomm k).eq
      have h1 : (h ^ k) (σ x) = (h ^ k) x := by
        calc
          (h ^ k) (σ x) = (h ^ k * σ) x := rfl
          _ = (σ * h ^ k) x := by rw [← hcommk]
          _ = σ ((h ^ k) x) := rfl
          _ = (h ^ k) x := hσy
      exact hx (by simp [fixSet, (h ^ k).injective h1])
    have heq_of_mem : ∀ x ∉ fixSet σ, ∀ y ∈ gOrbit h 25 x, gOrbit h 25 y = gOrbit h 25 x := by
      intro x hx y hy
      have hy_nf : y ∉ fixSet σ := Finset.disjoint_left.mp (hdisj_fix x hx) hy
      have hsub : gOrbit h 25 y ⊆ gOrbit h 25 x := by
        intro z hz
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        exact gOrbit_pow_mem hord (by decide : 0 < 25) x hy r
      exact Finset.eq_of_subset_of_card_le hsub
        (by rw [h25_orbit_card x hx, h25_orbit_card y hy_nf])
    have hpw : (O25 : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hne
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hB
      have h1 := heq_of_mem xa (Finset.mem_sdiff.mp hxa).2 z hzA
      have h2 := heq_of_mem xb (Finset.mem_sdiff.mp hxb).2 z hzB
      exact hne (h1.symm.trans h2)
    have hbiU : O25.biUnion id = Finset.univ \ fixSet σ := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, O25, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨O, ⟨x, hx, rfl⟩, hv⟩
        exact Finset.disjoint_left.mp (hdisj_fix x hx) hv
      · intro hv
        exact ⟨gOrbit h 25 v, ⟨v, hv, rfl⟩, mem_gOrbit_self (by decide) v⟩
    have hcard80 : (Finset.univ \ fixSet σ).card = 80 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hG.card]
      change 85 - fixCard σ = 80
      omega
    rw [← hbiU, Finset.card_biUnion hpw] at hcard80
    have hsum25 : ∑ O ∈ O25, (id O).card = 25 * O25.card := by
      simp only [id_eq]
      have hc : ∀ O ∈ O25, O.card = 25 := by
        intro O hO
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        exact h25_orbit_card x (Finset.mem_sdiff.mp hx).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum25] at hcard80
    omega

/-- **Theorem T6 (Part 4 — No Subgroup of Order 25, including `ℤ₅ × ℤ₅`, via Burnside's Lemma):**
If `H ≤ Aut(G)` has order `25`, then by `srg85_no_order_25_T6` every non-identity element has
order `5` (hence `5` fixed points by T3), so Burnside's lemma gives `25 * #orbits = 85 + 24 * 5 = 205`,
contradiction! -/
theorem srg85_no_subgroup_card_25_T6 (hG : G.IsSRGWith 85 42 20 21) :
    ¬ ∃ H : Subgroup (G ≃g G), Nat.card H = 25 := by
  rintro ⟨H, hHcard⟩
  have : Finite (G ≃g G) := finite_aut G
  have : Fintype H := Fintype.ofFinite H
  have hcardH : Fintype.card H = 25 := by rwa [← Nat.card_eq_fintype_card]
  let _ : MulAction H V :=
    { smul := fun h v => (h : G ≃g G) v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H V
  -- Evaluate each term of ∑ h : H, card (fixedBy V h)
  have hterm : ∀ h : H, Fintype.card (MulAction.fixedBy V h) = if h = 1 then 85 else 5 := by
    intro h
    have hcard_eq : Fintype.card (MulAction.fixedBy V h) = fixCard (h : G ≃g G) := by
      refine Fintype.card_of_subtype (fixSet (h : G ≃g G)) (fun v => ?_)
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedBy]
      rfl
    rw [hcard_eq]
    by_cases h1 : h = 1
    · subst h1
      simp only [ite_true, Subgroup.coe_one, fixCard, fixSet, RelIso.one_apply,
        Finset.filter_true, Finset.card_univ, hG.card]
    · simp only [h1, ite_false]
      have hdvd : orderOf h ∣ 25 := by rw [← hcardH]; exact orderOf_dvd_card
      have hne1 : orderOf h ≠ 1 := by rwa [ne_eq, orderOf_eq_one_iff]
      have hcoe_ord : orderOf (h : G ≃g G) = orderOf h := Subgroup.orderOf_coe h
      have hne25 : orderOf h ≠ 25 := by
        intro h25
        exact srg85_no_order_25_T6 hG ⟨(h : G ≃g G), by rw [hcoe_ord, h25]⟩
      have hord5 : orderOf (h : G ≃g G) = 5 := by
        rw [hcoe_ord]
        have hle25 : orderOf h ≤ 25 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < orderOf h := orderOf_pos h
        interval_cases (orderOf h) <;> simp_all
      exact (srg85_order5_counts hG hord5).1
  rw [Finset.sum_congr rfl (fun h _ => hterm h)] at hburn
  have hsum205 : (∑ h : H, if h = 1 then 85 else 5) = 205 := by
    have hsplit : (Finset.univ : Finset H) = insert 1 ((Finset.univ : Finset H).erase 1) :=
      (Finset.insert_erase (Finset.mem_univ (1 : H))).symm
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert (Finset.notMem_erase 1 _)]
    simp only [ite_true]
    have hrest : ∑ h ∈ (Finset.univ : Finset H).erase 1, (if h = 1 then 85 else 5) =
        ∑ _h ∈ (Finset.univ : Finset H).erase 1, 5 :=
      Finset.sum_congr rfl (fun h hh => by simp [(Finset.mem_erase.mp hh).1])
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hcardH, smul_eq_mul]
  rw [hsum205, hcardH] at hburn
  omega

/-- **Theorem T6 (Part 4b — Explicit `ℤ₅ × ℤ₅` Obstruction):**
There is no injective group homomorphism `Multiplicative (ZMod 5 × ZMod 5) →* (G ≃g G)`. -/
theorem srg85_no_Z5_times_Z5_T6 (hG : G.IsSRGWith 85 42 20 21) :
    ¬ ∃ f : Multiplicative (ZMod 5 × ZMod 5) →* (G ≃g G), Function.Injective f := by
  rintro ⟨f, hinj⟩
  refine srg85_no_subgroup_card_25_T6 hG ⟨f.range, ?_⟩
  have heq : Nat.card f.range = Nat.card (Multiplicative (ZMod 5 × ZMod 5)) :=
    Nat.card_congr (Equiv.ofBijective (fun x => (⟨f x, ⟨x, rfl⟩⟩ : f.range))
      ⟨fun _ _ h => hinj (congr_arg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).symm
  rw [heq]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- **Theorem T6 (Part 5 — Sylow 5-Subgroup Order is `1` or `5`):**
`25` never divides `|Aut(G)|` for any `srg(85, 42, 20, 21)`. -/
theorem srg85_sylow5_not_dvd_25_T6 (hG : G.IsSRGWith 85 42 20 21) :
    ¬ 25 ∣ Nat.card (G ≃g G) := by
  intro hdvd
  have : Finite (G ≃g G) := finite_aut G
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G ≃g G) 5 (n := 2)
    (by simpa using hdvd)
  exact srg85_no_subgroup_card_25_T6 hG ⟨H, by simpa using hH⟩

end CompositeAndSylow5T6

section ReflectionObstructionsB4B5

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `ι` is an involution normalizing `⟨σ⟩` (`ι σ ι = σ` for `Z₁₀` or `ι σ ι = σ⁻¹` for `D₅`),
then `ι` preserves `fixSet σ` and permutes `nonFixOrbits σ 5`. -/
lemma norm_involution_preserves_fix_and_orbits {σ ι : G ≃g G}
    (hordσ : orderOf σ = 5) (hι2 : ι * ι = 1)
    (hnorm : ι * σ * ι = σ ∨ ι * σ * ι = σ⁻¹) :
    (∀ z ∈ fixSet σ, ι z ∈ fixSet σ) ∧
    (∀ O ∈ nonFixOrbits σ 5, O.image ι ∈ nonFixOrbits σ 5) := by
  have hp5 : Nat.Prime 5 := by decide
  have hιι : ∀ v, ι (ι v) = v := fun v => by
    have := DFunLike.congr_fun hι2 v
    simpa [RelIso.mul_apply, RelIso.one_apply] using this
  have hconj : (∀ v, σ (ι v) = ι (σ v)) ∨ (∀ w, σ (ι w) = ι (σ⁻¹ w)) := by
    rcases hnorm with h | h
    · left; intro v
      have h1 : ι * σ = σ * ι := by
        calc ι * σ = (ι * σ * ι) * ι := by simp [mul_assoc, hι2]
          _ = σ * ι := by rw [h]
      have := DFunLike.congr_fun h1 v
      exact this.symm
    · right; intro w
      have h1 : σ * ι = ι * σ⁻¹ := by
        calc σ * ι = (ι * ι) * (σ * ι) := by rw [hι2, one_mul]
          _ = ι * (ι * σ * ι) := by simp [mul_assoc]
          _ = ι * σ⁻¹ := by rw [h]
      exact DFunLike.congr_fun h1 w
  have hfix_pres : ∀ z ∈ fixSet σ, ι z ∈ fixSet σ := by
    intro z hz
    have hσz : σ z = z := (Finset.mem_filter.mp hz).2
    have hσinvz : σ⁻¹ z = z := by
      apply σ.injective; rw [RelIso.apply_inv_self, hσz]
    simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hconj with h | h
    · rw [h z, hσz]
    · rw [h z, hσinvz]
  refine ⟨hfix_pres, ?_⟩
  intro O hO
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
  have hx_nf : x ∉ fixSet σ := (Finset.mem_sdiff.mp hx).2
  have hιx_nf : ι x ∉ fixSet σ := by
    intro hmem
    have h1 := hfix_pres (ι x) hmem
    rw [hιι x] at h1
    exact hx_nf h1
  -- Show (gOrbit σ 5 x).image ι = gOrbit σ 5 (ι x)
  have himg : (gOrbit σ 5 x).image ι = gOrbit σ 5 (ι x) := by
    have hpow_conj : ∀ k : ℕ, ι ((σ ^ k) x) ∈ gOrbit σ 5 (ι x) := by
      intro k
      rcases hnorm with h | h
      · have hcomm : ι * σ = σ * ι := by
          calc ι * σ = (ι * σ * ι) * ι := by simp [mul_assoc, hι2]
            _ = σ * ι := by rw [h]
        have hcommk : ι * σ ^ k = σ ^ k * ι := (Commute.pow_right hcomm k).eq
        have heq : ι ((σ ^ k) x) = (σ ^ k) (ι x) := DFunLike.congr_fun hcommk x
        rw [heq]
        exact gOrbit_pow_mem hordσ hp5.pos (ι x) (mem_gOrbit_self hp5.pos (ι x)) k
      · have h5_1 : σ ^ 5 = 1 := by rw [← hordσ, pow_orderOf_eq_one]
        have hinv : σ⁻¹ = σ ^ 4 := by
          apply mul_left_cancel (a := σ)
          rw [mul_inv_cancel, ← pow_succ', h5_1]
        have hstep : ι * σ = σ ^ 4 * ι := by
          rw [← hinv]
          calc ι * σ = (ι * σ * ι) * ι := by simp [mul_assoc, hι2]
            _ = σ⁻¹ * ι := by rw [h]
        have hpow_eq : ∀ r : ℕ, ι ((σ ^ r) x) = (σ ^ (4 * r)) (ι x) := by
          intro r
          induction r with
          | zero => simp [RelIso.one_apply]
          | succ r ih =>
            calc
              ι ((σ ^ (r + 1)) x) = ι (σ ((σ ^ r) x)) := by rw [pow_succ']; rfl
              _ = (ι * σ) ((σ ^ r) x) := rfl
              _ = (σ ^ 4 * ι) ((σ ^ r) x) := by rw [hstep]
              _ = (σ ^ 4) (ι ((σ ^ r) x)) := rfl
              _ = (σ ^ 4) ((σ ^ (4 * r)) (ι x)) := by rw [ih]
              _ = (σ ^ (4 * (r + 1))) (ι x) := by
                change (σ ^ 4 * σ ^ (4 * r)) (ι x) = _
                rw [← pow_add, show 4 + 4 * r = 4 * (r + 1) by omega]
        rw [hpow_eq k]
        exact gOrbit_pow_mem hordσ hp5.pos (ι x) (mem_gOrbit_self hp5.pos (ι x)) (4 * k)
    have hsub : (gOrbit σ 5 x).image ι ⊆ gOrbit σ 5 (ι x) := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact hpow_conj k
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ ι.injective,
        gOrbit_card hp5 hordσ hx_nf, gOrbit_card hp5 hordσ hιx_nf])
  rw [himg]
  exact Finset.mem_image.mpr ⟨ι x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hιx_nf⟩, rfl⟩

/-- Explicit `C₅`-reflection coordinates on `fixSet σ`:
if `ι` is an involution normalizing `⟨σ⟩` and acting nontrivially on `fixSet σ`, then
`fixSet σ = {z₀, z₁, z₂, z₃, z₄}` with `C₅` cycle `z₀ ~ z₁ ~ z₂ ~ z₃ ~ z₄ ~ z₀`
and `ι z₀ = z₀`, `ι z₁ = z₄`, `ι z₂ = z₃`. -/
lemma order5_reflection_C5_coords (hG : G.IsSRGWith 85 42 20 21)
    {σ ι : G ≃g G} (hordσ : orderOf σ = 5) (hι2 : ι * ι = 1)
    (hnorm : ι * σ * ι = σ ∨ ι * σ * ι = σ⁻¹)
    (hrefl : ∃ z ∈ fixSet σ, ι z ≠ z) :
    ∃ z₀ z₁ z₂ z₃ z₄ : V,
      z₀ ∈ fixSet σ ∧ z₁ ∈ fixSet σ ∧ z₂ ∈ fixSet σ ∧ z₃ ∈ fixSet σ ∧ z₄ ∈ fixSet σ ∧
      z₁ ≠ z₄ ∧ z₂ ≠ z₃ ∧
      ι z₀ = z₀ ∧ ι z₁ = z₄ ∧ ι z₂ = z₃ ∧
      G.neighborFinset z₁ ∩ fixSet σ = {z₀, z₂} ∧
      G.neighborFinset z₄ ∩ fixSet σ = {z₀, z₃} ∧
      G.neighborFinset z₂ ∩ fixSet σ = {z₁, z₃} ∧
      G.neighborFinset z₃ ∩ fixSet σ = {z₂, z₄} := by
  have ⟨hf5, _⟩ := srg85_order5_counts hG hordσ
  have hιι : ∀ v, ι (ι v) = v := fun v => by
    have := DFunLike.congr_fun hι2 v
    simpa [RelIso.mul_apply, RelIso.one_apply] using this
  have hF_closed := (norm_involution_preserves_fix_and_orbits hordσ hι2 hnorm).1
  -- Since |fixSet σ| = 5 is odd, ι has at least one fixed point z₀ ∈ fixSet σ
  have hpar := card_involution_mod_two (fun v => ι v) hιι hF_closed
  unfold fixCard at hf5
  rw [hf5] at hpar
  obtain ⟨z₀, hz₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((fixSet σ).filter (fun v => ι v = v)).card)
  have hz₀ : z₀ ∈ fixSet σ := (Finset.mem_filter.mp hz₀_mem).1
  have hιz₀ : ι z₀ = z₀ := (Finset.mem_filter.mp hz₀_mem).2
  -- Extract the 2 neighbors {z₁, z₄} of z₀ in fixSet σ
  have hNz0_card : (G.neighborFinset z₀ ∩ fixSet σ).card = 2 :=
    (srg85_order5_fix_deg_and_orbits hG hordσ hz₀).1
  obtain ⟨z₁, z₄, h14_ne, hNz0⟩ := Finset.card_eq_two.mp hNz0_card
  have hz₁_mem : z₁ ∈ G.neighborFinset z₀ ∩ fixSet σ := by rw [hNz0]; simp
  have hz₄_mem : z₄ ∈ G.neighborFinset z₀ ∩ fixSet σ := by rw [hNz0]; simp
  have hz₁ : z₁ ∈ fixSet σ := (Finset.mem_inter.mp hz₁_mem).2
  have hz₄ : z₄ ∈ fixSet σ := (Finset.mem_inter.mp hz₄_mem).2
  have h01 : G.Adj z₀ z₁ := (SimpleGraph.mem_neighborFinset G z₀ z₁).mp (Finset.mem_inter.mp hz₁_mem).1
  have h04 : G.Adj z₀ z₄ := (SimpleGraph.mem_neighborFinset G z₀ z₄).mp (Finset.mem_inter.mp hz₄_mem).1
  have h10_ne : z₁ ≠ z₀ := (G.ne_of_adj h01).symm
  have h40_ne : z₄ ≠ z₀ := (G.ne_of_adj h04).symm
  -- Triangle-freeness of fixSet σ implies ¬ G.Adj z₁ z₄
  have hnot14 : ¬ G.Adj z₁ z₄ := by
    intro h14
    have h0 := (srg85_order5_fix_srg5 hG hordσ hz₁ hz₄ h14_ne).1 h14
    have : z₀ ∈ G.neighborFinset z₁ ∩ G.neighborFinset z₄ ∩ fixSet σ := by
      simp [SimpleGraph.mem_neighborFinset, h01.symm, h04.symm, hz₀]
    have hpos : 0 < (G.neighborFinset z₁ ∩ G.neighborFinset z₄ ∩ fixSet σ).card :=
      Finset.card_pos.mpr ⟨z₀, this⟩
    omega
  -- Extract z₂ = the unique neighbor of z₁ in fixSet σ other than z₀
  have hz₀_in_N1 : z₀ ∈ G.neighborFinset z₁ ∩ fixSet σ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₁ z₀).mpr h01.symm, hz₀⟩
  have hN1_erase : ((G.neighborFinset z₁ ∩ fixSet σ).erase z₀).card = 1 := by
    rw [Finset.card_erase_of_mem hz₀_in_N1, (srg85_order5_fix_deg_and_orbits hG hordσ hz₁).1]
  obtain ⟨z₂, hz₂_eq⟩ := Finset.card_eq_one.mp hN1_erase
  have hz₂_in : z₂ ∈ (G.neighborFinset z₁ ∩ fixSet σ).erase z₀ := by rw [hz₂_eq]; simp
  have h20_ne : z₂ ≠ z₀ := (Finset.mem_erase.mp hz₂_in).1
  have hz₂ : z₂ ∈ fixSet σ := (Finset.mem_inter.mp (Finset.mem_erase.mp hz₂_in).2).2
  have h12 : G.Adj z₁ z₂ :=
    (SimpleGraph.mem_neighborFinset G z₁ z₂).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hz₂_in).2).1
  have hN1 : G.neighborFinset z₁ ∩ fixSet σ = {z₀, z₂} := by
    rw [← Finset.insert_erase hz₀_in_N1, hz₂_eq]
  -- Extract z₃ = the unique neighbor of z₄ in fixSet σ other than z₀
  have hz₀_in_N4 : z₀ ∈ G.neighborFinset z₄ ∩ fixSet σ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₄ z₀).mpr h04.symm, hz₀⟩
  have hN4_erase : ((G.neighborFinset z₄ ∩ fixSet σ).erase z₀).card = 1 := by
    rw [Finset.card_erase_of_mem hz₀_in_N4, (srg85_order5_fix_deg_and_orbits hG hordσ hz₄).1]
  obtain ⟨z₃, hz₃_eq⟩ := Finset.card_eq_one.mp hN4_erase
  have hz₃_in : z₃ ∈ (G.neighborFinset z₄ ∩ fixSet σ).erase z₀ := by rw [hz₃_eq]; simp
  have h30_ne : z₃ ≠ z₀ := (Finset.mem_erase.mp hz₃_in).1
  have hz₃ : z₃ ∈ fixSet σ := (Finset.mem_inter.mp (Finset.mem_erase.mp hz₃_in).2).2
  have h43 : G.Adj z₄ z₃ :=
    (SimpleGraph.mem_neighborFinset G z₄ z₃).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hz₃_in).2).1
  have hN4 : G.neighborFinset z₄ ∩ fixSet σ = {z₀, z₃} := by
    rw [← Finset.insert_erase hz₀_in_N4, hz₃_eq]
  -- z₂ ≠ z₃ (else z₁ and z₄ would have ≥ 2 common F-neighbors {z₀, z₂}, contradicting srg5!)
  have h23_ne : z₂ ≠ z₃ := by
    intro h23; subst h23
    have h1 := (srg85_order5_fix_srg5 hG hordσ hz₁ hz₄ h14_ne).2 hnot14
    have hsub : ({z₀, z₂} : Finset V) ⊆ G.neighborFinset z₁ ∩ G.neighborFinset z₄ ∩ fixSet σ := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp [SimpleGraph.mem_neighborFinset, h01.symm, h04.symm, hz₀]
      · simp [SimpleGraph.mem_neighborFinset, h12, h43, hz₂]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h20_ne.symm, h1] at hle
    omega
  -- All 5 vertices are distinct, hence fixSet σ = {z₀, z₁, z₂, z₃, z₄}
  have h21_ne : z₂ ≠ z₁ := (G.ne_of_adj h12).symm
  have h24_ne : z₂ ≠ z₄ := fun h => hnot14 (h ▸ h12)
  have h34_ne : z₃ ≠ z₄ := (G.ne_of_adj h43).symm
  have h31_ne : z₃ ≠ z₁ := fun h => hnot14 (h ▸ h43).symm
  have hF_eq : fixSet σ = {z₀, z₁, z₂, z₃, z₄} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hf5, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair h34_ne]
      · simp [h23_ne, h24_ne]
      · simp [h21_ne.symm, h31_ne.symm, h14_ne]
      · simp [h10_ne.symm, h20_ne.symm, h30_ne.symm, h40_ne.symm]
  -- Determine N_F(z₂) = {z₁, z₃} and N_F(z₃) = {z₂, z₄}
  have hnot02 : ¬ G.Adj z₀ z₂ := by
    intro h02
    have : z₂ ∈ G.neighborFinset z₀ ∩ fixSet σ :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₀ z₂).mpr h02, hz₂⟩
    rw [hNz0] at this; simp [h21_ne, h24_ne] at this
  have hnot42 : ¬ G.Adj z₄ z₂ := by
    intro h42
    have : z₂ ∈ G.neighborFinset z₄ ∩ fixSet σ :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₄ z₂).mpr h42, hz₂⟩
    rw [hN4] at this; simp [h20_ne, h23_ne] at this
  have hN2 : G.neighborFinset z₂ ∩ fixSet σ = {z₁, z₃} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨h2v, hvF⟩ := Finset.mem_inter.mp hv
      rw [SimpleGraph.mem_neighborFinset] at h2v
      rw [hF_eq] at hvF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvF ⊢
      rcases hvF with rfl | rfl | rfl | rfl | rfl
      · exact (hnot02 h2v.symm).elim
      · exact Or.inl rfl
      · exact (G.irrefl h2v).elim
      · exact Or.inr rfl
      · exact (hnot42 h2v.symm).elim
    · rw [(srg85_order5_fix_deg_and_orbits hG hordσ hz₂).1, Finset.card_pair h31_ne.symm]
  have h23 : G.Adj z₂ z₃ := by
    have : z₃ ∈ G.neighborFinset z₂ ∩ fixSet σ := by rw [hN2]; simp
    exact (SimpleGraph.mem_neighborFinset G z₂ z₃).mp (Finset.mem_inter.mp this).1
  have hN3 : G.neighborFinset z₃ ∩ fixSet σ = {z₂, z₄} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h23.symm, hz₂⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h43.symm, hz₄⟩
    · rw [(srg85_order5_fix_deg_and_orbits hG hordσ hz₃).1, Finset.card_pair h24_ne]
  -- Now determine ι on F: ι preserves N_F(z₀) = {z₁, z₄}; if ι fixed z₁, it would fix all of F, contradicting hrefl
  have hι_N0 : ∀ v ∈ G.neighborFinset z₀ ∩ fixSet σ, ι v ∈ G.neighborFinset z₀ ∩ fixSet σ := by
    intro v hv
    obtain ⟨h0v, hvF⟩ := Finset.mem_inter.mp hv
    rw [SimpleGraph.mem_neighborFinset] at h0v
    refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₀ (ι v)).mpr ?_, hF_closed v hvF⟩
    have := (ι.map_rel_iff (a := z₀) (b := v)).mpr h0v
    rwa [hιz₀] at this
  have hιz1_in : ι z₁ ∈ ({z₁, z₄} : Finset V) := by
    rw [← hNz0]; exact hι_N0 z₁ hz₁_mem
  have hιz1 : ι z₁ = z₄ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hιz1_in
    rcases hιz1_in with hfix1 | hswap14
    · -- If ι z₁ = z₁, then ι fixes z₄, z₂, z₃ too -> fixes all of F, contradicting hrefl
      exfalso
      have hιz4 : ι z₄ = z₄ := by
        have h4in : ι z₄ ∈ ({z₁, z₄} : Finset V) := by rw [← hNz0]; exact hι_N0 z₄ hz₄_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at h4in
        rcases h4in with h41 | h44
        · exact (h14_ne (ι.injective (hfix1.trans h41.symm))).elim
        · exact h44
      have hιz2 : ι z₂ = z₂ := by
        have h2in : ι z₂ ∈ G.neighborFinset z₁ ∩ fixSet σ := by
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₁ (ι z₂)).mpr ?_,
            hF_closed z₂ hz₂⟩
          have := (ι.map_rel_iff (a := z₁) (b := z₂)).mpr h12
          rwa [hfix1] at this
        rw [hN1] at h2in
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2in
        rcases h2in with h20 | h22
        · exact (h20_ne (ι.injective (h20.trans hιz₀.symm))).elim
        · exact h22
      have hιz3 : ι z₃ = z₃ := by
        have h3in : ι z₃ ∈ G.neighborFinset z₄ ∩ fixSet σ := by
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₄ (ι z₃)).mpr ?_,
            hF_closed z₃ hz₃⟩
          have := (ι.map_rel_iff (a := z₄) (b := z₃)).mpr h43
          rwa [hιz4] at this
        rw [hN4] at h3in
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3in
        rcases h3in with h30 | h33
        · exact (h30_ne (ι.injective (h30.trans hιz₀.symm))).elim
        · exact h33
      obtain ⟨z, hzF, hιz_ne⟩ := hrefl
      rw [hF_eq] at hzF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
      rcases hzF with rfl | rfl | rfl | rfl | rfl <;> exact hιz_ne ‹_›
    · exact hswap14
  -- Since ι z₁ = z₄ and ι z₀ = z₀, ι maps N_F(z₁) = {z₀, z₂} to N_F(z₄) = {z₀, z₃}, forcing ι z₂ = z₃
  have hιz2 : ι z₂ = z₃ := by
    have h2in : ι z₂ ∈ G.neighborFinset z₄ ∩ fixSet σ := by
      refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z₄ (ι z₂)).mpr ?_,
        hF_closed z₂ hz₂⟩
      have := (ι.map_rel_iff (a := z₁) (b := z₂)).mpr h12
      rwa [hιz1] at this
    rw [hN4] at h2in
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2in
    rcases h2in with h20 | h23
    · exact (h20_ne (ι.injective (h20.trans hιz₀.symm))).elim
    · exact h23
  exact ⟨z₀, z₁, z₂, z₃, z₄, hz₀, hz₁, hz₂, hz₃, hz₄, h14_ne, h23_ne, hιz₀, hιz1, hιz2,
    hN1, hN4, hN2, hN3⟩

/-- Norm identity `∑_{O} (e_{zₐ, O} - e_{z_b, O})² = 8` for any two distinct fixed points `zₐ ≠ z_b`. -/
lemma order5_e_diff_sq_sum_eq_8 (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hordσ : orderOf σ = 5)
    {za zb : V} (hza : za ∈ fixSet σ) (hzb : zb ∈ fixSet σ) (hne : za ≠ zb) :
    ∑ O ∈ nonFixOrbits σ 5, ((eInd G za O : ℤ) - (eInd G zb O : ℤ)) ^ 2 = 8 := by
  have ha8 : (adjOrbits σ 5 za).card = 8 := (srg85_order5_fix_deg_and_orbits hG hordσ hza).2
  have hb8 : (adjOrbits σ 5 zb).card = 8 := (srg85_order5_fix_deg_and_orbits hG hordσ hzb).2
  have hab4 : (adjOrbits σ 5 za ∩ adjOrbits σ 5 zb).card = 4 :=
    srg85_order5_fixed_orbit_overlap hG hordσ hza hzb hne
  have hsum_a : ∑ O ∈ nonFixOrbits σ 5, ((eInd G za O : ℤ)) ^ 2 = 8 := by
    have hterm : ∀ O ∈ nonFixOrbits σ 5, ((eInd G za O : ℤ)) ^ 2 =
        if O ⊆ G.neighborFinset za then (1 : ℤ) else 0 := fun O _ => by
      unfold eInd; by_cases h : O ⊆ G.neighborFinset za <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    exact_mod_cast ha8
  have hsum_b : ∑ O ∈ nonFixOrbits σ 5, ((eInd G zb O : ℤ)) ^ 2 = 8 := by
    have hterm : ∀ O ∈ nonFixOrbits σ 5, ((eInd G zb O : ℤ)) ^ 2 =
        if O ⊆ G.neighborFinset zb then (1 : ℤ) else 0 := fun O _ => by
      unfold eInd; by_cases h : O ⊆ G.neighborFinset zb <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    exact_mod_cast hb8
  have hsum_ab : ∑ O ∈ nonFixOrbits σ 5, (eInd G za O : ℤ) * (eInd G zb O : ℤ) = 4 := by
    have hterm : ∀ O ∈ nonFixOrbits σ 5, (eInd G za O : ℤ) * (eInd G zb O : ℤ) =
        if (O ⊆ G.neighborFinset za ∧ O ⊆ G.neighborFinset zb) then (1 : ℤ) else 0 := fun O _ => by
      unfold eInd
      by_cases h1 : O ⊆ G.neighborFinset za <;> by_cases h2 : O ⊆ G.neighborFinset zb <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    have heq : (nonFixOrbits σ 5).filter (fun O => O ⊆ G.neighborFinset za ∧ O ⊆ G.neighborFinset zb) =
        adjOrbits σ 5 za ∩ adjOrbits σ 5 zb := by
      ext O; simp [adjOrbits]; tauto
    rw [heq]
    exact_mod_cast hab4
  have hexp : ∑ O ∈ nonFixOrbits σ 5, ((eInd G za O : ℤ) - (eInd G zb O : ℤ)) ^ 2 =
      (∑ O ∈ nonFixOrbits σ 5, ((eInd G za O : ℤ)) ^ 2) -
      2 * (∑ O ∈ nonFixOrbits σ 5, (eInd G za O : ℤ) * (eInd G zb O : ℤ)) +
      (∑ O ∈ nonFixOrbits σ 5, ((eInd G zb O : ℤ)) ^ 2) := by
    have hterm : ∀ O ∈ nonFixOrbits σ 5,
        ((eInd G za O : ℤ) - (eInd G zb O : ℤ)) ^ 2 =
        ((eInd G za O : ℤ)) ^ 2 - 2 * ((eInd G za O : ℤ) * (eInd G zb O : ℤ)) +
        ((eInd G zb O : ℤ)) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hexp, hsum_a, hsum_b, hsum_ab]
  norm_num

/-- **Theorem B.4 (`d5:refl:12`, `d5:refl:16`, `z10:refl:12`, `z10:refl:16` are UNSAT):**
For any `D₅` or `Z₁₀` subgroup `⟨σ, ι⟩ ≤ Aut(G)` where the involution `ι` acts as a
reflection on `fixSet σ`, at most `8` of the `16` `σ`-orbits can be preserved setwise by `ι`. -/
theorem srg85_refl_fixed_orbits_le_8_B4 (hG : G.IsSRGWith 85 42 20 21)
    {σ ι : G ≃g G} (hordσ : orderOf σ = 5) (hι2 : ι * ι = 1)
    (hnorm : ι * σ * ι = σ ∨ ι * σ * ι = σ⁻¹)
    (hrefl : ∃ z ∈ fixSet σ, ι z ≠ z) :
    ((nonFixOrbits σ 5).filter (fun O => O.image ι = O)).card ≤ 8 := by
  have ⟨_, hm16⟩ := srg85_order5_counts hG hordσ
  obtain ⟨z₀, z₁, z₂, z₃, z₄, _, hz₁, _, _, hz₄, h14_ne, _, _, hιz1, _, _, _, _, _⟩ :=
    order5_reflection_C5_coords hG hordσ hι2 hnorm hrefl
  set fixedOrbs := (nonFixOrbits σ 5).filter (fun O => O.image ι = O)
  let v1 : Finset V → ℤ := fun O => (eInd G z₁ O : ℤ) - (eInd G z₄ O : ℤ)
  have hnorm8 : ∑ O ∈ nonFixOrbits σ 5, (v1 O) ^ 2 = 8 :=
    order5_e_diff_sq_sum_eq_8 hG hordσ hz₁ hz₄ h14_ne
  -- v1 vanishes on every ι-fixed orbit
  have hv1_zero : ∀ O ∈ fixedOrbs, v1 O = 0 := by
    intro O hO
    have hOimg : O.image ι = O := (Finset.mem_filter.mp hO).2
    have hiff : O ⊆ G.neighborFinset z₁ ↔ O ⊆ G.neighborFinset z₄ := by
      constructor
      · intro hsub w hw
        rw [← hOimg] at hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        have h1u : G.Adj z₁ u := (SimpleGraph.mem_neighborFinset G z₁ u).mp (hsub hu)
        have h4ιu := (ι.map_rel_iff (a := z₁) (b := u)).mpr h1u
        rw [hιz1] at h4ιu
        exact (SimpleGraph.mem_neighborFinset G z₄ (ι u)).mpr h4ιu
      · intro hsub u hu
        have hιu : ι u ∈ O := by rw [← hOimg]; exact Finset.mem_image_of_mem ι hu
        have h4ιu : G.Adj z₄ (ι u) := (SimpleGraph.mem_neighborFinset G z₄ (ι u)).mp (hsub hιu)
        rw [← hιz1] at h4ιu
        exact (SimpleGraph.mem_neighborFinset G z₁ u).mpr ((ι.map_rel_iff (a := z₁) (b := u)).mp h4ιu)
    simp only [v1, eInd]
    by_cases h : O ⊆ G.neighborFinset z₁
    · rw [if_pos h, if_pos (hiff.mp h)]; ring
    · rw [if_neg h, if_neg (fun h4 => h (hiff.mpr h4))]; ring
  have hv1_le1 : ∀ O : Finset V, (v1 O) ^ 2 ≤ 1 := by
    intro O
    simp only [v1, eInd]
    by_cases h1 : O ⊆ G.neighborFinset z₁ <;> by_cases h4 : O ⊆ G.neighborFinset z₄ <;>
      simp [h1, h4]
  have hsum_le : ∑ O ∈ nonFixOrbits σ 5, (v1 O) ^ 2 ≤
      ((nonFixOrbits σ 5 \ fixedOrbs).card : ℤ) := by
    have hsplit : nonFixOrbits σ 5 = fixedOrbs ∪ (nonFixOrbits σ 5 \ fixedOrbs) := by
      rw [Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hdisj : Disjoint fixedOrbs (nonFixOrbits σ 5 \ fixedOrbs) := Finset.disjoint_sdiff
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj]
    have hzero : ∑ O ∈ fixedOrbs, (v1 O) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun O hO => by rw [hv1_zero O hO]; norm_num)
    rw [hzero, zero_add]
    calc
      ∑ O ∈ nonFixOrbits σ 5 \ fixedOrbs, (v1 O) ^ 2
          ≤ ∑ _O ∈ nonFixOrbits σ 5 \ fixedOrbs, (1 : ℤ) :=
            Finset.sum_le_sum (fun O _ => hv1_le1 O)
      _ = ((nonFixOrbits σ 5 \ fixedOrbs).card : ℤ) := by simp
  rw [hnorm8] at hsum_le
  have hle16 : fixedOrbs.card ≤ 16 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hm16)
  have hsdiff : (nonFixOrbits σ 5 \ fixedOrbs).card = 16 - fixedOrbs.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hm16]
  rw [hsdiff] at hsum_le
  have h8le : 8 ≤ 16 - fixedOrbs.card := by exact_mod_cast hsum_le
  omega

/-- **Theorem B.5 (Part 1 — Mod-2 Support Filter for Reflection `e`-Matrices):**
With `C₅`-reflection coordinates `z₁ ↔ z₄` and `z₂ ↔ z₃`, the supports of
`v₁(O) = e_{z₁, O} - e_{z₄, O}` and `v₂(O) = e_{z₂, O} - e_{z₃, O}` MUST BE DISTINCT
(`∃ O, (v₁ O = 0) ≠ (v₂ O = 0)`). This is the exact filter reducing `refl:4` from 55 to 27
and `refl:0` from 19 to 15. -/
theorem srg85_refl_mod2_support_filter_B5 (hG : G.IsSRGWith 85 42 20 21)
    {σ : G ≃g G} (hordσ : orderOf σ = 5)
    {z₀ z₁ z₂ z₃ z₄ : V}
    (hz₁ : z₁ ∈ fixSet σ) (hz₂ : z₂ ∈ fixSet σ) (hz₃ : z₃ ∈ fixSet σ) (hz₄ : z₄ ∈ fixSet σ)
    (h23_ne : z₂ ≠ z₃)
    (hN1 : G.neighborFinset z₁ ∩ fixSet σ = {z₀, z₂})
    (hN4 : G.neighborFinset z₄ ∩ fixSet σ = {z₀, z₃})
    (hN2 : G.neighborFinset z₂ ∩ fixSet σ = {z₁, z₃})
    (hN3 : G.neighborFinset z₃ ∩ fixSet σ = {z₂, z₄})
    (h02_ne : z₀ ≠ z₂) (h03_ne : z₀ ≠ z₃) (h13_ne : z₁ ≠ z₃) (h24_ne : z₂ ≠ z₄) :
    ∃ O ∈ nonFixOrbits σ 5,
      ((eInd G z₁ O : ℤ) - (eInd G z₄ O : ℤ) = 0) ≠
      ((eInd G z₂ O : ℤ) - (eInd G z₃ O : ℤ) = 0) := by
  let v1 : Finset V → ℤ := fun O => (eInd G z₁ O : ℤ) - (eInd G z₄ O : ℤ)
  let v2 : Finset V → ℤ := fun O => (eInd G z₂ O : ℤ) - (eInd G z₃ O : ℤ)
  -- Key integer identity from subtracting (B2) rows: v2 Ob = ∑ Oa, (v2 Oa - v1 Oa) * orbitQ G 5 Oa Ob
  have hB5_eq : ∀ Ob ∈ nonFixOrbits σ 5,
      v2 Ob = ∑ Oa ∈ nonFixOrbits σ 5, (v2 Oa - v1 Oa) * (orbitQ G 5 Oa Ob : ℤ) := by
    intro Ob hOb
    have hB2_1 := srg85_order5_fixed_orbit_eq_B2 hG hordσ hz₁ hOb
    have hB2_4 := srg85_order5_fixed_orbit_eq_B2 hG hordσ hz₄ hOb
    have hB2_2 := srg85_order5_fixed_orbit_eq_B2 hG hordσ hz₂ hOb
    have hB2_3 := srg85_order5_fixed_orbit_eq_B2 hG hordσ hz₃ hOb
    rw [hN1, Finset.sum_pair h02_ne] at hB2_1
    rw [hN4, Finset.sum_pair h03_ne] at hB2_4
    rw [hN2, Finset.sum_pair h13_ne] at hB2_2
    rw [hN3, Finset.sum_pair h24_ne] at hB2_3
    have h1Z : (eInd G z₁ Ob : ℤ) + ((eInd G z₀ Ob : ℤ) + (eInd G z₂ Ob : ℤ)) +
        ∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₁ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) = 21 := by
      exact_mod_cast hB2_1
    have h4Z : (eInd G z₄ Ob : ℤ) + ((eInd G z₀ Ob : ℤ) + (eInd G z₃ Ob : ℤ)) +
        ∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₄ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) = 21 := by
      exact_mod_cast hB2_4
    have h2Z : (eInd G z₂ Ob : ℤ) + ((eInd G z₁ Ob : ℤ) + (eInd G z₃ Ob : ℤ)) +
        ∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₂ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) = 21 := by
      exact_mod_cast hB2_2
    have h3Z : (eInd G z₃ Ob : ℤ) + ((eInd G z₂ Ob : ℤ) + (eInd G z₄ Ob : ℤ)) +
        ∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₃ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) = 21 := by
      exact_mod_cast hB2_3
    have hsum_comb :
        ∑ Oa ∈ nonFixOrbits σ 5, (v2 Oa - v1 Oa) * (orbitQ G 5 Oa Ob : ℤ) =
        (∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₂ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ)) -
        (∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₃ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ)) -
        (∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₁ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ)) +
        (∑ Oa ∈ nonFixOrbits σ 5, (eInd G z₄ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ)) := by
      have hterm : ∀ Oa ∈ nonFixOrbits σ 5,
          (v2 Oa - v1 Oa) * (orbitQ G 5 Oa Ob : ℤ) =
          (eInd G z₂ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) -
          (eInd G z₃ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) -
          (eInd G z₁ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) +
          (eInd G z₄ Oa : ℤ) * (orbitQ G 5 Oa Ob : ℤ) := fun _ _ => by simp only [v1, v2]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
    rw [hsum_comb]
    simp only [v2]
    linarith
  -- If supp(v1) = supp(v2), then 2 ∣ (v2 Oa - v1 Oa) for all Oa, forcing 2 ∣ v2 Ob, hence v2 Ob = 0
  by_contra hsame
  push Not at hsame
  have heven_diff : ∀ Oa ∈ nonFixOrbits σ 5, (2 : ℤ) ∣ (v2 Oa - v1 Oa) := by
    intro Oa hOa
    have hiff : v1 Oa = 0 ↔ v2 Oa = 0 := eq_iff_iff.mp (hsame Oa hOa)
    simp only [v1, v2, eInd] at hiff ⊢
    by_cases h1 : Oa ⊆ G.neighborFinset z₁ <;> by_cases h4 : Oa ⊆ G.neighborFinset z₄ <;>
      by_cases h2 : Oa ⊆ G.neighborFinset z₂ <;> by_cases h3 : Oa ⊆ G.neighborFinset z₃ <;>
      simp [h1, h4, h2, h3] at hiff ⊢
  have hv2_zero : ∀ Ob ∈ nonFixOrbits σ 5, v2 Ob = 0 := by
    intro Ob hOb
    have h2dvd : (2 : ℤ) ∣ v2 Ob := by
      rw [hB5_eq Ob hOb]
      exact Finset.dvd_sum (fun Oa hOa => dvd_mul_of_dvd_left (heven_diff Oa hOa) _)
    simp only [v2, eInd] at h2dvd ⊢
    by_cases h2 : Ob ⊆ G.neighborFinset z₂ <;> by_cases h3 : Ob ⊆ G.neighborFinset z₃ <;>
      simp [h2, h3] at h2dvd ⊢
  have hnorm8 := order5_e_diff_sq_sum_eq_8 hG hordσ hz₂ hz₃ h23_ne
  have hnorm0 : ∑ O ∈ nonFixOrbits σ 5, (v2 O) ^ 2 = 0 :=
    Finset.sum_eq_zero (fun O hO => by rw [hv2_zero O hO]; norm_num)
  change ∑ O ∈ nonFixOrbits σ 5, (v2 O) ^ 2 = 8 at hnorm8
  omega

/-- **Theorem B.5 (Part 2 — `d5:refl:8` and `z10:refl:8` are UNSAT):**
For any `D₅` or `Z₁₀` subgroup `⟨σ, ι⟩ ≤ Aut(G)` where `ι` acts as a reflection on `fixSet σ`,
strictly fewer than `8` of the `16` `σ`-orbits can be preserved setwise by `ι`.
Together with Theorem B.4, this completely eliminates `d5:refl:{8,12,16}` and `z10:refl:{8,12,16}`! -/
theorem srg85_refl_fixed_orbits_lt_8_B5 (hG : G.IsSRGWith 85 42 20 21)
    {σ ι : G ≃g G} (hordσ : orderOf σ = 5) (hι2 : ι * ι = 1)
    (hnorm : ι * σ * ι = σ ∨ ι * σ * ι = σ⁻¹)
    (hrefl : ∃ z ∈ fixSet σ, ι z ≠ z) :
    ((nonFixOrbits σ 5).filter (fun O => O.image ι = O)).card < 8 := by
  have hle8 := srg85_refl_fixed_orbits_le_8_B4 hG hordσ hι2 hnorm hrefl
  by_contra hnotlt
  have heq8 : ((nonFixOrbits σ 5).filter (fun O => O.image ι = O)).card = 8 := by omega
  have ⟨_, hm16⟩ := srg85_order5_counts hG hordσ
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hz₀, hz₁, hz₂, hz₃, hz₄, h14_ne, h23_ne, _, hιz1, hιz2,
    hN1, hN4, hN2, hN3⟩ := order5_reflection_C5_coords hG hordσ hι2 hnorm hrefl
  -- Distinctness of pairs needed for Finset.sum_pair in B.5
  have h02_ne : z₀ ≠ z₂ := by
    have hcard := (srg85_order5_fix_deg_and_orbits hG hordσ hz₁).1
    rw [hN1] at hcard
    intro h; subst h; simp at hcard
  have h03_ne : z₀ ≠ z₃ := by
    have hcard := (srg85_order5_fix_deg_and_orbits hG hordσ hz₄).1
    rw [hN4] at hcard
    intro h; subst h; simp at hcard
  have h13_ne : z₁ ≠ z₃ := by
    have hcard := (srg85_order5_fix_deg_and_orbits hG hordσ hz₂).1
    rw [hN2] at hcard
    intro h; subst h; simp at hcard
  have h24_ne : z₂ ≠ z₄ := by
    have hcard := (srg85_order5_fix_deg_and_orbits hG hordσ hz₃).1
    rw [hN3] at hcard
    intro h; subst h; simp at hcard
  set fixedOrbs := (nonFixOrbits σ 5).filter (fun O => O.image ι = O)
  set movedOrbs := nonFixOrbits σ 5 \ fixedOrbs
  have hmoved8 : movedOrbs.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hm16, heq8]
  -- Helper: any ι-antisymmetric {-1,0,1} vector with ∑ v² = 8 and vanishing on fixedOrbs
  -- must satisfy v O = 0 ↔ O ∈ fixedOrbs
  have hsupp_eq : ∀ {za zb : V}, za ∈ fixSet σ → zb ∈ fixSet σ → za ≠ zb → ι za = zb →
      ∀ O ∈ nonFixOrbits σ 5,
        ((eInd G za O : ℤ) - (eInd G zb O : ℤ) = 0) ↔ O ∈ fixedOrbs := by
    intro za zb hza hzb hne hιab
    let v : Finset V → ℤ := fun O => (eInd G za O : ℤ) - (eInd G zb O : ℤ)
    have hv_zero_fixed : ∀ O ∈ fixedOrbs, v O = 0 := by
      intro O hO
      have hOimg : O.image ι = O := (Finset.mem_filter.mp hO).2
      have hiff : O ⊆ G.neighborFinset za ↔ O ⊆ G.neighborFinset zb := by
        constructor
        · intro hsub w hw
          rw [← hOimg] at hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          have hau : G.Adj za u := (SimpleGraph.mem_neighborFinset G za u).mp (hsub hu)
          have hbιu := (ι.map_rel_iff (a := za) (b := u)).mpr hau
          rw [hιab] at hbιu
          exact (SimpleGraph.mem_neighborFinset G zb (ι u)).mpr hbιu
        · intro hsub u hu
          have hιu : ι u ∈ O := by rw [← hOimg]; exact Finset.mem_image_of_mem ι hu
          have hbιu : G.Adj zb (ι u) := (SimpleGraph.mem_neighborFinset G zb (ι u)).mp (hsub hιu)
          rw [← hιab] at hbιu
          exact (SimpleGraph.mem_neighborFinset G za u).mpr ((ι.map_rel_iff (a := za) (b := u)).mp hbιu)
      simp only [v, eInd]
      by_cases h : O ⊆ G.neighborFinset za
      · rw [if_pos h, if_pos (hiff.mp h)]; ring
      · rw [if_neg h, if_neg (fun hb => h (hiff.mpr hb))]; ring
    have hv_le1 : ∀ O : Finset V, (v O) ^ 2 ≤ 1 := by
      intro O; simp only [v, eInd]
      by_cases h1 : O ⊆ G.neighborFinset za <;> by_cases h2 : O ⊆ G.neighborFinset zb <;>
        simp [h1, h2]
    have hnorm8 : ∑ O ∈ movedOrbs, (v O) ^ 2 = 8 := by
      have htot := order5_e_diff_sq_sum_eq_8 hG hordσ hza hzb hne
      have hsplit : nonFixOrbits σ 5 = fixedOrbs ∪ movedOrbs := by
        rw [Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff] at htot
      have hz0 : ∑ O ∈ fixedOrbs, (v O) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun O hO => by rw [hv_zero_fixed O hO]; norm_num)
      change (∑ O ∈ fixedOrbs, (v O) ^ 2) + (∑ O ∈ movedOrbs, (v O) ^ 2) = 8 at htot
      linarith
    have hv_nz_moved : ∀ O ∈ movedOrbs, v O ≠ 0 := by
      intro O hO hv0
      have hsum_le : ∑ O' ∈ movedOrbs, (v O') ^ 2 ≤ 7 := by
        have hsplit := Finset.add_sum_erase movedOrbs (fun O' => (v O') ^ 2) hO
        rw [← hsplit, hv0]
        have hrest : ∑ O' ∈ movedOrbs.erase O, (v O') ^ 2 ≤
            ∑ _O' ∈ movedOrbs.erase O, (1 : ℤ) :=
          Finset.sum_le_sum (fun O' _ => hv_le1 O')
        simp only [Finset.sum_const, Finset.card_erase_of_mem hO, hmoved8, nsmul_eq_mul,
          mul_one] at hrest
        norm_num at hrest ⊢
        linarith
      omega
    intro O hO
    constructor
    · intro hv0
      by_contra hnotf
      exact hv_nz_moved O (Finset.mem_sdiff.mpr ⟨hO, hnotf⟩) hv0
    · exact hv_zero_fixed O
  -- Both v1 and v2 have identical support movedOrbs, contradicting Theorem B.5 Part 1!
  obtain ⟨O, hO, hne_supp⟩ := srg85_refl_mod2_support_filter_B5 hG hordσ hz₁ hz₂ hz₃ hz₄
    h23_ne hN1 hN4 hN2 hN3 h02_ne h03_ne h13_ne h24_ne
  have h1 := hsupp_eq hz₁ hz₄ h14_ne hιz1 O hO
  have h2 := hsupp_eq hz₂ hz₃ h23_ne hιz2 O hO
  exact hne_supp (propext (h1.trans h2.symm))

end ReflectionObstructionsB4B5

section Fin85MasterSummary

/-- Master specialization to `SimpleGraph (Fin 85)` packaging the primary structural obstructions
(T1, T2, T3, T4, T6, B.4, B.5) directly on `Fin 85`. -/
theorem srg85_fin85_master_obstructions (G : SimpleGraph (Fin 85)) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 85 42 20 21) :
    (∀ g : G ≃g G, g ≠ 1 → fixCard g ≤ 41) ∧
    (∀ g : G ≃g G, ¬ 85 ∣ orderOf g → Odd (fixCard g) ∧ 2 * adjImageCard g + fixCard g = 85) ∧
    (∀ p : ℕ, p.Prime → 11 ≤ p → ¬ ∃ g : G ≃g G, orderOf g = p) ∧
    (¬ ∃ h : G ≃g G, orderOf h = 15) ∧
    (¬ ∃ h : G ≃g G, orderOf h = 25) ∧
    (¬ ∃ h : G ≃g G, orderOf h = 35) ∧
    (¬ 25 ∣ Nat.card (G ≃g G)) ∧
    (∀ σ ι : G ≃g G, orderOf σ = 5 → ι * ι = 1 →
      (ι * σ * ι = σ ∨ ι * σ * ι = σ⁻¹) → (∃ z ∈ fixSet σ, ι z ≠ z) →
      ((nonFixOrbits σ 5).filter (fun O => O.image ι = O)).card < 8) :=
  ⟨fun g hg => srg85_fixCard_le_41_T2 hG g hg,
   fun g h85 => ⟨srg85_fixCard_odd_T1 hG g h85, srg85_trace_identity_T8 hG g h85⟩,
   fun _ hp hp11 => srg85_no_prime_ge_11 hG hp hp11,
   srg85_no_order_15_T6 hG,
   srg85_no_order_25_T6 hG,
   srg85_no_order_35_T6 hG,
   srg85_sylow5_not_dvd_25_T6 hG,
   fun _ _ hσ hι hnorm hrefl => srg85_refl_fixed_orbits_lt_8_B5 hG hσ hι hnorm hrefl⟩

end Fin85MasterSummary

end Srg85

-- =============================================================================
-- Exhaustive Kernel Axiom Audit (`#print axioms` for EVERY proved theorem)
-- =============================================================================
#print axioms Srg85.srg85_param_eq
#print axioms Srg85.srg85_compl
#print axioms Srg85.srg85_adjMatrix_sq
#print axioms Srg85.srg85_adjMatrix_mul_J
#print axioms Srg85.srg85_J_mul_adjMatrix
#print axioms Srg85.srg85_J_mul_J
#print axioms Srg85.srg85_adjMatrix_trace
#print axioms Srg85.srg85_J_trace
#print axioms Srg85.srg_fixCard_le_general
#print axioms Srg85.srg85_fixCard_le_41_T2
#print axioms Srg85.srg_involution_parity_T9
#print axioms Srg85.srg85_involution_parity_T9
#print axioms Srg85.cyclotomic_no_sqrt85
#print axioms Srg85.srg85_spectral_decomp
#print axioms Srg85.srg85_trace_identity_T8
#print axioms Srg85.srg85_fixCard_odd_T1
#print axioms Srg85.srg85_prime_order_even_cycles_T1
#print axioms Srg85.srg85_prime_order_orbit_decomp
#print axioms Srg85.srg85_orbit_prototype_eqs
#print axioms Srg85.srg85_odd_prime_fix_lt_orbits
#print axioms Srg85.srg85_prime_order_classification_T3
#print axioms Srg85.srg85_no_prime_ge_11
#print axioms Srg85.srg85_involution_fix_mod4
#print axioms Srg85.srg85_no_order_17_T4_direct
#print axioms Srg85.srg85_order5_counts
#print axioms Srg85.srg85_order5_fix_deg_and_orbits
#print axioms Srg85.srg85_order5_fix_srg5
#print axioms Srg85.srg85_order5_fixed_orbit_overlap
#print axioms Srg85.srg85_order5_fixed_orbit_eq_B2
#print axioms Srg85.srg85_order5_shift_counts_and_trace_T5_B2
#print axioms Srg85.srg85_order5_row_block_counts_T5_B2
#print axioms Srg85.srg85_no_order_15_T6
#print axioms Srg85.srg85_no_order_35_T6
#print axioms Srg85.srg85_no_order_25_T6
#print axioms Srg85.srg85_no_subgroup_card_25_T6
#print axioms Srg85.srg85_no_Z5_times_Z5_T6
#print axioms Srg85.srg85_sylow5_not_dvd_25_T6
#print axioms Srg85.srg85_refl_fixed_orbits_le_8_B4
#print axioms Srg85.srg85_refl_mod2_support_filter_B5
#print axioms Srg85.srg85_refl_fixed_orbits_lt_8_B5
#print axioms Srg85.srg85_fin85_master_obstructions
