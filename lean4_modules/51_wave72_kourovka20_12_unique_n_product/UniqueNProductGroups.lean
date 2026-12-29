import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Structural Theory, Extension & Product Closure, Orderability, Strojnowski's Two-Unique-Products Theorem, and Kaplansky Corollaries for Kourovka Problem 20.12

This module develops a machine-checked structural, algebraic, and infinite-family theory for
**Kourovka Problem 20.12** (`FormalConjectures/Kourovka/20_12.lean`, `Kourovka.«20.12».kourovka_20_12`),
posed by George M. Bergman in *The Kourovka Notebook: Unsolved Problems in Group Theory*
(20th ed., `arXiv:1401.0300v52`), Problem 20.12:

> A group `G` has the unique `n`-fold product property (`u.-n-p.`, `HasUniqueNProd n G`) if for
> every `n`-tuple of finite nonempty subsets `A₁, …, Aₙ ⊆ G`, there exists `g ∈ G` which can be
> written in one and only one way as `g = a₁ ⋯ aₙ` with `aᵢ ∈ Aᵢ`. Are the conditions `u.-n-p.`
> (`n ≥ 2`) all equivalent to `u.-2-p.`, the usual unique product condition?

## Epistemic Classification (Tier 2 Structural & Infinite-Family Theory; General Conjecture Open)

The general equivalence `HasUniqueNProd n G ↔ HasUniqueNProd 2 G` (`n ≥ 2`) across arbitrary
unique-product groups remains **strictly open** (see also A. Strojnowski, *A note on u.p. groups*,
Comm. Algebra **8** (1980), 231–234; D. S. Passman, *The Algebraic Structure of Group Rings*,
1977; G. Gardam, *A counterexample to the unit conjecture for group rings*, Ann. of Math. **194**
(2021), 967–979). Using pure kernel deductions in Lean `4.33.1`, we establish `20` public theorems:

1. **Verbatim Alignment & Base Cases** (`kourovka2012_statement_align`, `hasUniqueNProd_zero`,
   `hasUniqueNProd_one`, `hasUniqueNProd_two_iff`).
2. **Universal Downward Monotonicity** (`hasUniqueNProd_antitone`, `hasUniqueNProd_two_of_ge`):
   proves the forward implication `HasUniqueNProd n G → HasUniqueNProd 2 G` unconditionally for
   every group `G` and every `n ≥ 2`.
3. **Isomorphism, Opposite, Subgroup & Local-Finiteness Closure**
   (`hasUniqueNProd_of_injective`, `hasUniqueNProd_of_mulEquiv`, `hasUniqueNProd_mulOpposite_iff`,
   `hasUniqueNProd_iff_forall_fg_subgroup`).
4. **Exact Short-Exact-Sequence Extension & Arbitrary Direct Product Closure**
   (`hasUniqueNProd_of_quotient`, `hasUniqueNProd_prod`, `hasUniqueNProd_pi`):
   proves `HasUniqueNProd n` is closed under arbitrary group extensions `1 → N → G → G/N → 1`
   via suffix-product conjugation, binary products, and arbitrary direct products `∀ i, G i`.
5. **Universal Torsion Obstruction & Complete Finite-Group Resolution**
   (`isOfFinOrder_eq_one_of_hasUniqueNProd`, `hasUniqueNProd_iff_subsingleton_of_finite`,
   `kourovka2012_of_finite`): proves every `u.-n-p.` group (`n ≥ 2`) is torsion-free and resolves
   Kourovka Problem 20.12 completely for all finite groups.
6. **Complete Left-Orderable & Right-Orderable Resolution and Discrete Heisenberg Group**
   (`hasUniqueNProd_of_leftOrder`, `hasUniqueNProd_of_rightOrder`, `kourovka2012_of_leftOrderable`,
   `hasUniqueNProd_multiplicative_int`, `hasUniqueNProd_freeAbelian`, `hasUniqueNProd_heisenbergInt`):
   proves every left-orderable or right-orderable group satisfies `HasUniqueNProd n` for all `n`,
   and certifies the non-abelian integer Heisenberg group `HeisenbergInt` via central extension.
7. **Strojnowski's Two-Unique-Products Theorem & Kaplansky Group-Ring Corollaries**
   (`two_unique_prods_of_hasUniqueNProd_two`, `monoidAlgebra_noZeroDivisors_of_hasUniqueNProd_two`,
   `monoidAlgebra_isUnit_iff_of_hasUniqueNProd_two`): proves every `HasUniqueNProd 2 G` group has
   the two-unique-products (`t.u.p.`) property and therefore satisfies both Kaplansky's
   Zero-Divisor Conjecture and Kaplansky's Unit Conjecture over every domain `R`.
-/

namespace Kourovka.«20.12».Track13

section VerbatimDefinitions

/-- A group `G` has the unique `n`-fold product property (`u.-n-p.`) if for every `n`-tuple of
finite nonempty subsets `A₁, …, Aₙ ⊆ G`, there exists `g ∈ G` which can be written in one and
only one way as `g = a₁ ⋯ aₙ` with `aᵢ ∈ Aᵢ`.
Verbatim from `FormalConjectures/Kourovka/20_12.lean`. -/
def HasUniqueNProd (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ A : Fin n → Finset G, (∀ i, (A i).Nonempty) →
    ∃ g : G, ∃! a : Fin n → G, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod = g

/-- Verbatim statement of Kourovka Problem 20.12 (`FormalConjectures/Kourovka/20_12.lean`). -/
def Kourovka2012Conjecture : Prop :=
  ∀ (G : Type) (_ : Group G) (n : ℕ), 2 ≤ n → (HasUniqueNProd n G ↔ HasUniqueNProd 2 G)

/-- Exact definitional alignment with the upstream open conjecture statement. -/
theorem kourovka2012_statement_align :
    Kourovka2012Conjecture =
      (∀ (G : Type) (_ : Group G) (n : ℕ), 2 ≤ n →
        (HasUniqueNProd n G ↔ HasUniqueNProd 2 G)) :=
  rfl

end VerbatimDefinitions

section ListOfFnHelpers

private lemma prod_ofFn_zero {G : Type*} [Monoid G] (a : Fin 0 → G) :
    (List.ofFn a).prod = 1 := by
  simp

private lemma prod_ofFn_one {G : Type*} [Monoid G] (a : Fin 1 → G) :
    (List.ofFn a).prod = a 0 := by
  simp [List.ofFn_succ]

private lemma prod_ofFn_two {G : Type*} [Monoid G] (a : Fin 2 → G) :
    (List.ofFn a).prod = a 0 * a 1 := by
  simp [List.ofFn_succ]

private lemma prod_ofFn_succ {G : Type*} [Monoid G] {n : ℕ} (a : Fin (n + 1) → G) :
    (List.ofFn a).prod = a 0 * (List.ofFn (fun i : Fin n => a i.succ)).prod := by
  rw [List.ofFn_succ, List.prod_cons]

private lemma map_prod_ofFn {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) {n : ℕ}
    (a : Fin n → G) :
    f (List.ofFn a).prod = (List.ofFn (fun i => f (a i))).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

private lemma prod_ofFn_rev_op {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (a : Fin n → G),
      (List.ofFn (fun i : Fin n => MulOpposite.op (a i.rev))).prod =
        MulOpposite.op (List.ofFn a).prod
  | 0, a => by simp
  | n + 1, a => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    have hrev : ∀ i : Fin n, (i.castSucc).rev = i.rev.succ := by
      intro i
      ext
      simp [Fin.rev]
      omega
    have hlast : (Fin.last n).rev = 0 := by
      ext
      simp [Fin.rev]
    have htail :
        (List.ofFn (fun i : Fin n => MulOpposite.op (a i.castSucc.rev))).prod =
          MulOpposite.op (List.ofFn (fun i : Fin n => a i.succ)).prod := by
      have hfun :
          (fun i : Fin n => MulOpposite.op (a i.castSucc.rev)) =
            (fun i : Fin n => MulOpposite.op (a i.rev.succ)) := by
        funext i
        rw [hrev i]
      rw [hfun]
      exact prod_ofFn_rev_op (fun i : Fin n => a i.succ)
    rw [htail, hlast, prod_ofFn_succ, MulOpposite.op_mul]

private lemma prod_ofFn_mul_suffix_conj {G : Type*} [Group G] :
    ∀ {n : ℕ} (r u : Fin n → G),
      (List.ofFn (fun i => r i * u i)).prod =
        (List.ofFn r).prod *
          (List.ofFn (fun i : Fin n =>
            (((List.ofFn r).drop (i.val + 1)).prod)⁻¹ * u i *
              ((List.ofFn r).drop (i.val + 1)).prod)).prod
  | 0, r, u => by simp
  | n + 1, r, u => by
    rw [prod_ofFn_succ, prod_ofFn_succ r, prod_ofFn_succ]
    have hdrop0 : (List.ofFn r).drop 1 = List.ofFn (fun i : Fin n => r i.succ) := by
      rw [List.ofFn_succ]
      rfl
    have hdrops : ∀ i : Fin n,
        (List.ofFn r).drop (i.succ.val + 1) =
          (List.ofFn (fun j : Fin n => r j.succ)).drop (i.val + 1) := by
      intro i
      rw [List.ofFn_succ]
      rfl
    have ih := prod_ofFn_mul_suffix_conj (fun i : Fin n => r i.succ) (fun i : Fin n => u i.succ)
    rw [ih]
    simp only [Fin.val_zero, Nat.zero_add, hdrop0, hdrops]
    group

end ListOfFnHelpers

section BaseCasesAndMonotonicity

/-- Every group vacuously has the unique `0`-fold product property. -/
theorem hasUniqueNProd_zero (G : Type*) [Group G] : HasUniqueNProd 0 G := by
  intro A _
  refine ⟨1, fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, prod_ofFn_zero _⟩, ?_⟩
  intro b _
  funext i
  exact Fin.elim0 i

/-- Every group has the unique `1`-fold product property. -/
theorem hasUniqueNProd_one (G : Type*) [Group G] : HasUniqueNProd 1 G := by
  intro A hA
  obtain ⟨x, hx⟩ := hA 0
  refine ⟨x, fun _ => x, ⟨?_, prod_ofFn_one _⟩, ?_⟩
  · intro i
    fin_cases i
    exact hx
  · rintro b ⟨_, hb⟩
    rw [prod_ofFn_one] at hb
    funext i
    fin_cases i
    exact hb

/-- Explicit binary reformulation of `HasUniqueNProd 2 G`. -/
theorem hasUniqueNProd_two_iff (G : Type*) [Group G] :
    HasUniqueNProd 2 G ↔
      ∀ A B : Finset G, A.Nonempty → B.Nonempty →
        ∃ g : G, ∃! p : G × G, (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 * p.2 = g := by
  constructor
  · intro hG A B hA hB
    let F : Fin 2 → Finset G := Fin.cons A (Fin.cons B Fin.elim0)
    have hF : ∀ i : Fin 2, (F i).Nonempty := by
      intro i
      fin_cases i
      · exact hA
      · exact hB
    obtain ⟨g, a, ⟨ha_mem, ha_prod⟩, ha_uniq⟩ := hG F hF
    rw [prod_ofFn_two] at ha_prod
    refine ⟨g, (a 0, a 1), ⟨⟨ha_mem 0, ha_mem 1⟩, ha_prod⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    let b : Fin 2 → G := Fin.cons x (Fin.cons y Fin.elim0)
    have hb_mem : ∀ i : Fin 2, b i ∈ F i := by
      intro i
      fin_cases i
      · exact hx
      · exact hy
    have hb_prod : (List.ofFn b).prod = g := by
      rw [prod_ofFn_two]
      exact hxy
    have hba := ha_uniq b ⟨hb_mem, hb_prod⟩
    exact Prod.ext (congrFun hba 0) (congrFun hba 1)
  · intro hG A hA
    obtain ⟨g, ⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, huniq⟩ := hG (A 0) (A 1) (hA 0) (hA 1)
    let a : Fin 2 → G := Fin.cons x (Fin.cons y Fin.elim0)
    refine ⟨g, a, ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · rw [prod_ofFn_two]
      exact hxy
    · rintro b ⟨hb_mem, hb_prod⟩
      rw [prod_ofFn_two] at hb_prod
      have hp := huniq (b 0, b 1) ⟨⟨hb_mem 0, hb_mem 1⟩, hb_prod⟩
      have h0 : b 0 = x := congrArg Prod.fst hp
      have h1 : b 1 = y := congrArg Prod.snd hp
      funext i
      fin_cases i
      · exact h0
      · exact h1

private lemma hasUniqueNProd_of_succ {G : Type*} [Group G] {n : ℕ}
    (h : HasUniqueNProd (n + 1) G) : HasUniqueNProd n G := by
  intro A hA
  let A' : Fin (n + 1) → Finset G := Fin.cons {1} A
  have hA' : ∀ i : Fin (n + 1), (A' i).Nonempty := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact Finset.singleton_nonempty 1
    · intro j
      exact hA j
  obtain ⟨g, a', ⟨ha'_mem, ha'_prod⟩, ha'_uniq⟩ := h A' hA'
  have ha'0 : a' 0 = 1 := Finset.mem_singleton.mp (ha'_mem 0)
  rw [prod_ofFn_succ, ha'0, one_mul] at ha'_prod
  refine ⟨g, fun j => a' j.succ, ⟨fun j => ha'_mem j.succ, ha'_prod⟩, ?_⟩
  rintro b ⟨hb_mem, hb_prod⟩
  let b' : Fin (n + 1) → G := Fin.cons 1 b
  have hb'_mem : ∀ i : Fin (n + 1), b' i ∈ A' i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact Finset.mem_singleton_self 1
    · intro j
      exact hb_mem j
  have hb'_prod : (List.ofFn b').prod = g := by
    rw [prod_ofFn_succ]
    simp only [b', Fin.cons_zero, Fin.cons_succ, one_mul]
    exact hb_prod
  have hEq := ha'_uniq b' ⟨hb'_mem, hb'_prod⟩
  funext j
  have := congrFun hEq j.succ
  simpa [b'] using this

/-- Universal downward monotonicity: if `m ≤ n`, then `HasUniqueNProd n G → HasUniqueNProd m G`. -/
theorem hasUniqueNProd_antitone {G : Type*} [Group G] {m n : ℕ} (hmn : m ≤ n)
    (hn : HasUniqueNProd n G) : HasUniqueNProd m G := by
  induction hmn with
  | refl => exact hn
  | step _ ih => exact ih (hasUniqueNProd_of_succ hn)

/-- The unconditional forward direction of Kourovka Problem 20.12 for every group `G` and `n ≥ 2`. -/
theorem hasUniqueNProd_two_of_ge {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (h : HasUniqueNProd n G) : HasUniqueNProd 2 G :=
  hasUniqueNProd_antitone hn h

end BaseCasesAndMonotonicity

section AlgebraicClosure

/-- `HasUniqueNProd n` pulls back along any injective group homomorphism (in particular, to all
subgroups). -/
theorem hasUniqueNProd_of_injective {G H : Type*} [Group G] [Group H] {n : ℕ}
    (f : H →* G) (hf : Function.Injective f) (hG : HasUniqueNProd n G) :
    HasUniqueNProd n H := by
  classical
  intro A hA
  let B : Fin n → Finset G := fun i => (A i).image f
  have hB : ∀ i, (B i).Nonempty := fun i => (hA i).image f
  obtain ⟨g, b, ⟨hb_mem, hb_prod⟩, hb_uniq⟩ := hG B hB
  have hpre : ∀ i : Fin n, ∃ x ∈ A i, f x = b i := fun i => Finset.mem_image.mp (hb_mem i)
  choose a ha_mem ha_eq using hpre
  refine ⟨(List.ofFn a).prod, a, ⟨ha_mem, rfl⟩, ?_⟩
  rintro a' ⟨ha'_mem, ha'_prod⟩
  have hfa : f (List.ofFn a).prod = g := by
    rw [map_prod_ofFn]
    have hfun : (fun i => f (a i)) = b := funext ha_eq
    rw [hfun, hb_prod]
  have hfa' : (List.ofFn (fun i => f (a' i))).prod = g := by
    rw [← map_prod_ofFn, ha'_prod, hfa]
  have hf_mem : ∀ i, f (a' i) ∈ B i := fun i => Finset.mem_image_of_mem f (ha'_mem i)
  have hfb := hb_uniq (fun i => f (a' i)) ⟨hf_mem, hfa'⟩
  funext i
  apply hf
  rw [congrFun hfb i, ha_eq i]

/-- Invariance of `HasUniqueNProd n` under group isomorphism `G ≃* H`. -/
theorem hasUniqueNProd_of_mulEquiv {G H : Type*} [Group G] [Group H] {n : ℕ}
    (e : G ≃* H) (hG : HasUniqueNProd n G) : HasUniqueNProd n H :=
  hasUniqueNProd_of_injective e.symm.toMonoidHom e.symm.injective hG

/-- Opposite-group symmetry: `HasUniqueNProd n Gᵐᵒᵖ ↔ HasUniqueNProd n G`. -/
theorem hasUniqueNProd_mulOpposite_iff {G : Type*} [Group G] {n : ℕ} :
    HasUniqueNProd n Gᵐᵒᵖ ↔ HasUniqueNProd n G := by
  classical
  constructor
  · intro hop A hA
    let B : Fin n → Finset Gᵐᵒᵖ := fun i => (A i.rev).image MulOpposite.op
    have hB : ∀ i, (B i).Nonempty := fun i => (hA i.rev).image MulOpposite.op
    obtain ⟨g, b, ⟨hb_mem, hb_prod⟩, hb_uniq⟩ := hop B hB
    let a : Fin n → G := fun i => (b i.rev).unop
    have ha_mem : ∀ i, a i ∈ A i := by
      intro i
      obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp (hb_mem i.rev)
      have hx' : x ∈ A i := by simpa [Fin.rev_rev] using hx
      have hax : a i = x := by
        dsimp [a]
        rw [← hxb, MulOpposite.unop_op]
      rwa [hax]
    have ha_prod : (List.ofFn a).prod = g.unop := by
      have hrev : (fun i : Fin n => MulOpposite.op (a i.rev)) = b := by
        funext i
        dsimp [a]
        simp [Fin.rev_rev]
      have h1 := prod_ofFn_rev_op a
      rw [hrev, hb_prod] at h1
      exact congrArg MulOpposite.unop h1.symm
    refine ⟨g.unop, a, ⟨ha_mem, ha_prod⟩, ?_⟩
    rintro a' ⟨ha'_mem, ha'_prod⟩
    let b' : Fin n → Gᵐᵒᵖ := fun i => MulOpposite.op (a' i.rev)
    have hb'_mem : ∀ i, b' i ∈ B i := fun i => Finset.mem_image_of_mem MulOpposite.op (ha'_mem i.rev)
    have hb'_prod : (List.ofFn b').prod = g := by
      dsimp [b']
      rw [prod_ofFn_rev_op, ha'_prod, MulOpposite.op_unop]
    have hbEq := hb_uniq b' ⟨hb'_mem, hb'_prod⟩
    funext i
    have hrevEq := congrFun hbEq i.rev
    dsimp [a, b'] at hrevEq ⊢
    rw [Fin.rev_rev] at hrevEq
    exact congrArg MulOpposite.unop hrevEq
  · intro hG B hB
    let A : Fin n → Finset G := fun i => (B i.rev).image MulOpposite.unop
    have hA : ∀ i, (A i).Nonempty := fun i => (hB i.rev).image MulOpposite.unop
    obtain ⟨g, a, ⟨ha_mem, ha_prod⟩, ha_uniq⟩ := hG A hA
    let b : Fin n → Gᵐᵒᵖ := fun i => MulOpposite.op (a i.rev)
    have hb_mem : ∀ i, b i ∈ B i := by
      intro i
      obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp (ha_mem i.rev)
      have hy' : y ∈ B i := by simpa [Fin.rev_rev] using hy
      have hby : b i = y := by
        dsimp [b]
        rw [← hya, MulOpposite.op_unop]
      rwa [hby]
    have hb_prod : (List.ofFn b).prod = MulOpposite.op g := by
      dsimp [b]
      rw [prod_ofFn_rev_op, ha_prod]
    refine ⟨MulOpposite.op g, b, ⟨hb_mem, hb_prod⟩, ?_⟩
    rintro b' ⟨hb'_mem, hb'_prod⟩
    let a' : Fin n → G := fun i => (b' i.rev).unop
    have ha'_mem : ∀ i, a' i ∈ A i :=
      fun i => Finset.mem_image_of_mem MulOpposite.unop (hb'_mem i.rev)
    have ha'_prod : (List.ofFn a').prod = g := by
      have h1 := prod_ofFn_rev_op a'
      have hfun : (fun i : Fin n => MulOpposite.op (a' i.rev)) = b' := by
        funext i
        dsimp [a']
        simp [Fin.rev_rev]
      rw [hfun, hb'_prod] at h1
      exact MulOpposite.op_injective h1.symm
    have haEq := ha_uniq a' ⟨ha'_mem, ha'_prod⟩
    funext i
    have hrevEq := congrFun haEq i.rev
    dsimp [a', b] at hrevEq ⊢
    rw [Fin.rev_rev] at hrevEq
    exact MulOpposite.unop_injective hrevEq

/-- Local-finiteness characterization: a group `G` satisfies `HasUniqueNProd n G` if and only if
every finitely generated subgroup of `G` satisfies `HasUniqueNProd n`. -/
theorem hasUniqueNProd_iff_forall_fg_subgroup {G : Type*} [Group G] {n : ℕ} :
    HasUniqueNProd n G ↔ ∀ H : Subgroup G, H.FG → HasUniqueNProd n H := by
  classical
  constructor
  · intro hG H _
    exact hasUniqueNProd_of_injective H.subtype Subtype.val_injective hG
  · intro hfg A hA
    let S : Finset G := Finset.univ.biUnion A
    let H : Subgroup G := Subgroup.closure (S : Set G)
    have hHfg : H.FG := ⟨S, rfl⟩
    have hmemH : ∀ (i : Fin n) (x : G), x ∈ A i → x ∈ H := by
      intro i x hx
      apply Subgroup.subset_closure
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    let A' : Fin n → Finset H :=
      fun i => (A i).attach.image (fun x => ⟨x.1, hmemH i x.1 x.2⟩)
    have hA' : ∀ i, (A' i).Nonempty := by
      intro i
      obtain ⟨x, hx⟩ := hA i
      exact ⟨⟨x, hmemH i x hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
    obtain ⟨gH, aH, ⟨haH_mem, haH_prod⟩, haH_uniq⟩ := hfg H hHfg A' hA'
    refine ⟨(gH : G), fun i => (aH i : G), ⟨?_, ?_⟩, ?_⟩
    · intro i
      obtain ⟨⟨x, hx⟩, _, hxEq⟩ := Finset.mem_image.mp (haH_mem i)
      have hval : (aH i : G) = x := congrArg Subtype.val hxEq.symm
      dsimp only
      rwa [hval]
    · rw [← haH_prod]
      exact (map_prod_ofFn H.subtype aH).symm
    · rintro b ⟨hb_mem, hb_prod⟩
      let bH : Fin n → H := fun i => ⟨b i, hmemH i (b i) (hb_mem i)⟩
      have hbH_mem : ∀ i, bH i ∈ A' i := fun i =>
        Finset.mem_image.mpr ⟨⟨b i, hb_mem i⟩, Finset.mem_attach _ _, rfl⟩
      have hbH_prod : (List.ofFn bH).prod = gH := by
        apply Subtype.ext
        change H.subtype (List.ofFn bH).prod = (gH : G)
        rw [map_prod_ofFn]
        exact hb_prod
      have hEq := haH_uniq bH ⟨hbH_mem, hbH_prod⟩
      funext i
      exact congrArg Subtype.val (congrFun hEq i)

/-- **Exact Group-Extension Closure Theorem:** If `N ◁ G` is a normal subgroup and both `N` and
`G ⧸ N` satisfy `HasUniqueNProd n`, then `G` satisfies `HasUniqueNProd n`. -/
theorem hasUniqueNProd_of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {n : ℕ}
    (hN : HasUniqueNProd n N) (hQ : HasUniqueNProd n (G ⧸ N)) : HasUniqueNProd n G := by
  classical
  intro A hA
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let Qsets : Fin n → Finset (G ⧸ N) := fun i => (A i).image π
  have hQsets : ∀ i, (Qsets i).Nonempty := fun i => (hA i).image π
  obtain ⟨q, b, ⟨hb_mem, hb_prod⟩, hb_uniq⟩ := hQ Qsets hQsets
  let B : Fin n → Finset G := fun i => (A i).filter (fun x => π x = b i)
  have hB : ∀ i, (B i).Nonempty := by
    intro i
    obtain ⟨x, hxA, hxπ⟩ := Finset.mem_image.mp (hb_mem i)
    exact ⟨x, Finset.mem_filter.mpr ⟨hxA, hxπ⟩⟩
  choose r hr_mem using hB
  have hr_π : ∀ i, π (r i) = b i := fun i => (Finset.mem_filter.mp (hr_mem i)).2
  let s : Fin n → G := fun i => ((List.ofFn r).drop (i.val + 1)).prod
  have hconj_mem : ∀ (i : Fin n) (x : G), x ∈ B i →
      (s i)⁻¹ * ((r i)⁻¹ * x) * s i ∈ N := by
    intro i x hxB
    have hxπ : π x = b i := (Finset.mem_filter.mp hxB).2
    have hker : (r i)⁻¹ * x ∈ N := by
      have h1 : π ((r i)⁻¹ * x) = 1 := by
        rw [map_mul, map_inv, hr_π i, hxπ, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h1
    have hnorm := Subgroup.Normal.conj_mem (inferInstance : N.Normal) ((r i)⁻¹ * x) hker (s i)⁻¹
    simpa [inv_inv, mul_assoc] using hnorm
  let C : Fin n → Finset N :=
    fun i => (B i).attach.image (fun x => ⟨(s i)⁻¹ * ((r i)⁻¹ * x.1) * s i, hconj_mem i x.1 x.2⟩)
  have hC : ∀ i, (C i).Nonempty := by
    intro i
    exact ⟨⟨(s i)⁻¹ * ((r i)⁻¹ * r i) * s i, hconj_mem i (r i) (hr_mem i)⟩,
      Finset.mem_image.mpr ⟨⟨r i, hr_mem i⟩, Finset.mem_attach _ _, rfl⟩⟩
  obtain ⟨w, c, ⟨hc_mem, hc_prod⟩, hc_uniq⟩ := hN C hC
  let a : Fin n → G := fun i => r i * (s i * (c i : G) * (s i)⁻¹)
  have ha_memB : ∀ i, a i ∈ B i := by
    intro i
    obtain ⟨⟨x, hxB⟩, _, hxEq⟩ := Finset.mem_image.mp (hc_mem i)
    have hval : (c i : G) = (s i)⁻¹ * ((r i)⁻¹ * x) * s i := congrArg Subtype.val hxEq.symm
    have hax : a i = x := by
      dsimp [a]
      rw [hval]
      group
    rwa [hax]
  have ha_memA : ∀ i, a i ∈ A i := fun i => (Finset.mem_filter.mp (ha_memB i)).1
  have ha_prod : (List.ofFn a).prod = (List.ofFn r).prod * (w : G) := by
    let u : Fin n → G := fun i => s i * (c i : G) * (s i)⁻¹
    have h1 := prod_ofFn_mul_suffix_conj r u
    have hfun1 : (fun i => r i * u i) = a := rfl
    have hfun2 :
        (fun i : Fin n => (s i)⁻¹ * u i * s i) = (fun i : Fin n => (c i : G)) := by
      funext i
      dsimp [u]
      group
    rw [hfun1] at h1
    change (List.ofFn a).prod = (List.ofFn r).prod * (List.ofFn (fun i => (s i)⁻¹ * u i * s i)).prod at h1
    rw [h1, hfun2, ← hc_prod]
    exact congrArg ((List.ofFn r).prod * ·) (map_prod_ofFn N.subtype c).symm
  refine ⟨(List.ofFn r).prod * (w : G), a, ⟨ha_memA, ha_prod⟩, ?_⟩
  rintro a' ⟨ha'_memA, ha'_prod⟩
  have hπ_a' : (List.ofFn (fun i => π (a' i))).prod = q := by
    rw [← map_prod_ofFn π, ha'_prod, map_mul]
    have hw : π (w : G) = 1 := (QuotientGroup.eq_one_iff _).mpr w.2
    rw [hw, mul_one, map_prod_ofFn π]
    have hfunr : (fun i => π (r i)) = b := funext hr_π
    rw [hfunr, hb_prod]
  have hπ_mem : ∀ i, π (a' i) ∈ Qsets i := fun i => Finset.mem_image_of_mem π (ha'_memA i)
  have hπ_eq : (fun i => π (a' i)) = b := hb_uniq (fun i => π (a' i)) ⟨hπ_mem, hπ_a'⟩
  have ha'_memB : ∀ i, a' i ∈ B i := fun i =>
    Finset.mem_filter.mpr ⟨ha'_memA i, congrFun hπ_eq i⟩
  let c' : Fin n → N :=
    fun i => ⟨(s i)⁻¹ * ((r i)⁻¹ * a' i) * s i, hconj_mem i (a' i) (ha'_memB i)⟩
  have hc'_mem : ∀ i, c' i ∈ C i := fun i =>
    Finset.mem_image.mpr ⟨⟨a' i, ha'_memB i⟩, Finset.mem_attach _ _, rfl⟩
  have hc'_prod : (List.ofFn c').prod = w := by
    apply Subtype.ext
    have h1 := prod_ofFn_mul_suffix_conj r (fun i => (r i)⁻¹ * a' i)
    have hfun1 : (fun i => r i * ((r i)⁻¹ * a' i)) = a' := by
      funext i
      group
    rw [hfun1, ha'_prod] at h1
    have hsub : (List.ofFn (fun i => (c' i : G))).prod = ((List.ofFn c').prod : G) :=
      (map_prod_ofFn N.subtype c').symm
    change (List.ofFn r).prod * (w : G) =
      (List.ofFn r).prod * (List.ofFn (fun i => (c' i : G))).prod at h1
    rw [hsub] at h1
    exact (mul_left_cancel h1).symm
  have hcEq := hc_uniq c' ⟨hc'_mem, hc'_prod⟩
  funext i
  have hval : (c' i : G) = (c i : G) := congrArg Subtype.val (congrFun hcEq i)
  dsimp [a, c'] at hval ⊢
  rw [← hval]
  group

/-- Binary direct product closure of `HasUniqueNProd n`. -/
theorem hasUniqueNProd_prod {G H : Type*} [Group G] [Group H] {n : ℕ}
    (hG : HasUniqueNProd n G) (hH : HasUniqueNProd n H) : HasUniqueNProd n (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.fst G H).ker
  have hN_equiv : H ≃* N :=
    { toFun := fun y => ⟨(1, y), rfl⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext p.2.symm rfl
      map_mul' := fun _ _ => by
        apply Subtype.ext
        simp }
  have hN : HasUniqueNProd n N := hasUniqueNProd_of_mulEquiv hN_equiv hH
  have hQ_equiv : (G × H) ⧸ N ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst G H) (fun x => ⟨(x, 1), rfl⟩)
  have hQ : HasUniqueNProd n ((G × H) ⧸ N) := hasUniqueNProd_of_mulEquiv hQ_equiv.symm hG
  exact hasUniqueNProd_of_quotient N hN hQ

private lemma hasUniqueNProd_pi_finset {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ}
    (hG : ∀ i, HasUniqueNProd n (G i)) :
    ∀ S : Finset ι, HasUniqueNProd n (∀ i : S, G i) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro A _
    refine ⟨1, fun _ => 1, ⟨?_, ?_⟩, ?_⟩
    · intro k
      obtain ⟨x, hx⟩ := ‹∀ k, (A k).Nonempty› k
      have hx1 : x = 1 := by
        funext ⟨i, hi⟩
        exact (Finset.notMem_empty i hi).elim
      rwa [← hx1]
    · funext ⟨i, hi⟩
      exact (Finset.notMem_empty i hi).elim
    · intro b _
      funext k ⟨i, hi⟩
      exact (Finset.notMem_empty i hi).elim
  | @insert a S ha ih =>
    let e : (G a × (∀ i : S, G i)) ≃* (∀ i : (insert a S : Finset ι), G i) :=
      { toFun := fun p i =>
          if h : i.1 = a then cast (congrArg G h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun f =>
          (f ⟨a, Finset.mem_insert_self a S⟩, fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun p => by
          apply Prod.ext
          · simp
          · funext ⟨j, hj⟩
            have hja : j ≠ a := fun h => ha (h ▸ hj)
            simp [hja]
        right_inv := fun f => by
          funext ⟨j, hj⟩
          by_cases hja : j = a
          · subst hja
            simp
          · simp [hja]
        map_mul' := fun p q => by
          funext ⟨j, hj⟩
          by_cases hja : j = a
          · subst hja
            simp
          · simp [hja] }
    exact hasUniqueNProd_of_mulEquiv e (hasUniqueNProd_prod (hG a) ih)

/-- **Arbitrary Direct Product Closure:** For any index type `ι` (finite or infinite), if every
factor `G i` satisfies `HasUniqueNProd n`, then the full direct product `∀ i, G i` satisfies
`HasUniqueNProd n`. -/
theorem hasUniqueNProd_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ}
    (hG : ∀ i, HasUniqueNProd n (G i)) : HasUniqueNProd n (∀ i, G i) := by
  classical
  intro A hA
  let U : Finset (∀ i, G i) := Finset.univ.biUnion A
  let pairs : Finset ((∀ i, G i) × (∀ i, G i)) := (U ×ˢ U).filter (fun p => p.1 ≠ p.2)
  have hsep : ∀ p ∈ pairs, ∃ i : ι, p.1 i ≠ p.2 i := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    by_contra h
    push Not at h
    exact hne (funext h)
  let S : Finset ι := pairs.attach.image (fun p => Classical.choose (hsep p.1 p.2))
  let res : (∀ i, G i) →* (∀ i : S, G i) :=
    { toFun := fun f i => f i.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hres_inj : ∀ x ∈ U, ∀ y ∈ U, res x = res y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hp : (x, y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩
    let i0 : ι := Classical.choose (hsep (x, y) hp)
    have hi0S : i0 ∈ S := Finset.mem_image.mpr ⟨⟨(x, y), hp⟩, Finset.mem_attach _ _, rfl⟩
    have hdiff : x i0 ≠ y i0 := Classical.choose_spec (hsep (x, y) hp)
    have heq : x i0 = y i0 := congrFun hxy ⟨i0, hi0S⟩
    exact hdiff heq
  let B : Fin n → Finset (∀ i : S, G i) := fun k => (A k).image res
  have hB : ∀ k, (B k).Nonempty := fun k => (hA k).image res
  obtain ⟨gS, b, ⟨hb_mem, hb_prod⟩, hb_uniq⟩ := hasUniqueNProd_pi_finset hG S B hB
  have hpre : ∀ k : Fin n, ∃ x ∈ A k, res x = b k := fun k => Finset.mem_image.mp (hb_mem k)
  choose a ha_mem ha_eq using hpre
  refine ⟨(List.ofFn a).prod, a, ⟨ha_mem, rfl⟩, ?_⟩
  rintro a' ⟨ha'_mem, ha'_prod⟩
  have hfa : res (List.ofFn a).prod = gS := by
    rw [map_prod_ofFn]
    have hfun : (fun k => res (a k)) = b := funext ha_eq
    rw [hfun, hb_prod]
  have hfa' : (List.ofFn (fun k => res (a' k))).prod = gS := by
    rw [← map_prod_ofFn, ha'_prod, hfa]
  have hf_mem : ∀ k, res (a' k) ∈ B k := fun k => Finset.mem_image_of_mem res (ha'_mem k)
  have hfb := hb_uniq (fun k => res (a' k)) ⟨hf_mem, hfa'⟩
  funext k
  apply hres_inj
  · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ha'_mem k⟩
  · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ha_mem k⟩
  · rw [congrFun hfb k, ha_eq k]

end AlgebraicClosure

section TorsionAndFiniteGroups

/-- **Universal Torsion Obstruction:** Every group with `HasUniqueNProd n G` (`n ≥ 2`) is
torsion-free: no non-identity element can have finite order. -/
theorem isOfFinOrder_eq_one_of_hasUniqueNProd {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (hG : HasUniqueNProd n G) {x : G} (hx : IsOfFinOrder x) : x = 1 := by
  classical
  have h2 := (hasUniqueNProd_two_iff G).mp (hasUniqueNProd_two_of_ge hn hG)
  by_contra hx1
  let k : ℕ := orderOf x
  have hk_pos : 0 < k := hx.orderOf_pos
  let S : Finset G := (Finset.range k).image (fun j => x ^ j)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, pow_zero x⟩⟩
  have hS_mul_x : ∀ a ∈ S, a * x ∈ S := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hjlt : j < k := Finset.mem_range.mp hj
    by_cases hlast : j + 1 = k
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, ?_⟩
      rw [pow_zero, ← pow_succ, hlast]
      exact (pow_orderOf_eq_one x).symm
    · refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_succ]
  have hS_inv_mul : ∀ b ∈ S, x⁻¹ * b ∈ S := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hjlt : j < k := Finset.mem_range.mp hj
    cases j with
    | zero =>
      refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_zero, mul_one]
      have h1 : x * x ^ (k - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        exact pow_orderOf_eq_one x
      exact eq_inv_of_mul_eq_one_right h1
    | succ m =>
      refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_succ', inv_mul_cancel_left]
  obtain ⟨g, ⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, huniq⟩ := h2 S S hS_ne hS_ne
  have hpair : (a * x, x⁻¹ * b) = (a, b) := by
    apply huniq (a * x, x⁻¹ * b)
    refine ⟨⟨hS_mul_x a ha, hS_inv_mul b hb⟩, ?_⟩
    rw [mul_assoc, mul_inv_cancel_left, hab]
  have hax : a * x = a := congrArg Prod.fst hpair
  have hx_eq_one : x = 1 := by
    have := congrArg (a⁻¹ * ·) hax
    simpa using this
  exact hx1 hx_eq_one

/-- **Complete Finite-Group Characterization:** A finite group satisfies `HasUniqueNProd n G`
(`n ≥ 2`) if and only if it is trivial (`Subsingleton G`). -/
theorem hasUniqueNProd_iff_subsingleton_of_finite {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : 2 ≤ n) : HasUniqueNProd n G ↔ Subsingleton G := by
  constructor
  · intro hG
    refine ⟨fun x y => ?_⟩
    have hx : x = 1 := isOfFinOrder_eq_one_of_hasUniqueNProd hn hG (isOfFinOrder_of_finite x)
    have hy : y = 1 := isOfFinOrder_eq_one_of_hasUniqueNProd hn hG (isOfFinOrder_of_finite y)
    rw [hx, hy]
  · intro hsub A hA
    refine ⟨1, fun _ => 1, ⟨?_, ?_⟩, ?_⟩
    · intro i
      obtain ⟨x, hx⟩ := hA i
      rwa [Subsingleton.elim 1 x]
    · exact Subsingleton.elim _ _
    · intro b _
      funext i
      exact Subsingleton.elim _ _

/-- **Complete Resolution of Kourovka Problem 20.12 for All Finite Groups.** -/
theorem kourovka2012_of_finite {G : Type*} [Group G] [Finite G] {n : ℕ} (hn : 2 ≤ n) :
    HasUniqueNProd n G ↔ HasUniqueNProd 2 G := by
  rw [hasUniqueNProd_iff_subsingleton_of_finite hn,
    hasUniqueNProd_iff_subsingleton_of_finite (le_refl 2)]

end TorsionAndFiniteGroups

section OrderableGroups

private noncomputable def prodFinset {G : Type*} [Group G] :
    ∀ {n : ℕ}, (Fin n → Finset G) → Finset G
  | 0, _ => {1}
  | _ + 1, A => by
    classical
    exact (A 0).biUnion (fun x => (prodFinset (fun i => A i.succ)).image (fun y => x * y))

private lemma mem_prodFinset_iff {G : Type*} [Group G] :
    ∀ {n : ℕ} (A : Fin n → Finset G) (g : G),
      g ∈ prodFinset A ↔ ∃ a : Fin n → G, (∀ i, a i ∈ A i) ∧ (List.ofFn a).prod = g
  | 0, A, g => by
    simp only [prodFinset, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, prod_ofFn_zero _⟩
    · rintro ⟨a, _, ha⟩
      rw [← ha, prod_ofFn_zero]
  | n + 1, A, g => by
    classical
    simp only [prodFinset, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, ha_mem, ha_prod⟩ := (mem_prodFinset_iff (fun i => A i.succ) y).mp hy
      refine ⟨Fin.cons x a, ?_, ?_⟩
      · intro i
        refine Fin.cases hx ha_mem i
      · rw [prod_ofFn_succ]
        simpa [Fin.cons_zero, Fin.cons_succ] using congrArg (x * ·) ha_prod
    · rintro ⟨a, ha_mem, rfl⟩
      refine ⟨a 0, ha_mem 0, (List.ofFn (fun i : Fin n => a i.succ)).prod, ?_, ?_⟩
      · exact (mem_prodFinset_iff (fun i => A i.succ) _).mpr ⟨fun i => a i.succ, fun i => ha_mem i.succ, rfl⟩
      · rw [prod_ofFn_succ]

private lemma prodFinset_nonempty {G : Type*} [Group G] {n : ℕ}
    (A : Fin n → Finset G) (hA : ∀ i, (A i).Nonempty) : (prodFinset A).Nonempty := by
  choose a ha using hA
  exact ⟨(List.ofFn a).prod, (mem_prodFinset_iff A _).mpr ⟨a, ha, rfl⟩⟩

private lemma existsUnique_max_prodFinset_of_leftOrder {G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ c a b : G, a ≤ b → c * a ≤ c * b) :
    ∀ {n : ℕ} (A : Fin n → Finset G) (hA : ∀ i, (A i).Nonempty),
      ∃! a : Fin n → G, (∀ i, a i ∈ A i) ∧
        (List.ofFn a).prod = (prodFinset A).max' (prodFinset_nonempty A hA)
  | 0, A, hA => by
    refine ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, ?_⟩, fun b _ => funext (fun i => Fin.elim0 i)⟩
    simp [prodFinset]
  | n + 1, A, hA => by
    let hne := prodFinset_nonempty A hA
    let m : G := (prodFinset A).max' hne
    have hm_mem : m ∈ prodFinset A := Finset.max'_mem _ hne
    obtain ⟨a0, ha0_mem, ha0_prod⟩ := (mem_prodFinset_iff A m).mp hm_mem
    let Atail : Fin n → Finset G := fun i => A i.succ
    have hAtail : ∀ i, (Atail i).Nonempty := fun i => hA i.succ
    let hne_tail := prodFinset_nonempty Atail hAtail
    let m_tail : G := (prodFinset Atail).max' hne_tail
    obtain ⟨atail, _, hatail_uniq⟩ :=
      existsUnique_max_prodFinset_of_leftOrder hmul Atail hAtail
    have htail_eq_max : ∀ a : Fin (n + 1) → G,
        (∀ i, a i ∈ A i) → (List.ofFn a).prod = m →
        (List.ofFn (fun i : Fin n => a i.succ)).prod = m_tail := by
      intro a ha_mem ha_prod
      have hmem_t : (List.ofFn (fun i : Fin n => a i.succ)).prod ∈ prodFinset Atail :=
        (mem_prodFinset_iff Atail _).mpr ⟨fun i => a i.succ, fun i => ha_mem i.succ, rfl⟩
      have hle1 : (List.ofFn (fun i : Fin n => a i.succ)).prod ≤ m_tail :=
        Finset.le_max' _ _ hmem_t
      have hm_tail_mem : m_tail ∈ prodFinset Atail := Finset.max'_mem _ hne_tail
      obtain ⟨bt, hbt_mem, hbt_prod⟩ := (mem_prodFinset_iff Atail m_tail).mp hm_tail_mem
      have hprod_mem : a 0 * m_tail ∈ prodFinset A := by
        refine (mem_prodFinset_iff A _).mpr ⟨Fin.cons (a 0) bt, ?_, ?_⟩
        · intro i
          exact Fin.cases (ha_mem 0) hbt_mem i
        · rw [prod_ofFn_succ]
          simp [Fin.cons_zero, Fin.cons_succ, hbt_prod]
      have hle2 : a 0 * m_tail ≤ m := Finset.le_max' _ _ hprod_mem
      rw [← ha_prod, prod_ofFn_succ] at hle2
      have hle3 := hmul (a 0)⁻¹ _ _ hle2
      simp only [inv_mul_cancel_left] at hle3
      exact le_antisymm hle1 hle3
    refine ⟨a0, ⟨ha0_mem, ha0_prod⟩, ?_⟩
    rintro a ⟨ha_mem, ha_prod⟩
    have ht0 : (List.ofFn (fun i : Fin n => a0 i.succ)).prod = m_tail :=
      htail_eq_max a0 ha0_mem ha0_prod
    have ht : (List.ofFn (fun i : Fin n => a i.succ)).prod = m_tail :=
      htail_eq_max a ha_mem ha_prod
    have hEq_t0 : (fun i : Fin n => a0 i.succ) = atail :=
      hatail_uniq (fun i : Fin n => a0 i.succ) ⟨fun i => ha0_mem i.succ, ht0⟩
    have hEq_t : (fun i : Fin n => a i.succ) = atail :=
      hatail_uniq (fun i : Fin n => a i.succ) ⟨fun i => ha_mem i.succ, ht⟩
    have h0 : a 0 = a0 0 := by
      have h1 : a 0 * m_tail = a0 0 * m_tail :=
        calc
          a 0 * m_tail = a 0 * (List.ofFn (fun i : Fin n => a i.succ)).prod := by rw [ht]
          _ = (List.ofFn a).prod := (prod_ofFn_succ a).symm
          _ = (prodFinset A).max' hne := ha_prod
          _ = (List.ofFn a0).prod := ha0_prod.symm
          _ = a0 0 * (List.ofFn (fun i : Fin n => a0 i.succ)).prod := prod_ofFn_succ a0
          _ = a0 0 * m_tail := by rw [ht0]
      exact mul_right_cancel h1
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    rw [congrFun hEq_t j, congrFun hEq_t0 j]

/-- **Left-Orderable Full Resolution:** Any group equipped with a left-invariant linear order
satisfies `HasUniqueNProd n G` for every `n : ℕ`. -/
theorem hasUniqueNProd_of_leftOrder {G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ c a b : G, a ≤ b → c * a ≤ c * b) (n : ℕ) : HasUniqueNProd n G := by
  intro A hA
  exact ⟨(prodFinset A).max' (prodFinset_nonempty A hA),
    existsUnique_max_prodFinset_of_leftOrder hmul A hA⟩

/-- **Right-Orderable Full Resolution:** Any group equipped with a right-invariant linear order
satisfies `HasUniqueNProd n G` for every `n : ℕ`. -/
theorem hasUniqueNProd_of_rightOrder {G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ c a b : G, a ≤ b → a * c ≤ b * c) (n : ℕ) : HasUniqueNProd n G := by
  rw [← hasUniqueNProd_mulOpposite_iff]
  let _ : LinearOrder Gᵐᵒᵖ :=
    LinearOrder.lift' MulOpposite.unop MulOpposite.unop_injective
  refine hasUniqueNProd_of_leftOrder (G := Gᵐᵒᵖ) ?_ n
  intro c a b hab
  exact hmul c.unop a.unop b.unop hab

/-- **Full Resolution of Kourovka Problem 20.12 for All Left-Orderable Groups.** -/
theorem kourovka2012_of_leftOrderable {G : Type*} [Group G] [LinearOrder G]
    (hmul : ∀ c a b : G, a ≤ b → c * a ≤ c * b) (n : ℕ) :
    HasUniqueNProd n G ↔ HasUniqueNProd 2 G :=
  ⟨fun _ => hasUniqueNProd_of_leftOrder hmul 2, fun _ => hasUniqueNProd_of_leftOrder hmul n⟩

/-- `Multiplicative ℤ` satisfies `HasUniqueNProd n` for every `n : ℕ`. -/
theorem hasUniqueNProd_multiplicative_int (n : ℕ) : HasUniqueNProd n (Multiplicative ℤ) := by
  let _ : LinearOrder (Multiplicative ℤ) :=
    LinearOrder.lift' Multiplicative.toAdd Multiplicative.toAdd.injective
  refine hasUniqueNProd_of_leftOrder ?_ n
  intro c a b hab
  exact Int.add_le_add_left hab (Multiplicative.toAdd c)

/-- Every free abelian group `Multiplicative (ι → ℤ)` (arbitrary rank `ι`) satisfies
`HasUniqueNProd n` for every `n : ℕ`. -/
theorem hasUniqueNProd_freeAbelian (ι : Type*) (n : ℕ) :
    HasUniqueNProd n (Multiplicative (ι → ℤ)) := by
  let e : (∀ _ : ι, Multiplicative ℤ) ≃* Multiplicative (ι → ℤ) :=
    { toFun := fun f => Multiplicative.ofAdd (fun i => Multiplicative.toAdd (f i))
      invFun := fun f i => Multiplicative.ofAdd (Multiplicative.toAdd f i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact hasUniqueNProd_of_mulEquiv e (hasUniqueNProd_pi (fun _ => hasUniqueNProd_multiplicative_int n))

/-- The discrete integer Heisenberg group `H₃(ℤ)` realized on `ℤ × ℤ × ℤ` with group law
`(a₁, b₁, c₁) * (a₂, b₂, c₂) = (a₁ + a₂, b₁ + b₂, c₁ + c₂ + a₁ * b₂)`. -/
@[ext]
structure HeisenbergInt where
  a : ℤ
  b : ℤ
  c : ℤ

instance : Group HeisenbergInt where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b); ring
  one_mul x := by
    ext
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c + 0 * x.b = x.c; ring
  mul_one x := by
    ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 + x.a * 0 = x.c; ring
  inv_mul_cancel x := by
    ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change (-x.c + x.a * x.b) + x.c + (-x.a) * x.b = 0; ring

/-- **Explicit Non-Abelian Infinite Family:** The discrete integer Heisenberg group `H₃(ℤ)` is
non-abelian and satisfies `HasUniqueNProd n HeisenbergInt` for every `n : ℕ` (certified via the
central extension `1 → ℤ → H₃(ℤ) → ℤ × ℤ → 1`). -/
theorem hasUniqueNProd_heisenbergInt (n : ℕ) :
    (∃ x y : HeisenbergInt, x * y ≠ y * x) ∧ HasUniqueNProd n HeisenbergInt := by
  constructor
  · refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
    intro h
    have hc : (0 + 0 + 1 * 1 : ℤ) = (0 + 0 + 0 * 0 : ℤ) := congrArg HeisenbergInt.c h
    omega
  · let π : HeisenbergInt →* Multiplicative ℤ × Multiplicative ℤ :=
      { toFun := fun x => (Multiplicative.ofAdd x.a, Multiplicative.ofAdd x.b)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsurj : Function.Surjective π := fun p =>
      ⟨⟨Multiplicative.toAdd p.1, Multiplicative.toAdd p.2, 0⟩, rfl⟩
    let eN : Multiplicative ℤ ≃* π.ker :=
      { toFun := fun z => ⟨⟨0, 0, Multiplicative.toAdd z⟩, rfl⟩
        invFun := fun x => Multiplicative.ofAdd x.1.c
        left_inv := fun _ => rfl
        right_inv := fun x => by
          apply Subtype.ext
          have ha : x.1.a = 0 := congrArg (Multiplicative.toAdd ∘ Prod.fst) x.2
          have hb : x.1.b = 0 := congrArg (Multiplicative.toAdd ∘ Prod.snd) x.2
          ext
          · exact ha.symm
          · exact hb.symm
          · rfl
        map_mul' := fun z w => by
          apply Subtype.ext
          ext
          · change (0 : ℤ) = 0 + 0; ring
          · change (0 : ℤ) = 0 + 0; ring
          · change Multiplicative.toAdd z + Multiplicative.toAdd w =
              Multiplicative.toAdd z + Multiplicative.toAdd w + 0 * 0; ring }
    have hN : HasUniqueNProd n π.ker :=
      hasUniqueNProd_of_mulEquiv eN (hasUniqueNProd_multiplicative_int n)
    have hQ : HasUniqueNProd n (HeisenbergInt ⧸ π.ker) :=
      hasUniqueNProd_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective π hsurj).symm
        (hasUniqueNProd_prod (hasUniqueNProd_multiplicative_int n)
          (hasUniqueNProd_multiplicative_int n))
    exact hasUniqueNProd_of_quotient π.ker hN hQ

end OrderableGroups

section StrojnowskiAndKaplansky

/-- **Strojnowski's Theorem (1980):** Every `HasUniqueNProd 2 G` group has the two-unique-products
(`t.u.p.`) property: for all finite nonempty `A, B ⊆ G` with `|A| + |B| > 2`, there exist at least
two distinct elements `g₁ ≠ g₂` in `G` that each have a unique representation `a * b` with
`a ∈ A, b ∈ B`. -/
theorem two_unique_prods_of_hasUniqueNProd_two {G : Type*} [Group G]
    (hG : HasUniqueNProd 2 G) (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    (hcard : 2 < A.card + B.card) :
    ∃ g₁ g₂ : G, g₁ ≠ g₂ ∧
      (∃! p : G × G, (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 * p.2 = g₁) ∧
      (∃! p : G × G, (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 * p.2 = g₂) := by
  classical
  have h2 := (hasUniqueNProd_two_iff G).mp hG
  obtain ⟨g₁, ⟨a₀, b₀⟩, ⟨⟨ha₀, hb₀⟩, hab₀⟩, huniq₁⟩ := h2 A B hA hB
  by_contra hno
  -- Translate A on the left by a₀⁻¹ and B on the right by b₀⁻¹ so (1, 1) is the sole unique product.
  let A' : Finset G := A.image (fun x => a₀⁻¹ * x)
  let B' : Finset G := B.image (fun y => y * b₀⁻¹)
  have h1A' : (1 : G) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩
  have h1B' : (1 : G) ∈ B' := Finset.mem_image.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩
  have hcardA' : A'.card = A.card := Finset.card_image_of_injective A (fun _ _ h => mul_left_cancel h)
  have hcardB' : B'.card = B.card := Finset.card_image_of_injective B (fun _ _ h => mul_right_cancel h)
  -- Every (a, b) ∈ A' × B' with (a, b) ≠ (1, 1) has a distinct second representation of a * b.
  have hdup : ∀ a ∈ A', ∀ b ∈ B', (a, b) ≠ (1, 1) →
      ∃ a' ∈ A', ∃ b' ∈ B', (a', b') ≠ (a, b) ∧ a' * b' = a * b := by
    intro a ha b hb hne
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hb
    have hxy_ne : (x, y) ≠ (a₀, b₀) := by
      intro hEq
      apply hne
      have hx : x = a₀ := congrArg Prod.fst hEq
      have hy : y = b₀ := congrArg Prod.snd hEq
      simp [hx, hy]
    have hg_ne : x * y ≠ g₁ := by
      intro hEq
      exact hxy_ne (huniq₁ (x, y) ⟨⟨hxA, hyB⟩, hEq⟩)
    have hnot_uniq : ¬ ∃! p : G × G, (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 * p.2 = x * y := by
      intro hu
      exact hno ⟨g₁, x * y, hg_ne.symm, ⟨⟨a₀, b₀⟩, ⟨⟨ha₀, hb₀⟩, hab₀⟩, huniq₁⟩, hu⟩
    have hex_other : ∃ p : G × G, ((p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 * p.2 = x * y) ∧ p ≠ (x, y) := by
      by_contra hall
      push Not at hall
      exact hnot_uniq ⟨(x, y), ⟨⟨hxA, hyB⟩, rfl⟩, hall⟩
    obtain ⟨⟨x', y'⟩, ⟨⟨hx'A, hy'B⟩, hmul'⟩, hp_ne⟩ := hex_other
    refine ⟨a₀⁻¹ * x', Finset.mem_image_of_mem _ hx'A, y' * b₀⁻¹, Finset.mem_image_of_mem _ hy'B, ?_, ?_⟩
    · intro hEq
      apply hp_ne
      exact Prod.ext (mul_left_cancel (congrArg Prod.fst hEq))
        (mul_right_cancel (congrArg Prod.snd hEq))
    · calc
        (a₀⁻¹ * x') * (y' * b₀⁻¹) = a₀⁻¹ * (x' * y') * b₀⁻¹ := by group
        _ = a₀⁻¹ * (x * y) * b₀⁻¹ := by rw [hmul']
        _ = (a₀⁻¹ * x) * (y * b₀⁻¹) := by group
  -- Form Strojnowski's sets S = (B')⁻¹ * A' and T = B' * (A')⁻¹.
  let S : Finset G := (B' ×ˢ A').image (fun p => p.1⁻¹ * p.2)
  let T : Finset G := (B' ×ˢ A').image (fun p => p.1 * p.2⁻¹)
  have hS_ne : S.Nonempty :=
    ⟨1, Finset.mem_image.mpr ⟨(1, 1), Finset.mem_product.mpr ⟨h1B', h1A'⟩, by simp⟩⟩
  have hT_ne : T.Nonempty :=
    ⟨1, Finset.mem_image.mpr ⟨(1, 1), Finset.mem_product.mpr ⟨h1B', h1A'⟩, by simp⟩⟩
  obtain ⟨u, ⟨s, t⟩, ⟨⟨hsS, htT⟩, hst⟩, huniq_st⟩ := h2 S T hS_ne hT_ne
  obtain ⟨⟨b₁, a₁⟩, hba₁, rfl⟩ := Finset.mem_image.mp hsS
  obtain ⟨⟨b₂, a₂⟩, hba₂, rfl⟩ := Finset.mem_image.mp htT
  obtain ⟨hb₁, ha₁⟩ := Finset.mem_product.mp hba₁
  obtain ⟨hb₂, ha₂⟩ := Finset.mem_product.mp hba₂
  by_cases hmid : (a₁, b₂) ≠ (1, 1)
  · obtain ⟨a₁', ha₁', b₂', hb₂', hne', hmul'⟩ := hdup a₁ ha₁ b₂ hb₂ hmid
    have hs' : b₁⁻¹ * a₁' ∈ S :=
      Finset.mem_image.mpr ⟨(b₁, a₁'), Finset.mem_product.mpr ⟨hb₁, ha₁'⟩, rfl⟩
    have ht' : b₂' * a₂⁻¹ ∈ T :=
      Finset.mem_image.mpr ⟨(b₂', a₂), Finset.mem_product.mpr ⟨hb₂', ha₂⟩, rfl⟩
    have hmul_st : (b₁⁻¹ * a₁') * (b₂' * a₂⁻¹) = u := by
      calc
        (b₁⁻¹ * a₁') * (b₂' * a₂⁻¹) = b₁⁻¹ * (a₁' * b₂') * a₂⁻¹ := by group
        _ = b₁⁻¹ * (a₁ * b₂) * a₂⁻¹ := by rw [hmul']
        _ = (b₁⁻¹ * a₁) * (b₂ * a₂⁻¹) := by group
        _ = u := hst
    have hEq := huniq_st (b₁⁻¹ * a₁', b₂' * a₂⁻¹) ⟨⟨hs', ht'⟩, hmul_st⟩
    exact hne' (Prod.ext (mul_left_cancel (congrArg Prod.fst hEq))
      (mul_right_cancel (congrArg Prod.snd hEq)))
  · push Not at hmid
    have ha₁_1 : a₁ = 1 := congrArg Prod.fst hmid
    have hb₂_1 : b₂ = 1 := congrArg Prod.snd hmid
    subst ha₁_1
    subst hb₂_1
    by_cases hout : (a₂, b₁) ≠ (1, 1)
    · obtain ⟨a₂', ha₂', b₁', hb₁', hne', hmul'⟩ := hdup a₂ ha₂ b₁ hb₁ hout
      have hs' : b₁'⁻¹ * 1 ∈ S :=
        Finset.mem_image.mpr ⟨(b₁', 1), Finset.mem_product.mpr ⟨hb₁', h1A'⟩, rfl⟩
      have ht' : 1 * a₂'⁻¹ ∈ T :=
        Finset.mem_image.mpr ⟨(1, a₂'), Finset.mem_product.mpr ⟨h1B', ha₂'⟩, rfl⟩
      have hmul_st : (b₁'⁻¹ * 1) * (1 * a₂'⁻¹) = u := by
        calc
          (b₁'⁻¹ * 1) * (1 * a₂'⁻¹) = (a₂' * b₁')⁻¹ := by group
          _ = (a₂ * b₁)⁻¹ := by rw [hmul']
          _ = (b₁⁻¹ * 1) * (1 * a₂⁻¹) := by group
          _ = u := hst
      have hEq := huniq_st (b₁'⁻¹ * 1, 1 * a₂'⁻¹) ⟨⟨hs', ht'⟩, hmul_st⟩
      have hb1_eq : b₁' = b₁ := by
        have h1 := congrArg Prod.fst hEq
        simp only [mul_one, inv_inj] at h1
        exact h1
      have ha2_eq : a₂' = a₂ := by
        have h2 := congrArg Prod.snd hEq
        simp only [one_mul, inv_inj] at h2
        exact h2
      exact hne' (Prod.ext ha2_eq hb1_eq)
    · push Not at hout
      have ha₂_1 : a₂ = 1 := congrArg Prod.fst hout
      have hb₁_1 : b₁ = 1 := congrArg Prod.snd hout
      subst ha₂_1
      subst hb₁_1
      -- Now s = 1, t = 1, u = 1, and |A'| + |B'| > 2 yields an element ≠ 1 in A' or B'.
      have hcard' : 2 < A'.card + B'.card := by omega
      have hnot_both : ¬ (A'.card ≤ 1 ∧ B'.card ≤ 1) := by omega
      by_cases hAgt : 1 < A'.card
      · obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp hAgt
        have hex : ∃ x ∈ A', x ≠ 1 := by
          by_cases hx1 : x₁ = 1
          · exact ⟨x₂, hx₂, fun h => hxne (hx1.trans h.symm)⟩
          · exact ⟨x₁, hx₁, hx1⟩
        obtain ⟨x, hxA', hx1⟩ := hex
        have hs' : 1⁻¹ * x ∈ S :=
          Finset.mem_image.mpr ⟨(1, x), Finset.mem_product.mpr ⟨h1B', hxA'⟩, rfl⟩
        have ht' : 1 * x⁻¹ ∈ T :=
          Finset.mem_image.mpr ⟨(1, x), Finset.mem_product.mpr ⟨h1B', hxA'⟩, rfl⟩
        have hmul_st : (1⁻¹ * x) * (1 * x⁻¹) = u := by
          rw [← hst]
          group
        have hEq := huniq_st (1⁻¹ * x, 1 * x⁻¹) ⟨⟨hs', ht'⟩, hmul_st⟩
        have hxEq : x = 1 := by
          have h1 := congrArg Prod.fst hEq
          simpa using h1
        exact hx1 hxEq
      · have hBgt : 1 < B'.card := by omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp hBgt
        have hex : ∃ y ∈ B', y ≠ 1 := by
          by_cases hy1 : y₁ = 1
          · exact ⟨y₂, hy₂, fun h => hyne (hy1.trans h.symm)⟩
          · exact ⟨y₁, hy₁, hy1⟩
        obtain ⟨y, hyB', hy1⟩ := hex
        have hs' : y⁻¹ * 1 ∈ S :=
          Finset.mem_image.mpr ⟨(y, 1), Finset.mem_product.mpr ⟨hyB', h1A'⟩, rfl⟩
        have ht' : y * 1⁻¹ ∈ T :=
          Finset.mem_image.mpr ⟨(y, 1), Finset.mem_product.mpr ⟨hyB', h1A'⟩, rfl⟩
        have hmul_st : (y⁻¹ * 1) * (y * 1⁻¹) = u := by
          rw [← hst]
          group
        have hEq := huniq_st (y⁻¹ * 1, y * 1⁻¹) ⟨⟨hs', ht'⟩, hmul_st⟩
        have hyEq : y = 1 := by
          have h1 := congrArg Prod.fst hEq
          simpa using h1
        exact hy1 hyEq

private lemma coeff_mul_eq_of_unique_prod {R G : Type*} [Semiring R] [Group G]
    (x y : MonoidAlgebra R G) {g a b : G}
    (huniq : ∀ p : G × G, (p.1 ∈ x.coeff.support ∧ p.2 ∈ y.coeff.support) ∧ p.1 * p.2 = g →
      p = (a, b))
    (ha : a ∈ x.coeff.support) (hab : a * b = g) :
    (x * y).coeff g = x.coeff a * y.coeff b := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left]
  rw [Finsupp.sum]
  rw [Finset.sum_eq_single a]
  · have hb : a⁻¹ * g = b := by
      rw [← hab, inv_mul_cancel_left]
    rw [hb]
  · intro h hh hha
    by_cases hy0 : y.coeff (h⁻¹ * g) = 0
    · rw [hy0, mul_zero]
    · exfalso
      have hy_supp : h⁻¹ * g ∈ y.coeff.support := Finsupp.mem_support_iff.mpr hy0
      have hmul : h * (h⁻¹ * g) = g := mul_inv_cancel_left h g
      have hEq := huniq (h, h⁻¹ * g) ⟨⟨hh, hy_supp⟩, hmul⟩
      exact hha (congrArg Prod.fst hEq)
  · intro ha'
    exact (ha' ha).elim

/-- **Kaplansky's Zero-Divisor Conjecture for `HasUniqueNProd 2 G` Groups:** If `G` is a unique
product group and `R` has no zero divisors, then the group ring `MonoidAlgebra R G` has no zero
divisors. -/
theorem monoidAlgebra_noZeroDivisors_of_hasUniqueNProd_two {R G : Type*}
    [Semiring R] [NoZeroDivisors R] [Group G] (hG : HasUniqueNProd 2 G) :
    NoZeroDivisors (MonoidAlgebra R G) := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hx0, hy0⟩ := hne
  have hx_ne : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hx0)
  have hy_ne : y.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hy0)
  obtain ⟨g, ⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, huniq⟩ :=
    (hasUniqueNProd_two_iff G).mp hG x.coeff.support y.coeff.support hx_ne hy_ne
  have hcoeff := coeff_mul_eq_of_unique_prod x y huniq ha hab
  rw [hxy, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  have hxa : x.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hyb : y.coeff b ≠ 0 := Finsupp.mem_support_iff.mp hb
  exact mul_ne_zero hxa hyb hcoeff.symm

/-- **Kaplansky's Unit Conjecture for `HasUniqueNProd 2 G` Groups:** If `G` is a unique product
group and `R` is a nontrivial semiring with no zero divisors, then every unit of
`MonoidAlgebra R G` is a trivial unit `MonoidAlgebra.single g u` (`IsUnit u`). -/
theorem monoidAlgebra_isUnit_iff_of_hasUniqueNProd_two {R G : Type*}
    [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    (hG : HasUniqueNProd 2 G) (f : MonoidAlgebra R G) :
    IsUnit f ↔ ∃ (g : G) (u : R), IsUnit u ∧ f = MonoidAlgebra.single g u := by
  classical
  constructor
  · rintro ⟨⟨x, y, hxy, hyx⟩, rfl⟩
    change x * y = 1 at hxy
    have hx0 : x ≠ 0 := by
      intro hx
      rw [hx, zero_mul] at hxy
      exact zero_ne_one hxy
    have hy0 : y ≠ 0 := by
      intro hy
      rw [hy, mul_zero] at hxy
      exact zero_ne_one hxy
    have hx_ne : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hx0)
    have hy_ne : y.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hy0)
    have hsum_le : x.coeff.support.card + y.coeff.support.card ≤ 2 := by
      by_contra hgt
      have hcard : 2 < x.coeff.support.card + y.coeff.support.card := by omega
      obtain ⟨g₁, g₂, hne12, ⟨⟨a₁, b₁⟩, ⟨⟨ha₁, hb₁⟩, hab₁⟩, huniq₁⟩,
        ⟨⟨a₂, b₂⟩, ⟨⟨ha₂, hb₂⟩, hab₂⟩, huniq₂⟩⟩ :=
        two_unique_prods_of_hasUniqueNProd_two hG x.coeff.support y.coeff.support hx_ne hy_ne hcard
      have hc₁ : (x * y).coeff g₁ ≠ 0 := by
        rw [coeff_mul_eq_of_unique_prod x y huniq₁ ha₁ hab₁]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₁) (Finsupp.mem_support_iff.mp hb₁)
      have hc₂ : (x * y).coeff g₂ ≠ 0 := by
        rw [coeff_mul_eq_of_unique_prod x y huniq₂ ha₂ hab₂]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp ha₂) (Finsupp.mem_support_iff.mp hb₂)
      rw [hxy, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc₁ hc₂
      have hg₁ : g₁ = 1 := by
        by_contra h1
        exact hc₁ (Finsupp.single_eq_of_ne (fun heq => h1 heq))
      have hg₂ : g₂ = 1 := by
        by_contra h2
        exact hc₂ (Finsupp.single_eq_of_ne (fun heq => h2 heq))
      exact hne12 (hg₁.trans hg₂.symm)
    have hx_card : x.coeff.support.card = 1 := by
      have h1 := hx_ne.card_pos
      have h2 := hy_ne.card_pos
      omega
    have hy_card : y.coeff.support.card = 1 := by
      have h1 := hx_ne.card_pos
      have h2 := hy_ne.card_pos
      omega
    obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.mp hx_card
    obtain ⟨h, hh_eq⟩ := Finset.card_eq_one.mp hy_card
    have hx_single : x = MonoidAlgebra.single g (x.coeff g) := by
      apply MonoidAlgebra.ext
      ext k
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hkg : g = k
      · subst hkg
        simp
      · rw [if_neg hkg]
        have hk_not : k ∉ x.coeff.support := by
          rw [hg_eq, Finset.mem_singleton]
          exact Ne.symm hkg
        exact Finsupp.notMem_support_iff.mp hk_not
    have hy_single : y = MonoidAlgebra.single h (y.coeff h) := by
      apply MonoidAlgebra.ext
      ext k
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hkh : h = k
      · subst hkh
        simp
      · rw [if_neg hkh]
        have hk_not : k ∉ y.coeff.support := by
          rw [hh_eq, Finset.mem_singleton]
          exact Ne.symm hkh
        exact Finsupp.notMem_support_iff.mp hk_not
    have hmul_s : MonoidAlgebra.single (g * h) (x.coeff g * y.coeff h) =
        MonoidAlgebra.single (1 : G) (1 : R) := by
      rw [← MonoidAlgebra.single_mul_single, ← hx_single, ← hy_single, hxy, MonoidAlgebra.one_def]
    have hmul_s2 : MonoidAlgebra.single (h * g) (y.coeff h * x.coeff g) =
        MonoidAlgebra.single (1 : G) (1 : R) := by
      rw [← MonoidAlgebra.single_mul_single, ← hx_single, ← hy_single]
      exact hyx
    have h12 := (MonoidAlgebra.single_inj).mp hmul_s
    have h21 := (MonoidAlgebra.single_inj).mp hmul_s2
    have h1ne0 : (1 : R) ≠ 0 := one_ne_zero
    have hrl : x.coeff g * y.coeff h = 1 := by
      rcases h12 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (h1ne0 h).elim
    have hlr : y.coeff h * x.coeff g = 1 := by
      rcases h21 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (h1ne0 h).elim
    exact ⟨g, x.coeff g, ⟨⟨x.coeff g, y.coeff h, hrl, hlr⟩, rfl⟩, hx_single⟩
  · rintro ⟨g, u, ⟨⟨u, v, huv, hvu⟩, rfl⟩, rfl⟩
    refine ⟨⟨MonoidAlgebra.single g u, MonoidAlgebra.single g⁻¹ v, ?_, ?_⟩, rfl⟩
    · rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, huv, MonoidAlgebra.one_def]
    · rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, hvu, MonoidAlgebra.one_def]

end StrojnowskiAndKaplansky

end Kourovka.«20.12».Track13
