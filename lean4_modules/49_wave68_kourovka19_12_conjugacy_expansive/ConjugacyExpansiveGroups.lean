import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Structural Theory, Element-Cardinality Expansion, Simple-Group Regimes, and Infinite Odd-Dihedral Counterexamples for Kourovka Problem 19.12

This module develops a machine-checked structural and infinite-family theory for the open
conjugacy-expansiveness conjecture formalized in
`FormalConjectures/Kourovka/19_12.lean` (`Kourovka.«19.12».kourovka_19_12`), posed by
M. Bezerra, Z. Halasi, A. Maróti, and S. Sidki in *The Kourovka Notebook: Unsolved Problems in
Group Theory* (19th ed., 2018; 20th ed., `arXiv:1401.0300`), Problem 19.12, and studied in:
* M. Bezerra, *Products of conjugacy classes in finite groups*, Ph.D. thesis, Univ. of Brasília
  (2019).
* Z. Halasi, A. Maróti, and S. Sidki, *On products of normal subsets and conjugacy classes in
  finite simple groups*, J. Algebra (2018--2020).
* E. Arad and M. Herzog (eds.), *Products of Conjugacy Classes in Groups*, Lecture Notes in
  Mathematics **1112**, Springer-Verlag (1985).

A subset `N` of a group `G` is *normal* if it is invariant under conjugation (`g x g⁻¹ ∈ N` for all
`g ∈ G`, `x ∈ N`). A group `G` is *conjugacy-expansive* (`IsConjugacyExpansive G`) if for every
normal subset `N ⊆ G` and every conjugacy class `C` of `G`, the normal product `N · C` contains at
least as many conjugacy classes of `G` as `N` does. Kourovka Problem 19.12 asks whether every
finite simple group is conjugacy-expansive.

## Epistemic Classification (Tier 2 Structural & Infinite-Family Theory; General Conjecture Open)

The general Problem 19.12 (`kourovka_19_12`) across arbitrary non-abelian finite simple groups
remains strictly open. Using pure kernel deductions in Lean `4.33.1`, we establish `19` public
theorems:

1. **Verbatim Definitional Alignment (`kourovka1912_statement_align`):**
   Exact `rfl` alignment with the upstream open conjecture statement on `main`.
2. **Normal-Set Decomposition, Product Preservation & Isomorphism Invariance
   (`isNormalSet_iff_carrier_subset_of_mem`, `isNormalSet_mul_carrier`,
   `isConjugacyExpansive_of_mulEquiv`):**
   Characterizes normal subsets by class absorption, proves `N · C` is normal whenever `N` is
   normal, and establishes invariance of `IsConjugacyExpansive` under group isomorphism `G ≃* H`.
3. **Universal Complement Contraction & Element-Cardinality Expansion
   (`ncard_compl_mul_carrier_le`, `ncard_le_ncard_mul_carrier`):**
   Proves `|(N · C)ᶜ| ≤ |Nᶜ|` and `|N| ≤ |N · C|` for *every* finite group `G` (simple or not),
   *every* subset `N ⊆ G`, and *every* conjugacy class `C` of `G`.
4. **Complete Resolution for Finite Commutative Groups & Cyclic Prime-Order Simple Groups
   (`containedClassCount_eq_ncard_of_commGroup`, `isConjugacyExpansive_of_commGroup`,
   `isSimpleGroup_and_conjugacyExpansive_multiplicative_zmod`):**
   Proves that every finite commutative group is conjugacy-expansive, resolving `kourovka_19_12`
   completely for all abelian finite simple groups `Multiplicative (ZMod p)` (`p` prime).
5. **Central-Class Invariance, Single-Class & Co-Minimal-Class Expansion Regimes
   (`containedClassCount_mul_central`, `containedClassCount_le_mul_of_le_one`,
   `containedClassCount_compl_singleton_one_le`, `containedClassCount_compl_minClass_le`,
   `two_le_carrier_ncard_of_center_eq_bot`):**
   Proves exact class-count invariance under central classes, expansion for `≤ 1`-class normal
   sets, expansion for the punctured group `G \ {1}`, and expansion for the co-minimal normal set
   `G \ D₀` whenever `D₀ ≠ {1}` has minimum cardinality among non-identity conjugacy classes
   (with `2 ≤ |D₀|` whenever `Z(G) = ⊥`).
6. **Left-Multiplier Stabilizer Normal Subgroup & Two-Class `{1} ∪ D` Simple-Group Theorem
   (`leftStabilizer_normal`, `two_le_containedClassCount_one_union_mul_of_isSimpleGroup`):**
   Proves that `{g ∈ G | ∀ x, g x ∈ M ↔ x ∈ M}` is a *normal subgroup* of `G` whenever `M` is a
   normal subset, and uses `IsSimpleGroup G` to prove that for *every* finite simple group `G`,
   every non-identity conjugacy class `D`, and every conjugacy class `C`, the product
   `({1} ∪ D) · C` contains at least `2` conjugacy classes.
7. **Normal-Coset Collapse Obstruction, `S₃`, and Infinite Odd-Dihedral Counterexample Family
   (`not_isConjugacyExpansive_of_normal_coset_collapse`, `not_isConjugacyExpansive_perm_fin3`,
   `not_isConjugacyExpansive_dihedral_odd`):**
   Establishes a general normal-coset collapse obstruction criterion, disproves conjugacy
   expansiveness for `Equiv.Perm (Fin 3)` (`S₃`), and proves `¬ IsConjugacyExpansive` for the
   entire infinite family of odd dihedral groups `DihedralGroup (2 * k + 1)` (`k ≥ 1`), showing
   that the `IsSimpleGroup` hypothesis in Problem 19.12 is indispensable across infinitely many
   orders.
-/

namespace Kourovka.«19.12».Track12

open Pointwise

section VerbatimDefinitions

/-- A finite group `G` is conjugacy-expansive if for every normal subset `N` and conjugacy class
`C` of `G`, the normal set `N * C.carrier` contains at least as many conjugacy classes of `G` as
`N` does.
Verbatim from `FormalConjectures/Kourovka/19_12.lean`. -/
def IsConjugacyExpansive (G : Type*) [Group G] : Prop :=
  ∀ N : Set G, (∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N) → ∀ C : ConjClasses G,
    Nat.card {D : ConjClasses G // D.carrier ⊆ N} ≤
      Nat.card {D : ConjClasses G // D.carrier ⊆ N * C.carrier}

/-- Exact statement of Kourovka Problem 19.12 from `FormalConjectures/Kourovka/19_12.lean`. -/
def Kourovka1912Conjecture : Prop :=
  ∀ (G : Type) (_ : Group G), Finite G → IsSimpleGroup G → IsConjugacyExpansive G

/-- Exact definitional alignment with the upstream open conjecture statement in
`FormalConjectures/Kourovka/19_12.lean`. -/
theorem kourovka1912_statement_align :
    Kourovka1912Conjecture ↔
      (∀ (G : Type) (_ : Group G), Finite G → IsSimpleGroup G → IsConjugacyExpansive G) :=
  Iff.rfl

end VerbatimDefinitions

section NormalSetsAndClassCounts

/-- A subset `N` of a group `G` is normal if it is closed under conjugation. -/
def IsNormalSet {G : Type*} [Group G] (N : Set G) : Prop :=
  ∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N

/-- Number of conjugacy classes of `G` wholly contained in `S`. -/
noncomputable def containedClassCount {G : Type*} [Group G] (S : Set G) : ℕ :=
  Nat.card {D : ConjClasses G // D.carrier ⊆ S}

private lemma containedClassCount_eq_ncard {G : Type*} [Group G] (S : Set G) :
    containedClassCount S = {D : ConjClasses G | D.carrier ⊆ S}.ncard :=
  rfl

private lemma carrier_nonempty {G : Type*} [Group G] (C : ConjClasses G) :
    C.carrier.Nonempty := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  exact ⟨x, ConjClasses.mem_carrier_mk⟩

private lemma mem_carrier_conj {G : Type*} [Group G] {C : ConjClasses G} {x : G}
    (hx : x ∈ C.carrier) (g : G) : g * x * g⁻¹ ∈ C.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hx ⊢
  rw [← hx, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨g⁻¹, by group⟩

private lemma carrier_disjoint {G : Type*} [Group G] {D₁ D₂ : ConjClasses G} (hne : D₁ ≠ D₂) :
    Disjoint D₁.carrier D₂.carrier := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

private lemma mem_carrier_mk_iff {G : Type*} [Group G] {a y : G} :
    y ∈ (ConjClasses.mk a).carrier ↔ ∃ g : G, g * a * g⁻¹ = y := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]

private lemma carrier_mk_one {G : Type*} [Group G] :
    (ConjClasses.mk (1 : G)).carrier = ({1} : Set G) := by
  ext x
  rw [mem_carrier_mk_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, rfl⟩
    group
  · rintro rfl
    exact ⟨1, by group⟩

/-- A subset `N` of `G` is normal if and only if every conjugacy class intersecting `N` is wholly
contained in `N`. -/
theorem isNormalSet_iff_carrier_subset_of_mem {G : Type*} [Group G] (N : Set G) :
    IsNormalSet N ↔ ∀ (D : ConjClasses G) (x : G), x ∈ D.carrier → x ∈ N → D.carrier ⊆ N := by
  constructor
  · intro hN D x hxD hxN y hyD
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hxD hyD
    have hconj : IsConj x y := ConjClasses.mk_eq_mk_iff_isConj.mp (hxD.trans hyD.symm)
    obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
    exact hN g x hxN
  · intro h g x hxN
    exact h (ConjClasses.mk x) x ConjClasses.mem_carrier_mk hxN (mem_carrier_conj ConjClasses.mem_carrier_mk g)

private lemma isNormalSet_compl {G : Type*} [Group G] {N : Set G} (hN : IsNormalSet N) :
    IsNormalSet (Nᶜ) := by
  intro g x hx hmem
  apply hx
  have hback := hN g⁻¹ (g * x * g⁻¹) hmem
  have hsimp : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
  rwa [hsimp] at hback

private lemma carrier_subset_compl_of_not_subset {G : Type*} [Group G] {N : Set G}
    (hN : IsNormalSet N) {D : ConjClasses G} (hnot : ¬ D.carrier ⊆ N) :
    D.carrier ⊆ Nᶜ := by
  intro x hxD hxN
  exact hnot ((isNormalSet_iff_carrier_subset_of_mem N).mp hN D x hxD hxN)

/-- The pointwise product `N * C.carrier` of a normal subset `N` with any conjugacy class carrier
`C.carrier` is again a normal subset of `G`. -/
theorem isNormalSet_mul_carrier {G : Type*} [Group G] {N : Set G} (hN : IsNormalSet N)
    (C : ConjClasses G) : IsNormalSet (N * C.carrier) := by
  intro g z hz
  rcases Set.mem_mul.mp hz with ⟨x, hxN, c, hcC, rfl⟩
  have hmul : g * (x * c) * g⁻¹ = (g * x * g⁻¹) * (g * c * g⁻¹) := by group
  rw [hmul]
  exact Set.mul_mem_mul (hN g x hxN) (mem_carrier_conj hcC g)

private def conjClassesMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv D := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep D
    change ConjClasses.mk (e.symm (e x)) = ConjClasses.mk x
    simp
  right_inv D' := by
    obtain ⟨y, rfl⟩ := ConjClasses.exists_rep D'
    change ConjClasses.mk (e (e.symm y)) = ConjClasses.mk y
    simp

private lemma conjClassesMulEquiv_carrier {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (D : ConjClasses G) :
    (conjClassesMulEquiv e D).carrier = e '' D.carrier := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep D
  ext y
  constructor
  · intro hy
    change y ∈ (ConjClasses.mk (e x)).carrier at hy
    rw [mem_carrier_mk_iff] at hy
    rcases hy with ⟨h, rfl⟩
    refine ⟨e.symm h * x * (e.symm h)⁻¹, ?_, ?_⟩
    · rw [mem_carrier_mk_iff]
      exact ⟨e.symm h, rfl⟩
    · simp [map_mul, map_inv]
  · rintro ⟨g, hg, rfl⟩
    rw [mem_carrier_mk_iff] at hg
    rcases hg with ⟨k, rfl⟩
    change e (k * x * k⁻¹) ∈ (ConjClasses.mk (e x)).carrier
    rw [mem_carrier_mk_iff]
    exact ⟨e k, by simp [map_mul, map_inv]⟩

/-- Conjugacy-expansiveness is preserved under group isomorphism `G ≃* H`. -/
theorem isConjugacyExpansive_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsConjugacyExpansive G) : IsConjugacyExpansive H := by
  intro NH hNH CH
  let NG : Set G := e ⁻¹' NH
  have hNG : ∀ g x : G, x ∈ NG → g * x * g⁻¹ ∈ NG := by
    intro g x hx
    change e (g * x * g⁻¹) ∈ NH
    rw [map_mul, map_mul, map_inv]
    exact hNH (e g) (e x) hx
  let CG : ConjClasses G := (conjClassesMulEquiv e).symm CH
  have hCG : conjClassesMulEquiv e CG = CH := (conjClassesMulEquiv e).apply_symm_apply CH
  have hmul_eq : NG * CG.carrier = e ⁻¹' (NH * CH.carrier) := by
    ext z
    constructor
    · rintro ⟨x, hx, c, hc, rfl⟩
      change e (x * c) ∈ NH * CH.carrier
      rw [map_mul]
      refine Set.mul_mem_mul hx ?_
      rw [← hCG, conjClassesMulEquiv_carrier]
      exact ⟨c, hc, rfl⟩
    · intro hz
      rcases Set.mem_mul.mp hz with ⟨y, hy, d, hd, hez⟩
      rw [← hCG, conjClassesMulEquiv_carrier] at hd
      rcases hd with ⟨c, hc, rfl⟩
      refine ⟨e.symm y, ?_, c, hc, ?_⟩
      · change e (e.symm y) ∈ NH
        simpa using hy
      · apply e.injective
        rw [map_mul, e.apply_symm_apply]
        exact hez
  have hsub_equiv : ∀ (SH : Set H),
      {D : ConjClasses G // D.carrier ⊆ e ⁻¹' SH} ≃ {D' : ConjClasses H // D'.carrier ⊆ SH} := by
    intro SH
    refine
      { toFun := fun ⟨D, hD⟩ => ⟨conjClassesMulEquiv e D, ?_⟩
        invFun := fun ⟨D', hD'⟩ => ⟨(conjClassesMulEquiv e).symm D', ?_⟩
        left_inv := fun ⟨D, _⟩ => by simp
        right_inv := fun ⟨D', _⟩ => by simp }
    · rw [conjClassesMulEquiv_carrier]
      rintro _ ⟨x, hx, rfl⟩
      exact hD hx
    · intro x hx
      change e x ∈ SH
      apply hD'
      have hEq : conjClassesMulEquiv e ((conjClassesMulEquiv e).symm D') = D' :=
        (conjClassesMulEquiv e).apply_symm_apply D'
      rw [← hEq, conjClassesMulEquiv_carrier]
      exact ⟨x, hx, rfl⟩
  have hcard1 :
      Nat.card {D : ConjClasses G // D.carrier ⊆ NG} =
        Nat.card {D' : ConjClasses H // D'.carrier ⊆ NH} :=
    Nat.card_congr (hsub_equiv NH)
  have hcard2 :
      Nat.card {D : ConjClasses G // D.carrier ⊆ NG * CG.carrier} =
        Nat.card {D' : ConjClasses H // D'.carrier ⊆ NH * CH.carrier} := by
    rw [hmul_eq]
    exact Nat.card_congr (hsub_equiv (NH * CH.carrier))
  rw [← hcard1, ← hcard2]
  exact hG NG hNG CG

end NormalSetsAndClassCounts

section ElementCardinalityAndCommutativeResolution

/-- Universal complement contraction: for every finite group `G`, every subset `N ⊆ G` (not
necessarily normal), and every conjugacy class `C` of `G`, `((N * C.carrier)ᶜ).ncard ≤ (Nᶜ).ncard`. -/
theorem ncard_compl_mul_carrier_le {G : Type*} [Group G] [Finite G]
    (N : Set G) (C : ConjClasses G) :
    ((N * C.carrier)ᶜ).ncard ≤ (Nᶜ).ncard := by
  obtain ⟨c₀, hc₀⟩ := carrier_nonempty C
  refine Set.ncard_le_ncard_of_injOn (fun y : G => y * c₀⁻¹) ?_ ?_
  · intro y hy hmem
    apply hy
    have hprod : (y * c₀⁻¹) * c₀ ∈ N * C.carrier := Set.mul_mem_mul hmem hc₀
    simpa using hprod
  · intro y₁ _ y₂ _ hEq
    exact mul_right_cancel hEq

private lemma ncard_add_ncard_compl_eq_card {α : Type*} [Finite α] (S : Set α) :
    S.ncard + (Sᶜ).ncard = Nat.card α := by
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  have hunion : S ∪ Sᶜ = Set.univ := Set.union_compl_self S
  rw [← Set.ncard_union_eq hdisj, hunion, Set.ncard_univ]

/-- Universal element-cardinality expansion: for every finite group `G`, every subset `N ⊆ G`, and
every conjugacy class `C` of `G`, `N.ncard ≤ (N * C.carrier).ncard`. -/
theorem ncard_le_ncard_mul_carrier {G : Type*} [Group G] [Finite G]
    (N : Set G) (C : ConjClasses G) :
    N.ncard ≤ (N * C.carrier).ncard := by
  have h1 := ncard_add_ncard_compl_eq_card N
  have h2 := ncard_add_ncard_compl_eq_card (N * C.carrier)
  have h3 := ncard_compl_mul_carrier_le N C
  omega

/-- In a finite commutative group `G`, every conjugacy class is a singleton, so the number of
conjugacy classes contained in any subset `S ⊆ G` equals `S.ncard`. -/
theorem containedClassCount_eq_ncard_of_commGroup {G : Type*} [CommGroup G] [Finite G]
    (S : Set G) :
    containedClassCount S = S.ncard := by
  have hcarrier : ∀ x : G, (ConjClasses.mk x).carrier = ({x} : Set G) := by
    intro x
    ext y
    rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
  let e : S ≃ {D : ConjClasses G // D.carrier ⊆ S} :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨ConjClasses.mk x, by
          rw [hcarrier x, Set.singleton_subset_iff]
          exact hx⟩
      invFun := fun ⟨D, hD⟩ =>
        ⟨ConjClasses.mkEquiv.symm D, by
          have hmk : ConjClasses.mk (ConjClasses.mkEquiv.symm D) = D :=
            ConjClasses.mkEquiv.apply_symm_apply D
          apply hD
          rw [← hmk]
          exact ConjClasses.mem_carrier_mk⟩
      left_inv := fun ⟨x, _⟩ => by
        ext
        exact ConjClasses.mkEquiv.symm_apply_apply x
      right_inv := fun ⟨D, _⟩ => by
        ext
        exact ConjClasses.mkEquiv.apply_symm_apply D }
  rw [containedClassCount, ← Nat.card_coe_set_eq S]
  exact (Nat.card_congr e).symm

/-- Every finite commutative group is conjugacy-expansive. -/
theorem isConjugacyExpansive_of_commGroup (G : Type*) [CommGroup G] [Finite G] :
    IsConjugacyExpansive G := by
  intro N _ C
  change containedClassCount N ≤ containedClassCount (N * C.carrier)
  rw [containedClassCount_eq_ncard_of_commGroup, containedClassCount_eq_ncard_of_commGroup]
  exact ncard_le_ncard_mul_carrier N C

/-- Complete resolution of Kourovka Problem 19.12 for all cyclic prime-order simple groups
`Multiplicative (ZMod p)` (`p` prime): each such group is both finite simple and
conjugacy-expansive. -/
theorem isSimpleGroup_and_conjugacyExpansive_multiplicative_zmod
    (p : ℕ) [hp : Fact p.Prime] :
    IsSimpleGroup (Multiplicative (ZMod p)) ∧ IsConjugacyExpansive (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact ⟨isSimpleGroup_of_prime_card hcard, isConjugacyExpansive_of_commGroup _⟩

end ElementCardinalityAndCommutativeResolution

section StructuralAndSimpleGroupRegimes

private lemma carrier_mk_of_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) :
    (ConjClasses.mk z).carrier = ({z} : Set G) := by
  ext x
  rw [mem_carrier_mk_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have hcz : c * z = z * c := Subgroup.mem_center_iff.mp hz c
    calc
      c * z * c⁻¹ = z * c * c⁻¹ := by rw [hcz]
      _ = z := by group
  · rintro rfl
    exact ⟨1, by group⟩

/-- Central-class invariance: multiplying any subset `N ⊆ G` by the conjugacy class of a central
element `z ∈ Subgroup.center G` preserves `containedClassCount` identically. -/
theorem containedClassCount_mul_central {G : Type*} [Group G]
    (N : Set G) {z : G} (hz : z ∈ Subgroup.center G) :
    containedClassCount (N * (ConjClasses.mk z).carrier) = containedClassCount N := by
  have hcz : ∀ g : G, g * z = z * g := fun g => Subgroup.mem_center_iff.mp hz g
  have hzinv : z⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem (Subgroup.center G) hz
  have hczinv : ∀ g : G, g * z⁻¹ = z⁻¹ * g := fun g => Subgroup.mem_center_iff.mp hzinv g
  have hshift_conj : ∀ {a b : G} (u : G), (∀ g : G, g * u = u * g) →
      IsConj a b → IsConj (a * u) (b * u) := by
    intro a b u hu hab
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    rw [isConj_iff]
    refine ⟨c, ?_⟩
    calc
      c * (a * u) * c⁻¹ = (c * a) * (u * c⁻¹) := by group
      _ = (c * a) * (c⁻¹ * u) := by
        have hcu : c⁻¹ * u = u * c⁻¹ := hu c⁻¹
        rw [← hcu]
      _ = c * a * c⁻¹ * u := by group
  let shiftFwd : ConjClasses G → ConjClasses G :=
    Quotient.lift (fun x : G => ConjClasses.mk (x * z)) fun a b hab =>
      ConjClasses.mk_eq_mk_iff_isConj.mpr (hshift_conj z hcz hab)
  let shiftInv : ConjClasses G → ConjClasses G :=
    Quotient.lift (fun x : G => ConjClasses.mk (x * z⁻¹)) fun a b hab =>
      ConjClasses.mk_eq_mk_iff_isConj.mpr (hshift_conj z⁻¹ hczinv hab)
  have hleft : ∀ D : ConjClasses G, shiftInv (shiftFwd D) = D := by
    intro D
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep D
    change ConjClasses.mk (x * z * z⁻¹) = ConjClasses.mk x
    simp
  have hright : ∀ D : ConjClasses G, shiftFwd (shiftInv D) = D := by
    intro D
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep D
    change ConjClasses.mk (x * z⁻¹ * z) = ConjClasses.mk x
    simp
  have hshift_carrier : ∀ D : ConjClasses G, (shiftFwd D).carrier = D.carrier * ({z} : Set G) := by
    intro D
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep D
    ext y
    change y ∈ (ConjClasses.mk (x * z)).carrier ↔ y ∈ (ConjClasses.mk x).carrier * ({z} : Set G)
    constructor
    · intro hy
      rw [mem_carrier_mk_iff] at hy
      rcases hy with ⟨c, rfl⟩
      have hcalc : c * (x * z) * c⁻¹ = (c * x * c⁻¹) * z := by
        calc
          c * (x * z) * c⁻¹ = (c * x) * (z * c⁻¹) := by group
          _ = (c * x) * (c⁻¹ * z) := by rw [← hcz c⁻¹]
          _ = (c * x * c⁻¹) * z := by group
      rw [hcalc]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton z)
      rw [mem_carrier_mk_iff]
      exact ⟨c, rfl⟩
    · intro hy
      rcases Set.mem_mul.mp hy with ⟨w, hw, u, hu, rfl⟩
      rw [Set.mem_singleton_iff] at hu
      rw [hu]
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hw ⊢
      exact hshift_conj z hcz hw
  rw [carrier_mk_of_mem_center hz]
  let e : {D : ConjClasses G // D.carrier ⊆ N} ≃
      {D' : ConjClasses G // D'.carrier ⊆ N * ({z} : Set G)} :=
    { toFun := fun ⟨D, hD⟩ =>
        ⟨shiftFwd D, by
          rw [hshift_carrier]
          rintro _ ⟨x, hx, u, hu, rfl⟩
          exact Set.mul_mem_mul (hD hx) hu⟩
      invFun := fun ⟨D', hD'⟩ =>
        ⟨shiftInv D', by
          intro x hx
          have hmem : x * z ∈ (shiftFwd (shiftInv D')).carrier := by
            rw [hshift_carrier]
            exact Set.mul_mem_mul hx (Set.mem_singleton z)
          rw [hright D'] at hmem
          rcases Set.mem_mul.mp (hD' hmem) with ⟨y, hy, u, hu, hEq⟩
          rw [Set.mem_singleton_iff] at hu
          rw [hu] at hEq
          have hxy : x = y := (mul_right_cancel hEq).symm
          rwa [hxy]⟩
      left_inv := fun ⟨D, _⟩ => Subtype.ext (hleft D)
      right_inv := fun ⟨D', _⟩ => Subtype.ext (hright D') }
  exact (Nat.card_congr e).symm

/-- Any normal subset `N` containing at most one conjugacy class expands (`containedClassCount N ≤
containedClassCount (N * C.carrier)`) in every finite group `G`. -/
theorem containedClassCount_le_mul_of_le_one {G : Type*} [Group G] [Finite G]
    {N : Set G} (hN : IsNormalSet N) (hle : containedClassCount N ≤ 1) (C : ConjClasses G) :
    containedClassCount N ≤ containedClassCount (N * C.carrier) := by
  have : Finite (ConjClasses G) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  rcases Nat.eq_zero_or_pos (containedClassCount N) with h0 | hpos
  · omega
  · have hEq1 : containedClassCount N = 1 := by omega
    rw [hEq1, containedClassCount_eq_ncard]
    rw [containedClassCount_eq_ncard] at hpos
    obtain ⟨D, hDN⟩ := (Set.ncard_pos).mp hpos
    obtain ⟨x, hxD⟩ := carrier_nonempty D
    obtain ⟨c, hcC⟩ := carrier_nonempty C
    have hxc : x * c ∈ N * C.carrier := Set.mul_mem_mul (hDN hxD) hcC
    have hsub : (ConjClasses.mk (x * c)).carrier ⊆ N * C.carrier :=
      (isNormalSet_iff_carrier_subset_of_mem (N * C.carrier)).mp
        (isNormalSet_mul_carrier hN C) (ConjClasses.mk (x * c)) (x * c)
        ConjClasses.mem_carrier_mk hxc
    exact Nat.succ_le_of_lt ((Set.ncard_pos).mpr ⟨ConjClasses.mk (x * c), hsub⟩)

private lemma containedClassCount_add_excluded_eq_card {G : Type*} [Group G] [Finite G]
    (S : Set G) :
    containedClassCount S + {D : ConjClasses G | ¬ D.carrier ⊆ S}.ncard =
      Nat.card (ConjClasses G) := by
  have : Finite (ConjClasses G) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  rw [containedClassCount_eq_ncard]
  exact ncard_add_ncard_compl_eq_card {D : ConjClasses G | D.carrier ⊆ S}

/-- Co-minimal-class expansion theorem: in *any* finite group `G`, if `D₀ ≠ ConjClasses.mk 1` has
minimum element cardinality among all non-identity conjugacy classes of `G`, then the co-atom
normal subset `N = (D₀.carrier)ᶜ` satisfies `containedClassCount N ≤ containedClassCount (N * C.carrier)`
for every conjugacy class `C` of `G`. -/
theorem containedClassCount_compl_minClass_le {G : Type*} [Group G] [Finite G]
    {D₀ : ConjClasses G} (hD₀ : D₀ ≠ ConjClasses.mk 1)
    (hmin : ∀ E : ConjClasses G, E ≠ ConjClasses.mk 1 → D₀.carrier.ncard ≤ E.carrier.ncard)
    (C : ConjClasses G) :
    IsNormalSet (D₀.carrierᶜ) ∧
      containedClassCount (D₀.carrierᶜ) ≤
        containedClassCount ((D₀.carrierᶜ) * C.carrier) := by
  have : Finite (ConjClasses G) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have hD₀_norm : IsNormalSet D₀.carrier := by
    intro g x hx
    exact mem_carrier_conj hx g
  have hN : IsNormalSet (D₀.carrierᶜ) := isNormalSet_compl hD₀_norm
  refine ⟨hN, ?_⟩
  let N : Set G := D₀.carrierᶜ
  let M : Set G := N * C.carrier
  have hM : IsNormalSet M := isNormalSet_mul_carrier hN C
  have hMc_le : (Mᶜ).ncard ≤ D₀.carrier.ncard := by
    simpa [N, compl_compl] using ncard_compl_mul_carrier_le N C
  have hexcl_N : {D : ConjClasses G | ¬ D.carrier ⊆ N} = {D₀} := by
    ext D
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      intro x hx hmem
      exact (Set.disjoint_left.mp (carrier_disjoint hne) hx) hmem
    · intro hEq hsub
      subst hEq
      obtain ⟨x, hx⟩ := carrier_nonempty D
      exact (hsub hx) hx
  have hexcl_M_le : {D : ConjClasses G | ¬ D.carrier ⊆ M}.ncard ≤ 1 := by
    by_contra hgt
    have hgt' : 1 < {D : ConjClasses G | ¬ D.carrier ⊆ M}.ncard := Nat.lt_of_not_ge hgt
    have hne0 : {D : ConjClasses G | ¬ D.carrier ⊆ M}.ncard ≠ 0 := by omega
    obtain ⟨E₁, hE₁⟩ := Set.nonempty_of_ncard_ne_zero hne0
    have hrem_pos : 0 < ({D : ConjClasses G | ¬ D.carrier ⊆ M} \ {E₁}).ncard := by
      have hadd := Set.ncard_sdiff_singleton_add_one hE₁
      omega
    obtain ⟨E₂, hE₂_mem⟩ := (Set.ncard_pos).mp hrem_pos
    have hE₂ : E₂ ∈ {D : ConjClasses G | ¬ D.carrier ⊆ M} := hE₂_mem.1
    have hE₁₂ : E₁ ≠ E₂ := fun hEq => hE₂_mem.2 (hEq.symm ▸ Set.mem_singleton E₁)
    have hsub₁ : E₁.carrier ⊆ Mᶜ := carrier_subset_compl_of_not_subset hM hE₁
    have hsub₂ : E₂.carrier ⊆ Mᶜ := carrier_subset_compl_of_not_subset hM hE₂
    have hunion_sub : E₁.carrier ∪ E₂.carrier ⊆ Mᶜ := Set.union_subset hsub₁ hsub₂
    have hunion_le : E₁.carrier.ncard + E₂.carrier.ncard ≤ D₀.carrier.ncard := by
      calc
        E₁.carrier.ncard + E₂.carrier.ncard = (E₁.carrier ∪ E₂.carrier).ncard :=
          (Set.ncard_union_eq (carrier_disjoint hE₁₂)).symm
        _ ≤ (Mᶜ).ncard := Set.ncard_le_ncard hunion_sub
        _ ≤ D₀.carrier.ncard := hMc_le
    have hpos₁ : 1 ≤ E₁.carrier.ncard := (Set.ncard_pos).mpr (carrier_nonempty E₁)
    have hpos₂ : 1 ≤ E₂.carrier.ncard := (Set.ncard_pos).mpr (carrier_nonempty E₂)
    by_cases h1 : E₁ = ConjClasses.mk 1
    · have h2 : E₂ ≠ ConjClasses.mk 1 := fun hEq => hE₁₂ (h1.trans hEq.symm)
      have hge := hmin E₂ h2
      omega
    · have hge := hmin E₁ h1
      omega
  have hsumN := containedClassCount_add_excluded_eq_card N
  have hsumM := containedClassCount_add_excluded_eq_card M
  rw [hexcl_N, Set.ncard_singleton] at hsumN
  dsimp only [N, M] at hsumN hsumM hexcl_M_le
  have _ := hD₀
  omega

/-- Punctured-group expansion: in every finite group `G`, the normal subset `G \ {1}` expands under
multiplication by every conjugacy class `C` of `G`. -/
theorem containedClassCount_compl_singleton_one_le {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) :
    IsNormalSet (({1} : Set G)ᶜ) ∧
      containedClassCount (({1} : Set G)ᶜ) ≤
        containedClassCount ((({1} : Set G)ᶜ) * C.carrier) := by
  have : Finite (ConjClasses G) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have hone_norm : IsNormalSet ({1} : Set G) := by
    intro g x hx
    rw [Set.mem_singleton_iff] at hx ⊢
    subst hx
    group
  have hN : IsNormalSet (({1} : Set G)ᶜ) := isNormalSet_compl hone_norm
  refine ⟨hN, ?_⟩
  let N : Set G := ({1} : Set G)ᶜ
  let M : Set G := N * C.carrier
  have hM : IsNormalSet M := isNormalSet_mul_carrier hN C
  have hMc_le : (Mᶜ).ncard ≤ 1 := by
    have hle := ncard_compl_mul_carrier_le N C
    simpa [N, compl_compl] using hle
  have hexcl_N : {D : ConjClasses G | ¬ D.carrier ⊆ N} = {ConjClasses.mk 1} := by
    ext D
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      intro x hx hmem
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hx
      exact hne hx.symm
    · rintro rfl hsub
      exact (hsub (by rw [carrier_mk_one]; exact Set.mem_singleton 1)) (Set.mem_singleton 1)
  have hexcl_M_le : {D : ConjClasses G | ¬ D.carrier ⊆ M}.ncard ≤ 1 := by
    by_contra hgt
    have hgt' : 1 < {D : ConjClasses G | ¬ D.carrier ⊆ M}.ncard := Nat.lt_of_not_ge hgt
    have hne0 : {D : ConjClasses G | ¬ D.carrier ⊆ M}.ncard ≠ 0 := by omega
    obtain ⟨E₁, hE₁⟩ := Set.nonempty_of_ncard_ne_zero hne0
    have hrem_pos : 0 < ({D : ConjClasses G | ¬ D.carrier ⊆ M} \ {E₁}).ncard := by
      have hadd := Set.ncard_sdiff_singleton_add_one hE₁
      omega
    obtain ⟨E₂, hE₂_mem⟩ := (Set.ncard_pos).mp hrem_pos
    have hE₁₂ : E₁ ≠ E₂ := fun hEq => hE₂_mem.2 (hEq.symm ▸ Set.mem_singleton E₁)
    have hunion_sub : E₁.carrier ∪ E₂.carrier ⊆ Mᶜ :=
      Set.union_subset (carrier_subset_compl_of_not_subset hM hE₁)
        (carrier_subset_compl_of_not_subset hM hE₂_mem.1)
    have hunion_le : E₁.carrier.ncard + E₂.carrier.ncard ≤ 1 := by
      calc
        E₁.carrier.ncard + E₂.carrier.ncard = (E₁.carrier ∪ E₂.carrier).ncard :=
          (Set.ncard_union_eq (carrier_disjoint hE₁₂)).symm
        _ ≤ (Mᶜ).ncard := Set.ncard_le_ncard hunion_sub
        _ ≤ 1 := hMc_le
    have hpos₁ : 1 ≤ E₁.carrier.ncard := (Set.ncard_pos).mpr (carrier_nonempty E₁)
    have hpos₂ : 1 ≤ E₂.carrier.ncard := (Set.ncard_pos).mpr (carrier_nonempty E₂)
    omega
  have hsumN := containedClassCount_add_excluded_eq_card N
  have hsumM := containedClassCount_add_excluded_eq_card M
  rw [hexcl_N, Set.ncard_singleton] at hsumN
  dsimp only [N, M] at hsumN hsumM hexcl_M_le
  omega

/-- In any centerless finite group (`Subgroup.center G = ⊥`, including every non-abelian finite
simple group), every non-identity conjugacy class has cardinality at least `2`. -/
theorem two_le_carrier_ncard_of_center_eq_bot {G : Type*} [Group G] [Finite G]
    (hZ : Subgroup.center G = ⊥) {D : ConjClasses G} (hD : D ≠ ConjClasses.mk 1) :
    2 ≤ D.carrier.ncard := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep D
  by_contra hlt
  have hlt' : (ConjClasses.mk x).carrier.ncard < 2 := Nat.lt_of_not_ge hlt
  have hsub : ({x} : Set G) ⊆ (ConjClasses.mk x).carrier :=
    Set.singleton_subset_iff.mpr ConjClasses.mem_carrier_mk
  have hEq : ({x} : Set G) = (ConjClasses.mk x).carrier :=
    Set.eq_of_subset_of_ncard_le hsub (by simpa using Nat.le_of_lt_succ hlt')
  have hcenter : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hmem : g⁻¹ * x * (g⁻¹)⁻¹ ∈ (ConjClasses.mk x).carrier :=
      mem_carrier_conj ConjClasses.mem_carrier_mk g⁻¹
    rw [← hEq, Set.mem_singleton_iff] at hmem
    calc
      g * x = g * (g⁻¹ * x * (g⁻¹)⁻¹) := by rw [hmem]
      _ = x * g := by group
  rw [hZ, Subgroup.mem_bot] at hcenter
  exact hD (by rw [hcenter])

/-- The left-multiplier stabilizer `{g ∈ G | ∀ x, g * x ∈ M ↔ x ∈ M}` of any subset `M ⊆ G` as a
subgroup of `G`. -/
def leftStabilizer {G : Type*} [Group G] (M : Set G) : Subgroup G where
  carrier := {g : G | ∀ x : G, g * x ∈ M ↔ x ∈ M}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by
    rw [mul_assoc, ha (b * x), hb x]
  inv_mem' {a} ha x := by
    rw [← ha (a⁻¹ * x), mul_inv_cancel_left]

/-- For every normal subset `M` of a group `G`, the left-multiplier stabilizer `leftStabilizer M`
is a normal subgroup of `G`. -/
theorem leftStabilizer_normal {G : Type*} [Group G] {M : Set G} (hM : IsNormalSet M) :
    (leftStabilizer M).Normal := by
  refine ⟨fun h hh k x => ?_⟩
  have hconj_iff : ∀ y : G, k⁻¹ * y * k ∈ M ↔ y ∈ M := by
    intro y
    constructor
    · intro hy
      have h1 := hM k (k⁻¹ * y * k) hy
      have h2 : k * (k⁻¹ * y * k) * k⁻¹ = y := by group
      rwa [h2] at h1
    · intro hy
      have h1 := hM k⁻¹ y hy
      simpa using h1
  rw [← hconj_iff ((k * h * k⁻¹) * x)]
  have hrew : k⁻¹ * ((k * h * k⁻¹) * x) * k = h * (k⁻¹ * x * k) := by group
  rw [hrew, hh (k⁻¹ * x * k), hconj_iff x]

/-- Two-class simple-group expansion theorem: for *every* finite simple group `G`, every
non-identity conjugacy class `D ≠ ConjClasses.mk 1`, and every conjugacy class `C` of `G`, the
two-class normal subset `N = {1} ∪ D.carrier` satisfies `containedClassCount N = 2` and
`containedClassCount N ≤ containedClassCount (N * C.carrier)`. -/
theorem two_le_containedClassCount_one_union_mul_of_isSimpleGroup
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {D : ConjClasses G} (hD : D ≠ ConjClasses.mk 1) (C : ConjClasses G) :
    IsNormalSet (({1} : Set G) ∪ D.carrier) ∧
      containedClassCount (({1} : Set G) ∪ D.carrier) = 2 ∧
      containedClassCount (({1} : Set G) ∪ D.carrier) ≤
        containedClassCount ((({1} : Set G) ∪ D.carrier) * C.carrier) := by
  have : Finite (ConjClasses G) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  let N : Set G := ({1} : Set G) ∪ D.carrier
  have hN : IsNormalSet N := by
    intro g x hx
    rcases hx with hx1 | hxD
    · rw [Set.mem_singleton_iff] at hx1
      subst hx1
      left
      simp
    · right
      exact mem_carrier_conj hxD g
  have hsetN : {E : ConjClasses G | E.carrier ⊆ N} = {ConjClasses.mk 1, D} := by
    ext E
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hsub
      obtain ⟨e, heE⟩ := carrier_nonempty E
      rcases hsub heE with he1 | heD
      · rw [Set.mem_singleton_iff] at he1
        subst he1
        rw [ConjClasses.mem_carrier_iff_mk_eq] at heE
        exact Or.inl heE.symm
      · rw [ConjClasses.mem_carrier_iff_mk_eq] at heE heD
        exact Or.inr (heE.symm.trans heD)
    · rintro (rfl | rfl)
      · rw [carrier_mk_one]
        exact Set.subset_union_left
      · exact Set.subset_union_right
  have hcountN : containedClassCount N = 2 := by
    rw [containedClassCount_eq_ncard, hsetN, Set.ncard_pair hD.symm]
  refine ⟨hN, hcountN, ?_⟩
  rw [hcountN]
  have hC_sub : C.carrier ⊆ N * C.carrier := by
    intro c hc
    have h1mem : (1 : G) ∈ N := Or.inl (Set.mem_singleton 1)
    simpa using Set.mul_mem_mul h1mem hc
  have hM_norm : IsNormalSet (N * C.carrier) := isNormalSet_mul_carrier hN C
  have hnot_sub : ¬ N * C.carrier ⊆ C.carrier := by
    intro hcollapse
    obtain ⟨d, hdD⟩ := carrier_nonempty D
    have hd_ne : d ≠ 1 := by
      intro hd1
      subst hd1
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hdD
      exact hD hdD.symm
    let f : G ↪ G := ⟨fun x : G => d * x, mul_right_injective d⟩
    have hf_sub : f '' C.carrier ⊆ C.carrier := by
      rintro _ ⟨c, hc, rfl⟩
      apply hcollapse
      exact Set.mul_mem_mul (Or.inr hdD) hc
    have hf_eq : f '' C.carrier = C.carrier := Set.map_eq_of_subset hf_sub
    have hd_stab : d ∈ leftStabilizer C.carrier := by
      intro x
      constructor
      · intro hdx
        rw [← hf_eq] at hdx
        rcases hdx with ⟨y, hy, hyEq⟩
        have hxy : y = x := mul_left_cancel hyEq
        rwa [← hxy]
      · intro hx
        rw [← hf_eq]
        exact ⟨x, hx, rfl⟩
    have hC_norm : IsNormalSet C.carrier := fun g x hx => mem_carrier_conj hx g
    have hH_norm : (leftStabilizer C.carrier).Normal := leftStabilizer_normal hC_norm
    rcases hH_norm.eq_bot_or_eq_top with hbot | htop
    · rw [hbot, Subgroup.mem_bot] at hd_stab
      exact hd_ne hd_stab
    · obtain ⟨c₀, hc₀⟩ := carrier_nonempty C
      have huniv : C.carrier = Set.univ := by
        ext g
        simp only [Set.mem_univ, iff_true]
        have hg_mem : g * c₀⁻¹ ∈ leftStabilizer C.carrier := by
          rw [htop]
          trivial
        have hgc : (g * c₀⁻¹) * c₀ ∈ C.carrier := (hg_mem c₀).mpr hc₀
        simpa using hgc
      have h1C : (1 : G) ∈ C.carrier := by rw [huniv]; trivial
      have hC_eq : C = ConjClasses.mk 1 := (ConjClasses.mem_carrier_iff_mk_eq.mp h1C).symm
      rw [hC_eq, carrier_mk_one] at huniv
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have hg_in : g ∈ ({1} : Set G) := by rw [huniv]; trivial
      exact hg (Set.mem_singleton_iff.mp hg_in)
  obtain ⟨y, hyM, hy_notC⟩ := Set.not_subset.mp hnot_sub
  let E : ConjClasses G := ConjClasses.mk y
  have hE_sub : E.carrier ⊆ N * C.carrier :=
    (isNormalSet_iff_carrier_subset_of_mem (N * C.carrier)).mp hM_norm E y
      ConjClasses.mem_carrier_mk hyM
  have hEC : C ≠ E := by
    intro hEq
    apply hy_notC
    rw [hEq]
    exact ConjClasses.mem_carrier_mk
  have hpair_sub : ({C, E} : Set (ConjClasses G)) ⊆ {K : ConjClasses G | K.carrier ⊆ N * C.carrier} := by
    intro K hK
    rcases hK with rfl | hKE
    · exact hC_sub
    · rw [Set.mem_singleton_iff] at hKE
      subst hKE
      exact hE_sub
  calc
    2 = ({C, E} : Set (ConjClasses G)).ncard := (Set.ncard_pair hEC).symm
    _ ≤ {K : ConjClasses G | K.carrier ⊆ N * C.carrier}.ncard := Set.ncard_le_ncard hpair_sub
    _ = containedClassCount (N * C.carrier) := rfl

end StructuralAndSimpleGroupRegimes

section CounterexamplesAndOddDihedralFamily

/-- General normal-coset collapse obstruction: if a normal subset `N ⊆ G` contains two distinct
conjugacy classes `D₁ ≠ D₂`, while `N * C.carrier ⊆ C.carrier` for some conjugacy class `C`, then
`G` is *not* conjugacy-expansive (`containedClassCount (N * C.carrier) ≤ 1 < 2 ≤ containedClassCount N`). -/
theorem not_isConjugacyExpansive_of_normal_coset_collapse {G : Type*} [Group G] [Finite G]
    {N : Set G} (hN : IsNormalSet N) {D₁ D₂ C : ConjClasses G}
    (h12 : D₁ ≠ D₂) (hD₁ : D₁.carrier ⊆ N) (hD₂ : D₂.carrier ⊆ N)
    (hcollapse : N * C.carrier ⊆ C.carrier) :
    ¬ IsConjugacyExpansive G := by
  have : Finite (ConjClasses G) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  intro hexp
  have hle : containedClassCount N ≤ containedClassCount (N * C.carrier) :=
    hexp N hN C
  have h2le : 2 ≤ containedClassCount N := by
    have hpair : ({D₁, D₂} : Set (ConjClasses G)) ⊆ {D : ConjClasses G | D.carrier ⊆ N} := by
      intro D hD
      rcases hD with rfl | hEq
      · exact hD₁
      · rw [Set.mem_singleton_iff] at hEq
        subst hEq
        exact hD₂
    calc
      2 = ({D₁, D₂} : Set (ConjClasses G)).ncard := (Set.ncard_pair h12).symm
      _ ≤ {D : ConjClasses G | D.carrier ⊆ N}.ncard := Set.ncard_le_ncard hpair
      _ = containedClassCount N := rfl
  have hle1 : containedClassCount (N * C.carrier) ≤ 1 := by
    have hsub : {D : ConjClasses G | D.carrier ⊆ N * C.carrier} ⊆ ({C} : Set (ConjClasses G)) := by
      intro D hD
      rw [Set.mem_singleton_iff]
      obtain ⟨x, hxD⟩ := carrier_nonempty D
      have hxC : x ∈ C.carrier := hcollapse (hD hxD)
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hxD hxC
      exact hxD.symm.trans hxC
    calc
      containedClassCount (N * C.carrier)
        = {D : ConjClasses G | D.carrier ⊆ N * C.carrier}.ncard := rfl
      _ ≤ ({C} : Set (ConjClasses G)).ncard := Set.ncard_le_ncard hsub
      _ = 1 := Set.ncard_singleton C
  omega

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S₃`, order `6`) is *not* conjugacy-expansive: the
even subgroup `A₃` contains `2` conjugacy classes while `A₃ · transpositions = transpositions`
contains only `1`. -/
theorem not_isConjugacyExpansive_perm_fin3 :
    ¬ IsConjugacyExpansive (Equiv.Perm (Fin 3)) := by
  let N : Set (Equiv.Perm (Fin 3)) := {σ | Equiv.Perm.sign σ = 1}
  have hN : IsNormalSet N := by
    intro g σ hσ
    change Equiv.Perm.sign (g * σ * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hσ]
    group
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let D₁ : ConjClasses (Equiv.Perm (Fin 3)) := ConjClasses.mk 1
  let D₂ : ConjClasses (Equiv.Perm (Fin 3)) := ConjClasses.mk c3
  let C : ConjClasses (Equiv.Perm (Fin 3)) := ConjClasses.mk (Equiv.swap 0 1)
  have hc3_ne : c3 ≠ 1 := by decide
  have h12 : D₁ ≠ D₂ := by
    intro hEq
    have hmem : c3 ∈ D₁.carrier := by
      rw [hEq]
      exact ConjClasses.mem_carrier_mk
    dsimp only [D₁] at hmem
    rw [carrier_mk_one, Set.mem_singleton_iff] at hmem
    exact hc3_ne hmem
  have hD₁ : D₁.carrier ⊆ N := by
    dsimp only [D₁]
    rw [carrier_mk_one, Set.singleton_subset_iff]
    exact map_one Equiv.Perm.sign
  have hc3_N : c3 ∈ N := by
    change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1
    decide
  have hD₂ : D₂.carrier ⊆ N :=
    (isNormalSet_iff_carrier_subset_of_mem N).mp hN D₂ c3 ConjClasses.mem_carrier_mk hc3_N
  have hodd_in_C : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = -1 → τ ∈ C.carrier := by
    intro τ hτ
    dsimp only [C]
    rw [mem_carrier_mk_iff]
    revert hτ
    fin_cases τ <;> decide
  have hC_sign : ∀ τ : Equiv.Perm (Fin 3), τ ∈ C.carrier → Equiv.Perm.sign τ = -1 := by
    intro τ hτ
    dsimp only [C] at hτ
    rw [mem_carrier_mk_iff] at hτ
    rcases hτ with ⟨g, rfl⟩
    rw [map_mul, map_mul, map_inv]
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    rw [hs, mul_comm (Equiv.Perm.sign g) (-1), mul_assoc, mul_inv_cancel, mul_one]
  have hcollapse : N * C.carrier ⊆ C.carrier := by
    rintro _ ⟨σ, hσ, τ, hτ, rfl⟩
    apply hodd_in_C
    dsimp only
    rw [map_mul, hσ, hC_sign τ hτ, one_mul]
  exact not_isConjugacyExpansive_of_normal_coset_collapse hN h12 hD₁ hD₂ hcollapse

/-- Infinite odd-dihedral counterexample family: for every `k ≥ 1` (every odd integer
`2 * k + 1 ≥ 3`), the dihedral group `DihedralGroup (2 * k + 1)` of order `2 * (2 * k + 1)` is
*not* conjugacy-expansive. Specifically, the normal rotation subgroup `Set.range DihedralGroup.r`
contains at least `2` distinct conjugacy classes, while all `2 * k + 1` reflections form a single
conjugacy class `C` absorbing `N * C.carrier ⊆ C.carrier`. This proves that the `IsSimpleGroup`
hypothesis in Kourovka Problem 19.12 cannot be omitted. -/
theorem not_isConjugacyExpansive_dihedral_odd (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsConjugacyExpansive (DihedralGroup (2 * k + 1)) := by
  let m : ℕ := 2 * k + 1
  have : NeZero m := ⟨by omega⟩
  let N : Set (DihedralGroup m) := Set.range DihedralGroup.r
  have hN : IsNormalSet N := by
    rintro (a | a) _ ⟨i, rfl⟩
    · exact ⟨i, by simp⟩
    · exact ⟨-i, by simp⟩
  let D₁ : ConjClasses (DihedralGroup m) := ConjClasses.mk (DihedralGroup.r 0)
  let D₂ : ConjClasses (DihedralGroup m) := ConjClasses.mk (DihedralGroup.r 1)
  let C : ConjClasses (DihedralGroup m) := ConjClasses.mk (DihedralGroup.sr 0)
  have h1_ne_0 : (1 : ZMod m) ≠ 0 := by
    intro h0
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h0)
    have hle : m ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h12 : D₁ ≠ D₂ := by
    intro hEq
    have hmem : DihedralGroup.r (1 : ZMod m) ∈ D₁.carrier := by
      rw [hEq]
      exact ConjClasses.mem_carrier_mk
    have hD₁_one : D₁ = ConjClasses.mk (1 : DihedralGroup m) := by simp [D₁]
    rw [hD₁_one, carrier_mk_one, Set.mem_singleton_iff, ← DihedralGroup.r_zero] at hmem
    injection hmem with h10
    exact h1_ne_0 h10
  have hD₁ : D₁.carrier ⊆ N :=
    (isNormalSet_iff_carrier_subset_of_mem N).mp hN D₁ (DihedralGroup.r 0)
      ConjClasses.mem_carrier_mk ⟨0, rfl⟩
  have hD₂ : D₂.carrier ⊆ N :=
    (isNormalSet_iff_carrier_subset_of_mem N).mp hN D₂ (DihedralGroup.r 1)
      ConjClasses.mem_carrier_mk ⟨1, rfl⟩
  have htwo_inv : (2 : ZMod m) * ((k : ZMod m) + 1) = 1 := by
    have hcast : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
    have hm_eq : ((m : ℕ) : ZMod m) = 2 * (k : ZMod m) + 1 := by
      dsimp [m]
      push_cast
      ring
    calc
      (2 : ZMod m) * ((k : ZMod m) + 1) = (2 * (k : ZMod m) + 1) + 1 := by ring
      _ = ((m : ℕ) : ZMod m) + 1 := by rw [← hm_eq]
      _ = 1 := by rw [hcast, zero_add]
  have hsr_in_C : ∀ j : ZMod m, DihedralGroup.sr j ∈ C.carrier := by
    intro j
    dsimp only [C]
    rw [mem_carrier_mk_iff]
    let a : ZMod m := -(((k : ZMod m) + 1) * j)
    refine ⟨DihedralGroup.r a, ?_⟩
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
    congr 1
    calc
      0 - a + -a = -2 * a := by ring
      _ = ((2 : ZMod m) * ((k : ZMod m) + 1)) * j := by
        dsimp [a]
        ring
      _ = j := by rw [htwo_inv, one_mul]
  have hC_sub_sr : C.carrier ⊆ Set.range DihedralGroup.sr := by
    intro x hx
    dsimp only [C] at hx
    rw [mem_carrier_mk_iff] at hx
    rcases hx with ⟨(a | a), rfl⟩
    · exact ⟨0 - a + -a, by simp⟩
    · exact ⟨a - 0 + a, by simp⟩
  have hcollapse : N * C.carrier ⊆ C.carrier := by
    rintro _ ⟨_, ⟨i, rfl⟩, c, hc, rfl⟩
    rcases hC_sub_sr hc with ⟨j, rfl⟩
    dsimp only
    rw [DihedralGroup.r_mul_sr]
    exact hsr_in_C (j - i)
  exact not_isConjugacyExpansive_of_normal_coset_collapse hN h12 hD₁ hD₂ hcollapse

end CounterexamplesAndOddDihedralFamily

end Kourovka.«19.12».Track12
