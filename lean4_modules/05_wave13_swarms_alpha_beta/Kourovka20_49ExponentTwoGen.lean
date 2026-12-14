/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.IntervalCases

/-!
# Kourovka Notebook Problem 20.49 (A. Lucchini) — 2-Generated Same-Exponent Subgroups

**Problem Statement (`Kourovka 20.49`, A. Lucchini):**
Is it true that any finite group `G` contains a `2`-generated subgroup with the same exponent?
(`∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G`.)

## Epistemic Status (`MATH-INV-01`: Tier 2 Certified Structural Closures & Finite Families)
Lucchini's general conjecture for arbitrary non-solvable finite groups remains **strictly open**
(Detomi–Lucchini 2013 proved 3-generation for all finite groups, and the solvable case is known).
In this standalone module (zero `sorry`, zero `native_decide`, zero custom axioms), we establish:

1. **1-Generated Exact Characterization & Isomorphism Invariance:**
   `Monoid.exponent (Subgroup.zpowers a) = orderOf a` for every `a : G`; hence
   `HasOneGenSameExponent G ↔ ∃ a : G, orderOf a = Monoid.exponent G`, and
   `HasOneGenSameExponent G → HasTwoGenSameExponent G`.
2. **All Finite Abelian Groups (1-Generated Closure):**
   Every finite `CommGroup` admits a single element achieving `Monoid.exponent G`.
3. **All Finite `p`-Groups (1-Generated Closure):**
   Every finite `p`-group (`IsPGroup p G`, `p.Prime`) admits a single element achieving
   `Monoid.exponent G`.
4. **Arbitrary Finite Direct Products (1-Gen) & All Finite Nilpotent Groups (1-Generated Closure):**
   `HasOneGenSameExponent` is closed under arbitrary finite direct products `∀ i, M i` without
   coprimality hypotheses; combined with the Sylow direct-product decomposition of finite nilpotent
   groups (`Group.isNilpotent_of_finite_tfae`), **every finite nilpotent group** is 1-generated
   (hence 2-generated) for exponent.
5. **All Finite Dihedral Groups `DihedralGroup n` & Exact 1- vs 2-Generation Dichotomy:**
   Every finite dihedral group `DihedralGroup n` (`[NeZero n]`) satisfies `HasTwoGenSameExponent`,
   while `HasOneGenSameExponent (DihedralGroup n) ↔ Even n ∨ n = 1`. In particular,
   `¬ HasOneGenSameExponent (DihedralGroup 3)`, proving 2-generation is strictly weaker than
   1-generation.
6. **Coprime-Exponent Direct Product Reduction (2-Gen) & Non-Nilpotent / Non-Solvable Witnesses:**
   `HasTwoGenSameExponent` is closed under direct products `G₁ × G₂` of finite groups with coprime
   exponents, and holds explicitly for `S₃`, `S₄`, `S₅` (`Equiv.Perm (Fin 5)`, exponent 60), and
   the simple non-solvable group `A₅` (`alternatingGroup (Fin 5)`, exponent 30).
-/

set_option linter.style.longLine false

namespace Wave13.Kourovka20_49ExponentTwoGen

open Subgroup

/-- A group `G` has a 1-generated (cyclic) subgroup with the same exponent as `G`. -/
def HasOneGenSameExponent (G : Type*) [Group G] : Prop :=
  ∃ a : G, Monoid.exponent (Subgroup.zpowers a) = Monoid.exponent G

/-- Verbatim predicate from `FormalConjectures/Kourovka/20_49.lean`:
`G` contains a 2-generated subgroup with the same exponent as `G`. -/
def HasTwoGenSameExponent (G : Type*) [Group G] : Prop :=
  ∃ a b : G, Monoid.exponent (Subgroup.closure ({a, b} : Set G)) = Monoid.exponent G

/-! ### Section 1: Exact Order-Exponent Bridge & Isomorphism Transport -/

/-- The exponent of the cyclic subgroup `Subgroup.zpowers a` equals `orderOf a`. -/
theorem exponent_zpowers_eq_orderOf {G : Type*} [Group G] (a : G) :
    Monoid.exponent (Subgroup.zpowers a) = orderOf a := by
  let gen : Subgroup.zpowers a := ⟨a, Subgroup.mem_zpowers a⟩
  have hgen_ord : orderOf gen = orderOf a := Subgroup.orderOf_mk a (Subgroup.mem_zpowers a)
  rcases Nat.eq_zero_or_pos (orderOf a) with h0 | _hpos
  · exact (Monoid.exponent_eq_zero_of_order_zero (hgen_ord.trans h0)).trans h0.symm
  · apply Nat.dvd_antisymm
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one ?_
      rintro ⟨x, k, rfl⟩
      apply Subtype.ext
      change (a ^ k) ^ orderOf a = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        one_zpow]
    · rw [← hgen_ord]
      exact Monoid.order_dvd_exponent gen

/-- `HasOneGenSameExponent G` holds iff `G` possesses an element of order `Monoid.exponent G`. -/
theorem hasOneGenSameExponent_iff_exists_orderOf {G : Type*} [Group G] :
    HasOneGenSameExponent G ↔ ∃ a : G, orderOf a = Monoid.exponent G := by
  unfold HasOneGenSameExponent
  exact exists_congr fun a ↦ by rw [exponent_zpowers_eq_orderOf]

/-- Every group with a 1-generated same-exponent subgroup has a 2-generated one (`{a, a}`). -/
theorem HasOneGenSameExponent.to_twoGen {G : Type*} [Group G] (h : HasOneGenSameExponent G) :
    HasTwoGenSameExponent G := by
  rcases h with ⟨a, ha⟩
  refine ⟨a, a, ?_⟩
  rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure]
  exact ha

/-- `HasOneGenSameExponent` is invariant under group isomorphism. -/
theorem HasOneGenSameExponent.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : HasOneGenSameExponent G) : HasOneGenSameExponent H := by
  rw [hasOneGenSameExponent_iff_exists_orderOf] at hG ⊢
  rcases hG with ⟨a, ha⟩
  refine ⟨e a, ?_⟩
  rw [MulEquiv.orderOf_eq e a, ha, Monoid.exponent_eq_of_mulEquiv e]

/-- `HasTwoGenSameExponent` is invariant under group isomorphism. -/
theorem HasTwoGenSameExponent.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : HasTwoGenSameExponent G) : HasTwoGenSameExponent H := by
  rcases hG with ⟨a, b, hab⟩
  refine ⟨e a, e b, ?_⟩
  have hmap : (Subgroup.closure ({a, b} : Set G)).map e.toMonoidHom =
      Subgroup.closure ({e a, e b} : Set H) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    rfl
  have heq : Subgroup.closure ({a, b} : Set G) ≃* Subgroup.closure ({e a, e b} : Set H) :=
    (e.subgroupMap (Subgroup.closure ({a, b} : Set G))).trans (MulEquiv.subgroupCongr hmap)
  rw [← Monoid.exponent_eq_of_mulEquiv heq, hab, Monoid.exponent_eq_of_mulEquiv e]

/-! ### Section 2: Finite Abelian Groups & Finite `p`-Groups -/

/-- Tier 2 Closure: Every finite abelian group is 1-generated for exponent. -/
theorem commGroup_hasOneGenSameExponent (G : Type*) [CommGroup G] [Finite G] :
    HasOneGenSameExponent G := by
  rw [hasOneGenSameExponent_iff_exists_orderOf]
  exact Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite

/-- Tier 2 Closure: Kourovka 20.49 holds unconditionally for all finite abelian groups. -/
theorem commGroup_hasTwoGenSameExponent (G : Type*) [CommGroup G] [Finite G] :
    HasTwoGenSameExponent G :=
  (commGroup_hasOneGenSameExponent G).to_twoGen

/-- Tier 2 Closure: Every finite `p`-group (`p` prime) has an element whose order equals
`Monoid.exponent G`. -/
theorem pGroup_hasOneGenSameExponent {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) : HasOneGenSameExponent G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [hasOneGenSameExponent_iff_exists_orderOf]
  obtain ⟨n, hn⟩ := isPGroup_iff_exponent_eq_pow.mp hG
  obtain ⟨g, hg⟩ := hp.exists_orderOf_eq_pow_factorization_exponent G
  refine ⟨g, ?_⟩
  rw [hg, hn, hp.factorization_pow, Finsupp.single_eq_same]

/-- Tier 2 Closure: Kourovka 20.49 holds unconditionally for all finite `p`-groups. -/
theorem pGroup_hasTwoGenSameExponent {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) : HasTwoGenSameExponent G :=
  (pGroup_hasOneGenSameExponent hp G hG).to_twoGen

/-! ### Section 3: Finite Direct Products & All Finite Nilpotent Groups -/

/-- The order of a tuple in a finite product of finite groups equals the `lcm` of coordinate orders. -/
theorem orderOf_pi_eq_lcm {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Group (M i)]
    [∀ i, Finite (M i)] (x : ∀ i, M i) :
    orderOf x = Finset.univ.lcm (fun i ↦ orderOf (x i)) := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    ext i
    rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · refine Finset.lcm_dvd fun i _ ↦ ?_
    rw [orderOf_dvd_iff_pow_eq_one]
    exact congr_fun (pow_orderOf_eq_one x) i

/-- `HasOneGenSameExponent` is closed under arbitrary finite indexed direct products. -/
theorem pi_hasOneGenSameExponent {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Group (M i)]
    [∀ i, Finite (M i)] (hM : ∀ i, HasOneGenSameExponent (M i)) :
    HasOneGenSameExponent (∀ i, M i) := by
  rw [hasOneGenSameExponent_iff_exists_orderOf]
  choose x hx using fun i ↦ hasOneGenSameExponent_iff_exists_orderOf.mp (hM i)
  refine ⟨x, ?_⟩
  rw [orderOf_pi_eq_lcm x, Monoid.exponent_pi]
  refine Finset.lcm_congr rfl fun i _ ↦ hx i

/-- Tier 2 Closure: Every finite nilpotent group has a single element whose order equals
`Monoid.exponent G` (via Sylow direct-product decomposition). -/
theorem nilpotent_hasOneGenSameExponent (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    HasOneGenSameExponent G := by
  have hTFAE := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 rfl rfl
  obtain ⟨e⟩ := hTFAE.mp ‹Group.IsNilpotent G›
  have : Fintype G := Fintype.ofFinite G
  have hProd : HasOneGenSameExponent
      (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (↑P : Subgroup G)) := by
    refine pi_hasOneGenSameExponent fun p ↦ ?_
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    exact pi_hasOneGenSameExponent fun P ↦ pGroup_hasOneGenSameExponent hp _ P.isPGroup'
  exact hProd.of_mulEquiv e

/-- Tier 2 Closure: Kourovka 20.49 holds unconditionally for all finite nilpotent groups. -/
theorem nilpotent_hasTwoGenSameExponent (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    HasTwoGenSameExponent G :=
  (nilpotent_hasOneGenSameExponent G).to_twoGen

/-! ### Section 4: Finite Dihedral Groups & Exact 1-Gen vs 2-Gen Dichotomy -/

/-- `DihedralGroup n` (`[NeZero n]`) is generated as a subgroup by `r 1` and `sr 0`. -/
theorem dihedral_closure_r_one_sr_zero (n : ℕ) [NeZero n] :
    Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup n)) = ⊤ := by
  rw [eq_top_iff]
  rintro (i | i) _
  · have hr : DihedralGroup.r 1 ∈
        Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup n)) :=
      Subgroup.subset_closure (by simp)
    have hpow : (DihedralGroup.r 1 : DihedralGroup n) ^ i.val = DihedralGroup.r i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [← hpow]
    exact Subgroup.pow_mem _ hr i.val
  · have hr : DihedralGroup.r 1 ∈
        Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup n)) :=
      Subgroup.subset_closure (by simp)
    have hsr : DihedralGroup.sr 0 ∈
        Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup n)) :=
      Subgroup.subset_closure (by simp)
    have hmul : DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup n) ^ i.val =
        DihedralGroup.sr i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]
    rw [← hmul]
    exact Subgroup.mul_mem _ hsr (Subgroup.pow_mem _ hr i.val)

/-- Tier 2 Closure: Kourovka 20.49 holds unconditionally for all finite dihedral groups. -/
theorem dihedral_hasTwoGenSameExponent (n : ℕ) [NeZero n] :
    HasTwoGenSameExponent (DihedralGroup n) := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
  rw [dihedral_closure_r_one_sr_zero, Subgroup.exponent_top]

/-- Exact 1-generation classification for finite dihedral groups:
`DihedralGroup n` (`n > 0`) has an element achieving `Monoid.exponent (DihedralGroup n)`
if and only if `Even n ∨ n = 1`. -/
theorem dihedral_hasOneGenSameExponent_iff (n : ℕ) [NeZero n] :
    HasOneGenSameExponent (DihedralGroup n) ↔ Even n ∨ n = 1 := by
  rw [hasOneGenSameExponent_iff_exists_orderOf, DihedralGroup.exponent]
  constructor
  · rintro ⟨x, hx⟩
    by_cases h2 : 2 ∣ n
    · exact Or.inl (even_iff_two_dvd.mpr h2)
    · right
      have hcop : Nat.Coprime n 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
      have hlcm : lcm n 2 = 2 * n := by
        rw [lcm_eq_nat_lcm, hcop.lcm_eq_mul, mul_comm]
      rw [hlcm] at hx
      rcases x with i | i
      · have hdvd : orderOf (DihedralGroup.r i) ∣ n := by
          rw [DihedralGroup.orderOf_r]
          exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n i.val)
        rw [hx] at hdvd
        have hle : 2 * n ≤ n := Nat.le_of_dvd (NeZero.pos n) hdvd
        have hn0 : 0 < n := NeZero.pos n
        omega
      · rw [DihedralGroup.orderOf_sr] at hx
        omega
  · rintro (heven | rfl)
    · refine ⟨DihedralGroup.r 1, ?_⟩
      rw [DihedralGroup.orderOf_r_one, lcm_eq_nat_lcm]
      exact (Nat.lcm_eq_left (even_iff_two_dvd.mp heven)).symm
    · refine ⟨DihedralGroup.sr 0, ?_⟩
      rw [DihedralGroup.orderOf_sr, lcm_eq_nat_lcm]
      decide

/-- `DihedralGroup 3` (`D₆ ≅ S₃`, exponent 6) is NOT 1-generated for exponent, demonstrating that
2-generation in Kourovka 20.49 cannot be strengthened to 1-generation beyond nilpotent groups. -/
theorem dihedral_three_not_hasOneGenSameExponent :
    ¬ HasOneGenSameExponent (DihedralGroup 3) := by
  rw [dihedral_hasOneGenSameExponent_iff]
  rintro (⟨k, hk⟩ | h1) <;> omega

/-! ### Section 5: Coprime-Exponent Direct Product Reduction for 2-Generation -/

/-- Auxiliary Bézout power recovery: if `Nat.Coprime e₁ e₂` and `g ^ e₁ = 1`, then `g` is an
integer power of `g ^ e₂`. -/
private lemma eq_zpow_of_pow_eq_one_of_coprime {G : Type*} [Group G] {e₁ e₂ : ℕ}
    (hcop : Nat.Coprime e₁ e₂) {g : G} (hg : g ^ e₁ = 1) :
    (g ^ e₂) ^ Nat.gcdB e₁ e₂ = g := by
  have hbez : ((Nat.gcd e₁ e₂ : ℕ) : ℤ) = (e₁ : ℤ) * Nat.gcdA e₁ e₂ + (e₂ : ℤ) * Nat.gcdB e₁ e₂ :=
    Nat.gcd_eq_gcd_ab e₁ e₂
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  calc
    (g ^ e₂) ^ Nat.gcdB e₁ e₂
      = (g ^ (e₁ : ℤ)) ^ Nat.gcdA e₁ e₂ * (g ^ (e₂ : ℤ)) ^ Nat.gcdB e₁ e₂ := by
          rw [zpow_natCast, zpow_natCast, hg, one_zpow, one_mul]
    _ = g ^ ((e₁ : ℤ) * Nat.gcdA e₁ e₂ + (e₂ : ℤ) * Nat.gcdB e₁ e₂) := by
          rw [← zpow_mul, ← zpow_mul, ← zpow_add]
    _ = g := by rw [← hbez, zpow_one]

/-- Tier 2 Structural Reduction: `HasTwoGenSameExponent` is closed under binary direct products
of groups with coprime exponents (`Nat.Coprime (Monoid.exponent G₁) (Monoid.exponent G₂)`). -/
theorem prod_hasTwoGenSameExponent_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : HasTwoGenSameExponent G₁) (h₂ : HasTwoGenSameExponent G₂)
    (hcop : Nat.Coprime (Monoid.exponent G₁) (Monoid.exponent G₂)) :
    HasTwoGenSameExponent (G₁ × G₂) := by
  rcases h₁ with ⟨a₁, b₁, hab₁⟩
  rcases h₂ with ⟨a₂, b₂, hab₂⟩
  let e₁ := Monoid.exponent G₁
  let e₂ := Monoid.exponent G₂
  let H := Subgroup.closure ({(a₁, a₂), (b₁, b₂)} : Set (G₁ × G₂))
  refine ⟨(a₁, a₂), (b₁, b₂), ?_⟩
  change Monoid.exponent H = Monoid.exponent (G₁ × G₂)
  rw [Monoid.exponent_prod]
  apply Nat.dvd_antisymm
  · rw [← Subgroup.exponent_toSubmonoid, ← Monoid.exponent_prod]
    exact Monoid.exponent_submonoid_dvd H.toSubmonoid
  · refine lcm_dvd ?_ ?_
    · have ha₁_mem : (a₁, (1 : G₂)) ∈ H := by
        have hmem : ((a₁, a₂) ^ e₂) ^ Nat.gcdB e₁ e₂ ∈ H :=
          Subgroup.zpow_mem H (Subgroup.pow_mem H (Subgroup.subset_closure (by simp)) e₂) _
        have hfst : (a₁ ^ e₂) ^ Nat.gcdB e₁ e₂ = a₁ :=
          eq_zpow_of_pow_eq_one_of_coprime hcop (Monoid.pow_exponent_eq_one a₁)
        have hsnd : (a₂ ^ e₂) ^ Nat.gcdB e₁ e₂ = (1 : G₂) := by
          rw [Monoid.pow_exponent_eq_one a₂, one_zpow]
        simpa [Prod.pow_def, hfst, hsnd] using hmem
      have hb₁_mem : (b₁, (1 : G₂)) ∈ H := by
        have hmem : ((b₁, b₂) ^ e₂) ^ Nat.gcdB e₁ e₂ ∈ H :=
          Subgroup.zpow_mem H (Subgroup.pow_mem H (Subgroup.subset_closure (by simp)) e₂) _
        have hfst : (b₁ ^ e₂) ^ Nat.gcdB e₁ e₂ = b₁ :=
          eq_zpow_of_pow_eq_one_of_coprime hcop (Monoid.pow_exponent_eq_one b₁)
        have hsnd : (b₂ ^ e₂) ^ Nat.gcdB e₁ e₂ = (1 : G₂) := by
          rw [Monoid.pow_exponent_eq_one b₂, one_zpow]
        simpa [Prod.pow_def, hfst, hsnd] using hmem
      have hle₁ : Subgroup.closure ({a₁, b₁} : Set G₁) ≤ H.comap (MonoidHom.inl G₁ G₂) := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact ha₁_mem
        · exact hb₁_mem
      let f₁ : Subgroup.closure ({a₁, b₁} : Set G₁) →* H :=
        ⟨⟨fun x ↦ ⟨(x.1, 1), hle₁ x.2⟩, rfl⟩, fun _ _ ↦ Subtype.ext (by simp)⟩
      have hinj₁ : Function.Injective f₁ := by
        intro x y hxy
        exact Subtype.ext (Prod.mk.inj (Subtype.ext_iff.mp hxy)).1
      rw [← hab₁]
      exact Monoid.exponent_dvd_of_monoidHom f₁ hinj₁
    · have ha₂_mem : ((1 : G₁), a₂) ∈ H := by
        have hmem : ((a₁, a₂) ^ e₁) ^ Nat.gcdB e₂ e₁ ∈ H :=
          Subgroup.zpow_mem H (Subgroup.pow_mem H (Subgroup.subset_closure (by simp)) e₁) _
        have hfst : (a₁ ^ e₁) ^ Nat.gcdB e₂ e₁ = (1 : G₁) := by
          rw [Monoid.pow_exponent_eq_one a₁, one_zpow]
        have hsnd : (a₂ ^ e₁) ^ Nat.gcdB e₂ e₁ = a₂ :=
          eq_zpow_of_pow_eq_one_of_coprime hcop.symm (Monoid.pow_exponent_eq_one a₂)
        simpa [Prod.pow_def, hfst, hsnd] using hmem
      have hb₂_mem : ((1 : G₁), b₂) ∈ H := by
        have hmem : ((b₁, b₂) ^ e₁) ^ Nat.gcdB e₂ e₁ ∈ H :=
          Subgroup.zpow_mem H (Subgroup.pow_mem H (Subgroup.subset_closure (by simp)) e₁) _
        have hfst : (b₁ ^ e₁) ^ Nat.gcdB e₂ e₁ = (1 : G₁) := by
          rw [Monoid.pow_exponent_eq_one b₁, one_zpow]
        have hsnd : (b₂ ^ e₁) ^ Nat.gcdB e₂ e₁ = b₂ :=
          eq_zpow_of_pow_eq_one_of_coprime hcop.symm (Monoid.pow_exponent_eq_one b₂)
        simpa [Prod.pow_def, hfst, hsnd] using hmem
      have hle₂ : Subgroup.closure ({a₂, b₂} : Set G₂) ≤ H.comap (MonoidHom.inr G₁ G₂) := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact ha₂_mem
        · exact hb₂_mem
      let f₂ : Subgroup.closure ({a₂, b₂} : Set G₂) →* H :=
        ⟨⟨fun x ↦ ⟨(1, x.1), hle₂ x.2⟩, rfl⟩, fun _ _ ↦ Subtype.ext (by simp)⟩
      have hinj₂ : Function.Injective f₂ := by
        intro x y hxy
        exact Subtype.ext (Prod.mk.inj (Subtype.ext_iff.mp hxy)).2
      rw [← hab₂]
      exact Monoid.exponent_dvd_of_monoidHom f₂ hinj₂

/-! ### Section 6: Symmetric & Alternating Groups (`S₃`, `S₄`, `S₅`, and Non-Solvable `A₅`) -/

private lemma orderOf_eq_four {M : Type*} [Monoid M] {x : M} (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) :
    orderOf x = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h4 fun p hp hd ↦ ?_
  have hp2 : 2 ≤ p := hp.two_le
  have hple : p ≤ 4 := Nat.le_of_dvd (by decide) hd
  interval_cases p
  · exact h2
  · omega
  · exact absurd hp (by decide)

private lemma orderOf_eq_five {M : Type*} [Monoid M] {x : M} (h5 : x ^ 5 = 1) (h1 : x ≠ 1) :
    orderOf x = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime h5 h1

/-- Exact exponent of `Equiv.Perm (Fin 3)` (`S₃`) is `6`. -/
theorem exponent_perm_fin3 : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd]
    intro σ
    rw [← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
    intro c hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have h3 : c ≤ 3 :=
      (Multiset.le_sum_of_mem hc).trans ((Equiv.Perm.sum_cycleType_le σ).trans (by simp))
    interval_cases c <;> decide
  · have h3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
      have hord : orderOf (finRotate 3) = 3 := orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (finRotate 3)
    have h2 : 2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
      have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
        orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (Equiv.swap (0 : Fin 3) 1)
    have hlcm : Nat.lcm 3 2 = 6 := by decide
    exact hlcm ▸ Nat.lcm_dvd h3 h2

/-- Tier 2 Witness: `Equiv.Perm (Fin 3)` (`S₃`) satisfies Kourovka 20.49 via `(0 1 2)` and `(0 1)`. -/
theorem perm_fin3_hasTwoGenSameExponent : HasTwoGenSameExponent (Equiv.Perm (Fin 3)) := by
  let a : Equiv.Perm (Fin 3) := finRotate 3
  let b : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let H := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3)))
  refine ⟨a, b, ?_⟩
  change Monoid.exponent H = Monoid.exponent (Equiv.Perm (Fin 3))
  rw [exponent_perm_fin3]
  apply Nat.dvd_antisymm
  · rw [← Subgroup.exponent_toSubmonoid, ← exponent_perm_fin3]
    exact Monoid.exponent_submonoid_dvd H.toSubmonoid
  · have ha : a ∈ H := Subgroup.subset_closure (by simp)
    have hb : b ∈ H := Subgroup.subset_closure (by simp)
    have h3 : 3 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨a, ha⟩ : H) = 3 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨a, ha⟩ : H)
    have h2 : 2 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨b, hb⟩ : H) = 2 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨b, hb⟩ : H)
    have hlcm : Nat.lcm 3 2 = 6 := by decide
    exact hlcm ▸ Nat.lcm_dvd h3 h2

/-- Exact exponent of `Equiv.Perm (Fin 4)` (`S₄`) is `12`. -/
theorem exponent_perm_fin4 : Monoid.exponent (Equiv.Perm (Fin 4)) = 12 := by
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd]
    intro σ
    rw [← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
    intro c hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have h4 : c ≤ 4 :=
      (Multiset.le_sum_of_mem hc).trans ((Equiv.Perm.sum_cycleType_le σ).trans (by simp))
    interval_cases c <;> decide
  · have h4 : 4 ∣ Monoid.exponent (Equiv.Perm (Fin 4)) := by
      let c4 : Equiv.Perm (Fin 4) := finRotate 4
      have hc4 : orderOf c4 = 4 := orderOf_eq_four (by decide) (by decide)
      simpa [hc4] using Monoid.order_dvd_exponent c4
    have h3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 4)) := by
      let c3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hc3 : orderOf c3 = 3 := orderOf_eq_prime (by decide) (by decide)
      simpa [hc3] using Monoid.order_dvd_exponent c3
    have hlcm : Nat.lcm 4 3 = 12 := by decide
    exact hlcm ▸ Nat.lcm_dvd h4 h3

/-- Tier 2 Witness: `Equiv.Perm (Fin 4)` (`S₄`, exponent 12) satisfies Kourovka 20.49 via
the 4-cycle `finRotate 4` (order 4) and the 3-cycle `(0 1 2)` (order 3). -/
theorem perm_fin4_hasTwoGenSameExponent : HasTwoGenSameExponent (Equiv.Perm (Fin 4)) := by
  let a : Equiv.Perm (Fin 4) := finRotate 4
  let b : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let H := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 4)))
  refine ⟨a, b, ?_⟩
  change Monoid.exponent H = Monoid.exponent (Equiv.Perm (Fin 4))
  rw [exponent_perm_fin4]
  apply Nat.dvd_antisymm
  · rw [← Subgroup.exponent_toSubmonoid, ← exponent_perm_fin4]
    exact Monoid.exponent_submonoid_dvd H.toSubmonoid
  · have ha : a ∈ H := Subgroup.subset_closure (by simp)
    have hb : b ∈ H := Subgroup.subset_closure (by simp)
    have h4 : 4 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨a, ha⟩ : H) = 4 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_four (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨a, ha⟩ : H)
    have h3 : 3 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨b, hb⟩ : H) = 3 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨b, hb⟩ : H)
    have hlcm : Nat.lcm 4 3 = 12 := by decide
    exact hlcm ▸ Nat.lcm_dvd h4 h3

/-- Exact exponent of the non-solvable symmetric group `Equiv.Perm (Fin 5)` (`S₅`) is `60`. -/
theorem exponent_perm_fin5 : Monoid.exponent (Equiv.Perm (Fin 5)) = 60 := by
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd]
    intro σ
    rw [← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
    intro c hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have h5 : c ≤ 5 :=
      (Multiset.le_sum_of_mem hc).trans ((Equiv.Perm.sum_cycleType_le σ).trans (by simp))
    interval_cases c <;> decide
  · let a : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let b : Equiv.Perm (Fin 5) := finRotate 5
    let c3 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    have h4 : 4 ∣ Monoid.exponent (Equiv.Perm (Fin 5)) := by
      have ha : orderOf a = 4 := orderOf_eq_four (by decide) (by decide)
      simpa [ha] using Monoid.order_dvd_exponent a
    have h5 : 5 ∣ Monoid.exponent (Equiv.Perm (Fin 5)) := by
      have hb : orderOf b = 5 := orderOf_eq_five (by decide) (by decide)
      simpa [hb] using Monoid.order_dvd_exponent b
    have h3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 5)) := by
      have hc : orderOf c3 = 3 := orderOf_eq_prime (by decide) (by decide)
      simpa [hc] using Monoid.order_dvd_exponent c3
    have hlcm20 : Nat.lcm 4 5 = 20 := by decide
    have h20 : 20 ∣ Monoid.exponent (Equiv.Perm (Fin 5)) := hlcm20 ▸ Nat.lcm_dvd h4 h5
    have hlcm60 : Nat.lcm 20 3 = 60 := by decide
    exact hlcm60 ▸ Nat.lcm_dvd h20 h3

/-- Tier 2 Non-Solvable Witness: `Equiv.Perm (Fin 5)` (`S₅`, exponent 60) satisfies Kourovka 20.49
via `a = (0 1 2 3)` (order 4) and `b = finRotate 5` (order 5), whose product `a * b` has order 6. -/
theorem perm_fin5_hasTwoGenSameExponent : HasTwoGenSameExponent (Equiv.Perm (Fin 5)) := by
  let a : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  let b : Equiv.Perm (Fin 5) := finRotate 5
  let H := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 5)))
  refine ⟨a, b, ?_⟩
  change Monoid.exponent H = Monoid.exponent (Equiv.Perm (Fin 5))
  rw [exponent_perm_fin5]
  apply Nat.dvd_antisymm
  · rw [← Subgroup.exponent_toSubmonoid, ← exponent_perm_fin5]
    exact Monoid.exponent_submonoid_dvd H.toSubmonoid
  · have ha : a ∈ H := Subgroup.subset_closure (by simp)
    have hb : b ∈ H := Subgroup.subset_closure (by simp)
    have hab : a * b ∈ H := Subgroup.mul_mem H ha hb
    have hab2 : (a * b) ^ 2 ∈ H := Subgroup.pow_mem H hab 2
    have h4 : 4 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨a, ha⟩ : H) = 4 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_four (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨a, ha⟩ : H)
    have h5 : 5 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨b, hb⟩ : H) = 5 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_five (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨b, hb⟩ : H)
    have h3 : 3 ∣ Monoid.exponent H := by
      have hab_eq : a * b = Equiv.swap 0 2 * (Equiv.swap 1 3 * Equiv.swap 3 4) := by decide
      have hab2_eq : (a * b) ^ 2 = Equiv.swap 1 4 * Equiv.swap 4 3 := by
        rw [hab_eq]
        decide
      have hord : orderOf (⟨(a * b) ^ 2, hab2⟩ : H) = 3 := by
        rw [Subgroup.orderOf_mk, hab2_eq]
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨(a * b) ^ 2, hab2⟩ : H)
    have hlcm20 : Nat.lcm 4 5 = 20 := by decide
    have h20 : 20 ∣ Monoid.exponent H := hlcm20 ▸ Nat.lcm_dvd h4 h5
    have hlcm60 : Nat.lcm 20 3 = 60 := by decide
    exact hlcm60 ▸ Nat.lcm_dvd h20 h3

/-- No even permutation in `alternatingGroup (Fin 5)` has a 4-cycle in its cycle decomposition. -/
private lemma four_not_mem_cycleType_of_mem_alt5 {σ : Equiv.Perm (Fin 5)}
    (hσ : σ ∈ alternatingGroup (Fin 5)) : (4 : ℕ) ∉ σ.cycleType := by
  intro h4
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h4
  have hsum : σ.cycleType.sum ≤ 5 := (Equiv.Perm.sum_cycleType_le σ).trans (by simp)
  rw [ht, Multiset.sum_cons] at hsum
  have ht0 : t = 0 := by
    by_contra hne
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
    have hd_mem : d ∈ σ.cycleType := by rw [ht]; exact Multiset.mem_cons_of_mem hd
    have hd2 : 2 ≤ d := Equiv.Perm.two_le_of_mem_cycleType hd_mem
    have hd_le : d ≤ t.sum := Multiset.le_sum_of_mem hd
    omega
  subst ht0
  have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
  rw [Equiv.Perm.sign_of_cycleType', ht] at hsign
  exact absurd hsign (by decide)

/-- Exact exponent of the simple non-solvable group `alternatingGroup (Fin 5)` (`A₅`) is `30`. -/
theorem exponent_alt_fin5 : Monoid.exponent (alternatingGroup (Fin 5)) = 30 := by
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd]
    rintro ⟨σ, hσ⟩
    rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
    intro c hc
    have h2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have h5 : c ≤ 5 :=
      (Multiset.le_sum_of_mem hc).trans ((Equiv.Perm.sum_cycleType_le σ).trans (by simp))
    have hne4 : c ≠ 4 := fun h ↦ four_not_mem_cycleType_of_mem_alt5 hσ (h ▸ hc)
    interval_cases c <;> first | exact absurd rfl hne4 | decide
  · let u0 : Equiv.Perm (Fin 5) := finRotate 5
    let v0 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    have hu0 : u0 ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    have hv0 : v0 ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    let u : alternatingGroup (Fin 5) := ⟨u0, hu0⟩
    let v : alternatingGroup (Fin 5) := ⟨v0, hv0⟩
    have h5 : 5 ∣ Monoid.exponent (alternatingGroup (Fin 5)) := by
      have hord : orderOf u = 5 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_five (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent u
    have h2 : 2 ∣ Monoid.exponent (alternatingGroup (Fin 5)) := by
      have hord : orderOf v = 2 := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent v
    have h3 : 3 ∣ Monoid.exponent (alternatingGroup (Fin 5)) := by
      have hord : orderOf (u * v) = 3 := by
        rw [Subgroup.orderOf_mk]
        change orderOf (u0 * v0) = 3
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (u * v)
    have hlcm10 : Nat.lcm 5 2 = 10 := by decide
    have h10 : 10 ∣ Monoid.exponent (alternatingGroup (Fin 5)) := hlcm10 ▸ Nat.lcm_dvd h5 h2
    have hlcm30 : Nat.lcm 10 3 = 30 := by decide
    exact hlcm30 ▸ Nat.lcm_dvd h10 h3

/-- Tier 2 Non-Solvable Simple Group Witness: `alternatingGroup (Fin 5)` (`A₅`, exponent 30)
satisfies Kourovka 20.49 via `u = finRotate 5` (order 5) and `v = (0 1)(2 3)` (order 2),
whose product `u * v = (0 2 4)` has order 3. -/
theorem alt_fin5_hasTwoGenSameExponent : HasTwoGenSameExponent (alternatingGroup (Fin 5)) := by
  let u0 : Equiv.Perm (Fin 5) := finRotate 5
  let v0 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hu0 : u0 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hv0 : v0 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  let u : alternatingGroup (Fin 5) := ⟨u0, hu0⟩
  let v : alternatingGroup (Fin 5) := ⟨v0, hv0⟩
  let H := Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 5)))
  refine ⟨u, v, ?_⟩
  change Monoid.exponent H = Monoid.exponent (alternatingGroup (Fin 5))
  rw [exponent_alt_fin5]
  apply Nat.dvd_antisymm
  · rw [← Subgroup.exponent_toSubmonoid, ← exponent_alt_fin5]
    exact Monoid.exponent_submonoid_dvd H.toSubmonoid
  · have hu : u ∈ H := Subgroup.subset_closure (by simp)
    have hv : v ∈ H := Subgroup.subset_closure (by simp)
    have huv : u * v ∈ H := Subgroup.mul_mem H hu hv
    have h5 : 5 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨u, hu⟩ : H) = 5 := by
        rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
        exact orderOf_eq_five (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨u, hu⟩ : H)
    have h2 : 2 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨v, hv⟩ : H) = 2 := by
        rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨v, hv⟩ : H)
    have h3 : 3 ∣ Monoid.exponent H := by
      have hord : orderOf (⟨u * v, huv⟩ : H) = 3 := by
        rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
        change orderOf (u0 * v0) = 3
        exact orderOf_eq_prime (by decide) (by decide)
      simpa [hord] using Monoid.order_dvd_exponent (⟨u * v, huv⟩ : H)
    have hlcm10 : Nat.lcm 5 2 = 10 := by decide
    have h10 : 10 ∣ Monoid.exponent H := hlcm10 ▸ Nat.lcm_dvd h5 h2
    have hlcm30 : Nat.lcm 10 3 = 30 := by decide
    exact hlcm30 ▸ Nat.lcm_dvd h10 h3

#print axioms commGroup_hasTwoGenSameExponent
#print axioms pGroup_hasTwoGenSameExponent
#print axioms nilpotent_hasOneGenSameExponent
#print axioms nilpotent_hasTwoGenSameExponent
#print axioms dihedral_hasTwoGenSameExponent
#print axioms dihedral_hasOneGenSameExponent_iff
#print axioms prod_hasTwoGenSameExponent_of_coprime
#print axioms perm_fin3_hasTwoGenSameExponent
#print axioms perm_fin4_hasTwoGenSameExponent
#print axioms perm_fin5_hasTwoGenSameExponent
#print axioms alt_fin5_hasTwoGenSameExponent

end Wave13.Kourovka20_49ExponentTwoGen
