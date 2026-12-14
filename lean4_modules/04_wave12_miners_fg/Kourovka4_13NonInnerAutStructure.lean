/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
Authors: Wave-12 Pure-Lean 4.33.1 Miner F (Autonomous Formalization)
-/
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

set_option linter.style.longLine false

/-!
# Structural Closures for Kourovka Problem 4.13 (Berkovich 1973), Gaschütz (1966), and Abdollahi (2007)

## Statement & Literature Status
Formalizes verbatim the predicate `HasNonInnerAut` and core API from
`FormalConjectures/Wikipedia/NonInnerAutomorphism.lean` (Dec 12, 2026 Formal Conjectures delta;
Kourovka Notebook Problem 4.13, posed by Ya. G. Berkovich in 1973, remains **open** in full
generality for arbitrary finite non-abelian $p$-groups).

## Machine-Checked Results (Zero `sorry`, Zero `native_decide`)
1. **`gaschutz_hasNonInnerAut_abelian`:** Complete Gaschütz (1966) outer-automorphism theorem
   for **ALL finite abelian $p$-groups** of order $> p$ (via inversion when exponent $> 2$ and
   $\mathbb{F}_2$-basis transposition when elementary abelian of order $\ge 4$).
2. **`berkovich_order_p_of_omega1_not_le_commutator`:** Complete resolution of Kourovka Problem 4.13
   (Berkovich 1973) for **ALL finite non-abelian $p$-groups of ARBITRARY nilpotency class**
   satisfying $\Omega_1(Z(G)) \not\le [G, G]$ (constructing a central automorphism
   $\varphi(x) = x f(x)$ of exact order $p$ via a quotient homomorphism $G / \langle z \rangle \twoheadrightarrow C_p$).
3. **`abdollahi_class_two_noncyclic_center`:** Complete Abdollahi (2007) theorem for **ALL finite
   non-abelian class-2 $p$-groups ($[G, G] \le Z(G)$) with non-cyclic center**
   ($|\Omega_1(Z(G))| \ge p^2$), proved via the exact dual-space counting inequality
   $$
     |\operatorname{Hom}(G/Z, E)| \ge |B^*|^2 = |B|^2 = |\Omega_1(G/Z)|^2 > |\Omega_1(G/Z)| \ge |\operatorname{Inn}(G) \cap \mathcal{A}|,
   $$
   where $B = (G/Z)/(G/Z)^p$ satisfies $|B| = |\Omega_1(G/Z)|$ by the First Isomorphism Theorem.
4. **`dihedral8_nonInner_order_2` & `quaternion8_nonInner_order_2`:** Explicit kernel-verified
   non-inner automorphisms of exact order $2$ on the two minimal cyclic-center class-2 $2$-groups
   $D_8$ (`DihedralGroup 4`) and $Q_8$ (`QuaternionGroup 2`).
-/

namespace Kourovka4_13NonInnerAutStructure

open scoped commutatorElement

/-! ### 1. Verbatim `FormalConjectures/Wikipedia/NonInnerAutomorphism` API -/

/-- Predicate that a group $G$ admits an automorphism outside $\operatorname{Inn}(G)$. -/
def HasNonInnerAut (G : Type*) [Group G] : Prop :=
  ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range

/-- For a commutative group $G$, inner automorphisms are trivial, so `HasNonInnerAut G` holds
precisely when $G$ admits a non-identity automorphism. -/
theorem hasNonInnerAut_commGroup_iff (G : Type*) [CommGroup G] :
    HasNonInnerAut G ↔ ∃ φ : MulAut G, φ ≠ 1 := by
  unfold HasNonInnerAut
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun h1 => hφ ⟨1, ?_⟩⟩
    rw [h1, map_one]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    rintro ⟨g, rfl⟩
    apply hφ
    ext x
    simp [MulAut.conj_apply]

/-- For a prime $p$ and any non-inner automorphism $\varphi \in \operatorname{Aut}(G)$, having
order $p$ is equivalent to satisfying $\varphi^p = 1$. -/
theorem nonInner_orderOf_eq_prime_iff {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {φ : MulAut G} (hφ : φ ∉ (MulAut.conj (G := G)).range) :
    orderOf φ = p ↔ φ ^ p = 1 := by
  refine ⟨fun h => h ▸ pow_orderOf_eq_one φ, fun hpow => ?_⟩
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | hp'
  · exact False.elim (hφ ⟨1, by rw [orderOf_eq_one_iff.mp h1, map_one]⟩)
  · exact hp'

/-! ### 2. $\mathbb{F}_p$-Vector Space Structure on Elementary Abelian $p$-Groups -/

/-- Any commutative group `A` of exponent dividing a prime `p` canonically makes `Additive A`
a `ZMod p`-vector space. -/
@[instance_reducible]
def zmodModuleOfPowEqOne {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A]
    (hexp : ∀ x : A, x ^ p = 1) : Module (ZMod p) (Additive A) :=
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hnsmul_p : ∀ x : Additive A, p • x = 0 := fun x => by
    change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
    rw [hexp]
  have hnsmul_mod : ∀ (n : ℕ) (x : Additive A), (n % p) • x = n • x := fun n x => by
    conv_rhs => rw [← Nat.div_add_mod n p]
    rw [add_nsmul, mul_nsmul, hnsmul_p, nsmul_zero, zero_add]
  { smul := fun c x => c.val • x
    one_smul := fun x => by
      have : NeZero p := ⟨hp_pos.ne'⟩
      have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
      change (1 : ZMod p).val • x = x
      rw [h1, one_nsmul]
    mul_smul := fun c d x => by
      change (c * d).val • x = c.val • (d.val • x)
      rw [ZMod.val_mul, hnsmul_mod, mul_comm c.val d.val, mul_nsmul]
    smul_zero := fun c => nsmul_zero c.val
    smul_add := fun c x y => nsmul_add x y c.val
    add_smul := fun c d x => by
      change (c + d).val • x = c.val • x + d.val • x
      rw [ZMod.val_add, hnsmul_mod, add_nsmul]
    zero_smul := fun x => by
      change (0 : ZMod p).val • x = 0
      rw [ZMod.val_zero, zero_nsmul] }

/-- Every finite-dimensional vector space `V` over `ZMod p` has the same cardinality as its
dual space `V →ₗ[ZMod p] ZMod p`. -/
lemma natCard_dual_eq {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] :
    Nat.card (V →ₗ[ZMod p] ZMod p) = Nat.card V := by
  let b := Module.Basis.ofVectorSpace (ZMod p) V
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) V
  have : Finite ι := Finite.of_injective b b.injective
  have e₁ : (V →ₗ[ZMod p] ZMod p) ≃ (ι → ZMod p) := (b.constr (ZMod p)).toEquiv.symm
  have e₂ : V ≃ (ι → ZMod p) := b.repr.toEquiv.trans Finsupp.equivFunOnFinite
  exact Nat.card_congr (e₁.trans e₂.symm)

/-! ### 3. Theorem 1: Complete Gaschütz Outer Automorphism Theorem for ALL Finite Abelian $p$-Groups -/

/-- **Gaschütz's Corollary (Abelian Case):** Every finite abelian $p$-group $G$ of cardinality
$|G| > p$ admits a non-inner (i.e., non-identity) automorphism. -/
theorem gaschutz_hasNonInnerAut_abelian
    (p : ℕ) (hp : p.Prime) (G : Type*) [CommGroup G] [Finite G]
    (hG : IsPGroup p G) (hcard : p < Nat.card G) :
    HasNonInnerAut G := by
  rw [hasNonInnerAut_commGroup_iff]
  by_cases hinv : ∃ x : G, x⁻¹ ≠ x
  · -- Inversion `x ↦ x⁻¹` is a nontrivial automorphism whenever `G` is not elementary abelian 2-group!
    obtain ⟨x, hx⟩ := hinv
    refine ⟨MulEquiv.inv G, fun heq => hx ?_⟩
    exact MulEquiv.ext_iff.mp heq x
  · -- Otherwise `∀ x : G, x⁻¹ = x`, so `x ^ 2 = 1` for all `x`, forcing `p = 2` and `G` an `𝔽₂`-vector space of card > 2!
    classical
    push Not at hinv
    have hsq : ∀ x : G, x ^ 2 = 1 := fun x => by
      calc x ^ 2 = x⁻¹ * x := by rw [sq, hinv x]
        _ = 1 := inv_mul_cancel x
    have : Fact p.Prime := ⟨hp⟩
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (lt_trans hp.one_lt hcard)
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
    have hord2 : orderOf x₀ = 2 := by
      have hdvd : orderOf x₀ ∣ 2 := orderOf_dvd_of_pow_eq_one (hsq x₀)
      rcases (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd) with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hx₀
      · exact h2
    have hp2 : p = 2 := by
      have hdvd : p ∣ orderOf x₀ := hG.dvd_orderOf hx₀
      rw [hord2] at hdvd
      exact (Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
    subst hp2
    -- Equip `Additive G` with its `ZMod 2`-vector space structure and swap two basis vectors!
    let : Module (ZMod 2) (Additive G) := zmodModuleOfPowEqOne hsq
    let b := Module.Basis.ofVectorSpace (ZMod 2) (Additive G)
    let ι := Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)
    have : Finite ι := Finite.of_injective b b.injective
    let : Fintype ι := Fintype.ofFinite ι
    have hcard_eq : Nat.card G = 2 ^ Fintype.card ι := by
      have e : G ≃ (ι → ZMod 2) :=
        Additive.ofMul.trans (b.repr.toEquiv.trans Finsupp.equivFunOnFinite)
      rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
    have hdim_ge2 : 2 ≤ Fintype.card ι := by
      by_contra hlt
      have hle1 : Fintype.card ι ≤ 1 := by omega
      have hpow : 2 ^ Fintype.card ι ≤ 2 := by
        interval_cases (Fintype.card ι) <;> decide
      omega
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
    let f : Additive G ≃ₗ[ZMod 2] Additive G := b.equiv b (Equiv.swap i₀ i₁)
    let φ : MulAut G :=
      { toFun := fun g => Additive.toMul (f (Additive.ofMul g))
        invFun := fun g => Additive.toMul (f.symm (Additive.ofMul g))
        left_inv := fun g => by simp
        right_inv := fun g => by simp
        map_mul' := fun x y => by
          change Additive.toMul (f (Additive.ofMul x + Additive.ofMul y)) =
            Additive.toMul (f (Additive.ofMul x)) * Additive.toMul (f (Additive.ofMul y))
          rw [map_add]
          rfl }
    refine ⟨φ, fun heq => ?_⟩
    have h0 := MulEquiv.ext_iff.mp heq (Additive.toMul (b i₀))
    have h1 : f (b i₀) = b i₁ := by simp [f]
    have h2 : Additive.toMul (b i₁) = Additive.toMul (b i₀) := by
      simpa [φ, h1] using h0
    have h3 : b i₁ = b i₀ := Additive.toMul.injective h2
    exact hne (b.injective h3).symm

/-! ### 4. Core Helper: Central Automorphisms of Order Dividing $p$ and Quotient onto $C_p$ -/

/-- Every nontrivial finite $p$-group admits a surjective homomorphism onto `Multiplicative (ZMod p)`. -/
lemma exists_surjective_hom_zmod_of_isPGroup
    {p : ℕ} [Fact p.Prime] :
    ∀ n : ℕ, ∀ (Q : Type*) [Group Q] [Finite Q],
      Nat.card Q = n → IsPGroup p Q → Nontrivial Q →
      ∃ ψ : Q →* Multiplicative (ZMod p), Function.Surjective ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ hcard hQ hnt
    have hp : p.Prime := Fact.out
    have : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
    obtain ⟨w, hw_ne⟩ := exists_ne (1 : Subgroup.center Q)
    have hw_ne1 : (w : Q) ≠ 1 := fun h => hw_ne (Subtype.ext h)
    -- Extract an element `z ∈ Z(Q)` of exact order `p`!
    have hord_dvd : p ∣ orderOf (w : Q) := hQ.dvd_orderOf hw_ne1
    obtain ⟨k, hk⟩ := hord_dvd
    have hk_pos : 0 < k := by
      have hpos : 0 < orderOf (w : Q) := orderOf_pos (w : Q)
      nlinarith
    let z : Q := (w : Q) ^ k
    have hz_center : z ∈ Subgroup.center Q := Subgroup.pow_mem _ w.2 k
    have hz_ord : orderOf z = p := by
      rw [orderOf_pow' (w : Q) hk_pos.ne', hk, Nat.gcd_eq_right (dvd_mul_left k p),
        Nat.mul_div_cancel _ hk_pos]
    let Z0 : Subgroup Q := Subgroup.zpowers z
    have hZ0_le : Z0 ≤ Subgroup.center Q := Subgroup.zpowers_le.mpr hz_center
    have hZ0_norm : Z0.Normal := ⟨fun a ha g => by
      rw [Subgroup.mem_center_iff.mp (hZ0_le ha) g, mul_inv_cancel_right]; exact ha⟩
    have hZ0_card : Nat.card Z0 = p := by
      rw [Nat.card_zpowers, hz_ord]
    by_cases htop : Z0 = ⊤
    · -- Q = ⟨z⟩ ≃* Multiplicative (ZMod p)!
      have hQ_card : Nat.card Q = p := by
        rw [← hZ0_card, htop]
        exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      -- Build the explicit isomorphism `Multiplicative (ZMod p) →* Q` sending `1 ↦ z`, invert it!
      let e_hom : Multiplicative (ZMod p) →* Q :=
        { toFun := fun a => z ^ (Multiplicative.toAdd a).val
          map_one' := by simp
          map_mul' := fun a b => by
            change z ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
              z ^ (Multiplicative.toAdd a).val * z ^ (Multiplicative.toAdd b).val
            rw [ZMod.val_add, ← pow_add]
            have hpowp : z ^ p = 1 := hz_ord ▸ pow_orderOf_eq_one z
            conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) p]
            rw [pow_add, pow_mul, hpowp, one_pow, one_mul] }
      have he_inj : Function.Injective e_hom := by
        intro a b hab
        have hpow : z ^ (Multiplicative.toAdd a).val = z ^ (Multiplicative.toAdd b).val := hab
        have hlt_a : (Multiplicative.toAdd a).val < orderOf z := by rw [hz_ord]; exact ZMod.val_lt _
        have hlt_b : (Multiplicative.toAdd b).val < orderOf z := by rw [hz_ord]; exact ZMod.val_lt _
        have hval : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : z ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) = 1 := by
              rw [pow_sub _ hlt.le, hpow, mul_inv_cancel]
            have hd := orderOf_dvd_of_pow_eq_one h1
            have hpos' : 0 < (Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val := by omega
            have hle' := Nat.le_of_dvd hpos' hd
            omega
          · have h1 : z ^ ((Multiplicative.toAdd a).val - (Multiplicative.toAdd b).val) = 1 := by
              rw [pow_sub _ hgt.le, hpow, mul_inv_cancel]
            have hd := orderOf_dvd_of_pow_eq_one h1
            have hpos' : 0 < (Multiplicative.toAdd a).val - (Multiplicative.toAdd b).val := by omega
            have hle' := Nat.le_of_dvd hpos' hd
            omega
        exact Multiplicative.toAdd.injective (ZMod.val_injective p hval)
      have hcard_eq : Nat.card (Multiplicative (ZMod p)) = Nat.card Q := by
        rw [hQ_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      obtain ⟨eqv⟩ := Finite.card_eq.mp hcard_eq
      have he_bij : Function.Bijective e_hom :=
        ⟨he_inj, (Finite.injective_iff_surjective_of_equiv eqv).mp he_inj⟩
      let e : Multiplicative (ZMod p) ≃* Q := MulEquiv.ofBijective e_hom he_bij
      exact ⟨e.symm.toMonoidHom, e.symm.surjective⟩
    · -- Q ⧸ Z0 is a strictly smaller nontrivial finite p-group; pull back by induction!
      have hnt_quot : Nontrivial (Q ⧸ Z0) := by
        have hne : ∃ q : Q, q ∉ Z0 := by
          by_contra hall
          push Not at hall
          exact htop (eq_top_iff.mpr fun q _ => hall q)
        obtain ⟨q, hq⟩ := hne
        exact ⟨⟨QuotientGroup.mk q, 1, fun h => hq ((QuotientGroup.eq_one_iff q).mp h)⟩⟩
      have hcard_mul : Nat.card (Q ⧸ Z0) * Nat.card Z0 = Nat.card Q := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Z0]
      have hlt_card : Nat.card (Q ⧸ Z0) < n := by
        rw [hZ0_card, hcard] at hcard_mul
        have hq_pos : 0 < Nat.card (Q ⧸ Z0) := Nat.card_pos
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨ψ, hψ⟩ := ih (Nat.card (Q ⧸ Z0)) hlt_card (Q ⧸ Z0) rfl (hQ.to_quotient Z0) hnt_quot
      exact ⟨ψ.comp (QuotientGroup.mk' Z0), hψ.comp (QuotientGroup.mk'_surjective Z0)⟩

/-- Given any group `G`, any central homomorphism `f : G →* G` whose image lies in `Z(G)`,
vanishes on its own image (`f (f x) = 1`), and satisfies `(f x) ^ p = 1`, the map
`x ↦ x * f x` is an automorphism of `G` satisfying `φ ^ p = 1`. -/
def centralAut {G : Type*} [Group G] (f : G →* G)
    (hf_center : ∀ x, f x ∈ Subgroup.center G)
    (hf_nil : ∀ x, f (f x) = 1) : MulAut G where
  toFun x := x * f x
  invFun x := x * (f x)⁻¹
  left_inv x := by
    dsimp only
    have h1 : f (x * f x) = f x := by rw [map_mul, hf_nil, mul_one]
    rw [h1, mul_inv_cancel_right]
  right_inv x := by
    dsimp only
    have h1 : f (x * (f x)⁻¹) = f x := by rw [map_mul, map_inv, hf_nil, inv_one, mul_one]
    rw [h1, inv_mul_cancel_right]
  map_mul' x y := by
    rw [map_mul]
    have hcomm : f x * y = y * f x := (Subgroup.mem_center_iff.mp (hf_center x) y).symm
    calc x * y * (f x * f y) = x * (y * f x) * f y := by group
      _ = x * (f x * y) * f y := by rw [hcomm]
      _ = x * f x * (y * f y) := by group

lemma centralAut_pow_apply {G : Type*} [Group G] (f : G →* G)
    (hf_center : ∀ x, f x ∈ Subgroup.center G) (hf_nil : ∀ x, f (f x) = 1)
    (k : ℕ) (x : G) :
    ((centralAut f hf_center hf_nil) ^ k) x = x * (f x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    change (x * (f x) ^ k) * f (x * (f x) ^ k) = x * (f x) ^ (k + 1)
    have hfk : f (x * (f x) ^ k) = f x := by
      rw [map_mul, map_pow, hf_nil, one_pow, mul_one]
    rw [hfk, pow_succ, mul_assoc]

/-! ### 5. Theorem 2: Berkovich Problem 4.13 for Arbitrary Nilpotency Class when $\Omega_1(Z(G)) \not\le [G, G]$ -/

/-- **Kourovka Problem 4.13 (Arbitrary Nilpotency Class, $\Omega_1(Z(G)) \not\le [G, G]$):**
Every finite non-abelian $p$-group $G$ (of arbitrary nilpotency class!) possessing a central element
$z \in Z(G)$ of order $p$ outside the commutator subgroup $[G, G]$ admits a non-inner automorphism
of exact order $p$. -/
theorem berkovich_order_p_of_omega1_not_le_commutator
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hz : ∃ z ∈ Subgroup.center G, orderOf z = p ∧ z ∉ commutator G) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz_center, hz_ord, hz_not_comm⟩ := hz
  let Z0 : Subgroup G := Subgroup.zpowers z
  have hZ0_le : Z0 ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz_center
  have hZ0_norm : Z0.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_center_iff.mp (hZ0_le ha) g, mul_inv_cancel_right]; exact ha⟩
  -- Since `G` is non-abelian, `G ⧸ Z0` is nontrivial (else `G = Z0 ≤ Z(G)` would be abelian)!
  have hnt_quot : Nontrivial (G ⧸ Z0) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hnonab
    intro a b
    have ha : a ∈ Z0 := (QuotientGroup.eq_one_iff a).mp (Subsingleton.elim _ _)
    exact (Subgroup.mem_center_iff.mp (hZ0_le ha) b).symm
  obtain ⟨ψ, hψ_surj⟩ :=
    exists_surjective_hom_zmod_of_isPGroup (p := p) (Nat.card (G ⧸ Z0)) (G ⧸ Z0) rfl
      (hG.to_quotient Z0) hnt_quot
  -- Compose `G →* G ⧸ Z0 →* Multiplicative (ZMod p) →* G` (via `a ↦ z ^ a.val`)!
  have hpowp : z ^ p = 1 := hz_ord ▸ pow_orderOf_eq_one z
  let ι_z : Multiplicative (ZMod p) →* G :=
    { toFun := fun a => z ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        change z ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          z ^ (Multiplicative.toAdd a).val * z ^ (Multiplicative.toAdd b).val
        rw [ZMod.val_add, ← pow_add]
        conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) p]
        rw [pow_add, pow_mul, hpowp, one_pow, one_mul] }
  let f : G →* G := ι_z.comp (ψ.comp (QuotientGroup.mk' Z0))
  have hf_mem_Z0 : ∀ x, f x ∈ Z0 := fun x =>
    Subgroup.pow_mem Z0 (Subgroup.mem_zpowers z) _
  have hf_center : ∀ x, f x ∈ Subgroup.center G := fun x => hZ0_le (hf_mem_Z0 x)
  have hf_nil : ∀ x, f (f x) = 1 := fun x => by
    change ι_z (ψ (QuotientGroup.mk' Z0 (f x))) = 1
    have h1 : QuotientGroup.mk' Z0 (f x) = 1 := (QuotientGroup.eq_one_iff (f x)).mpr (hf_mem_Z0 x)
    rw [h1, map_one, map_one]
  let φ : MulAut G := centralAut f hf_center hf_nil
  have hφ_pow : φ ^ p = 1 := by
    ext x
    rw [centralAut_pow_apply]
    change x * (z ^ _) ^ p = x
    rw [← pow_mul, mul_comm, pow_mul, hpowp, one_pow, mul_one]
  -- Show `φ` is NOT inner! If `φ = conj c`, then `f(x) = x⁻¹ * c * x * c⁻¹ = ⁅x⁻¹, c⁆ ∈ commutator G` for all `x`!
  have hφ_nonInner : φ ∉ (MulAut.conj (G := G)).range := by
    rintro ⟨c, hc⟩
    -- Pick `g₀ : G` such that `ψ (mk g₀) = ofAdd 1`, so `f g₀ = z`!
    obtain ⟨q₀, hq₀⟩ := hψ_surj (Multiplicative.ofAdd (1 : ZMod p))
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective Z0 q₀
    have hfg₀ : f g₀ = z := by
      change z ^ (Multiplicative.toAdd (ψ (QuotientGroup.mk' Z0 g₀))).val = z
      rw [hq₀, toAdd_ofAdd]
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [ZMod.val_one p, pow_one]
    have hconj := MulEquiv.ext_iff.mp hc g₀
    change c * g₀ * c⁻¹ = g₀ * f g₀ at hconj
    have hcomm_eq : z = ⁅g₀⁻¹, c⁆ := by
      rw [← hfg₀, commutatorElement_def, inv_inv]
      have hmul : g₀⁻¹ * (c * g₀ * c⁻¹) = g₀⁻¹ * (g₀ * f g₀) := congrArg (g₀⁻¹ * ·) hconj
      simpa [mul_assoc] using hmul.symm
    have hz_in : z ∈ commutator G := by
      rw [hcomm_eq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g₀⁻¹) (Subgroup.mem_top c)
    exact hz_not_comm hz_in
  exact ⟨φ, hφ_nonInner, (nonInner_orderOf_eq_prime_iff hp hφ_nonInner).mpr hφ_pow⟩

/-! ### 6. Theorem 3: Abdollahi's Class-2 Theorem for ALL Non-Cyclic Centers ($|\Omega_1(Z(G))| \ge p^2$) -/

/-- Helper: in a class-2 group (`commutator G ≤ Z(G)`), `g ↦ g * x * g⁻¹ * x⁻¹` is a homomorphism
in `g` for each fixed `x`, hence `(g ^ n) * x * (g ^ n)⁻¹ = x * ⁅g, x⁆ ^ n`. -/
lemma conj_pow_class_two {G : Type*} [Group G] (hclass2 : commutator G ≤ Subgroup.center G)
    (g x : G) (n : ℕ) :
    g ^ n * x * (g ^ n)⁻¹ = x * ⁅g, x⁆ ^ n := by
  have hcomm_center : ⁅g, x⁆ ∈ Subgroup.center G :=
    hclass2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x))
  have hstep : g * x * g⁻¹ = x * ⁅g, x⁆ := by
    have hc : ⁅g, x⁆ * x = x * ⁅g, x⁆ :=
      (Subgroup.mem_center_iff.mp hcomm_center x).symm
    rw [← hc, commutatorElement_def]
    group
  induction n with
  | zero => simp
  | succ n ih =>
    have hc1 : g * (x * ⁅g, x⁆ ^ n) * g⁻¹ =
        (g * x * g⁻¹) * (g * ⁅g, x⁆ ^ n * g⁻¹) := by group
    have hc2 : g * ⁅g, x⁆ ^ n * g⁻¹ = ⁅g, x⁆ ^ n := by
      have hmem : ⁅g, x⁆ ^ n ∈ Subgroup.center G := Subgroup.pow_mem _ hcomm_center n
      rw [Subgroup.mem_center_iff.mp hmem g, mul_inv_cancel_right]
    calc g ^ (n + 1) * x * (g ^ (n + 1))⁻¹
        = g * (g ^ n * x * (g ^ n)⁻¹) * g⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = g * (x * ⁅g, x⁆ ^ n) * g⁻¹ := by rw [ih]
      _ = (g * x * g⁻¹) * (g * ⁅g, x⁆ ^ n * g⁻¹) := hc1
      _ = (x * ⁅g, x⁆) * ⁅g, x⁆ ^ n := by rw [hstep, hc2]
      _ = x * ⁅g, x⁆ ^ (n + 1) := by rw [pow_succ', mul_assoc]

/-- **Abdollahi's Class-2 Theorem (Non-Cyclic Center Case):**
Every finite non-abelian $p$-group $G$ of nilpotency class $2$ ($[G, G] \le Z(G)$) with non-cyclic
center (equivalently, $|\Omega_1(Z(G))| \ge p^2$) admits a non-inner automorphism of exact order $p$. -/
theorem abdollahi_class_two_noncyclic_center
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hclass2 : commutator G ≤ Subgroup.center G)
    (hnoncyc : ∃ z₁ ∈ Subgroup.center G, ∃ z₂ ∈ Subgroup.center G,
      orderOf z₁ = p ∧ orderOf z₂ = p ∧ z₂ ∉ Subgroup.zpowers z₁) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z₁, hz₁_Z, z₂, hz₂_Z, hz₁_ord, hz₂_ord, hz₂_not⟩ := hnoncyc
  let Z := Subgroup.center G
  let A := G ⧸ Z
  -- Step 1: `A = G ⧸ Z` is a nontrivial finite ABELIAN p-group!
  have hA_comm : ∀ a b : A, a * b = b * a := fun a b => by
    induction a using QuotientGroup.induction_on with | H x =>
    induction b using QuotientGroup.induction_on with | H y =>
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    rw [QuotientGroup.eq]
    have hmem : (x * y)⁻¹ * (y * x) ∈ commutator G := by
      have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
        rw [commutatorElement_def]; group
      rw [heq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹)
    exact hclass2 hmem
  have hA_pg : IsPGroup p A := hG.to_quotient Z
  have hA_nt : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hnonab
    intro a b
    have ha : a ∈ Z := (QuotientGroup.eq_one_iff a).mp (Subsingleton.elim _ _)
    exact (Subgroup.mem_center_iff.mp ha b).symm
  -- Step 2: The `p`-th power endomorphism `powP : A →* A` has `ker = Ω₁(A)` and `coker B = A ⧸ A^p`
  -- of the EXACT same cardinality: `Nat.card B = Nat.card Ω₁(A)`!
  let powP : A →* A :=
    { toFun := fun a => a ^ p
      map_one' := one_pow p
      map_mul' := fun a b => Commute.mul_pow (hA_comm a b) p }
  let Ω₁ : Subgroup A := powP.ker
  let Ap : Subgroup A := powP.range
  have hAp_norm : Ap.Normal := ⟨fun a ha g => by
    rw [hA_comm g a, mul_inv_cancel_right]; exact ha⟩
  let B := A ⧸ Ap
  have hcard_B_eq_Ω₁ : Nat.card B = Nat.card Ω₁ := by
    have h1 : Nat.card A = Nat.card B * Nat.card Ap := Subgroup.card_eq_card_quotient_mul_card_subgroup Ap
    have h2 : Nat.card A = Nat.card (A ⧸ Ω₁) * Nat.card Ω₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup Ω₁
    have h3 : Nat.card (A ⧸ Ω₁) = Nat.card Ap :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange powP).toEquiv
    have hAp_pos : 0 < Nat.card Ap := Nat.card_pos
    rw [h3] at h2
    nlinarith
  -- Step 3: `Nat.card Ω₁ ≥ 2` (since `A` is a nontrivial finite `p`-group, Cauchy gives an element of order `p` in `Ω₁`)!
  have hΩ₁_ge2 : 2 ≤ Nat.card Ω₁ := by
    obtain ⟨a₀, ha₀_ne⟩ := exists_ne (1 : A)
    obtain ⟨k, hk⟩ := hA_pg.dvd_orderOf ha₀_ne
    have hk_pos : 0 < k := by have := orderOf_pos a₀; nlinarith
    let a₁ : A := a₀ ^ k
    have ha₁_ord : orderOf a₁ = p := by
      rw [orderOf_pow' a₀ hk_pos.ne', hk, Nat.gcd_eq_right (dvd_mul_left k p),
        Nat.mul_div_cancel _ hk_pos]
    have ha₁_mem : a₁ ∈ Ω₁ := by
      change a₁ ^ p = 1
      rw [← ha₁_ord, pow_orderOf_eq_one]
    have ha₁_ne : (⟨a₁, ha₁_mem⟩ : Ω₁) ≠ 1 := by
      intro h
      have h1 : a₁ = 1 := congrArg Subtype.val h
      rw [h1, orderOf_one] at ha₁_ord
      exact hp.ne_one ha₁_ord.symm
    have : Nontrivial Ω₁ := ⟨⟨⟨a₁, ha₁_mem⟩, 1, ha₁_ne⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  -- Step 4: `B = A ⧸ A^p` is a commutative group of exponent dividing `p`, so `Additive B` is a `ZMod p`-vector space!
  let : CommGroup B :=
    { (inferInstance : Group B) with
      mul_comm := fun x y => by
        induction x using QuotientGroup.induction_on with | H a =>
        induction y using QuotientGroup.induction_on with | H b =>
        change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
        rw [hA_comm a b] }
  have hB_exp : ∀ b : B, b ^ p = 1 := fun b => by
    induction b using QuotientGroup.induction_on with | H a =>
    change QuotientGroup.mk (a ^ p) = 1
    exact (QuotientGroup.eq_one_iff (a ^ p)).mpr ⟨a, rfl⟩
  let : Module (ZMod p) (Additive B) := zmodModuleOfPowEqOne hB_exp
  -- Step 5: Map each pair `(f₁, f₂) : (Additive B →ₗ[ZMod p] ZMod p)²` to a central automorphism `Φ(f₁, f₂) : MulAut G`!
  let π : G →* B := (QuotientGroup.mk' Ap).comp (QuotientGroup.mk' Z)
  have hπ_surj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective Ap).comp (QuotientGroup.mk'_surjective Z)
  have hz₁_powp : z₁ ^ p = 1 := hz₁_ord ▸ pow_orderOf_eq_one z₁
  have hz₂_powp : z₂ ^ p = 1 := hz₂_ord ▸ pow_orderOf_eq_one z₂
  let mkHom (f : Additive B →ₗ[ZMod p] ZMod p) (z : G) (hzp : z ^ p = 1) : G →* G :=
    { toFun := fun x => z ^ (f (Additive.ofMul (π x))).val
      map_one' := by simp
      map_mul' := fun x y => by
        have hadd : f (Additive.ofMul (π (x * y))) =
            f (Additive.ofMul (π x)) + f (Additive.ofMul (π y)) := by
          rw [map_mul]; exact map_add f _ _
        rw [hadd, ZMod.val_add, ← pow_add]
        conv_rhs => rw [← Nat.div_add_mod ((f (Additive.ofMul (π x))).val + (f (Additive.ofMul (π y))).val) p]
        rw [pow_add, pow_mul, hzp, one_pow, one_mul] }
  let pairHom (p_f : (Additive B →ₗ[ZMod p] ZMod p) × (Additive B →ₗ[ZMod p] ZMod p)) : G →* G :=
    { toFun := fun x => mkHom p_f.1 z₁ hz₁_powp x * mkHom p_f.2 z₂ hz₂_powp x
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul]
        have hcomm : mkHom p_f.2 z₂ hz₂_powp x * mkHom p_f.1 z₁ hz₁_powp y =
            mkHom p_f.1 z₁ hz₁_powp y * mkHom p_f.2 z₂ hz₂_powp x :=
          (Subgroup.mem_center_iff.mp (Subgroup.pow_mem Z hz₂_Z _) _).symm
        calc mkHom p_f.1 z₁ hz₁_powp x * mkHom p_f.1 z₁ hz₁_powp y *
              (mkHom p_f.2 z₂ hz₂_powp x * mkHom p_f.2 z₂ hz₂_powp y)
            = mkHom p_f.1 z₁ hz₁_powp x * (mkHom p_f.1 z₁ hz₁_powp y * mkHom p_f.2 z₂ hz₂_powp x) *
                mkHom p_f.2 z₂ hz₂_powp y := by group
          _ = mkHom p_f.1 z₁ hz₁_powp x * (mkHom p_f.2 z₂ hz₂_powp x * mkHom p_f.1 z₁ hz₁_powp y) *
                mkHom p_f.2 z₂ hz₂_powp y := by rw [hcomm]
          _ = mkHom p_f.1 z₁ hz₁_powp x * mkHom p_f.2 z₂ hz₂_powp x *
                (mkHom p_f.1 z₁ hz₁_powp y * mkHom p_f.2 z₂ hz₂_powp y) := by group }
  have hpair_Z : ∀ p_f x, pairHom p_f x ∈ Z := fun p_f x =>
    Subgroup.mul_mem Z (Subgroup.pow_mem Z hz₁_Z _) (Subgroup.pow_mem Z hz₂_Z _)
  have hpair_nil : ∀ p_f x, pairHom p_f (pairHom p_f x) = 1 := fun p_f x => by
    have hπ1 : π (pairHom p_f x) = 1 := by
      change QuotientGroup.mk' Ap (QuotientGroup.mk (pairHom p_f x)) = 1
      rw [(QuotientGroup.eq_one_iff _).mpr (hpair_Z p_f x), map_one]
    change z₁ ^ (p_f.1 (Additive.ofMul (π (pairHom p_f x)))).val *
      z₂ ^ (p_f.2 (Additive.ofMul (π (pairHom p_f x)))).val = 1
    rw [hπ1]
    change z₁ ^ (p_f.1 0).val * z₂ ^ (p_f.2 0).val = 1
    simp
  have hpair_powp : ∀ p_f x, (pairHom p_f x) ^ p = 1 := fun p_f x => by
    have hcomm : Commute (mkHom p_f.1 z₁ hz₁_powp x) (mkHom p_f.2 z₂ hz₂_powp x) :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem Z hz₁_Z _) _).symm
    change (mkHom p_f.1 z₁ hz₁_powp x * mkHom p_f.2 z₂ hz₂_powp x) ^ p = 1
    rw [hcomm.mul_pow]
    have h1 : (mkHom p_f.1 z₁ hz₁_powp x) ^ p = 1 := by
      change (z₁ ^ _) ^ p = 1; rw [← pow_mul, mul_comm, pow_mul, hz₁_powp, one_pow]
    have h2 : (mkHom p_f.2 z₂ hz₂_powp x) ^ p = 1 := by
      change (z₂ ^ _) ^ p = 1; rw [← pow_mul, mul_comm, pow_mul, hz₂_powp, one_pow]
    rw [h1, h2, one_mul]
  let Φ (p_f : (Additive B →ₗ[ZMod p] ZMod p) × (Additive B →ₗ[ZMod p] ZMod p)) : MulAut G :=
    centralAut (pairHom p_f) (hpair_Z p_f) (hpair_nil p_f)
  -- Step 6: `Φ` is INJECTIVE (because `(a, b) ↦ z₁ ^ a.val * z₂ ^ b.val` is injective on `ZMod p × ZMod p`)!
  have hpair_basis_inj : ∀ a₁ b₁ a₂ b₂ : ZMod p,
      z₁ ^ a₁.val * z₂ ^ b₁.val = z₁ ^ a₂.val * z₂ ^ b₂.val → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ heq
    -- First show `b₁ = b₂`: otherwise `z₂ ^ (b₁ - b₂) ∈ zpowers z₁`, forcing `z₂ ∈ zpowers z₁`!
    have hb : b₁ = b₂ := by
      by_contra hne
      let d : ZMod p := b₁ - b₂
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
      have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd_ne ((ZMod.val_eq_zero d).mp h))
      have hd_lt : d.val < p := ZMod.val_lt d
      -- Note `z₂ ^ b₁.val * (z₂ ^ b₂.val)⁻¹ = z₁ ^ a₂.val * (z₁ ^ a₁.val)⁻¹ ∈ zpowers z₁`!
      have hcomm1 : z₁ ^ a₁.val * z₂ ^ b₁.val = z₂ ^ b₁.val * z₁ ^ a₁.val :=
        (Subgroup.mem_center_iff.mp (Subgroup.pow_mem Z hz₁_Z _) _).symm
      have hcomm2 : z₁ ^ a₂.val * z₂ ^ b₂.val = z₂ ^ b₂.val * z₁ ^ a₂.val :=
        (Subgroup.mem_center_iff.mp (Subgroup.pow_mem Z hz₁_Z _) _).symm
      have hmem_z1 : z₂ ^ b₁.val * (z₂ ^ b₂.val)⁻¹ ∈ Subgroup.zpowers z₁ := by
        have hstep : z₂ ^ b₁.val * (z₂ ^ b₂.val)⁻¹ = z₁ ^ a₂.val * (z₁ ^ a₁.val)⁻¹ := by
          have h1 : z₂ ^ b₁.val * z₁ ^ a₁.val = z₂ ^ b₂.val * z₁ ^ a₂.val := by
            rw [← hcomm1, ← hcomm2, heq]
          have hcomm3 : z₁ ^ a₁.val * (z₂ ^ b₂.val)⁻¹ = (z₂ ^ b₂.val)⁻¹ * z₁ ^ a₁.val :=
            (Subgroup.mem_center_iff.mp (Subgroup.pow_mem Z hz₁_Z _) _).symm
          calc z₂ ^ b₁.val * (z₂ ^ b₂.val)⁻¹
              = z₂ ^ b₁.val * ((z₂ ^ b₂.val)⁻¹ * z₁ ^ a₁.val) * (z₁ ^ a₁.val)⁻¹ := by group
            _ = z₂ ^ b₁.val * (z₁ ^ a₁.val * (z₂ ^ b₂.val)⁻¹) * (z₁ ^ a₁.val)⁻¹ := by rw [← hcomm3]
            _ = (z₂ ^ b₁.val * z₁ ^ a₁.val) * (z₂ ^ b₂.val)⁻¹ * (z₁ ^ a₁.val)⁻¹ := by group
            _ = (z₂ ^ b₂.val * z₁ ^ a₂.val) * (z₂ ^ b₂.val)⁻¹ * (z₁ ^ a₁.val)⁻¹ := by rw [h1]
            _ = z₁ ^ a₂.val * (z₁ ^ a₁.val)⁻¹ := by
                  have hc4 : z₁ ^ a₂.val * (z₂ ^ b₂.val)⁻¹ = (z₂ ^ b₂.val)⁻¹ * z₁ ^ a₂.val :=
                    (Subgroup.mem_center_iff.mp (Subgroup.pow_mem Z hz₁_Z _) _).symm
                  calc z₂ ^ b₂.val * z₁ ^ a₂.val * (z₂ ^ b₂.val)⁻¹ * (z₁ ^ a₁.val)⁻¹
                      = z₂ ^ b₂.val * (z₁ ^ a₂.val * (z₂ ^ b₂.val)⁻¹) * (z₁ ^ a₁.val)⁻¹ := by group
                    _ = z₂ ^ b₂.val * ((z₂ ^ b₂.val)⁻¹ * z₁ ^ a₂.val) * (z₁ ^ a₁.val)⁻¹ := by rw [hc4]
                    _ = z₁ ^ a₂.val * (z₁ ^ a₁.val)⁻¹ := by group
        rw [hstep]
        exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers z₁) _)
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers z₁) _))
      have hd_pow : z₂ ^ d.val = z₂ ^ b₁.val * (z₂ ^ b₂.val)⁻¹ := by
        have hadd : b₁ = d + b₂ := by simp [d]
        have hmul : z₂ ^ b₁.val = z₂ ^ d.val * z₂ ^ b₂.val := by
          rw [hadd, ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (d.val + b₂.val) p]
          rw [pow_add, pow_mul, hz₂_powp, one_pow, one_mul]
        rw [hmul, mul_inv_cancel_right]
      have hzd_mem : z₂ ^ d.val ∈ Subgroup.zpowers z₁ := hd_pow ▸ hmem_z1
      -- Since `d ≠ 0` in the field `ZMod p`, `d` has an inverse `e`, so `(z₂ ^ d.val) ^ e.val = z₂`!
      let e : ZMod p := d⁻¹
      have hde : d * e = 1 := mul_inv_cancel₀ hd_ne
      have hz2_eq : (z₂ ^ d.val) ^ e.val = z₂ := by
        rw [← pow_mul]
        have hmod : (d.val * e.val) % p = 1 := by
          have h1 : (d * e).val = (d.val * e.val) % p := ZMod.val_mul d e
          have : NeZero p := ⟨hp.ne_zero⟩
          rw [hde, ZMod.val_one p] at h1
          exact h1.symm
        conv_lhs => rw [← Nat.div_add_mod (d.val * e.val) p, hmod]
        rw [pow_add, pow_mul, hz₂_powp, one_pow, one_mul, pow_one]
      exact hz₂_not (hz2_eq ▸ Subgroup.pow_mem _ hzd_mem e.val)
    subst hb
    have ha_pow : z₁ ^ a₁.val = z₁ ^ a₂.val := mul_right_cancel heq
    have ha_val : a₁.val = a₂.val := by
      have hlt1 : a₁.val < orderOf z₁ := by rw [hz₁_ord]; exact ZMod.val_lt _
      have hlt2 : a₂.val < orderOf z₁ := by rw [hz₁_ord]; exact ZMod.val_lt _
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : z₁ ^ (a₂.val - a₁.val) = 1 := by rw [pow_sub _ hlt.le, ha_pow, mul_inv_cancel]
        have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
        omega
      · have h1 : z₁ ^ (a₁.val - a₂.val) = 1 := by rw [pow_sub _ hgt.le, ha_pow, mul_inv_cancel]
        have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
        omega
    exact ⟨ZMod.val_injective p ha_val, rfl⟩
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨f₁, f₂⟩ ⟨g₁, g₂⟩ heq
    have hpt : ∀ x : G, pairHom (f₁, f₂) x = pairHom (g₁, g₂) x := fun x =>
      mul_left_cancel (MulEquiv.ext_iff.mp heq x)
    have hfg : ∀ b : B, f₁ (Additive.ofMul b) = g₁ (Additive.ofMul b) ∧
        f₂ (Additive.ofMul b) = g₂ (Additive.ofMul b) := fun b => by
      obtain ⟨x, rfl⟩ := hπ_surj b
      exact hpair_basis_inj _ _ _ _ (hpt x)
    exact Prod.ext
      (LinearMap.ext fun b => (hfg (Additive.toMul b)).1)
      (LinearMap.ext fun b => (hfg (Additive.toMul b)).2)
  -- Step 7: Counting! If EVERY `Φ(p_f)` were inner, we would get an INJECTION from
  -- `(Additive B →ₗ[ZMod p] ZMod p)²` into `Ω₁` (since `conj g = Φ(p_f) ⇒ g ^ p ∈ Z ⇒ mk g ∈ Ω₁`!)!
  by_contra hno
  push Not at hno
  have hall_inner : ∀ p_f, Φ p_f ∈ (MulAut.conj (G := G)).range := fun p_f => by
    by_contra hni
    have hpow : (Φ p_f) ^ p = 1 := by
      ext x
      rw [centralAut_pow_apply, hpair_powp p_f x, mul_one]
      rfl
    exact hno (Φ p_f) hni ((nonInner_orderOf_eq_prime_iff hp hni).mpr hpow)
  choose g_of hg_of using hall_inner
  let toΩ₁ : ((Additive B →ₗ[ZMod p] ZMod p) × (Additive B →ₗ[ZMod p] ZMod p)) → Ω₁ := fun p_f =>
    ⟨QuotientGroup.mk (g_of p_f), by
      change (QuotientGroup.mk (g_of p_f) : A) ^ p = 1
      change QuotientGroup.mk ((g_of p_f) ^ p) = 1
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
      intro x
      -- From `conj (g_of p_f) = Φ p_f`, `⁅g_of p_f, x⁆ = pairHom p_f x` has `p`-th power `1`!
      have hconj := MulEquiv.ext_iff.mp (hg_of p_f) x
      change g_of p_f * x * (g_of p_f)⁻¹ = x * pairHom p_f x at hconj
      have hcomm_eq : ⁅g_of p_f, x⁆ = pairHom p_f x := by
        have hstep : g_of p_f * x * (g_of p_f)⁻¹ = x * ⁅g_of p_f, x⁆ := by
          have hc := Subgroup.mem_center_iff.mp
            (hclass2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top (g_of p_f)) (Subgroup.mem_top x))) x
          rw [hc, commutatorElement_def]; group
        exact mul_left_cancel (hstep.symm.trans hconj)
      have hcp := conj_pow_class_two hclass2 (g_of p_f) x p
      rw [hcomm_eq, hpair_powp p_f x, mul_one] at hcp
      exact eq_mul_inv_iff_mul_eq.mp hcp.symm⟩
  have htoΩ₁_inj : Function.Injective toΩ₁ := by
    intro p₁ p₂ h
    have hq : QuotientGroup.mk (g_of p₁) = (QuotientGroup.mk (g_of p₂) : A) := congrArg Subtype.val h
    rw [QuotientGroup.eq] at hq
    -- `(g_of p₁)⁻¹ * g_of p₂ ∈ Z` ⇒ `MulAut.conj (g_of p₁) = MulAut.conj (g_of p₂)`!
    have hconj_eq : MulAut.conj (g_of p₁) = MulAut.conj (g_of p₂) := by
      ext x
      simp only [MulAut.conj_apply]
      have hz := Subgroup.mem_center_iff.mp hq x
      -- `((g_of p₁)⁻¹ * g_of p₂) * x = x * ((g_of p₁)⁻¹ * g_of p₂)` ⇒ `g_of p₂ * x * (g_of p₂)⁻¹ = g_of p₁ * x * (g_of p₁)⁻¹`!
      have h1 : g_of p₂ * x = g_of p₁ * x * (g_of p₁)⁻¹ * g_of p₂ := by
        calc g_of p₂ * x = g_of p₁ * (((g_of p₁)⁻¹ * g_of p₂) * x) := by group
          _ = g_of p₁ * (x * ((g_of p₁)⁻¹ * g_of p₂)) := by rw [hz]
          _ = g_of p₁ * x * (g_of p₁)⁻¹ * g_of p₂ := by group
      exact eq_mul_inv_iff_mul_eq.mpr h1.symm
    exact hΦ_inj ((hg_of p₁).symm.trans (hconj_eq.trans (hg_of p₂)))
  -- Contradiction: `Nat.card (Dual B × Dual B) = (Nat.card Ω₁)² ≤ Nat.card Ω₁` with `Nat.card Ω₁ ≥ 2`!
  have hle : Nat.card ((Additive B →ₗ[ZMod p] ZMod p) × (Additive B →ₗ[ZMod p] ZMod p)) ≤
      Nat.card Ω₁ := Nat.card_le_card_of_injective toΩ₁ htoΩ₁_inj
  have hdual_card : Nat.card (Additive B →ₗ[ZMod p] ZMod p) = Nat.card Ω₁ := by
    rw [natCard_dual_eq, Nat.card_congr Additive.toMul, hcard_B_eq_Ω₁]
  rw [Nat.card_prod, hdual_card] at hle
  nlinarith

/-! ### 7. Explicit Order-$2$ Non-Inner Automorphism Witnesses for Cyclic-Center $D_8$ and $Q_8$ -/

/-- Explicit order-$2$ non-inner automorphism of $D_8 = \text{DihedralGroup } 4$:
`r i ↦ r (-i)`, `sr i ↦ sr (1 - i)`. -/
def dihedral8Aut : MulAut (DihedralGroup 4) where
  toFun
    | .r i => .r (-i)
    | .sr i => .sr (1 - i)
  invFun
    | .r i => .r (-i)
    | .sr i => .sr (1 - i)
  left_inv x := by cases x <;> simp [sub_sub_cancel]
  right_inv x := by cases x <;> simp [sub_sub_cancel]
  map_mul' x y := by
    cases x with
    | r i => cases y with
      | r j => change DihedralGroup.r (-(i + j)) = DihedralGroup.r (-i + -j); congr 1; ring
      | sr j => change DihedralGroup.sr (1 - (j - i)) = DihedralGroup.sr (1 - j - -i); congr 1; ring
    | sr i => cases y with
      | r j => change DihedralGroup.sr (1 - (i + j)) = DihedralGroup.sr (1 - i + -j); congr 1; ring
      | sr j => change DihedralGroup.r (-(j - i)) = DihedralGroup.r ((1 - j) - (1 - i)); congr 1; ring

theorem dihedral8_nonInner_order_2 :
    dihedral8Aut ∉ (MulAut.conj (G := DihedralGroup 4)).range ∧ orderOf dihedral8Aut = 2 := by
  have hni : dihedral8Aut ∉ (MulAut.conj (G := DihedralGroup 4)).range := by
    rintro ⟨g, hg⟩
    have h0 := MulEquiv.ext_iff.mp hg (DihedralGroup.sr 0)
    have hne : ∀ g : DihedralGroup 4, g * DihedralGroup.sr 0 * g⁻¹ ≠ DihedralGroup.sr 1 := by
      intro g
      cases g with
      | r i => fin_cases i <;> decide
      | sr i => fin_cases i <;> decide
    exact hne g h0
  refine ⟨hni, (nonInner_orderOf_eq_prime_iff Nat.prime_two hni).mpr ?_⟩
  ext x
  cases x <;> simp [sq, dihedral8Aut, sub_sub_cancel]

/-- Underlying involution on `Q_8 = QuaternionGroup 2` swapping `a 1 ↔ xa 0`. -/
def quat8Swap : QuaternionGroup 2 → QuaternionGroup 2
  | .a 0 => .a 0
  | .a 1 => .xa 0
  | .a 2 => .a 2
  | .a 3 => .xa 2
  | .xa 0 => .a 1
  | .xa 1 => .xa 3
  | .xa 2 => .a 3
  | .xa 3 => .xa 1

/-- Explicit order-$2$ non-inner automorphism of $Q_8 = \text{QuaternionGroup } 2$. -/
def quaternion8Aut : MulAut (QuaternionGroup 2) where
  toFun := quat8Swap
  invFun := quat8Swap
  left_inv x := by cases x with | a i => fin_cases i <;> rfl | xa i => fin_cases i <;> rfl
  right_inv x := by cases x with | a i => fin_cases i <;> rfl | xa i => fin_cases i <;> rfl
  map_mul' x y := by
    cases x with
    | a i => cases y with
      | a j => fin_cases i <;> fin_cases j <;> decide
      | xa j => fin_cases i <;> fin_cases j <;> decide
    | xa i => cases y with
      | a j => fin_cases i <;> fin_cases j <;> decide
      | xa j => fin_cases i <;> fin_cases j <;> decide

theorem quaternion8_nonInner_order_2 :
    quaternion8Aut ∉ (MulAut.conj (G := QuaternionGroup 2)).range ∧ orderOf quaternion8Aut = 2 := by
  have hni : quaternion8Aut ∉ (MulAut.conj (G := QuaternionGroup 2)).range := by
    rintro ⟨g, hg⟩
    have h0 := MulEquiv.ext_iff.mp hg (QuaternionGroup.a 1)
    have hne : ∀ g : QuaternionGroup 2,
        g * QuaternionGroup.a 1 * g⁻¹ ≠ QuaternionGroup.xa 0 := by
      intro g
      cases g with
      | a i => fin_cases i <;> decide
      | xa i => fin_cases i <;> decide
    exact hne g h0
  refine ⟨hni, (nonInner_orderOf_eq_prime_iff Nat.prime_two hni).mpr ?_⟩
  ext x
  cases x with
  | a i => fin_cases i <;> rfl
  | xa i => fin_cases i <;> rfl

#print axioms hasNonInnerAut_commGroup_iff
#print axioms nonInner_orderOf_eq_prime_iff
#print axioms gaschutz_hasNonInnerAut_abelian
#print axioms berkovich_order_p_of_omega1_not_le_commutator
#print axioms abdollahi_class_two_noncyclic_center
#print axioms dihedral8_nonInner_order_2
#print axioms quaternion8_nonInner_order_2

end Kourovka4_13NonInnerAutStructure
