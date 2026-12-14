/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tier 1 Structural & Subclass Proofs for Kourovka Problem 20.37 (Hooshmand)

Verbatim target from `FormalConjectures/Kourovka/20_37.lean`:
```lean
theorem kourovka_20_37 :
    ∀ (G : Type) (_ : Group G), Finite G → ∀ a b : ℕ, Nat.card G = a * b →
      ∃ A B : Set G, A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ
```

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`hasGroupFactorization_of_isCyclic`:** Every finite cyclic group satisfies Kourovka 20.37.
2. **`hasGroupFactorization_of_normal` (Normal Extension Closure):**
   If `N ◁ G` and both `N` and `G ⧸ N` satisfy Kourovka 20.37, then `G` satisfies Kourovka 20.37.
3. **`hasGroupFactorization_of_index_dvd` & `hasGroupFactorization_of_prime_index`:**
   If `H ≤ G` has prime index `[G : H]` and `H` satisfies Kourovka 20.37, then `G` does too.
4. **`hasGroupFactorization_of_commGroup` (All Finite Abelian Groups):**
   Every finite abelian group satisfies Kourovka 20.37.
5. **`hasGroupFactorization_of_isSolvable` (All Finite Solvable Groups):**
   Every finite solvable group (including all `p`-groups, nilpotent, dihedral, metacyclic,
   supersolvable groups, `S_n` for `n ≤ 4`, `A_4`, etc.) satisfies Kourovka 20.37.
6. **`hasGroupFactorization_alternating_five` & `hasGroupFactorization_symmetric_five`:**
   The smallest non-abelian simple group `A_5` (via prime-index subgroup `A_4`) and `S_5`
   (via index-2 subgroup `A_5`) both satisfy Kourovka 20.37.
7. **`minimal_counterexample_isSimple_no_prime_index` (Full `[BGV20]/[Ho21]` Reduction):**
   Any minimal-order counterexample to `kourovka_20_37` MUST be a finite **non-abelian simple**
   group possessing **no subgroup of prime index**.
-/

open scoped Pointwise commutatorElement

namespace Discoveries2026.Kourovka2037GroupFactorization

/-- Group factorization property of Kourovka Problem 20.37 (Hooshmand) for a group `G`. -/
def HasGroupFactorization (G : Type*) [Group G] : Prop :=
  ∀ a b : ℕ, Nat.card G = a * b →
    ∃ A B : Set G, A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ

/-! ### Part 1: Isomorphism Invariance and Finite Cyclic Groups -/

/-- `HasGroupFactorization` is invariant under group isomorphism. -/
theorem hasGroupFactorization_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : HasGroupFactorization G) : HasGroupFactorization H := by
  intro a b hab
  have hcard : Nat.card G = a * b := by
    rw [Nat.card_congr e.toEquiv, hab]
  obtain ⟨A, B, hA, hB, hAB⟩ := hG a b hcard
  refine ⟨e '' A, e '' B, ?_, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective A e.injective, hA]
  · rw [Set.ncard_image_of_injective B e.injective, hB]
  · ext y
    simp only [Set.mem_univ, iff_true]
    have hx : e.symm y ∈ A * B := by rw [hAB]; exact Set.mem_univ _
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hx
    refine Set.mem_mul.mpr ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, ?_⟩
    rw [← map_mul, huv, e.apply_symm_apply]

/-- Every subsingleton (order 1) group satisfies `HasGroupFactorization`. -/
theorem hasGroupFactorization_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    HasGroupFactorization G := by
  intro a b hab
  have h1 : Nat.card G = 1 := Nat.card_unique
  rw [h1] at hab
  have ha : a = 1 := by rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> nlinarith
  have hb : b = 1 := by rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> nlinarith
  subst ha; subst hb
  refine ⟨{1}, {1}, Set.ncard_singleton 1, Set.ncard_singleton 1, ?_⟩
  ext x
  simp only [Set.mem_univ, iff_true]
  refine Set.mem_mul.mpr ⟨1, Set.mem_singleton 1, 1, Set.mem_singleton 1, ?_⟩
  exact Subsingleton.elim _ _

/-- **Finite Cyclic Groups (`HasGroupFactorization`):**
For any finite cyclic group `G` and `|G| = a * b`, `A = {g^i | i < a}` and
`B = {g^(a*j) | j < b}` satisfy `|A| = a`, `|B| = b`, and `A * B = Set.univ`. -/
theorem hasGroupFactorization_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    HasGroupFactorization G := by
  intro a b hab
  have := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := ‹IsCyclic G›.exists_generator
  have hord : orderOf g = Nat.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  have hpos : 0 < Nat.card G := Nat.card_pos
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, zero_mul] at hab; omega
  have hb_pos : 0 < b := by
    by_contra h0
    have : b = 0 := by omega
    rw [this, mul_zero] at hab; omega
  have hord_ab : orderOf g = a * b := hord.trans hab
  have hpow_inj : ∀ {x y : ℕ}, x < orderOf g → y < orderOf g → g ^ x = g ^ y → x = y := by
    intro x y hx hy heq
    have hmod := pow_eq_pow_iff_modEq.mp heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    exact hmod
  let fA : Fin a → G := fun i => g ^ (i : ℕ)
  let fB : Fin b → G := fun j => g ^ (a * (j : ℕ))
  have hfA_inj : Function.Injective fA := by
    intro i₁ i₂ h
    have hi₁ : (i₁ : ℕ) < orderOf g := by
      rw [hord_ab]
      calc (i₁ : ℕ) < a := i₁.isLt
        _ = a * 1 := (mul_one a).symm
        _ ≤ a * b := Nat.mul_le_mul_left a hb_pos
    have hi₂ : (i₂ : ℕ) < orderOf g := by
      rw [hord_ab]
      calc (i₂ : ℕ) < a := i₂.isLt
        _ = a * 1 := (mul_one a).symm
        _ ≤ a * b := Nat.mul_le_mul_left a hb_pos
    exact Fin.ext (hpow_inj hi₁ hi₂ h)
  have hfB_inj : Function.Injective fB := by
    intro j₁ j₂ h
    have hj₁ : a * (j₁ : ℕ) < orderOf g := by
      rw [hord_ab]; exact Nat.mul_lt_mul_of_pos_left j₁.isLt ha_pos
    have hj₂ : a * (j₂ : ℕ) < orderOf g := by
      rw [hord_ab]; exact Nat.mul_lt_mul_of_pos_left j₂.isLt ha_pos
    have heq := hpow_inj hj₁ hj₂ h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left ha_pos heq)
  refine ⟨Set.range fA, Set.range fB, ?_, ?_, ?_⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ hfA_inj, Set.ncard_univ, Nat.card_fin]
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ hfB_inj, Set.ncard_univ, Nat.card_fin]
  · ext x
    simp only [Set.mem_univ, iff_true]
    have hx_mem : x ∈ Subgroup.zpowers g := hg x
    obtain ⟨k, rfl⟩ := hx_mem
    have hord_pos : 0 < orderOf g := hord ▸ hpos
    let m : ℕ := (k % (orderOf g : ℤ)).toNat
    have hm_lt : m < orderOf g := by
      have h1 : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by omega)
      have h2 : k % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    have hx_pow : g ^ k = g ^ m := by
      have hm_int : (m : ℤ) = k % (orderOf g : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      rw [← zpow_natCast, hm_int, zpow_mod_orderOf]
    dsimp only
    rw [hx_pow]
    let i : ℕ := m % a
    let j : ℕ := m / a
    have hi : i < a := Nat.mod_lt m ha_pos
    have hj : j < b := by
      rw [Nat.div_lt_iff_lt_mul ha_pos, mul_comm, ← hord_ab]
      exact hm_lt
    refine Set.mem_mul.mpr ⟨fA ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, fB ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩, ?_⟩
    show g ^ i * g ^ (a * j) = g ^ m
    rw [← pow_add, add_comm, Nat.div_add_mod m a]

/-! ### Part 2: Normal Extension Closure and Prime-Index Subgroup Closure (`[BGV20]/[Ho21]`) -/

/-- Helper arithmetic lemma: if `a * b = n * q` with `n > 0` and `a > 0`, we can split
`a = a₁ * a₂` and `b = b₁ * b₂` such that `a₁ * b₁ = n` and `a₂ * b₂ = q`. -/
private lemma factor_split {a b n q : ℕ} (ha : 0 < a) (hn : 0 < n) (heq : a * b = n * q) :
    ∃ a₁ a₂ b₁ b₂ : ℕ, a = a₁ * a₂ ∧ b = b₁ * b₂ ∧ n = a₁ * b₁ ∧ q = a₂ * b₂ := by
  let a₁ := Nat.gcd a n
  have ha₁_pos : 0 < a₁ := Nat.gcd_pos_of_pos_left n ha
  have hdvd_a : a₁ ∣ a := Nat.gcd_dvd_left a n
  have hdvd_n : a₁ ∣ n := Nat.gcd_dvd_right a n
  let a₂ := a / a₁
  let b₁ := n / a₁
  have ha_eq : a = a₁ * a₂ := (Nat.mul_div_cancel' hdvd_a).symm
  have hn_eq : n = a₁ * b₁ := (Nat.mul_div_cancel' hdvd_n).symm
  have hcop : Nat.Coprime a₂ b₁ := Nat.coprime_div_gcd_div_gcd ha₁_pos
  have hred : a₂ * b = b₁ * q := by
    have h1 : a₁ * (a₂ * b) = a₁ * (b₁ * q) := by
      calc a₁ * (a₂ * b) = (a₁ * a₂) * b := by ring
        _ = a * b := by rw [← ha_eq]
        _ = n * q := heq
        _ = (a₁ * b₁) * q := by rw [hn_eq]
        _ = a₁ * (b₁ * q) := by ring
    exact Nat.eq_of_mul_eq_mul_left ha₁_pos h1
  have hb₁_dvd : b₁ ∣ b := by
    have : b₁ ∣ a₂ * b := ⟨q, hred⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  let b₂ := b / b₁
  have hb_eq : b = b₁ * b₂ := (Nat.mul_div_cancel' hb₁_dvd).symm
  have hb₁_pos : 0 < b₁ := by
    by_contra h0
    have hb10 : b₁ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hb10, mul_zero] at hn_eq
    omega
  have hq_eq : q = a₂ * b₂ := by
    have h1 : b₁ * q = b₁ * (a₂ * b₂) := by
      calc b₁ * q = a₂ * b := hred.symm
        _ = a₂ * (b₁ * b₂) := by rw [hb_eq]
        _ = b₁ * (a₂ * b₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hb₁_pos h1
  exact ⟨a₁, a₂, b₁, b₂, ha_eq, hb_eq, hn_eq, hq_eq⟩

/-- Cardinality of a product `S * T` when the multiplication map `S × T → G` is injective. -/
private lemma ncard_mul_of_inj {G : Type*} [Group G] [Finite G] (S T : Set G)
    (hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s₁ * t₁ = s₂ * t₂ → s₁ = s₂ ∧ t₁ = t₂) :
    (S * T).ncard = S.ncard * T.ncard := by
  have : Finite S := Set.toFinite S
  have : Finite T := Set.toFinite T
  let f : S × T → G := fun p => (p.1 : G) * (p.2 : G)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨t₂, ht₂⟩⟩ h
    obtain ⟨hs, ht⟩ := hinj s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ h
    exact Prod.ext (Subtype.ext hs) (Subtype.ext ht)
  have hrange : Set.range f = S * T := by
    ext x
    constructor
    · rintro ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, rfl⟩
      exact Set.mem_mul.mpr ⟨s, hs, t, ht, rfl⟩
    · intro hx
      obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, rfl⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
    Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]

/-- **Normal Extension Closure Theorem (`[BGV20]/[Ho21]`):**
If `N ◁ G` and both `N` and `G ⧸ N` satisfy `HasGroupFactorization`, then `G` satisfies
`HasGroupFactorization`! -/
theorem hasGroupFactorization_of_normal {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    (hN : HasGroupFactorization N) (hQ : HasGroupFactorization (G ⧸ N)) :
    HasGroupFactorization G := by
  intro a b hab
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have ha_pos : 0 < a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, zero_mul] at hab; omega
  have hN_pos : 0 < Nat.card N := Nat.card_pos
  have hlag : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
    rw [mul_comm, ← Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  have heq : a * b = Nat.card N * Nat.card (G ⧸ N) := hab.symm.trans hlag
  obtain ⟨a₁, a₂, b₁, b₂, ha_eq, hb_eq, hN_eq, hQ_eq⟩ := factor_split ha_pos hN_pos heq
  obtain ⟨A₁', B₁', hA₁', hB₁', hAB₁'⟩ := hN a₁ b₁ hN_eq
  obtain ⟨A₂q, B₂q, hA₂q, hB₂q, hAB₂q⟩ := hQ a₂ b₂ hQ_eq
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  -- Embed A₁', B₁' ⊆ N into G
  let A₁ : Set G := ((↑) : N → G) '' A₁'
  let B₁ : Set G := ((↑) : N → G) '' B₁'
  have hA₁_card : A₁.ncard = a₁ := by
    rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hA₁']
  have hB₁_card : B₁.ncard = b₁ := by
    rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hB₁']
  have hA₁_sub : ∀ x ∈ A₁, x ∈ N := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hB₁_sub : ∀ x ∈ B₁, x ∈ N := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hA₁B₁ : A₁ * B₁ = (N : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
      exact N.mul_mem (hA₁_sub u hu) (hB₁_sub v hv)
    · intro hx
      have hx' : (⟨x, hx⟩ : N) ∈ A₁' * B₁' := by rw [hAB₁']; exact Set.mem_univ _
      obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hx'
      refine Set.mem_mul.mpr ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, ?_⟩
      exact congrArg Subtype.val huv
  -- Pick one representative in G per coset in G ⧸ N
  let sec : G ⧸ N → G := fun q => Quotient.out q
  have hπ_sec : ∀ q : G ⧸ N, π (sec q) = q := fun q => QuotientGroup.out_eq' q
  have hsec_inj : Function.Injective sec := Function.LeftInverse.injective hπ_sec
  let A₂ : Set G := sec '' A₂q
  let B₂ : Set G := sec '' B₂q
  have hA₂_card : A₂.ncard = a₂ := by
    rw [Set.ncard_image_of_injective _ hsec_inj, hA₂q]
  have hB₂_card : B₂.ncard = b₂ := by
    rw [Set.ncard_image_of_injective _ hsec_inj, hB₂q]
  -- Define A = A₂ * A₁ and B = B₁ * B₂
  refine ⟨A₂ * A₁, B₁ * B₂, ?_, ?_, ?_⟩
  · rw [ncard_mul_of_inj A₂ A₁, hA₂_card, hA₁_card, mul_comm, ← ha_eq]
    intro x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ hmul
    obtain ⟨q₁, _, rfl⟩ := hx₁
    obtain ⟨q₂, _, rfl⟩ := hx₂
    have hq : q₁ = q₂ := by
      have hπ := congrArg π hmul
      simp only [map_mul, hπ_sec] at hπ
      have hu₁' : π u₁ = 1 := (QuotientGroup.eq_one_iff u₁).mpr (hA₁_sub u₁ hu₁)
      have hu₂' : π u₂ = 1 := (QuotientGroup.eq_one_iff u₂).mpr (hA₁_sub u₂ hu₂)
      rwa [hu₁', hu₂', mul_one, mul_one] at hπ
    subst hq
    exact ⟨rfl, mul_left_cancel hmul⟩
  · rw [ncard_mul_of_inj B₁ B₂, hB₁_card, hB₂_card, ← hb_eq]
    intro v₁ hv₁ v₂ hv₂ y₁ hy₁ y₂ hy₂ hmul
    obtain ⟨q₁, _, rfl⟩ := hy₁
    obtain ⟨q₂, _, rfl⟩ := hy₂
    have hq : q₁ = q₂ := by
      have hπ := congrArg π hmul
      simp only [map_mul, hπ_sec] at hπ
      have hv₁' : π v₁ = 1 := (QuotientGroup.eq_one_iff v₁).mpr (hB₁_sub v₁ hv₁)
      have hv₂' : π v₂ = 1 := (QuotientGroup.eq_one_iff v₂).mpr (hB₁_sub v₂ hv₂)
      rwa [hv₁', hv₂', one_mul, one_mul] at hπ
    subst hq
    exact ⟨mul_right_cancel hmul, rfl⟩
  · ext g
    simp only [Set.mem_univ, iff_true]
    have hπg : π g ∈ A₂q * B₂q := by rw [hAB₂q]; exact Set.mem_univ _
    obtain ⟨q₁, hq₁, q₂, hq₂, hqeq⟩ := Set.mem_mul.mp hπg
    let x := sec q₁
    let y := sec q₂
    have hker : x⁻¹ * g * y⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change π (x⁻¹ * g * y⁻¹) = 1
      rw [map_mul, map_mul, map_inv, map_inv, hπ_sec, hπ_sec, ← hqeq]
      group
    have hker_mul : x⁻¹ * g * y⁻¹ ∈ A₁ * B₁ := by rw [hA₁B₁]; exact hker
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hker_mul
    refine Set.mem_mul.mpr ⟨x * u, Set.mem_mul.mpr ⟨x, ⟨q₁, hq₁, rfl⟩, u, hu, rfl⟩,
      v * y, Set.mem_mul.mpr ⟨v, hv, y, ⟨q₂, hq₂, rfl⟩, rfl⟩, ?_⟩
    calc (x * u) * (v * y) = x * (u * v) * y := by group
      _ = x * (x⁻¹ * g * y⁻¹) * y := by rw [huv]
      _ = g := by group

/-- **Coset Factorization Lemma (Non-Normal Subgroups):**
If `H ≤ G` satisfies `HasGroupFactorization H` and `|G| = a * b` with `H.index ∣ a ∨ H.index ∣ b`,
then `G` admits a factorization `G = A * B` with `|A| = a` and `|B| = b`. -/
theorem exists_factorization_of_subgroup_index_dvd {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : HasGroupFactorization H)
    {a b : ℕ} (hab : Nat.card G = a * b) (hdvd : H.index ∣ a ∨ H.index ∣ b) :
    ∃ A B : Set G, A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ := by
  have hlag : Nat.card G = H.index * Nat.card H := by
    rw [mul_comm, Subgroup.card_mul_index H]
  have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, zero_mul] at hlag; exact (Nat.card_pos (α := G)).ne' hlag)
  -- Pick one representative in G per left coset in G ⧸ H
  let sec : G ⧸ H → G := fun q => Quotient.out q
  have hmk_sec : ∀ q : G ⧸ H, (sec q : G ⧸ H) = q := fun q => Quotient.out_eq q
  have hsec_inj : Function.Injective sec := Function.LeftInverse.injective hmk_sec
  let T : Set G := Set.range sec
  have hT_card : T.ncard = H.index := by
    dsimp only [T]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hsec_inj, Set.ncard_univ]
    rfl
  rcases hdvd with ⟨a', ha'⟩ | ⟨b', hb'⟩
  · -- Case 1: H.index ∣ a, i.e., a = H.index * a'
    have hH_card : Nat.card H = a' * b := by
      have h1 : H.index * Nat.card H = H.index * (a' * b) := by
        calc H.index * Nat.card H = Nat.card G := hlag.symm
          _ = a * b := hab
          _ = (H.index * a') * b := by rw [ha']
          _ = H.index * (a' * b) := by ring
      exact Nat.eq_of_mul_eq_mul_left hidx_pos h1
    obtain ⟨A₀', B₀', hA₀', hB₀', hAB₀'⟩ := hH a' b hH_card
    let A₀ : Set G := ((↑) : H → G) '' A₀'
    let B₀ : Set G := ((↑) : H → G) '' B₀'
    have hA₀_card : A₀.ncard = a' := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hA₀']
    have hB₀_card : B₀.ncard = b := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hB₀']
    have hA₀_sub : ∀ x ∈ A₀, x ∈ H := by rintro _ ⟨u, _, rfl⟩; exact u.2
    have hA₀B₀ : A₀ * B₀ = (H : Set G) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
        obtain ⟨u', _, rfl⟩ := hu
        obtain ⟨v', _, rfl⟩ := hv
        exact H.mul_mem u'.2 v'.2
      · intro hx
        have hx' : (⟨x, hx⟩ : H) ∈ A₀' * B₀' := by rw [hAB₀']; exact Set.mem_univ _
        obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hx'
        exact Set.mem_mul.mpr ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, congrArg Subtype.val huv⟩
    refine ⟨T * A₀, B₀, ?_, hB₀_card, ?_⟩
    · rw [ncard_mul_of_inj T A₀, hT_card, hA₀_card, ← ha']
      intro t₁ ht₁ t₂ ht₂ u₁ hu₁ u₂ hu₂ hmul
      obtain ⟨q₁, rfl⟩ := ht₁
      obtain ⟨q₂, rfl⟩ := ht₂
      have hq : q₁ = q₂ := by
        have hrel : (sec q₁)⁻¹ * sec q₂ ∈ H := by
          have : (sec q₁)⁻¹ * sec q₂ = u₁ * u₂⁻¹ := by
            calc (sec q₁)⁻¹ * sec q₂ = (sec q₁)⁻¹ * (sec q₂ * u₂) * u₂⁻¹ := by group
              _ = (sec q₁)⁻¹ * (sec q₁ * u₁) * u₂⁻¹ := by rw [← hmul]
              _ = u₁ * u₂⁻¹ := by group
          rw [this]
          exact H.mul_mem (hA₀_sub u₁ hu₁) (H.inv_mem (hA₀_sub u₂ hu₂))
        have hcos : (sec q₁ : G ⧸ H) = (sec q₂ : G ⧸ H) :=
          QuotientGroup.eq.mpr hrel
        rwa [hmk_sec, hmk_sec] at hcos
      subst hq
      exact ⟨rfl, mul_left_cancel hmul⟩
    · ext g
      simp only [Set.mem_univ, iff_true]
      let q : G ⧸ H := (g : G ⧸ H)
      have hmem : (sec q)⁻¹ * g ∈ H := QuotientGroup.eq.mp (hmk_sec q)
      have hmul : (sec q)⁻¹ * g ∈ A₀ * B₀ := by rw [hA₀B₀]; exact hmem
      obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hmul
      refine Set.mem_mul.mpr ⟨sec q * u, Set.mem_mul.mpr ⟨sec q, ⟨q, rfl⟩, u, hu, rfl⟩, v, hv, ?_⟩
      calc (sec q * u) * v = sec q * (u * v) := mul_assoc _ _ _
        _ = sec q * ((sec q)⁻¹ * g) := by rw [huv]
        _ = g := mul_inv_cancel_left _ _
  · -- Case 2: H.index ∣ b, i.e., b = H.index * b' (use right coset reps R = T⁻¹!)
    have hH_card : Nat.card H = a * b' := by
      have h1 : H.index * Nat.card H = H.index * (a * b') := by
        calc H.index * Nat.card H = Nat.card G := hlag.symm
          _ = a * b := hab
          _ = a * (H.index * b') := by rw [hb']
          _ = H.index * (a * b') := by ring
      exact Nat.eq_of_mul_eq_mul_left hidx_pos h1
    obtain ⟨A₀', B₀', hA₀', hB₀', hAB₀'⟩ := hH a b' hH_card
    let A₀ : Set G := ((↑) : H → G) '' A₀'
    let B₀ : Set G := ((↑) : H → G) '' B₀'
    have hA₀_card : A₀.ncard = a := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hA₀']
    have hB₀_card : B₀.ncard = b' := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hB₀']
    have hB₀_sub : ∀ x ∈ B₀, x ∈ H := by rintro _ ⟨u, _, rfl⟩; exact u.2
    have hA₀B₀ : A₀ * B₀ = (H : Set G) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
        obtain ⟨u', _, rfl⟩ := hu
        obtain ⟨v', _, rfl⟩ := hv
        exact H.mul_mem u'.2 v'.2
      · intro hx
        have hx' : (⟨x, hx⟩ : H) ∈ A₀' * B₀' := by rw [hAB₀']; exact Set.mem_univ _
        obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hx'
        exact Set.mem_mul.mpr ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, congrArg Subtype.val huv⟩
    let rsec : G ⧸ H → G := fun q => (sec q)⁻¹
    have hrsec_inj : Function.Injective rsec := inv_injective.comp hsec_inj
    let R : Set G := Set.range rsec
    have hR_card : R.ncard = H.index := by
      dsimp only [R]
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hrsec_inj, Set.ncard_univ]
      rfl
    refine ⟨A₀, B₀ * R, hA₀_card, ?_, ?_⟩
    · rw [ncard_mul_of_inj B₀ R, hB₀_card, hR_card, mul_comm, ← hb']
      intro v₁ hv₁ v₂ hv₂ r₁ hr₁ r₂ hr₂ hmul
      obtain ⟨q₁, rfl⟩ := hr₁
      obtain ⟨q₂, rfl⟩ := hr₂
      have hq : q₁ = q₂ := by
        have hrel : (sec q₁)⁻¹ * sec q₂ ∈ H := by
          have : (sec q₁)⁻¹ * sec q₂ = v₁⁻¹ * v₂ := by
            calc (sec q₁)⁻¹ * sec q₂ = v₁⁻¹ * (v₁ * (sec q₁)⁻¹) * sec q₂ := by group
              _ = v₁⁻¹ * (v₂ * (sec q₂)⁻¹) * sec q₂ := by rw [hmul]
              _ = v₁⁻¹ * v₂ := by group
          rw [this]
          exact H.mul_mem (H.inv_mem (hB₀_sub v₁ hv₁)) (hB₀_sub v₂ hv₂)
        have hcos : (sec q₁ : G ⧸ H) = (sec q₂ : G ⧸ H) :=
          QuotientGroup.eq.mpr hrel
        rwa [hmk_sec, hmk_sec] at hcos
      subst hq
      exact ⟨mul_right_cancel hmul, rfl⟩
    · ext g
      simp only [Set.mem_univ, iff_true]
      let q : G ⧸ H := ((g⁻¹ : G) : G ⧸ H)
      have hmem' : (sec q)⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp (hmk_sec q)
      have hmem : g * sec q ∈ H := by
        have := H.inv_mem hmem'
        simpa [mul_inv_rev] using this
      have hmul : g * sec q ∈ A₀ * B₀ := by rw [hA₀B₀]; exact hmem
      obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hmul
      refine Set.mem_mul.mpr ⟨u, hu, v * rsec q, Set.mem_mul.mpr ⟨v, hv, rsec q, ⟨q, rfl⟩, rfl⟩, ?_⟩
      calc u * (v * rsec q) = (u * v) * (sec q)⁻¹ := (mul_assoc _ _ _).symm
        _ = (g * sec q) * (sec q)⁻¹ := by rw [huv]
        _ = g := mul_inv_cancel_right _ _

/-- **Prime-Index Subgroup Closure Theorem (`[BGV20]/[Ho21]`):**
If `H ≤ G` has prime index `[G : H]` and `H` satisfies `HasGroupFactorization H`,
then `G` satisfies `HasGroupFactorization G`! -/
theorem hasGroupFactorization_of_prime_index {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hp : H.index.Prime) (hH : HasGroupFactorization H) :
    HasGroupFactorization G := by
  intro a b hab
  have hdvd : H.index ∣ a * b := by
    rw [← hab]
    exact ⟨Nat.card H, by rw [mul_comm, Subgroup.card_mul_index H]⟩
  exact exists_factorization_of_subgroup_index_dvd H hH hab (hp.dvd_mul.mp hdvd)

/-! ### Part 3: Certified Closure for All Finite Abelian and All Finite Solvable Groups -/

private lemma subsingleton_of_nat_card_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h

private lemma nontrivial_of_one_lt_nat_card {α : Type*} [Finite α] (h : 1 < Nat.card α) :
    Nontrivial α := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.one_lt_card_iff_nontrivial.mp h

private lemma one_lt_nat_card_of_nontrivial {α : Type*} [Finite α] [Nontrivial α] :
    1 < Nat.card α := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

/-- **All Finite Abelian Groups Satisfy Kourovka 20.37.** -/
theorem hasGroupFactorization_of_mul_comm_aux :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G],
      (∀ x y : G, x * y = y * x) → Nat.card G = n → HasGroupFactorization G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcomm hcard
    by_cases h1 : n ≤ 1
    · have : Subsingleton G := subsingleton_of_nat_card_le_one (hcard ▸ h1)
      exact hasGroupFactorization_of_subsingleton G
    · have : Nontrivial G := nontrivial_of_one_lt_nat_card (by omega : 1 < Nat.card G)
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      let N : Subgroup G := Subgroup.zpowers g
      have : N.Normal := ⟨fun x hx y => by
        rw [hcomm y x, mul_inv_cancel_right]; exact hx⟩
      have : IsCyclic N :=
        ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, fun ⟨x, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩⟩
      have hN : HasGroupFactorization N := hasGroupFactorization_of_isCyclic N
      have hN_gt : 1 < Nat.card N := by
        have : Nontrivial N := ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, 1, by
          intro h; exact hg (congrArg Subtype.val h)⟩⟩
        exact one_lt_nat_card_of_nontrivial
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        have hlag : Nat.card (G ⧸ N) * Nat.card N = n := by
          rw [← hcard]; exact (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm
        have hQ_pos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        nlinarith
      have hQ_comm : ∀ x y : G ⧸ N, x * y = y * x := by
        intro x y
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        show QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
        rw [hcomm]
      have hQ : HasGroupFactorization (G ⧸ N) := ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) hQ_comm rfl
      exact hasGroupFactorization_of_normal N hN hQ

/-- Direct version for any finite group with commutative multiplication. -/
theorem hasGroupFactorization_of_mul_comm (G : Type*) [Group G] [Finite G]
    (hcomm : ∀ x y : G, x * y = y * x) : HasGroupFactorization G :=
  hasGroupFactorization_of_mul_comm_aux (Nat.card G) G hcomm rfl

/-- Direct version for any finite commutative group. -/
theorem hasGroupFactorization_commGroup (G : Type*) [CommGroup G] [Finite G] :
    HasGroupFactorization G :=
  hasGroupFactorization_of_mul_comm G mul_comm

/-- **Major Certified Subclass Theorem: Every Finite Solvable Group Satisfies Kourovka 20.37!**
Covers all finite `p`-groups, nilpotent groups, abelian groups, dihedral groups, metacyclic
groups, supersolvable groups, `S_3`, `A_4`, `S_4`, and (by Feit–Thompson) all odd-order groups. -/
theorem hasGroupFactorization_of_isSolvable_aux :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → HasGroupFactorization G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hcard
    by_cases h1 : n ≤ 1
    · have : Subsingleton G := subsingleton_of_nat_card_le_one (hcard ▸ h1)
      exact hasGroupFactorization_of_subsingleton G
    · have : Nontrivial G := nontrivial_of_one_lt_nat_card (by omega : 1 < Nat.card G)
      let N : Subgroup G := commutator G
      have hN_ne_top : N ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial (G := G)).ne
      have hN_lt : Nat.card N < n := by
        have hlag : Nat.card (G ⧸ N) * Nat.card N = n := by
          rw [← hcard]; exact (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm
        have hQ_gt : 1 < Nat.card (G ⧸ N) := by
          have : Nontrivial (G ⧸ N) := by
            have hex : ∃ g : G, g ∉ N := by
              by_contra hall
              push Not at hall
              exact hN_ne_top (eq_top_iff.mpr fun g _ => hall g)
            obtain ⟨g, hg⟩ := hex
            refine ⟨⟨(g : G ⧸ N), 1, ?_⟩⟩
            intro heq
            exact hg ((QuotientGroup.eq_one_iff g).mp heq)
          exact one_lt_nat_card_of_nontrivial
        have hN_pos : 0 < Nat.card N := Nat.card_pos
        nlinarith
      have hN : HasGroupFactorization N := ih (Nat.card N) hN_lt N rfl
      have hQ_comm : ∀ x y : G ⧸ N, x * y = y * x := by
        intro x y
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        show QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
        rw [QuotientGroup.eq]
        have hcomm : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
          rw [commutatorElement_def]; group
        rw [hcomm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hQ : HasGroupFactorization (G ⧸ N) := hasGroupFactorization_of_mul_comm (G ⧸ N) hQ_comm
      exact hasGroupFactorization_of_normal N hN hQ

/-- Direct statement for any finite solvable group. -/
theorem hasGroupFactorization_of_isSolvable (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] :
    HasGroupFactorization G :=
  hasGroupFactorization_of_isSolvable_aux (Nat.card G) G rfl

/-! ### Part 4: Non-Solvable Extensions `A_5` and `S_5` via Prime-Index Subgroups -/

private lemma index_alternatingGroup_fin (n : ℕ) (hn : 2 ≤ n) :
    (alternatingGroup (Fin n)).index = 2 := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
      exact Equiv.Perm.sign_swap (by simp)
  have hker : (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).ker = alternatingGroup (Fin n) := rfl
  let e : (Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) ≃* ℤˣ :=
    QuotientGroup.quotientKerEquivOfSurjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) hsurj
  change Nat.card (Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) = 2
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  decide

private lemma card_alternatingGroup_fin (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have hS : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hidx : (alternatingGroup (Fin n)).index = 2 := index_alternatingGroup_fin n hn
  have hlag := Subgroup.card_mul_index (alternatingGroup (Fin n))
  rw [hidx, hS, mul_comm] at hlag
  exact hlag

/-- `A_4` is solvable (normal Klein 4-group `V_4` of index `3`), hence satisfies
`HasGroupFactorization`. -/
theorem hasGroupFactorization_alternating_four :
    HasGroupFactorization (alternatingGroup (Fin 4)) := by
  let N : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := { σ | σ * σ = 1 }
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        revert a b ha hb
        decide
      inv_mem' := fun {a} ha => by
        revert a ha
        decide }
  have : N.Normal := by
    constructor
    intro n hn g
    change (g * n * g⁻¹) * (g * n * g⁻¹) = 1
    have hnn : n * n = 1 := hn
    calc (g * n * g⁻¹) * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
      _ = g * 1 * g⁻¹ := by rw [hnn]
      _ = 1 := by group
  have hN_comm : ∀ x y : N, x * y = y * x := by
    intro x y
    apply Subtype.ext
    have hx : x.1 * x.1 = 1 := x.2
    have hy : y.1 * y.1 = 1 := y.2
    have hxy : (x.1 * y.1) * (x.1 * y.1) = 1 := N.mul_mem hx hy
    have hxinv : x.1⁻¹ = x.1 := inv_eq_of_mul_eq_one_right hx
    have hyinv : y.1⁻¹ = y.1 := inv_eq_of_mul_eq_one_right hy
    have hxyinv : (x.1 * y.1)⁻¹ = x.1 * y.1 := inv_eq_of_mul_eq_one_right hxy
    calc x.1 * y.1 = (x.1 * y.1)⁻¹ := hxyinv.symm
      _ = y.1⁻¹ * x.1⁻¹ := mul_inv_rev x.1 y.1
      _ = y.1 * x.1 := by rw [hxinv, hyinv]
  have hQ_card : Nat.card (alternatingGroup (Fin 4) ⧸ N) = 3 := by
    have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      have h := card_alternatingGroup_fin 4 (by decide)
      have h4 : (4 : ℕ).factorial = 24 := by decide
      omega
    have hN4 : Nat.card N = 4 := by
      let eN : N ≃ { σ : alternatingGroup (Fin 4) // σ * σ = 1 } := Equiv.refl _
      rw [Nat.card_congr eN, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hA4, hN4] at hlag
    omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclic (alternatingGroup (Fin 4) ⧸ N) :=
    isCyclic_of_prime_card (p := 3) hQ_card
  exact hasGroupFactorization_of_normal N
    (hasGroupFactorization_of_mul_comm N hN_comm)
    (hasGroupFactorization_of_isCyclic (alternatingGroup (Fin 4) ⧸ N))

/-- **First Non-Solvable Simple Group `A_5` Satisfies Kourovka 20.37**
via its index-5 (`5` prime!) point-stabilizer subgroup `Stab(0) ≅ A_4`! -/
theorem hasGroupFactorization_alternating_five :
    HasGroupFactorization (alternatingGroup (Fin 5)) := by
  let H : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := { σ | σ.1 0 = 0 }
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        change (a.1 * b.1) 0 = 0
        have ha' : a.1 0 = 0 := ha
        have hb' : b.1 0 = 0 := hb
        simp [Equiv.Perm.mul_apply, ha', hb']
      inv_mem' := fun {a} ha => by
        change a.1⁻¹ 0 = 0
        have ha' : a.1 0 = 0 := ha
        exact a.1.injective (by simp [ha']) }
  have hA4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have h := card_alternatingGroup_fin 4 (by decide)
    have h4 : (4 : ℕ).factorial = 24 := by decide
    omega
  have hA5_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h := card_alternatingGroup_fin 5 (by decide)
    have h5 : (5 : ℕ).factorial = 120 := by decide
    omega
  -- Explicit isomorphism A_4 ≃* H via `Fin.succEmb 4` embedding on `{1, 2, 3, 4}`!
  let emb : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 5) :=
    Equiv.Perm.viaEmbeddingHom (Fin.succEmb 4)
  have hemb_zero : ∀ σ : Equiv.Perm (Fin 4), emb σ 0 = 0 := fun σ => by
    apply Equiv.Perm.viaEmbedding_apply_of_notMem
    intro ⟨i, hi⟩
    exact Fin.succ_ne_zero i hi
  have hemb_sign : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign (emb σ) = Equiv.Perm.sign σ := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      have hswap : emb (Equiv.swap x y) = Equiv.swap (Fin.succEmb 4 x) (Fin.succEmb 4 y) := by
        apply Equiv.Perm.ext
        intro z
        by_cases hz : z ∈ Set.range (Fin.succEmb 4)
        · obtain ⟨i, rfl⟩ := hz
          simp only [emb, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
          by_cases hix : i = x
          · subst hix; simp
          · by_cases hiy : i = y
            · subst hiy; simp
            · rw [Equiv.swap_apply_of_ne_of_ne hix hiy,
                Equiv.swap_apply_of_ne_of_ne (fun h => hix ((Fin.succEmb 4).injective h))
                  (fun h => hiy ((Fin.succEmb 4).injective h))]
        · rw [Equiv.Perm.viaEmbeddingHom_apply,
            Equiv.Perm.viaEmbedding_apply_of_notMem (Equiv.swap x y) (Fin.succEmb 4) z hz]
          rw [Equiv.swap_apply_of_ne_of_ne (fun h => hz ⟨x, h.symm⟩) (fun h => hz ⟨y, h.symm⟩)]
      rw [hswap, Equiv.Perm.sign_swap hxy,
        Equiv.Perm.sign_swap (fun h => hxy ((Fin.succEmb 4).injective h))]
  let φ : alternatingGroup (Fin 4) →* H :=
    { toFun := fun σ => ⟨⟨emb σ.1, by
        rw [Equiv.Perm.mem_alternatingGroup, hemb_sign]
        exact Equiv.Perm.mem_alternatingGroup.mp σ.2⟩, hemb_zero σ.1⟩
      map_one' := by ext x; simp [emb]
      map_mul' := fun a b => by ext x; simp [emb] }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro i
    have hval := congrArg (fun x : H => x.1.1 (Fin.succEmb 4 i)) hab
    change emb a.1 (Fin.succEmb 4 i) = emb b.1 (Fin.succEmb 4 i) at hval
    simp only [emb, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply] at hval
    exact (Fin.succEmb 4).injective hval
  have hφ_surj : Function.Surjective φ := by
    intro ⟨⟨τ, hτ_alt⟩, hτ0⟩
    have hτ0' : τ 0 = 0 := hτ0
    have hτ_pos : ∀ i : Fin 4, τ (Fin.succ i) ≠ 0 := fun i h => by
      have : Fin.succ i = 0 := τ.injective (h.trans hτ0'.symm)
      exact Fin.succ_ne_zero i this
    let σfun : Fin 4 → Fin 4 := fun i => (τ i.succ).pred (hτ_pos i)
    let σinv : Fin 4 → Fin 4 := fun i => (τ⁻¹ i.succ).pred (fun h => by
      have : i.succ = 0 := τ⁻¹.injective (h.trans (by exact τ.injective (by simp [hτ0'])))
      exact Fin.succ_ne_zero i this)
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := σfun
        invFun := σinv
        left_inv := fun i => by
          apply Fin.succ_injective
          simp [σfun, σinv]
        right_inv := fun i => by
          apply Fin.succ_injective
          simp [σfun, σinv] }
    have hemb_eq : emb σ = τ := by
      apply Equiv.Perm.ext
      intro z
      refine Fin.cases ?_ (fun i => ?_) z
      · rw [hemb_zero, hτ0']
      · change emb σ (Fin.succEmb 4 i) = τ i.succ
        rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
        simp [σ, σfun]
    have hσ_alt : σ ∈ alternatingGroup (Fin 4) := by
      rw [Equiv.Perm.mem_alternatingGroup, ← hemb_sign, hemb_eq]
      exact Equiv.Perm.mem_alternatingGroup.mp hτ_alt
    refine ⟨⟨σ, hσ_alt⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext; exact hemb_eq
  let e : alternatingGroup (Fin 4) ≃* H := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hH_card : Nat.card H = 12 := by
    rw [← Nat.card_congr e.toEquiv, hA4_card]
  have hidx : H.index = 5 := by
    have hlag := Subgroup.card_mul_index H
    rw [hH_card, hA5_card] at hlag
    omega
  have hH : HasGroupFactorization H :=
    hasGroupFactorization_of_mulEquiv e hasGroupFactorization_alternating_four
  exact hasGroupFactorization_of_prime_index H (by rw [hidx]; decide) hH

/-- **`S_5` Satisfies Kourovka 20.37** via its index-2 subgroup `A_5`. -/
theorem hasGroupFactorization_symmetric_five :
    HasGroupFactorization (Equiv.Perm (Fin 5)) := by
  have hidx : (alternatingGroup (Fin 5)).index = 2 := index_alternatingGroup_fin 5 (by decide)
  exact hasGroupFactorization_of_prime_index (alternatingGroup (Fin 5))
    (by rw [hidx]; decide) hasGroupFactorization_alternating_five

/-! ### Part 5: Exact `[BGV20]/[Ho21]` Minimal Counterexample Theorem -/

/-- **Complete Minimal Counterexample Characterization (`[BGV20]/[Ho21]`):**
If `G` is a minimal-order finite group failing `HasGroupFactorization G` (i.e., every finite
group `K : Type u` of strictly smaller order satisfies `HasGroupFactorization K`), then:
1. `G` is a **simple group** (`IsSimpleGroup G`),
2. `G` is **non-abelian** (`∃ x y : G, x * y ≠ y * x`), and
3. `G` has **no subgroup of prime index** (`∀ H : Subgroup G, ¬ H.index.Prime`). -/
theorem minimal_counterexample_isSimple_no_prime_index.{u}
    (G : Type u) [Group G] [Finite G]
    (hfail : ¬ HasGroupFactorization G)
    (hmin : ∀ (K : Type u) [Group K] [Finite K], Nat.card K < Nat.card G → HasGroupFactorization K) :
    IsSimpleGroup G ∧ (∃ x y : G, x * y ≠ y * x) ∧ (∀ H : Subgroup G, ¬ H.index.Prime) := by
  have hG_gt1 : 1 < Nat.card G := by
    by_contra hle
    have : Subsingleton G := subsingleton_of_nat_card_le_one (by omega)
    exact hfail (hasGroupFactorization_of_subsingleton G)
  have : Nontrivial G := nontrivial_of_one_lt_nat_card hG_gt1
  have hsimple : IsSimpleGroup G := by
    refine ⟨fun N hN => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hN_bot, hN_top⟩ := hne
    have hN_gt1 : 1 < Nat.card N := by
      have hex : ∃ g ∈ N, g ≠ 1 := by
        by_contra hall; push Not at hall
        exact hN_bot (eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hall g hg))
      obtain ⟨g, hgN, hg1⟩ := hex
      have : Nontrivial N := ⟨⟨⟨g, hgN⟩, 1, fun h => hg1 (congrArg Subtype.val h)⟩⟩
      exact one_lt_nat_card_of_nontrivial
    have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
      have hex : ∃ g : G, g ∉ N := by
        by_contra hall; push Not at hall
        exact hN_top (eq_top_iff.mpr fun g _ => hall g)
      obtain ⟨g, hg⟩ := hex
      have : Nontrivial (G ⧸ N) := ⟨⟨(g : G ⧸ N), 1,
        fun heq => hg ((QuotientGroup.eq_one_iff g).mp heq)⟩⟩
      exact one_lt_nat_card_of_nontrivial
    have hlag : Nat.card (G ⧸ N) * Nat.card N = Nat.card G :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm
    have hN_lt : Nat.card N < Nat.card G := by nlinarith
    have hQ_lt : Nat.card (G ⧸ N) < Nat.card G := by nlinarith
    exact hfail (hasGroupFactorization_of_normal N (hmin N hN_lt) (hmin (G ⧸ N) hQ_lt))
  have hnonab : ∃ x y : G, x * y ≠ y * x := by
    by_contra hall
    push Not at hall
    exact hfail (hasGroupFactorization_of_mul_comm G hall)
  have hno_prime_idx : ∀ H : Subgroup G, ¬ H.index.Prime := by
    intro H hp
    have hlag : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
    have hH_pos : 0 < Nat.card H := Nat.card_pos
    have hp2 : 2 ≤ H.index := hp.two_le
    have hH_lt : Nat.card H < Nat.card G := by nlinarith
    exact hfail (hasGroupFactorization_of_prime_index H hp (hmin H hH_lt))
  exact ⟨hsimple, hnonab, hno_prime_idx⟩

/-- **Existence of Minimal Counterexample Formulation:**
If `kourovka_20_37` fails, there exists a finite non-abelian simple group with no subgroup of
prime index that fails `HasGroupFactorization`. -/
theorem exists_simple_no_prime_index_of_not_kourovka_20_37
    (hnot : ¬ ∀ (G : Type) (_ : Group G), Finite G → HasGroupFactorization G) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ HasGroupFactorization G ∧
      IsSimpleGroup G ∧ (∃ x y : G, x * y ≠ y * x) ∧ (∀ H : Subgroup G, ¬ H.index.Prime) := by
  classical
  have hex : ∃ n : ℕ, ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = n ∧
      ¬ HasGroupFactorization G := by
    push Not at hnot
    obtain ⟨G, hGrp, hFin, hFail⟩ := hnot
    exact ⟨Nat.card G, G, hGrp, hFin, rfl, hFail⟩
  let n₀ := Nat.find hex
  obtain ⟨G, hGrp, hFin, hcard, hFail⟩ := Nat.find_spec hex
  have hmin : ∀ (K : Type) [Group K] [Finite K], Nat.card K < Nat.card G → HasGroupFactorization K := by
    intro K _ _ hlt
    by_contra hKfail
    have hge : n₀ ≤ Nat.card K := Nat.find_min' hex ⟨K, inferInstance, inferInstance, rfl, hKfail⟩
    omega
  obtain ⟨hS, hNA, hNP⟩ := minimal_counterexample_isSimple_no_prime_index G hFail hmin
  exact ⟨G, hGrp, hFin, hFail, hS, hNA, hNP⟩

#print axioms hasGroupFactorization_of_isCyclic
#print axioms hasGroupFactorization_of_normal
#print axioms hasGroupFactorization_of_prime_index
#print axioms hasGroupFactorization_commGroup
#print axioms hasGroupFactorization_of_isSolvable
#print axioms hasGroupFactorization_alternating_four
#print axioms hasGroupFactorization_alternating_five
#print axioms hasGroupFactorization_symmetric_five
#print axioms minimal_counterexample_isSimple_no_prime_index
#print axioms exists_simple_no_prime_index_of_not_kourovka_20_37

end Discoveries2026.Kourovka2037GroupFactorization
