import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group

/-!
# Structural Theory, Sharp Abelianization Thresholds, Infinite `p`-Group Families, and Complete Dihedral/Symmetric/Alternating Classifications for Kourovka Problem 21.114

This module develops a machine-checked structural, obstruction, and infinite-family theory for
**Kourovka Problem 21.114** (`FormalConjectures/Kourovka/21_114.lean`, `Kourovka.«21.114».kourovka_21_114`),
posed by Luca Sabatini in *The Kourovka Notebook: Unsolved Problems in Group Theory*
(21st ed., `arXiv:1401.0300v52`), Problem 21.114, building on:
* F. Lisi and L. Sabatini, *On groups with large verbal quotients*, J. Group Theory **27** (2024),
  no. 6, 1203–1217.

A finite group `G` is *weakly ab-maximal* (`IsWeaklyAbMaximal G`) if
`|H : [H, H]| ≤ |G : [G, G]|` for every subgroup `H ≤ G`. Kourovka Problem 21.114 asks whether
there exists a uniform integer `N` such that `derivedSeries G N = ⊥` for every finite weakly
ab-maximal group `G`. (Note: in Mathlib `v4.33.1`, the derived series lives in the root namespace
`_root_.derivedSeries`, which is the exact same definition later moved to `Subgroup.derivedSeries`
in post-`v4.33.1` Mathlib.)

## Epistemic Classification (Tier 2 Structural & Infinite-Family Theory; General Conjecture Open)

The general existence of a uniform derived-length bound `N` across all finite weakly ab-maximal
`p`-groups (`kourovka_21_114`) remains **strictly open**. Using pure kernel deductions in Lean
`4.33.1`, we establish `22` public theorems:

1. **Verbatim Alignment, Abelianization Identity & Isomorphism Invariance**
   (`kourovka21114_statement_align`, `abelianization_natCard_eq_commutator_index`,
   `isWeaklyAbMaximal_of_mulEquiv`).
2. **Commutative Resolution, Element-Order & Abelian-Subgroup Obstructions**
   (`isWeaklyAbMaximal_of_commGroup`, `orderOf_le_commutator_index`,
   `card_abelian_subgroup_le_commutator_index`).
3. **Complete Classification of Perfect & Finite Simple Groups**
   (`subsingleton_of_isWeaklyAbMaximal_of_perfect`,
   `isWeaklyAbMaximal_and_isSimpleGroup_iff_comm`).
4. **Quotient Closure Modulo `K ≤ [G, G]` & Exact Coprime Direct Product Equivalence**
   (`isWeaklyAbMaximal_quotient_of_le_commutator`, `isWeaklyAbMaximal_prod_of_coprime`).
5. **Finite `p`-Group Abelianization Lower Bound & Exact Sharp Non-Abelian Threshold `[G : G'] = 4`**
   (`p_sq_le_commutator_index_of_isPGroup`, `commutator_eq_bot_of_commutator_index_eq_two`,
   `commutator_eq_bot_of_commutator_index_eq_three`,
   `commutator_eq_bot_of_commutator_index_le_three`): proves unconditionally (without assuming
   solvability or nilpotency) that every finite weakly ab-maximal group with `[G : [G, G]] ≤ 3`
   is abelian, using Sylow `2`-subgroups and Cayley's regular permutation sign homomorphism.
6. **Minimal-Prime-Commutator Criterion, Infinite `HeisenbergMod p` Family, `D₈`, & Sharp `2 ≤ N` Bound**
   (`isWeaklyAbMaximal_of_commutator_card_le_minFac`,
   `isWeaklyAbMaximal_of_isPGroup_commutator_card_eq_prime`, `isWeaklyAbMaximal_heisenbergMod`,
   `isWeaklyAbMaximal_dihedral_four`, `two_le_of_kourovka21114_bound`).
7. **Complete Classifications of All Finite Dihedral, Symmetric, and Alternating Groups**
   (`isWeaklyAbMaximal_dihedral_iff`, `isWeaklyAbMaximal_perm_fin_iff`,
   `isWeaklyAbMaximal_alternatingGroup_iff`).
-/

namespace Kourovka.«21.114».Track13

open scoped commutatorElement

section VerbatimDefinitions

/-- A finite group `G` is weakly ab-maximal if `|H : [H, H]| ≤ |G : [G, G]|` for all `H ≤ G`.
Verbatim from `FormalConjectures/Kourovka/21_114.lean`. -/
def IsWeaklyAbMaximal (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, (commutator H).index ≤ (commutator G).index

/-- Verbatim statement of Kourovka Problem 21.114 (`FormalConjectures/Kourovka/21_114.lean`),
using Mathlib `v4.33.1`'s `_root_.derivedSeries`. -/
def Kourovka21114Conjecture : Prop :=
  ∃ N : ℕ, ∀ (G : Type) (_ : Group G), Finite G → IsWeaklyAbMaximal G →
    derivedSeries G N = ⊥

/-- Exact definitional alignment with the upstream open conjecture statement. -/
theorem kourovka21114_statement_align :
    Kourovka21114Conjecture =
      (∃ N : ℕ, ∀ (G : Type) (_ : Group G), Finite G → IsWeaklyAbMaximal G →
        derivedSeries G N = ⊥) :=
  rfl

end VerbatimDefinitions

section BasicStructure

/-- The cardinality of the abelianization of `G` equals the index of `commutator G`. -/
theorem abelianization_natCard_eq_commutator_index (G : Type*) [Group G] :
    Nat.card (Abelianization G) = (commutator G).index := by
  rfl

private lemma commutator_index_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (commutator G).index = (commutator H).index := by
  have hmap : (commutator G).map e.toMonoidHom = commutator H := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective, _root_.commutator_def]
  rw [← hmap, Subgroup.index_map_of_bijective e.bijective]

/-- Invariance of `IsWeaklyAbMaximal` under group isomorphism `G ≃* H`. -/
theorem isWeaklyAbMaximal_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsWeaklyAbMaximal G) : IsWeaklyAbMaximal H := by
  intro K
  let K0 : Subgroup G := K.comap e.toMonoidHom
  have hKe : K0 ≃* K :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp [K0]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (e.map_mul x.1 y.1) }
  rw [← commutator_index_eq_of_mulEquiv hKe, ← commutator_index_eq_of_mulEquiv e]
  exact hG K0

private lemma natCard_subgroup_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card H ≤ Nat.card G := by
  have hmul := Subgroup.index_mul_card H
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  calc
    Nat.card H = 1 * Nat.card H := (one_mul _).symm
    _ ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hpos
    _ = Nat.card G := hmul

private lemma natCard_bot_eq_one {G : Type*} [Group G] : Nat.card (⊥ : Subgroup G) = 1 := by
  let _ : Unique (⊥ : Subgroup G) :=
    { default := ⟨1, Subgroup.one_mem _⟩
      uniq := fun ⟨x, hx⟩ => Subtype.ext (Subgroup.mem_bot.mp hx) }
  exact Nat.card_unique

private lemma eq_bot_of_natCard_eq_one {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (h : Nat.card H = 1) : H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp h
  exact congrArg Subtype.val ((ha ⟨x, hx⟩).trans (ha ⟨1, H.one_mem⟩).symm)

/-- Every finite commutative group is weakly ab-maximal and has `derivedSeries G 1 = ⊥`. -/
theorem isWeaklyAbMaximal_of_commGroup {G : Type*} [CommGroup G] [Finite G] :
    IsWeaklyAbMaximal G ∧ derivedSeries G 1 = ⊥ := by
  have hcommG : commutator G = ⊥ := commutator_eq_bot (G := G)
  constructor
  · intro H
    rw [hcommG, Subgroup.index_bot]
    have hle : (commutator H).index ≤ Nat.card H := by
      have hmul := Subgroup.index_mul_card (commutator H)
      have hpos : 0 < Nat.card (commutator H) := Nat.card_pos
      exact Nat.le_of_mul_le_mul_right (by rw [hmul]; exact Nat.le_mul_of_pos_right _ hpos) hpos
    exact hle.trans (natCard_subgroup_le H)
  · rw [derivedSeries_one, hcommG]

/-- **Universal Abelian-Subgroup Obstruction:** In any finite weakly ab-maximal group `G`, every
commutative subgroup `H ≤ G` has cardinality at most `(commutator G).index`. -/
theorem card_abelian_subgroup_le_commutator_index {G : Type*} [Group G] [Finite G]
    (hG : IsWeaklyAbMaximal G) (H : Subgroup G) [IsMulCommutative H] :
    Nat.card H ≤ (commutator G).index := by
  have hcommH : commutator H = ⊥ := commutator_eq_bot (G := H)
  have h := hG H
  rwa [hcommH, Subgroup.index_bot] at h

/-- **Universal Element-Order Obstruction:** In any finite weakly ab-maximal group `G`, every
element `g : G` satisfies `orderOf g ≤ (commutator G).index`. -/
theorem orderOf_le_commutator_index {G : Type*} [Group G] [Finite G]
    (hG : IsWeaklyAbMaximal G) (g : G) :
    orderOf g ≤ (commutator G).index := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have h := card_abelian_subgroup_le_commutator_index hG (Subgroup.zpowers g)
  rw [Nat.card_eq_fintype_card, Fintype.card_zpowers] at h
  exact h

/-- **Perfect-Group Obstruction:** A finite perfect weakly ab-maximal group is trivial. -/
theorem subsingleton_of_isWeaklyAbMaximal_of_perfect {G : Type*} [Group G] [Finite G]
    (hG : IsWeaklyAbMaximal G) (hperf : commutator G = ⊤) : Subsingleton G := by
  refine ⟨fun x y => ?_⟩
  have hord : ∀ g : G, g = 1 := by
    intro g
    have hle := orderOf_le_commutator_index hG g
    rw [hperf, Subgroup.index_top] at hle
    have hpos : 0 < orderOf g := orderOf_pos g
    exact orderOf_eq_one_iff.mp (by omega)
  rw [hord x, hord y]

/-- **Complete Simple-Group Classification:** A finite simple group is weakly ab-maximal if and
only if it is commutative (cyclic of prime order). -/
theorem isWeaklyAbMaximal_and_isSimpleGroup_iff_comm {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] : IsWeaklyAbMaximal G ↔ IsMulCommutative G := by
  constructor
  · intro hG
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) inferInstance with hbot | htop
    · exact (commutator_eq_bot_iff (G := G)).mp hbot
    · have : Subsingleton G := subsingleton_of_isWeaklyAbMaximal_of_perfect hG htop
      exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · intro hcomm
    let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm.is_comm.comm }
    exact isWeaklyAbMaximal_of_commGroup.1

end BasicStructure

section QuotientAndCoprimeProducts

/-- **Quotient Closure Modulo `K ≤ [G, G]`:** If `G` is finite weakly ab-maximal and `K ◁ G`
satisfies `K ≤ commutator G`, then `G ⧸ K` is weakly ab-maximal. -/
theorem isWeaklyAbMaximal_quotient_of_le_commutator {G : Type*} [Group G] [Finite G]
    (hG : IsWeaklyAbMaximal G) (K : Subgroup G) [K.Normal] (hK : K ≤ commutator G) :
    IsWeaklyAbMaximal (G ⧸ K) := by
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hcommQ : commutator (G ⧸ K) = (commutator G).map π := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hsurj, _root_.commutator_def]
  have hidxG : (commutator (G ⧸ K)).index = (commutator G).index := by
    rw [hcommQ]
    exact (commutator G).index_map_eq hsurj (by rwa [QuotientGroup.ker_mk'])
  intro Q
  let H : Subgroup G := Q.comap π
  let φ : H →* Q :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := hsurj q
    exact ⟨⟨g, hq⟩, rfl⟩
  have hmapH : (commutator H).map φ = commutator Q := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hφ_surj, _root_.commutator_def]
  have hdvd : (commutator Q).index ∣ (commutator H).index := by
    rw [← hmapH]
    exact (commutator H).index_map_dvd hφ_surj
  have hpos : 0 < (commutator H).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [hidxG]
  exact (Nat.le_of_dvd hpos hdvd).trans (hG H)

private lemma exists_coprime_mul_mod_one {m n : ℕ} (hm : 0 < m) (hcop : m.Coprime n) :
    ∃ u : ℕ, (n * u) % m = 1 % m := by
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨0, by simp⟩
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    let un : (ZMod m)ˣ := ZMod.unitOfCoprime n hcop.symm
    refine ⟨(un⁻¹ : ZMod m).val, ?_⟩
    have h1 : ((n * (un⁻¹ : ZMod m).val : ℕ) : ZMod m) = (1 : ZMod m) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hcast : (n : ZMod m) = (un : ZMod m) := rfl
      rw [hcast]
      exact_mod_cast Units.mul_inv un
    exact (ZMod.natCast_eq_natCast_iff' _ _ m).mp (by simpa using h1)

private lemma subgroup_prod_eq_of_coprime {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcop : (Nat.card G).Coprime (Nat.card H)) (K : Subgroup (G × H)) :
    K = (K.map (MonoidHom.fst G H)).prod (K.map (MonoidHom.snd G H)) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  apply le_antisymm
  · rintro ⟨a, b⟩ hab
    exact ⟨⟨(a, b), hab, rfl⟩, ⟨(a, b), hab, rfl⟩⟩
  · rintro ⟨a, b⟩ ⟨⟨⟨a1, b1⟩, h1, ha1⟩, ⟨⟨a2, b2⟩, h2, hb2⟩⟩
    dsimp [MonoidHom.fst, MonoidHom.snd] at ha1 hb2
    subst ha1
    subst hb2
    have hm_pos : 0 < Nat.card G := Nat.card_pos
    have hn_pos : 0 < Nat.card H := Nat.card_pos
    obtain ⟨u, hu⟩ := exists_coprime_mul_mod_one hm_pos hcop
    obtain ⟨v, hv⟩ := exists_coprime_mul_mod_one hn_pos hcop.symm
    have hpowG : ∀ x : G, x ^ Nat.card G = 1 := fun x => by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one (x := x)
    have hpowH : ∀ y : H, y ^ Nat.card H = 1 := fun y => by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one (x := y)
    have hpow_mod_G : ∀ (x : G) (k : ℕ), x ^ k = x ^ (k % Nat.card G) := by
      intro x k
      conv_lhs => rw [← Nat.div_add_mod k (Nat.card G)]
      rw [pow_add, pow_mul, hpowG x, one_pow, one_mul]
    have hpow_mod_H : ∀ (y : H) (k : ℕ), y ^ k = y ^ (k % Nat.card H) := by
      intro y k
      conv_lhs => rw [← Nat.div_add_mod k (Nat.card H)]
      rw [pow_add, pow_mul, hpowH y, one_pow, one_mul]
    have ha_mem : (a1, (1 : H)) ∈ K := by
      have hp : (a1, b1) ^ (Nat.card H * u) ∈ K := K.pow_mem h1 (Nat.card H * u)
      have heq : (a1, b1) ^ (Nat.card H * u) = (a1, 1) := by
        apply Prod.ext
        · change a1 ^ (Nat.card H * u) = a1
          rw [hpow_mod_G, hu, ← hpow_mod_G, pow_one]
        · change b1 ^ (Nat.card H * u) = 1
          rw [pow_mul, hpowH b1, one_pow]
      rwa [heq] at hp
    have hb_mem : ((1 : G), b2) ∈ K := by
      have hp : (a2, b2) ^ (Nat.card G * v) ∈ K := K.pow_mem h2 (Nat.card G * v)
      have heq : (a2, b2) ^ (Nat.card G * v) = (1, b2) := by
        apply Prod.ext
        · change a2 ^ (Nat.card G * v) = 1
          rw [pow_mul, hpowG a2, one_pow]
        · change b2 ^ (Nat.card G * v) = b2
          rw [hpow_mod_H, hv, ← hpow_mod_H, pow_one]
      rwa [heq] at hp
    have hmul := K.mul_mem ha_mem hb_mem
    simpa using hmul

private lemma commutator_index_prod {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] :
    (commutator (G × H)).index = (commutator G).index * (commutator H).index := by
  have hcomm : commutator (G × H) = (commutator G).prod (commutator H) := by
    rw [_root_.commutator_def, _root_.commutator_def, _root_.commutator_def]
    rw [← Subgroup.top_prod_top (G := G) (N := H)]
    rw [Subgroup.commutator_prod_prod]
  have hcard : Nat.card (commutator (G × H)) =
      Nat.card (commutator G) * Nat.card (commutator H) := by
    rw [hcomm]
    let e : ((commutator G).prod (commutator H)) ≃ (commutator G × commutator H) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod]
  have h1 := Subgroup.index_mul_card (commutator (G × H))
  have h2 := Subgroup.index_mul_card (commutator G)
  have h3 := Subgroup.index_mul_card (commutator H)
  have hpos : 0 < Nat.card (commutator G) * Nat.card (commutator H) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (commutator (G × H)).index * (Nat.card (commutator G) * Nat.card (commutator H))
        = (commutator (G × H)).index * Nat.card (commutator (G × H)) := by rw [hcard]
    _ = Nat.card (G × H) := h1
    _ = Nat.card G * Nat.card H := Nat.card_prod G H
    _ = ((commutator G).index * Nat.card (commutator G)) *
          ((commutator H).index * Nat.card (commutator H)) := by rw [h2, h3]
    _ = ((commutator G).index * (commutator H).index) *
          (Nat.card (commutator G) * Nat.card (commutator H)) := by ring

/-- **Exact Coprime Direct Product Equivalence:** When `gcd(|G|, |H|) = 1`, `G × H` is weakly
ab-maximal if and only if both `G` and `H` are weakly ab-maximal. -/
theorem isWeaklyAbMaximal_prod_of_coprime {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcop : (Nat.card G).Coprime (Nat.card H)) :
    IsWeaklyAbMaximal (G × H) ↔ IsWeaklyAbMaximal G ∧ IsWeaklyAbMaximal H := by
  constructor
  · intro hGH
    constructor
    · intro A
      let K : Subgroup (G × H) := A.prod ⊤
      have hK_equiv : K ≃* (A × H) :=
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
          invFun := fun p => ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have hle := hGH K
      rw [commutator_index_eq_of_mulEquiv hK_equiv, commutator_index_prod,
        commutator_index_prod] at hle
      have hpos : 0 < (commutator H).index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      exact Nat.le_of_mul_le_mul_right hle hpos
    · intro B
      let K : Subgroup (G × H) := (⊤ : Subgroup G).prod B
      have hK_equiv : K ≃* (G × B) :=
        { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
          invFun := fun p => ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have hle := hGH K
      rw [commutator_index_eq_of_mulEquiv hK_equiv, commutator_index_prod,
        commutator_index_prod] at hle
      have hpos : 0 < (commutator G).index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      exact Nat.le_of_mul_le_mul_left hle hpos
  · rintro ⟨hG, hH⟩ K
    let A := K.map (MonoidHom.fst G H)
    let B := K.map (MonoidHom.snd G H)
    have hsplit : K = A.prod B := subgroup_prod_eq_of_coprime hcop K
    have hmem_ab : ∀ x : K, x.1 ∈ A.prod B := fun x => by
      rw [← hsplit]
      exact x.2
    have hK_equiv : K ≃* (A × B) :=
      { toFun := fun x => (⟨x.1.1, (hmem_ab x).1⟩, ⟨x.1.2, (hmem_ab x).2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), by rw [hsplit]; exact ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    rw [commutator_index_eq_of_mulEquiv hK_equiv, commutator_index_prod, commutator_index_prod]
    exact Nat.mul_le_mul (hG A) (hH B)

end QuotientAndCoprimeProducts

section PGroupAndSharpThreshold

private lemma isMulCommutative_of_quotient_center_cyclic {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) : IsMulCommutative G := by
  obtain ⟨q, hq⟩ := hcyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a, ha⟩ := hq (QuotientGroup.mk x)
  obtain ⟨b, hb⟩ := hq (QuotientGroup.mk y)
  have hxa : g ^ a * x⁻¹ ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_zpow]
    dsimp only at ha
    rw [ha, mul_inv_cancel]
  have hyb : g ^ b * y⁻¹ ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_zpow]
    dsimp only at hb
    rw [hb, mul_inv_cancel]
  let z₁ : G := (g ^ a * x⁻¹)⁻¹
  let z₂ : G := (g ^ b * y⁻¹)⁻¹
  have hz₁ : z₁ ∈ Subgroup.center G := Subgroup.inv_mem _ hxa
  have hz₂ : z₂ ∈ Subgroup.center G := Subgroup.inv_mem _ hyb
  have hx_eq : x = z₁ * g ^ a := by dsimp [z₁]; group
  have hy_eq : y = z₂ * g ^ b := by dsimp [z₂]; group
  have hc1 : ∀ u, z₁ * u = u * z₁ := fun u => (Subgroup.mem_center_iff.mp hz₁ u).symm
  have hc2 : ∀ u, z₂ * u = u * z₂ := fun u => (Subgroup.mem_center_iff.mp hz₂ u).symm
  rw [hx_eq, hy_eq]
  calc
    (z₁ * g ^ a) * (z₂ * g ^ b) = z₁ * (g ^ a * z₂) * g ^ b := by group
    _ = z₁ * (z₂ * g ^ a) * g ^ b := by rw [← hc2 (g ^ a)]
    _ = (z₁ * z₂) * (g ^ a * g ^ b) := by group
    _ = (z₂ * z₁) * (g ^ b * g ^ a) := by rw [hc1 z₂, ← zpow_add, add_comm, zpow_add]
    _ = z₂ * (z₁ * g ^ b) * g ^ a := by group
    _ = z₂ * (g ^ b * z₁) * g ^ a := by rw [hc1 (g ^ b)]
    _ = (z₂ * g ^ b) * (z₁ * g ^ a) := by group

private lemma isMulCommutative_of_isNilpotent_of_quotient_commutator_cyclic
    {G : Type*} [Group G] [Group.IsNilpotent G]
    (hcyc : IsCyclic (G ⧸ commutator G)) : IsMulCommutative G := by
  have hcomm_bot : commutator G = ⊥ := by
    by_contra hne
    let K : Subgroup G := commutator G
    let M : Subgroup G := ⁅K, (⊤ : Subgroup G)⁆
    let π : G →* G ⧸ M := QuotientGroup.mk' M
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective M
    have hQ_comm : commutator (G ⧸ M) = K.map π := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hsurj, _root_.commutator_def]
    have hQ_comm_le_center : commutator (G ⧸ M) ≤ Subgroup.center (G ⧸ M) := by
      intro q hq
      rw [Subgroup.mem_center_iff]
      intro r
      obtain ⟨x, hxK, rfl⟩ := by
        rw [hQ_comm] at hq
        exact hq
      obtain ⟨y, rfl⟩ := hsurj r
      have hcomm_mem : ⁅x, y⁆ ∈ M := Subgroup.commutator_mem_commutator hxK (Subgroup.mem_top y)
      have h1 : π ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm_mem
      rw [map_commutatorElement] at h1
      exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    let ψ : G →* (G ⧸ M) ⧸ Subgroup.center (G ⧸ M) :=
      (QuotientGroup.mk' (Subgroup.center (G ⧸ M))).comp π
    have hψ_surj : Function.Surjective ψ :=
      (QuotientGroup.mk'_surjective _).comp hsurj
    have hK_le_ker : K ≤ ψ.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (π x) = 1
      rw [QuotientGroup.eq_one_iff]
      apply hQ_comm_le_center
      rw [hQ_comm]
      exact ⟨x, hx, rfl⟩
    let liftψ : (G ⧸ K) →* (G ⧸ M) ⧸ Subgroup.center (G ⧸ M) :=
      QuotientGroup.lift K ψ hK_le_ker
    have hlift_surj : Function.Surjective liftψ := by
      intro z
      obtain ⟨g, rfl⟩ := hψ_surj z
      exact ⟨QuotientGroup.mk g, rfl⟩
    have hQ_cyc : IsCyclic ((G ⧸ M) ⧸ Subgroup.center (G ⧸ M)) :=
      isCyclic_of_surjective liftψ hlift_surj
    have hQ_ab : IsMulCommutative (G ⧸ M) :=
      isMulCommutative_of_quotient_center_cyclic hQ_cyc
    have hK_le_M : K ≤ M :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := M)).mp hQ_ab
    have hle_lcs : ∀ n : ℕ, K ≤ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (n + 1) := by
      intro n
      induction n with
      | zero =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        exact le_of_eq (_root_.commutator_def G)
      | succ k ih =>
        rw [Subgroup.lowerCentralSeries_succ]
        exact hK_le_M.trans (Subgroup.commutator_mono ih le_rfl)
    obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
    have hbot : K ≤ ⊥ := by
      have hanti : Subgroup.lowerCentralSeries (⊤ : Subgroup G) (m + 1) ≤
          Subgroup.lowerCentralSeries (⊤ : Subgroup G) m :=
        Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_succ m)
      rw [hm] at hanti
      exact (hle_lcs m).trans hanti
    exact hne (le_bot_iff.mp hbot)
  exact (commutator_eq_bot_iff (G := G)).mp hcomm_bot

/-- **Finite `p`-Group Abelianization Lower Bound:** Every finite `p`-group `G` of order at least
`p ^ 2` satisfies `p ^ 2 ≤ (commutator G).index`. -/
theorem p_sq_le_commutator_index_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hP : IsPGroup p G) (hcard : p ^ 2 ≤ Nat.card G) :
    p ^ 2 ≤ (commutator G).index := by
  have : Group.IsNilpotent G := hP.isNilpotent
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hdvd : (commutator G).index ∣ p ^ k := by
    rw [← hk]
    exact (commutator G).index_dvd_card
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  by_contra hlt
  have hr_lt : r < 2 := by
    by_contra hr2
    have hle : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [← hr] at hle
    exact hlt hle
  interval_cases r
  · simp only [pow_zero] at hr
    have htop : commutator G = ⊤ := Subgroup.index_eq_one.mp hr
    have hcyc : IsCyclic (G ⧸ commutator G) := by
      refine ⟨1, fun q => ⟨0, ?_⟩⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change (1 : G ⧸ commutator G) ^ (0 : ℤ) = QuotientGroup.mk g
      rw [zpow_zero]
      exact ((QuotientGroup.eq_one_iff g).mpr (htop ▸ Subgroup.mem_top g)).symm
    have : IsMulCommutative G := isMulCommutative_of_isNilpotent_of_quotient_commutator_cyclic hcyc
    have hbot : commutator G = ⊥ := commutator_eq_bot (G := G)
    rw [hbot, Subgroup.index_bot] at hr
    have hp2 : 2 ≤ p ^ 2 := by
      have := hp.out.two_le
      nlinarith
    omega
  · have hidxp : (commutator G).index = p := by simpa using hr
    have hcardQ : Nat.card (G ⧸ commutator G) = p := hidxp
    have hcyc : IsCyclic (G ⧸ commutator G) := isCyclic_of_prime_card hcardQ
    have : IsMulCommutative G := isMulCommutative_of_isNilpotent_of_quotient_commutator_cyclic hcyc
    have hbot : commutator G = ⊥ := commutator_eq_bot (G := G)
    rw [hbot, Subgroup.index_bot] at hidxp
    have hp_lt : p < p ^ 2 := by
      have := hp.out.two_le
      nlinarith
    omega

/-- **Unconditional Index-2 Rigidity:** Every finite weakly ab-maximal group with
`(commutator G).index = 2` is abelian of order `2`. -/
theorem commutator_eq_bot_of_commutator_index_eq_two {G : Type*} [Group G] [Finite G]
    (hG : IsWeaklyAbMaximal G) (h2 : (commutator G).index = 2) :
    commutator G = ⊥ ∧ Nat.card G = 2 := by
  have hsq : ∀ g : G, g * g = 1 := by
    intro g
    have hle := orderOf_le_commutator_index hG g
    rw [h2] at hle
    have hpos : 0 < orderOf g := orderOf_pos g
    interval_cases hord : orderOf g
    · have hg1 : g = 1 := orderOf_eq_one_iff.mp hord
      simp [hg1]
    · have hpow := pow_orderOf_eq_one g
      rw [hord, pow_two] at hpow
      exact hpow
  have hcomm : IsMulCommutative G := by
    refine ⟨⟨fun a b => ?_⟩⟩
    have hinv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hsq x)
    calc
      a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv b, hinv a]
  have hbot : commutator G = ⊥ := commutator_eq_bot (G := G)
  refine ⟨hbot, ?_⟩
  rwa [hbot, Subgroup.index_bot] at h2

private lemma exists_index_two_of_involution_odd_half {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {t : G} (ht2 : orderOf t = 2) {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card G = 2 * m) :
    ∃ K : Subgroup G, K.index = 2 ∧ commutator G ≤ K := by
  classical
  let H : Subgroup G := Subgroup.zpowers t
  have hH_card : Fintype.card H = 2 := by
    rw [Fintype.card_zpowers, ht2]
  have ht_ne : t ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at ht2
    omega
  have ht_sq : t * t = 1 := by
    have := pow_orderOf_eq_one t
    rw [ht2, pow_two] at this
    exact this
  have hH_eq : ∀ x : H, x.1 = 1 ∨ x.1 = t := by
    intro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
    change x = 1 ∨ x = t
    rw [← hk]
    have hmod : t ^ k = t ^ (k % (2 : ℤ)) := by
      have hdiv : (2 : ℤ) * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
      conv_lhs => rw [← hdiv]
      rw [zpow_add, zpow_mul, zpow_two, ht_sq, one_zpow, one_mul]
    rw [hmod]
    have h0 : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg k (by decide)
    have h2 : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos k (by decide)
    interval_cases (k % (2 : ℤ))
    · left; simp
    · right; simp
  let φ : G →* Equiv.Perm G :=
    { toFun := fun g => Equiv.mulRight g⁻¹
      map_one' := by
        ext x
        simp
      map_mul' := fun g₁ g₂ => by
        ext x
        simp [Equiv.Perm.mul_apply, mul_assoc] }
  let sgn : G →* ℤˣ := Equiv.Perm.sign.comp φ
  let Q := G ⧸ H
  have hQ_card : Fintype.card Q = m := by
    have hmul : Fintype.card Q * Fintype.card H = Fintype.card G := by
      have h1 := Subgroup.index_mul_card H
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact h1
    rw [hH_card, hcard] at hmul
    omega
  let sec : Q → G := fun q => Quotient.out q
  have hsec : ∀ q : Q, QuotientGroup.mk (sec q) = q := fun q => Quotient.out_eq q
  have hqt : ∀ q : Q, QuotientGroup.mk (sec q * t) = q := by
    intro q
    conv_rhs => rw [← hsec q]
    apply QuotientGroup.eq.mpr
    have hinv : (sec q * t)⁻¹ * sec q = t⁻¹ := by group
    rw [hinv]
    exact H.inv_mem (Subgroup.mem_zpowers t)
  have hne_sec : ∀ q : Q, sec q * t ≠ sec q := by
    intro q heq
    exact ht_ne (mul_left_cancel (heq.trans (mul_one (sec q)).symm))
  have hdecomp : ∀ g : G, g ≠ sec (QuotientGroup.mk g) → g = sec (QuotientGroup.mk g) * t := by
    intro g hg
    have hmem : (sec (QuotientGroup.mk g))⁻¹ * g ∈ H :=
      QuotientGroup.eq.mp (hsec (QuotientGroup.mk g))
    rcases hH_eq ⟨_, hmem⟩ with h1 | ht_eq
    · exfalso
      apply hg
      have := congrArg (sec (QuotientGroup.mk g) * ·) h1
      simpa using this
    · have := congrArg (sec (QuotientGroup.mk g) * ·) ht_eq
      simpa using this
  let e : (Q × Fin 2) ≃ G :=
    { toFun := fun p => if p.2 = 0 then sec p.1 else sec p.1 * t
      invFun := fun g =>
        let q : Q := QuotientGroup.mk g
        if g = sec q then (q, 0) else (q, 1)
      left_inv := by
        rintro ⟨q, i⟩
        fin_cases i
        · simp [hsec q]
        · simp [hqt q, hne_sec q]
      right_inv := by
        intro g
        by_cases hg : g = sec (QuotientGroup.mk g)
        · dsimp only
          rw [if_pos hg]
          dsimp only
          rw [if_pos rfl]
          exact hg.symm
        · have hgt := hdecomp g hg
          dsimp only
          rw [if_neg hg]
          dsimp only
          rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
          exact hgt.symm }
  have hconj : e.permCongr (Equiv.prodCongrRight (fun _ : Q => Equiv.swap (0 : Fin 2) 1)) =
      φ t := by
    ext g
    have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht_sq
    change e (Equiv.prodCongrRight (fun _ : Q => Equiv.swap (0 : Fin 2) 1) (e.symm g)) = g * t⁻¹
    rw [ht_inv]
    by_cases hg : g = sec (QuotientGroup.mk g)
    · have he_symm : e.symm g = (QuotientGroup.mk g, (0 : Fin 2)) := by
        change (if g = sec (QuotientGroup.mk g) then (QuotientGroup.mk g, 0)
          else (QuotientGroup.mk g, 1)) = _
        rw [if_pos hg]
      rw [he_symm, Equiv.prodCongrRight_apply, Equiv.swap_apply_left]
      change (if (1 : Fin 2) = 0 then sec (QuotientGroup.mk g) else sec (QuotientGroup.mk g) * t) = g * t
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0), ← hg]
    · have hgt := hdecomp g hg
      have he_symm : e.symm g = (QuotientGroup.mk g, (1 : Fin 2)) := by
        change (if g = sec (QuotientGroup.mk g) then (QuotientGroup.mk g, 0)
          else (QuotientGroup.mk g, 1)) = _
        rw [if_neg hg]
      rw [he_symm, Equiv.prodCongrRight_apply, Equiv.swap_apply_right]
      change (if (0 : Fin 2) = 0 then sec (QuotientGroup.mk g) else sec (QuotientGroup.mk g) * t) = g * t
      rw [if_pos rfl]
      conv_rhs => rw [hgt, mul_assoc, ht_sq, mul_one]
  have hsgn_t : sgn t = -1 := by
    change Equiv.Perm.sign (φ t) = -1
    rw [← hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]
    have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
    simp only [hsw, Finset.prod_const, Finset.card_univ, hQ_card]
    exact Odd.neg_one_pow hm
  have hsurj : Function.Surjective sgn := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one sgn⟩
    · exact ⟨t, hsgn_t⟩
  refine ⟨sgn.ker, ?_, ?_⟩
  · have heq := QuotientGroup.quotientKerEquivOfSurjective sgn hsurj
    change Nat.card (G ⧸ sgn.ker) = 2
    rw [Nat.card_congr heq.toEquiv]
    let eBool : ℤˣ ≃ Bool :=
      { toFun := fun u => decide (u = 1)
        invFun := fun b => if b then 1 else -1
        left_inv := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        right_inv := fun b => by
          cases b <;> decide }
    rw [Nat.card_congr eBool, Nat.card_eq_fintype_card]
    decide
  · exact Abelianization.commutator_subset_ker sgn

/-- **Unconditional Index-3 Rigidity:** Every finite weakly ab-maximal group with
`(commutator G).index = 3` is abelian of order `3` (proved without assuming solvability or
nilpotency, via Sylow `2`-subgroups and Cayley's regular permutation sign homomorphism). -/
theorem commutator_eq_bot_of_commutator_index_eq_three {G : Type*} [Group G] [Finite G]
    (hG : IsWeaklyAbMaximal G) (h3 : (commutator G).index = 3) :
    commutator G = ⊥ ∧ Nat.card G = 3 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hord_le : ∀ g : G, orderOf g ≤ 3 := fun g => h3 ▸ orderOf_le_commutator_index hG g
  have hno2 : ∀ g : G, orderOf g ≠ 2 := by
    intro g hg2
    have h2dvd : 2 ∣ Nat.card G := hg2 ▸ orderOf_dvd_natCard g
    let P : Sylow 2 G := default
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP_card_lt : Nat.card P < 4 := by
      by_contra h4
      have hge4 : 2 ^ 2 ≤ Nat.card P := by omega
      have hP_ab := p_sq_le_commutator_index_of_isPGroup P.isPGroup' hge4
      have hle := hG (P : Subgroup G)
      omega
    obtain ⟨r, hr⟩ := P.isPGroup'.exists_card_eq
    have h2dvdP : 2 ∣ Nat.card P := by
      have hcardP : Nat.card P = 2 ^ (Nat.card G).factorization 2 := P.card_eq_multiplicity
      rw [hcardP]
      have hfac_pos : 0 < (Nat.card G).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two Nat.card_pos.ne' h2dvd
      exact dvd_pow_self 2 hfac_pos.ne'
    have hr1 : r = 1 := by
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hr
        rw [hr] at h2dvdP
        omega
      have hrlt2 : r < 2 := by
        by_contra hge
        have : 4 ≤ 2 ^ r := by
          calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    have hP2 : Nat.card P = 2 := by rw [hr, hr1, pow_one]
    have hfac1 : (Nat.card G).factorization 2 = 1 := by
      have hcardP : Nat.card P = 2 ^ (Nat.card G).factorization 2 := P.card_eq_multiplicity
      rw [hP2] at hcardP
      have h2eq : (2 : ℕ) ^ 1 = 2 ^ (Nat.card G).factorization 2 := by simpa using hcardP
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq).symm
    obtain ⟨m, hm_eq⟩ := h2dvd
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra heven
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have h4G : 2 ^ 2 ∣ Nat.card G := by
        obtain ⟨k, rfl⟩ := h2m
        exact ⟨k, by rw [hm_eq]; ring⟩
      have h2le : 2 ≤ (Nat.card G).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp h4G
      omega
    have hfcard : Fintype.card G = 2 * m := by
      rw [← Nat.card_eq_fintype_card, hm_eq]
    obtain ⟨K, hK2, hcommK⟩ := exists_index_two_of_involution_odd_half hg2 hm_odd hfcard
    have hdvd23 : 2 ∣ 3 := by
      rw [← hK2, ← h3]
      exact Subgroup.index_dvd_of_le hcommK
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP3 : IsPGroup 3 G := by
    rw [IsPGroup.iff_orderOf]
    intro g
    have hle := hord_le g
    have hpos := orderOf_pos g
    have hne2 := hno2 g
    interval_cases hord : orderOf g
    · exact ⟨0, by simp⟩
    · exact (hne2 rfl).elim
    · exact ⟨1, by simp⟩
  have hcard_lt9 : Nat.card G < 9 := by
    by_contra h9
    have hge : 3 ^ 2 ≤ Nat.card G := by omega
    have h9le := p_sq_le_commutator_index_of_isPGroup hP3 hge
    omega
  obtain ⟨r, hr⟩ := hP3.exists_card_eq
  have h3dvd : 3 ∣ Nat.card G := h3 ▸ (commutator G).index_dvd_card
  have hr1 : r = 1 := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hr
      rw [hr] at h3dvd
      omega
    have hrlt2 : r < 2 := by
      by_contra hge
      have : 9 ≤ 3 ^ r := by
        calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have hcard3 : Nat.card G = 3 := by rw [hr, hr1, pow_one]
  have hmul := Subgroup.index_mul_card (commutator G)
  rw [h3, hcard3] at hmul
  have hcomm1 : Nat.card (commutator G) = 1 := by omega
  have hbot : commutator G = ⊥ := eq_bot_of_natCard_eq_one hcomm1
  exact ⟨hbot, hcard3⟩

/-- **Sharp Abelianization Threshold (`[G : G'] ≤ 3`):** Every finite weakly ab-maximal group `G`
with `(commutator G).index ≤ 3` is abelian (`derivedSeries G 1 = ⊥`). -/
theorem commutator_eq_bot_of_commutator_index_le_three {G : Type*} [Group G] [Finite G]
    (hG : IsWeaklyAbMaximal G) (h3 : (commutator G).index ≤ 3) :
    commutator G = ⊥ ∧ derivedSeries G 1 = ⊥ := by
  have hpos : 0 < (commutator G).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hbot : commutator G = ⊥ := by
    interval_cases hidx : (commutator G).index
    · have htop : commutator G = ⊤ := Subgroup.index_eq_one.mp hidx
      have : Subsingleton G := subsingleton_of_isWeaklyAbMaximal_of_perfect hG htop
      exact commutator_eq_bot (G := G)
    · exact (commutator_eq_bot_of_commutator_index_eq_two hG hidx).1
    · exact (commutator_eq_bot_of_commutator_index_eq_three hG hidx).1
  exact ⟨hbot, by rw [derivedSeries_one, hbot]⟩

end PGroupAndSharpThreshold

section InfiniteFamiliesAndThreshold

/-- **Universal Minimal-Prime-Commutator Criterion:** Any finite group `G` whose derived subgroup
has cardinality at most the smallest prime factor `(Nat.card G).minFac` of `|G|` is
unconditionally weakly ab-maximal. -/
theorem isWeaklyAbMaximal_of_commutator_card_le_minFac {G : Type*} [Group G] [Finite G]
    (h : Nat.card (commutator G) ≤ (Nat.card G).minFac) :
    IsWeaklyAbMaximal G := by
  intro H
  by_cases hHtop : H = ⊤
  · subst hHtop
    have e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
    rw [commutator_index_eq_of_mulEquiv e]
  · have hidx_gt1 : 1 < H.index := by
      have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hne1 : H.index ≠ 1 := fun h1 => hHtop (Subgroup.index_eq_one.mp h1)
      omega
    have hmin_le : (Nat.card G).minFac ≤ H.index := by
      have hp : H.index.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : H.index.minFac ∣ Nat.card G :=
        (Nat.minFac_dvd H.index).trans H.index_dvd_card
      exact (Nat.minFac_le_of_dvd hp.two_le hdvd).trans (Nat.minFac_le (by omega))
    have hcardH_le : Nat.card H ≤ (commutator G).index := by
      have h1 := Subgroup.index_mul_card H
      have h2 := Subgroup.index_mul_card (commutator G)
      have hcomm_pos : 0 < Nat.card (commutator G) := Nat.card_pos
      have hmul_le : Nat.card H * Nat.card (commutator G) ≤
          (commutator G).index * Nat.card (commutator G) := by
        calc
          Nat.card H * Nat.card (commutator G)
              ≤ Nat.card H * (Nat.card G).minFac := Nat.mul_le_mul_left _ h
          _ ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hmin_le
          _ = H.index * Nat.card H := Nat.mul_comm _ _
          _ = Nat.card G := h1
          _ = (commutator G).index * Nat.card (commutator G) := h2.symm
      exact Nat.le_of_mul_le_mul_right hmul_le hcomm_pos
    have hH_ab : (commutator H).index ≤ Nat.card H := by
      have hmul := Subgroup.index_mul_card (commutator H)
      have hpos : 0 < Nat.card (commutator H) := Nat.card_pos
      exact Nat.le_of_mul_le_mul_right (by rw [hmul]; exact Nat.le_mul_of_pos_right _ hpos) hpos
    exact hH_ab.trans hcardH_le

/-- **Prime-Commutator `p`-Group Theorem:** Every finite `p`-group `G` with
`Nat.card (commutator G) = p` (`p` prime) is weakly ab-maximal and metabelian
(`derivedSeries G 2 = ⊥`). -/
theorem isWeaklyAbMaximal_of_isPGroup_commutator_card_eq_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p G) (hcomm : Nat.card (commutator G) = p) :
    IsWeaklyAbMaximal G ∧ derivedSeries G 2 = ⊥ := by
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0, pow_zero] at hk
    have hle : Nat.card (commutator G) ≤ Nat.card G := natCard_subgroup_le (commutator G)
    have := hp.out.two_le
    omega
  have hne1 : Nat.card G ≠ 1 := by
    rw [hk]
    have := hp.out.two_le
    have : 2 ≤ p ^ k := by
      calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk_pos
    omega
  have hmin : (Nat.card G).minFac = p := by
    rw [hk]
    have hpr : (p ^ k).minFac.Prime := Nat.minFac_prime (by rw [← hk]; exact hne1)
    have hdvd : (p ^ k).minFac ∣ p := hpr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    exact ((Nat.dvd_prime hp.out).mp hdvd).resolve_left hpr.ne_one
  have hwam := isWeaklyAbMaximal_of_commutator_card_le_minFac (by rw [hcomm, hmin])
  have hcyc : IsCyclic (commutator G) := isCyclic_of_prime_card hcomm
  have hcomm_ab : IsMulCommutative (commutator G) := inferInstance
  have hds2 : derivedSeries G 2 = ⊥ := by
    rw [derivedSeries_succ, derivedSeries_one]
    exact Subgroup.commutator_self_eq_bot_iff.mpr hcomm_ab
  exact ⟨hwam, hds2⟩

/-- The finite Heisenberg group `HeisenbergMod p` of order `p³` over `ZMod p`. -/
@[ext]
structure HeisenbergMod (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  deriving DecidableEq

instance (p : ℕ) : Group (HeisenbergMod p) where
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

instance (p : ℕ) [NeZero p] : Finite (HeisenbergMod p) := by
  let e : HeisenbergMod p ≃ ZMod p × ZMod p × ZMod p :=
    { toFun := fun x => (x.a, x.b, x.c)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ e.symm

/-- **Infinite Prime-Parameterized Non-Abelian Family:** For every prime `p`, the finite
Heisenberg `p`-group `HeisenbergMod p` (order `p³`) is weakly ab-maximal with exact derived length
`2` (`derivedSeries 1 ≠ ⊥` and `derivedSeries 2 = ⊥`). -/
theorem isWeaklyAbMaximal_heisenbergMod (p : ℕ) [hp : Fact p.Prime] :
    IsWeaklyAbMaximal (HeisenbergMod p) ∧
      derivedSeries (HeisenbergMod p) 1 ≠ ⊥ ∧
      derivedSeries (HeisenbergMod p) 2 = ⊥ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let e : HeisenbergMod p ≃ ZMod p × ZMod p × ZMod p :=
    { toFun := fun x => (x.a, x.b, x.c)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Nat.card (HeisenbergMod p) = p ^ 3 := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
    ring
  have hP : IsPGroup p (HeisenbergMod p) := IsPGroup.of_card hcard
  let Z : Subgroup (HeisenbergMod p) :=
    { carrier := {x | x.a = 0 ∧ x.b = 0}
      mul_mem' := by
        rintro x y ⟨hxa, hxb⟩ ⟨hya, hyb⟩
        exact ⟨by change x.a + y.a = 0; rw [hxa, hya, add_zero],
               by change x.b + y.b = 0; rw [hxb, hyb, add_zero]⟩
      one_mem' := ⟨rfl, rfl⟩
      inv_mem' := by
        rintro x ⟨hxa, hxb⟩
        exact ⟨by change -x.a = 0; rw [hxa, neg_zero],
               by change -x.b = 0; rw [hxb, neg_zero]⟩ }
  have hcomm_eq : commutator (HeisenbergMod p) = Z := by
    apply le_antisymm
    · rw [_root_.commutator_def, Subgroup.commutator_le]
      intro x _ y _
      constructor
      · change ((x.a + y.a) + -x.a) + -y.a = 0
        ring
      · change ((x.b + y.b) + -x.b) + -y.b = 0
        ring
    · rintro ⟨a, b, c⟩ ⟨ha, hb⟩
      change a = 0 at ha
      change b = 0 at hb
      subst ha
      subst hb
      have hcomm_el :
          ⁅(⟨c, 0, 0⟩ : HeisenbergMod p), (⟨0, 1, 0⟩ : HeisenbergMod p)⁆ = ⟨0, 0, c⟩ := by
        ext
        · change ((c + 0) + -c) + -(0 : ZMod p) = 0; ring
        · change ((0 + 1) + -(0 : ZMod p)) + -1 = 0; ring
        · change ((((0 + 0 + c * 1) + (-0 + c * 0) + (c + 0) * (-0 : ZMod p)) +
            (-0 + 0 * 1) + ((c + 0) + -c) * (-1 : ZMod p))) = c; ring
      rw [← hcomm_el]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hZ_card : Nat.card Z = p := by
    let eZ : Z ≃ ZMod p :=
      { toFun := fun x => x.1.c
        invFun := fun c => ⟨⟨0, 0, c⟩, ⟨rfl, rfl⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          ext
          · exact x.2.1.symm
          · exact x.2.2.symm
          · rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eZ, Nat.card_eq_fintype_card, ZMod.card]
  have hcomm_card : Nat.card (commutator (HeisenbergMod p)) = p := by
    rw [hcomm_eq, hZ_card]
  obtain ⟨hwam, hds2⟩ := isWeaklyAbMaximal_of_isPGroup_commutator_card_eq_prime hP hcomm_card
  have hds1 : derivedSeries (HeisenbergMod p) 1 ≠ ⊥ := by
    rw [derivedSeries_one]
    intro hbot
    rw [hbot, natCard_bot_eq_one] at hcomm_card
    exact hp.out.ne_one hcomm_card.symm
  exact ⟨hwam, hds1, hds2⟩

private lemma commutator_dihedral_index_le (n : ℕ) (hn : 1 ≤ n) :
    (commutator (DihedralGroup n)).index ≤ if Odd n then 2 else 4 := by
  have : NeZero n := ⟨by omega⟩
  have hcomm_r2 : ∀ i : ZMod n, DihedralGroup.r (2 * i) ∈ commutator (DihedralGroup n) := by
    intro i
    have hcalc : ⁅(DihedralGroup.sr (0 : ZMod n)), DihedralGroup.r (-i)⁆ = DihedralGroup.r (2 * i) := by
      simp only [commutatorElement_def, DihedralGroup.inv_sr, DihedralGroup.inv_r, neg_neg,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, zero_add]
      congr 1
      ring
    rw [← hcalc]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  split_ifs with hodd
  · obtain ⟨k, hk⟩ := hodd
    have h2inv : ∀ j : ZMod n, ∃ i : ZMod n, 2 * i = j := by
      intro j
      refine ⟨((k + 1 : ℕ) : ZMod n) * j, ?_⟩
      have h2k : (2 : ZMod n) * ((k + 1 : ℕ) : ZMod n) = 1 := by
        have hnat : 2 * (k + 1) = n + 1 := by omega
        calc
          (2 : ZMod n) * ((k + 1 : ℕ) : ZMod n) = ((2 * (k + 1) : ℕ) : ZMod n) := by push_cast; rfl
          _ = ((n + 1 : ℕ) : ZMod n) := by rw [hnat]
          _ = 1 := by simp
      rw [← mul_assoc, h2k, one_mul]
    let R : Subgroup (DihedralGroup n) :=
      { carrier := {x | ∃ j : ZMod n, x = DihedralGroup.r j}
        mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
        one_mem' := ⟨0, rfl⟩
        inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩ }
    have hR_le : R ≤ commutator (DihedralGroup n) := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := h2inv j
      exact hcomm_r2 i
    have hR_card : Nat.card R = n := by
      let eR : R ≃ ZMod n :=
        { toFun := fun x => Classical.choose x.2
          invFun := fun j => ⟨DihedralGroup.r j, ⟨j, rfl⟩⟩
          left_inv := fun x => Subtype.ext (Classical.choose_spec x.2).symm
          right_inv := fun j => by
            have h := Classical.choose_spec (⟨j, rfl⟩ : ∃ i, DihedralGroup.r j = DihedralGroup.r i)
            exact DihedralGroup.r.inj h.symm }
      rw [Nat.card_congr eR, Nat.card_eq_fintype_card, ZMod.card]
    have hR_idx : R.index = 2 := by
      have hmul := Subgroup.index_mul_card R
      rw [hR_card, DihedralGroup.nat_card] at hmul
      have hn0 : 0 < n := by omega
      exact Nat.eq_of_mul_eq_mul_right hn0 (by rw [hmul, mul_comm])
    have hdvd := Subgroup.index_dvd_of_le hR_le
    rw [hR_idx] at hdvd
    exact Nat.le_of_dvd (by decide) hdvd
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := heven
    have hm_pos : 0 < m := by omega
    let E : Subgroup (DihedralGroup n) :=
      { carrier := {x | ∃ i : ZMod n, x = DihedralGroup.r (2 * i)}
        mul_mem' := by
          rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
          exact ⟨i + j, by rw [DihedralGroup.r_mul_r]; congr 1; ring⟩
        one_mem' := ⟨0, by rw [mul_zero]; rfl⟩
        inv_mem' := by
          rintro _ ⟨i, rfl⟩
          exact ⟨-i, by rw [DihedralGroup.inv_r]; congr 1; ring⟩ }
    have hE_le : E ≤ commutator (DihedralGroup n) := by
      rintro _ ⟨i, rfl⟩
      exact hcomm_r2 i
    have hE_card : Nat.card E = m := by
      let f : Fin m → E := fun j => ⟨DihedralGroup.r (2 * (j.val : ZMod n)), ⟨j.val, rfl⟩⟩
      have hf_bij : Function.Bijective f := by
        constructor
        · intro j₁ j₂ heq
          have hval : (2 * (j₁.val : ZMod n)) = (2 * (j₂.val : ZMod n)) :=
            DihedralGroup.r.inj (congrArg Subtype.val heq)
          have hnat : ((2 * j₁.val : ℕ) : ZMod n) = ((2 * j₂.val : ℕ) : ZMod n) := by
            simpa [Nat.cast_mul] using hval
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hnat
          have hlt1 : 2 * j₁.val < n := by omega
          have hlt2 : 2 * j₂.val < n := by omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          exact Fin.ext (by omega)
        · rintro ⟨_, ⟨i, rfl⟩⟩
          let q : ℕ := i.val % m
          have hq_lt : q < m := Nat.mod_lt _ hm_pos
          refine ⟨⟨q, hq_lt⟩, Subtype.ext ?_⟩
          have hcast : (2 * (q : ZMod n)) = 2 * i := by
            have hi_eq : (i.val : ZMod n) = i := ZMod.natCast_zmod_val i
            rw [← hi_eq]
            have hdiv : i.val = m * (i.val / m) + q := (Nat.div_add_mod i.val m).symm
            have hmul2 : 2 * i.val = n * (i.val / m) + 2 * q :=
              calc
                2 * i.val = 2 * (m * (i.val / m) + q) := by conv_lhs => rw [hdiv]
                _ = (m + m) * (i.val / m) + 2 * q := by ring
                _ = n * (i.val / m) + 2 * q := by rw [← hm]
            have h1 : ((2 * i.val : ℕ) : ZMod n) = ((2 * q : ℕ) : ZMod n) := by
              rw [hmul2]
              push_cast
              simp
            simpa [Nat.cast_mul] using h1.symm
          exact congrArg DihedralGroup.r hcast
      rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_fin]
    have hE_idx : E.index = 4 := by
      have hmul := Subgroup.index_mul_card E
      rw [hE_card, DihedralGroup.nat_card] at hmul
      have h2n : 2 * n = 4 * m := by omega
      rw [h2n] at hmul
      exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
    have hdvd := Subgroup.index_dvd_of_le hE_le
    rw [hE_idx] at hdvd
    exact Nat.le_of_dvd (by decide) hdvd

/-- **Sharp `D₈` Certification:** `DihedralGroup 4` is a non-abelian weakly ab-maximal `2`-group
with `(commutator (DihedralGroup 4)).index = 4`, `derivedSeries 1 ≠ ⊥`, and `derivedSeries 2 = ⊥`,
certifying that `[G : G'] = 4` is the exact minimum abelianization size of a non-abelian finite
weakly ab-maximal group. -/
theorem isWeaklyAbMaximal_dihedral_four :
    IsWeaklyAbMaximal (DihedralGroup 4) ∧
      (commutator (DihedralGroup 4)).index = 4 ∧
      derivedSeries (DihedralGroup 4) 1 ≠ ⊥ ∧
      derivedSeries (DihedralGroup 4) 2 = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]
    norm_num
  have hP : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card hcard
  have hle4 : (commutator (DihedralGroup 4)).index ≤ 4 := by
    have h := commutator_dihedral_index_le 4 (by decide)
    have hnotodd : ¬ Odd 4 := by decide
    simp only [hnotodd, ↓reduceIte] at h
    exact h
  have hge4 : 4 ≤ (commutator (DihedralGroup 4)).index := by
    have := p_sq_le_commutator_index_of_isPGroup hP (by rw [hcard]; norm_num)
    simpa using this
  have hidx4 : (commutator (DihedralGroup 4)).index = 4 := le_antisymm hle4 hge4
  have hcomm_card : Nat.card (commutator (DihedralGroup 4)) = 2 := by
    have hmul := Subgroup.index_mul_card (commutator (DihedralGroup 4))
    rw [hidx4, hcard] at hmul
    omega
  obtain ⟨hwam, hds2⟩ := isWeaklyAbMaximal_of_isPGroup_commutator_card_eq_prime hP hcomm_card
  have hds1 : derivedSeries (DihedralGroup 4) 1 ≠ ⊥ := by
    rw [derivedSeries_one]
    intro hbot
    rw [hbot, natCard_bot_eq_one] at hcomm_card
    omega
  exact ⟨hwam, hidx4, hds1, hds2⟩

/-- **Universal Derived-Length Lower Bound (`2 ≤ N`):** Any uniform derived-length bound `N`
witnessing `Kourovka21114Conjecture` must satisfy `2 ≤ N`. -/
theorem two_le_of_kourovka21114_bound (N : ℕ)
    (hN : ∀ (G : Type) (_ : Group G), Finite G → IsWeaklyAbMaximal G →
      derivedSeries G N = ⊥) : 2 ≤ N := by
  have hD8 := hN (DihedralGroup 4) inferInstance inferInstance isWeaklyAbMaximal_dihedral_four.1
  by_contra hlt
  interval_cases N
  · rw [derivedSeries_zero] at hD8
    have hcard : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
    have h1 : (⊤ : Subgroup (DihedralGroup 4)) ≠ ⊥ := by
      intro h
      have hcard_eq : Nat.card (⊤ : Subgroup (DihedralGroup 4)) =
          Nat.card (⊥ : Subgroup (DihedralGroup 4)) := by rw [h]
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard, natCard_bot_eq_one] at hcard_eq
      omega
    exact h1 hD8
  · exact isWeaklyAbMaximal_dihedral_four.2.2.1 hD8

end InfiniteFamiliesAndThreshold

section CompleteClassifications

/-- **Complete Classification of All Finite Dihedral Groups (`n ≥ 1`):** `DihedralGroup n` is
weakly ab-maximal if and only if `n ∈ {1, 2, 4}`. -/
theorem isWeaklyAbMaximal_dihedral_iff (n : ℕ) (hn : 1 ≤ n) :
    IsWeaklyAbMaximal (DihedralGroup n) ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hwam
    have hord : n ≤ (commutator (DihedralGroup n)).index := by
      have h := orderOf_le_commutator_index hwam (DihedralGroup.r 1)
      rwa [DihedralGroup.orderOf_r_one] at h
    have hle := commutator_dihedral_index_le n hn
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte] at hle
      have h2 : n ≤ 2 := hord.trans hle
      have : n = 1 := by
        obtain ⟨k, rfl⟩ := hodd
        omega
      exact Or.inl this
    · simp only [hodd, ↓reduceIte] at hle
      have h4 : n ≤ 4 := hord.trans hle
      have heven : Even n := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, rfl⟩ := heven
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · have hcomm : IsMulCommutative (DihedralGroup 1) := DihedralGroup.commutative_iff.mpr (Or.inl rfl)
      let _ : CommGroup (DihedralGroup 1) :=
        { (inferInstance : Group (DihedralGroup 1)) with mul_comm := hcomm.is_comm.comm }
      exact isWeaklyAbMaximal_of_commGroup.1
    · have hcomm : IsMulCommutative (DihedralGroup 2) := DihedralGroup.commutative_iff.mpr (Or.inr rfl)
      let _ : CommGroup (DihedralGroup 2) :=
        { (inferInstance : Group (DihedralGroup 2)) with mul_comm := hcomm.is_comm.comm }
      exact isWeaklyAbMaximal_of_commGroup.1
    · exact isWeaklyAbMaximal_dihedral_four.1

private lemma swap_mul_swap_eq_commutator {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c = ⁅Equiv.swap b c, Equiv.swap a b⁆ := by
  apply Equiv.ext
  intro x
  simp only [commutatorElement_def, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_right]
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
        Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxc : x = c
      · subst hxc
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac]
      · rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne hxb hxc]

/-- **Complete Classification of All Finite Symmetric Groups:** `Equiv.Perm (Fin n)` is weakly
ab-maximal if and only if `n ≤ 2`. -/
theorem isWeaklyAbMaximal_perm_fin_iff (n : ℕ) :
    IsWeaklyAbMaximal (Equiv.Perm (Fin n)) ↔ n ≤ 2 := by
  constructor
  · intro hwam
    by_contra hgt
    have hn3 : 3 ≤ n := by omega
    have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have hAn_le : alternatingGroup (Fin n) ≤ commutator (Equiv.Perm (Fin n)) := by
      rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
      intro σ hσ
      have hne : σ.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := hσ.card_support
        rw [hemp] at hc
        simp at hc
      obtain ⟨a, ha⟩ := hne
      have hnodup := hσ.nodup_iff_mem_support.mpr ha
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnodup
      have hswap := hσ.eq_swap_mul_swap_iff_mem_support.mpr ha
      rw [hswap, swap_mul_swap_eq_commutator hnodup.1.1 hnodup.1.2 hnodup.2.1]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hdvd : (commutator (Equiv.Perm (Fin n))).index ∣ (alternatingGroup (Fin n)).index :=
      Subgroup.index_dvd_of_le hAn_le
    rw [alternatingGroup.index_eq_two] at hdvd
    have hle2 : (commutator (Equiv.Perm (Fin n))).index ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let τ : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i1 i2
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    have h02 : i0 ≠ i2 := by simp [i0, i2]
    have h12 : i1 ≠ i2 := by simp [i1, i2]
    have hτ0 : τ i0 = i1 := by
      dsimp [τ]
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    have hτ1 : τ i1 = i2 := by
      dsimp [τ]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    have hτ2 : τ i2 = i0 := by
      dsimp [τ]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    have hτ3 : τ ^ 3 = 1 := by
      apply Equiv.ext
      intro x
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hx0 : x = i0
      · subst hx0; rw [hτ0, hτ1, hτ2]
      · by_cases hx1 : x = i1
        · subst hx1; rw [hτ1, hτ2, hτ0]
        · by_cases hx2 : x = i2
          · subst hx2; rw [hτ2, hτ0, hτ1]
          · have hfx : τ x = x := by
              dsimp [τ]
              rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
            rw [hfx, hfx, hfx]
    have hτ_ne1 : τ ≠ 1 := by
      intro h
      have h0 : τ i0 = i0 := by rw [h]; rfl
      exact h01 (h0.symm.trans hτ0)
    have hord_dvd : orderOf τ ∣ 3 := orderOf_dvd_of_pow_eq_one hτ3
    have hord3 : orderOf τ = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp hord_dvd).resolve_left
        (mt orderOf_eq_one_iff.mp hτ_ne1)
    have hbound := orderOf_le_commutator_index hwam τ
    omega
  · intro hle
    have hcomm : IsMulCommutative (Equiv.Perm (Fin n)) := by
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨⟨fun σ τ => Equiv.ext (fun x => Fin.elim0 x)⟩⟩
      · refine ⟨⟨fun σ τ => Equiv.ext (fun x => Subsingleton.elim _ _)⟩⟩
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hcard : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
          decide
        have : IsCyclic (Equiv.Perm (Fin 2)) := isCyclic_of_prime_card hcard
        exact inferInstance
    let _ : CommGroup (Equiv.Perm (Fin n)) :=
      { (inferInstance : Group (Equiv.Perm (Fin n))) with mul_comm := hcomm.is_comm.comm }
    exact isWeaklyAbMaximal_of_commGroup.1

/-- **Complete Classification of All Finite Alternating Groups:** `alternatingGroup (Fin n)` is
weakly ab-maximal if and only if `n ≤ 3`. -/
theorem isWeaklyAbMaximal_alternatingGroup_iff (n : ℕ) :
    IsWeaklyAbMaximal (alternatingGroup (Fin n)) ↔ n ≤ 3 := by
  constructor
  · intro hwam
    by_contra hgt
    by_cases hn4 : n = 4
    · subst hn4
      let v1 : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, by
          simp [Equiv.Perm.mem_alternatingGroup]⟩
      let v2 : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3, by
          simp [Equiv.Perm.mem_alternatingGroup]⟩
      let v3 : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2, by
          simp [Equiv.Perm.mem_alternatingGroup]⟩
      let c012 : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2, by
          simp [Equiv.Perm.mem_alternatingGroup]⟩
      let c013 : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3, by
          simp [Equiv.Perm.mem_alternatingGroup]⟩
      let c123 : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3, by
          simp [Equiv.Perm.mem_alternatingGroup]⟩
      have hv1_comm : v1 = ⁅c012, c013⁆ := by
        apply Subtype.ext; decide
      have hv3_comm : v3 = ⁅c012, c123⁆ := by
        apply Subtype.ext; decide
      have hv2_mul : v2 = v1 * v3 := by
        apply Subtype.ext; decide
      let V : Subgroup (alternatingGroup (Fin 4)) :=
        { carrier := {x | x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
              (first | left; apply Subtype.ext; decide
                     | right; left; apply Subtype.ext; decide
                     | right; right; left; apply Subtype.ext; decide
                     | right; right; right; apply Subtype.ext; decide)
          inv_mem' := by
            rintro x (rfl | rfl | rfl | rfl) <;>
              (first | left; apply Subtype.ext; decide
                     | right; left; apply Subtype.ext; decide
                     | right; right; left; apply Subtype.ext; decide
                     | right; right; right; apply Subtype.ext; decide) }
      have hV_le : V ≤ commutator (alternatingGroup (Fin 4)) := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact Subgroup.one_mem _
        · rw [hv1_comm]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        · rw [hv2_mul, hv1_comm, hv3_comm]
          exact Subgroup.mul_mem _
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        · rw [hv3_comm]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have : IsMulCommutative V := by
        refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩⟩
        apply Subtype.ext
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          (apply Subtype.ext; decide)
      have hV_card : Nat.card V = 4 := by
        let f : Fin 4 → V := fun i =>
          match i with
          | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
          | ⟨1, _⟩ => ⟨v1, Or.inr (Or.inl rfl)⟩
          | ⟨2, _⟩ => ⟨v2, Or.inr (Or.inr (Or.inl rfl))⟩
          | ⟨3, _⟩ => ⟨v3, Or.inr (Or.inr (Or.inr rfl))⟩
        have hbij : Function.Bijective f := by
          constructor
          · intro i j hij
            fin_cases i <;> fin_cases j <;>
              first | rfl | (exfalso; have h := congrArg (fun z : V => (z.1 : Equiv.Perm (Fin 4))) hij; revert h; decide)
          · rintro ⟨x, rfl | rfl | rfl | rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
      have hA4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
        rw [nat_card_alternatingGroup, Nat.card_fin]
        decide
      have hV_idx : V.index = 3 := by
        have hmul := Subgroup.index_mul_card V
        rw [hV_card, hA4_card] at hmul
        omega
      have hdvd := Subgroup.index_dvd_of_le hV_le
      rw [hV_idx] at hdvd
      have hle3 : (commutator (alternatingGroup (Fin 4))).index ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      have hge4 := card_abelian_subgroup_le_commutator_index hwam V
      omega
    · have hn5 : 5 ≤ Nat.card (Fin n) := by simp; omega
      have : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hn5
      have hcomm := (isWeaklyAbMaximal_and_isSimpleGroup_iff_comm.mp hwam)
      have hle3 : Nat.card (Fin n) ≤ 3 :=
        alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm
      omega
  · intro hle
    have hcomm : IsMulCommutative (alternatingGroup (Fin n)) :=
      alternatingGroup.isMulCommutative_of_card_le_three (by simp; omega)
    let _ : CommGroup (alternatingGroup (Fin n)) :=
      { (inferInstance : Group (alternatingGroup (Fin n))) with mul_comm := hcomm.is_comm.comm }
    exact isWeaklyAbMaximal_of_commGroup.1

end CompleteClassifications

end Kourovka.«21.114».Track13
