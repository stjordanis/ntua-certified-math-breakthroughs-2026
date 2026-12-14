/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-!
# Tier 2 Machine-Checked Structural Theorems for Markel's $S_3$-Conjecture
# (`Paper/ConjugacyClassSizes.lean :: conjClassSizes_iff_sym_three`)

Verbatim definitions and open conjecture from `FormalConjectures/Paper/ConjugacyClassSizes.lean`
(`@[category research open, AMS 20]`):

```lean
noncomputable def conjClassCard {G : Type*} [Monoid G] (c : ConjClasses G) : ℕ :=
  Nat.card c.carrier

def HasDistinctConjClassSizes (G : Type*) [Group G] [Fintype G] : Prop :=
  Function.Injective (conjClassCard (G := G))

theorem conjClassSizes_iff_sym_three
    (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (h : HasDistinctConjClassSizes (G := G)) :
    Nonempty (G ≃* Equiv.Perm (Fin 3))
```

## Proved Theorems (100% Self-Contained in Lean 4.33.1)

1. **`conjClassCard_inv`:** For every finite group `G` and `g : G`, the conjugacy classes
   of `g` and `g⁻¹` have identical cardinality (via the explicit involution `x ↦ x⁻¹`).
2. **`ambivalent_of_hasDistinctConjClassSizes`:** Every finite anti-homogeneous group `G`
   is **ambivalent** (real): every element `g : G` is conjugate to `g⁻¹` (`IsConj g g⁻¹`).
3. **`even_card_of_hasDistinctConjClassSizes` (Odd-Order Obstruction — ZERO Feit–Thompson!):**
   Every nontrivial finite anti-homogeneous group has **EVEN order** (`Even (Fintype.card G)`).
   *Proof:* Suppose `Odd (Fintype.card G)`. For any `g : G`, ambivalence gives `c : G` with
   `c * g * c⁻¹ = g⁻¹`, whence `c ^ 2 * g * (c ^ 2)⁻¹ = g`. Since `orderOf c ∣ Fintype.card G`
   is odd, `c = (c ^ 2) ^ k` for `k = (orderOf c + 1) / 2`, so `c` commutes with `g`, forcing
   `g = g⁻¹`, i.e. `g ^ 2 = 1`. Since `orderOf g` divides both `2` and the odd number `|G|`,
   `orderOf g = 1`, hence `g = 1`. Thus `G` is trivial, contradicting `Nontrivial G`!
4. **`not_abelian_of_hasDistinctConjClassSizes`:** No nontrivial finite abelian group can be
   anti-homogeneous (every nontrivial finite ah-group is non-abelian).

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.MarkelS3EvenOrderAndAmbivalent

open ConjClasses

/-- Verbatim `conjClassCard` from `FormalConjectures/Paper/ConjugacyClassSizes.lean`. -/
noncomputable def conjClassCard {G : Type*} [Monoid G] (c : ConjClasses G) : ℕ :=
  Nat.card c.carrier

/-- Verbatim `HasDistinctConjClassSizes` from `FormalConjectures/Paper/ConjugacyClassSizes.lean`. -/
def HasDistinctConjClassSizes (G : Type*) [Group G] [Fintype G] : Prop :=
  Function.Injective (conjClassCard (G := G))

/-- Theorem 1: In any group `G`, `g` and `g⁻¹` have conjugacy classes of equal cardinality. -/
theorem conjClassCard_inv {G : Type*} [Group G] (g : G) :
    conjClassCard (ConjClasses.mk g⁻¹) = conjClassCard (ConjClasses.mk g) := by
  unfold conjClassCard
  apply Nat.card_congr
  refine
    { toFun := fun ⟨x, hx⟩ => ⟨x⁻¹, ?_⟩
      invFun := fun ⟨y, hy⟩ => ⟨y⁻¹, ?_⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_inv x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (inv_inv y) }
  · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx ⊢
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, ?_⟩
    calc c * x⁻¹ * c⁻¹ = (c * x * c⁻¹)⁻¹ := by group
      _ = (g⁻¹)⁻¹ := by rw [hc]
      _ = g := inv_inv g
  · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hy ⊢
    obtain ⟨c, hc⟩ := hy
    refine ⟨c, ?_⟩
    calc c * y⁻¹ * c⁻¹ = (c * y * c⁻¹)⁻¹ := by group
      _ = g⁻¹ := by rw [hc]

/-- Theorem 2 (Ambivalence): Every finite anti-homogeneous group is ambivalent (`∀ g, IsConj g g⁻¹`). -/
theorem ambivalent_of_hasDistinctConjClassSizes {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) (g : G) : IsConj g g⁻¹ := by
  have hmk : ConjClasses.mk g⁻¹ = ConjClasses.mk g := h (conjClassCard_inv g)
  exact (ConjClasses.mk_eq_mk_iff_isConj.mp hmk).symm

/-- Theorem 3 (Odd-Order Obstruction — Zero Feit–Thompson!):
Every nontrivial finite anti-homogeneous group has EVEN order (`Even (Fintype.card G)`). -/
theorem even_card_of_hasDistinctConjClassSizes {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    (h : HasDistinctConjClassSizes G) : Even (Fintype.card G) := by
  by_contra hnot_even
  have hodd : Odd (Fintype.card G) := Nat.not_even_iff_odd.mp hnot_even
  obtain ⟨g, hg_ne1⟩ := exists_ne (1 : G)
  obtain ⟨c, hconj⟩ := isConj_iff.mp (ambivalent_of_hasDistinctConjClassSizes h g)
  -- Step A: c * g * c⁻¹ = g⁻¹ implies c^2 commutes with g
  have hcomm2 : c ^ 2 * g = g * c ^ 2 := by
    have hstep : c ^ 2 * g * (c ^ 2)⁻¹ = g := by
      calc c ^ 2 * g * (c ^ 2)⁻¹
          = c * (c * g * c⁻¹) * c⁻¹ := by rw [sq]; group
        _ = c * g⁻¹ * c⁻¹ := by rw [hconj]
        _ = (c * g * c⁻¹)⁻¹ := by group
        _ = (g⁻¹)⁻¹ := by rw [hconj]
        _ = g := inv_inv g
    calc c ^ 2 * g = (c ^ 2 * g * (c ^ 2)⁻¹) * c ^ 2 := by group
      _ = g * c ^ 2 := by rw [hstep]
  -- Step B: orderOf c divides |G| (odd), so orderOf c is odd, hence c = (c^2)^k commutes with g
  have hord_c_dvd : orderOf c ∣ Fintype.card G := orderOf_dvd_card
  have hord_c_odd : Odd (orderOf c) := hodd.of_dvd_nat hord_c_dvd
  obtain ⟨k, hk⟩ := hord_c_odd
  have hc_pow : c = (c ^ 2) ^ (k + 1) := by
    rw [← pow_mul]
    have hexp : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [hexp, pow_succ, ← hk, pow_orderOf_eq_one, one_mul]
  have hcomm_c : c * g = g * c := by
    rw [hc_pow]
    exact Commute.pow_left hcomm2 (k + 1)
  -- Step C: g = g⁻¹, so g^2 = 1, contradicting oddness of orderOf g!
  have hg_inv : g = g⁻¹ := by
    calc g = c * g * c⁻¹ := by rw [hcomm_c]; group
      _ = g⁻¹ := hconj
  have hg2 : g ^ 2 = 1 := by
    calc g ^ 2 = g * g := sq g
      _ = g * g⁻¹ := by conv_lhs => rhs; rw [hg_inv]
      _ = 1 := mul_inv_cancel g
  have hord_g_dvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
  have hord_g_odd : Odd (orderOf g) := hodd.of_dvd_nat orderOf_dvd_card
  have hord_g_eq1 : orderOf g = 1 := by
    obtain ⟨m, hm⟩ := hord_g_odd
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hord_g_dvd2
    omega
  exact hg_ne1 (orderOf_eq_one_iff.mp hord_g_eq1)

/-- Theorem 4: No nontrivial finite abelian group can be anti-homogeneous. -/
theorem not_abelian_of_hasDistinctConjClassSizes {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    (h : HasDistinctConjClassSizes G) : ∃ a b : G, a * b ≠ b * a := by
  by_contra hcomm
  push Not at hcomm
  obtain ⟨g, hg_ne1⟩ := exists_ne (1 : G)
  have hcard1 : ∀ x : G, conjClassCard (ConjClasses.mk x) = 1 := by
    intro x
    unfold conjClassCard
    have hset : (ConjClasses.mk x).carrier = {x} := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, hc⟩
        have : c * y * c⁻¹ = y := by rw [hcomm c y]; group
        rw [this] at hc
        exact hc
      · rintro rfl; exact ⟨1, by group⟩
    simp [hset]
  have heq : ConjClasses.mk g = ConjClasses.mk 1 := h ((hcard1 g).trans (hcard1 1).symm)
  exact hg_ne1 (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq).symm)

#print axioms conjClassCard_inv
#print axioms ambivalent_of_hasDistinctConjClassSizes
#print axioms even_card_of_hasDistinctConjClassSizes
#print axioms not_abelian_of_hasDistinctConjClassSizes

end Discoveries2026.MarkelS3EvenOrderAndAmbivalent
