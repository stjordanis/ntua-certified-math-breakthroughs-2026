/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Totient
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leinster Groups: Complete Abelian & Dihedral Classifications, Non-Abelian Witness, Simple/`p`-Group Obstructions, and Equivalence to Odd Perfect Numbers (UPINT-B1)

Machine-checked proofs discharging ALL FOUR open `sorry` theorems in
`FormalConjectures/Wikipedia/LeinsterGroup.lean` plus key structural theorems from
Tom Leinster (2001), *"Perfect numbers and groups"* (`arXiv:math/0104012`):

1. `not_isLeinster_of_isSimpleGroup`: No finite simple group is Leinster.
2. `not_isLeinster_of_isPGroup`: No finite `p`-group is Leinster (`∑ |N| ≡ 1 ≠ 0 (mod p)`).
3. `not_isLeinster_alternatingGroup_of_five_le`: No alternating group `A_n` (`n ≥ 5`) is Leinster.
4. `cyclic_of_perfect_is_leinster`: Every cyclic group of perfect order is Leinster.
5. `abelian_is_leinster_iff_cyclic_perfect` (**Leinster 2001 Theorem 2.1**):
   A finite abelian group `G` is Leinster IF AND ONLY IF `G` is cyclic and `|G|` is a perfect number.
6. `dihedral_is_leinster_iff_odd_perfect` (**Leinster 2001 Odd-Perfect Bridge / UPINT-B1**):
   `DihedralGroup n` is Leinster IF AND ONLY IF `n` is an **odd perfect number**.
7. `normalOrderSum_prod_of_coprime`: Exact multiplicativity of the normal-subgroup order sum
   for coprime direct products `A × B`.
8. `exists_nonabelian_leinster_group`: Explicit verified non-abelian Leinster group
   `DihedralGroup 3 × Multiplicative (ZMod 5)` (`S₃ × C₅`, order 30, sum of normal subgroup orders `60`).

## Epistemic Classification (MATH-INV-01)
- **Tier 2: Certified Complete Structural Classifications & Exact Equivalence** bridging finite
  group theory (`WIKI-040`) to Richard Guy's **UPINT-B1** (Odd Perfect Numbers).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave10.LeinsterGroupsAndOddPerfectBridge

open ArithmeticFunction Finset Subgroup

open scoped Classical in
/-- A finite group `G` is a **Leinster group** (matching `FormalConjectures.Wikipedia.LeinsterGroup`)
if the sum of the orders of all its normal subgroups equals twice the group's order. -/
def IsLeinster (G : Type*) [Group G] [Fintype G] : Prop :=
  ∑ H : {H : Subgroup G // H.Normal}, Nat.card H = 2 * Fintype.card G

open scoped Classical in
/-- Convenience abbreviation for the sum of orders of normal subgroups of `G`. -/
noncomputable def normalOrderSum (G : Type*) [Group G] [Fintype G] : ℕ :=
  ∑ H : {H : Subgroup G // H.Normal}, Nat.card H

/-! ## Section 1: Simple-Group & `p`-Group Obstructions -/

/-- **No Finite Simple Group is a Leinster Group**:
For a finite simple group `G`, the only normal subgroups are `⊥` and `⊤`, giving
`normalOrderSum G = 1 + |G| < 2 * |G|`. -/
theorem not_isLeinster_of_isSimpleGroup (G : Type*) [Group G] [Fintype G] [hS : IsSimpleGroup G] :
    ¬ IsLeinster G := by
  classical
  intro hL
  unfold IsLeinster at hL
  have hne : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
  let botN : {H : Subgroup G // H.Normal} := ⟨⊥, Subgroup.normal_bot⟩
  let topN : {H : Subgroup G // H.Normal} := ⟨⊤, Subgroup.normal_top⟩
  have huniv : (Finset.univ : Finset {H : Subgroup G // H.Normal}) = {botN, topN} := by
    ext ⟨H, hH⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hS.eq_bot_or_eq_top_of_normal H hH with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hneN : botN ≠ topN := fun h => hne (congrArg Subtype.val h)
  have hsum_eq : ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1 = Nat.card botN.1 + Nat.card topN.1 := by
    calc ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1
        = ∑ H ∈ (Finset.univ : Finset {H : Subgroup G // H.Normal}), Nat.card H.1 := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
      _ = ∑ H ∈ ({botN, topN} : Finset _), Nat.card H.1 := by rw [huniv]
      _ = Nat.card botN.1 + Nat.card topN.1 := Finset.sum_pair hneN
  rw [hsum_eq] at hL
  have hbot_card : Nat.card botN.1 = 1 := by simp [botN]
  have htop_card : Nat.card topN.1 = Fintype.card G := by
    simp [topN, Nat.card_eq_fintype_card]
  rw [hbot_card, htop_card] at hL
  have h2le : 2 ≤ Fintype.card G := Fintype.one_lt_card
  omega

/-- **No Finite `p`-Group is a Leinster Group**:
For any prime `p` and finite `p`-group `G`, if `|G| = 1` then `normalOrderSum G = 1 ≠ 2`, while
if `|G| > 1` then `normalOrderSum G ≡ 1 (mod p)` whereas `2 * |G| ≡ 0 (mod p)`. -/
theorem not_isLeinster_of_isPGroup {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] [Fintype G]
    (hG : IsPGroup p G) :
    ¬ IsLeinster G := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  intro hL
  unfold IsLeinster at hL
  rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := G)) with h1 | hgt1
  · have _ : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let botN : {H : Subgroup G // H.Normal} := ⟨⊥, Subgroup.normal_bot⟩
    have hsum_eq : ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1 = Nat.card botN.1 := by
      refine Finset.sum_eq_single botN (fun H _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      exact absurd (Subtype.ext (Subgroup.eq_bot_of_subsingleton H.1)) hne
    have hL' : ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1 = 2 * Fintype.card G := by
      convert hL
    rw [hsum_eq] at hL'
    have hbot : Nat.card botN.1 = 1 := by simp [botN]
    rw [hbot, ← h1] at hL'
    omega
  · have hG_dvd : p ∣ Fintype.card G := by
      have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨k, hk_pos, hk_eq⟩ := hG.nontrivial_iff_card.mp hnt
      rw [Nat.card_eq_fintype_card] at hk_eq
      rw [hk_eq]
      exact dvd_pow_self p hk_pos.ne'
    let botN : {H : Subgroup G // H.Normal} := ⟨⊥, Subgroup.normal_bot⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun H : {H : Subgroup G // H.Normal} => Nat.card H.1) (Finset.mem_univ botN)
    have hrest_dvd : p ∣ ∑ H ∈ Finset.univ.erase botN, Nat.card H.1 := by
      refine Finset.dvd_sum fun H hH => ?_
      have hH_ne_bot : H.1 ≠ ⊥ := fun h => (Finset.mem_erase.mp hH).1 (Subtype.ext h)
      have hH_nt : Nontrivial H.1 := (Subgroup.nontrivial_iff_ne_bot H.1).mpr hH_ne_bot
      obtain ⟨k, hk_pos, hk_eq⟩ := (hG.to_subgroup H.1).nontrivial_iff_card.mp hH_nt
      rw [hk_eq]
      exact dvd_pow_self p hk_pos.ne'
    have hbot : Nat.card botN.1 = 1 := by simp [botN]
    rw [hbot] at hsplit
    have h2G_dvd : p ∣ 2 * Fintype.card G := dvd_mul_of_dvd_right hG_dvd 2
    rw [← hL, ← hsplit] at h2G_dvd
    have h1dvd : p ∣ 1 := (Nat.dvd_add_left hrest_dvd).mp h2G_dvd
    exact hp.not_dvd_one h1dvd

/-- **No Alternating Group `A_n` (`n ≥ 5`) is a Leinster Group**. -/
theorem not_isLeinster_alternatingGroup_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsLeinster (alternatingGroup (Fin n)) := by
  have _ : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa [Nat.card_eq_fintype_card] using hn)
  exact not_isLeinster_of_isSimpleGroup _

/-! ## Section 2: Cyclic Groups & Complete Classification of Abelian Leinster Groups (Leinster Theorem 2.1) -/

/-- Exact subgroup order sum of a finite cyclic group: `normalOrderSum G = σ₁(|G|)`. -/
theorem normalOrderSum_cyclic (G : Type*) [Group G] [Fintype G] [hcyc : IsCyclic G] :
    normalOrderSum G = ArithmeticFunction.sigma 1 (Fintype.card G) := by
  classical
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have hord_g : orderOf g = n := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    rw [← Nat.card_zpowers, htop]
    simp [n, Nat.card_eq_fintype_card]
  have hex_unique : ∀ d ∈ n.divisors,
      ∃! H : {H : Subgroup G // H.Normal}, Nat.card H.1 = d := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
    let Hd : Subgroup G := Subgroup.zpowers (g ^ (n / d))
    have hHd_norm : Hd.Normal := by
      constructor
      intro x hx y
      obtain ⟨k, rfl⟩ := hg y
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have : g ^ k * (g ^ (n / d)) ^ m * (g ^ k)⁻¹ = (g ^ (n / d)) ^ m := by
        rw [← zpow_natCast g (n / d), ← zpow_mul, ← zpow_add, ← zpow_neg, ← zpow_add]
        congr 1; ring
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m
    have hHd_card : Nat.card Hd = d := by
      rw [Nat.card_zpowers, orderOf_pow, hord_g]
      have hnd_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
      rw [Nat.gcd_eq_right hnd_dvd]
      exact Nat.div_div_self hdvd hn_pos.ne'
    refine ⟨⟨Hd, hHd_norm⟩, hHd_card, ?_⟩
    rintro ⟨H, _⟩ hH_card
    apply Subtype.ext
    have hle : H ≤ Hd := by
      intro x hx
      obtain ⟨k, rfl⟩ := hg x
      have hxpow : (g ^ k) ^ (d : ℤ) = 1 := by
        rw [zpow_natCast, ← hH_card]
        have h1 : (⟨g ^ k, hx⟩ : H) ^ Nat.card H = 1 := by
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        exact congrArg Subtype.val h1
      rw [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hord_g] at hxpow
      have hnd_dvd_k : ((n / d : ℕ) : ℤ) ∣ k := by
        obtain ⟨q, hq⟩ := hxpow
        refine ⟨q, ?_⟩
        have hnd : ((n / d : ℕ) : ℤ) * (d : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hmul : k * (d : ℤ) = (((n / d : ℕ) : ℤ) * q) * (d : ℤ) := by
          calc k * (d : ℤ) = (n : ℤ) * q := hq
            _ = ((n / d : ℕ) : ℤ) * (d : ℤ) * q := by rw [← hnd]
            _ = (((n / d : ℕ) : ℤ) * q) * (d : ℤ) := by ring
        exact mul_right_cancel₀ (by exact_mod_cast hd_pos.ne') hmul
      obtain ⟨q, rfl⟩ := hnd_dvd_k
      change g ^ (((n / d : ℕ) : ℤ) * q) ∈ Hd
      rw [zpow_mul, zpow_natCast]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) q
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hHd_card, hH_card])
  have hdvd_card : ∀ H : Subgroup G, Nat.card H ∣ n := by
    intro H
    have h1 := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := G)] at h1
  unfold normalOrderSum
  rw [ArithmeticFunction.sigma_one_apply]
  refine Finset.sum_bij (fun H _ => Nat.card H.1) ?_ ?_ ?_ ?_
  · intro H _
    exact Nat.mem_divisors.mpr ⟨hdvd_card H.1, hn_pos.ne'⟩
  · intro H₁ _ H₂ _ heq
    have hd_mem : Nat.card H₁.1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd_card H₁.1, hn_pos.ne'⟩
    obtain ⟨H₀, _, huniq⟩ := hex_unique _ hd_mem
    rw [huniq H₁ rfl, huniq H₂ heq.symm]
  · intro d hd
    obtain ⟨H₀, hH₀, _⟩ := hex_unique d hd
    exact ⟨H₀, Finset.mem_univ _, hH₀⟩
  · intro _ _; rfl

/-- **Cyclic Groups of Perfect Order are Leinster** (resolves `LeinsterGroup.lean` `sorry #1`). -/
theorem cyclic_of_perfect_is_leinster (G : Type*) [Group G] [Fintype G]
    [IsCyclic G] (h_perfect : Nat.Perfect (Fintype.card G)) :
    IsLeinster G := by
  unfold IsLeinster
  change normalOrderSum G = 2 * Fintype.card G
  rw [normalOrderSum_cyclic, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, h_perfect.1]
  ring

open scoped Classical in
/-- Helper: if a finite abelian group `G` has `|{x : G | x^p = 1}| ≤ p` for every prime `p`,
then `|{x : G | x^d = 1}| ≤ d` for every positive `d : ℕ` (and hence `G` is cyclic). -/
lemma isCyclic_of_card_pow_prime_eq_one_le (G : Type*) [CommGroup G] [Fintype G]
    (hprime : ∀ p : ℕ, p.Prime → (Finset.univ.filter (fun x : G => x ^ p = 1)).card ≤ p) :
    IsCyclic G := by
  classical
  have hall : ∀ d : ℕ, 0 < d → (Finset.univ.filter (fun x : G => x ^ d = 1)).card ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      by_cases hd1 : d = 1
      · subst hd1
        have hsub : Finset.univ.filter (fun x : G => x ^ 1 = 1) = {1} := by
          ext x; simp
        rw [hsub, Finset.card_singleton]
      · set p := d.minFac
        have hp : p.Prime := Nat.minFac_prime hd1
        have hp_dvd : p ∣ d := Nat.minFac_dvd d
        set e := d / p
        have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hd hp_dvd) hp.pos
        have he_lt : e < d := Nat.div_lt_self hd hp.one_lt
        have hpe : e * p = d := Nat.div_mul_cancel hp_dvd
        let Kd : Subgroup G :=
          { carrier := {x : G | x ^ d = 1}
            mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb, one_mul]
            one_mem' := by simp
            inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha, inv_one] }
        let Kp : Subgroup G :=
          { carrier := {x : G | x ^ p = 1}
            mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb, one_mul]
            one_mem' := by simp
            inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha, inv_one] }
        let Ke : Subgroup G :=
          { carrier := {x : G | x ^ e = 1}
            mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb, one_mul]
            one_mem' := by simp
            inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha, inv_one] }
        let φ : Kd →* Kp :=
          { toFun := fun x => ⟨x.1 ^ e, by
              change (x.1 ^ e) ^ p = 1
              rw [← pow_mul, hpe]; exact x.2⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun x y => Subtype.ext (mul_pow x.1 y.1 e) }
        have hcard_Kd : Nat.card Kd = (Finset.univ.filter (fun x : G => x ^ d = 1)).card := by
          rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype (fun x : G => x ^ d = 1)
        have hcard_Kp : Nat.card Kp = (Finset.univ.filter (fun x : G => x ^ p = 1)).card := by
          rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype (fun x : G => x ^ p = 1)
        have hcard_Ke : Nat.card Ke = (Finset.univ.filter (fun x : G => x ^ e = 1)).card := by
          rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype (fun x : G => x ^ e = 1)
        have hker_le : Nat.card φ.ker ≤ Nat.card Ke := by
          refine Nat.card_le_card_of_injective (fun x : φ.ker => (⟨x.1.1, by
            have hx : φ x.1 = 1 := x.2
            exact congrArg Subtype.val hx⟩ : Ke)) ?_
          intro a b hab
          exact Subtype.ext (Subtype.ext (congrArg (fun z : Ke => z.1) hab))
        have hrange_le : Nat.card φ.range ≤ Nat.card Kp :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        have hlag : Nat.card Kd = Nat.card φ.ker * Nat.card φ.range := by
          have hl := Subgroup.card_mul_index φ.ker
          have heq : φ.ker.index = Nat.card φ.range := by
            rw [Subgroup.index_eq_card]
            exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          rw [heq] at hl
          exact hl.symm
        rw [← hcard_Kd, hlag, ← hpe]
        exact Nat.mul_le_mul (hker_le.trans (hcard_Ke.symm ▸ ih e he_lt he_pos))
          (hrange_le.trans (hcard_Kp.symm ▸ hprime p hp))
  exact isCyclic_of_card_pow_eq_one_le (fun d hd => by
    have h := hall d hd
    simpa using h)

open scoped Classical in
/-- Helper: in a finite abelian `p`-group `Q` of exponent dividing `p` (`∀ q, q^p = 1`) with
`p < Fintype.card Q`, there exist at least `p + 1` distinct subgroups of index `p`. -/
lemma exists_p_add_one_subgroups_of_index_prime {p : ℕ} [hp : Fact p.Prime]
    (Q : Type*) [CommGroup Q] [Fintype Q]
    (hexp : ∀ q : Q, q ^ p = 1) (hgt : p < Fintype.card Q) :
    p + 1 ≤ (Finset.univ.filter (fun H : Subgroup Q => H.index = p)).card := by
  classical
  let _ : Module (ZMod p) (Additive Q) :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        show (1 : ZMod p).val • x = x
        rw [ZMod.val_one]; exact one_smul ℕ x
      mul_smul := fun a b x => by
        show (a * b).val • x = a.val • (b.val • x)
        have hpx : p • x = 0 := hexp (Additive.toMul x)
        have hmod : ∀ n : ℕ, (n % p) • x = n • x := fun n => by
          conv_rhs => rw [← Nat.div_add_mod n p]
          rw [add_nsmul, mul_nsmul, hpx, smul_zero, zero_add]
        rw [ZMod.val_mul, hmod (a.val * b.val), mul_comm a.val b.val, mul_nsmul]
      smul_zero := fun a => smul_zero a.val
      smul_add := fun a x y => smul_add a.val x y
      add_smul := fun a b x => by
        show (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, ← add_nsmul]
        have hpx : p • x = 0 := hexp (Additive.toMul x)
        have hmod : ∀ n : ℕ, (n % p) • x = n • x := fun n => by
          conv_rhs => rw [← Nat.div_add_mod n p]
          rw [add_nsmul, mul_nsmul, hpx, smul_zero, zero_add]
        exact hmod (a.val + b.val)
      zero_smul := fun x => by show (0 : ZMod p).val • x = 0; simp }
  have hdim_ge2 : 2 ≤ Module.finrank (ZMod p) (Additive Q) := by
    by_contra hlt
    have hle1 : Module.finrank (ZMod p) (Additive Q) ≤ 1 := by omega
    have hcard_eq : Nat.card (Additive Q) = (Nat.card (ZMod p)) ^ Module.finrank (ZMod p) (Additive Q) :=
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive Q)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card] at hcard_eq
    have hcard_add : Fintype.card (Additive Q) = Fintype.card Q :=
      Fintype.card_congr Additive.toMul
    have hpow : p ^ Module.finrank (ZMod p) (Additive Q) ≤ p := by
      simpa [pow_one] using Nat.pow_le_pow_right hp.out.pos hle1
    omega
  let b := Module.finBasis (ZMod p) (Additive Q)
  let r := Module.finrank (ZMod p) (Additive Q)
  have hr2 : 2 ≤ r := hdim_ge2
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let f_fin : ZMod p → (Q →* Multiplicative (ZMod p)) := fun t =>
    { toFun := fun q => Multiplicative.ofAdd (b.repr (Additive.ofMul q) i₀ + t * b.repr (Additive.ofMul q) i₁)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [ofMul_mul, map_add, Finsupp.coe_add, Pi.add_apply, mul_add]
        rw [← ofAdd_add]; congr 1; ring }
  let f_inf : Q →* Multiplicative (ZMod p) :=
    { toFun := fun q => Multiplicative.ofAdd (b.repr (Additive.ofMul q) i₁)
      map_one' := by simp
      map_mul' := fun x y => by simp only [ofMul_mul, map_add, Finsupp.coe_add, Pi.add_apply, ← ofAdd_add] }
  let e₀ : Q := Additive.toMul (b i₀)
  let e₁ : Q := Additive.toMul (b i₁)
  have he₀_0 : b.repr (Additive.ofMul e₀) i₀ = 1 := by simp [e₀]
  have he₀_1 : b.repr (Additive.ofMul e₀) i₁ = 0 := by
    simp [e₀, show i₁ ≠ i₀ by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])]
  have he₁_0 : b.repr (Additive.ofMul e₁) i₀ = 0 := by
    simp [e₁, show i₀ ≠ i₁ by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])]
  have he₁_1 : b.repr (Additive.ofMul e₁) i₁ = 1 := by simp [e₁]
  have hsurj_fin : ∀ t : ZMod p, Function.Surjective (f_fin t) := by
    intro t y
    set c : ZMod p := Multiplicative.toAdd y
    refine ⟨e₀ ^ c.val, ?_⟩
    change Multiplicative.ofAdd (b.repr (Additive.ofMul (e₀ ^ c.val)) i₀ +
      t * b.repr (Additive.ofMul (e₀ ^ c.val)) i₁) = y
    have hpow : Additive.ofMul (e₀ ^ c.val) = c.val • Additive.ofMul e₀ := by
      simp [ofMul_pow]
    rw [hpow, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, he₀_0, he₀_1]
    simp [c]
  have hsurj_inf : Function.Surjective f_inf := by
    intro y
    set c : ZMod p := Multiplicative.toAdd y
    refine ⟨e₁ ^ c.val, ?_⟩
    change Multiplicative.ofAdd (b.repr (Additive.ofMul (e₁ ^ c.val)) i₁) = y
    have hpow : Additive.ofMul (e₁ ^ c.val) = c.val • Additive.ofMul e₁ := by
      simp [ofMul_pow]
    rw [hpow, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, he₁_1]
    simp [c]
  have hidx_fin : ∀ t : ZMod p, (f_fin t).ker.index = p := by
    intro t
    rw [Subgroup.index_eq_card]
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (f_fin t) (hsurj_fin t)).toEquiv
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card p
  have hidx_inf : f_inf.ker.index = p := by
    rw [Subgroup.index_eq_card]
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f_inf hsurj_inf).toEquiv
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card p
  let Kset : Finset (Subgroup Q) :=
    insert f_inf.ker (Finset.univ.image (fun t : ZMod p => (f_fin t).ker))
  have hnot_mem : f_inf.ker ∉ Finset.univ.image (fun t : ZMod p => (f_fin t).ker) := by
    rw [Finset.mem_image]
    rintro ⟨t, _, heq⟩
    have he₀_ker : e₀ ∈ f_inf.ker := by
      change Multiplicative.ofAdd (b.repr (Additive.ofMul e₀) i₁) = 1
      rw [he₀_1]; rfl
    rw [← heq] at he₀_ker
    have h0 : b.repr (Additive.ofMul e₀) i₀ + t * b.repr (Additive.ofMul e₀) i₁ = 0 :=
      Multiplicative.ofAdd.injective he₀_ker
    rw [he₀_0, he₀_1, mul_zero, add_zero] at h0
    exact one_ne_zero h0
  have hinj : Function.Injective (fun t : ZMod p => (f_fin t).ker) := by
    intro t₁ t₂ heq
    let w : Q := e₁ * e₀ ^ ((-t₁ : ZMod p).val)
    have hw1 : w ∈ (f_fin t₁).ker := by
      change Multiplicative.ofAdd (b.repr (Additive.ofMul w) i₀ +
        t₁ * b.repr (Additive.ofMul w) i₁) = Multiplicative.ofAdd 0
      congr 1
      have hw_add : Additive.ofMul w = Additive.ofMul e₁ + (-t₁ : ZMod p).val • Additive.ofMul e₀ := by
        simp [w, ofMul_mul, ofMul_pow]
      rw [hw_add, map_add, map_nsmul]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply]
      simp only [he₁_0, he₁_1, he₀_0, he₀_1, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
        ZMod.natCast_zmod_val]
      exact neg_add_cancel t₁
    dsimp only at heq
    rw [heq] at hw1
    have hw2 : b.repr (Additive.ofMul w) i₀ + t₂ * b.repr (Additive.ofMul w) i₁ = 0 :=
      Multiplicative.ofAdd.injective hw1
    have hw_add : Additive.ofMul w = Additive.ofMul e₁ + (-t₁ : ZMod p).val • Additive.ofMul e₀ := by
      simp [w, ofMul_mul, ofMul_pow]
    rw [hw_add, map_add, map_nsmul] at hw2
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply] at hw2
    simp only [he₁_0, he₁_1, he₀_0, he₀_1, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      ZMod.natCast_zmod_val] at hw2
    exact neg_add_eq_zero.mp hw2
  have hKcard : Kset.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, ZMod.card p]
  have hKsub : Kset ⊆ Finset.univ.filter (fun H : Subgroup Q => H.index = p) := by
    intro H hH
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_insert, Finset.mem_image] at hH
    rcases hH with rfl | ⟨t, _, rfl⟩
    · exact hidx_inf
    · exact hidx_fin t
  exact hKcard ▸ Finset.card_le_card hKsub

/-- **Leinster (2001) Theorem 2.1 — Complete Classification of Abelian Leinster Groups**
(resolves `LeinsterGroup.lean` `sorry #2`):
A finite abelian group `G` is a Leinster group IF AND ONLY IF `G` is cyclic and `|G|` is a
perfect number. -/
theorem abelian_is_leinster_iff_cyclic_perfect (G : Type*) [CommGroup G] [Fintype G] :
    IsLeinster G ↔ IsCyclic G ∧ Nat.Perfect (Fintype.card G) := by
  classical
  constructor
  · intro hL
    have hcyc : IsCyclic G := by
      by_contra hnotcyc
      have hex_p : ∃ p : ℕ, p.Prime ∧ p < (Finset.univ.filter (fun x : G => x ^ p = 1)).card := by
        by_contra hall
        push Not at hall
        exact hnotcyc (isCyclic_of_card_pow_prime_eq_one_le G hall)
      obtain ⟨p, hp, hker_gt⟩ := hex_p
      have _ : Fact p.Prime := ⟨hp⟩
      let f : G →* G := powMonoidHom p
      let Q := G ⧸ f.range
      have hker_card : Nat.card f.ker = (Finset.univ.filter (fun x : G => x ^ p = 1)).card := by
        have heq : (f.ker : Type _) ≃ {x : G // x ^ p = 1} := Equiv.refl _
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hQ_card : Fintype.card Q = Nat.card f.ker := by
        have h1 := Subgroup.card_mul_index f.ker
        have h2 := Subgroup.card_mul_index f.range
        have hker_idx : f.ker.index = Nat.card f.range := by
          rw [Subgroup.index_eq_card]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
        rw [hker_idx] at h1
        rw [Subgroup.index_eq_card] at h2
        change Nat.card f.range * Nat.card Q = Nat.card G at h2
        rw [Nat.card_eq_fintype_card (α := Q)] at h2
        have hrange_pos : 0 < Nat.card f.range := Nat.card_pos
        have hmul : Nat.card f.range * Fintype.card Q = Nat.card f.range * Nat.card f.ker := by
          linarith
        exact Nat.eq_of_mul_eq_mul_left hrange_pos hmul
      have hQ_gt : p < Fintype.card Q := by omega
      have hQ_exp : ∀ q : Q, q ^ p = 1 := by
        intro q
        refine QuotientGroup.induction_on q fun x => ?_
        change QuotientGroup.mk (x ^ p) = 1
        rw [QuotientGroup.eq_one_iff]
        exact ⟨x, rfl⟩
      have hQ_sub := exists_p_add_one_subgroups_of_index_prime Q hQ_exp hQ_gt
      let π := QuotientGroup.mk' f.range
      let S_Q := Finset.univ.filter (fun H : Subgroup Q => H.index = p)
      let S_G : Finset {H : Subgroup G // H.Normal} :=
        S_Q.image (fun H => ⟨H.comap π, Subgroup.normal_of_isMulCommutative _⟩)
      have hcomap_inj : Function.Injective (fun H : Subgroup Q =>
          (⟨H.comap π, Subgroup.normal_of_isMulCommutative _⟩ : {H : Subgroup G // H.Normal})) := by
        intro H₁ H₂ heq
        have h1 : H₁.comap π = H₂.comap π := congrArg Subtype.val heq
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective f.range q
        exact SetLike.ext_iff.mp h1 x
      have hSG_card : p + 1 ≤ S_G.card := by
        rw [Finset.card_image_of_injective _ hcomap_inj]; exact hQ_sub
      have hSG_idx : ∀ H ∈ S_G, H.1.index = p := by
        intro H hH
        obtain ⟨H', hH'Q, rfl⟩ := Finset.mem_image.mp hH
        rw [Subgroup.index_comap_of_surjective H' (QuotientGroup.mk'_surjective f.range)]
        exact (Finset.mem_filter.mp hH'Q).2
      have hSG_ord : ∀ H ∈ S_G, Nat.card H.1 = Fintype.card G / p := by
        intro H hH
        have hlag := Subgroup.card_mul_index H.1
        rw [hSG_idx H hH, Nat.card_eq_fintype_card (α := G)] at hlag
        exact Nat.eq_div_of_mul_eq_left hp.ne_zero hlag
      have hQ_dvd : Fintype.card Q ∣ Fintype.card G := by
        have h2 := Subgroup.card_mul_index f.range
        rw [Subgroup.index_eq_card] at h2
        change Nat.card f.range * Nat.card Q = Nat.card G at h2
        rw [Nat.card_eq_fintype_card (α := Q), Nat.card_eq_fintype_card (α := G)] at h2
        exact ⟨Nat.card f.range, by linarith⟩
      have hQp : IsPGroup p Q := fun q => ⟨1, by simpa using hQ_exp q⟩
      have hp_dvd_G : p ∣ Fintype.card G := by
        obtain ⟨r, hr_pos, hr_eq⟩ := hQp.nontrivial_iff_card.mp
          (Fintype.one_lt_card_iff_nontrivial.mp (by have := hp.one_lt; omega))
        rw [Nat.card_eq_fintype_card] at hr_eq
        exact dvd_trans (hr_eq ▸ dvd_pow_self p hr_pos.ne') hQ_dvd
      have hG_ge_p2 : p * p ≤ Fintype.card G := by
        obtain ⟨r, hr_eq⟩ := IsPGroup.iff_card.mp hQp
        rw [Nat.card_eq_fintype_card] at hr_eq
        have hr2 : 2 ≤ r := by
          by_contra hr1
          have : p ^ r ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
          simp only [pow_one] at this
          omega
        have hp2_le_Q : p * p ≤ Fintype.card Q := by
          rw [hr_eq, ← sq]; exact Nat.pow_le_pow_right hp.pos hr2
        exact hp2_le_Q.trans (Nat.le_of_dvd Fintype.card_pos hQ_dvd)
      have hdiv_ge2 : 2 ≤ Fintype.card G / p := by
        have := Nat.div_le_div_right (c := p) hG_ge_p2
        rw [Nat.mul_div_cancel p hp.pos] at this
        have := hp.two_le; omega
      let botN : {H : Subgroup G // H.Normal} := ⟨⊥, Subgroup.normal_bot⟩
      let topN : {H : Subgroup G // H.Normal} := ⟨⊤, Subgroup.normal_top⟩
      have hbot_not : botN ∉ S_G := by
        intro hmem
        have := hSG_ord botN hmem
        have h1 : Nat.card botN.1 = 1 := by simp [botN]
        omega
      have htop_not : topN ∉ S_G := by
        intro hmem
        have hidx := hSG_idx topN hmem
        have h1 : topN.1.index = 1 := Subgroup.index_top
        have := hp.one_lt; omega
      have hbot_ne_top : botN ≠ topN := by
        intro h
        have h1 : Nat.card botN.1 = Nat.card topN.1 := congrArg (fun X => Nat.card X.1) h
        simp [botN, topN, Nat.card_eq_fintype_card] at h1
        have := hp.two_le; nlinarith
      let T : Finset {H : Subgroup G // H.Normal} := insert botN (insert topN S_G)
      have hsum_le : ∑ H ∈ T, Nat.card H.1 ≤ ∑ H : {H : Subgroup G // H.Normal}, Nat.card H.1 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hT_sum : ∑ H ∈ T, Nat.card H.1 =
          1 + Fintype.card G + S_G.card * (Fintype.card G / p) := by
        have hbot_not2 : botN ∉ insert topN S_G := by
          simp [Finset.mem_insert, hbot_ne_top, hbot_not]
        rw [Finset.sum_insert hbot_not2, Finset.sum_insert htop_not]
        have hbot1 : Nat.card botN.1 = 1 := by simp [botN]
        have htopG : Nat.card topN.1 = Fintype.card G := by simp [topN, Nat.card_eq_fintype_card]
        have hSsum : ∑ H ∈ S_G, Nat.card H.1 = S_G.card * (Fintype.card G / p) := by
          calc ∑ H ∈ S_G, Nat.card H.1
              = ∑ _H ∈ S_G, (Fintype.card G / p) := Finset.sum_congr rfl hSG_ord
            _ = S_G.card * (Fintype.card G / p) := by rw [Finset.sum_const, smul_eq_mul]
        rw [hbot1, htopG, hSsum]; ring
      have hge_big : (p + 1) * (Fintype.card G / p) ≤ S_G.card * (Fintype.card G / p) :=
        Nat.mul_le_mul_right _ hSG_card
      have hmul_div : p * (Fintype.card G / p) = Fintype.card G := Nat.mul_div_cancel' hp_dvd_G
      have hgt_2G : 2 * Fintype.card G < ∑ H ∈ T, Nat.card H.1 := by
        rw [hT_sum]
        have : (p + 1) * (Fintype.card G / p) = Fintype.card G + Fintype.card G / p := by
          rw [add_mul, one_mul, hmul_div]
        omega
      unfold IsLeinster at hL
      omega
    refine ⟨hcyc, ?_⟩
    unfold IsLeinster at hL
    change normalOrderSum G = 2 * Fintype.card G at hL
    rw [normalOrderSum_cyclic, ArithmeticFunction.sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self] at hL
    exact ⟨by omega, Fintype.card_pos⟩
  · rintro ⟨hcyc, hperf⟩
    exact cyclic_of_perfect_is_leinster G hperf

/-! ## Section 3: Dihedral Groups & Exact Bridge to Odd Perfect Numbers (UPINT-B1) -/

/-- Exact normal-subgroup order sum of `DihedralGroup n` for ODD `n`:
`normalOrderSum (DihedralGroup n) = σ₁(n) + 2 * n`. -/
theorem normalOrderSum_dihedral_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    normalOrderSum (DihedralGroup n) = ArithmeticFunction.sigma 1 n + 2 * n := by
  classical
  let R : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))
  have hR_mem : ∀ x : DihedralGroup n, x ∈ R ↔ ∃ i : ZMod n, x = DihedralGroup.r i := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod n), by dsimp only; rw [DihedralGroup.r_one_zpow]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(i.val : ℤ), by dsimp only; rw [DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hsubR_norm : ∀ H : Subgroup (DihedralGroup n), H ≤ R → H.Normal := by
    intro H hHR
    constructor
    intro x hx g
    obtain ⟨i, rfl⟩ := (hR_mem x).mp (hHR hx)
    cases g with
    | r j =>
      have : DihedralGroup.r j * DihedralGroup.r i * (DihedralGroup.r j)⁻¹ = DihedralGroup.r i := by
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]; congr 1; ring
      rwa [this]
    | sr j =>
      have : DihedralGroup.sr j * DihedralGroup.r i * (DihedralGroup.sr j)⁻¹ = (DihedralGroup.r i)⁻¹ := by
        rw [DihedralGroup.inv_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
        congr 1; ring
      rw [this]
      exact H.inv_mem hx
  have hnotR_top : ∀ H : Subgroup (DihedralGroup n), H.Normal → ¬ H ≤ R → H = ⊤ := by
    intro H hH hnot
    have hex_sr : ∃ i : ZMod n, DihedralGroup.sr i ∈ H := by
      by_contra hno
      push Not at hno
      apply hnot
      intro x hx
      cases x with
      | r i => exact (hR_mem _).mpr ⟨i, rfl⟩
      | sr i => exact absurd hx (hno i)
    obtain ⟨i, hiH⟩ := hex_sr
    have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
    have hunit2 : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop2
    have hall_sr : ∀ j : ZMod n, DihedralGroup.sr j ∈ H := by
      intro j
      obtain ⟨u, hu⟩ := hunit2
      set k : ZMod n := (u⁻¹ : (ZMod n)ˣ) * (i - j)
      have hconj := hH.conj_mem (DihedralGroup.sr i) hiH (DihedralGroup.r k)
      have hcalc : DihedralGroup.r k * DihedralGroup.sr i * (DihedralGroup.r k)⁻¹ =
          DihedralGroup.sr (i - 2 * k) := by
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        congr 1; ring
      have h2k : 2 * k = i - j := by
        change (2 : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) * (i - j)) = i - j
        rw [← hu, ← mul_assoc]
        have : (u : ZMod n) * (u⁻¹ : (ZMod n)ˣ) = 1 := Units.mul_inv u
        rw [this, one_mul]
      rw [hcalc, h2k, sub_sub_cancel] at hconj
      exact hconj
    rw [eq_top_iff]
    intro x _
    cases x with
    | sr j => exact hall_sr j
    | r j =>
      have : DihedralGroup.r j = DihedralGroup.sr 0 * DihedralGroup.sr j := by
        rw [DihedralGroup.sr_mul_sr, sub_zero]
      rw [this]
      exact H.mul_mem (hall_sr 0) (hall_sr j)
  let topN : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨⊤, Subgroup.normal_top⟩
  have htop_not_le : ¬ (⊤ : Subgroup (DihedralGroup n)) ≤ R := by
    intro hle
    have hmem := (hR_mem (DihedralGroup.sr 0)).mp (hle trivial)
    rcases hmem with ⟨i, hi⟩
    cases hi
  unfold normalOrderSum
  rw [← Finset.add_sum_erase Finset.univ
    (fun H : {H : Subgroup (DihedralGroup n) // H.Normal} => Nat.card H.1)
    (Finset.mem_univ topN)]
  have htop_card : Nat.card topN.1 = 2 * n := by
    simp [topN, Nat.card_eq_fintype_card, DihedralGroup.card]
  have hR_card : Fintype.card R = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have _ : IsCyclic R := isCyclic_zpowers _
  have hsum_R : ∑ H ∈ Finset.univ.erase topN, Nat.card H.1 = normalOrderSum R := by
    unfold normalOrderSum
    refine Finset.sum_bij (fun H _ => ⟨H.1.subgroupOf R, Subgroup.normal_of_isMulCommutative _⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro H₁ hH₁ H₂ hH₂ heq
      have hle1 : H₁.1 ≤ R := by
        by_contra hnot
        exact (Finset.mem_erase.mp hH₁).1 (Subtype.ext (hnotR_top H₁.1 H₁.2 hnot))
      have hle2 : H₂.1 ≤ R := by
        by_contra hnot
        exact (Finset.mem_erase.mp hH₂).1 (Subtype.ext (hnotR_top H₂.1 H₂.2 hnot))
      have hsub : H₁.1.subgroupOf R = H₂.1.subgroupOf R := congrArg Subtype.val heq
      apply Subtype.ext
      ext x
      constructor
      · intro hx; exact SetLike.ext_iff.mp hsub ⟨x, hle1 hx⟩ |>.mp hx
      · intro hx; exact SetLike.ext_iff.mp hsub ⟨x, hle2 hx⟩ |>.mpr hx
    · intro K _
      let H : Subgroup (DihedralGroup n) := K.1.map R.subtype
      have hHR : H ≤ R := by
        rintro x ⟨y, _, rfl⟩; exact y.2
      have hH_norm : H.Normal := hsubR_norm H hHR
      have hH_ne : (⟨H, hH_norm⟩ : {H : Subgroup (DihedralGroup n) // H.Normal}) ≠ topN := by
        intro heq
        have : H = ⊤ := congrArg Subtype.val heq
        exact htop_not_le (this ▸ hHR)
      refine ⟨⟨H, hH_norm⟩, Finset.mem_erase.mpr ⟨hH_ne, Finset.mem_univ _⟩, ?_⟩
      apply Subtype.ext
      ext ⟨x, hx⟩
      simp [H, Subgroup.mem_subgroupOf, hx]
    · intro H hH
      have hle : H.1 ≤ R := by
        by_contra hnot
        exact (Finset.mem_erase.mp hH).1 (Subtype.ext (hnotR_top H.1 H.2 hnot))
      refine Nat.card_congr
        { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  rw [htop_card, hsum_R, normalOrderSum_cyclic R, hR_card, add_comm]

/-- **Leinster (2001) Odd-Perfect Bridge (UPINT-B1)** (resolves `LeinsterGroup.lean` `sorry #4`):
For every `n ≥ 1`, `DihedralGroup n` is a Leinster group IF AND ONLY IF `n` is an
**odd perfect number** (`Nat.Perfect n ∧ Odd n`). -/
theorem dihedral_is_leinster_iff_odd_perfect (n : ℕ) [NeZero n] :
    IsLeinster (DihedralGroup n) ↔ Nat.Perfect n ∧ Odd n := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hm_pos : 0 < m := by omega
    constructor
    · intro hL
      exfalso
      have h2dvd : 2 ∣ n := ⟨m, by omega⟩
      let mod2 : ZMod n →+* ZMod 2 := ZMod.castHom h2dvd (ZMod 2)
      let φR : DihedralGroup n →* Multiplicative (ZMod 2) :=
        { toFun := fun g => match g with
            | DihedralGroup.r _ => Multiplicative.ofAdd 0
            | DihedralGroup.sr _ => Multiplicative.ofAdd 1
          map_one' := rfl
          map_mul' := fun a b => by
            cases a <;> cases b <;> (
              simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
                DihedralGroup.sr_mul_sr, ← ofAdd_add]
              try decide) }
      let φ0 : DihedralGroup n →* Multiplicative (ZMod 2) :=
        { toFun := fun g => match g with
            | DihedralGroup.r i => Multiplicative.ofAdd (mod2 i)
            | DihedralGroup.sr i => Multiplicative.ofAdd (mod2 i)
          map_one' := by change Multiplicative.ofAdd (mod2 0) = 1; simp
          map_mul' := fun a b => by
            cases a with
            | r i => cases b with
              | r j => simp [DihedralGroup.r_mul_r, map_add, ← ofAdd_add]
              | sr j =>
                simp only [DihedralGroup.r_mul_sr, map_sub, ← ofAdd_add]
                congr 1; rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
            | sr i => cases b with
              | r j => simp [DihedralGroup.sr_mul_r, map_add, ← ofAdd_add]
              | sr j =>
                simp only [DihedralGroup.sr_mul_sr, map_sub, ← ofAdd_add]
                congr 1; rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm] }
      let φ1 : DihedralGroup n →* Multiplicative (ZMod 2) :=
        { toFun := fun g => match g with
            | DihedralGroup.r i => Multiplicative.ofAdd (mod2 i)
            | DihedralGroup.sr i => Multiplicative.ofAdd (mod2 i + 1)
          map_one' := by change Multiplicative.ofAdd (mod2 0) = 1; simp
          map_mul' := fun a b => by
            cases a with
            | r i => cases b with
              | r j => simp [DihedralGroup.r_mul_r, map_add, ← ofAdd_add]
              | sr j =>
                simp only [DihedralGroup.r_mul_sr, map_sub, ← ofAdd_add]
                congr 1
                have hneg : -(mod2 i) = mod2 i := CharTwo.neg_eq _
                rw [sub_eq_add_neg, hneg]; ring
            | sr i => cases b with
              | r j =>
                simp only [DihedralGroup.sr_mul_r, map_add, ← ofAdd_add]
                congr 1; ring
              | sr j =>
                simp only [DihedralGroup.sr_mul_sr, map_sub, ← ofAdd_add]
                congr 1
                have hneg : -(mod2 i) = mod2 i := CharTwo.neg_eq _
                have h2 : (1 : ZMod 2) + 1 = 0 := by decide
                calc mod2 j - mod2 i = mod2 j + mod2 i := by rw [sub_eq_add_neg, hneg]
                  _ = mod2 j + mod2 i + 0 := (add_zero _).symm
                  _ = mod2 j + mod2 i + (1 + 1) := by rw [h2]
                  _ = mod2 i + 1 + (mod2 j + 1) := by ring }
      have hsurjR : Function.Surjective φR := fun y => by
        fin_cases y
        · exact ⟨DihedralGroup.r 0, rfl⟩
        · exact ⟨DihedralGroup.sr 0, rfl⟩
      have hsurj0 : Function.Surjective φ0 := fun y => by
        fin_cases y
        · exact ⟨DihedralGroup.r 0, by change Multiplicative.ofAdd (mod2 0) = 1; simp⟩
        · exact ⟨DihedralGroup.r 1, by
            change Multiplicative.ofAdd (mod2 1) = Multiplicative.ofAdd 1
            rw [map_one]⟩
      have hsurj1 : Function.Surjective φ1 := fun y => by
        fin_cases y
        · exact ⟨DihedralGroup.r 0, by change Multiplicative.ofAdd (mod2 0) = 1; simp⟩
        · exact ⟨DihedralGroup.r 1, by
            change Multiplicative.ofAdd (mod2 1) = Multiplicative.ofAdd 1
            rw [map_one]⟩
      have hcard_ker : ∀ φ : DihedralGroup n →* Multiplicative (ZMod 2),
          Function.Surjective φ → Nat.card φ.ker = n := by
        intro φ hsurj
        have hlag := Subgroup.card_mul_index φ.ker
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
          DihedralGroup.nat_card] at hlag
        have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]; exact ZMod.card 2
        rw [h2] at hlag
        omega
      let N_bot : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨⊥, Subgroup.normal_bot⟩
      let N_top : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨⊤, Subgroup.normal_top⟩
      let N_R : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨φR.ker, φR.normal_ker⟩
      let N_0 : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨φ0.ker, φ0.normal_ker⟩
      let N_1 : {H : Subgroup (DihedralGroup n) // H.Normal} := ⟨φ1.ker, φ1.normal_ker⟩
      have hne_R0 : N_R ≠ N_0 := by
        intro h
        have hker : φR.ker = φ0.ker := congrArg Subtype.val h
        have h1 : DihedralGroup.r 1 ∈ φ0.ker := hker ▸ (rfl : DihedralGroup.r 1 ∈ φR.ker)
        have h2 : mod2 1 = 0 := Multiplicative.ofAdd.injective h1
        rw [map_one] at h2; exact one_ne_zero h2
      have hne_R1 : N_R ≠ N_1 := by
        intro h
        have hker : φR.ker = φ1.ker := congrArg Subtype.val h
        have h1 : DihedralGroup.r 1 ∈ φ1.ker := hker ▸ (rfl : DihedralGroup.r 1 ∈ φR.ker)
        have h2 : mod2 1 = 0 := Multiplicative.ofAdd.injective h1
        rw [map_one] at h2; exact one_ne_zero h2
      have hne_01 : N_0 ≠ N_1 := by
        intro h
        have hker : φ0.ker = φ1.ker := congrArg Subtype.val h
        have h0 : DihedralGroup.sr 0 ∈ φ0.ker := by
          change Multiplicative.ofAdd (mod2 0) = 1; simp
        have h1 : DihedralGroup.sr 0 ∈ φ1.ker := hker ▸ h0
        have h2 : mod2 0 + 1 = 0 := Multiplicative.ofAdd.injective h1
        rw [_root_.map_zero, zero_add] at h2; exact one_ne_zero h2
      have hcardR : Nat.card N_R.1 = n := hcard_ker φR hsurjR
      have hcard0 : Nat.card N_0.1 = n := hcard_ker φ0 hsurj0
      have hcard1 : Nat.card N_1.1 = n := hcard_ker φ1 hsurj1
      have hcardBot : Nat.card N_bot.1 = 1 := by simp [N_bot]
      have hcardTop : Nat.card N_top.1 = 2 * n := by
        simp [N_top, Nat.card_eq_fintype_card, DihedralGroup.card]
      have hn2 : 2 ≤ n := by omega
      have hne_bot_top : N_bot ≠ N_top := fun h => by
        have := congrArg (fun X => Nat.card X.1) h; omega
      have hne_bot_R : N_bot ≠ N_R := fun h => by
        have := congrArg (fun X => Nat.card X.1) h; omega
      have hne_bot_0 : N_bot ≠ N_0 := fun h => by
        have := congrArg (fun X => Nat.card X.1) h; omega
      have hne_bot_1 : N_bot ≠ N_1 := fun h => by
        have := congrArg (fun X => Nat.card X.1) h; omega
      have hne_top_R : N_top ≠ N_R := fun h => by
        have := congrArg (fun X => Nat.card X.1) h; omega
      have hne_top_0 : N_top ≠ N_0 := fun h => by
        have := congrArg (fun X => Nat.card X.1) h; omega
      have hne_top_1 : N_top ≠ N_1 := fun h => by
        have := congrArg (fun X => Nat.card X.1) h; omega
      let T : Finset {H : Subgroup (DihedralGroup n) // H.Normal} := {N_bot, N_top, N_R, N_0, N_1}
      have hsum_le : ∑ H ∈ T, Nat.card H.1 ≤ ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H.1 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hT_sum : ∑ H ∈ T, Nat.card H.1 = 1 + 2 * n + n + n + n := by
        simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          hne_bot_top, hne_bot_R, hne_bot_0, hne_bot_1, hne_top_R, hne_top_0, hne_top_1,
          hne_R0, hne_R1, hne_01, not_false_eq_true, and_self, Finset.sum_singleton,
          hcardBot, hcardTop, hcardR, hcard0, hcard1]
        ring
      unfold IsLeinster at hL
      rw [DihedralGroup.card] at hL
      omega
    · rintro ⟨_, hodd⟩
      exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨m, hm⟩)
  · unfold IsLeinster
    change normalOrderSum (DihedralGroup n) = 2 * Fintype.card (DihedralGroup n) ↔ _
    rw [normalOrderSum_dihedral_odd hodd, DihedralGroup.card,
      ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    constructor
    · intro heq
      exact ⟨⟨by omega, hn_pos⟩, hodd⟩
    · rintro ⟨hperf, _⟩
      have := hperf.1
      omega

/-! ## Section 4: Coprime Direct Product Multiplicativity & Explicit Non-Abelian Leinster Group `S₃ × C₅` -/

/-- In a direct product `A × B` of finite groups of coprime orders, every subgroup `H ≤ A × B`
splits as `H = (H.comap inl).prod (H.comap inr)`. -/
lemma subgroup_prod_eq_comap_prod_of_coprime {A B : Type*} [Group A] [Group B]
    [Fintype A] [Fintype B] (hcop : (Fintype.card A).Coprime (Fintype.card B))
    (H : Subgroup (A × B)) :
    H = (H.comap (MonoidHom.inl A B)).prod (H.comap (MonoidHom.inr A B)) := by
  ext ⟨a, b⟩
  constructor
  · intro hab
    set m := Fintype.card A
    set n := Fintype.card B
    have hpow_a : a ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one
    have hpow_b : b ^ (n : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one
    have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
      have h := Nat.gcd_eq_gcd_ab m n
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    have ha1 : (a, (1 : B)) ∈ H := by
      have hmem : (a, b) ^ ((n : ℤ) * Nat.gcdB m n) ∈ H := H.zpow_mem hab _
      have heq : (a, b) ^ ((n : ℤ) * Nat.gcdB m n) = (a, (1 : B)) := by
        refine Prod.ext ?_ ?_
        · change a ^ ((n : ℤ) * Nat.gcdB m n) = a
          have hexp : (n : ℤ) * Nat.gcdB m n = 1 - (m : ℤ) * Nat.gcdA m n := by linarith
          rw [hexp, zpow_sub, zpow_one, zpow_mul, hpow_a, one_zpow, inv_one, mul_one]
        · change b ^ ((n : ℤ) * Nat.gcdB m n) = 1
          rw [zpow_mul, hpow_b, one_zpow]
      rwa [heq] at hmem
    have h1b : ((1 : A), b) ∈ H := by
      have hmem : (a, (1 : B))⁻¹ * (a, b) ∈ H := H.mul_mem (H.inv_mem ha1) hab
      simpa using hmem
    exact ⟨ha1, h1b⟩
  · rintro ⟨ha, hb⟩
    have hmul : (a, (1 : B)) * ((1 : A), b) = (a, b) := by simp
    rw [← hmul]
    exact H.mul_mem ha hb

/-- **Exact Multiplicativity of `normalOrderSum` on Coprime Direct Products**:
If `Nat.Coprime |A| |B|`, then `normalOrderSum (A × B) = normalOrderSum A * normalOrderSum B`. -/
theorem normalOrderSum_prod_of_coprime (A B : Type*) [Group A] [Group B] [Fintype A] [Fintype B]
    (hcop : (Fintype.card A).Coprime (Fintype.card B)) :
    normalOrderSum (A × B) = normalOrderSum A * normalOrderSum B := by
  classical
  unfold normalOrderSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun H _ =>
      ((⟨H.1.comap (MonoidHom.inl A B), H.2.comap _⟩ : {H₁ : Subgroup A // H₁.Normal}),
       (⟨H.1.comap (MonoidHom.inr A B), H.2.comap _⟩ : {H₂ : Subgroup B // H₂.Normal}))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro H₁ _ H₂ _ heq
    have h1 : H₁.1.comap (MonoidHom.inl A B) = H₂.1.comap (MonoidHom.inl A B) :=
      congrArg (fun p => p.1.1) heq
    have h2 : H₁.1.comap (MonoidHom.inr A B) = H₂.1.comap (MonoidHom.inr A B) :=
      congrArg (fun p => p.2.1) heq
    apply Subtype.ext
    rw [subgroup_prod_eq_comap_prod_of_coprime hcop H₁.1,
      subgroup_prod_eq_comap_prod_of_coprime hcop H₂.1, h1, h2]
  · rintro ⟨⟨H₁, hH₁⟩, ⟨H₂, hH₂⟩⟩ _
    have _ : H₁.Normal := hH₁
    have _ : H₂.Normal := hH₂
    refine ⟨⟨H₁.prod H₂, inferInstance⟩, Finset.mem_univ _, ?_⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext a; simp [Subgroup.mem_prod]
    · ext b; simp [Subgroup.mem_prod]
  · intro H _
    have hsplit := subgroup_prod_eq_comap_prod_of_coprime hcop H.1
    set H₁ := H.1.comap (MonoidHom.inl A B)
    set H₂ := H.1.comap (MonoidHom.inr A B)
    have hequiv : (H.1 : Type _) ≃ H₁ × H₂ :=
      { toFun := fun x =>
          let hx : x.1 ∈ H₁.prod H₂ := hsplit ▸ x.2
          (⟨x.1.1, hx.1⟩, ⟨x.1.2, hx.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), hsplit.symm ▸ ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr hequiv, Nat.card_prod]

/-- **Explicit Non-Abelian Leinster Group `S₃ × C₅`** (`DihedralGroup 3 × Multiplicative (ZMod 5)`,
order 30, normal-subgroup order sum `10 * 6 = 60`, resolves `LeinsterGroup.lean` `sorry #3`). -/
theorem exists_nonabelian_leinster_group :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G),
      IsLeinster G ∧ ¬ ∀ (a b : G), a * b = b * a := by
  let G := DihedralGroup 3 × Multiplicative (ZMod 5)
  refine ⟨G, inferInstance, inferInstance, ?_, ?_⟩
  · unfold IsLeinster
    change normalOrderSum G = 2 * Fintype.card G
    have hcop : (Fintype.card (DihedralGroup 3)).Coprime (Fintype.card (Multiplicative (ZMod 5))) := by
      rw [DihedralGroup.card]
      have h5 : Fintype.card (Multiplicative (ZMod 5)) = 5 := by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 5]
      rw [h5]
      decide
    rw [normalOrderSum_prod_of_coprime _ _ hcop,
      normalOrderSum_dihedral_odd (by decide : Odd 3),
      normalOrderSum_cyclic (Multiplicative (ZMod 5))]
    have h5 : Fintype.card (Multiplicative (ZMod 5)) = 5 := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 5]
    rw [Fintype.card_prod, DihedralGroup.card, h5]
    have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
    have hs5 : ArithmeticFunction.sigma 1 5 = 6 := by decide
    rw [hs3, hs5]
  · intro hcomm
    have h := hcomm (DihedralGroup.sr 0, (1 : Multiplicative (ZMod 5)))
      (DihedralGroup.r 1, (1 : Multiplicative (ZMod 5)))
    have h1 : DihedralGroup.sr 0 * DihedralGroup.r 1 = DihedralGroup.r 1 * DihedralGroup.sr 0 :=
      congrArg Prod.fst h
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub] at h1
    have h2 : (1 : ZMod 3) = -1 := DihedralGroup.sr.inj h1
    exact absurd h2 (by decide)

#print axioms not_isLeinster_of_isSimpleGroup
#print axioms not_isLeinster_of_isPGroup
#print axioms not_isLeinster_alternatingGroup_of_five_le
#print axioms normalOrderSum_cyclic
#print axioms cyclic_of_perfect_is_leinster
#print axioms abelian_is_leinster_iff_cyclic_perfect
#print axioms normalOrderSum_dihedral_odd
#print axioms dihedral_is_leinster_iff_odd_perfect
#print axioms normalOrderSum_prod_of_coprime
#print axioms exists_nonabelian_leinster_group

end Wave10.LeinsterGroupsAndOddPerfectBridge
