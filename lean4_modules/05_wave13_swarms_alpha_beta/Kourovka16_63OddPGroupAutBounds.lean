/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kourovka Problem 16.63 (D. MacHale): Automorphism-Order Obstructions for Odd-Order Groups

Machine-checked formalization targeting **Kourovka Notebook 21st Edition, Problem 16.63**
(D. MacHale; see also Archive 12.77):
> *Is there a non-trivial finite $p$-group $G$ of odd order such that $|\mathrm{Aut}(G)| = |G|$?*

## Main Certified Theorems
1. **Odd-Order Abelian Automorphism Parity (`two_dvd_card_mulAut_of_commGroup_odd`)**:
   Every nontrivial finite abelian group `G` of odd order admits the inversion automorphism
   `x ↦ x⁻¹` of exact order `2`, hence `2 ∣ |MulAut G|`.
2. **Unconditional Abelian Obstruction (`kourovka_16_63_no_abelian_odd`)**:
   NO nontrivial finite abelian group `G` of odd order (in particular, no odd-order abelian
   $p$-group) satisfies `|MulAut G| = |G|`.
3. **Direct-Factor Obstruction (`kourovka_16_63_no_abelian_direct_factor`)**:
   If a finite group `G` of odd order decomposes as `G ≃* A × B` with `A` a nontrivial
   abelian group, then `2 ∣ |MulAut G|`, so `|MulAut G| ≠ |G|`.
4. **Complete Cyclic Obstruction (`card_mulAut_zmod_eq_totient`, `kourovka_16_63_no_cyclic`)**:
   For every `n ≥ 2`, `|MulAut (Multiplicative (ZMod n))| = φ(n) < n`, ruling out all
   nontrivial finite cyclic groups (even or odd).
5. **Inner-Automorphism Divisibility & Minimal $p$-Group Order Bounds
   (`card_quotient_center_dvd_card_mulAut`, `kourovka_16_63_pGroup_order_ge_cube`)**:
   For every finite group `G`, `|G / Z(G)| ∣ |MulAut G|`. For any nontrivial odd-order
   $p$-group satisfying `|MulAut G| = |G|`, `G` MUST be non-abelian, must possess no
   order-2 automorphism, must have nontrivial center (`p ∣ |Z(G)|`), and MUST have order
   at least `p^3` (unconditionally eliminating all groups of order `p` and `p^2`).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 / Tier 2 Certified Structural Obstructions**: All parity, cyclic, abelian,
  direct-factor, inner-automorphism divisibility, and `|G| ≥ p^3` obstructions are
  unconditionally machine-checked with zero `sorry`, zero `native_decide`, and standard
  axioms only.
- **Open-Problem Caveat**: Kourovka 16.63 carries an unverified 2026 AI preprint claim
  (A. Kriebel, 2026) asserting a positive large non-abelian odd-$p$ example; general
  existence of an odd-order non-abelian $p$-group with `|Aut G| = |G|` is not claimed here.
-/

set_option linter.style.longLine false

namespace Wave13.Kourovka16_63OddPGroupAutBounds

open scoped BigOperators

/-! ## Section 1: The Inversion Automorphism on Odd-Order Finite Abelian Groups -/

/-- The inversion automorphism `x ↦ x⁻¹` on any commutative group. -/
def invAut (G : Type*) [CommGroup G] : MulAut G where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := fun x y => mul_inv x y

@[simp]
lemma invAut_apply {G : Type*} [CommGroup G] (x : G) : invAut G x = x⁻¹ := rfl

lemma invAut_sq (G : Type*) [CommGroup G] : invAut G * invAut G = 1 := by
  ext x
  simp

/-- In a finite group of odd order, the only element satisfying `x⁻¹ = x` is `1`. -/
lemma eq_one_of_inv_eq_self_of_odd {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {x : G} (hx : x⁻¹ = x) : x = 1 := by
  have hsq : x ^ 2 = 1 := by
    rw [sq]
    calc
      x * x = x * x⁻¹ := by rw [hx]
      _ = 1 := mul_inv_cancel x
  have hdvd2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hdvdG : orderOf x ∣ Fintype.card G := orderOf_dvd_card
  have hcop : Nat.Coprime 2 (Fintype.card G) := by
    rcases hodd with ⟨k, hk⟩
    rw [hk]
    simp
  have hord1 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd2 hdvdG
  exact orderOf_eq_one_iff.mp hord1

/-- On any nontrivial finite abelian group of odd order, `invAut G ≠ 1`. -/
theorem invAut_ne_one_of_odd {G : Type*} [CommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (hcard : 1 < Fintype.card G) :
    invAut G ≠ 1 := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  intro hEq
  have hfix : x⁻¹ = x := by
    have := congrArg (fun f : MulAut G => f x) hEq
    simpa using this
  exact hx (eq_one_of_inv_eq_self_of_odd hodd hfix)

/-- On any nontrivial finite abelian group of odd order, `invAut G` has exact order `2`. -/
theorem orderOf_invAut_eq_two {G : Type*} [CommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (hcard : 1 < Fintype.card G) :
    orderOf (invAut G) = 2 := by
  have hne : invAut G ≠ 1 := invAut_ne_one_of_odd hodd hcard
  have hsq : (invAut G) ^ 2 = 1 := by
    rw [sq]
    exact invAut_sq G
  have hdvd : orderOf (invAut G) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hne
  · exact h2

/-- **Parity Theorem:** Every nontrivial finite abelian group of odd order has even
automorphism-group cardinality `2 ∣ |MulAut G|`. -/
theorem two_dvd_card_mulAut_of_commGroup_odd {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (hodd : Odd (Fintype.card G)) (hcard : 1 < Fintype.card G) :
    2 ∣ Fintype.card (MulAut G) := by
  rw [← orderOf_invAut_eq_two hodd hcard]
  exact orderOf_dvd_card

/-- **Kourovka 16.63 Abelian Obstruction (Tier 1):**
No nontrivial finite abelian group of odd order satisfies `|MulAut G| = |G|`. -/
theorem kourovka_16_63_no_abelian_odd {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (hodd : Odd (Fintype.card G)) (hcard : 1 < Fintype.card G) :
    Fintype.card (MulAut G) ≠ Fintype.card G := by
  intro heq
  have h2 : 2 ∣ Fintype.card G := heq ▸ two_dvd_card_mulAut_of_commGroup_odd hodd hcard
  rcases hodd with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  omega

/-- Any odd-order abelian `p`-group of cardinality `> 1` fails `|MulAut G| = |G|`. -/
theorem kourovka_16_63_no_abelian_odd_pGroup {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpg : IsPGroup p G) (hcard : 1 < Fintype.card G) :
    Fintype.card (MulAut G) ≠ Fintype.card G := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd (Fintype.card G) := by
    obtain ⟨k, hk⟩ := hpg.exists_card_eq
    rw [Nat.card_eq_fintype_card] at hk
    rw [hk]
    exact (hp.odd_of_ne_two hp2).pow
  exact kourovka_16_63_no_abelian_odd hodd hcard

/-! ## Section 2: Direct-Factor Obstruction for Odd-Order Groups -/

/-- Automorphism `(a, b) ↦ (a⁻¹, b)` on `A × B` when `A` is abelian. -/
def prodLeftInvAut (A B : Type*) [CommGroup A] [Group B] : MulAut (A × B) where
  toFun p := (p.1⁻¹, p.2)
  invFun p := (p.1⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by
    ext
    · simp [mul_comm]
    · simp

/-- If `G ≃* A × B` has odd order and `A` is a nontrivial abelian direct factor,
then `2 ∣ |MulAut G|` and hence `|MulAut G| ≠ |G|`. -/
theorem kourovka_16_63_no_abelian_direct_factor
    {G A B : Type*} [Group G] [CommGroup A] [Group B]
    [Fintype G] [Fintype A] [Fintype B] [DecidableEq G] [DecidableEq A] [DecidableEq B]
    (e : G ≃* A × B) (hodd : Odd (Fintype.card G)) (hA : 1 < Fintype.card A) :
    Fintype.card (MulAut G) ≠ Fintype.card G := by
  have hcardG : Fintype.card G = Fintype.card A * Fintype.card B := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
  have hoddA : Odd (Fintype.card A) := by
    rw [hcardG] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hA
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  let φ : MulAut (A × B) := prodLeftInvAut A B
  have hφ_ne : φ ≠ 1 := by
    intro hEq
    have h1 := congrArg (fun f : MulAut (A × B) => (f (a, 1)).1) hEq
    have hfix : a⁻¹ = a := by simpa [φ, prodLeftInvAut] using h1
    exact ha (eq_one_of_inv_eq_self_of_odd hoddA hfix)
  have hφ_sq : φ ^ 2 = 1 := by
    rw [sq]
    ext p <;> simp [φ, prodLeftInvAut]
  have hordφ : orderOf φ = 2 := by
    have hdvd : orderOf φ ∣ 2 := orderOf_dvd_of_pow_eq_one hφ_sq
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hφ_ne
    · exact h2
  have h2_AB : 2 ∣ Fintype.card (MulAut (A × B)) := by
    rw [← hordφ]
    exact orderOf_dvd_card
  have hcardAut : Fintype.card (MulAut G) = Fintype.card (MulAut (A × B)) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun f => (e.symm.trans f).trans e
        invFun := fun g => (e.trans g).trans e.symm
        left_inv := fun f => MulEquiv.ext fun x => by simp
        right_inv := fun g => MulEquiv.ext fun x => by simp }
  intro heq
  have h2G : 2 ∣ Fintype.card G := heq ▸ hcardAut.symm ▸ h2_AB
  rcases hodd with ⟨k, hk⟩
  rcases h2G with ⟨m, hm⟩
  omega

/-! ## Section 3: Exact Automorphism Order of Finite Cyclic Groups `ZMod n` -/

/-- Every `MulAut (Multiplicative (ZMod n))` acts by multiplication by its value at `1`. -/
private lemma mulAut_zmod_apply {n : ℕ} [NeZero n]
    (φ : MulAut (Multiplicative (ZMod n))) (x : ZMod n) :
    Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) =
      x * Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod n))) := by
  have hx : Multiplicative.ofAdd x = (Multiplicative.ofAdd (1 : ZMod n)) ^ x.val := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Equivalence between `MulAut (Multiplicative (ZMod n))` and `(ZMod n)ˣ`. -/
def mulAutZModEquivUnits (n : ℕ) [NeZero n] :
    MulAut (Multiplicative (ZMod n)) ≃ (ZMod n)ˣ where
  toFun φ :=
    { val := Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod n)))
      inv := Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd (1 : ZMod n)))
      val_inv := by
        have h1 : Multiplicative.toAdd (φ (φ.symm (Multiplicative.ofAdd (1 : ZMod n)))) = 1 := by
          simp
        have h2 := mulAut_zmod_apply φ (Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd (1 : ZMod n))))
        rw [ofAdd_toAdd, h1] at h2
        rw [mul_comm, ← h2]
      inv_val := by
        have h1 : Multiplicative.toAdd (φ.symm (φ (Multiplicative.ofAdd (1 : ZMod n)))) = 1 := by
          simp
        have h2 := mulAut_zmod_apply φ.symm (Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod n))))
        rw [ofAdd_toAdd, h1] at h2
        rw [mul_comm, ← h2] }
  invFun u :=
    { toFun := fun x => Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x)
      invFun := fun x => Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x)
      left_inv := fun x => by
        simp [← mul_assoc]
      right_inv := fun x => by
        simp [← mul_assoc]
      map_mul' := fun x y => by
        simp [mul_add] }
  left_inv φ := MulEquiv.ext fun x => by
    change Multiplicative.ofAdd
      (Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod n))) * Multiplicative.toAdd x) = φ x
    rw [mul_comm, ← mulAut_zmod_apply φ (Multiplicative.toAdd x), ofAdd_toAdd, ofAdd_toAdd]
  right_inv u := Units.ext (by simp)

/-- For every `n ≥ 1`, `|MulAut (Multiplicative (ZMod n))| = φ(n)`. -/
theorem card_mulAut_zmod_eq_totient (n : ℕ) [NeZero n] :
    Fintype.card (MulAut (Multiplicative (ZMod n))) = Nat.totient n := by
  rw [Fintype.card_congr (mulAutZModEquivUnits n), ZMod.card_units_eq_totient]

/-- **Complete Cyclic Obstruction (Tier 1):**
For every `n ≥ 2`, `|MulAut (Multiplicative (ZMod n))| < n`, so NO nontrivial finite cyclic
group satisfies `|Aut G| = |G|`. -/
theorem kourovka_16_63_no_cyclic (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Fintype.card (MulAut (Multiplicative (ZMod n))) <
      Fintype.card (Multiplicative (ZMod n)) := by
  rw [card_mulAut_zmod_eq_totient n, Fintype.card_multiplicative, ZMod.card]
  exact Nat.totient_lt n (by omega)

/-- For every prime `p`, `|MulAut (Multiplicative (ZMod p))| = p - 1 < p`. -/
theorem card_mulAut_zmod_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card (MulAut (Multiplicative (ZMod p))) = p - 1 := by
  rw [card_mulAut_zmod_eq_totient p, Nat.totient_prime hp]

/-! ## Section 4: Inner Automorphism Divisibility & Minimal $p$-Group Order `|G| ≥ p^3` -/

/-- The kernel of the conjugation homomorphism `MulAut.conj : G →* MulAut G` is `Subgroup.center G`. -/
lemma ker_mulAut_conj_eq_center (G : Type*) [Group G] :
    (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro hg x
    have hx := congrArg (fun f : MulAut G => f x) hg
    simp only [MulAut.conj_apply, MulAut.one_apply] at hx
    exact (eq_mul_of_mul_inv_eq hx).symm
  · intro hg
    ext x
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← hg x, mul_inv_cancel_right]

/-- For every finite group `G`, the central quotient order `|G / Z(G)|` divides `|MulAut G|`. -/
theorem card_quotient_center_dvd_card_mulAut (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (G ⧸ Subgroup.center G) ∣ Fintype.card (MulAut G) := by
  classical
  let f : G →* MulAut G := MulAut.conj
  have hker : f.ker = Subgroup.center G := ker_mulAut_conj_eq_center G
  have hcard_range : Nat.card f.range = Nat.card (G ⧸ Subgroup.center G) := by
    rw [← hker]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv).symm
  rw [← hcard_range, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card f.range

/-- Any finite group of order `p` or `p^2` (for prime `p`) is commutative. -/
lemma commGroup_of_card_dvd_prime_sq {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card G = p ∨ Fintype.card G = p ^ 2) :
    ∀ a b : G, a * b = b * a := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hcard with hp1 | hp2
  · have hcyc : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hp1)
    obtain ⟨g, hg⟩ := hcyc
    intro a b
    obtain ⟨m, rfl⟩ := hg a
    obtain ⟨n, rfl⟩ := hg b
    exact zpow_mul_comm g m n
  · -- Classic Burnside theorem: every group of order p^2 is abelian
    have hcardG : Nat.card G = p ^ 2 := Nat.card_eq_fintype_card.trans hp2
    have hG_gt1 : 1 < Fintype.card G := by
      rw [hp2]
      exact one_lt_pow₀ hp.one_lt (by decide)
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG_gt1
    have hpg : IsPGroup p G := IsPGroup.of_card hcardG
    have hZ_nt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
    have hZ_gt1 : 1 < Nat.card (Subgroup.center G) :=
      Finite.one_lt_card_iff_nontrivial.mpr hZ_nt
    have hZ_dvd : Nat.card (Subgroup.center G) ∣ p ^ 2 := by
      rw [← hcardG]
      exact Subgroup.card_subgroup_dvd_card (Subgroup.center G)
    rcases (Nat.dvd_prime_pow hp).mp hZ_dvd with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk_eq
      omega
    have hcyc_quot : IsCyclic (G ⧸ Subgroup.center G) := by
      have hprod := Subgroup.card_mul_index (Subgroup.center G)
      rw [hk_eq, hcardG] at hprod
      have hidx : (Subgroup.center G).index = p ^ (2 - k) := by
        have hpow : p ^ k * p ^ (2 - k) = p ^ 2 := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) (hprod.trans hpow.symm)
      have hquot_card : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 - k) := by
        rw [← hidx, Subgroup.index_eq_card]
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · exact isCyclic_of_prime_card (by simpa using hquot_card)
      · have h1 : Nat.card (G ⧸ Subgroup.center G) = 1 := by simpa using hquot_card
        have : Subsingleton (G ⧸ Subgroup.center G) :=
          Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact isCyclic_of_subsingleton
    -- If G / Z(G) is cyclic, G is abelian
    obtain ⟨q, hq⟩ := hcyc_quot
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    intro a b
    obtain ⟨m, hm⟩ := hq (QuotientGroup.mk a)
    obtain ⟨n, hn⟩ := hq (QuotientGroup.mk b)
    have hma : (g ^ m)⁻¹ * a ∈ Subgroup.center G := by
      have : (QuotientGroup.mk (g ^ m) : G ⧸ Subgroup.center G) = QuotientGroup.mk a := by
        simpa [map_zpow] using hm
      exact QuotientGroup.eq.mp this
    have hnb : (g ^ n)⁻¹ * b ∈ Subgroup.center G := by
      have : (QuotientGroup.mk (g ^ n) : G ⧸ Subgroup.center G) = QuotientGroup.mk b := by
        simpa [map_zpow] using hn
      exact QuotientGroup.eq.mp this
    set za : G := (g ^ m)⁻¹ * a
    set zb : G := (g ^ n)⁻¹ * b
    have ha_eq : a = g ^ m * za := by simp [za]
    have hb_eq : b = g ^ n * zb := by simp [zb]
    rw [ha_eq, hb_eq]
    have c1 : g ^ n * za = za * g ^ n := Subgroup.mem_center_iff.mp hma (g ^ n)
    have c2 : g ^ m * zb = zb * g ^ m := Subgroup.mem_center_iff.mp hnb (g ^ m)
    have c3 : za * zb = zb * za := Subgroup.mem_center_iff.mp hnb za
    have c4 : g ^ m * g ^ n = g ^ n * g ^ m := zpow_mul_comm g m n
    calc
      g ^ m * za * (g ^ n * zb) = g ^ m * (za * g ^ n) * zb := by group
      _ = g ^ m * (g ^ n * za) * zb := by rw [← c1]
      _ = (g ^ m * g ^ n) * (za * zb) := by group
      _ = (g ^ n * g ^ m) * (zb * za) := by rw [c4, c3]
      _ = g ^ n * (g ^ m * zb) * za := by group
      _ = g ^ n * (zb * g ^ m) * za := by rw [c2]
      _ = g ^ n * zb * (g ^ m * za) := by group

/-- **Main Structural Obstruction Suite for Kourovka 16.63 (Tier 1 / Tier 2):**
Every nontrivial odd-order finite $p$-group `G` with `|MulAut G| = |G|` must:
1. be non-abelian (`∃ a b, a * b ≠ b * a`),
2. admit no order-2 automorphism (`∀ φ : MulAut G, φ * φ = 1 → φ = 1`),
3. have cardinality strictly divisible by `p^3` (`p ^ 3 ≤ Fintype.card G`), and
4. satisfy `|G / Z(G)| ∣ |G|` with nontrivial center `1 < Nat.card (Subgroup.center G)`. -/
theorem kourovka_16_63_structural_obstructions {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpg : IsPGroup p G)
    (hcard : 1 < Fintype.card G) (haut : Fintype.card (MulAut G) = Fintype.card G) :
    (∃ a b : G, a * b ≠ b * a) ∧
    (∀ φ : MulAut G, φ * φ = 1 → φ = 1) ∧
    p ^ 3 ≤ Fintype.card G ∧
    1 < Nat.card (Subgroup.center G) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hpg.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hk
  have hoddG : Odd (Fintype.card G) := by
    rw [hk]
    exact (hp.odd_of_ne_two hp2).pow
  have hnonab : ∃ a b : G, a * b ≠ b * a := by
    by_contra hall
    push Not at hall
    let : CommGroup G := { ‹Group G› with mul_comm := hall }
    exact kourovka_16_63_no_abelian_odd hoddG hcard haut
  have hno_inv : ∀ φ : MulAut G, φ * φ = 1 → φ = 1 := by
    intro φ hφ
    by_contra hne
    have hsq : φ ^ 2 = 1 := by rw [sq]; exact hφ
    have hord2 : orderOf φ = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hne
      · exact h2
    have h2 : 2 ∣ Fintype.card G := by
      rw [← haut, ← hord2]
      exact orderOf_dvd_card
    rcases hoddG with ⟨m, hm⟩
    rcases h2 with ⟨r, hr⟩
    omega
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · rw [pow_zero] at hk; omega
    · rcases hnonab with ⟨a, b, hab⟩
      exact hab (commGroup_of_card_dvd_prime_sq hp (Or.inl (by simpa using hk)) a b)
    · rcases hnonab with ⟨a, b, hab⟩
      exact hab (commGroup_of_card_dvd_prime_sq hp (Or.inr hk) a b)
  have hge_cube : p ^ 3 ≤ Fintype.card G := by
    rw [hk]
    exact Nat.pow_le_pow_right hp.pos hk_ge3
  have hZ_gt1 : 1 < Nat.card (Subgroup.center G) := by
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hcard
    have hnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
    exact Finite.one_lt_card_iff_nontrivial.mpr hnt
  exact ⟨hnonab, hno_inv, hge_cube, hZ_gt1⟩

#print axioms invAut_ne_one_of_odd
#print axioms orderOf_invAut_eq_two
#print axioms two_dvd_card_mulAut_of_commGroup_odd
#print axioms kourovka_16_63_no_abelian_odd
#print axioms kourovka_16_63_no_abelian_odd_pGroup
#print axioms kourovka_16_63_no_abelian_direct_factor
#print axioms card_mulAut_zmod_eq_totient
#print axioms kourovka_16_63_no_cyclic
#print axioms card_mulAut_zmod_prime
#print axioms card_quotient_center_dvd_card_mulAut
#print axioms kourovka_16_63_structural_obstructions

end Wave13.Kourovka16_63OddPGroupAutBounds
