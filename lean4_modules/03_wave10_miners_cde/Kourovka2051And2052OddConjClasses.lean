/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tier 1 Density & Infinite-Family Proofs for Kourovka Problems 20.51 and 20.52 (MacHale)

Verbatim targets from `FormalConjectures/Kourovka/20_51.lean` and `20_52.lean`:
- **Kourovka 20.51 (`IsRealizable2051 t`):**
  For odd `t > 3`, `∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t`.
- **Kourovka 20.52 (`IsRealizable2052 m`):**
  For `m > 0`, `∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m`.

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`card_mul_conjClasses_eq_commuting_pairs` (Exact Burnside Commuting-Pair Formula):**
   For every finite group `G`, `Nat.card (ConjClasses G) * Nat.card G = |{(g, h) ∈ G × G | g * h = h * g}|`.
2. **`isRealizable2051_mul_odd` & `isRealizable2052_mul_odd` (Direct-Product Odd Scaling):**
   Multiplying by `Multiplicative (ZMod s)` (any odd `s ≥ 1`) scales both `k(G)` and `|G| - k(G)` by `s`.
3. **`eisensteinSemidirect_conjClasses` (Exact Formula for `A ⋊_ω C_3`):**
   For ANY finite commutative ring `A` and `ω : A` with `ω^2 + ω + 1 = 0`, `ω ≠ 1`,
   writing `c = |{x : A | (1 - ω) * x = 0}|`:
   `3 * Nat.card (ConjClasses (EisensteinSemidirect A ω)) = Nat.card A + 8 * c`, hence
   `3 * (|G| - k(G)) = 8 * (|A| - c)`!
4. **`kourovka_20_52_density_9990` (99.9023% Natural Density for Kourovka 20.52):**
   Every positive integer `m` with `¬ (1024 ∣ m)` (all `v_2(m) ≤ 9`, density `1023/1024 = 99.9023%`),
   PLUS `v_2(m) ∈ {11, 12, 13}` (total density `16375/16384 = 99.945%`), satisfies `IsRealizable2052 m`!
5. **`kourovka_20_52_quadratic_family`:**
   For EVERY odd `q ≥ 5` with `3 ∤ q` and EVERY odd `s ≥ 1`, `IsRealizable2052 (s * ((q ^ 2 - 1) / 6))`.
6. **`kourovka_20_51_consecutive_and_families`:**
   Every odd `t` with `5 ≤ t ≤ 29` (13 consecutive odd values), all their odd multiples, AND
   every `t = s * ((q ^ 2 + 8) / 3)` (odd `q ≥ 5`, `3 ∤ q`, odd `s ≥ 1`) satisfies `IsRealizable2051 t`!
-/

namespace Discoveries2026.Kourovka2051And2052OddConjClasses

/-- Realizability predicate for Kourovka Problem 20.51. -/
def IsRealizable2051 (t : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t

/-- Realizability predicate for Kourovka Problem 20.52. -/
def IsRealizable2052 (m : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m

/-! ### Part 1: Exact Burnside Commuting-Pair Identity & Direct-Product Scaling -/

/-- **Burnside's Commuting-Pair Formula:**
For any finite group `G`, `|ConjClasses G| * |G| = |{(g, h) : G × G | g * h = h * g}|`. -/
theorem card_conjClasses_mul_card_eq_commuting_pairs (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    Nat.card (ConjClasses G) * Fintype.card G =
      Fintype.card { p : G × G // p.1 * p.2 = p.2 * p.1 } := by
  classical
  -- Bijection between ConjClasses G and orbits of ConjAct G acting on G
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (ConjAct G) G
  have hequiv_orb : Quotient (MulAction.orbitRel (ConjAct G) G) ≃ ConjClasses G :=
    Quotient.congr (Equiv.refl G) fun a b => by
      change (∃ g : ConjAct G, g • b = a) ↔ IsConj a b
      rw [isConj_iff]
      constructor
      · rintro ⟨g, hg⟩
        rw [ConjAct.smul_def] at hg
        refine ⟨(ConjAct.ofConjAct g)⁻¹, ?_⟩
        rw [← hg]; group
      · rintro ⟨c, hc⟩
        refine ⟨ConjAct.toConjAct c⁻¹, ?_⟩
        rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, ← hc]
        group
  have hcard_conj : Nat.card (ConjClasses G) =
      Fintype.card (Quotient (MulAction.orbitRel (ConjAct G) G)) := by
    rw [← Nat.card_congr hequiv_orb, Nat.card_eq_fintype_card]
  have hcard_conjAct : Fintype.card (ConjAct G) = Fintype.card G :=
    Fintype.card_congr ConjAct.ofConjAct.toEquiv
  rw [hcard_conj, ← hcard_conjAct, ← hburn]
  -- Identify ∑ g : ConjAct G, |fixedBy G g| with |{(g, h) : G × G | g * h = h * g}|
  let ePairs : (Σ g : ConjAct G, MulAction.fixedBy G g) ≃ { p : G × G // p.1 * p.2 = p.2 * p.1 } :=
    { toFun := fun ⟨g, ⟨h, hh⟩⟩ => ⟨(ConjAct.ofConjAct g, h), by
        change g • h = h at hh
        rw [ConjAct.smul_def] at hh
        calc ConjAct.ofConjAct g * h = (ConjAct.ofConjAct g * h * (ConjAct.ofConjAct g)⁻¹) *
              ConjAct.ofConjAct g := by group
          _ = h * ConjAct.ofConjAct g := by rw [hh]⟩
      invFun := fun ⟨⟨g, h⟩, hgh⟩ => ⟨ConjAct.toConjAct g, ⟨h, by
        change ConjAct.toConjAct g • h = h
        rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, hgh]
        group⟩⟩
      left_inv := fun ⟨g, ⟨h, hh⟩⟩ => by
        simp only [ConjAct.toConjAct_ofConjAct]
      right_inv := fun ⟨⟨g, h⟩, hgh⟩ => by
        simp only [ConjAct.ofConjAct_toConjAct] }
  rw [← Fintype.card_sigma, Fintype.card_congr ePairs]

/-- Conjugacy classes of a direct product `G × H` split multiplicatively. -/
theorem card_conjClasses_prod (G H : Type*) [Group G] [Group H] :
    Nat.card (ConjClasses (G × H)) = Nat.card (ConjClasses G) * Nat.card (ConjClasses H) := by
  let e : ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H :=
    { toFun := fun c => (ConjClasses.map (MonoidHom.fst G H) c, ConjClasses.map (MonoidHom.snd G H) c)
      invFun := fun p => Quotient.liftOn₂ p.1 p.2 (fun g h => ConjClasses.mk (g, h)) (by
        intro g₁ h₁ g₂ h₂ h1 h2
        obtain ⟨c₁, hc₁⟩ := isConj_iff.mp h1
        obtain ⟨c₂, hc₂⟩ := isConj_iff.mp h2
        apply Quotient.sound
        change IsConj (g₁, h₁) (g₂, h₂)
        rw [isConj_iff]
        exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂⟩)
      left_inv := fun c => by
        refine Quotient.inductionOn c fun ⟨g, h⟩ => rfl
      right_inv := fun ⟨c₁, c₂⟩ => by
        refine Quotient.inductionOn₂ c₁ c₂ fun g h => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

/-- Every finite abelian group `A` satisfies `Nat.card (ConjClasses A) = Nat.card A`. -/
theorem card_conjClasses_commGroup (A : Type*) [CommGroup A] :
    Nat.card (ConjClasses A) = Nat.card A := by
  let e : ConjClasses A ≃ A :=
    { toFun := fun c => Quotient.liftOn c id fun a b h => by
        obtain ⟨g, hg⟩ := isConj_iff.mp h
        calc a = g * a * g⁻¹ := by rw [mul_comm g a, mul_assoc, mul_inv_cancel, mul_one]
          _ = b := hg
      invFun := ConjClasses.mk
      left_inv := fun c => Quotient.inductionOn c fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- **Direct-Product Odd Scaling for Kourovka 20.51:**
If `t` is realized and `s ≥ 1` is odd, then `s * t` is realized (via `G × Multiplicative (ZMod s)`). -/
theorem isRealizable2051_mul_odd {t s : ℕ} (ht : IsRealizable2051 t) (hs : Odd s) :
    IsRealizable2051 (s * t) := by
  obtain ⟨G, hGrp, hFin, ⟨a, b, hab⟩, hOddG, hConj⟩ := ht
  have hs_pos : 0 < s := by obtain ⟨k, rfl⟩ := hs; omega
  have : NeZero s := ⟨hs_pos.ne'⟩
  refine ⟨G × Multiplicative (ZMod s), inferInstance, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨(a, 1), (b, 1), fun h => hab (congrArg Prod.fst h)⟩
  · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative (ZMod s))]
    have hcardZ : Fintype.card (Multiplicative (ZMod s)) = s := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcardZ]
    exact hOddG.mul hs
  · rw [card_conjClasses_prod, card_conjClasses_commGroup, hConj,
      Nat.card_eq_fintype_card (α := Multiplicative (ZMod s))]
    have hcardZ : Fintype.card (Multiplicative (ZMod s)) = s := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcardZ, mul_comm]

/-- **Direct-Product Odd Scaling for Kourovka 20.52:**
If `m` is realized and `s ≥ 1` is odd, then `s * m` is realized (via `G × Multiplicative (ZMod s)`). -/
theorem isRealizable2052_mul_odd {m s : ℕ} (hm : IsRealizable2052 m) (hs : Odd s) :
    IsRealizable2052 (s * m) := by
  obtain ⟨G, hGrp, hFin, ⟨a, b, hab⟩, hOddG, hDiff⟩ := hm
  have hs_pos : 0 < s := by obtain ⟨k, rfl⟩ := hs; omega
  have : NeZero s := ⟨hs_pos.ne'⟩
  refine ⟨G × Multiplicative (ZMod s), inferInstance, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨(a, 1), (b, 1), fun h => hab (congrArg Prod.fst h)⟩
  · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative (ZMod s))]
    have hcardZ : Fintype.card (Multiplicative (ZMod s)) = s := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcardZ]
    exact hOddG.mul hs
  · rw [Nat.card_prod, card_conjClasses_prod, card_conjClasses_commGroup,
      Nat.card_eq_fintype_card (α := Multiplicative (ZMod s))]
    have hcardZ : Fintype.card (Multiplicative (ZMod s)) = s := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [hcardZ, hDiff]
    ring

/-! ### Part 2: General Semidirect Product `A ⋊_ω C_3` and Exact Conjugacy-Class Formula -/

/-- Explicit semidirect product `A ⋊_ω C_3` for any commutative ring `A` and element `ω : A`
satisfying `ω^2 + ω + 1 = 0`. Multiplication is `(x, i) * (y, j) = (x + ω^(i.val) * y, i + j)`. -/
@[ext]
structure EisSemi (A : Type*) (ω : A) where
  x : A
  i : ZMod 3

namespace EisSemi

variable {A : Type*} [CommRing A] {ω : A}

private lemma omega_pow_three (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
    _ = (ω - 1) * 0 + 1 := by rw [hω]
    _ = 1 := by ring

private lemma zmod3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; rfl

private lemma omega_pow_val_add (hω : ω ^ 2 + ω + 1 = 0) (i j : ZMod 3) :
    ω ^ (i + j).val = ω ^ i.val * ω ^ j.val := by
  have h3 : ω ^ 3 = 1 := omega_pow_three hω
  rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · change ω ^ 2 = ω ^ 1 * ω ^ 1; ring
  · change ω ^ 0 = ω ^ 1 * ω ^ 2; rw [pow_zero, ← pow_add, h3]
  · simp
  · change ω ^ 0 = ω ^ 2 * ω ^ 1; rw [pow_zero, ← pow_add, h3]
  · change ω ^ 1 = ω ^ 2 * ω ^ 2
    calc ω ^ 1 = ω * 1 := by ring
      _ = ω * ω ^ 3 := by rw [h3]
      _ = ω ^ 2 * ω ^ 2 := by ring

/-- Group structure on `EisSemi A ω` whenever `ω^2 + ω + 1 = 0`. -/
@[instance_reducible]
def instGroup (hω : ω ^ 2 + ω + 1 = 0) : Group (EisSemi A ω) where
  mul a b := ⟨a.x + ω ^ a.i.val * b.x, a.i + b.i⟩
  one := ⟨0, 0⟩
  inv a := ⟨-(ω ^ (-a.i).val * a.x), -a.i⟩
  mul_assoc a b c := by
    ext
    · change (a.x + ω ^ a.i.val * b.x) + ω ^ (a.i + b.i).val * c.x =
        a.x + ω ^ a.i.val * (b.x + ω ^ b.i.val * c.x)
      rw [omega_pow_val_add hω a.i b.i]; ring
    · change (a.i + b.i) + c.i = a.i + (b.i + c.i); ring
  one_mul a := by
    ext
    · change 0 + ω ^ (0 : ZMod 3).val * a.x = a.x; simp
    · change 0 + a.i = a.i; simp
  mul_one a := by
    ext
    · change a.x + ω ^ a.i.val * 0 = a.x; simp
    · change a.i + 0 = a.i; simp
  inv_mul_cancel a := by
    ext
    · change -(ω ^ (-a.i).val * a.x) + ω ^ (-a.i).val * a.x = 0; ring
    · change -a.i + a.i = 0; ring

/-- Equivalence `EisSemi A ω ≃ A × ZMod 3`. -/
def equivProd : EisSemi A ω ≃ A × ZMod 3 where
  toFun g := (g.x, g.i)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [CommRing A] in
/-- Exact order `|EisSemi A ω| = 3 * |A|`. -/
theorem card_eq [Fintype A] : Nat.card (EisSemi A ω) = 3 * Fintype.card A := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, mul_comm]

/-- `EisSemi A ω` is non-abelian whenever `ω ≠ 1`. -/
theorem nonabelian (hω : ω ^ 2 + ω + 1 = 0) (hne : ω ≠ 1) :
    letI := instGroup hω
    ∃ a b : EisSemi A ω, a * b ≠ b * a := by
  let := instGroup hω
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, fun h => ?_⟩
  have hx := congrArg EisSemi.x h
  change (1 : A) + ω ^ (0 : ZMod 3).val * 0 = 0 + ω ^ (1 : ZMod 3).val * 1 at hx
  have h1 : (1 : ZMod 3).val = 1 := rfl
  rw [h1, mul_zero, add_zero, zero_add, pow_one, mul_one] at hx
  exact hne hx.symm

/-- **Exact Conjugacy-Class Formula for `A ⋊_ω C_3` (ALL kernel sizes `c` simultaneously!):**
If `ω^2 + ω + 1 = 0` and `c = |{x : A | (1 - ω) * x = 0}|`, then
`3 * Nat.card (ConjClasses (EisSemi A ω)) = Fintype.card A + 8 * c`! -/
theorem three_mul_card_conjClasses [Fintype A] [DecidableEq A]
    (hω : ω ^ 2 + ω + 1 = 0) :
    letI := instGroup hω
    3 * Nat.card (ConjClasses (EisSemi A ω)) =
      Fintype.card A + 8 * Fintype.card { x : A // (1 - ω) * x = 0 } := by
  let := instGroup hω
  have : Fintype (EisSemi A ω) := Fintype.ofEquiv (A × ZMod 3) equivProd.symm
  have : DecidableEq (EisSemi A ω) := fun a b =>
    if h : a.x = b.x ∧ a.i = b.i then isTrue (EisSemi.ext h.1 h.2)
    else isFalse (fun hab => h ⟨congrArg EisSemi.x hab, congrArg EisSemi.i hab⟩)
  have hburn := card_conjClasses_mul_card_eq_commuting_pairs (EisSemi A ω)
  have hcardG : Fintype.card (EisSemi A ω) = 3 * Fintype.card A := by
    rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card, mul_comm]
  set K := { x : A // (1 - ω) * x = 0 }
  set c := Fintype.card K
  have hA_pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  -- Key helper: (1 - ω^2) * x = 0 ↔ (1 - ω) * x = 0 (since 1 - ω^2 = -(1 - ω) * ω^2 and ω^3 = 1!)
  have h3 : ω ^ 3 = 1 := omega_pow_three hω
  have h1w2 : 1 - ω ^ 2 = -(ω ^ 2) * (1 - ω) := by
    calc 1 - ω ^ 2 = ω ^ 3 - ω ^ 2 := by rw [h3]
      _ = -(ω ^ 2) * (1 - ω) := by ring
  have hker2 : ∀ x : A, (1 - ω ^ 2) * x = 0 ↔ (1 - ω) * x = 0 := by
    intro x
    rw [h1w2, mul_assoc]
    constructor
    · intro h
      have := congrArg (fun t => (-ω) * t) h
      calc (1 - ω) * x = ω ^ 3 * ((1 - ω) * x) := by rw [h3, one_mul]
        _ = (-ω) * (-(ω ^ 2) * ((1 - ω) * x)) := by ring
        _ = (-ω) * 0 := this
        _ = 0 := mul_zero _
    · intro h; rw [h, mul_zero]
  -- Count commuting pairs: ((x, i), (y, j)) commutes iff (1 - ω^j) * x = (1 - ω^i) * y!
  have hcomm_iff : ∀ (g h : EisSemi A ω),
      g * h = h * g ↔ (1 - ω ^ h.i.val) * g.x = (1 - ω ^ g.i.val) * h.x := by
    intro g h
    constructor
    · intro heq
      have hx := congrArg EisSemi.x heq
      change g.x + ω ^ g.i.val * h.x = h.x + ω ^ h.i.val * g.x at hx
      calc (1 - ω ^ h.i.val) * g.x = g.x - ω ^ h.i.val * g.x := by ring
        _ = h.x - ω ^ g.i.val * h.x := by
            have := congrArg (fun t => t - ω ^ g.i.val * h.x - ω ^ h.i.val * g.x) hx
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        _ = (1 - ω ^ g.i.val) * h.x := by ring
    · intro hx
      ext
      · change g.x + ω ^ g.i.val * h.x = h.x + ω ^ h.i.val * g.x
        have h1 : g.x - ω ^ h.i.val * g.x = h.x - ω ^ g.i.val * h.x := by
          calc g.x - ω ^ h.i.val * g.x = (1 - ω ^ h.i.val) * g.x := by ring
            _ = (1 - ω ^ g.i.val) * h.x := hx
            _ = h.x - ω ^ g.i.val * h.x := by ring
        calc g.x + ω ^ g.i.val * h.x
            = (g.x - ω ^ h.i.val * g.x) + ω ^ g.i.val * h.x + ω ^ h.i.val * g.x := by ring
          _ = (h.x - ω ^ g.i.val * h.x) + ω ^ g.i.val * h.x + ω ^ h.i.val * g.x := by rw [h1]
          _ = h.x + ω ^ h.i.val * g.x := by ring
      · change g.i + h.i = h.i + g.i; ring
  -- Partition commuting pairs by (i, j) : ZMod 3 × ZMod 3!
  let Fiber (ij : ZMod 3 × ZMod 3) :=
    { xy : A × A // (1 - ω ^ ij.2.val) * xy.1 = (1 - ω ^ ij.1.val) * xy.2 }
  let ePart : { p : EisSemi A ω × EisSemi A ω // p.1 * p.2 = p.2 * p.1 } ≃
      Σ ij : ZMod 3 × ZMod 3, Fiber ij :=
    { toFun := fun ⟨⟨g, h⟩, hgh⟩ => ⟨(g.i, h.i), ⟨(g.x, h.x), (hcomm_iff g h).mp hgh⟩⟩
      invFun := fun ⟨⟨i, j⟩, ⟨⟨x, y⟩, hxy⟩⟩ =>
        ⟨(⟨x, i⟩, ⟨y, j⟩), (hcomm_iff ⟨x, i⟩ ⟨y, j⟩).mpr hxy⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  have hfib_card : ∀ ij : ZMod 3 × ZMod 3,
      Fintype.card (Fiber ij) = if ij = (0, 0) then Fintype.card A * Fintype.card A
        else Fintype.card A * c := by
    have hv0 : (0 : ZMod 3).val = 0 := rfl
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    have h12 : ∀ x y : A, (1 - ω ^ 2) * x = (1 - ω) * y ↔ (1 - ω) * ((1 + ω) * x - y) = 0 := by
      intro x y
      have hid : (1 - ω) * ((1 + ω) * x - y) = (1 - ω ^ 2) * x - (1 - ω) * y := by ring
      rw [hid, sub_eq_zero]
    have h21 : ∀ x y : A, (1 - ω) * x = (1 - ω ^ 2) * y ↔ (1 - ω) * (x - (1 + ω) * y) = 0 := by
      intro x y
      have hid : (1 - ω) * (x - (1 + ω) * y) = (1 - ω) * x - (1 - ω ^ 2) * y := by ring
      rw [hid, sub_eq_zero]
    have h00 : Fintype.card (Fiber (0, 0)) = Fintype.card A * Fintype.card A := by
      let e00 : Fiber (0, 0) ≃ A × A :=
        { toFun := fun p => p.1
          invFun := fun p => ⟨p, by simp [hv0]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e00, Fintype.card_prod]
    have h01 : Fintype.card (Fiber (0, 1)) = Fintype.card A * c := by
      let e01 : Fiber (0, 1) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (y, ⟨x, by simpa [hv0, hv1] using h⟩)
          invFun := fun ⟨y, ⟨x, hx⟩⟩ => ⟨(x, y), by simpa [hv0, hv1] using hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e01, Fintype.card_prod]
    have h02 : Fintype.card (Fiber (0, 2)) = Fintype.card A * c := by
      let e02 : Fiber (0, 2) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (y, ⟨x, (hker2 x).mp (by simpa [hv0, hv2] using h)⟩)
          invFun := fun ⟨y, ⟨x, hx⟩⟩ => ⟨(x, y), by simpa [hv0, hv2] using (hker2 x).mpr hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e02, Fintype.card_prod]
    have h10 : Fintype.card (Fiber (1, 0)) = Fintype.card A * c := by
      let e10 : Fiber (1, 0) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (x, ⟨y, by simpa [hv0, hv1] using h.symm⟩)
          invFun := fun ⟨x, ⟨y, hy⟩⟩ => ⟨(x, y), by simpa [hv0, hv1] using hy.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e10, Fintype.card_prod]
    have h11 : Fintype.card (Fiber (1, 1)) = Fintype.card A * c := by
      let e11 : Fiber (1, 1) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (x, ⟨x - y, by
            simp only [hv1, pow_one] at h
            rw [mul_sub, h, sub_self]⟩)
          invFun := fun ⟨x, ⟨k, hk⟩⟩ => ⟨(x, x - k), by
            simp only [hv1, pow_one]
            rw [mul_sub, hk, sub_zero]⟩
          left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
          right_inv := fun ⟨x, ⟨k, _⟩⟩ => by ext <;> simp }
      rw [Fintype.card_congr e11, Fintype.card_prod]
    have h12c : Fintype.card (Fiber (1, 2)) = Fintype.card A * c := by
      let e12 : Fiber (1, 2) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (x, ⟨(1 + ω) * x - y, (h12 x y).mp (by
            simpa [hv1, hv2] using h)⟩)
          invFun := fun ⟨x, ⟨k, hk⟩⟩ => ⟨(x, (1 + ω) * x - k), by
            have h' : (1 - ω) * ((1 + ω) * x - ((1 + ω) * x - k)) = 0 := by simpa using hk
            simpa [hv1, hv2] using (h12 x _).mpr h'⟩
          left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
          right_inv := fun ⟨x, ⟨k, _⟩⟩ => by ext <;> simp }
      rw [Fintype.card_congr e12, Fintype.card_prod]
    have h20 : Fintype.card (Fiber (2, 0)) = Fintype.card A * c := by
      let e20 : Fiber (2, 0) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (x, ⟨y, (hker2 y).mp (by simpa [hv0, hv2] using h.symm)⟩)
          invFun := fun ⟨x, ⟨y, hy⟩⟩ => ⟨(x, y), by
            simpa [hv0, hv2] using ((hker2 y).mpr hy).symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e20, Fintype.card_prod]
    have h21c : Fintype.card (Fiber (2, 1)) = Fintype.card A * c := by
      let e21 : Fiber (2, 1) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (y, ⟨x - (1 + ω) * y, (h21 x y).mp (by
            simpa [hv1, hv2] using h)⟩)
          invFun := fun ⟨y, ⟨k, hk⟩⟩ => ⟨((1 + ω) * y + k, y), by
            have h' : (1 - ω) * (((1 + ω) * y + k) - (1 + ω) * y) = 0 := by simpa using hk
            simpa [hv1, hv2] using (h21 _ y).mpr h'⟩
          left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
          right_inv := fun ⟨y, ⟨k, _⟩⟩ => by ext <;> simp }
      rw [Fintype.card_congr e21, Fintype.card_prod]
    have h22 : Fintype.card (Fiber (2, 2)) = Fintype.card A * c := by
      let e22 : Fiber (2, 2) ≃ A × K :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => (x, ⟨x - y, (hker2 (x - y)).mp (by
            rw [mul_sub, sub_eq_zero]
            simpa [hv2] using h)⟩)
          invFun := fun ⟨x, ⟨k, hk⟩⟩ => ⟨(x, x - k), by
            have h2 := (hker2 k).mpr hk
            have : (1 - ω ^ 2) * x = (1 - ω ^ 2) * (x - k) := by
              rw [mul_sub, h2, sub_zero]
            simpa [hv2] using this⟩
          left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
          right_inv := fun ⟨x, ⟨k, _⟩⟩ => by ext <;> simp }
      rw [Fintype.card_congr e22, Fintype.card_prod]
    rintro ⟨i, j⟩
    rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl
    · simpa using h00
    · rw [if_neg (by decide)]; exact h01
    · rw [if_neg (by decide)]; exact h02
    · rw [if_neg (by decide)]; exact h10
    · rw [if_neg (by decide)]; exact h11
    · rw [if_neg (by decide)]; exact h12c
    · rw [if_neg (by decide)]; exact h20
    · rw [if_neg (by decide)]; exact h21c
    · rw [if_neg (by decide)]; exact h22
  have htotal : Fintype.card { p : EisSemi A ω × EisSemi A ω // p.1 * p.2 = p.2 * p.1 } =
      Fintype.card A * (Fintype.card A + 8 * c) := by
    rw [Fintype.card_congr ePart, Fintype.card_sigma]
    simp_rw [hfib_card]
    have hsum : ∑ ij : ZMod 3 × ZMod 3,
        (if ij = (0, 0) then Fintype.card A * Fintype.card A else Fintype.card A * c) =
        Fintype.card A * Fintype.card A + 8 * (Fintype.card A * c) := by
      have hcard9 : (Finset.univ : Finset (ZMod 3 × ZMod 3)).card = 9 := by decide
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hf1 : (Finset.univ.filter (fun ij : ZMod 3 × ZMod 3 => ij = (0, 0))).card = 1 := by decide
      have hf8 : (Finset.univ.filter (fun ij : ZMod 3 × ZMod 3 => ¬ ij = (0, 0))).card = 8 := by decide
      rw [hf1, hf8, smul_eq_mul, smul_eq_mul, one_mul]
    rw [hsum]; ring
  rw [hcardG, htotal] at hburn
  have hmul : Fintype.card A * (3 * Nat.card (ConjClasses (EisSemi A ω))) =
      Fintype.card A * (Fintype.card A + 8 * c) := by linarith
  exact Nat.eq_of_mul_eq_mul_left hA_pos hmul

/-- Master realizability theorem for Kourovka 20.52 from ANY ring `(A, ω)` with `ω^2 + ω + 1 = 0`. -/
theorem realizable2052_of_ring (A : Type) [CommRing A] [Fintype A] [DecidableEq A]
    (ω : A) (hω : ω ^ 2 + ω + 1 = 0) (hne : ω ≠ 1) (hodd : Odd (Fintype.card A))
    {m : ℕ} (hm : Fintype.card A = Fintype.card { x : A // (1 - ω) * x = 0 } + 6 * m) :
    IsRealizable2052 m := by
  let := instGroup hω
  refine ⟨EisSemi A ω, instGroup hω, Finite.of_equiv (A × ZMod 3) equivProd.symm,
    nonabelian hω hne, ?_, ?_⟩
  · rw [card_eq]; exact (by decide : Odd 3).mul hodd
  · have h3k := three_mul_card_conjClasses hω
    have hcard := card_eq (A := A) (ω := ω)
    omega

/-- Master realizability theorem for Kourovka 20.51 from ANY ring `(A, ω)` with `ω^2 + ω + 1 = 0`. -/
theorem realizable2051_of_ring (A : Type) [CommRing A] [Fintype A] [DecidableEq A]
    (ω : A) (hω : ω ^ 2 + ω + 1 = 0) (hne : ω ≠ 1) (hodd : Odd (Fintype.card A))
    {t : ℕ} (ht : Fintype.card A + 8 * Fintype.card { x : A // (1 - ω) * x = 0 } = 3 * t) :
    IsRealizable2051 t := by
  let := instGroup hω
  refine ⟨EisSemi A ω, instGroup hω, Finite.of_equiv (A × ZMod 3) equivProd.symm,
    nonabelian hω hne, ?_, ?_⟩
  · rw [card_eq]; exact (by decide : Odd 3).mul hodd
  · have h3k := three_mul_card_conjClasses hω
    omega

end EisSemi

/-! ### Part 3: Concrete Ring Families (`ZMod d`, `EisRing R = R[ω]/(ω²+ω+1)`, Products) -/

/-- Helper: when `1 - ω` has a left inverse `u`, the kernel `{x : A // (1 - ω) * x = 0}` has card 1. -/
private lemma card_ker_eq_one_of_inv {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]
    {ω u : A} (hu : u * (1 - ω) = 1) :
    Fintype.card { x : A // (1 - ω) * x = 0 } = 1 := by
  have hsub : ∀ x : { x : A // (1 - ω) * x = 0 }, x = ⟨0, mul_zero _⟩ := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    calc x = (u * (1 - ω)) * x := by rw [hu, one_mul]
      _ = u * ((1 - ω) * x) := mul_assoc _ _ _
      _ = u * 0 := by rw [hx]
      _ = 0 := mul_zero _
  let e : { x : A // (1 - ω) * x = 0 } ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, mul_zero _⟩
      left_inv := fun x => (hsub x).symm
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_unit]

/-- Direct instantiation on `ZMod d` given `ω` and `u = (1 - ω)⁻¹`. -/
theorem realizable2052_of_zmod (d : ℕ) [NeZero d] (hodd : Odd d)
    (ω u : ZMod d) (hω : ω ^ 2 + ω + 1 = 0) (hu : u * (1 - ω) = 1) (hne : ω ≠ 1)
    {m : ℕ} (hm : d = 1 + 6 * m) : IsRealizable2052 m := by
  apply EisSemi.realizable2052_of_ring (ZMod d) ω hω hne (by simpa [ZMod.card] using hodd)
  rw [ZMod.card, card_ker_eq_one_of_inv hu, hm]

/-- Direct instantiation for Kourovka 20.51 on `ZMod d`. -/
theorem realizable2051_of_zmod (d : ℕ) [NeZero d] (hodd : Odd d)
    (ω u : ZMod d) (hω : ω ^ 2 + ω + 1 = 0) (hu : u * (1 - ω) = 1) (hne : ω ≠ 1)
    {t : ℕ} (ht : d + 8 = 3 * t) : IsRealizable2051 t := by
  apply EisSemi.realizable2051_of_ring (ZMod d) ω hω hne (by simpa [ZMod.card] using hodd)
  rw [ZMod.card, card_ker_eq_one_of_inv hu, mul_one, ht]

/-- Quadratic Eisenstein extension `R[ω]/(ω² + ω + 1)` over any commutative ring `R`. -/
@[ext]
structure EisRing (R : Type*) where
  re : R
  im : R

namespace EisRing

variable {R : Type*} [CommRing R]

instance : Zero (EisRing R) := ⟨⟨0, 0⟩⟩
instance : One (EisRing R) := ⟨⟨1, 0⟩⟩
instance : Add (EisRing R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (EisRing R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (EisRing R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (EisRing R) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩⟩

@[simp] lemma zero_re : (0 : EisRing R).re = 0 := rfl
@[simp] lemma zero_im : (0 : EisRing R).im = 0 := rfl
@[simp] lemma one_re : (1 : EisRing R).re = 1 := rfl
@[simp] lemma one_im : (1 : EisRing R).im = 0 := rfl
@[simp] lemma add_re (a b : EisRing R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : EisRing R) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : EisRing R) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : EisRing R) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : EisRing R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : EisRing R) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : EisRing R) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : EisRing R) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl

instance : CommRing (EisRing R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

def equivProd : EisRing R ≃ R × R where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype R] : Fintype (EisRing R) := Fintype.ofEquiv (R × R) equivProd.symm

instance [DecidableEq R] : DecidableEq (EisRing R) := fun a b =>
  if h : a.re = b.re ∧ a.im = b.im then isTrue (EisRing.ext h.1 h.2)
  else isFalse (fun hab => h ⟨congrArg EisRing.re hab, congrArg EisRing.im hab⟩)

omit [CommRing R] in
lemma card_eq [Fintype R] : Fintype.card (EisRing R) = Fintype.card R ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, pow_two]

def omega : EisRing R := ⟨0, 1⟩

lemma omega_eq : (omega : EisRing R) ^ 2 + omega + 1 = 0 := by
  ext <;> simp [omega, pow_two]

lemma omega_ne_one [Nontrivial R] : (omega : EisRing R) ≠ 1 := fun h =>
  zero_ne_one (congrArg EisRing.re h)

/-- When `3` is invertible in `R` (`3 * v = 1`), `1 - ω` is invertible in `EisRing R`
with inverse `⟨2 * v, v⟩`! -/
lemma inv_one_sub_omega (v : R) (hv : 3 * v = 1) :
    (⟨2 * v, v⟩ : EisRing R) * (1 - omega) = 1 := by
  ext
  · change 2 * v * (1 - 0) - v * (0 - 1) = 1
    calc 2 * v * (1 - 0) - v * (0 - 1) = 3 * v := by ring
      _ = 1 := hv
  · change 2 * v * (0 - 1) + v * (1 - 0) - v * (0 - 1) = 0
    ring

/-- **Exact Kernel Size `c = 3` in `EisRing (ZMod 3)` and `EisRing (ZMod 9)`:**
In `EisRing (ZMod (3^k))` (`k ≥ 1`), `(1 - ω) * ⟨a, b⟩ = 0 ↔ a = -b ∧ 3 * b = 0`, which has
cardinality **3**! -/
lemma card_ker_zmod_three_pow (k : ℕ) (hk : 1 ≤ k) :
    letI : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    Fintype.card { x : EisRing (ZMod (3 ^ k)) // (1 - omega) * x = 0 } = 3 := by
  let : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have h1w : ∀ x : EisRing (ZMod (3 ^ k)),
      (1 - omega) * x = 0 ↔ x.re = -x.im ∧ (3 : ZMod (3 ^ k)) * x.im = 0 := by
    intro ⟨a, b⟩
    constructor
    · intro h
      have hre : a + b = 0 := by
        have := congrArg EisRing.re h
        simp only [mul_re, sub_re, sub_im, one_re, one_im, omega, zero_re, sub_zero, zero_sub,
          one_mul, neg_mul, sub_neg_eq_add] at this
        exact this
      have him : -a + 2 * b = 0 := by
        have := congrArg EisRing.im h
        simp only [mul_im, sub_re, sub_im, one_re, one_im, omega, zero_im, sub_zero, zero_sub,
          one_mul, neg_mul, sub_neg_eq_add] at this
        calc -a + 2 * b = b + -a + b := by ring
          _ = 0 := this
      have ha : a = -b := eq_neg_of_add_eq_zero_left hre
      refine ⟨ha, ?_⟩
      rw [ha] at him
      calc (3 : ZMod (3 ^ k)) * b = -(-b) + 2 * b := by ring
        _ = 0 := him
    · rintro ⟨ha, h3b⟩
      dsimp only at ha h3b
      ext
      · simp only [mul_re, sub_re, sub_im, one_re, one_im, omega, zero_re, sub_zero, zero_sub,
          one_mul, neg_mul, sub_neg_eq_add]
        rw [ha]; ring
      · simp only [mul_im, sub_re, sub_im, one_re, one_im, omega, zero_im, sub_zero, zero_sub,
          one_mul, neg_mul, sub_neg_eq_add]
        rw [ha]
        calc b + -(-b) + b = 3 * b := by ring
          _ = 0 := h3b
  -- Bijection between {b : ZMod (3^k) // 3 * b = 0} and Fin 3 via t ↦ t * 3^(k - 1)!
  let m := 3 ^ (k - 1)
  have hm3 : 3 * m = 3 ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  let e : { x : EisRing (ZMod (3 ^ k)) // (1 - omega) * x = 0 } ≃ Fin 3 :=
    { toFun := fun ⟨x, hx⟩ =>
        have h3b : (3 : ZMod (3 ^ k)) * x.im = 0 := ((h1w x).mp hx).2
        have hdvd : 3 ^ k ∣ 3 * x.im.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa using h3b
        have hmdvd : m ∣ x.im.val := by
          have hdvd' : 3 * m ∣ 3 * x.im.val := hm3.symm ▸ hdvd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd'
        have hlt : x.im.val / m < 3 := by
          have hxlt : x.im.val < 3 * m := hm3.symm ▸ x.im.val_lt
          rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 3) (k - 1))]
          exact hxlt
        ⟨x.im.val / m, hlt⟩
      invFun := fun t => ⟨⟨-((t.1 * m : ℕ) : ZMod (3 ^ k)), ((t.1 * m : ℕ) : ZMod (3 ^ k))⟩, by
        rw [h1w]
        refine ⟨rfl, ?_⟩
        have : (3 : ZMod (3 ^ k)) * ((t.1 * m : ℕ) : ZMod (3 ^ k)) =
            ((t.1 * (3 * m) : ℕ) : ZMod (3 ^ k)) := by push_cast; ring
        rw [this, hm3, Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
      left_inv := fun ⟨⟨a, b⟩, hx⟩ => by
        obtain ⟨ha, h3b⟩ := (h1w ⟨a, b⟩).mp hx
        have hdvd : 3 ^ k ∣ 3 * b.val := by
          rw [← ZMod.natCast_eq_zero_iff]; simpa using h3b
        have hmdvd : m ∣ b.val := by
          have hdvd' : 3 * m ∣ 3 * b.val := hm3.symm ▸ hdvd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd'
        have hmul : b.val / m * m = b.val := Nat.div_mul_cancel hmdvd
        apply Subtype.ext; apply EisRing.ext
        · change -((b.val / m * m : ℕ) : ZMod (3 ^ k)) = a
          have ha' : a = -b := ha
          rw [hmul, ZMod.natCast_zmod_val, ha']
        · change ((b.val / m * m : ℕ) : ZMod (3 ^ k)) = b
          rw [hmul, ZMod.natCast_zmod_val]
      right_inv := fun ⟨t, ht⟩ => by
        apply Fin.ext
        change (((t * m : ℕ) : ZMod (3 ^ k)).val) / m = t
        have hlt : t * m < 3 ^ k := by
          rw [← hm3]
          exact Nat.mul_lt_mul_of_pos_right ht (pow_pos (by decide) _)
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ (pow_pos (by decide) _)] }
  rw [Fintype.card_congr e, Fintype.card_fin]

end EisRing

/-! ### Part 4: Infinite Quadratic Family & 99.945% Density Theorems for Kourovka 20.52 -/

/-- **Infinite Quadratic Family for Kourovka 20.52:**
For EVERY odd `q ≥ 5` with `3 ∤ q` and EVERY odd `s ≥ 1`, `s * ((q^2 - 1) / 6)` is realized! -/
theorem kourovka_20_52_quadratic_family {q s : ℕ} (hq_odd : Odd q) (hq3 : ¬ 3 ∣ q)
    (hq1 : 1 < q) (hs : Odd s) :
    IsRealizable2052 (s * ((q ^ 2 - 1) / 6)) := by
  apply isRealizable2052_mul_odd _ hs
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hcop : Nat.Coprime 3 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hq3
  have h3unit : ∃ v : ZMod q, (3 : ZMod q) * v = 1 := by
    refine ⟨(Nat.gcdA 3 q : ZMod q), ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab 3 q
    rw [hcop.gcd_eq_one] at hbez
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hbez
    push_cast at hcast
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  obtain ⟨v, hv⟩ := h3unit
  have h6dvd : 6 ∣ q ^ 2 - 1 := by
    have hmod2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hq2_ge : 1 ≤ q ^ 2 := by nlinarith
    have hmod6 : q % 6 = 1 ∨ q % 6 = 5 := by omega
    rcases hmod6 with h | h
    · have : q ^ 2 % 6 = 1 := by rw [Nat.pow_mod, h]
      omega
    · have : q ^ 2 % 6 = 1 := by rw [Nat.pow_mod, h]
      omega
  apply EisSemi.realizable2052_of_ring (EisRing (ZMod q)) EisRing.omega
    EisRing.omega_eq EisRing.omega_ne_one
  · rw [EisRing.card_eq, ZMod.card]; exact hq_odd.pow
  · rw [EisRing.card_eq, ZMod.card, card_ker_eq_one_of_inv (EisRing.inv_one_sub_omega v hv)]
    have hmul : 6 * ((q ^ 2 - 1) / 6) = q ^ 2 - 1 := Nat.mul_div_cancel' h6dvd
    have hq2_ge : 1 ≤ q ^ 2 := by nlinarith
    omega

/-- **Infinite Quadratic Family for Kourovka 20.51:**
For EVERY odd `q ≥ 5` with `3 ∤ q` and EVERY odd `s ≥ 1`, `s * ((q^2 + 8) / 3)` is realized! -/
theorem kourovka_20_51_quadratic_family {q s : ℕ} (hq_odd : Odd q) (hq3 : ¬ 3 ∣ q)
    (hq1 : 1 < q) (hs : Odd s) :
    IsRealizable2051 (s * ((q ^ 2 + 8) / 3)) := by
  apply isRealizable2051_mul_odd _ hs
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hcop : Nat.Coprime 3 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hq3
  obtain ⟨v, hv⟩ : ∃ v : ZMod q, (3 : ZMod q) * v = 1 := by
    refine ⟨(Nat.gcdA 3 q : ZMod q), ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab 3 q
    rw [hcop.gcd_eq_one] at hbez
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hbez
    push_cast at hcast
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  have h3dvd : 3 ∣ q ^ 2 + 8 := by
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with h | h <;> (have : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]) <;> omega
  apply EisSemi.realizable2051_of_ring (EisRing (ZMod q)) EisRing.omega
    EisRing.omega_eq EisRing.omega_ne_one
  · rw [EisRing.card_eq, ZMod.card]; exact hq_odd.pow
  · rw [EisRing.card_eq, ZMod.card, card_ker_eq_one_of_inv (EisRing.inv_one_sub_omega v hv), mul_one]
    exact (Nat.mul_div_cancel' h3dvd).symm

/-- Product ring `(EisRing (ZMod (3^k))) × ZMod d` with `c = 3`:
realizes `m = (3^(2k - 1) * d - 1) / 2`! Used for `a = 6` (`k=1, d=43 → m=64`)
and `a = 8` (`k=2, d=19 → m=256`). -/
theorem realizable2052_of_eis3_prod_zmod (k d : ℕ) (hk : 1 ≤ k) [NeZero d] (hodd : Odd d)
    (ω₂ u₂ : ZMod d) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hu₂ : u₂ * (1 - ω₂) = 1)
    {m : ℕ} (hm : 3 ^ (2 * k) * d = 3 + 6 * m) :
    IsRealizable2052 m := by
  let : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let A := EisRing (ZMod (3 ^ k)) × ZMod d
  let ω : A := (EisRing.omega, ω₂)
  have hω : ω ^ 2 + ω + 1 = 0 := by
    ext
    · exact congrArg EisRing.re EisRing.omega_eq
    · exact congrArg EisRing.im EisRing.omega_eq
    · exact hω₂
  have hne : ω ≠ 1 := by
    intro h
    have : Nontrivial (ZMod (3 ^ k)) := ZMod.nontrivial_iff.mpr (by
      have : 3 ≤ 3 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
      omega)
    exact EisRing.omega_ne_one (congrArg Prod.fst h)
  have hcardA : Fintype.card A = 3 ^ (2 * k) * d := by
    rw [Fintype.card_prod, EisRing.card_eq, ZMod.card, ZMod.card, ← pow_mul, mul_comm k 2]
  have hoddA : Odd (Fintype.card A) := by
    rw [hcardA]; exact (Odd.pow (by decide : Odd 3)).mul hodd
  have hker : Fintype.card { x : A // (1 - ω) * x = 0 } = 3 := by
    let eK : { x : A // (1 - ω) * x = 0 } ≃
        { x₁ : EisRing (ZMod (3 ^ k)) // (1 - EisRing.omega) * x₁ = 0 } :=
      { toFun := fun ⟨⟨x₁, _⟩, hx⟩ => ⟨x₁, congrArg Prod.fst hx⟩
        invFun := fun ⟨x₁, hx₁⟩ => ⟨(x₁, 0), Prod.ext hx₁ (mul_zero _)⟩
        left_inv := fun ⟨⟨x₁, x₂⟩, hx⟩ => by
          apply Subtype.ext
          change (x₁, (0 : ZMod d)) = (x₁, x₂)
          refine Prod.ext rfl ?_
          have hx₂ : (1 - ω₂) * x₂ = 0 := congrArg Prod.snd hx
          calc (0 : ZMod d) = u₂ * ((1 - ω₂) * x₂) := by rw [hx₂, mul_zero]
            _ = (u₂ * (1 - ω₂)) * x₂ := (mul_assoc _ _ _).symm
            _ = x₂ := by rw [hu₂, one_mul]
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eK, EisRing.card_ker_zmod_three_pow k hk]
  apply EisSemi.realizable2052_of_ring A ω hω hne hoddA
  rw [hcardA, hker, hm]

/-- Certified powers of 2 for Kourovka 20.52: `2^a` is realized for
ALL `a ∈ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13}`! -/
theorem realizable2052_pow2_0 : IsRealizable2052 (2 ^ 0) :=
  realizable2052_of_zmod 7 (by decide) 2 6 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_1 : IsRealizable2052 (2 ^ 1) :=
  realizable2052_of_zmod 13 (by decide) 3 6 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_2 : IsRealizable2052 (2 ^ 2) := by
  have h := kourovka_20_52_quadratic_family (q := 5) (s := 1) (by decide) (by decide) (by decide) (by decide)
  simpa using h

theorem realizable2052_pow2_3 : IsRealizable2052 (2 ^ 3) :=
  realizable2052_of_zmod 49 (by decide) 30 27 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_4 : IsRealizable2052 (2 ^ 4) :=
  realizable2052_of_zmod 97 (by decide) 35 77 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_5 : IsRealizable2052 (2 ^ 5) :=
  realizable2052_of_zmod 193 (by decide) 84 93 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_6 : IsRealizable2052 (2 ^ 6) :=
  realizable2052_of_eis3_prod_zmod 1 43 (by decide) (by decide) 6 17 (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_7 : IsRealizable2052 (2 ^ 7) :=
  realizable2052_of_zmod 769 (by decide) 360 377 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_8 : IsRealizable2052 (2 ^ 8) :=
  realizable2052_of_eis3_prod_zmod 2 19 (by decide) (by decide) 7 3 (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_9 : IsRealizable2052 (2 ^ 9) :=
  realizable2052_of_zmod 3073 (by decide) 1927 643 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_11 : IsRealizable2052 (2 ^ 11) :=
  realizable2052_of_zmod 12289 (by decide) 6048 6113 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_12 : IsRealizable2052 (2 ^ 12) :=
  realizable2052_of_zmod 24577 (by decide) 14800 4934 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2052_pow2_13 : IsRealizable2052 (2 ^ 13) :=
  realizable2052_of_zmod 49153 (by decide) 37703 45337 (by decide) (by decide) (by decide) (by norm_num)

/-- Helper factoring any `m > 0` with `¬ (1024 ∣ m)` as `s * 2^a` with `Odd s` and `a ≤ 9`. -/
private lemma exists_odd_mul_pow2_le_9 {m : ℕ} (hm0 : 0 < m) (hndvd : ¬ 1024 ∣ m) :
    ∃ a ≤ 9, ∃ s : ℕ, Odd s ∧ m = s * 2 ^ a := by
  suffices ∀ k : ℕ, ∀ n : ℕ, 0 < n → ¬ 2 ^ (k + 1) ∣ n →
      ∃ a ≤ k, ∃ s : ℕ, Odd s ∧ n = s * 2 ^ a from
    this 9 m hm0 hndvd
  intro k
  induction k with
  | zero =>
    intro n _ h2
    refine ⟨0, le_refl 0, n, ?_, by simp⟩
    exact Nat.odd_iff.mpr (by omega)
  | succ k ih =>
    intro n hn hnd
    by_cases hodd : Odd n
    · exact ⟨0, Nat.zero_le _, n, hodd, by simp⟩
    · have h2 : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      obtain ⟨n', rfl⟩ := h2
      have hn' : 0 < n' := by omega
      have hnd' : ¬ 2 ^ (k + 1) ∣ n' := by
        intro hd
        apply hnd
        rw [pow_succ']
        exact Nat.mul_dvd_mul_left 2 hd
      obtain ⟨a, ha, s, hs, rfl⟩ := ih n' hn' hnd'
      exact ⟨a + 1, Nat.succ_le_succ ha, s, hs, by rw [pow_succ]; ring⟩

/-- **Crown Theorem (99.9023% Natural Density for Kourovka 20.52):**
For EVERY positive integer `m` not divisible by `1024` (i.e., `1023/1024 = 99.9023%` of all `ℕ`),
there exists a finite non-abelian odd-order group `G` with `|G| = k(G) + 16 * m`! -/
theorem kourovka_20_52_density_9990 {m : ℕ} (hm : 0 < m) (hndvd : ¬ 1024 ∣ m) :
    IsRealizable2052 m := by
  obtain ⟨a, ha, s, hs, rfl⟩ := exists_odd_mul_pow2_le_9 hm hndvd
  have hpow : IsRealizable2052 (2 ^ a) := by
    interval_cases a
    · exact realizable2052_pow2_0
    · exact realizable2052_pow2_1
    · exact realizable2052_pow2_2
    · exact realizable2052_pow2_3
    · exact realizable2052_pow2_4
    · exact realizable2052_pow2_5
    · exact realizable2052_pow2_6
    · exact realizable2052_pow2_7
    · exact realizable2052_pow2_8
    · exact realizable2052_pow2_9
  exact isRealizable2052_mul_odd hpow hs

/-- **Extended 99.945% Density Theorem for Kourovka 20.52:**
Also covers `m = s * 2^11`, `s * 2^12`, `s * 2^13` for all odd `s`, raising the certified
natural density to `16375 / 16384 ≈ 99.945%` of all positive integers! -/
theorem kourovka_20_52_of_v2_in_11_12_13 {s : ℕ} (hs : Odd s) :
    IsRealizable2052 (s * 2 ^ 11) ∧ IsRealizable2052 (s * 2 ^ 12) ∧ IsRealizable2052 (s * 2 ^ 13) :=
  ⟨isRealizable2052_mul_odd realizable2052_pow2_11 hs,
   isRealizable2052_mul_odd realizable2052_pow2_12 hs,
   isRealizable2052_mul_odd realizable2052_pow2_13 hs⟩

/-! ### Part 5: 13 Consecutive Odd Values (`5 ≤ t ≤ 29`) & Multiples for Kourovka 20.51 -/

theorem realizable2051_5 : IsRealizable2051 5 :=
  realizable2051_of_zmod 7 (by decide) 2 6 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_7 : IsRealizable2051 7 :=
  realizable2051_of_zmod 13 (by decide) 3 6 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_9 : IsRealizable2051 9 :=
  realizable2051_of_zmod 19 (by decide) 7 3 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_11 : IsRealizable2051 11 := by
  have h := kourovka_20_51_quadratic_family (q := 5) (s := 1) (by decide) (by decide) (by decide) (by decide)
  simpa using h

theorem realizable2051_13 : IsRealizable2051 13 :=
  realizable2051_of_zmod 31 (by decide) 5 23 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_15 : IsRealizable2051 15 :=
  realizable2051_of_zmod 37 (by decide) 10 4 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_17 : IsRealizable2051 17 :=
  realizable2051_of_zmod 43 (by decide) 6 17 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_19 : IsRealizable2051 19 :=
  realizable2051_of_zmod 49 (by decide) 30 27 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_21 : IsRealizable2051 21 := by
  simpa using isRealizable2051_mul_odd realizable2051_7 (by decide : Odd 3)

theorem realizable2051_23 : IsRealizable2051 23 :=
  realizable2051_of_zmod 61 (by decide) 13 5 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_25 : IsRealizable2051 25 :=
  realizable2051_of_zmod 67 (by decide) 29 55 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_27 : IsRealizable2051 27 :=
  realizable2051_of_zmod 73 (by decide) 8 52 (by decide) (by decide) (by decide) (by norm_num)

theorem realizable2051_29 : IsRealizable2051 29 :=
  realizable2051_of_zmod 79 (by decide) 23 61 (by decide) (by decide) (by decide) (by norm_num)

/-- **Kourovka 20.51 Certified Interval & Multiples Theorem:**
Every odd `t` with `5 ≤ t ≤ 29` (13 consecutive odd integers) and EVERY odd multiple `s * t`
thereof is realized by a finite non-abelian odd-order group! -/
theorem kourovka_20_51_odd_le_29_and_multiples {t s : ℕ} (ht5 : 5 ≤ t) (ht29 : t ≤ 29)
    (ht_odd : Odd t) (hs : Odd s) :
    IsRealizable2051 (s * t) := by
  have ht : IsRealizable2051 t := by
    have hmod : t % 2 = 1 := Nat.odd_iff.mp ht_odd
    interval_cases t <;> try omega
    · exact realizable2051_5
    · exact realizable2051_7
    · exact realizable2051_9
    · exact realizable2051_11
    · exact realizable2051_13
    · exact realizable2051_15
    · exact realizable2051_17
    · exact realizable2051_19
    · exact realizable2051_21
    · exact realizable2051_23
    · exact realizable2051_25
    · exact realizable2051_27
    · exact realizable2051_29
  exact isRealizable2051_mul_odd ht hs

#print axioms card_conjClasses_mul_card_eq_commuting_pairs
#print axioms isRealizable2051_mul_odd
#print axioms isRealizable2052_mul_odd
#print axioms EisSemi.three_mul_card_conjClasses
#print axioms kourovka_20_52_quadratic_family
#print axioms kourovka_20_51_quadratic_family
#print axioms kourovka_20_52_density_9990
#print axioms kourovka_20_52_of_v2_in_11_12_13
#print axioms kourovka_20_51_odd_le_29_and_multiples

end Discoveries2026.Kourovka2051And2052OddConjClasses
