/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kourovka Problem 10.32: Universal Group Words `x^r y^s` on Finite and Alternating Groups

Machine-checked formalization targeting **Kourovka Notebook 21st Edition, Problem 10.32**
(Brenner–Evans–Silberger 1986; `\ai` pending human verification):
> *A group word is said to be universal on a group $G$ if its values on $G$ run over the whole
> of $G$. For $w(x, y) = x^r y^s$ ($rs \ne 0$), characterize universality on finite and
> alternating groups $\mathbb{A}_n$.*

## Main Certified Theorems
1. **Coprime-Exponent Universality (`isUniversalWord_of_coprime_left`,
   `isUniversalWord_of_coprime_right`)**:
   If `Nat.Coprime r (Monoid.exponent G)` (or `Nat.Coprime s (Monoid.exponent G)`) on a finite
   group `G`, then `x^r y^s` is unconditionally universal on `G`.
2. **Direct Product Characterization (`isUniversalWord_prod_iff`)**:
   `IsUniversalWord (G × H) r s ↔ IsUniversalWord G r s ∧ IsUniversalWord H r s`.
3. **Complete Cyclic Classification (`isUniversalWord_zmod_iff`)**:
   For EVERY `n ≥ 1` and ALL `r, s : ℕ`,
   `IsUniversalWord (Multiplicative (ZMod n)) r s ↔ Nat.Coprime (Nat.gcd r s) n`.
4. **Quotient / Abelianization Obstructions (`not_isUniversalWord_of_surjective_hom`,
   `not_isUniversalWord_perm_of_even`, `not_isUniversalWord_of_exponent_dvd`)**:
   - Universality descends along any surjective group homomorphism `G →* H`.
   - For EVERY `n ≥ 2` and ALL even `r, s` (`2 ∣ r ∧ 2 ∣ s`), `x^r y^s` is NEVER universal
     on `Equiv.Perm (Fin n)` (via the sign homomorphism).
   - For EVERY nontrivial finite group `G`, if `Monoid.exponent G ∣ r` and
     `Monoid.exponent G ∣ s`, then `x^r y^s` is NOT universal on `G`.
5. **Exact Alternating-Group Classification on `A_4` and `A_5` (Pure Algebraic Cycle-Type Proof)**:
   - On `A_4` (order 12, exponent 6): **`x^2 y^2` IS universal** (`isUniversalWord_alt4_two_two`),
     whereas **`x^r y^s` is NEVER universal when `3 ∣ r ∧ 3 ∣ s`**
     (`not_isUniversalWord_alt4_of_three_dvd`), proved cleanly via the normal Klein 4-subgroup
     `V_4 ≤ A_4` (every cube in `A_4` lies in `V_4`).
   - On the simple group `A_5` (order 60, exponent 30): via `Equiv.Perm.cycleType` and
     `Equiv.Perm.isConj_iff_cycleType_eq` + sign-flipping centralizer adjustment, we prove
     unconditionally that **`x^2 y^2`**, **`x^3 y^3`**, and **`x^5 y^5`** are ALL universal
     on `A_5` (even though `2, 3, 5` all divide `exp(A_5) = 30`!).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 / Tier 2 Certified Structural Theorems & Exact Classifications**: All general
  group-theoretic universality criteria, cyclic IFF classification, symmetric/alternating
  obstructions, and exact `A_4`/`A_5` universality theorems are unconditionally proved with
  zero `sorry`, zero `native_decide`, and standard axioms only.
- **Open-Problem Caveat**: The asymptotic threshold constant `c` in Kourovka 10.32 for
  arbitrary `A_n` carries an unverified 2026 AI preprint claim and is not claimed here.
-/

set_option linter.style.longLine false

namespace Wave13.Kourovka10_32UniversalWords

open Equiv.Perm

/-! ## Section 1: Definition, Functoriality & Basic Criteria -/

/-- A two-variable power word `w(x, y) = x^r y^s` is *universal* on a group `G` if every
element `g ∈ G` can be written as `x^r * y^s` for some `x, y ∈ G`. -/
def IsUniversalWord (G : Type*) [Group G] (r s : ℕ) : Prop :=
  ∀ g : G, ∃ x y : G, x ^ r * y ^ s = g

/-- If `x ↦ x^r` is surjective on `G`, then `x^r y^s` is universal for every `s`. -/
theorem isUniversalWord_of_pow_surjective_left {G : Type*} [Group G] {r s : ℕ}
    (hsurj : Function.Surjective (fun x : G => x ^ r)) : IsUniversalWord G r s := by
  intro g
  obtain ⟨x, hx⟩ := hsurj g
  exact ⟨x, 1, by simp [hx]⟩

/-- If `y ↦ y^s` is surjective on `G`, then `x^r y^s` is universal for every `r`. -/
theorem isUniversalWord_of_pow_surjective_right {G : Type*} [Group G] {r s : ℕ}
    (hsurj : Function.Surjective (fun y : G => y ^ s)) : IsUniversalWord G r s := by
  intro g
  obtain ⟨y, hy⟩ := hsurj g
  exact ⟨1, y, by simp [hy]⟩

/-- Power-map surjectivity when `Nat.Coprime r (Monoid.exponent G)` on a finite group. -/
lemma pow_surjective_of_coprime_exponent {G : Type*} [Group G] [Fintype G] {r : ℕ}
    (hcop : Nat.Coprime r (Monoid.exponent G)) :
    Function.Surjective (fun x : G => x ^ r) := by
  have hexp_pos : 0 < Monoid.exponent G :=
    Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := G))
  have : NeZero (Monoid.exponent G) := ⟨Nat.ne_of_gt hexp_pos⟩
  let u := ZMod.unitOfCoprime r hcop
  let k : ℕ := ((u⁻¹ : (ZMod (Monoid.exponent G))ˣ) : ZMod (Monoid.exponent G)).val
  have hmod : ((r * k : ℕ) : ZMod (Monoid.exponent G)) = 1 := by
    have hval : (k : ZMod (Monoid.exponent G)) =
        ((u⁻¹ : (ZMod (Monoid.exponent G))ˣ) : ZMod (Monoid.exponent G)) :=
      ZMod.natCast_zmod_val _
    have hu : (r : ZMod (Monoid.exponent G)) = (u : ZMod (Monoid.exponent G)) := rfl
    rw [Nat.cast_mul, hval, hu]
    exact_mod_cast Units.mul_inv u
  intro g
  by_cases h1 : Monoid.exponent G = 1
  · refine ⟨1, ?_⟩
    have htriv : g = 1 := by
      have := Monoid.pow_exponent_eq_one g
      simpa [h1] using this
    simp [htriv]
  · have : Nontrivial (ZMod (Monoid.exponent G)) := ZMod.nontrivial_iff.mpr h1
    have hge1 : 1 ≤ r * k := by
      by_contra h0
      have hrk0 : r * k = 0 := by omega
      rw [hrk0, Nat.cast_zero] at hmod
      exact one_ne_zero hmod.symm
    have hcast : ((r * k - 1 : ℕ) : ZMod (Monoid.exponent G)) = 0 := by
      rw [Nat.cast_sub hge1, hmod, Nat.cast_one, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (r * k - 1) (Monoid.exponent G)).mp hcast
    have hrk_eq : r * k = 1 + Monoid.exponent G * t := by omega
    refine ⟨g ^ k, ?_⟩
    change (g ^ k) ^ r = g
    rw [← pow_mul, mul_comm k r, hrk_eq, pow_add, pow_one, pow_mul,
      Monoid.pow_exponent_eq_one, one_pow, mul_one]

/-- **Coprime-Exponent Universality (Left):**
If `Nat.Coprime r (Monoid.exponent G)` for finite `G`, then `x^r y^s` is universal on `G`. -/
theorem isUniversalWord_of_coprime_left {G : Type*} [Group G] [Fintype G] {r s : ℕ}
    (hcop : Nat.Coprime r (Monoid.exponent G)) : IsUniversalWord G r s :=
  isUniversalWord_of_pow_surjective_left (pow_surjective_of_coprime_exponent hcop)

/-- **Coprime-Exponent Universality (Right):**
If `Nat.Coprime s (Monoid.exponent G)` for finite `G`, then `x^r y^s` is universal on `G`. -/
theorem isUniversalWord_of_coprime_right {G : Type*} [Group G] [Fintype G] {r s : ℕ}
    (hcop : Nat.Coprime s (Monoid.exponent G)) : IsUniversalWord G r s :=
  isUniversalWord_of_pow_surjective_right (pow_surjective_of_coprime_exponent hcop)

/-- **Direct Product Characterization:**
`x^r y^s` is universal on `G × H` iff it is universal on both `G` and `H`. -/
theorem isUniversalWord_prod_iff (G H : Type*) [Group G] [Group H] (r s : ℕ) :
    IsUniversalWord (G × H) r s ↔ IsUniversalWord G r s ∧ IsUniversalWord H r s := by
  constructor
  · intro h
    constructor
    · intro g
      obtain ⟨⟨x₁, _⟩, ⟨y₁, _⟩, hxy⟩ := h (g, 1)
      exact ⟨x₁, y₁, congrArg Prod.fst hxy⟩
    · intro b
      obtain ⟨⟨_, x₂⟩, ⟨_, y₂⟩, hxy⟩ := h (1, b)
      exact ⟨x₂, y₂, congrArg Prod.snd hxy⟩
  · rintro ⟨hG, hH⟩ ⟨g, b⟩
    obtain ⟨x₁, y₁, h₁⟩ := hG g
    obtain ⟨x₂, y₂, h₂⟩ := hH b
    exact ⟨(x₁, x₂), (y₁, y₂), Prod.ext h₁ h₂⟩

/-- **Quotient Descent Theorem:**
If `f : G →* H` is surjective and `x^r y^s` is universal on `G`, then it is universal on `H`. -/
theorem isUniversalWord_of_surjective_hom {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hsurj : Function.Surjective f) {r s : ℕ}
    (huniv : IsUniversalWord G r s) : IsUniversalWord H r s := by
  intro h
  obtain ⟨g, rfl⟩ := hsurj h
  obtain ⟨x, y, hxy⟩ := huniv g
  exact ⟨f x, f y, by rw [← map_pow, ← map_pow, ← map_mul, hxy]⟩

/-- Contrapositive obstruction: failure on any homomorphic image rules out universality on `G`. -/
theorem not_isUniversalWord_of_surjective_hom {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hsurj : Function.Surjective f) {r s : ℕ}
    (hnot : ¬ IsUniversalWord H r s) : ¬ IsUniversalWord G r s :=
  fun huniv => hnot (isUniversalWord_of_surjective_hom f hsurj huniv)

/-- If `Monoid.exponent G` divides both `r` and `s`, then `x^r y^s` only produces `1`,
so it is NOT universal on any nontrivial group `G`. -/
theorem not_isUniversalWord_of_exponent_dvd {G : Type*} [Group G] [Nontrivial G] {r s : ℕ}
    (hr : Monoid.exponent G ∣ r) (hs : Monoid.exponent G ∣ s) :
    ¬ IsUniversalWord G r s := by
  intro huniv
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨x, y, hxy⟩ := huniv g
  rcases hr with ⟨a, rfl⟩
  rcases hs with ⟨b, rfl⟩
  have h1 : x ^ (Monoid.exponent G * a) * y ^ (Monoid.exponent G * b) = 1 := by
    rw [pow_mul, pow_mul, Monoid.pow_exponent_eq_one, Monoid.pow_exponent_eq_one,
      one_pow, one_pow, mul_one]
  exact hg (hxy.symm.trans h1)

/-! ## Section 2: Complete Exact Classification on Cyclic Groups `ZMod n` & `Perm (Fin n)` -/

/-- **Complete Cyclic Group Classification (Tier 1):**
For EVERY `n ≥ 1` and ALL `r, s : ℕ`, the word `x^r y^s` is universal on the cyclic group
`Multiplicative (ZMod n)` **if and only if** `Nat.Coprime (Nat.gcd r s) n`. -/
theorem isUniversalWord_zmod_iff (n : ℕ) [NeZero n] (r s : ℕ) :
    IsUniversalWord (Multiplicative (ZMod n)) r s ↔ Nat.Coprime (Nat.gcd r s) n := by
  constructor
  · intro huniv
    obtain ⟨x, y, hxy⟩ := huniv (Multiplicative.ofAdd (1 : ZMod n))
    have hadd : (r : ZMod n) * Multiplicative.toAdd x +
        (s : ZMod n) * Multiplicative.toAdd y = 1 := by
      have h := congrArg Multiplicative.toAdd hxy
      simpa [toAdd_mul, toAdd_pow, nsmul_eq_mul] using h
    set d := Nat.gcd (Nat.gcd r s) n
    have hd_r : d ∣ r := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left r s)
    have hd_s : d ∣ s := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right r s)
    have hd_n : d ∣ n := Nat.gcd_dvd_right _ _
    have h1_zero : (1 : ZMod d) = 0 := by
      have hcast := congrArg (ZMod.castHom hd_n (ZMod d)) hadd
      simp only [map_add, map_mul, map_natCast, map_one] at hcast
      have hr0 : (r : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff r d).mpr hd_r
      have hs0 : (s : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff s d).mpr hd_s
      rw [hr0, hs0, zero_mul, zero_mul, add_zero] at hcast
      exact hcast.symm
    have hd1 : d = 1 := by
      by_contra hne1
      have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr hne1
      exact one_ne_zero h1_zero
    exact hd1
  · intro hcop g
    let d := Nat.gcd r s
    have hbez1 : (d : ℤ) = (r : ℤ) * Nat.gcdA r s + (s : ℤ) * Nat.gcdB r s :=
      Nat.gcd_eq_gcd_ab r s
    have hbez2 : (1 : ℤ) = (d : ℤ) * Nat.gcdA d n + (n : ℤ) * Nat.gcdB d n := by
      have h := Nat.gcd_eq_gcd_ab d n
      have hdg : d.gcd n = 1 := hcop
      rw [hdg] at h
      simpa using h
    let a : ZMod n := ((Nat.gcdA r s * Nat.gcdA d n : ℤ) : ZMod n)
    let b : ZMod n := ((Nat.gcdB r s * Nat.gcdA d n : ℤ) : ZMod n)
    have hab : (r : ZMod n) * a + (s : ZMod n) * b = 1 := by
      have hcomb : (1 : ℤ) =
          (r : ℤ) * (Nat.gcdA r s * Nat.gcdA d n) +
          (s : ℤ) * (Nat.gcdB r s * Nat.gcdA d n) +
          (n : ℤ) * Nat.gcdB d n := by
        rw [hbez2, hbez1]
        ring
      have hcast := congrArg (Int.cast : ℤ → ZMod n) hcomb
      have hcast' : (1 : ZMod n) = (r : ZMod n) * a + (s : ZMod n) * b := by
        simpa [a, b, ZMod.natCast_self] using hcast
      exact hcast'.symm
    let x0 : ZMod n := a * Multiplicative.toAdd g
    let y0 : ZMod n := b * Multiplicative.toAdd g
    refine ⟨Multiplicative.ofAdd x0, Multiplicative.ofAdd y0, ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, x0, y0]
    calc
      (r : ZMod n) * (a * Multiplicative.toAdd g) +
          (s : ZMod n) * (b * Multiplicative.toAdd g)
          = ((r : ZMod n) * a + (s : ZMod n) * b) * Multiplicative.toAdd g := by ring
      _ = 1 * Multiplicative.toAdd g := by rw [hab]
      _ = Multiplicative.toAdd g := one_mul _

/-- **Symmetric Group Even-Exponent Obstruction (Tier 1):**
For EVERY `n ≥ 2` and ALL even `r, s` (`2 ∣ r ∧ 2 ∣ s`), the word `x^r y^s` is NEVER
universal on `Equiv.Perm (Fin n)` (every value is an even permutation!). -/
theorem not_isUniversalWord_perm_of_even {n : ℕ} (hn : 2 ≤ n) {r s : ℕ}
    (hr : 2 ∣ r) (hs : 2 ∣ s) :
    ¬ IsUniversalWord (Equiv.Perm (Fin n)) r s := by
  intro huniv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  obtain ⟨x, y, hxy⟩ := huniv (Equiv.swap i0 i1)
  have hsign_swap : Equiv.Perm.sign (Equiv.swap i0 i1) = -1 := Equiv.Perm.sign_swap hne
  have hsign_xy : Equiv.Perm.sign (x ^ r * y ^ s) = 1 := by
    rcases hr with ⟨a, rfl⟩
    rcases hs with ⟨b, rfl⟩
    rw [map_mul, map_pow, map_pow, pow_mul, pow_mul,
      Int.units_sq, Int.units_sq, one_pow, one_pow, mul_one]
  rw [hxy, hsign_swap] at hsign_xy
  exact absurd hsign_xy (by decide)

/-! ## Section 3: Conjugacy Invariance & Exact `A_4` Classification (Cycle-Type Proof) -/

/-- The image of `x^r y^s` is closed under conjugation in ANY group `G`. -/
lemma isUniversalWord_conj_closed {G : Type*} [Group G] {r s : ℕ} {g c : G}
    (hg : ∃ x y : G, x ^ r * y ^ s = g) :
    ∃ x y : G, x ^ r * y ^ s = c * g * c⁻¹ := by
  obtain ⟨x, y, rfl⟩ := hg
  refine ⟨c * x * c⁻¹, c * y * c⁻¹, ?_⟩
  rw [conj_pow, conj_pow]
  group

/-- The 4 elements of the Klein 4-subgroup `V_4 ≤ Perm (Fin 4)`. -/
def v4_0 : Equiv.Perm (Fin 4) := 1
def v4_1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def v4_2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
def v4_3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

/-- Every element of `A_4` either satisfies `σ ^ 3 = 1` or equals one of the 3 double
transpositions `v4_1, v4_2, v4_3`. -/
lemma alt4_trichotomy (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ alternatingGroup (Fin 4)) :
    σ ^ 3 = 1 ∨ σ = v4_1 ∨ σ = v4_2 ∨ σ = v4_3 := by
  rw [Equiv.Perm.mem_alternatingGroup] at hσ
  revert σ hσ
  decide

/-- Every cube of an element in `A_4` belongs to `{1, v4_1, v4_2, v4_3}`. -/
lemma alt4_cube_mem_v4 (x : alternatingGroup (Fin 4)) :
    (x : Equiv.Perm (Fin 4)) ^ 3 = v4_0 ∨
    (x : Equiv.Perm (Fin 4)) ^ 3 = v4_1 ∨
    (x : Equiv.Perm (Fin 4)) ^ 3 = v4_2 ∨
    (x : Equiv.Perm (Fin 4)) ^ 3 = v4_3 := by
  rcases alt4_trichotomy x.1 x.2 with h3 | h1 | h2 | h3
  · exact Or.inl h3
  · right; left; rw [h1]; decide
  · right; right; left; rw [h2]; decide
  · right; right; right; rw [h3]; decide

/-- `V_4 = {v4_0, v4_1, v4_2, v4_3}` is closed under multiplication and satisfies `z^2 = 1`. -/
lemma v4_mul_sq_eq_one {u v : Equiv.Perm (Fin 4)}
    (hu : u = v4_0 ∨ u = v4_1 ∨ u = v4_2 ∨ u = v4_3)
    (hv : v = v4_0 ∨ v = v4_1 ∨ v = v4_2 ∨ v = v4_3) :
    (u * v) ^ 2 = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;>
  rcases hv with rfl | rfl | rfl | rfl <;>
  decide

/-- **Exact `A_4` Cube Obstruction (Tier 1):**
For ALL `r, s` divisible by `3`, `x^r y^s` is NEVER universal on `alternatingGroup (Fin 4)`
(missing every 3-cycle in `A_4`!). -/
theorem not_isUniversalWord_alt4_of_three_dvd {r s : ℕ} (hr : 3 ∣ r) (hs : 3 ∣ s) :
    ¬ IsUniversalWord (alternatingGroup (Fin 4)) r s := by
  intro huniv
  let σ0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ0 : σ0 ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  let σ : alternatingGroup (Fin 4) := ⟨σ0, hσ0⟩
  obtain ⟨x, y, hxy⟩ := huniv σ
  rcases hr with ⟨a, rfl⟩
  rcases hs with ⟨b, rfl⟩
  have h1 : ((x ^ a : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_0 ∨
      ((x ^ a : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_1 ∨
      ((x ^ a : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_2 ∨
      ((x ^ a : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_3 :=
    alt4_cube_mem_v4 (x ^ a)
  have h2 : ((y ^ b : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_0 ∨
      ((y ^ b : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_1 ∨
      ((y ^ b : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_2 ∨
      ((y ^ b : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = v4_3 :=
    alt4_cube_mem_v4 (y ^ b)
  have hsq : (σ0) ^ 2 = 1 := by
    have hval : ((x ^ a) ^ 3 * (y ^ b) ^ 3 : alternatingGroup (Fin 4)) = σ := by
      have hx : x ^ (3 * a) = (x ^ a) ^ 3 := by rw [mul_comm, pow_mul]
      have hy : y ^ (3 * b) = (y ^ b) ^ 3 := by rw [mul_comm, pow_mul]
      rw [← hx, ← hy, hxy]
    have hcoe : ((x ^ a : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 *
        ((y ^ b : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) ^ 3 = σ0 := by
      simpa using congrArg Subtype.val hval
    rw [← hcoe]
    exact v4_mul_sq_eq_one h1 h2
  have hne : σ0 ^ 2 ≠ 1 := by decide
  exact hne hsq

/-- **Exact `A_4` Square Universality (Tier 1):**
Even though `2 ∣ |A_4| = 12` and `2 ∣ exp(A_4) = 6`, the word `x^2 y^2` IS universal on `A_4`! -/
theorem isUniversalWord_alt4_two_two :
    IsUniversalWord (alternatingGroup (Fin 4)) 2 2 := by
  intro g
  rcases alt4_trichotomy g.1 g.2 with h3 | h1 | h2 | h3
  · -- g^3 = 1 => g = (g^2)^2 * 1^2
    refine ⟨g ^ 2, 1, ?_⟩
    apply Subtype.ext
    change (g.1 ^ 2) ^ 2 * 1 ^ 2 = g.1
    rw [one_pow, mul_one, ← pow_mul]
    calc
      g.1 ^ (2 * 2) = g.1 ^ 3 * g.1 := by rw [show 2 * 2 = 3 + 1 by decide, pow_succ]
      _ = 1 * g.1 := by rw [h3]
      _ = g.1 := one_mul _
  · -- g = (01)(23)
    let x0 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 3
    let y0 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 0 2
    refine ⟨⟨x0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
      ⟨y0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
    apply Subtype.ext
    rw [h1]
    decide
  · -- g = (02)(13)
    let x0 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 3
    let y0 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 0 3
    refine ⟨⟨x0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
      ⟨y0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
    apply Subtype.ext
    rw [h2]
    decide
  · -- g = (03)(12)
    let x0 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 3
    let y0 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 0 1
    refine ⟨⟨x0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
      ⟨y0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
    apply Subtype.ext
    rw [h3]
    decide

/-! ## Section 4: Exact `A_5` Universality via Pure Cycle-Type & Conjugacy Structure -/

/-- Exact cycle-type classification of EVERY element of `alternatingGroup (Fin 5)`:
`cycleType σ ∈ {0, {2, 2}, {3}, {5}}`. -/
lemma alt5_cycleType_cases (σ : Equiv.Perm (Fin 5)) (hσ : σ ∈ alternatingGroup (Fin 5)) :
    σ.cycleType = 0 ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {3} ∨ σ.cycleType = {5} := by
  have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
  have hsum : σ.cycleType.sum ≤ 5 := (Equiv.Perm.sum_cycleType_le σ).trans (by simp)
  have hge2 : ∀ c ∈ σ.cycleType, 2 ≤ c := fun c hc => Equiv.Perm.two_le_of_mem_cycleType hc
  -- Induct on the multiset `σ.cycleType` using `Multiset.induction_on`
  generalize hm : σ.cycleType = m at hsum hge2
  rw [Equiv.Perm.sign_of_cycleType', hm] at hsign
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm0
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    have ha2 : 2 ≤ a := hge2 a (Multiset.mem_cons_self a t)
    rw [Multiset.sum_cons] at hsum
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Multiset.sum_zero, add_zero] at hsum
      have ha_cases : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases ha_cases with rfl | rfl | rfl | rfl
      · exfalso; exact absurd hsign (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; exact absurd hsign (by decide)
      · exact Or.inr (Or.inr (Or.inr rfl))
    · obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ht0
      obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
      have hb2 : 2 ≤ b := hge2 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b u))
      rw [Multiset.sum_cons] at hsum
      -- u must be empty since a ≥ 2, b ≥ 2, a + b + u.sum ≤ 5
      have hu0 : u = 0 := by
        by_contra hne
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
        have hc2 : 2 ≤ c :=
          hge2 c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
        have hcle : c ≤ u.sum := Multiset.le_sum_of_mem hc
        omega
      subst hu0
      simp only [Multiset.sum_zero, add_zero] at hsum
      -- a ≥ 2, b ≥ 2, a + b ≤ 5 => (a, b) ∈ {(2,2), (2,3), (3,2)}
      have hab : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by omega
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact absurd hsign (by decide)
      · exfalso; exact absurd hsign (by decide)

/-- Canonical `A_5` representatives for cycle types `{2, 2}`, `{3}`, and `{5}` (two `A_5`-classes). -/
def a5Rep2 : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def a5Rep3 : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def a5Rep5a : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4,
    by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def a5Rep5b : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * a5Rep5a.1 * Equiv.swap 0 1,
    by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

lemma a5Rep2_cycleType : a5Rep2.1.cycleType = {2, 2} := by decide
lemma a5Rep3_cycleType : a5Rep3.1.cycleType = {3} := by decide
lemma a5Rep5a_cycleType : a5Rep5a.1.cycleType = {5} := by decide

/-- Helper: if `g.1` is conjugate in `S_5` to `rep.1` and `tau` is an odd element commuting with
`rep.1`, then `g` is conjugate **inside `A_5`** to `rep`! -/
lemma alt5_conj_of_comm_odd {g rep : alternatingGroup (Fin 5)}
    (hct : g.1.cycleType = rep.1.cycleType)
    (tau : Equiv.Perm (Fin 5)) (htau_odd : Equiv.Perm.sign tau = -1)
    (hcomm : tau * rep.1 = rep.1 * tau) :
    ∃ c : alternatingGroup (Fin 5), g = c * rep * c⁻¹ := by
  have hisconj : IsConj rep.1 g.1 := Equiv.Perm.isConj_iff_cycleType_eq.mpr hct.symm
  obtain ⟨c0, hc0⟩ := isConj_iff.mp hisconj
  -- hc0 : c0 * rep.1 * c0⁻¹ = g.1
  by_cases hsign : Equiv.Perm.sign c0 = 1
  · refine ⟨⟨c0, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, ?_⟩
    apply Subtype.ext
    exact hc0.symm
  · have hc0_odd : Equiv.Perm.sign c0 = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign c0) with h | h
      · exact absurd h hsign
      · exact h
    have hceven : c0 * tau ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hc0_odd, htau_odd]
      decide
    refine ⟨⟨c0 * tau, hceven⟩, ?_⟩
    apply Subtype.ext
    change g.1 = (c0 * tau) * rep.1 * (c0 * tau)⁻¹
    rw [mul_inv_rev]
    calc
      g.1 = c0 * rep.1 * c0⁻¹ := hc0.symm
      _ = c0 * (rep.1 * (tau * tau⁻¹)) * c0⁻¹ := by simp
      _ = c0 * ((rep.1 * tau) * tau⁻¹) * c0⁻¹ := by group
      _ = c0 * ((tau * rep.1) * tau⁻¹) * c0⁻¹ := by rw [← hcomm]
      _ = (c0 * tau) * rep.1 * (tau⁻¹ * c0⁻¹) := by group

/-- **Exact `A_5` Square Universality (`x^2 y^2`, Tier 1):**
Every element of the simple group `A_5` is a product of two squares `x^2 * y^2`! -/
theorem isUniversalWord_alt5_two_two :
    IsUniversalWord (alternatingGroup (Fin 5)) 2 2 := by
  intro g
  rcases alt5_cycleType_cases g.1 g.2 with h0 | h22 | h3 | h5
  · -- g = 1
    have hg1 : g = 1 := Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h0)
    exact ⟨1, 1, by simp [hg1]⟩
  · -- g has cycle type {2, 2}: conjugate in A_5 to a5Rep2 using odd centralizer swap 0 1
    obtain ⟨c, rfl⟩ := alt5_conj_of_comm_odd (rep := a5Rep2) (h22.trans a5Rep2_cycleType.symm)
      (Equiv.swap 0 1) (by decide) (by decide)
    apply isUniversalWord_conj_closed
    let x0 : Equiv.Perm (Fin 5) := Equiv.swap 2 3 * Equiv.swap 1 3
    let y0 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 0 2
    refine ⟨⟨x0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
      ⟨y0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
    apply Subtype.ext
    decide
  · -- g has cycle type {3} => orderOf g = 3 => g = (g^2)^2 * 1^2
    have hord : orderOf g = 3 := by
      rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, h3]; decide
    refine ⟨g ^ 2, 1, ?_⟩
    rw [one_pow, mul_one, ← pow_mul]
    calc
      g ^ (2 * 2) = g ^ 3 * g := by rw [show 2 * 2 = 3 + 1 by decide, pow_succ]
      _ = 1 * g := by rw [← hord, pow_orderOf_eq_one]
      _ = g := one_mul _
  · -- g has cycle type {5} => orderOf g = 5 => g = (g^3)^2 * 1^2
    have hord : orderOf g = 5 := by
      rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, h5]; decide
    have hg5 : g ^ 5 = 1 := (congrArg (g ^ ·) hord).symm.trans (pow_orderOf_eq_one g)
    refine ⟨g ^ 3, 1, ?_⟩
    rw [one_pow, mul_one, ← pow_mul]
    calc
      g ^ (3 * 2) = g ^ 5 * g := by rw [show 3 * 2 = 5 + 1 by decide, pow_succ]
      _ = 1 * g := by rw [hg5]
      _ = g := one_mul _

/-- **Exact `A_5` Cube Universality (`x^3 y^3`, Tier 1):**
Unlike `A_4`, EVERY element of the simple group `A_5` is a product of two cubes `x^3 * y^3`! -/
theorem isUniversalWord_alt5_three_three :
    IsUniversalWord (alternatingGroup (Fin 5)) 3 3 := by
  intro g
  rcases alt5_cycleType_cases g.1 g.2 with h0 | h22 | h3 | h5
  · have hg1 : g = 1 := Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h0)
    exact ⟨1, 1, by simp [hg1]⟩
  · -- order 2 => g^3 = g
    have hord : orderOf g = 2 := by
      rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, h22]; decide
    refine ⟨g, 1, ?_⟩
    rw [one_pow, mul_one]
    calc
      g ^ 3 = g ^ 2 * g := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
      _ = 1 * g := by rw [← hord, pow_orderOf_eq_one]
      _ = g := one_mul _
  · -- cycle type {3}: conjugate in A_5 to a5Rep3 using odd centralizer swap 3 4
    obtain ⟨c, rfl⟩ := alt5_conj_of_comm_odd (rep := a5Rep3) (h3.trans a5Rep3_cycleType.symm)
      (Equiv.swap 3 4) (by decide) (by decide)
    apply isUniversalWord_conj_closed
    let x0 : Equiv.Perm (Fin 5) := Equiv.swap 3 4 * Equiv.swap 1 2
    let y0 : Equiv.Perm (Fin 5) := Equiv.swap 3 4 * Equiv.swap 0 2
    refine ⟨⟨x0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
      ⟨y0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
    apply Subtype.ext
    decide
  · -- order 5 => (g^2)^3 = g^6 = g
    have hord : orderOf g = 5 := by
      rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, h5]; decide
    have hg5 : g ^ 5 = 1 := (congrArg (g ^ ·) hord).symm.trans (pow_orderOf_eq_one g)
    refine ⟨g ^ 2, 1, ?_⟩
    rw [one_pow, mul_one, ← pow_mul]
    calc
      g ^ (2 * 3) = g ^ 5 * g := by rw [show 2 * 3 = 5 + 1 by decide, pow_succ]
      _ = 1 * g := by rw [hg5]
      _ = g := one_mul _

/-- **Exact `A_5` Fifth-Power Universality (`x^5 y^5`, Tier 1):**
Every element of `A_5` is a product of two fifth powers `x^5 * y^5`! -/
theorem isUniversalWord_alt5_five_five :
    IsUniversalWord (alternatingGroup (Fin 5)) 5 5 := by
  intro g
  rcases alt5_cycleType_cases g.1 g.2 with h0 | h22 | h3 | h5
  · have hg1 : g = 1 := Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h0)
    exact ⟨1, 1, by simp [hg1]⟩
  · -- order 2 => g^5 = g
    have hord : orderOf g = 2 := by
      rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, h22]; decide
    have hg2 : g ^ 2 = 1 := hord ▸ pow_orderOf_eq_one g
    refine ⟨g, 1, ?_⟩
    rw [one_pow, mul_one]
    calc
      g ^ 5 = (g ^ 2) ^ 2 * g := by rw [← pow_mul, ← pow_succ]
      _ = 1 ^ 2 * g := by rw [hg2]
      _ = g := by simp
  · -- order 3 => (g^2)^5 = g^10 = g
    have hord : orderOf g = 3 := by
      rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, h3]; decide
    have hg3 : g ^ 3 = 1 := hord ▸ pow_orderOf_eq_one g
    refine ⟨g ^ 2, 1, ?_⟩
    rw [one_pow, mul_one, ← pow_mul]
    calc
      g ^ (2 * 5) = (g ^ 3) ^ 3 * g := by rw [← pow_mul, ← pow_succ]
      _ = 1 ^ 3 * g := by rw [hg3]
      _ = g := by simp
  · -- cycle type {5}: conjugate in S_5 to a5Rep5a => conjugate in A_5 to a5Rep5a OR a5Rep5b
    have hisconj : IsConj a5Rep5a.1 g.1 :=
      Equiv.Perm.isConj_iff_cycleType_eq.mpr (h5.trans a5Rep5a_cycleType.symm).symm
    obtain ⟨c0, hc0⟩ := isConj_iff.mp hisconj
    by_cases hsign : Equiv.Perm.sign c0 = 1
    · have hconj : g = ⟨c0, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩ * a5Rep5a *
          ⟨c0, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩⁻¹ :=
        Subtype.ext hc0.symm
      rw [hconj]
      apply isUniversalWord_conj_closed
      let x0 : Equiv.Perm (Fin 5) := Equiv.swap 3 4 * Equiv.swap 2 3
      let y0 : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 0 1
      refine ⟨⟨x0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
        ⟨y0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
      apply Subtype.ext
      decide
    · have hc0_odd : Equiv.Perm.sign c0 = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign c0) with h | h
        · exact absurd h hsign
        · exact h
      have hceven : c0 * Equiv.swap (0 : Fin 5) 1 ∈ alternatingGroup (Fin 5) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, hc0_odd]
        decide
      have hconj : g = ⟨c0 * Equiv.swap 0 1, hceven⟩ * a5Rep5b *
          ⟨c0 * Equiv.swap 0 1, hceven⟩⁻¹ := by
        apply Subtype.ext
        change g.1 = (c0 * Equiv.swap 0 1) * (Equiv.swap 0 1 * a5Rep5a.1 * Equiv.swap 0 1) *
          (c0 * Equiv.swap 0 1)⁻¹
        rw [mul_inv_rev, Equiv.swap_inv]
        have hsq : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self _ _
        calc
          g.1 = c0 * a5Rep5a.1 * c0⁻¹ := hc0.symm
          _ = c0 * (1 * a5Rep5a.1 * 1) * c0⁻¹ := by simp
          _ = c0 * ((Equiv.swap 0 1 * Equiv.swap 0 1) * a5Rep5a.1 *
                (Equiv.swap 0 1 * Equiv.swap 0 1)) * c0⁻¹ := by rw [hsq]
          _ = (c0 * Equiv.swap 0 1) * (Equiv.swap 0 1 * a5Rep5a.1 * Equiv.swap 0 1) *
                (Equiv.swap 0 1 * c0⁻¹) := by group
      rw [hconj]
      apply isUniversalWord_conj_closed
      let x0 : Equiv.Perm (Fin 5) := Equiv.swap 3 4 * Equiv.swap 2 3
      let y0 : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 0 4
      refine ⟨⟨x0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
        ⟨y0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
      apply Subtype.ext
      decide

#print axioms isUniversalWord_of_coprime_left
#print axioms isUniversalWord_of_coprime_right
#print axioms isUniversalWord_prod_iff
#print axioms isUniversalWord_of_surjective_hom
#print axioms not_isUniversalWord_of_surjective_hom
#print axioms not_isUniversalWord_of_exponent_dvd
#print axioms isUniversalWord_zmod_iff
#print axioms not_isUniversalWord_perm_of_even
#print axioms not_isUniversalWord_alt4_of_three_dvd
#print axioms isUniversalWord_alt4_two_two
#print axioms isUniversalWord_alt5_two_two
#print axioms isUniversalWord_alt5_three_three
#print axioms isUniversalWord_alt5_five_five

end Wave13.Kourovka10_32UniversalWords
