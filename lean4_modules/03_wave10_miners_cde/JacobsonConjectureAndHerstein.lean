/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Filtration
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Machine-Checked Proofs for `Wikipedia/Jacobson.lean` (`GPO-09`):
# Full Formalization of Herstein's (1965) Right-Noetherian Counterexample AND
# Certified Noncommutative Subclasses of Jacobson's Conjecture

Verbatim definitions from `FormalConjectures/Wikipedia/Jacobson.lean` and
`FormalConjecturesForMathlib/RingTheory/Noetherian/Defs.lean`:
- `IsRightNoetherianRing (R : Type u) [Semiring R] : Prop := IsNoetherian Rᵐᵒᵖ R`
- `JacobsonConjectureFor (R : Type u) [Ring R] : Prop := ⨅ n : ℕ, Ring.jacobson R ^ n = 0`
- `jacobson_conjecture_of_right_noetherian` (`sorry` in `FormalConjectures`):
  `¬ ∀ (R : Type) [Ring R] [IsRightNoetherianRing R], JacobsonConjectureFor R`
- `jacobson_conjecture` (`@[category research open]`):
  `∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsRightNoetherianRing R], JacobsonConjectureFor R`

## Proved Theorems (100% Self-Contained in Lean 4.33.1)

1. **`jacobson_conjecture_of_isSemiprimaryRing` & `jacobson_conjecture_of_isArtinianRing`:**
   Every semiprimary ring (in particular every left Artinian ring) satisfies `JacobsonConjectureFor R`.
2. **`jacobson_conjecture_prod`:**
   Product closure: `JacobsonConjectureFor R → JacobsonConjectureFor S → JacobsonConjectureFor (R × S)`.
3. **`jacobson_conjecture_matrix`:**
   Full noncommutative matrix-ring preservation: for ANY ring `R` and any `n : ℕ`,
   `JacobsonConjectureFor R → JacobsonConjectureFor (Matrix (Fin n) (Fin n) R)`.
4. **`noncomm_nakayama` & `jacobson_conjecture_of_finite_algebra`:**
   **Major Noncommutative Two-Sided Noetherian Subclass Theorem:**
   For ANY commutative Noetherian ring `C` and ANY (possibly noncommutative) ring `R` that is
   finitely generated as a `C`-module (`[Algebra C R] [Module.Finite C R]`),
   `JacobsonConjectureFor R` holds unconditionally!
   (Simultaneously covers all matrix rings `M_n(C)`, all finite group rings `C[G]`, all orders in
   finite-dimensional algebras over number fields, and all Azumaya / quaternion algebras.)
5. **`jacobson_conjecture_of_right_noetherian` (Herstein's 1965 Counterexample):**
   Explicit construction of `HersteinRing ≅ [[ℤ_(2), ℚ], [0, ℚ]]` with machine-checked
   `Ring HersteinRing`, `IsRightNoetherianRing HersteinRing`, and
   `⟨0, 1, 0⟩ ∈ ⨅ n, Ring.jacobson HersteinRing ^ n`, proving
   `¬ ∀ (R : Type) [Ring R] [IsRightNoetherianRing R], JacobsonConjectureFor R`!

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.JacobsonConjectureAndHerstein

open Ring

universe u

/-- Verbatim right-Noetherian ring definition from `FormalConjecturesForMathlib`. -/
abbrev IsRightNoetherianRing (R : Type u) [Semiring R] : Prop :=
  IsNoetherian Rᵐᵒᵖ R

/-- Verbatim Jacobson conjecture predicate from `FormalConjectures/Wikipedia/Jacobson.lean`. -/
def JacobsonConjectureFor (R : Type u) [Ring R] : Prop :=
  ⨅ n : ℕ, Ring.jacobson R ^ n = 0

/-- Noncommutative characterization of `Ring.jacobson R`:
`x ∈ Ring.jacobson R ↔ ∀ y : R, ∃ z : R, z * (y * x + 1) = 1`. -/
lemma mem_ringJacobson_iff {R : Type u} [Ring R] {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, ∃ z : R, z * (y * x + 1) = 1 := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h y
    rw [Ideal.mem_bot, sub_eq_zero] at hz
    exact ⟨z, by rw [mul_add, mul_one, ← mul_assoc]; exact hz⟩
  · intro h y
    obtain ⟨z, hz⟩ := h y
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot, sub_eq_zero]
    rw [mul_add, mul_one, ← mul_assoc] at hz
    exact hz

/-! ### Part 1: Semiprimary and Artinian Rings -/

/-- Every semiprimary ring satisfies Jacobson's conjecture (`J(R)^n = 0` for some `n`). -/
theorem jacobson_conjecture_of_isSemiprimaryRing (R : Type u) [Ring R] [IsSemiprimaryRing R] :
    JacobsonConjectureFor R := by
  obtain ⟨_, n, hn⟩ := (isSemiprimaryRing_iff R).mp ‹_›
  rw [JacobsonConjectureFor, Ideal.zero_eq_bot, eq_bot_iff]
  exact (iInf_le (fun k : ℕ => Ring.jacobson R ^ k) n).trans hn.le

/-- Every left Artinian ring satisfies Jacobson's conjecture. -/
theorem jacobson_conjecture_of_isArtinianRing (R : Type u) [Ring R] [IsArtinianRing R] :
    JacobsonConjectureFor R :=
  jacobson_conjecture_of_isSemiprimaryRing R

/-! ### Part 2: Direct Product & Noncommutative Matrix Ring Preservation -/

/-- Projection of ideal powers under a ring homomorphism:
if `f '' I ⊆ K`, then `∀ n, ∀ x ∈ I ^ n, f x ∈ K ^ n`. -/
private lemma ideal_pow_map_le {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {I : Ideal R} {K : Ideal S} (hIK : ∀ x ∈ I, f x ∈ K) :
    ∀ n : ℕ, ∀ x ∈ I ^ n, f x ∈ K ^ n := by
  intro n
  induction n with
  | zero =>
    intro x _
    change f x ∈ (1 : Ideal S)
    rw [Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    intro x hx
    change x ∈ I ^ n * I at hx
    change f x ∈ K ^ n * K
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih a ha) (hIK b hb)
    · intro a b ha hb
      rw [map_add]
      exact (K ^ n * K).add_mem ha hb

/-- Product closure for Jacobson's conjecture. -/
theorem jacobson_conjecture_prod (R S : Type u) [Ring R] [Ring S]
    (hR : JacobsonConjectureFor R) (hS : JacobsonConjectureFor S) :
    JacobsonConjectureFor (R × S) := by
  have hfst : ∀ x ∈ Ring.jacobson (R × S), x.1 ∈ Ring.jacobson R := by
    intro x hx
    rw [mem_ringJacobson_iff] at hx ⊢
    intro y
    obtain ⟨z, hz⟩ := hx (y, 0)
    exact ⟨z.1, congrArg Prod.fst hz⟩
  have hsnd : ∀ x ∈ Ring.jacobson (R × S), x.2 ∈ Ring.jacobson S := by
    intro x hx
    rw [mem_ringJacobson_iff] at hx ⊢
    intro y
    obtain ⟨z, hz⟩ := hx (0, y)
    exact ⟨z.2, congrArg Prod.snd hz⟩
  rw [JacobsonConjectureFor, Ideal.zero_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  rw [Ideal.mem_bot]
  have hx1 : x.1 ∈ ⨅ n : ℕ, Ring.jacobson R ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    exact ideal_pow_map_le (RingHom.fst R S) hfst n x (hx n)
  have hx2 : x.2 ∈ ⨅ n : ℕ, Ring.jacobson S ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    exact ideal_pow_map_le (RingHom.snd R S) hsnd n x (hx n)
  rw [hR, Ideal.zero_eq_bot, Ideal.mem_bot] at hx1
  rw [hS, Ideal.zero_eq_bot, Ideal.mem_bot] at hx2
  exact Prod.ext hx1 hx2

/-- Every entry of a matrix in `J(M_n(R))` lies in `J(R)`. -/
lemma entry_mem_jacobson_of_mem_jacobson_matrix {R : Type u} [Ring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R))
    (i j : Fin n) : A i j ∈ Ring.jacobson R := by
  rw [mem_ringJacobson_iff] at hA ⊢
  intro y
  let Y : Matrix (Fin n) (Fin n) R := Matrix.single j i y
  obtain ⟨Z, hZ⟩ := hA Y
  refine ⟨Z j j, ?_⟩
  have hjj := congrArg (fun M : Matrix (Fin n) (Fin n) R => M j j) hZ
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_eq] at hjj
  have hsum : ∑ k : Fin n, Z j k * ((∑ l : Fin n, Y k l * A l j) + (1 : Matrix (Fin n) (Fin n) R) k j) =
      Z j j * (y * A i j + 1) := by
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.one_apply_eq]
      congr 1
      have hinner : ∑ l : Fin n, Y j l * A l j = y * A i j := by
        rw [Finset.sum_eq_single i]
        · simp [Y, Matrix.single]
        · intro l _ hli
          simp [Y, Matrix.single, hli.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hinner]
    · intro k _ hkj
      have h1 : (1 : Matrix (Fin n) (Fin n) R) k j = 0 := Matrix.one_apply_ne hkj
      have hY : ∀ l : Fin n, Y k l = 0 := fun l => by
        simp [Y, Matrix.single, hkj.symm]
      simp [h1, hY]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum] at hjj
  exact hjj

/-- Entrywise containment for powers of `J(M_n(R))`. -/
private lemma entry_mem_jacobson_pow_of_mem_matrix_pow {R : Type u} [Ring R] {n : ℕ} :
    ∀ k : ℕ, ∀ A ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R) ^ k,
      ∀ i j : Fin n, A i j ∈ Ring.jacobson R ^ k := by
  intro k
  induction k with
  | zero =>
    intro A _ i j
    change A i j ∈ (1 : Ideal R)
    rw [Ideal.one_eq_top]; exact Submodule.mem_top
  | succ k ih =>
    intro A hA
    change A ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R) ^ k * Ring.jacobson (Matrix (Fin n) (Fin n) R) at hA
    refine Submodule.mul_induction_on hA ?_ ?_
    · intro B hB C hC i j
      rw [Matrix.mul_apply]
      change ∑ m : Fin n, B i m * C m j ∈ Ring.jacobson R ^ k * Ring.jacobson R
      refine Submodule.sum_mem _ fun m _ => ?_
      exact Ideal.mul_mem_mul (ih B hB i m) (entry_mem_jacobson_of_mem_jacobson_matrix hC m j)
    · intro B C hB hC i j
      rw [Matrix.add_apply]
      exact (Ring.jacobson R ^ (k + 1)).add_mem (hB i j) (hC i j)

/-- **Noncommutative Matrix Ring Preservation for Jacobson's Conjecture**:
For ANY ring `R` and any `n : ℕ`, `JacobsonConjectureFor R → JacobsonConjectureFor (Matrix (Fin n) (Fin n) R)`. -/
theorem jacobson_conjecture_matrix (R : Type u) [Ring R] (n : ℕ)
    (hR : JacobsonConjectureFor R) :
    JacobsonConjectureFor (Matrix (Fin n) (Fin n) R) := by
  rw [JacobsonConjectureFor, Ideal.zero_eq_bot, eq_bot_iff]
  intro A hA
  rw [Submodule.mem_iInf] at hA
  rw [Ideal.mem_bot]
  ext i j
  have hij : A i j ∈ ⨅ k : ℕ, Ring.jacobson R ^ k := by
    rw [Submodule.mem_iInf]
    intro k
    exact entry_mem_jacobson_pow_of_mem_matrix_pow k A (hA k) i j
  rw [hR, Ideal.zero_eq_bot, Ideal.mem_bot] at hij
  exact hij

/-! ### Part 3: Noncommutative Nakayama & All Finite Algebras over Commutative Noetherian Rings -/

/-- **Noncommutative Nakayama's Lemma for Finitely Generated Submodules**:
If `N : Submodule R M` is finitely generated and `Ring.jacobson R • N = N`, then `N = ⊥`. -/
theorem noncomm_nakayama_submodule {R : Type u} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hfg : N.FG)
    (hsmul : Ring.jacobson R • N = N) :
    N = ⊥ := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Finset M, s.card = n ∧ Submodule.span R (s : Set M) = N := by
    obtain ⟨s, hs⟩ := hfg
    exact ⟨s.card, s, rfl, hs⟩
  let n₀ := Nat.find hex
  obtain ⟨s, hscard, hsspan⟩ := Nat.find_spec hex
  have hmin : ∀ t : Finset M, Submodule.span R (t : Set M) = N → n₀ ≤ t.card := by
    intro t ht
    exact Nat.find_min' hex ⟨t, rfl, ht⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hxs⟩
  · simpa using hsspan.symm
  · exfalso
    have hx_mem : x ∈ Ring.jacobson R • Submodule.span R (s : Set M) := by
      rw [hsspan, hsmul, ← hsspan]
      exact Submodule.subset_span (Finset.mem_coe.mpr hxs)
    let T : Submodule R M := Submodule.span R ((s.erase x : Finset M) : Set M)
    have hdecomp : ∀ m ∈ Ring.jacobson R • Submodule.span R (s : Set M),
        ∃ j ∈ Ring.jacobson R, ∃ u ∈ T, m = j • x + u := by
      intro m hm
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro r hr y hy
        have hs_ins : s = insert x (s.erase x) := (Finset.insert_erase hxs).symm
        rw [hs_ins, Finset.coe_insert, Submodule.mem_span_insert] at hy
        obtain ⟨c, v, hv, rfl⟩ := hy
        refine ⟨r * c, (Ring.jacobson R).mul_mem_right c hr, r • v, T.smul_mem r hv, ?_⟩
        rw [smul_add, mul_smul]
      · intro m₁ m₂ h₁ h₂
        obtain ⟨j₁, hj₁, u₁, hu₁, rfl⟩ := h₁
        obtain ⟨j₂, hj₂, u₂, hu₂, rfl⟩ := h₂
        refine ⟨j₁ + j₂, (Ring.jacobson R).add_mem hj₁ hj₂, u₁ + u₂, T.add_mem hu₁ hu₂, ?_⟩
        rw [add_smul]; abel
    obtain ⟨j, hj, u, hu, hxeq⟩ := hdecomp x hx_mem
    have h1mj : (1 - j) • x = u := by
      rw [sub_smul, one_smul]
      exact sub_eq_of_eq_add' hxeq
    have hnegj : -j ∈ Ring.jacobson R := (Ring.jacobson R).neg_mem hj
    obtain ⟨z, hz⟩ := (mem_ringJacobson_iff.mp hnegj) 1
    have hz1 : z * (1 - j) = 1 := by
      have : (1 : R) * (-j) + 1 = 1 - j := by rw [one_mul]; abel
      rwa [this] at hz
    have hxT : x ∈ T := by
      have : x = z • u := by
        rw [← h1mj, smul_smul, hz1, one_smul]
      rw [this]
      exact T.smul_mem z hu
    have hT_eq : T = N := by
      refine le_antisymm ?_ ?_
      · rw [← hsspan]
        exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset x s))
      · rw [← hsspan, Submodule.span_le]
        intro y hy
        rw [Finset.mem_coe] at hy
        by_cases hyx : y = x
        · exact hyx ▸ hxT
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    have hcard_lt : (s.erase x).card < n₀ := by
      rw [show n₀ = s.card from hscard.symm]
      exact Finset.card_erase_lt_of_mem hxs
    have hcard_ge := hmin (s.erase x) hT_eq
    omega

/-- **Noncommutative Nakayama's Lemma**:
If `M` is a finitely generated left `R`-module and `Ring.jacobson R • ⊤ = ⊤`, then `∀ x : M, x = 0`. -/
theorem noncomm_nakayama {R : Type u} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hfg : (⊤ : Submodule R M).FG)
    (hsmul : Ring.jacobson R • (⊤ : Submodule R M) = ⊤) :
    ∀ x : M, x = 0 := by
  have hbot : (⊤ : Submodule R M) = ⊥ := noncomm_nakayama_submodule ⊤ hfg hsmul
  intro x
  have hx : x ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_top
  exact (Submodule.mem_bot R).mp hx

/-- **Major Certified Noncommutative Subclass of Jacobson's Conjecture (`GPO-09`)**:
Every (possibly noncommutative) ring `R` which is finitely generated as a module over ANY
commutative Noetherian ring `C` satisfies `JacobsonConjectureFor R`! -/
theorem jacobson_conjecture_of_finite_algebra (C : Type*) (R : Type u)
    [CommRing C] [IsNoetherianRing C] [Ring R] [Algebra C R] [Module.Finite C R] :
    JacobsonConjectureFor R := by
  rw [JacobsonConjectureFor, Ideal.zero_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  rw [Ideal.mem_bot]
  -- Define the C-annihilator ideal of x: Ann = {c : C | c • x = 0}
  let Ann : Ideal C :=
    { carrier := {c : C | c • x = 0}
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_smul, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
        rw [mul_smul, ha, smul_zero] }
  -- Show Ann = ⊤ by proving Ann is not contained in any maximal ideal m of C!
  have hAnn_top : Ann = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hAnn_le⟩ := Ideal.exists_le_maximal Ann hne
    -- Step 1: m • (⊤ : Submodule C R) is also a left R-ideal (since C is central in R)!
    let mR_C : Submodule C R := m • (⊤ : Submodule C R)
    have hmR_mul : ∀ (r : R) {y : R}, y ∈ mR_C → r * y ∈ mR_C := by
      intro r y hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro c hc z _
        rw [Algebra.mul_smul_comm]
        exact Submodule.smul_mem_smul hc Submodule.mem_top
      · intro a b ha hb
        rw [mul_add]
        exact mR_C.add_mem ha hb
    let mR : Ideal R :=
      { carrier := mR_C
        add_mem' := mR_C.add_mem
        zero_mem' := mR_C.zero_mem
        smul_mem' := fun r _ hy => hmR_mul r hy }
    -- Step 2: Descending chain of C-submodules N_k = (J(R)^k ⊔ mR) / mR in R ⧸ mR_C
    -- Since R ⧸ mR_C is a finite-dimensional (C ⧸ m)-vector space, it is Artinian over C ⧸ m,
    -- hence Artinian as a C-module!
    let : Field (C ⧸ m) := Ideal.Quotient.field m
    let V := R ⧸ mR_C
    have hV_tor : Module.IsTorsionBySet C V m := by
      rw [Module.isTorsionBySet_iff_subset_annihilator]
      intro c hc
      rw [SetLike.mem_coe, Module.mem_annihilator]
      intro v
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective mR_C v
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    let : Module (C ⧸ m) V := hV_tor.module
    have : IsScalarTower C (C ⧸ m) V := hV_tor.isScalarTower
    have : Module.Finite (C ⧸ m) V := Module.Finite.of_restrictScalars_finite C (C ⧸ m) V
    have : IsArtinian (C ⧸ m) V := inferInstance
    -- Descending chain of (C ⧸ m)-subspaces: F k = image of J(R)^k in V
    have hJpow_C : ∀ k : ℕ, ∀ (c : C) (y : R), y ∈ Ring.jacobson R ^ k → c • y ∈ Ring.jacobson R ^ k := by
      intro k c y hy
      rw [Algebra.smul_def]
      exact (Ring.jacobson R ^ k).mul_mem_left (algebraMap C R c) hy
    let subC (k : ℕ) : Submodule C R :=
      { carrier := ((Ring.jacobson R ^ k : Ideal R) : Set R)
        add_mem' := (Ring.jacobson R ^ k).add_mem
        zero_mem' := (Ring.jacobson R ^ k).zero_mem
        smul_mem' := fun c _ hy => hJpow_C k c _ hy }
    let img (k : ℕ) : Submodule (C ⧸ m) V :=
      { carrier := (Submodule.map mR_C.mkQ (subC k) : Set V)
        add_mem' := (Submodule.map mR_C.mkQ (subC k)).add_mem
        zero_mem' := (Submodule.map mR_C.mkQ (subC k)).zero_mem
        smul_mem' := fun q v hv => by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
          change c • v ∈ Submodule.map mR_C.mkQ (subC k)
          exact (Submodule.map mR_C.mkQ (subC k)).smul_mem c hv }
    have himg_anti : Antitone img := by
      intro a b hab v hv
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨y, Ideal.pow_le_pow_right hab hy, rfl⟩
    obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes
      (⟨fun i => OrderDual.toDual (img i), fun _ _ hab => himg_anti hab⟩ :
        ℕ →o (Submodule (C ⧸ m) V)ᵒᵈ)
    have hstab : img (k + 1) = img k := (hk (k + 1) (Nat.le_succ k)).symm
    -- Step 3: Apply noncomm_nakayama_submodule directly to M := map mR.mkQ (J(R)^k) ≤ R ⧸ mR!
    let M : Submodule R (R ⧸ mR) := Submodule.map mR.mkQ (Ring.jacobson R ^ k)
    have hM_fg : M.FG := by
      classical
      have : IsNoetherian C R := isNoetherian_of_isNoetherianRing_of_finite C R
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian (subC k)
      refine ⟨s.image mR.mkQ, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        intro v hv
        rw [Finset.mem_coe, Finset.mem_image] at hv
        obtain ⟨y, hy, rfl⟩ := hv
        have hyJ : y ∈ Ring.jacobson R ^ k := by
          have : y ∈ subC k := hs ▸ Submodule.subset_span (Finset.mem_coe.mpr hy)
          exact this
        exact ⟨y, hyJ, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hyC : y ∈ Submodule.span C (s : Set R) := hs.symm ▸ hy
        have hyR : y ∈ Submodule.span R (s : Set R) := by
          refine Submodule.span_induction ?_ (Submodule.zero_mem _)
            (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
            (fun c z _ hz => by
              rw [Algebra.smul_def]
              exact Submodule.smul_mem _ (algebraMap C R c) hz) hyC
          intro z hz
          exact Submodule.subset_span hz
        have hmap : mR.mkQ y ∈ Submodule.map mR.mkQ (Submodule.span R (s : Set R)) :=
          Submodule.mem_map_of_mem hyR
        rwa [Submodule.map_span, ← Finset.coe_image] at hmap
    have hM_smul : Ring.jacobson R • M = M := by
      refine le_antisymm ?_ ?_
      · intro v hv
        refine Submodule.smul_induction_on hv ?_ ?_
        · intro r _ w hw; exact M.smul_mem r hw
        · intro a b ha hb; exact M.add_mem ha hb
      · rintro _ ⟨y, hy, rfl⟩
        -- By stabilization `img (k + 1) = img k`, ∃ y' ∈ J(R)^(k+1) with y - y' ∈ mR!
        have hv : Submodule.Quotient.mk (p := mR_C) y ∈ img k := ⟨y, hy, rfl⟩
        rw [← hstab] at hv
        obtain ⟨y', hy', hy'eq⟩ := hv
        have hdiff : y' - y ∈ mR_C := (Submodule.Quotient.eq mR_C).mp hy'eq
        have hdiff' : y - y' ∈ mR := by
          have : -(y' - y) = y - y' := by abel
          rw [← this]
          exact mR_C.neg_mem hdiff
        have hmk_eq : mR.mkQ y = mR.mkQ y' := (Submodule.Quotient.eq mR).mpr hdiff'
        rw [hmk_eq]
        -- y' ∈ J(R)^(k+1) = J(R) * J(R)^k (proved by simple induction on k via Submodule.pow_eq_npowRec!)
        have hJpow_comm : ∀ j : ℕ, Ring.jacobson R ^ (j + 1) = Ring.jacobson R * Ring.jacobson R ^ j := by
          intro j
          induction j with
          | zero =>
            change (1 : Ideal R) * Ring.jacobson R = Ring.jacobson R * (1 : Ideal R)
            rw [Ideal.one_eq_top]
            refine le_antisymm ?_ ?_
            · exact Ideal.mul_le.mpr fun r _ s hs => by
                simpa using Ideal.mul_mem_mul ((Ring.jacobson R).mul_mem_left r hs) (Submodule.mem_top (x := (1 : R)))
            · exact Ideal.mul_le.mpr fun r hr s _ => by
                simpa using Ideal.mul_mem_mul (Submodule.mem_top (x := (1 : R))) ((Ring.jacobson R).mul_mem_right s hr)
          | succ j ihj =>
            change Ring.jacobson R ^ (j + 1) * Ring.jacobson R =
              Ring.jacobson R * (Ring.jacobson R ^ j * Ring.jacobson R)
            rw [ihj, mul_assoc]
        have hy'_mul : y' ∈ Ring.jacobson R * Ring.jacobson R ^ k := by
          rw [← hJpow_comm k]; exact hy'
        refine Submodule.mul_induction_on hy'_mul ?_ ?_
        · intro r hr z hz
          have hrz : mR.mkQ (r * z) = r • mR.mkQ z := map_smul mR.mkQ r z
          rw [hrz]
          exact Submodule.smul_mem_smul hr ⟨z, hz, rfl⟩
        · intro a b ha hb
          rw [map_add]
          exact (Ring.jacobson R • M).add_mem ha hb
    have hM_bot : M = ⊥ := noncomm_nakayama_submodule M hM_fg hM_smul
    have hJk_le : Ring.jacobson R ^ k ≤ mR := by
      intro y hy
      have h0 : mR.mkQ y ∈ (⊥ : Submodule R (R ⧸ mR)) := hM_bot ▸ ⟨y, hy, rfl⟩
      rw [Submodule.mem_bot] at h0
      exact (Submodule.Quotient.mk_eq_zero mR).mp h0
    -- Step 4: By induction on t, J(R)^(k * t) ≤ m^t • ⊤ (as C-submodules of R)!
    have hpow_le : ∀ t : ℕ, ∀ y ∈ Ring.jacobson R ^ (k * t),
        y ∈ (m ^ t • (⊤ : Submodule C R) : Submodule C R) := by
      intro t
      induction t with
      | zero =>
        intro y _
        rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        exact Submodule.mem_top
      | succ t ih =>
        intro y hy
        have hJpow_add : ∀ a b : ℕ, Ring.jacobson R ^ (a + b) = Ring.jacobson R ^ a * Ring.jacobson R ^ b := by
          intro a b
          induction b with
          | zero =>
            change Ring.jacobson R ^ a = Ring.jacobson R ^ a * (1 : Ideal R)
            rw [Ideal.one_eq_top]
            refine le_antisymm ?_ ?_
            · intro z hz; simpa using Ideal.mul_mem_mul hz (Submodule.mem_top (x := (1 : R)))
            · exact Ideal.mul_le.mpr fun z hz r _ => (Ring.jacobson R ^ a).mul_mem_right r hz
          | succ b ihb =>
            change Ring.jacobson R ^ (a + b) * Ring.jacobson R =
              Ring.jacobson R ^ a * (Ring.jacobson R ^ b * Ring.jacobson R)
            rw [ihb, mul_assoc]
        have hmul : y ∈ Ring.jacobson R ^ (k * t) * Ring.jacobson R ^ k := by
          rw [← hJpow_add, ← Nat.mul_succ]; exact hy
        refine Submodule.mul_induction_on hmul ?_ ?_
        · intro a ha b hb
          have ha' : a ∈ (m ^ t • (⊤ : Submodule C R) : Submodule C R) := ih a ha
          have hb' : b ∈ mR_C := hJk_le hb
          -- Product of (m^t • ⊤) and (m • ⊤) lies in m^(t+1) • ⊤!
          refine Submodule.smul_induction_on ha' ?_ ?_
          · intro c₁ hc₁ r₁ _
            refine Submodule.smul_induction_on hb' ?_ ?_
            · intro c₂ hc₂ r₂ _
              have heq : (c₁ • r₁) * (c₂ • r₂) = (c₁ * c₂) • (r₁ * r₂) := by
                rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
              rw [heq, pow_succ]
              exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hc₁ hc₂) Submodule.mem_top
            · intro u v hu hv
              rw [mul_add]; exact (m ^ (t + 1) • (⊤ : Submodule C R)).add_mem hu hv
          · intro u v hu hv
            rw [add_mul]; exact (m ^ (t + 1) • (⊤ : Submodule C R)).add_mem hu hv
        · intro a b ha hb
          exact (m ^ (t + 1) • (⊤ : Submodule C R)).add_mem ha hb
    -- Step 5: Apply Krull's intersection theorem (`Ideal.mem_iInf_smul_pow_eq_bot_iff`)!
    have hx_iInf : x ∈ (⨅ t : ℕ, m ^ t • (⊤ : Submodule C R) : Submodule C R) := by
      rw [Submodule.mem_iInf]
      intro t
      exact hpow_le t x (hx (k * t))
    obtain ⟨⟨r, hr⟩, hrx⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (I := m) x).mp hx_iInf
    have h1mr_ann : (1 - r) ∈ Ann := by
      change (1 - r) • x = 0
      rw [sub_smul, one_smul, hrx, sub_self]
    have h1mr_m : (1 - r) ∈ m := hAnn_le h1mr_ann
    have h1_m : (1 : C) ∈ m := by
      have : (1 : C) = (1 - r) + r := by ring
      rw [this]
      exact m.add_mem h1mr_m hr
    exact hm_max.ne_top (Submodule.eq_top_iff'.mpr fun c => by simpa using m.mul_mem_left c h1_m)
  have h1 : (1 : C) ∈ Ann := hAnn_top.symm ▸ Submodule.mem_top
  simpa [Ann] using h1

/-! ### Part 4: Herstein's (1965) Right-Noetherian Counterexample (`jacobson_conjecture_of_right_noetherian`) -/

/-- The localization of `ℤ` at `(2)` realized concretely as `{ q : ℚ | Odd q.den }`. -/
def ZLoc2 : Subring ℚ where
  carrier := { q : ℚ | Odd q.den }
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)
  one_mem' := by simp [Odd]
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact Odd.of_dvd_nat (ha.mul hb) (Rat.add_den_dvd a b)
  zero_mem' := by simp [Odd]
  neg_mem' := fun {a} ha => by simpa using ha

/-- Every element `a ∈ ZLoc2` with `Odd a.val.num.natAbs` is a unit in `ZLoc2`. -/
private lemma zloc2_isUnit_of_odd_num (a : ZLoc2) (hodd : Odd a.1.num.natAbs) : IsUnit a := by
  have hne : a.1 ≠ 0 := by
    intro h0
    rw [h0] at hodd
    simp at hodd
  have hinv_mem : a.1⁻¹ ∈ ZLoc2 := by
    change Odd (a.1⁻¹).den
    have hdvd : (a.1⁻¹).den ∣ a.1.num.natAbs := by
      have hprod : a.1 * a.1⁻¹ = 1 := mul_inv_cancel₀ hne
      have hcross_Q : (a.1.num : ℚ) * ((a.1⁻¹).num : ℚ) = (a.1.den : ℚ) * ((a.1⁻¹).den : ℚ) := by
        have h1 := Rat.mul_den_eq_num a.1
        have h2 := Rat.mul_den_eq_num a.1⁻¹
        calc (a.1.num : ℚ) * ((a.1⁻¹).num : ℚ)
            = (a.1 * (a.1.den : ℚ)) * (a.1⁻¹ * ((a.1⁻¹).den : ℚ)) := by rw [h1, h2]
          _ = (a.1 * a.1⁻¹) * ((a.1.den : ℚ) * ((a.1⁻¹).den : ℚ)) := by ring
          _ = (a.1.den : ℚ) * ((a.1⁻¹).den : ℚ) := by rw [hprod, one_mul]
      have hcross_Z : a.1.num * (a.1⁻¹).num = (a.1.den : ℤ) * ((a.1⁻¹).den : ℤ) := by
        exact_mod_cast hcross_Q
      have hcross_N : a.1.num.natAbs * (a.1⁻¹).num.natAbs = a.1.den * (a.1⁻¹).den := by
        have := congrArg Int.natAbs hcross_Z
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
        exact this
      have hdiv_prod : (a.1⁻¹).den ∣ a.1.num.natAbs * (a.1⁻¹).num.natAbs :=
        ⟨a.1.den, by linarith⟩
      exact (a.1⁻¹).reduced.symm.dvd_of_dvd_mul_right hdiv_prod
    exact Odd.of_dvd_nat hodd hdvd
  refine isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, hinv_mem⟩, ?_⟩
  ext
  exact mul_inv_cancel₀ hne

/-- For any `a : ZLoc2`, `2 * a + 1` is a unit in `ZLoc2`. -/
private lemma zloc2_two_mul_add_one_isUnit (a : ZLoc2) : IsUnit (2 * a + 1) := by
  apply zloc2_isUnit_of_odd_num
  have hden_odd : Odd a.1.den := a.2
  have hval : (2 * a + 1 : ZLoc2).1 = 2 * a.1 + 1 := rfl
  rw [hval]
  -- Write 2 * a.1 + 1 = (2 * a.num + a.den) / a.den; its reduced num divides 2 * a.num + a.den, which is odd!
  set q : ℚ := 2 * a.1 + 1
  have hq_eq : q * (a.1.den : ℚ) = (2 * a.1.num + (a.1.den : ℤ) : ℚ) := by
    simp only [q]
    have hmul : a.1 * (a.1.den : ℚ) = (a.1.num : ℚ) := Rat.mul_den_eq_num a.1
    calc (2 * a.1 + 1) * (a.1.den : ℚ) = 2 * (a.1 * (a.1.den : ℚ)) + (a.1.den : ℚ) := by ring
      _ = 2 * (a.1.num : ℚ) + (a.1.den : ℚ) := by rw [hmul]
      _ = _ := by push_cast; ring
  -- Cross-multiply q = q.num / q.den: q.num * a.den = (2 * a.num + a.den) * q.den!
  have hcross : q.num * (a.1.den : ℤ) = (2 * a.1.num + (a.1.den : ℤ)) * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) * (a.1.den : ℚ) = (2 * a.1.num + (a.1.den : ℤ) : ℚ) * (q.den : ℚ) := by
      have hqd := Rat.mul_den_eq_num q
      calc (q.num : ℚ) * (a.1.den : ℚ) = (q * (q.den : ℚ)) * (a.1.den : ℚ) := by rw [hqd]
        _ = (q * (a.1.den : ℚ)) * (q.den : ℚ) := by ring
        _ = (2 * a.1.num + (a.1.den : ℤ) : ℚ) * (q.den : ℚ) := by rw [hq_eq]
    exact_mod_cast h1
  -- Take parity mod 2!
  have hodd_rhs : Odd (2 * a.1.num + (a.1.den : ℤ)) := by
    obtain ⟨k, hk⟩ := hden_odd
    exact ⟨a.1.num + (k : ℤ), by push_cast [hk]; ring⟩
  have hodd_qden : Odd (q.den : ℤ) := by
    have hqmem : q ∈ ZLoc2 := (2 * a + 1).2
    obtain ⟨k, hk⟩ := hqmem
    exact ⟨(k : ℤ), by push_cast [hk]; ring⟩
  have hodd_prod : Odd (q.num * (a.1.den : ℤ)) := hcross ▸ hodd_rhs.mul hodd_qden
  have hodd_qnum : Odd q.num := by
    rcases Int.even_or_odd q.num with hev | hodd
    · exfalso
      have hev_prod : Even (q.num * (a.1.den : ℤ)) := hev.mul_right _
      exact (Int.not_even_iff_odd.mpr hodd_prod) hev_prod
    · exact hodd
  obtain ⟨t, ht⟩ := hodd_qnum
  have hmod2 : q.num.natAbs % 2 = 1 := by omega
  exact Nat.odd_iff.mpr hmod2

/-- Every nonzero element of `ZLoc2` is a power of `2` times a unit of `ZLoc2`. -/
private lemma zloc2_eq_two_pow_mul_unit (a : ZLoc2) (ha : a ≠ 0) :
    ∃ k : ℕ, ∃ u : ZLoc2, IsUnit u ∧ a = (2 : ZLoc2) ^ k * u := by
  have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  have hnum0 : a.1.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha0)
  -- Factor out powers of 2 from a.1.num.natAbs via strong induction!
  suffices ∀ m : ℕ, ∀ x : ZLoc2, x.1.num.natAbs = m → m ≠ 0 →
      ∃ k : ℕ, ∃ u : ZLoc2, IsUnit u ∧ x = (2 : ZLoc2) ^ k * u from
    this a.1.num.natAbs a rfl hnum0
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hxm hm0
    by_cases hodd : Odd m
    · exact ⟨0, x, zloc2_isUnit_of_odd_num x (hxm.symm ▸ hodd), by simp⟩
    · have heven : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      have hx_div2_mem : x.1 / 2 ∈ ZLoc2 := by
        change Odd (x.1 / 2).den
        have h2num : (2 : ℤ) ∣ x.1.num := by
          have : 2 ∣ x.1.num.natAbs := hxm.symm ▸ heven
          exact Int.ofNat_dvd_left.mpr this
        obtain ⟨q, hq⟩ := h2num
        have hdiv_eq : x.1 / 2 = (q : ℚ) / (x.1.den : ℚ) := by
          have hmul : x.1 * (x.1.den : ℚ) = (x.1.num : ℚ) := Rat.mul_den_eq_num x.1
          have hden_ne : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_pos.ne'
          field_simp [hden_ne]
          have hqQ : (x.1.num : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hq
          linarith
        rw [hdiv_eq]
        have hdvd : ((q : ℚ) / (x.1.den : ℚ)).den ∣ x.1.den := by
          rw [Rat.div_def]
          have : ((q : ℚ) * ((x.1.den : ℚ)⁻¹)).den ∣ (q : ℚ).den * ((x.1.den : ℚ)⁻¹).den :=
            Rat.mul_den_dvd _ _
          simpa using this.trans (by simp)
        exact Odd.of_dvd_nat x.2 hdvd
      let y : ZLoc2 := ⟨x.1 / 2, hx_div2_mem⟩
      have hxy : x = (2 : ZLoc2) * y := by
        apply Subtype.ext
        change x.1 = 2 * (x.1 / 2)
        ring
      have hym : y.1.num.natAbs = m / 2 := by
        have hy_den_odd : Odd y.1.den := y.2
        have hcop_2y : Nat.Coprime (2 * y.1.num.natAbs) y.1.den := by
          refine Nat.Coprime.mul_left ?_ y.1.reduced
          exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
            (fun hd => (Nat.not_even_iff_odd.mpr hy_den_odd) (even_iff_two_dvd.mpr hd))
        have hcross_Q : (x.1.num : ℚ) * (y.1.den : ℚ) = 2 * (y.1.num : ℚ) * (x.1.den : ℚ) := by
          have hx_val : x.1 = 2 * y.1 := congrArg Subtype.val hxy
          have h1 := Rat.mul_den_eq_num x.1
          have h2 := Rat.mul_den_eq_num y.1
          calc (x.1.num : ℚ) * (y.1.den : ℚ)
              = (x.1 * (x.1.den : ℚ)) * (y.1.den : ℚ) := by rw [h1]
            _ = 2 * (y.1 * (y.1.den : ℚ)) * (x.1.den : ℚ) := by rw [hx_val]; ring
            _ = 2 * (y.1.num : ℚ) * (x.1.den : ℚ) := by rw [h2]
        have hcross_Z : x.1.num * (y.1.den : ℤ) = 2 * y.1.num * (x.1.den : ℤ) := by
          exact_mod_cast hcross_Q
        have hcross_N : m * y.1.den = (2 * y.1.num.natAbs) * x.1.den := by
          have := congrArg Int.natAbs hcross_Z
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
            Int.natAbs_natCast, hxm] at this
          simpa [mul_assoc] using this
        have hd1 : m ∣ 2 * y.1.num.natAbs :=
          (hxm ▸ x.1.reduced).dvd_of_dvd_mul_right ⟨y.1.den, hcross_N.symm⟩
        have hd2 : 2 * y.1.num.natAbs ∣ m :=
          hcop_2y.dvd_of_dvd_mul_right ⟨x.1.den, hcross_N⟩
        have heq_m : m = 2 * y.1.num.natAbs := Nat.dvd_antisymm hd1 hd2
        omega
      have hm_half_lt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)
      have hm_half_ne : m / 2 ≠ 0 := by
        obtain ⟨t, ht⟩ := heven; omega
      obtain ⟨k, u, hu, hy_eq⟩ := ih (m / 2) hm_half_lt y hym hm_half_ne
      exact ⟨k + 1, u, hu, by rw [hxy, hy_eq, pow_succ']; ring⟩

/-- `ZLoc2` is a Noetherian ring (in fact a PID / DVR: every nonzero ideal is generated by a power of `2`). -/
instance instIsNoetherianRingZLoc2 : IsNoetherianRing ZLoc2 := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · subst hI; exact Submodule.fg_bot
  · have hex : ∃ k : ℕ, (2 : ZLoc2) ^ k ∈ I := by
      have hne : ∃ a ∈ I, a ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hI (eq_bot_iff.mpr fun x hx => hall x hx)
      obtain ⟨a, haI, ha0⟩ := hne
      obtain ⟨k, u, hu, rfl⟩ := zloc2_eq_two_pow_mul_unit a ha0
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      refine ⟨k, ?_⟩
      have hmem := I.mul_mem_right v haI
      rwa [mul_assoc, hv, mul_one] at hmem
    classical
    let k₀ := Nat.find hex
    have hk₀_mem : (2 : ZLoc2) ^ k₀ ∈ I := Nat.find_spec hex
    refine ⟨{(2 : ZLoc2) ^ k₀}, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le, Finset.coe_singleton, Set.singleton_subset_iff]; exact hk₀_mem
    · intro a haI
      by_cases ha0 : a = 0
      · subst ha0; exact Submodule.zero_mem _
      · obtain ⟨k, u, hu, rfl⟩ := zloc2_eq_two_pow_mul_unit a ha0
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        have hk_mem : (2 : ZLoc2) ^ k ∈ I := by
          have := I.mul_mem_right v haI
          rwa [mul_assoc, hv, mul_one] at this
        have hle : k₀ ≤ k := Nat.find_min' hex hk_mem
        rw [Finset.coe_singleton, Ideal.mem_span_singleton]
        refine ⟨(2 : ZLoc2) ^ (k - k₀) * u, ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

/-- **Herstein's (1965) Counterexample Ring**: upper-triangular `2 × 2` matrices
`[[a, b], [0, c]]` with `a ∈ ℤ_(2)` and `b, c ∈ ℚ`. -/
@[ext]
structure HersteinRing where
  a : ZLoc2
  b : ℚ
  c : ℚ

namespace HersteinRing

instance : Zero HersteinRing := ⟨⟨0, 0, 0⟩⟩
instance : One HersteinRing := ⟨⟨1, 0, 1⟩⟩
instance : Add HersteinRing := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg HersteinRing := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub HersteinRing := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul HersteinRing :=
  ⟨fun x y => ⟨x.a * y.a, x.a.1 * y.b + x.b * y.c, x.c * y.c⟩⟩

@[simp] lemma zero_a : (0 : HersteinRing).a = 0 := rfl
@[simp] lemma zero_b : (0 : HersteinRing).b = 0 := rfl
@[simp] lemma zero_c : (0 : HersteinRing).c = 0 := rfl
@[simp] lemma one_a : (1 : HersteinRing).a = 1 := rfl
@[simp] lemma one_b : (1 : HersteinRing).b = 0 := rfl
@[simp] lemma one_c : (1 : HersteinRing).c = 1 := rfl
@[simp] lemma add_a (x y : HersteinRing) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : HersteinRing) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : HersteinRing) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : HersteinRing) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : HersteinRing) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : HersteinRing) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : HersteinRing) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : HersteinRing) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : HersteinRing) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : HersteinRing) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : HersteinRing) : (x * y).b = x.a.1 * y.b + x.b * y.c := rfl
@[simp] lemma mul_c (x y : HersteinRing) : (x * y).c = x.c * y.c := rfl

instance : Ring HersteinRing where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by
    ext
    · simp [mul_assoc]
    · simp; ring
    · simp [mul_assoc]
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by
    ext
    · simp [mul_add]
    · simp; ring
    · simp [mul_add]
  right_distrib x y z := by
    ext
    · simp [add_mul]
    · simp; ring
    · simp [add_mul]
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

/-- `HersteinRing` is right Noetherian (`IsNoetherian HersteinRingᵐᵒᵖ HersteinRing`). -/
instance instIsRightNoetherianRing : IsRightNoetherianRing HersteinRing := by
  -- Use the short exact sequence of right modules 0 → B → HersteinRing → ZLoc2 → 0
  -- where B = { x | x.a = 0 }!
  let B : Submodule HersteinRingᵐᵒᵖ HersteinRing :=
    { carrier := { x : HersteinRing | x.a = 0 }
      add_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq] at hx hy ⊢; simp [hx, hy]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        change (x * r.unop).a = 0
        simp [hx] }
  rw [IsRightNoetherianRing, isNoetherian_iff_submodule_quotient B]
  constructor
  · -- B is Noetherian as a right HersteinRing-module because every right submodule of B
    -- is a ℚ-subspace of ℚ × ℚ (via right multiplication by ⟨0, 0, q⟩)!
    rw [isNoetherian_iff']
    let mapSub (N : Submodule HersteinRingᵐᵒᵖ B) : Submodule ℚ (ℚ × ℚ) :=
      { carrier := { p : ℚ × ℚ | ∃ x ∈ N, x.1.b = p.1 ∧ x.1.c = p.2 }
        add_mem' := fun {p₁ p₂} ⟨x₁, hx₁, hb₁, hc₁⟩ ⟨x₂, hx₂, hb₂, hc₂⟩ =>
          ⟨x₁ + x₂, N.add_mem hx₁ hx₂, by simp [hb₁, hb₂], by simp [hc₁, hc₂]⟩
        zero_mem' := ⟨0, N.zero_mem, rfl, rfl⟩
        smul_mem' := fun q {p} ⟨x, hx, hb, hc⟩ => by
          let r : HersteinRingᵐᵒᵖ := MulOpposite.op ⟨0, 0, q⟩
          refine ⟨r • x, N.smul_mem r hx, ?_, ?_⟩
          · change (x.1 * ⟨0, 0, q⟩).b = q * p.1
            have hxa : x.1.a = 0 := x.2
            simp [hxa, hb, mul_comm]
          · change (x.1 * ⟨0, 0, q⟩).c = q * p.2
            simp [hc, mul_comm] }
    have hstrict : ∀ N₁ N₂ : Submodule HersteinRingᵐᵒᵖ B, N₁ < N₂ → mapSub N₁ < mapSub N₂ := by
      intro N₁ N₂ hlt
      refine lt_of_le_of_ne ?_ ?_
      · rintro p ⟨x, hx, hb, hc⟩; exact ⟨x, hlt.le hx, hb, hc⟩
      · intro heq
        apply hlt.ne
        refine le_antisymm hlt.le ?_
        intro x hx₂
        have hp : (x.1.b, x.1.c) ∈ mapSub N₂ := ⟨x, hx₂, rfl, rfl⟩
        rw [← heq] at hp
        obtain ⟨y, hy₁, hby, hcy⟩ := hp
        have hxy : x = y := by
          apply Subtype.ext
          apply HersteinRing.ext
          · rw [x.2, y.2]
          · exact hby.symm
          · exact hcy.symm
        exact hxy ▸ hy₁
    exact ⟨RelHomClass.wellFounded
      (⟨mapSub, fun {a b} h => hstrict b a h⟩ :
        ((· > ·) : Submodule HersteinRingᵐᵒᵖ B → Submodule HersteinRingᵐᵒᵖ B → Prop) →r
        ((· > ·) : Submodule ℚ (ℚ × ℚ) → Submodule ℚ (ℚ × ℚ) → Prop))
      (isNoetherian_iff'.mp (inferInstance : IsNoetherian ℚ (ℚ × ℚ))).wf⟩
  · -- HersteinRing ⧸ B is Noetherian because right submodules correspond to ideals of ZLoc2!
    rw [isNoetherian_iff']
    let mapQ (N : Submodule HersteinRingᵐᵒᵖ (HersteinRing ⧸ B)) : Ideal ZLoc2 :=
      { carrier := { t : ZLoc2 | Submodule.Quotient.mk (p := B) ⟨t, 0, 0⟩ ∈ N }
        add_mem' := fun {t₁ t₂} h₁ h₂ => by
          simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
          have : (⟨t₁ + t₂, 0, 0⟩ : HersteinRing) = ⟨t₁, 0, 0⟩ + ⟨t₂, 0, 0⟩ := by
            apply HersteinRing.ext <;> simp
          rw [this, Submodule.Quotient.mk_add]
          exact N.add_mem h₁ h₂
        zero_mem' := by
          simp only [Set.mem_ofPred_eq]
          exact N.zero_mem
        smul_mem' := fun s {t} ht => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
          let r : HersteinRingᵐᵒᵖ := MulOpposite.op ⟨s, 0, 0⟩
          have hmem := N.smul_mem r ht
          rw [← Submodule.Quotient.mk_smul] at hmem
          have heq : r • (⟨t, 0, 0⟩ : HersteinRing) = ⟨s * t, 0, 0⟩ := by
            apply HersteinRing.ext
            · change t * s = s * t; ring
            · change t.1 * 0 + 0 * 0 = 0; ring
            · change 0 * 0 = 0; ring
          rwa [heq] at hmem }
    have hstrict : ∀ N₁ N₂ : Submodule HersteinRingᵐᵒᵖ (HersteinRing ⧸ B),
        N₁ < N₂ → mapQ N₁ < mapQ N₂ := by
      intro N₁ N₂ hlt
      refine lt_of_le_of_ne ?_ ?_
      · intro t ht; exact hlt.le ht
      · intro heq
        apply hlt.ne
        refine le_antisymm hlt.le ?_
        intro q hq₂
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B q
        have hdiff : x - ⟨x.a, 0, 0⟩ ∈ B := by
          change (x - ⟨x.a, 0, 0⟩).a = 0; simp
        have hmk : Submodule.Quotient.mk (p := B) x = Submodule.Quotient.mk (p := B) ⟨x.a, 0, 0⟩ :=
          (Submodule.Quotient.eq B).mpr hdiff
        rw [hmk] at hq₂ ⊢
        have hx2 : x.a ∈ mapQ N₂ := hq₂
        rw [← heq] at hx2
        exact hx2
    exact ⟨RelHomClass.wellFounded
      (⟨mapQ, fun {a b} h => hstrict b a h⟩ :
        ((· > ·) : Submodule HersteinRingᵐᵒᵖ (HersteinRing ⧸ B) →
          Submodule HersteinRingᵐᵒᵖ (HersteinRing ⧸ B) → Prop) →r
        ((· > ·) : Ideal ZLoc2 → Ideal ZLoc2 → Prop))
      (isNoetherian_iff'.mp (inferInstance : IsNoetherian ZLoc2 ZLoc2)).wf⟩

/-- `⟨2, 0, 0⟩ ∈ Ring.jacobson HersteinRing`. -/
lemma two_mem_jacobson : (⟨2, 0, 0⟩ : HersteinRing) ∈ Ring.jacobson HersteinRing := by
  rw [mem_ringJacobson_iff]
  intro y
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (zloc2_two_mul_add_one_isUnit y.a)
  refine ⟨⟨u, 0, 1⟩, ?_⟩
  apply HersteinRing.ext
  · change u * (y.a * 2 + 1) = 1
    rw [mul_comm y.a 2, mul_comm u]; exact hu
  · change u.1 * (y.a.1 * 0 + y.b * 0 + 0) + 0 * (y.c * 0 + 1) = 0; ring
  · change 1 * (y.c * 0 + 1) = 1; ring

/-- Every strictly upper-triangular matrix `⟨0, q, 0⟩` lies in `Ring.jacobson HersteinRing`. -/
lemma upper_mem_jacobson (q : ℚ) : (⟨0, q, 0⟩ : HersteinRing) ∈ Ring.jacobson HersteinRing := by
  rw [mem_ringJacobson_iff]
  intro y
  refine ⟨⟨1, -(y.a.1 * q), 1⟩, ?_⟩
  apply HersteinRing.ext
  · change 1 * (y.a * 0 + 1) = 1; simp
  · change (1 : ZLoc2).1 * (y.a.1 * q + y.b * 0 + 0) + -(y.a.1 * q) * (y.c * 0 + 1) = 0
    simp
  · change 1 * (y.c * 0 + 1) = 1; ring

/-- Power of `⟨2, 0, 0⟩` in `HersteinRing` for every `n ≥ 1`. -/
private lemma two_pow_eq (n : ℕ) (hn : 1 ≤ n) :
    ((⟨2, 0, 0⟩ : HersteinRing) ^ n) = ⟨(2 : ZLoc2) ^ n, 0, 0⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih (Nat.succ_pos k)]
    apply HersteinRing.ext
    · change (2 : ZLoc2) ^ (k + 1) * 2 = (2 : ZLoc2) ^ (k + 2)
      ring
    · change ((2 : ZLoc2) ^ (k + 1)).1 * 0 + 0 * 0 = 0; ring
    · change (0 : ℚ) * 0 = 0; ring

/-- The nonzero element `⟨0, 1, 0⟩` lies in `Ring.jacobson HersteinRing ^ n` for ALL `n : ℕ`! -/
theorem upper_one_mem_jacobson_pow (n : ℕ) :
    (⟨0, 1, 0⟩ : HersteinRing) ∈ Ring.jacobson HersteinRing ^ n := by
  cases n with
  | zero =>
    change (⟨0, 1, 0⟩ : HersteinRing) ∈ (1 : Ideal HersteinRing)
    rw [Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m =>
    cases m with
    | zero =>
      change (⟨0, 1, 0⟩ : HersteinRing) ∈ (1 : Ideal HersteinRing) * Ring.jacobson HersteinRing
      rw [Ideal.one_eq_top]
      simpa using Ideal.mul_mem_mul (Submodule.mem_top (x := (1 : HersteinRing))) (upper_mem_jacobson 1)
    | succ k =>
      have h1 : ((⟨2, 0, 0⟩ : HersteinRing) ^ (k + 1)) ∈ Ring.jacobson HersteinRing ^ (k + 1) :=
        Ideal.pow_mem_pow two_mem_jacobson (k + 1)
      have h2 : (⟨0, (1 / 2 : ℚ) ^ (k + 1), 0⟩ : HersteinRing) ∈ Ring.jacobson HersteinRing :=
        upper_mem_jacobson _
      have hmul : (⟨2, 0, 0⟩ : HersteinRing) ^ (k + 1) * ⟨0, (1 / 2 : ℚ) ^ (k + 1), 0⟩ = ⟨0, 1, 0⟩ := by
        rw [two_pow_eq (k + 1) (Nat.succ_pos k)]
        apply HersteinRing.ext
        · change (2 : ZLoc2) ^ (k + 1) * 0 = 0; simp
        · change ((2 : ZLoc2) ^ (k + 1)).1 * (1 / 2 : ℚ) ^ (k + 1) + 0 * 0 = 1
          have hval : ((2 : ZLoc2) ^ (k + 1)).1 = (2 : ℚ) ^ (k + 1) := by
            push_cast; rfl
          rw [hval, mul_zero, add_zero, ← mul_pow]; norm_num
        · change (0 : ℚ) * 0 = 0; ring
      change (⟨0, 1, 0⟩ : HersteinRing) ∈ Ring.jacobson HersteinRing ^ (k + 1) * Ring.jacobson HersteinRing
      rw [← hmul]
      exact Ideal.mul_mem_mul h1 h2

/-- `HersteinRing` fails Jacobson's Conjecture despite being right-Noetherian. -/
theorem not_jacobson_conjecture_herstein : ¬ JacobsonConjectureFor HersteinRing := by
  intro h
  have hmem : (⟨0, 1, 0⟩ : HersteinRing) ∈ ⨅ n : ℕ, Ring.jacobson HersteinRing ^ n := by
    rw [Submodule.mem_iInf]
    exact upper_one_mem_jacobson_pow
  rw [h, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
  have hb : (1 : ℚ) = 0 := congrArg HersteinRing.b hmem
  norm_num at hb

end HersteinRing

/-- **Tier 1 Certified Proof of `Wikipedia/Jacobson.lean :: jacobson_conjecture_of_right_noetherian` (`GPO-09`)**:
Jacobson's conjecture does NOT hold for all right-Noetherian rings (Herstein 1965). -/
theorem jacobson_conjecture_of_right_noetherian :
    ¬ (∀ (R : Type) [Ring R] [IsRightNoetherianRing R], JacobsonConjectureFor R) := by
  intro h
  exact HersteinRing.not_jacobson_conjecture_herstein (h HersteinRing)

#print axioms jacobson_conjecture_of_isSemiprimaryRing
#print axioms jacobson_conjecture_of_isArtinianRing
#print axioms jacobson_conjecture_prod
#print axioms jacobson_conjecture_matrix
#print axioms noncomm_nakayama_submodule
#print axioms noncomm_nakayama
#print axioms jacobson_conjecture_of_finite_algebra
#print axioms HersteinRing.not_jacobson_conjecture_herstein
#print axioms jacobson_conjecture_of_right_noetherian

end Discoveries2026.JacobsonConjectureAndHerstein
