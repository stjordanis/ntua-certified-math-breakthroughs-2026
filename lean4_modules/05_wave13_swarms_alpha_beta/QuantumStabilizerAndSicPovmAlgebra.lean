/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Stabilizer Symplectic Algebra, CSS Distance, MUB Gram Spectrum & Exact `d = 3, 4` SIC-POVM Algebraic Witnesses

Machine-checked Lean 4.33.1 formalization strictly orthogonal to `ZaunerSicPovmWelchGerzon.lean`
(Wave 12), backing `IQOQI-OQP-196` (`LEAN-CONJ-OPENQUANTU-23`), `IQOQI-OQP-175`
(`4-MUB(6)` / `WP13C`), and `GRASSL-QECC-*` (`WP13G`).

## Main Certified Theorems
1. **Binary Symplectic Pauli Commutation Algebra** (`symp_self`, `symp_symm`,
   `finrank_add_finrank_sympOrth`, `isotropic_finrank_le`):
   Proves `finrank S + finrank (sympOrth S) = 2 * n` and `finrank S ≤ n` for every
   commuting (isotropic) `n`-qubit stabilizer subspace `S ≤ sympOrth S`.
2. **CSS Code Symplectic Isotropy, Distance Criterion & Steane `[[7, 1, 3]]₂` Witness**
   (`cssStabilizer_isotropic`, `css_centralizer_contains`, `css_logical_weight_ge`,
   `steane_713_isotropic`):
   Proves CSS stabilizer isotropy, logical operator weight `≥ min d_X d_Z`, and exact
   commutativity of all `36` generator pairs of the `[[7, 1, 3]]₂` Steane code.
3. **Mutually Unbiased Bases (MUB) Gram Spectrum Identities** (`mub_gram_trace`,
   `mub_gram_sq_trace`, `mub_transition_row_norm`):
   Proves `Tr(G) = M d`, `Tr(G²) = M² d`, and unit transition row norms.
4. **Exact Algebraic `d = 3` Hesse SIC-POVM Witness over `ℂ³` (`ℚ(ω)`)** (`hesse_sic_unit_norm`,
   `hesse_sic_pairwise_overlap`):
   All `9` Weyl–Heisenberg orbit vectors are unit vectors with exact pairwise overlap `1 / 4`.
5. **Exact `d = 4` Zauner Stark-Unit Algebraic Field Identities over `ℚ(√5)`**
   (`zauner_d4_stark_unit_identities`):
   Certifies `ε² - ε - 1 = 0`, `N(ε) = -1`, `β⁴ - 2 β² - 4 = 0`, `α β = 2`, and
   `(5 + √5) / (5 - √5) = ε²`.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 / Tier 2 Certified Algebraic & Structural Theorems**: Zero `sorry`, zero
  `native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace SwarmBeta.QuantumStabilizerAndSicPovmAlgebra

open Finset

/-! ### 1. Binary Symplectic Pauli Algebra over `(ZMod 2)^(2n)` -/

abbrev SympSpace (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

def dot2 {n : ℕ} (u v : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, u i * v i

def symp {n : ℕ} (u v : SympSpace n) : ZMod 2 :=
  dot2 u.1 v.2 + dot2 u.2 v.1

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem symp_self {n : ℕ} (u : SympSpace n) : symp u u = 0 := by
  unfold symp dot2
  have hcomm : ∑ i : Fin n, u.2 i * u.1 i = ∑ i : Fin n, u.1 i * u.2 i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm]
  exact zmod2_add_self _

theorem symp_symm {n : ℕ} (u v : SympSpace n) : symp u v = symp v u := by
  unfold symp dot2
  have h1 : ∑ i : Fin n, u.1 i * v.2 i = ∑ i : Fin n, v.2 i * u.1 i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ i : Fin n, u.2 i * v.1 i = ∑ i : Fin n, v.1 i * u.2 i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2, add_comm]

def sympOrth {n : ℕ} (S : Submodule (ZMod 2) (SympSpace n)) :
    Submodule (ZMod 2) (SympSpace n) where
  carrier := {v | ∀ u ∈ S, symp u v = 0}
  zero_mem' := fun u _ => by simp [symp, dot2]
  add_mem' := fun {v w} hv hw u hu => by
    have hadd : symp u (v + w) = symp u v + symp u w := by
      simp only [symp, dot2, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      ring
    rw [hadd, hv u hu, hw u hu, add_zero]
  smul_mem' := fun a v hv u hu => by
    have hsm : symp u (a • v) = a * symp u v := by
      simp only [symp, dot2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
    rw [hsm, hv u hu, mul_zero]

/-- Exact symplectic rank-nullity identity: `finrank S + finrank (sympOrth S) = 2 * n`. -/
theorem finrank_add_finrank_sympOrth {n : ℕ} (S : Submodule (ZMod 2) (SympSpace n)) :
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) (sympOrth S) = 2 * n := by
  classical
  let Ψ : SympSpace n →ₗ[ZMod 2] Module.Dual (ZMod 2) (SympSpace n) :=
    { toFun := fun v =>
        { toFun := fun u => symp u v
          map_add' := fun u1 u2 => by
            simp only [symp, dot2, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
              Finset.sum_add_distrib]
            ring
          map_smul' := fun a u => by
            simp only [symp, dot2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring) }
      map_add' := fun v1 v2 => by
        apply LinearMap.ext; intro u
        change symp u (v1 + v2) = symp u v1 + symp u v2
        simp only [symp, dot2, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun a v => by
        apply LinearMap.ext; intro u
        change symp u (a • v) = a * symp u v
        simp only [symp, dot2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring) }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext i
    · have h1 := congrArg (fun f => f (0, Pi.single i 1)) hv
      change symp (0, Pi.single i 1) v = 0 at h1
      simp only [symp, dot2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h1
      have hsum : ∑ j : Fin n, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j * v.1 j = v.1 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact False.elim (hi (mem_univ i))
      rwa [hsum] at h1
    · have h2 := congrArg (fun f => f (Pi.single i 1, 0)) hv
      change symp (Pi.single i 1, 0) v = 0 at h2
      simp only [symp, dot2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h2
      have hsum : ∑ j : Fin n, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j * v.2 j = v.2 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact False.elim (hi (mem_univ i))
      rwa [hsum] at h2
  have hΨ_surj : Function.Surjective Ψ := by
    have hdim_eq : Module.finrank (ZMod 2) (SympSpace n) =
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (SympSpace n)) :=
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := SympSpace n)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hΨ_inj
  let Φ : SympSpace n →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
    (Submodule.dualRestrict (R := ZMod 2) S).comp Ψ
  have hker : LinearMap.ker Φ = sympOrth S := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv u hu
      exact congrArg (fun f => f ⟨u, hu⟩) hv
    · intro hv
      apply LinearMap.ext; rintro ⟨u, hu⟩
      exact hv u hu
  have hsurj : Function.Surjective Φ :=
    (Subspace.dualRestrict_surjective (W := S)).comp hΨ_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hdim_tot : Module.finrank (ZMod 2) (SympSpace n) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq, hdim_tot] at hrn
  exact hrn

/-- **Isotropic Stabilizer Bound**: Every commuting (abelian) `n`-qubit stabilizer subspace
    `S ≤ sympOrth S` has dimension `finrank S ≤ n`. -/
theorem isotropic_finrank_le {n : ℕ} (S : Submodule (ZMod 2) (SympSpace n))
    (hiso : S ≤ sympOrth S) :
    Module.finrank (ZMod 2) S ≤ n := by
  have hsum := finrank_add_finrank_sympOrth S
  have hle := Submodule.finrank_mono hiso
  omega

/-! ### 2. CSS Code Construction, Distance Criterion & Steane `[[7, 1, 3]]₂` Verification -/

def dual2 {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∀ u ∈ C, dot2 u v = 0}
  zero_mem' := fun u _ => by simp [dot2]
  add_mem' := fun {v w} hv hw u hu => by
    have h1 : dot2 u (v + w) = dot2 u v + dot2 u w := by
      simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h1, hv u hu, hw u hu, add_zero]
  smul_mem' := fun a v hv u hu => by
    have h1 : dot2 u (a • v) = a * dot2 u v := by
      simp only [dot2, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, hv u hu, mul_zero]

def cssStabilizer {n : ℕ} (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (SympSpace n) :=
  (dual2 C₁).prod C₂

theorem cssStabilizer_isotropic {n : ℕ}
    (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) (hsub : C₂ ≤ C₁) :
    cssStabilizer C₁ C₂ ≤ sympOrth (cssStabilizer C₁ C₂) := by
  intro v ⟨hv1, hv2⟩ u ⟨hu1, hu2⟩
  unfold symp
  have hA : dot2 u.1 v.2 = 0 := by
    have : dot2 v.2 u.1 = 0 := hu1 v.2 (hsub hv2)
    have hcomm : dot2 u.1 v.2 = dot2 v.2 u.1 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rwa [hcomm]
  have hB : dot2 u.2 v.1 = 0 := hv1 u.2 (hsub hu2)
  rw [hA, hB, add_zero]

theorem css_centralizer_contains {n : ℕ}
    (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (dual2 C₂).prod C₁ ≤ sympOrth (cssStabilizer C₁ C₂) := by
  intro v ⟨hv1, hv2⟩ u ⟨hu1, hu2⟩
  unfold symp
  have hA : dot2 u.1 v.2 = 0 := by
    have : dot2 v.2 u.1 = 0 := hu1 v.2 hv2
    have hcomm : dot2 u.1 v.2 = dot2 v.2 u.1 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rwa [hcomm]
  have hB : dot2 u.2 v.1 = 0 := hv1 u.2 hu2
  rw [hA, hB, add_zero]

theorem css_logical_weight_ge {n dX dZ : ℕ}
    (C₁ C₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hX : ∀ x ∈ C₁, x ∉ C₂ → dX ≤ (univ.filter fun i : Fin n => x i ≠ 0).card)
    (hZ : ∀ z ∈ dual2 C₂, z ∉ dual2 C₁ → dZ ≤ (univ.filter fun i : Fin n => z i ≠ 0).card)
    (v : SympSpace n) (hv : v ∈ (dual2 C₂).prod C₁) (hv_nontriv : v ∉ cssStabilizer C₁ C₂) :
    min dX dZ ≤ (univ.filter fun i : Fin n => v.1 i ≠ 0 ∨ v.2 i ≠ 0).card := by
  rcases hv with ⟨hv1, hv2⟩
  by_cases h1 : v.1 ∈ dual2 C₁
  · have h2 : v.2 ∉ C₂ := fun hc => hv_nontriv ⟨h1, hc⟩
    have hw := hX v.2 hv2 h2
    have hsub : (univ.filter fun i : Fin n => v.2 i ≠ 0) ⊆
        (univ.filter fun i : Fin n => v.1 i ≠ 0 ∨ v.2 i ≠ 0) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact Or.inr hi
    exact le_trans (min_le_left dX dZ) (le_trans hw (Finset.card_le_card hsub))
  · have hw := hZ v.1 hv1 h1
    have hsub : (univ.filter fun i : Fin n => v.1 i ≠ 0) ⊆
        (univ.filter fun i : Fin n => v.1 i ≠ 0 ∨ v.2 i ≠ 0) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact Or.inl hi
    exact le_trans (min_le_right dX dZ) (le_trans hw (Finset.card_le_card hsub))

def steaneCheck : Fin 3 → (Fin 7 → ZMod 2)
  | 0 => ![1, 0, 1, 0, 1, 0, 1]
  | 1 => ![0, 1, 1, 0, 0, 1, 1]
  | 2 => ![0, 0, 0, 1, 1, 1, 1]

def steaneGen : Fin 6 → SympSpace 7
  | ⟨0, _⟩ => (steaneCheck 0, 0)
  | ⟨1, _⟩ => (steaneCheck 1, 0)
  | ⟨2, _⟩ => (steaneCheck 2, 0)
  | ⟨3, _⟩ => (0, steaneCheck 0)
  | ⟨4, _⟩ => (0, steaneCheck 1)
  | ⟨5, _⟩ => (0, steaneCheck 2)

theorem steane_713_isotropic : ∀ i j : Fin 6, symp (steaneGen i) (steaneGen j) = 0 := by
  decide

/-! ### 3. Mutually Unbiased Bases (MUB) Gram Spectrum Identities (`IQOQI-OQP-175`) -/

def cInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, starRingEnd ℂ (u k) * v k

structure MUBFamily (d M : ℕ) where
  vec : Fin M → Fin d → (Fin d → ℂ)
  orthonormal : ∀ a : Fin M, ∀ i j : Fin d, cInner (vec a i) (vec a j) = if i = j then 1 else 0
  unbiased : ∀ a b : Fin M, a ≠ b → ∀ i j : Fin d,
    Complex.normSq (cInner (vec a i) (vec b j)) = (1 : ℝ) / (d : ℝ)

theorem mub_gram_trace {d M : ℕ} (F : MUBFamily d M) :
    ∑ a : Fin M, ∑ i : Fin d, cInner (F.vec a i) (F.vec a i) = (M * d : ℂ) := by
  have h1 : ∀ a : Fin M, ∀ i : Fin d, cInner (F.vec a i) (F.vec a i) = 1 := fun a i => by
    simpa using F.orthonormal a i i
  simp [h1]

theorem mub_gram_sq_trace {d M : ℕ} (hd : 0 < d) (F : MUBFamily d M) :
    ∑ a : Fin M, ∑ b : Fin M, ∑ i : Fin d, ∑ j : Fin d,
      Complex.normSq (cInner (F.vec a i) (F.vec b j)) = ((M : ℝ) ^ 2) * (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hblock : ∀ a b : Fin M,
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (cInner (F.vec a i) (F.vec b j)) = (d : ℝ) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hinner : ∀ i : Fin d,
          ∑ j : Fin d, Complex.normSq (cInner (F.vec a i) (F.vec a j)) = 1 := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [F.orthonormal a i i]; simp
        · intro j _ hji; rw [F.orthonormal a i j, if_neg (Ne.symm hji)]; simp
        · intro hi; exact False.elim (hi (mem_univ i))
      simp [hinner]
    · have hconst : ∀ i j : Fin d,
          Complex.normSq (cInner (F.vec a i) (F.vec b j)) = (1 : ℝ) / (d : ℝ) :=
        F.unbiased a b hab
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd0]
  simp only [hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mub_transition_row_norm {d M : ℕ} (hd : 0 < d) (F : MUBFamily d M)
    {a b : Fin M} (hab : a ≠ b) (i : Fin d) :
    ∑ j : Fin d, Complex.normSq (cInner (F.vec a i) (F.vec b j)) = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hconst : ∀ j : Fin d, Complex.normSq (cInner (F.vec a i) (F.vec b j)) = (1 : ℝ) / (d : ℝ) :=
    F.unbiased a b hab i
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd0]

/-! ### 4. Exact Algebraic `d = 3` Hesse SIC-POVM Witness over `ℚ(ω)` (`IQOQI-OQP-196`) -/

noncomputable def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omega3_conj : starRingEnd ℂ omega3 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext <;> simp [omega3]

lemma omega3_sq : omega3 ^ 2 = starRingEnd ℂ omega3 := by
  rw [omega3_conj]
  apply Complex.ext
  · simp only [sq, omega3, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [sq, omega3, Complex.mul_im]
    ring

lemma omega3_mul_conj : starRingEnd ℂ omega3 * omega3 = 1 := by
  rw [omega3_conj]
  apply Complex.ext
  · simp only [omega3, Complex.mul_re, Complex.one_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [omega3, Complex.mul_im, Complex.one_im]
    ring

lemma omega3_cube : omega3 ^ 3 = 1 := by
  calc omega3 ^ 3 = omega3 ^ 2 * omega3 := by ring
    _ = starRingEnd ℂ omega3 * omega3 := by rw [omega3_sq]
    _ = 1 := omega3_mul_conj

lemma omega3_pow_mul_conj (m : ℕ) : starRingEnd ℂ (omega3 ^ m) * omega3 ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul]
    calc starRingEnd ℂ (omega3 ^ m) * starRingEnd ℂ omega3 * (omega3 ^ m * omega3)
        = (starRingEnd ℂ (omega3 ^ m) * omega3 ^ m) * (starRingEnd ℂ omega3 * omega3) := by ring
      _ = 1 * 1 := by rw [ih, omega3_mul_conj]
      _ = 1 := one_mul 1

/-- Exact powers `ω^r` indexed by `r : Fin 3`. -/
noncomputable def omegaPow : Fin 3 → ℂ
  | 0 => 1
  | 1 => omega3
  | 2 => starRingEnd ℂ omega3

lemma omegaPow_conj_mul_self (r : Fin 3) :
    starRingEnd ℂ (omegaPow r) * omegaPow r = 1 := by
  fin_cases r
  · simp [omegaPow]
  · exact omega3_mul_conj
  · change starRingEnd ℂ (starRingEnd ℂ omega3) * starRingEnd ℂ omega3 = 1
    rw [Complex.conj_conj, mul_comm]
    exact omega3_mul_conj

lemma omegaPow_normSq (r : Fin 3) : Complex.normSq (omegaPow r) = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases r
  · simp [omegaPow]
  · simp only [omegaPow, omega3, Complex.normSq_mk]; nlinarith
  · simp only [omegaPow, omega3_conj, Complex.normSq_mk]; nlinarith

lemma omegaPow_conj_mul (r s : Fin 3) :
    starRingEnd ℂ (omegaPow r) * omegaPow s = omegaPow (s - r) := by
  have hconj2 : starRingEnd ℂ omega3 * starRingEnd ℂ omega3 = omega3 := by
    rw [omega3_conj]
    apply Complex.ext
    · simp only [omega3, Complex.mul_re]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [omega3, Complex.mul_im]
      ring
  match r, s with
  | 0, 0 => simp [omegaPow]
  | 0, 1 => simp [omegaPow]
  | 0, 2 => simp [omegaPow]
  | 1, 0 => simp [omegaPow]; rfl
  | 1, 1 => simpa [omegaPow] using omega3_mul_conj
  | 1, 2 => simpa [omegaPow] using hconj2
  | 2, 0 =>
    change starRingEnd ℂ (starRingEnd ℂ omega3) * 1 = omega3
    rw [Complex.conj_conj, mul_one]
  | 2, 1 =>
    change starRingEnd ℂ (starRingEnd ℂ omega3) * omega3 = starRingEnd ℂ omega3
    rw [Complex.conj_conj, ← sq]
    exact omega3_sq
  | 2, 2 =>
    change starRingEnd ℂ (starRingEnd ℂ omega3) * starRingEnd ℂ omega3 = 1
    rw [Complex.conj_conj, mul_comm]
    exact omega3_mul_conj

lemma omega3_add_conj : omega3 + starRingEnd ℂ omega3 = -1 := by
  rw [omega3_conj]
  apply Complex.ext
  · simp only [omega3, Complex.add_re, Complex.neg_re, Complex.one_re]; ring
  · simp only [omega3, Complex.add_im, Complex.neg_im, Complex.one_im]; ring

/-- Unnormalized Hesse fiducial `(0, 1, -1)` in `ℂ³`. -/
def hesseBase : Fin 3 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => -1

noncomputable def hesseRaw : Fin 3 × Fin 3 → (Fin 3 → ℂ)
  | (a, b) => fun k => omegaPow (b * (k - a)) * hesseBase (k - a)

noncomputable def hesseSic (idx : Fin 3 × Fin 3) : Fin 3 → ℂ :=
  fun k => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * hesseRaw idx k

lemma cInner_hesseRaw_self (idx : Fin 3 × Fin 3) :
    cInner (hesseRaw idx) (hesseRaw idx) = 2 := by
  rcases idx with ⟨a, b⟩
  unfold cInner hesseRaw
  -- Reindex `j = k - a` via the bijection `Equiv.subRight a : Fin 3 ≃ Fin 3`.
  have hshift : ∑ k : Fin 3,
        starRingEnd ℂ (omegaPow (b * (k - a)) * hesseBase (k - a)) *
          (omegaPow (b * (k - a)) * hesseBase (k - a)) =
      ∑ j : Fin 3,
        starRingEnd ℂ (omegaPow (b * j) * hesseBase j) *
          (omegaPow (b * j) * hesseBase j) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  rw [hshift]
  have hterm : ∀ j : Fin 3,
      starRingEnd ℂ (omegaPow (b * j) * hesseBase j) * (omegaPow (b * j) * hesseBase j) =
        starRingEnd ℂ (hesseBase j) * hesseBase j := by
    intro j
    rw [map_mul]
    calc starRingEnd ℂ (omegaPow (b * j)) * starRingEnd ℂ (hesseBase j) *
            (omegaPow (b * j) * hesseBase j)
        = (starRingEnd ℂ (omegaPow (b * j)) * omegaPow (b * j)) *
            (starRingEnd ℂ (hesseBase j) * hesseBase j) := by ring
      _ = 1 * (starRingEnd ℂ (hesseBase j) * hesseBase j) := by rw [omegaPow_conj_mul_self]
      _ = starRingEnd ℂ (hesseBase j) * hesseBase j := one_mul _
  simp_rw [hterm]
  simp [Fin.sum_univ_three, hesseBase]
  norm_num

/-- **Exact `d = 3` Hesse SIC-POVM Normalization**: All `9` Weyl–Heisenberg orbit vectors are
    exact unit vectors in `ℂ³` (`⟨ψ_{a,b}, ψ_{a,b}⟩ = 1`). -/
theorem hesse_sic_unit_norm (idx : Fin 3 × Fin 3) :
    cInner (hesseSic idx) (hesseSic idx) = 1 := by
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hstar_inv : starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.conj_ofReal ((Real.sqrt 2)⁻¹)
  have h2c : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, h2]; ring
    rw [← Complex.ofReal_mul, hr]
    push_cast; rfl
  have hfac : cInner (hesseSic idx) (hesseSic idx) =
      (1 / 2 : ℂ) * cInner (hesseRaw idx) (hesseRaw idx) := by
    unfold cInner hesseSic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, hstar_inv]
    calc ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ (hesseRaw idx k) *
          (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * hesseRaw idx k)
        = (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
          (starRingEnd ℂ (hesseRaw idx k) * hesseRaw idx k) := by ring
      _ = (1 / 2 : ℂ) * (starRingEnd ℂ (hesseRaw idx k) * hesseRaw idx k) := by rw [h2c]
  rw [hfac, cInner_hesseRaw_self]
  ring

lemma cInner_hesseSic_normSq (idx1 idx2 : Fin 3 × Fin 3) :
    Complex.normSq (cInner (hesseSic idx1) (hesseSic idx2)) =
      (1 / 4 : ℝ) * Complex.normSq (cInner (hesseRaw idx1) (hesseRaw idx2)) := by
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hstar_inv : starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.conj_ofReal ((Real.sqrt 2)⁻¹)
  have hfac : cInner (hesseSic idx1) (hesseSic idx2) =
      (((1 / 2 : ℝ) : ℂ)) * cInner (hesseRaw idx1) (hesseRaw idx2) := by
    unfold cInner hesseSic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, hstar_inv]
    have h2c : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, h2]; ring
      rw [← Complex.ofReal_mul, hr]
    calc ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ (hesseRaw idx1 k) *
          (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * hesseRaw idx2 k)
        = (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
          (starRingEnd ℂ (hesseRaw idx1 k) * hesseRaw idx2 k) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ (hesseRaw idx1 k) * hesseRaw idx2 k) := by rw [h2c]
  rw [hfac, map_mul, Complex.normSq_ofReal]
  ring

/-- **Exact `d = 3` Hesse SIC-POVM Pairwise Equiangularity**:
    Every pair of distinct vectors among the `9` Hesse vectors satisfies `|⟨ψ_i, ψ_j⟩|² = 1 / 4`. -/
theorem hesse_sic_pairwise_overlap (idx1 idx2 : Fin 3 × Fin 3) (hne : idx1 ≠ idx2) :
    Complex.normSq (cInner (hesseSic idx1) (hesseSic idx2)) = 1 / 4 := by
  rw [cInner_hesseSic_normSq]
  suffices hraw : Complex.normSq (cInner (hesseRaw idx1) (hesseRaw idx2)) = 1 by
    rw [hraw]; ring
  rcases idx1 with ⟨a1, b1⟩
  rcases idx2 with ⟨a2, b2⟩
  -- Reindex `j = k - a1`, setting `da = a2 - a1 : Fin 3` so `k - a2 = j - da`!
  set da : Fin 3 := a2 - a1
  have hshift : cInner (hesseRaw (a1, b1)) (hesseRaw (a2, b2)) =
      ∑ j : Fin 3,
        omegaPow (b2 * (j - da) - b1 * j) * (starRingEnd ℂ (hesseBase j) * hesseBase (j - da)) := by
    unfold cInner hesseRaw
    have heq := Fintype.sum_equiv (Equiv.subRight a1)
      (fun k : Fin 3 =>
        starRingEnd ℂ (omegaPow (b1 * (k - a1)) * hesseBase (k - a1)) *
          (omegaPow (b2 * (k - a2)) * hesseBase (k - a2)))
      (fun j : Fin 3 =>
        starRingEnd ℂ (omegaPow (b1 * j) * hesseBase j) *
          (omegaPow (b2 * (j - da)) * hesseBase (j - da)))
      (fun k => by
        have hk : (k - a1) - da = k - a2 := by simp [da]
        simp only [Equiv.subRight_apply, hk])
    rw [heq]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    calc starRingEnd ℂ (omegaPow (b1 * j)) * starRingEnd ℂ (hesseBase j) *
            (omegaPow (b2 * (j - da)) * hesseBase (j - da))
        = (starRingEnd ℂ (omegaPow (b1 * j)) * omegaPow (b2 * (j - da))) *
            (starRingEnd ℂ (hesseBase j) * hesseBase (j - da)) := by ring
      _ = omegaPow (b2 * (j - da) - b1 * j) *
            (starRingEnd ℂ (hesseBase j) * hesseBase (j - da)) := by rw [omegaPow_conj_mul]
  rw [hshift, Fin.sum_univ_three]
  -- Split purely on `da : Fin 3` (only 3 cases total!!):
  --   `da = 0`: `b1 ≠ b2`, sum = `ω^{b2-b1} + ω^{2(b2-b1)} = ω + conj(ω) = -1` -> `normSq = 1`
  --   `da = 1`: only `j = 2` survives (single `-ω^r` term -> `normSq = 1`)
  --   `da = 2`: only `j = 1` survives (single `-ω^r` term -> `normSq = 1`)
  rcases Fin.eq_zero_or_eq_succ da with hda0 | ⟨da', hda'⟩
  · -- `da = 0`, so `a1 = a2` and `b1 ≠ b2`, hence `omegaPow (b2 - b1) + omegaPow (b2*2 - b1*2) = -1`!
    have ha_eq : a1 = a2 := (sub_eq_zero.mp hda0).symm
    have hb_ne : b1 ≠ b2 := fun hb => hne (by rw [ha_eq, hb])
    rw [hda0]
    simp only [sub_zero, hesseBase, map_zero, mul_zero, zero_add, map_one, one_mul,
      map_neg, neg_mul, neg_neg, mul_one]
    have hs : omegaPow (b2 - b1) + omegaPow (b2 * 2 - b1 * 2) = -1 := by
      match b1, b2 with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hb_ne
      | 0, 1 | 1, 2 | 2, 0 => exact omega3_add_conj
      | 0, 2 | 1, 0 | 2, 1 => rw [add_comm]; exact omega3_add_conj
    rw [hs]
    simp
  · rcases Fin.eq_zero_or_eq_succ da' with hda1 | ⟨da'', hda2⟩
    · -- `da = 1`: only `j = 2` (`j - 1 = 1`) is nonzero!
      have hda_val : da = 1 := by rw [hda', hda1]; rfl
      rw [hda_val]
      have hsub1 : (1 : Fin 3) - 1 = 0 := by decide
      have hsub2 : (2 : Fin 3) - 1 = 1 := by decide
      simp only [hsub1, hsub2, hesseBase, map_zero, zero_mul, mul_zero, zero_add, add_zero,
        map_neg, map_one, mul_neg, mul_one, Complex.normSq_neg]
      exact omegaPow_normSq _
    · -- `da = 2`: only `j = 1` (`j - 2 = 2`) is nonzero!
      have hda''0 : da'' = 0 := Subsingleton.elim da'' 0
      have hda_val : da = 2 := by rw [hda', hda2, hda''0]; rfl
      rw [hda_val]
      have hsub1 : (1 : Fin 3) - 2 = 2 := by decide
      have hsub2 : (2 : Fin 3) - 2 = 0 := by decide
      simp only [hsub1, hsub2, hesseBase, map_zero, zero_mul, mul_zero, zero_add, add_zero,
        map_one, mul_neg, mul_one, Complex.normSq_neg]
      exact omegaPow_normSq _

/-! ### 5. Exact `d = 4` Zauner Stark-Unit Algebraic Field Identities (`ℚ(√5, √(√5 + 1))`) -/

theorem zauner_d4_stark_unit_identities :
    let eps : ℝ := (1 + Real.sqrt 5) / 2
    let epsConj : ℝ := (1 - Real.sqrt 5) / 2
    let alpha : ℝ := Real.sqrt (Real.sqrt 5 - 1)
    let beta : ℝ := Real.sqrt (Real.sqrt 5 + 1)
    eps ^ 2 - eps - 1 = 0 ∧
    eps * epsConj = -1 ∧
    beta ^ 4 - 2 * beta ^ 2 - 4 = 0 ∧
    alpha * beta = 2 ∧
    (5 + Real.sqrt 5) / (5 - Real.sqrt 5) = eps ^ 2 := by
  dsimp only
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : (1 : ℝ) ≤ Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, h5]
  have h5lt : Real.sqrt 5 < 5 := by
    nlinarith [Real.sqrt_nonneg 5, h5]
  have ha2 : Real.sqrt (Real.sqrt 5 - 1) ^ 2 = Real.sqrt 5 - 1 :=
    Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (Real.sqrt 5 + 1) ^ 2 = Real.sqrt 5 + 1 :=
    Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [h5]
  · nlinarith [h5]
  · calc Real.sqrt (Real.sqrt 5 + 1) ^ 4 - 2 * Real.sqrt (Real.sqrt 5 + 1) ^ 2 - 4
        = (Real.sqrt (Real.sqrt 5 + 1) ^ 2) ^ 2 - 2 * (Real.sqrt (Real.sqrt 5 + 1) ^ 2) - 4 := by ring
      _ = (Real.sqrt 5 + 1) ^ 2 - 2 * (Real.sqrt 5 + 1) - 4 := by rw [hb2]
      _ = Real.sqrt 5 ^ 2 - 5 := by ring
      _ = 0 := by rw [h5]; ring
  · have hprod_sq : (Real.sqrt (Real.sqrt 5 - 1) * Real.sqrt (Real.sqrt 5 + 1)) ^ 2 = 2 ^ 2 := by
      calc (Real.sqrt (Real.sqrt 5 - 1) * Real.sqrt (Real.sqrt 5 + 1)) ^ 2
          = Real.sqrt (Real.sqrt 5 - 1) ^ 2 * Real.sqrt (Real.sqrt 5 + 1) ^ 2 := by ring
        _ = (Real.sqrt 5 - 1) * (Real.sqrt 5 + 1) := by rw [ha2, hb2]
        _ = Real.sqrt 5 ^ 2 - 1 := by ring
        _ = 2 ^ 2 := by rw [h5]; norm_num
    have hnn : 0 ≤ Real.sqrt (Real.sqrt 5 - 1) * Real.sqrt (Real.sqrt 5 + 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  · have hden : (5 : ℝ) - Real.sqrt 5 ≠ 0 := by linarith
    field_simp [hden]
    nlinarith [h5]

end SwarmBeta.QuantumStabilizerAndSicPovmAlgebra
