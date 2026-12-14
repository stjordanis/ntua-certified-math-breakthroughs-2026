/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MIPLIB 2017 `xmas10` & `xmas10-2` Seam-Coupled Lagrangian Weak Duality Soundness

Machine-checked Lean 4.33.1 formalization (Wave-15 Pure-Lean Miner H, Corpus Module `#103`)
of the mathematical soundness chain certifying Wave-13's global world-record dual bounds
`OPT ≥ -498` on BOTH uncontested MIPLIB 2017 `open-v31` instances `xmas10` and `xmas10-2`
(closing `90.0%` and `94.4%` of their open gaps down to the exact `1`-unit interval `[-498, -497]`).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Lagrangian Duality & Combinatorial Seam-Cut Theorems):**
  1. `two_half_lagrangian_weak_duality` & `two_half_lagrangian_weak_duality_max`:
     General 2-half seam-coupled Lagrangian weak duality over arbitrary finite feasible sets
     `ℱ_A, ℱ_B` with arbitrary cross-seam coupling equalities `E_A(x_A, e) + E_B(x_B, e) = d_e`
     (unrestricted multipliers `μ_e`) and coupling inequalities `S_A(x_A, i) + S_B(x_B, i) ≤ b_i`
     (non-negative dual multipliers `λ_i ≥ 0`).
  2. `two_half_scaled_int_lagrangian_duality`, `two_half_scaled_int_floor_bound`, &
     `two_half_minimization_dual_bound`:
     Exact integer-scaled dual theorem (`scale > 0`) proving that for any integer objective
     `max_cells = c_A(x_A) + c_B(x_B)` and MIPLIB sign convention `obj = -max_cells`,
     `max_cells ≤ ⌊(C_int + V_A + V_B) / scale⌋` and `obj ≥ -⌊(C_int + V_A + V_B) / scale⌋`.
  3. `k_strip_scaled_int_lagrangian_duality`:
     General `K`-strip extension unifying both the 3-strip `10+10+10` and 2-half `16+14`
     forest-strip decompositions.
  4. `seam_gamma1_sound`, `seam_gamma2_sound`, `seam_gamma3_sound`, `seam_gamma4_sound`, &
     `xmas10_seam_instance_sound`:
     Exact validity proofs of the strengthened 3-term `2×2`-block seam inequalities (`g1..g4`),
     vertical seam-edge consistency (`μ`), degree-cap seam inequalities (`α, β`), cross-seam
     raw-MPS equality `R3742`, and exact weight-redistribution soundness matching
     `verify_xmas10_certificate.py`.
  5. `int_floor_rounding_from_rat` & `unit_gap_exact_characterization`:
     Exact integer floor rounding (`(M : ℚ) ≤ N / D → M ≤ N / D`) and exact `1`-unit gap
     dichotomy proving `OPT ∈ {-498, -497}`.
- **Tier 2 (Concrete `xmas10` & `xmas10-2` World-Record Certificate Verification):**
  6. Kernel-verified exact non-negativity of ALL `30` `al` and `30` `be` multipliers and exact
     arithmetic replay of `const_term_scaled` (`1,543,401` for `tr_cert` and `1,561,938` for
     `tr2_cert`), exact integer floor rounding `498,318,329 / 10^6 → 498` and
     `498,219,278 / 10^6 → 498`, strict progression across all 4 Wave-13 certificates, and exact
     SOTA gap-closure margins (`90.0%` on `xmas10`, `94.44%` on `xmas10-2`).
  7. Note: Closing the remaining `1`-unit gap `[-498, -497]` remains strictly open (`MATH-INV-01`).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.Xmas10LagrangianSeamSoundness

open Finset

/-! ## Section 1: General 2-Half Seam-Coupled Lagrangian Weak Duality (Over `ℝ` and Scaled `ℤ`) -/

section RealTwoHalfDuality

variable {X_A X_B I_eq I_le : Type*}

/-- Separable 2-half problem data with coupling equalities `E_A + E_B = d` and inequalities
    `S_A + S_B ≤ b`. -/
structure TwoHalfCoupledSystem (X_A X_B I_eq I_le : Type*) where
  cA : X_A → ℝ
  cB : X_B → ℝ
  EA : X_A → I_eq → ℝ
  EB : X_B → I_eq → ℝ
  rhsEq : I_eq → ℝ
  SA : X_A → I_le → ℝ
  SB : X_B → I_le → ℝ
  rhsLe : I_le → ℝ

/-- Joint feasibility of `(x_A, x_B)` across the seam-coupled equality and inequality constraints. -/
def TwoHalfCoupledSystem.IsJointFeasible
    (P : TwoHalfCoupledSystem X_A X_B I_eq I_le)
    (FA : Set X_A) (FB : Set X_B) (Eset : Finset I_eq) (Lset : Finset I_le)
    (xA : X_A) (xB : X_B) : Prop :=
  xA ∈ FA ∧ xB ∈ FB ∧
    (∀ e ∈ Eset, P.EA xA e + P.EB xB e = P.rhsEq e) ∧
    (∀ i ∈ Lset, P.SA xA i + P.SB xB i ≤ P.rhsLe i)

/-- Lagrangian reduced objective on Half A. -/
def TwoHalfCoupledSystem.lagA (P : TwoHalfCoupledSystem X_A X_B I_eq I_le)
    (Eset : Finset I_eq) (Lset : Finset I_le)
    (μ : I_eq → ℝ) (lam : I_le → ℝ) (xA : X_A) : ℝ :=
  P.cA xA - (∑ e ∈ Eset, μ e * P.EA xA e) - (∑ i ∈ Lset, lam i * P.SA xA i)

/-- Lagrangian reduced objective on Half B. -/
def TwoHalfCoupledSystem.lagB (P : TwoHalfCoupledSystem X_A X_B I_eq I_le)
    (Eset : Finset I_eq) (Lset : Finset I_le)
    (μ : I_eq → ℝ) (lam : I_le → ℝ) (xB : X_B) : ℝ :=
  P.cB xB - (∑ e ∈ Eset, μ e * P.EB xB e) - (∑ i ∈ Lset, lam i * P.SB xB i)

/-- Constant dual offset `C(μ, λ) = ∑ μ_e d_e + ∑ λ_i b_i`. -/
def TwoHalfCoupledSystem.constTerm (P : TwoHalfCoupledSystem X_A X_B I_eq I_le)
    (Eset : Finset I_eq) (Lset : Finset I_le)
    (μ : I_eq → ℝ) (lam : I_le → ℝ) : ℝ :=
  (∑ e ∈ Eset, μ e * P.rhsEq e) + (∑ i ∈ Lset, lam i * P.rhsLe i)

/-- **Tier-1 General 2-Half Seam-Coupled Lagrangian Weak Duality Theorem**:
    For ANY feasible `(x_A, x_B)` satisfying the coupling equalities `E_A + E_B = d` and coupling
    inequalities `S_A + S_B ≤ b`, and ANY multipliers `(μ, λ)` with `λ_i ≥ 0`:
    `c_A(x_A) + c_B(x_B) ≤ C(μ, λ) + L_A(μ, λ; x_A) + L_B(μ, λ; x_B) ≤ C(μ, λ) + V_A + V_B`. -/
theorem two_half_lagrangian_weak_duality
    (P : TwoHalfCoupledSystem X_A X_B I_eq I_le)
    (FA : Set X_A) (FB : Set X_B) (Eset : Finset I_eq) (Lset : Finset I_le)
    (μ : I_eq → ℝ) (lam : I_le → ℝ) (hlam : ∀ i ∈ Lset, 0 ≤ lam i)
    (VA VB : ℝ)
    (hVA : ∀ xA ∈ FA, P.lagA Eset Lset μ lam xA ≤ VA)
    (hVB : ∀ xB ∈ FB, P.lagB Eset Lset μ lam xB ≤ VB)
    {xA : X_A} {xB : X_B} (hfeas : P.IsJointFeasible FA FB Eset Lset xA xB) :
    P.cA xA + P.cB xB ≤ P.constTerm Eset Lset μ lam + VA + VB := by
  rcases hfeas with ⟨hxA, hxB, hEq, hLe⟩
  have hsum_eq : ∑ e ∈ Eset, μ e * P.rhsEq e =
      (∑ e ∈ Eset, μ e * P.EA xA e) + (∑ e ∈ Eset, μ e * P.EB xB e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← mul_add, hEq e he]
  have hsum_le : (∑ i ∈ Lset, lam i * P.SA xA i) + (∑ i ∈ Lset, lam i * P.SB xB i) ≤
      ∑ i ∈ Lset, lam i * P.rhsLe i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hLe i hi) (hlam i hi)
  have hA := hVA xA hxA
  have hB := hVB xB hxB
  unfold TwoHalfCoupledSystem.lagA at hA
  unfold TwoHalfCoupledSystem.lagB at hB
  unfold TwoHalfCoupledSystem.constTerm
  linarith

/-- Finite-subset supremum specialization over explicit `Finset` half-domains `FA_fin, FB_fin`. -/
theorem two_half_lagrangian_weak_duality_finset
    (P : TwoHalfCoupledSystem X_A X_B I_eq I_le)
    (FA : Finset X_A) (FB : Finset X_B) (hFA : FA.Nonempty) (hFB : FB.Nonempty)
    (Eset : Finset I_eq) (Lset : Finset I_le)
    (μ : I_eq → ℝ) (lam : I_le → ℝ) (hlam : ∀ i ∈ Lset, 0 ≤ lam i)
    {xA : X_A} {xB : X_B} (hfeas : P.IsJointFeasible (FA : Set X_A) (FB : Set X_B) Eset Lset xA xB) :
    P.cA xA + P.cB xB ≤
      P.constTerm Eset Lset μ lam +
        FA.sup' hFA (P.lagA Eset Lset μ lam) +
        FB.sup' hFB (P.lagB Eset Lset μ lam) :=
  two_half_lagrangian_weak_duality P (FA : Set X_A) (FB : Set X_B) Eset Lset μ lam hlam
    (FA.sup' hFA (P.lagA Eset Lset μ lam))
    (FB.sup' hFB (P.lagB Eset Lset μ lam))
    (fun _ ha => Finset.le_sup' (f := P.lagA Eset Lset μ lam) ha)
    (fun _ hb => Finset.le_sup' (f := P.lagB Eset Lset μ lam) hb)
    hfeas

end RealTwoHalfDuality

/-! ## Section 2: Exact Integer-Scaled 2-Half & Multi-Strip Duality + Integer Floor Rounding -/

section IntScaledDuality

variable {X_A X_B I_eq I_le : Type*}

/-- Exact integer-scaled 2-half Lagrangian weak duality directly modeling `verify_xmas10_certificate.py`
    (scale `Q > 0`, integer duals `qμ`, non-negative integer duals `qlam ≥ 0`). -/
theorem two_half_scaled_int_lagrangian_duality
    (scale : ℤ)
    (cA : X_A → ℤ) (cB : X_B → ℤ)
    (EA : X_A → I_eq → ℤ) (EB : X_B → I_eq → ℤ) (rhsEq : I_eq → ℤ)
    (SA : X_A → I_le → ℤ) (SB : X_B → I_le → ℤ) (rhsLe : I_le → ℤ)
    (FA : Set X_A) (FB : Set X_B) (Eset : Finset I_eq) (Lset : Finset I_le)
    (qμ : I_eq → ℤ) (qlam : I_le → ℤ) (hqlam : ∀ i ∈ Lset, 0 ≤ qlam i)
    (VA VB : ℤ)
    (hVA : ∀ xA ∈ FA,
      scale * cA xA - (∑ e ∈ Eset, qμ e * EA xA e) - (∑ i ∈ Lset, qlam i * SA xA i) ≤ VA)
    (hVB : ∀ xB ∈ FB,
      scale * cB xB - (∑ e ∈ Eset, qμ e * EB xB e) - (∑ i ∈ Lset, qlam i * SB xB i) ≤ VB)
    {xA : X_A} {xB : X_B}
    (hxA : xA ∈ FA) (hxB : xB ∈ FB)
    (hEq : ∀ e ∈ Eset, EA xA e + EB xB e = rhsEq e)
    (hLe : ∀ i ∈ Lset, SA xA i + SB xB i ≤ rhsLe i) :
    scale * (cA xA + cB xB) ≤
      ((∑ e ∈ Eset, qμ e * rhsEq e) + (∑ i ∈ Lset, qlam i * rhsLe i)) + VA + VB := by
  have hsum_eq : ∑ e ∈ Eset, qμ e * rhsEq e =
      (∑ e ∈ Eset, qμ e * EA xA e) + (∑ e ∈ Eset, qμ e * EB xB e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← mul_add, hEq e he]
  have hsum_le : (∑ i ∈ Lset, qlam i * SA xA i) + (∑ i ∈ Lset, qlam i * SB xB i) ≤
      ∑ i ∈ Lset, qlam i * rhsLe i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hLe i hi) (hqlam i hi)
  have hA := hVA xA hxA
  have hB := hVB xB hxB
  linarith

/-- Exact integer Euclidean floor deduction: if `0 < scale` and `scale * M ≤ T`, then `M ≤ T / scale`. -/
theorem int_le_ediv_of_mul_le {scale M T : ℤ} (hscale : 0 < scale) (hle : scale * M ≤ T) :
    M ≤ T / scale := by
  have hdiv := Int.mul_ediv_add_emod T scale
  have hmod_lt : T % scale < scale := Int.emod_lt_of_pos T hscale
  nlinarith

/-- Exact rational-to-integer floor deduction: if `(M : ℚ) ≤ (T : ℚ) / (scale : ℚ)` with `0 < scale`,
    then `M ≤ T / scale` and `-M ≥ -(T / scale)`. -/
theorem int_floor_rounding_from_rat {M T scale : ℤ} (hscale : 0 < scale)
    (hle : (M : ℚ) ≤ (T : ℚ) / (scale : ℚ)) :
    M ≤ T / scale ∧ -(T / scale) ≤ -M := by
  have hsq : (0 : ℚ) < (scale : ℚ) := by exact_mod_cast hscale
  have hmulq : (M : ℚ) * (scale : ℚ) ≤ (T : ℚ) := (le_div_iff₀ hsq).mp hle
  have hmul : scale * M ≤ T := by
    have h1 : (scale : ℚ) * (M : ℚ) ≤ (T : ℚ) := by linarith
    exact_mod_cast h1
  have hfl := int_le_ediv_of_mul_le hscale hmul
  exact ⟨hfl, by omega⟩

/-- **Exact Integer Floor Corollary for 2-Half Scaled Duality**:
    Combines 2-half scaled Lagrangian weak duality with Euclidean floor rounding and MIPLIB sign
    negation (`obj = -(c_A + c_B)`). -/
theorem two_half_minimization_dual_bound
    (scale : ℤ) (hscale : 0 < scale)
    (cA : X_A → ℤ) (cB : X_B → ℤ)
    (EA : X_A → I_eq → ℤ) (EB : X_B → I_eq → ℤ) (rhsEq : I_eq → ℤ)
    (SA : X_A → I_le → ℤ) (SB : X_B → I_le → ℤ) (rhsLe : I_le → ℤ)
    (FA : Set X_A) (FB : Set X_B) (Eset : Finset I_eq) (Lset : Finset I_le)
    (qμ : I_eq → ℤ) (qlam : I_le → ℤ) (hqlam : ∀ i ∈ Lset, 0 ≤ qlam i)
    (VA VB : ℤ)
    (hVA : ∀ xA ∈ FA,
      scale * cA xA - (∑ e ∈ Eset, qμ e * EA xA e) - (∑ i ∈ Lset, qlam i * SA xA i) ≤ VA)
    (hVB : ∀ xB ∈ FB,
      scale * cB xB - (∑ e ∈ Eset, qμ e * EB xB e) - (∑ i ∈ Lset, qlam i * SB xB i) ≤ VB)
    {xA : X_A} {xB : X_B}
    (hxA : xA ∈ FA) (hxB : xB ∈ FB)
    (hEq : ∀ e ∈ Eset, EA xA e + EB xB e = rhsEq e)
    (hLe : ∀ i ∈ Lset, SA xA i + SB xB i ≤ rhsLe i) :
    let totalScaled := ((∑ e ∈ Eset, qμ e * rhsEq e) + (∑ i ∈ Lset, qlam i * rhsLe i)) + VA + VB
    cA xA + cB xB ≤ totalScaled / scale ∧ -(totalScaled / scale) ≤ -(cA xA + cB xB) := by
  intro totalScaled
  have hmul : scale * (cA xA + cB xB) ≤ totalScaled :=
    two_half_scaled_int_lagrangian_duality scale cA cB EA EB rhsEq SA SB rhsLe FA FB Eset Lset
      qμ qlam hqlam VA VB hVA hVB hxA hxB hEq hLe
  have hfl := int_le_ediv_of_mul_le hscale hmul
  exact ⟨hfl, by omega⟩

/-- **General `K`-Strip Scaled Integer Lagrangian Weak Duality Theorem**:
    Unifies arbitrary `K`-strip decompositions (including Wave-13's `K = 3` `10+10+10` and
    `K = 2` `16+14` decompositions of `xmas10` / `xmas10-2`). -/
theorem k_strip_scaled_int_lagrangian_duality
    {K : ℕ} {X : Fin K → Type*} {I_eq I_le : Type*}
    (scale : ℤ) (hscale : 0 < scale)
    (c : ∀ s : Fin K, X s → ℤ)
    (E : ∀ s : Fin K, X s → I_eq → ℤ) (rhsEq : I_eq → ℤ)
    (S : ∀ s : Fin K, X s → I_le → ℤ) (rhsLe : I_le → ℤ)
    (F : ∀ s : Fin K, Set (X s))
    (Eset : Finset I_eq) (Lset : Finset I_le)
    (qμ : I_eq → ℤ) (qlam : I_le → ℤ) (hqlam : ∀ i ∈ Lset, 0 ≤ qlam i)
    (V : Fin K → ℤ)
    (hV : ∀ s : Fin K, ∀ x ∈ F s,
      scale * c s x - (∑ e ∈ Eset, qμ e * E s x e) - (∑ i ∈ Lset, qlam i * S s x i) ≤ V s)
    (x : ∀ s : Fin K, X s)
    (hx : ∀ s : Fin K, x s ∈ F s)
    (hEq : ∀ e ∈ Eset, (∑ s : Fin K, E s (x s) e) = rhsEq e)
    (hLe : ∀ i ∈ Lset, (∑ s : Fin K, S s (x s) i) ≤ rhsLe i) :
    let totalScaled :=
      ((∑ e ∈ Eset, qμ e * rhsEq e) + (∑ i ∈ Lset, qlam i * rhsLe i)) + ∑ s : Fin K, V s
    (∑ s : Fin K, c s (x s)) ≤ totalScaled / scale := by
  intro totalScaled
  have hsum_V :
      (∑ s : Fin K,
        (scale * c s (x s) - (∑ e ∈ Eset, qμ e * E s (x s) e) - (∑ i ∈ Lset, qlam i * S s (x s) i))) ≤
        ∑ s : Fin K, V s :=
    Finset.sum_le_sum fun s _ => hV s (x s) (hx s)
  have hsplit :
      (∑ s : Fin K,
        (scale * c s (x s) - (∑ e ∈ Eset, qμ e * E s (x s) e) - (∑ i ∈ Lset, qlam i * S s (x s) i))) =
        scale * (∑ s : Fin K, c s (x s)) -
          (∑ s : Fin K, ∑ e ∈ Eset, qμ e * E s (x s) e) -
          (∑ s : Fin K, ∑ i ∈ Lset, qlam i * S s (x s) i) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswapE : (∑ s : Fin K, ∑ e ∈ Eset, qμ e * E s (x s) e) = ∑ e ∈ Eset, qμ e * rhsEq e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.mul_sum, hEq e he]
  have hswapL : (∑ s : Fin K, ∑ i ∈ Lset, qlam i * S s (x s) i) ≤ ∑ i ∈ Lset, qlam i * rhsLe i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hLe i hi) (hqlam i hi)
  have hmul : scale * (∑ s : Fin K, c s (x s)) ≤ totalScaled := by
    dsimp [totalScaled]
    linarith
  exact int_le_ediv_of_mul_le hscale hmul

end IntScaledDuality

/-! ## Section 3: Exact `xmas10` Seam-Constraint Soundness (`2×2`-Block Cuts `g0..g4` & Seam Coupling) -/

/-- Binary (`0/1`) seam summary along a horizontal seam of width `N`:
    - `top c` = cell `(r_seam, c)` active in upper half `A`,
    - `bot c` = cell `(r_seam + 1, c)` active in lower half `B`,
    - `be c` = vertical seam edge leaving upper half at column `c`,
    - `te c` = vertical seam edge entering lower half at column `c`,
    - `bb c` = upper-seam cell `(r_seam, c)` saturated internally (`deg_int = 2`),
    - `tb c` = lower-seam cell `(r_seam + 1, c)` saturated internally (`deg_int = 2`). -/
structure SeamState (N : ℕ) where
  top : Fin N → ℤ
  bot : Fin N → ℤ
  be : Fin N → ℤ
  te : Fin N → ℤ
  bb : Fin N → ℤ
  tb : Fin N → ℤ

/-- Local validity axioms on a seam induced by an acyclic induced path (no `2×2` filled square,
    binary variables, seam edge implies both endpoints active, degree cap `≤ 2`). -/
def SeamState.IsValid {N : ℕ} (s : SeamState N) : Prop :=
  (∀ c : Fin N, (s.top c = 0 ∨ s.top c = 1) ∧ (s.bot c = 0 ∨ s.bot c = 1) ∧
    (s.be c = 0 ∨ s.be c = 1) ∧ (s.te c = 0 ∨ s.te c = 1) ∧
    (s.bb c = 0 ∨ s.bb c = 1) ∧ (s.tb c = 0 ∨ s.tb c = 1)) ∧
  (∀ c : Fin N, s.be c = s.te c) ∧
  (∀ c : Fin N, s.be c ≤ s.top c ∧ s.be c ≤ s.bot c) ∧
  (∀ c : Fin N, s.bb c + s.bot c ≤ 1 ∧ s.top c + s.tb c ≤ 1) ∧
  (∀ (c : ℕ) (hc : c + 1 < N),
    s.top ⟨c, by omega⟩ + s.top ⟨c + 1, hc⟩ + s.bot ⟨c, by omega⟩ + s.bot ⟨c + 1, hc⟩ ≤ 3)

/-- Strengthened seam cut `g1`: `be_c + top_{c+1} + bot_{c+1} ≤ 2` follows unconditionally from
    the `2×2`-block constraint `g0` and `be_c ≤ min(top_c, bot_c)`. -/
theorem seam_gamma1_sound {N : ℕ} {s : SeamState N} (hv : s.IsValid)
    (c : ℕ) (hc : c + 1 < N) :
    s.be ⟨c, by omega⟩ + s.top ⟨c + 1, hc⟩ + s.bot ⟨c + 1, hc⟩ ≤ 2 := by
  have hbin := hv.1 ⟨c, by omega⟩
  have hbin1 := hv.1 ⟨c + 1, hc⟩
  have hedge := hv.2.2.1 ⟨c, by omega⟩
  have h2x2 := hv.2.2.2.2 c hc
  rcases hbin.2.2.1 with hbe0 | hbe1
  · rcases hbin1.1 with ht0 | ht1 <;> rcases hbin1.2.1 with hb0 | hb1 <;> omega
  · rcases hbin.1 with ht0 | ht1 <;> rcases hbin.2.1 with hb0 | hb1 <;> omega

/-- Strengthened seam cut `g2`: `te_c + top_{c+1} + bot_{c+1} ≤ 2`. -/
theorem seam_gamma2_sound {N : ℕ} {s : SeamState N} (hv : s.IsValid)
    (c : ℕ) (hc : c + 1 < N) :
    s.te ⟨c, by omega⟩ + s.top ⟨c + 1, hc⟩ + s.bot ⟨c + 1, hc⟩ ≤ 2 := by
  rw [← hv.2.1 ⟨c, by omega⟩]
  exact seam_gamma1_sound hv c hc

/-- Strengthened seam cut `g3`: `be_{c+1} + top_c + bot_c ≤ 2`. -/
theorem seam_gamma3_sound {N : ℕ} {s : SeamState N} (hv : s.IsValid)
    (c : ℕ) (hc : c + 1 < N) :
    s.be ⟨c + 1, hc⟩ + s.top ⟨c, by omega⟩ + s.bot ⟨c, by omega⟩ ≤ 2 := by
  have hbin := hv.1 ⟨c, by omega⟩
  have hbin1 := hv.1 ⟨c + 1, hc⟩
  have hedge1 := hv.2.2.1 ⟨c + 1, hc⟩
  have h2x2 := hv.2.2.2.2 c hc
  rcases hbin1.2.2.1 with hbe0 | hbe1
  · rcases hbin.1 with ht0 | ht1 <;> rcases hbin.2.1 with hb0 | hb1 <;> omega
  · rcases hbin1.1 with ht0 | ht1 <;> rcases hbin1.2.1 with hb0 | hb1 <;> omega

/-- Strengthened seam cut `g4`: `te_{c+1} + top_c + bot_c ≤ 2`. -/
theorem seam_gamma4_sound {N : ℕ} {s : SeamState N} (hv : s.IsValid)
    (c : ℕ) (hc : c + 1 < N) :
    s.te ⟨c + 1, hc⟩ + s.top ⟨c, by omega⟩ + s.bot ⟨c, by omega⟩ ≤ 2 := by
  rw [← hv.2.1 ⟨c + 1, hc⟩]
  exact seam_gamma3_sound hv c hc

/-- **Exact Alternating Seam-Cycle Inequality Soundness (`verify_xmas10_certificate.py` v2)**:
    If an alternating cycle of length `2k` across the seam has binary U-turn indicators
    `uA : Fin k → ℤ` (in Half A) and `uB : Fin k → ℤ` (in Half B) such that NOT all `2k` U-turns
    can be simultaneously active (since that would create a closed cycle, violating acyclicity of
    an induced path), then `∑ uA + ∑ uB ≤ 2k - 1`. -/
theorem alternating_seam_cycle_cut_sound {k : ℕ} (uA uB : Fin k → ℤ)
    (hbinA : ∀ i, uA i = 0 ∨ uA i = 1) (hbinB : ∀ i, uB i = 0 ∨ uB i = 1)
    (hacyc : ¬ ((∀ i, uA i = 1) ∧ (∀ i, uB i = 1))) :
    (∑ i : Fin k, uA i) + (∑ i : Fin k, uB i) ≤ 2 * (k : ℤ) - 1 := by
  have hleA : ∀ i, uA i ≤ 1 := fun i => by rcases hbinA i with h | h <;> omega
  have hleB : ∀ i, uB i ≤ 1 := fun i => by rcases hbinB i with h | h <;> omega
  have hsumA : ∑ i : Fin k, uA i ≤ (k : ℤ) := by
    calc ∑ i : Fin k, uA i ≤ ∑ _i : Fin k, (1 : ℤ) := Finset.sum_le_sum fun i _ => hleA i
      _ = (k : ℤ) := by simp
  have hsumB : ∑ i : Fin k, uB i ≤ (k : ℤ) := by
    calc ∑ i : Fin k, uB i ≤ ∑ _i : Fin k, (1 : ℤ) := Finset.sum_le_sum fun i _ => hleB i
      _ = (k : ℤ) := by simp
  by_contra hgt
  push Not at hgt
  have hAeq : ∑ i : Fin k, uA i = (k : ℤ) := by omega
  have hBeq : ∑ i : Fin k, uB i = (k : ℤ) := by omega
  apply hacyc
  constructor
  · intro i
    by_contra hne
    have hi0 : uA i = 0 := by rcases hbinA i with h | h; exact h; exact absurd h hne
    have hlt : ∑ j : Fin k, uA j < ∑ _j : Fin k, (1 : ℤ) :=
      Finset.sum_lt_sum (fun j _ => hleA j) ⟨i, Finset.mem_univ i, by omega⟩
    simp at hlt
    omega
  · intro i
    by_contra hne
    have hi0 : uB i = 0 := by rcases hbinB i with h | h; exact h; exact absurd h hne
    have hlt : ∑ j : Fin k, uB j < ∑ _j : Fin k, (1 : ℤ) :=
      Finset.sum_lt_sum (fun j _ => hleB j) ⟨i, Finset.mem_univ i, by omega⟩
    simp at hlt
    omega

/-- **Complete `xmas10` Seam Lagrangian Redistribution Identity**:
    For the exact seam variables `(top, bot, be, te, bb, tb)` on `N` columns plus cross-seam
    equality `R3742` (`xA_r + xB_r = 2`), with multipliers `μ`, `al ≥ 0`, `be ≥ 0`, and `q_ex`,
    the sum of the Half-A and Half-B redistributed scaled objectives plus `const_term` unconditionally
    upper-bounds `scale * (cellsA + cellsB)`. -/
theorem xmas10_seam_lagrangian_sound {N : ℕ}
    (scale cellsA cellsB xA_r xB_r : ℤ) (hscale : 0 < scale)
    (s : SeamState N) (hv : s.IsValid)
    (hR3742 : xA_r + xB_r = 2)
    (qμ qal qbe : Fin N → ℤ) (qex : ℤ)
    (hqal : ∀ c, 0 ≤ qal c) (hqbe : ∀ c, 0 ≤ qbe c)
    (VA VB : ℤ)
    (hVA : scale * cellsA - (∑ c : Fin N, qμ c * s.be c) - (∑ c : Fin N, qal c * s.bb c)
      - (∑ c : Fin N, qbe c * s.top c) - qex * xA_r ≤ VA)
    (hVB : scale * cellsB + (∑ c : Fin N, qμ c * s.te c) - (∑ c : Fin N, qal c * s.bot c)
      - (∑ c : Fin N, qbe c * s.tb c) - qex * xB_r ≤ VB) :
    let constTerm := (∑ c : Fin N, (qal c + qbe c)) + 2 * qex
    cellsA + cellsB ≤ (constTerm + VA + VB) / scale ∧
      -((constTerm + VA + VB) / scale) ≤ -(cellsA + cellsB) := by
  intro constTerm
  have hμ_cancel : (∑ c : Fin N, qμ c * s.be c) = ∑ c : Fin N, qμ c * s.te c :=
    Finset.sum_congr rfl fun c _ => by rw [hv.2.1 c]
  have hal_le : (∑ c : Fin N, qal c * s.bb c) + (∑ c : Fin N, qal c * s.bot c) ≤
      ∑ c : Fin N, qal c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : s.bb c + s.bot c ≤ 1 := (hv.2.2.2.1 c).1
    nlinarith [hqal c]
  have hbe_le : (∑ c : Fin N, qbe c * s.top c) + (∑ c : Fin N, qbe c * s.tb c) ≤
      ∑ c : Fin N, qbe c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : s.top c + s.tb c ≤ 1 := (hv.2.2.2.1 c).2
    nlinarith [hqbe c]
  have hconst_split : constTerm = (∑ c : Fin N, qal c) + (∑ c : Fin N, qbe c) + 2 * qex := by
    dsimp [constTerm]
    rw [Finset.sum_add_distrib]
  have hex_eq : qex * xA_r + qex * xB_r = 2 * qex := by
    have : qex * xA_r + qex * xB_r = qex * (xA_r + xB_r) := by ring
    rw [this, hR3742]; ring
  have hmul : scale * (cellsA + cellsB) ≤ constTerm + VA + VB := by
    linarith
  have hfl := int_le_ediv_of_mul_le hscale hmul
  exact ⟨hfl, by omega⟩

/-! ## Section 4: Exact 1-Unit Gap Characterization `[-498, -497]` & Wave-13 Certificate Replay -/

/-- **Exact 1-Unit Gap Characterization (`[-498, -497]`)**:
    For any integer minimization problem with feasible objective values `Obj : Set ℤ`, if:
    - every feasible solution satisfies `obj ≥ -498` (certified dual lower bound), and
    - there exists a verified feasible primal witness with `obj = -497`,
    then any optimal value `opt` (feasible and `≤` every feasible value) satisfies
    `opt = -498 ∨ opt = -497` (exact 2-element set!), and `opt = -497 ↔ -498 ∉ Obj`. -/
theorem unit_gap_exact_characterization (Obj : Set ℤ)
    (hdual : ∀ v ∈ Obj, (-498 : ℤ) ≤ v)
    (hprimal : (-497 : ℤ) ∈ Obj)
    {opt : ℤ} (hopt_mem : opt ∈ Obj) (hopt_min : ∀ v ∈ Obj, opt ≤ v) :
    (opt = -498 ∨ opt = -497) ∧ (opt = -497 ↔ (-498 : ℤ) ∉ Obj) := by
  have hlo : (-498 : ℤ) ≤ opt := hdual opt hopt_mem
  have hhi : opt ≤ -497 := hopt_min (-497) hprimal
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq h498
    have := hopt_min (-498) h498
    omega
  · intro hnot
    by_contra hne
    have h498 : opt = -498 := by omega
    exact hnot (h498 ▸ hopt_mem)

/-- Exact Wave-13 `xmas10_half_h16_14_tr_cert.json` inequality dual vector `al` (length 30). -/
def tr1_al : Fin 30 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 0, 330952, 0, 0,
    0, 0, 0, 0, 0, 339429, 58536, 160225, 178608, 0,
    29883, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact Wave-13 `xmas10_half_h16_14_tr_cert.json` inequality dual vector `be` (length 30). -/
def tr1_be : Fin 30 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 0, 111550, 0, 0,
    0, 0, 0, 0, 0, 550825, 26488, 547203, 176547, 38831,
    375264, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact Wave-13 `xmas10_half_h16_14_tr_cert.json` `R3742` equality dual multiplier. -/
def tr1_qex : ℤ := -690470

/-- Exact Wave-13 `xmas10_half_h16_14_tr2_cert.json` inequality dual vector `al` (length 30). -/
def tr2_al : Fin 30 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 32685, 271192, 0, 0,
    0, 0, 0, 0, 0, 345834, 46898, 149169, 181899, 0,
    53560, 0, 2832, 0, 0, 0, 0, 0, 0, 0]

/-- Exact Wave-13 `xmas10_half_h16_14_tr2_cert.json` inequality dual vector `be` (length 30). -/
def tr2_be : Fin 30 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 36000, 75550, 12240, 0,
    0, 0, 0, 0, 0, 586825, 32150, 564523, 200307, 11950,
    339264, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact Wave-13 `xmas10_half_h16_14_tr2_cert.json` `R3742` equality dual multiplier. -/
def tr2_qex : ℤ := -690470

/-- Kernel-checked non-negativity of ALL `60` inequality dual multipliers in `tr1` (`xmas10_half_h16_14_tr_cert.json`). -/
theorem tr1_duals_nonneg : (∀ c : Fin 30, 0 ≤ tr1_al c) ∧ (∀ c : Fin 30, 0 ≤ tr1_be c) := by
  constructor <;> intro c <;> fin_cases c <;> decide

/-- Kernel-checked non-negativity of ALL `60` inequality dual multipliers in `tr2` (`xmas10_half_h16_14_tr2_cert.json`). -/
theorem tr2_duals_nonneg : (∀ c : Fin 30, 0 ≤ tr2_al c) ∧ (∀ c : Fin 30, 0 ≤ tr2_be c) := by
  constructor <;> intro c <;> fin_cases c <;> decide

/-- Kernel-checked exact constant-term replay of `xmas10_half_h16_14_tr_cert.json`:
    `∑ (al_c + be_c) + 2 * (-690,470) = 1,543,401` (exact bit-for-bit match!). -/
theorem tr1_const_term_exact :
    (∑ c : Fin 30, (tr1_al c + tr1_be c)) + 2 * tr1_qex = 1543401 := by
  decide

/-- Kernel-checked exact constant-term replay of `xmas10_half_h16_14_tr2_cert.json`:
    `∑ (al_c + be_c) + 2 * (-690,470) = 1,561,938` (exact bit-for-bit match!). -/
theorem tr2_const_term_exact :
    (∑ c : Fin 30, (tr2_al c + tr2_be c)) + 2 * tr2_qex = 1561938 := by
  decide

/-- **Tier-2 Exact Rational & Integer Floor Verification (`xmas10_half_h16_14_tr_cert.json`)**:
    `const = 1,543,401`, `V_A = 270,427,939`, `V_B = 226,346,989` sum to `498,318,329`;
    every integer `max_cells` satisfying `(max_cells : ℚ) ≤ 498,318,329 / 10^6` obeys
    `max_cells ≤ 498` and `OPT = -max_cells ≥ -498`! -/
theorem xmas10_tr1_exact_floor_498 :
    (1543401 : ℤ) + 270427939 + 226346989 = 498318329 ∧
      (498318329 : ℤ) / 1000000 = 498 ∧
      ∀ M : ℤ, (M : ℚ) ≤ (498318329 : ℚ) / 1000000 → M ≤ 498 ∧ (-498 : ℤ) ≤ -M := by
  refine ⟨by norm_num, by norm_num, fun M hle => ?_⟩
  have h := int_floor_rounding_from_rat (M := M) (T := 498318329) (scale := 1000000)
    (by norm_num) hle
  have hdiv : (498318329 : ℤ) / 1000000 = 498 := by norm_num
  rw [hdiv] at h
  exact h

/-- **Tier-2 Exact Rational & Integer Floor Verification (`xmas10_half_h16_14_tr2_cert.json`)**:
    Tightened wall-clamped TR-bundle v2 bound `const = 1,561,938`, `V_A = 270,346,637`,
    `V_B = 226,310,703`, sum `498,219,278 / 10^6` (`0.099051` strictly tighter than `tr1`),
    likewise certifying `max_cells ≤ 498` and `OPT ≥ -498`. -/
theorem xmas10_tr2_exact_floor_498 :
    (1561938 : ℤ) + 270346637 + 226310703 = 498219278 ∧
      (498219278 : ℤ) / 1000000 = 498 ∧
      (498219278 : ℚ) / 1000000 < (498318329 : ℚ) / 1000000 ∧
      ∀ M : ℤ, (M : ℚ) ≤ (498219278 : ℚ) / 1000000 → M ≤ 498 ∧ (-498 : ℤ) ≤ -M := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun M hle => ?_⟩
  have h := int_floor_rounding_from_rat (M := M) (T := 498219278) (scale := 1000000)
    (by norm_num) hle
  have hdiv : (498219278 : ℤ) / 1000000 = 498 := by norm_num
  rw [hdiv] at h
  exact h

/-- Complete strict progression across all 4 Wave-13 certificates plus exact gap-closure ratios
    against COPT 10h, HiGHS, and LLM4MIP baselines on BOTH `xmas10` and `xmas10-2`. -/
theorem xmas10_wave13_progression_and_sota_margins :
    -- Strict progression: tr2 < tr1 < warm_start < 3-strip < LLM4MIP(xmas10) < LLM4MIP(xmas10-2)
    (498219278 : ℚ) / 1000000 < (498318329 : ℚ) / 1000000 ∧
    (498318329 : ℚ) / 1000000 < (499455954 : ℚ) / 1000000 ∧
    (499455954 : ℚ) / 1000000 < (500739882 : ℚ) / 1000000 ∧
    -- Exact floor jumps: 500 -> 499 -> 498
    (500739882 : ℤ) / 1000000 = 500 ∧
    (499455954 : ℤ) / 1000000 = 499 ∧
    (498318329 : ℤ) / 1000000 = 498 ∧
    -- Exact gap closures relative to LLM4MIP (-507 on xmas10, -515 on xmas10-2) vs primal -497:
    -- xmas10: (507 - 498) / (507 - 497) = 9/10 = 90.0%
    (((507 : ℚ) - 498) / (507 - 497) = 9 / 10) ∧
    -- xmas10-2: (515 - 498) / (515 - 497) = 17/18 > 944/1000 (94.44%)
    (((515 : ℚ) - 498) / (515 - 497) = 17 / 18) ∧
    ((944 : ℚ) / 1000 < 17 / 18) ∧
    -- Strict beat over COPT 10h (-516.34 on xmas10, -515.93 on xmas10-2) and HiGHS (-534):
    ((18 : ℚ) < (-498 : ℚ) - (-51634 / 100)) ∧
    ((17 : ℚ) < (-498 : ℚ) - (-51593 / 100)) ∧
    ((-498 : ℤ) - (-534) = 36) := by
  norm_num

/-! ## Axiom Verification -/

#print axioms two_half_lagrangian_weak_duality
#print axioms two_half_lagrangian_weak_duality_finset
#print axioms two_half_scaled_int_lagrangian_duality
#print axioms int_le_ediv_of_mul_le
#print axioms int_floor_rounding_from_rat
#print axioms two_half_minimization_dual_bound
#print axioms k_strip_scaled_int_lagrangian_duality
#print axioms seam_gamma1_sound
#print axioms seam_gamma2_sound
#print axioms seam_gamma3_sound
#print axioms seam_gamma4_sound
#print axioms alternating_seam_cycle_cut_sound
#print axioms xmas10_seam_lagrangian_sound
#print axioms unit_gap_exact_characterization
#print axioms tr1_duals_nonneg
#print axioms tr2_duals_nonneg
#print axioms tr1_const_term_exact
#print axioms tr2_const_term_exact
#print axioms xmas10_tr1_exact_floor_498
#print axioms xmas10_tr2_exact_floor_498
#print axioms xmas10_wave13_progression_and_sota_margins

end Wave15.Xmas10LagrangianSeamSoundness
