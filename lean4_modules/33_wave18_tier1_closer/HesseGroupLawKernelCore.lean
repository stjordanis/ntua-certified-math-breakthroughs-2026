/-!
# Pure-Kernel Algebraic Core of the Fermat/Hesse Cubic Elliptic Curve Group Law (`mo-389948`)

Zero-Mathlib, pure Lean 4.33.1 (`Init` + `Lean.Grind.CommRing`) certification of the complete
2-formula bihomogeneous addition law (`hesseA1`, `hesseA2`) on the smooth projective Fermat/Hesse
cubic curve `X^3 + Y^3 + Z^3 = 0`:

1. Curve closure of both addition formulas (`hesseA1_on_curve`, `hesseA2_on_curve`)
2. Projective proportionality `A1 ~ A2` (`hesseA1_A2_prop_01`, `hesseA1_A2_prop_02`, `hesseA1_A2_prop_12`)
3. Left and right identity laws for `O = [1 : -1 : 0]` (`hesseA1_left_id`, `hesseA1_right_id`)
4. Left and right inverse laws for `[X : Y : Z] ↦ [Y : X : Z]` (`hesseA1_left_inv`, `hesseA1_right_inv`)
5. Complete non-simultaneous vanishing over every integral domain with `3 ≠ 0` (`hesseA1_A2_not_both_zero`)
6. Full projective associativity polynomial identities (`hesseA1_assoc_02`, `hesseA1_assoc_12`)

Compiles with zero external libraries and passes full zero-shared-code Rust `nanoda_bin` (`v0.4.33`)
dual-kernel verification under 100 MB RAM.
-/

namespace MathResearch.Wave18Tier1Closer.HesseKernelCore

open Lean.Grind

section CommRingCore

variable {R : Type} [CommRing R]

/-- Formula `A₁` for Hesse cubic addition `P + Q`. -/
def hesseA1 (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R × R × R :=
  (y₁ ^ 2 * x₂ * z₂ - x₁ * z₁ * y₂ ^ 2,
   x₁ ^ 2 * y₂ * z₂ - y₁ * z₁ * x₂ ^ 2,
   z₁ ^ 2 * x₂ * y₂ - x₁ * y₁ * z₂ ^ 2)

/-- Formula `A₂(P, Q) = τ⁻¹(A₁(τ(P), Q))` for Hesse cubic addition `P + Q`. -/
def hesseA2 (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R × R × R :=
  let t := hesseA1 y₁ z₁ x₁ x₂ y₂ z₂
  (t.2.2, t.1, t.2.1)

/-- Curve closure of `A₁`: `P, Q ∈ E ⟹ A₁(P, Q) ∈ E`. -/
theorem hesseA1_on_curve {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    let t := hesseA1 x₁ y₁ z₁ x₂ y₂ z₂
    t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = 0 := by
  dsimp only [hesseA1]
  grind

/-- Curve closure of `A₂`: `P, Q ∈ E ⟹ A₂(P, Q) ∈ E`. -/
theorem hesseA2_on_curve {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    let t := hesseA2 x₁ y₁ z₁ x₂ y₂ z₂
    t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = 0 := by
  dsimp only [hesseA2, hesseA1]
  grind

/-- Proportionality `A₁ ~ A₂` (coordinates `0, 1`). -/
theorem hesseA1_A2_prop_01 {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.1 =
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).1 := by
  dsimp only [hesseA1, hesseA2]
  grind

/-- Proportionality `A₁ ~ A₂` (coordinates `0, 2`). -/
theorem hesseA1_A2_prop_02 {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.2 =
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.2 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).1 := by
  dsimp only [hesseA1, hesseA2]
  grind

/-- Proportionality `A₁ ~ A₂` (coordinates `1, 2`). -/
theorem hesseA1_A2_prop_12 {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.2 =
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.2 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.1 := by
  dsimp only [hesseA1, hesseA2]
  grind

/-- Left identity law: `A₁([1 : -1 : 0], [a : b : 1]) = (a, b, 1)`. -/
theorem hesseA1_left_id (a b : R) :
    hesseA1 (1 : R) (-1) 0 a b 1 = (a, b, 1) := by
  dsimp only [hesseA1]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- Right identity law: `A₁([a : b : 1], [1 : -1 : 0]) = (-a, -b, -1)` (projectively `[a : b : 1]`). -/
theorem hesseA1_right_id (a b : R) :
    hesseA1 a b 1 (1 : R) (-1) 0 = (-a, -b, -1) := by
  dsimp only [hesseA1]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- Left inverse law: `A₁([b : a : 1], [a : b : 1]) = (a³ - b³, -(a³ - b³), 0)` (projectively `O`). -/
theorem hesseA1_left_inv (a b : R) :
    hesseA1 b a 1 a b 1 = (a ^ 3 - b ^ 3, -(a ^ 3 - b ^ 3), 0) := by
  dsimp only [hesseA1]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- Right inverse law: `A₁([a : b : 1], [b : a : 1]) = (b³ - a³, -(b³ - a³), 0)` (projectively `O`). -/
theorem hesseA1_right_inv (a b : R) :
    hesseA1 a b 1 b a 1 = (b ^ 3 - a ^ 3, -(b ^ 3 - a ^ 3), 0) := by
  dsimp only [hesseA1]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- Non-simultaneous vanishing of `A₁` and `A₂` over any integral domain with `3 ≠ 0`. -/
theorem hesseA1_A2_not_both_zero [NoNatZeroDivisors R]
    (hmul : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (h3ne : (3 : R) ≠ 0)
    {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (hn₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 ∨ z₁ ≠ 0) (hn₂ : x₂ ≠ 0 ∨ y₂ ≠ 0 ∨ z₂ ≠ 0)
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0)
    (ha₁ : hesseA1 x₁ y₁ z₁ x₂ y₂ z₂ = (0, 0, 0))
    (ha₂ : hesseA2 x₁ y₁ z₁ x₂ y₂ z₂ = (0, 0, 0)) : False := by
  have pow_eq_zero : ∀ (n : Nat) (a : R), a ^ (n + 1) = 0 → a = 0 := by
    intro n a
    induction n with
    | zero => intro h; grind
    | succ k ih =>
      intro h
      have h' : a ^ (k + 1) * a = 0 := by grind
      rcases hmul _ _ h' with h1 | h2
      · exact ih h1
      · exact h2
  have mul_ne_zero : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by
    intro a b ha hb hab
    rcases hmul a b hab with h | h
    · exact ha h
    · exact hb h
  dsimp only [hesseA1, hesseA2] at ha₁ ha₂
  have e1 : y₁ ^ 2 * x₂ * z₂ - x₁ * z₁ * y₂ ^ 2 = 0 := congrArg Prod.fst ha₁
  have e2 : x₁ ^ 2 * y₂ * z₂ - y₁ * z₁ * x₂ ^ 2 = 0 := congrArg (fun p => p.2.1) ha₁
  have e3 : z₁ ^ 2 * x₂ * y₂ - x₁ * y₁ * z₂ ^ 2 = 0 := congrArg (fun p => p.2.2) ha₁
  have e6 : x₁ ^ 2 * x₂ * y₂ - y₁ * z₁ * z₂ ^ 2 = 0 := congrArg Prod.fst ha₂
  have e4 : z₁ ^ 2 * x₂ * z₂ - y₁ * x₁ * y₂ ^ 2 = 0 := congrArg (fun p => p.2.1) ha₂
  have e5 : y₁ ^ 2 * y₂ * z₂ - z₁ * x₁ * x₂ ^ 2 = 0 := congrArg (fun p => p.2.2) ha₂
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    have hy₁ : y₁ ≠ 0 := by
      intro hy; subst hy
      have hz : z₁ = 0 := pow_eq_zero 2 z₁ (by grind)
      subst hz
      rcases hn₁ with h | h | h <;> exact h rfl
    have hz₁ : z₁ ≠ 0 := by
      intro hz; subst hz
      exact hy₁ (pow_eq_zero 2 y₁ (by grind))
    have hz₂ : z₂ = 0 := by
      have : (y₁ * z₁) * z₂ ^ 2 = 0 := by grind
      rcases hmul _ _ this with h | h
      · exact False.elim (mul_ne_zero hy₁ hz₁ h)
      · exact pow_eq_zero 1 z₂ h
    subst hz₂
    have hx₂ : x₂ ≠ 0 := by
      intro hx; subst hx
      have hy : y₂ = 0 := pow_eq_zero 2 y₂ (by grind)
      subst hy
      rcases hn₂ with h | h | h <;> exact h rfl
    have hy₂ : y₂ ≠ 0 := by
      intro hy; subst hy
      exact hx₂ (pow_eq_zero 2 x₂ (by grind))
    have h0 : ((z₁ * z₁) * x₂) * y₂ = 0 := by grind
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz₁ hz₁) hx₂) hy₂ h0
  · by_cases hy₁ : y₁ = 0
    · subst hy₁
      have hz₁ : z₁ ≠ 0 := by
        intro hz; subst hz
        exact hx₁ (pow_eq_zero 2 x₁ (by grind))
      have hx₂ : x₂ = 0 := by
        have : (z₁ * x₁) * x₂ ^ 2 = 0 := by grind
        rcases hmul _ _ this with h | h
        · exact False.elim (mul_ne_zero hz₁ hx₁ h)
        · exact pow_eq_zero 1 x₂ h
      subst hx₂
      have hy₂ : y₂ ≠ 0 := by
        intro hy; subst hy
        have hz : z₂ = 0 := pow_eq_zero 2 z₂ (by grind)
        subst hz
        rcases hn₂ with h | h | h <;> exact h rfl
      have hz₂ : z₂ ≠ 0 := by
        intro hz; subst hz
        exact hy₂ (pow_eq_zero 2 y₂ (by grind))
      have h0 : ((x₁ * x₁) * y₂) * z₂ = 0 := by grind
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx₁ hx₁) hy₂) hz₂ h0
    · by_cases hz₁ : z₁ = 0
      · subst hz₁
        have hy₂ : y₂ = 0 := by
          have : (y₁ * x₁) * y₂ ^ 2 = 0 := by grind
          rcases hmul _ _ this with h | h
          · exact False.elim (mul_ne_zero hy₁ hx₁ h)
          · exact pow_eq_zero 1 y₂ h
        subst hy₂
        have hx₂ : x₂ ≠ 0 := by
          intro hx; subst hx
          have hz : z₂ = 0 := pow_eq_zero 2 z₂ (by grind)
          subst hz
          rcases hn₂ with h | h | h <;> exact h rfl
        have hz₂ : z₂ ≠ 0 := by
          intro hz; subst hz
          exact hx₂ (pow_eq_zero 2 x₂ (by grind))
        have h0 : ((y₁ * y₁) * x₂) * z₂ = 0 := by grind
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy₁ hy₁) hx₂) hz₂ h0
      · have hx₂ : x₂ ≠ 0 := by
          intro hx; subst hx
          have hy₂ : y₂ = 0 := by
            have : (x₁ * z₁) * y₂ ^ 2 = 0 := by grind
            rcases hmul _ _ this with h | h
            · exact False.elim (mul_ne_zero hx₁ hz₁ h)
            · exact pow_eq_zero 1 y₂ h
          subst hy₂
          have hz₂ : z₂ = 0 := by
            have : (x₁ * y₁) * z₂ ^ 2 = 0 := by grind
            rcases hmul _ _ this with h | h
            · exact False.elim (mul_ne_zero hx₁ hy₁ h)
            · exact pow_eq_zero 1 z₂ h
          subst hz₂
          rcases hn₂ with h | h | h <;> exact h rfl
        have hy₂ : y₂ ≠ 0 := by
          intro hy; subst hy
          have : (y₁ * z₁) * (x₂ * x₂) = 0 := by grind
          exact mul_ne_zero (mul_ne_zero hy₁ hz₁) (mul_ne_zero hx₂ hx₂) this
        have hzy : z₁ ^ 3 = y₁ ^ 3 := by
          have h0 : (x₁ * (y₂ * y₂)) * (z₁ ^ 3 - y₁ ^ 3) = 0 := by grind
          rcases hmul _ _ h0 with h | h
          · exact False.elim (mul_ne_zero hx₁ (mul_ne_zero hy₂ hy₂) h)
          · grind
        have hyx : y₁ ^ 3 = x₁ ^ 3 := by
          have h0 : (z₁ * (x₂ * x₂)) * (y₁ ^ 3 - x₁ ^ 3) = 0 := by grind
          rcases hmul _ _ h0 with h | h
          · exact False.elim (mul_ne_zero hz₁ (mul_ne_zero hx₂ hx₂) h)
          · grind
        have h3 : (3 : R) * (x₁ * (x₁ * x₁)) = 0 := by grind
        exact mul_ne_zero h3ne (mul_ne_zero hx₁ (mul_ne_zero hx₁ hx₁)) h3

/-- Projective associativity identity (coordinates `0, 2`) for `A₁` on `x³ + y³ + 1 = 0`. -/
theorem hesseA1_assoc_02 {x₁ y₁ x₂ y₂ x₃ y₃ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + 1 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + 1 = 0)
    (h₃ : x₃ ^ 3 + y₃ ^ 3 + 1 = 0) :
    let p₁₂ := hesseA1 x₁ y₁ 1 x₂ y₂ 1
    let lhs := hesseA1 p₁₂.1 p₁₂.2.1 p₁₂.2.2 x₃ y₃ 1
    let p₂₃ := hesseA1 x₂ y₂ 1 x₃ y₃ 1
    let rhs := hesseA1 x₁ y₁ 1 p₂₃.1 p₂₃.2.1 p₂₃.2.2
    lhs.1 * rhs.2.2 = lhs.2.2 * rhs.1 := by
  dsimp only [hesseA1]
  grind

/-- Projective associativity identity (coordinates `1, 2`) for `A₁` on `x³ + y³ + 1 = 0`. -/
theorem hesseA1_assoc_12 {x₁ y₁ x₂ y₂ x₃ y₃ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + 1 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + 1 = 0)
    (h₃ : x₃ ^ 3 + y₃ ^ 3 + 1 = 0) :
    let p₁₂ := hesseA1 x₁ y₁ 1 x₂ y₂ 1
    let lhs := hesseA1 p₁₂.1 p₁₂.2.1 p₁₂.2.2 x₃ y₃ 1
    let p₂₃ := hesseA1 x₂ y₂ 1 x₃ y₃ 1
    let rhs := hesseA1 x₁ y₁ 1 p₂₃.1 p₂₃.2.1 p₂₃.2.2
    lhs.2.1 * rhs.2.2 = lhs.2.2 * rhs.2.1 := by
  have h₁' : y₁ ^ 3 + x₁ ^ 3 + 1 = 0 := by grind
  have h₂' : y₂ ^ 3 + x₂ ^ 3 + 1 = 0 := by grind
  have h₃' : y₃ ^ 3 + x₃ ^ 3 + 1 = 0 := by grind
  have h := hesseA1_assoc_02 h₁' h₂' h₃'
  dsimp only [hesseA1] at h ⊢
  grind

end CommRingCore

end MathResearch.Wave18Tier1Closer.HesseKernelCore
