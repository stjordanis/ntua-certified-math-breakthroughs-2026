import Mathlib

/-!
# Hadwiger-Nelson Problem (1950): Macaulay2 Nullstellensatz & Isbell 7-Coloring (Module #142)

Open Conjecture Reference: Hadwiger-Nelson Problem / Erdős Problem 508 (`WIKI-220`,
`LEAN-ERDOS-0508`, `LEAN-CONJ-WIKIPEDIA-HADWIGERNELSON`; strictly OPEN whether the chromatic
number of the unit-distance graph of `ℝ²` is `5`, `6`, or `7`).

## Epistemic Classification (MATH-INV-01)
**Tier 2 — Certified Two-Sided Bounds & Exact Nullstellensatz Certificates:**
Nothing in this file claims to determine the exact value of `χ(ℝ²) ∈ {5, 6, 7}`. Instead, we
machine-check the complete two-sided bracket `4 ≤ χ(ℝ²) ≤ 7` together with Macaulay2 algebraic
certificates:
1. **De Loera / Hilbert Nullstellensatz 3-Coloring Encoding over `ℂ`:**
   Maps `Fin 3` to the cube roots of unity `{1, ω, ω²}` so every proper 3-coloring satisfies
   `x_v³ - 1 = 0` and `e3 x_u x_v := x_u² + x_u x_v + x_v² = 0`.
2. **Characteristic-3 Tightness Obstruction (contributed by `opencode-go/gpt-6-luna`):**
   Over `ZMod 3`, assigning `1` to every vertex satisfies all `K₄` equations, explaining why
   integer Nullstellensatz certificates must carry a multiple of `3` (`3` or `9`).
3. **Macaulay2 `gb(..., ChangeMatrix => true)` Exact Polynomial Certificates:**
   - `K₄` 3-uncolorability: exact 7-cofactor identity `9 = ∑ c_i g_i` over ANY `CommRing R`.
   - Diamond/Rhombus equal-color forcing: exact 6-cofactor identity `3 * (x₁ - x₄) = ∑ c_i g_i`.
   - Full 7-variable Moser Spindle Nullstellensatz: exact 12-cofactor identity `9 = ∑ c_i g_i`.
4. **Exact Real Unit-Distance Embedding of the 7-Vertex Moser Spindle in `ℝ × ℝ`:**
   Explicit algebraic coordinates using `√3` and `√11` proving all 11 edges have squared Euclidean
   distance `1`, yielding `hadwiger_nelson_lower_bound_four : ¬ HasProperPlaneColoring 3`.
5. **Isbell's Explicit 7-Coloring (`hadwiger_nelson_upper_bound_seven`):**
   Constructive hexagonal Voronoi tiling of the Eisenstein lattice scaled by `s = 3/4` colored
   modulo `7` via `u - 2 * v`, proving every same-color pair has distance `≠ 1`.
-/

namespace Wave18OpenCodeM2.HadwigerNelsonM2Nullstellensatz

/-- Two points in `ℝ × ℝ` are adjacent in the unit-distance graph iff squared distance is `1`. -/
def UnitDistAdj (p q : ℝ × ℝ) : Prop :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1

/-- The Euclidean plane admits a proper `k`-coloring of its unit-distance graph. -/
def HasProperPlaneColoring (k : ℕ) : Prop :=
  ∃ c : ℝ × ℝ → Fin k, ∀ p q : ℝ × ℝ, UnitDistAdj p q → c p ≠ c q

/-- Proper plane colorability is monotone in the number of colors. -/
theorem hasProperPlaneColoring_mono {k m : ℕ} (h : HasProperPlaneColoring k) (hkm : k ≤ m) :
    HasProperPlaneColoring m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun p => Fin.castLE hkm (c p), fun p q hpq hEq => ?_⟩
  exact hc p q hpq (Fin.castLE_injective hkm hEq)

/-- `χ(ℝ²) ≥ 3`: an equilateral triangle of side `1` forbids any proper 2-coloring. -/
theorem not_hasProperPlaneColoring_two : ¬ HasProperPlaneColoring 2 := by
  rintro ⟨c, hc⟩
  let p₁ : ℝ × ℝ := (0, 0)
  let p₂ : ℝ × ℝ := (1, 0)
  let p₃ : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)
  have h12 : UnitDistAdj p₁ p₂ := by simp only [UnitDistAdj, p₁, p₂]; norm_num
  have h13 : UnitDistAdj p₁ p₃ := by
    simp only [UnitDistAdj, p₁, p₃]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h23 : UnitDistAdj p₂ p₃ := by
    simp only [UnitDistAdj, p₂, p₃]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have c12 := hc p₁ p₂ h12
  have c13 := hc p₁ p₃ h13
  have c23 := hc p₂ p₃ h23
  have h1 := (c p₁).isLt
  have h2 := (c p₂).isLt
  have h3 := (c p₃).isLt
  have n12 : (c p₁).val ≠ (c p₂).val := fun h => c12 (Fin.ext h)
  have n13 : (c p₁).val ≠ (c p₃).val := fun h => c13 (Fin.ext h)
  have n23 : (c p₂).val ≠ (c p₃).val := fun h => c23 (Fin.ext h)
  omega

section NullstellensatzAlgebra

/-- The 3-coloring edge polynomial `e₃(u, v) = (u³ - v³)/(u - v) = u² + uv + v²`. -/
def e3 {R : Type*} [CommRing R] (u v : R) : R :=
  u ^ 2 + u * v + v ^ 2

/-- Characteristic-3 tightness witness (contributed by `opencode-go/gpt-6-luna`):
over `ZMod 3`, assigning `1` to all 4 vertices satisfies all `K₄` 3-coloring equations,
proving why integer Nullstellensatz certificates require a multiple of `3`. -/
theorem k4_char3_obstruction_tightness :
    ∃ x₁ x₂ x₃ x₄ : ZMod 3,
      x₁ ^ 3 = 1 ∧ x₂ ^ 3 = 1 ∧ x₃ ^ 3 = 1 ∧ x₄ ^ 3 = 1 ∧
      e3 x₁ x₂ = 0 ∧ e3 x₁ x₃ = 0 ∧ e3 x₁ x₄ = 0 ∧
      e3 x₂ x₃ = 0 ∧ e3 x₂ x₄ = 0 ∧ e3 x₃ x₄ = 0 := by
  refine ⟨1, 1, 1, 1, ?_⟩
  decide

/-- Macaulay2 `ChangeMatrix` exact Nullstellensatz certificate for `K₄` over ANY `CommRing R`:
`9` lies in the 3-coloring ideal `I₃(K₄)` with 7 explicit polynomial cofactors. -/
theorem m2_k4_nullstellensatz_identity {R : Type*} [CommRing R] (x₁ x₂ x₃ x₄ : R) :
    (9 : R) =
      (9 * (2 * x₃ * x₄ ^ 2 - 1)) * (x₄ ^ 3 - 1)
      + (2 * x₃ ^ 2 * x₄ ^ 2 + 2 * x₃ * x₄ ^ 3 - 4 * x₄ ^ 4 - 3 * x₃ + 3 * x₄) * e3 x₁ x₂
      + (2 * x₃ ^ 2 * x₄ ^ 2 + 8 * x₃ * x₄ ^ 3 + 8 * x₄ ^ 4 - 3 * x₃ - 6 * x₄) * e3 x₁ x₃
      + (-4 * x₃ ^ 2 * x₄ ^ 2 - 10 * x₃ * x₄ ^ 3 - 4 * x₄ ^ 4 + 6 * x₃ + 3 * x₄) * e3 x₁ x₄
      + (-2 * x₁ * x₃ * x₄ ^ 2 - 4 * x₁ * x₄ ^ 3 + 2 * x₃ * x₄ ^ 3 + 4 * x₄ ^ 4
          + 3 * x₁ - 3 * x₄) * e3 x₂ x₃
      + (2 * x₁ * x₃ * x₄ ^ 2 - 2 * x₃ ^ 2 * x₄ ^ 2 + 4 * x₁ * x₄ ^ 3 - 4 * x₃ * x₄ ^ 3
          - 3 * x₁ + 3 * x₃) * e3 x₂ x₄
      + (-2 * x₃ ^ 2 * x₄ ^ 2 - 8 * x₃ * x₄ ^ 3 + 4 * x₄ ^ 4 + 3 * x₃ + 6 * x₄) * e3 x₃ x₄ := by
  simp only [e3]
  ring

/-- `K₄` has no 3-coloring solution over `ℂ`. -/
theorem k4_not_three_colorable_complex (x₁ x₂ x₃ x₄ : ℂ)
    (h4 : x₄ ^ 3 = 1)
    (e12 : e3 x₁ x₂ = 0) (e13 : e3 x₁ x₃ = 0) (e14 : e3 x₁ x₄ = 0)
    (e23 : e3 x₂ x₃ = 0) (e24 : e3 x₂ x₄ = 0) (e34 : e3 x₃ x₄ = 0) : False := by
  have h9 := m2_k4_nullstellensatz_identity x₁ x₂ x₃ x₄
  have h4' : x₄ ^ 3 - 1 = 0 := sub_eq_zero.mpr h4
  rw [h4', e12, e13, e14, e23, e24, e34] at h9
  norm_num at h9

/-- Macaulay2 `ChangeMatrix` exact Diamond/Rhombus ideal-membership identity over ANY `CommRing R`:
`3 * (x₁ - x₄)` lies in `I₃(Rhombus(1,2,3,4))` with 6 explicit cofactors. -/
theorem m2_diamond_equal_color_identity {R : Type*} [CommRing R] (x₁ x₂ x₃ x₄ : R) :
    3 * (x₁ - x₄) =
      (3 * (-x₁ + x₄)) * (x₄ ^ 3 - 1)
      + (-x₃ ^ 2 + x₃ * x₄) * e3 x₁ x₂
      + (x₃ ^ 2 - x₃ * x₄) * e3 x₁ x₃
      + (x₁ * x₃ - x₃ * x₄) * e3 x₂ x₃
      + (-x₁ * x₃ + x₃ ^ 2) * e3 x₂ x₄
      + (-2 * x₁ * x₃ - x₃ ^ 2 + 3 * x₁ * x₄ + 3 * x₃ * x₄ - 3 * x₄ ^ 2) * e3 x₃ x₄ := by
  simp only [e3]
  ring

/-- In `ℂ`, any 3-coloring of the diamond `{1,2,3,4}` forces opposite vertices `x₁ = x₄`. -/
theorem diamond_forces_equal_color_complex (x₁ x₂ x₃ x₄ : ℂ)
    (h4 : x₄ ^ 3 = 1)
    (e12 : e3 x₁ x₂ = 0) (e13 : e3 x₁ x₃ = 0)
    (e23 : e3 x₂ x₃ = 0) (e24 : e3 x₂ x₄ = 0) (e34 : e3 x₃ x₄ = 0) :
    x₁ = x₄ := by
  have hid := m2_diamond_equal_color_identity x₁ x₂ x₃ x₄
  have h4' : x₄ ^ 3 - 1 = 0 := sub_eq_zero.mpr h4
  rw [h4', e12, e13, e23, e24, e34] at hid
  simp only [mul_zero, add_zero] at hid
  have hsub : x₁ - x₄ = 0 := by
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hid).resolve_left h3
  exact sub_eq_zero.mp hsub

/-- Macaulay2 `ChangeMatrix` full 7-variable Nullstellensatz certificate for the Moser Spindle
over ANY `CommRing R`: `9 = ∑ c_i g_i` using the 12 nonzero M2 cofactors. -/
theorem m2_moser_spindle_nullstellensatz_identity {R : Type*} [CommRing R]
    (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : R) :
    (9 : R) =
      (9 * (-x₇ ^ 3 - 1)) * (x₇ ^ 3 - 1)
      + (-4 * x₂ * x₆ * x₇ ^ 2 - 2 * x₃ * x₆ * x₇ ^ 2 - 2 * x₄ * x₆ * x₇ ^ 2
          - 4 * x₆ ^ 2 * x₇ ^ 2 - 2 * x₂ * x₇ ^ 3 - x₃ * x₇ ^ 3 - x₄ * x₇ ^ 3
          - 2 * x₆ * x₇ ^ 3) * e3 x₁ x₂
      + (-2 * x₃ * x₆ * x₇ ^ 2 - 4 * x₆ ^ 2 * x₇ ^ 2 - x₃ * x₇ ^ 3 - 2 * x₆ * x₇ ^ 3) * e3 x₁ x₃
      + (2 * x₃ * x₄ * x₇ ^ 2 + 4 * x₄ ^ 2 * x₇ ^ 2 + 2 * x₁ * x₆ * x₇ ^ 2
          + 2 * x₃ * x₆ * x₇ ^ 2 + 2 * x₄ * x₆ * x₇ ^ 2 + x₁ * x₇ ^ 3 + 2 * x₃ * x₇ ^ 3
          + 3 * x₄ * x₇ ^ 3) * e3 x₂ x₃
      + (-2 * x₃ * x₄ * x₇ ^ 2 - 4 * x₄ ^ 2 * x₇ ^ 2 + 2 * x₁ * x₆ * x₇ ^ 2
          + 4 * x₂ * x₆ * x₇ ^ 2 - 4 * x₄ * x₆ * x₇ ^ 2 + 4 * x₆ ^ 2 * x₇ ^ 2 + x₁ * x₇ ^ 3
          + 2 * x₂ * x₇ ^ 3 - x₃ * x₇ ^ 3 - 4 * x₄ * x₇ ^ 3 + 2 * x₆ * x₇ ^ 3) * e3 x₂ x₄
      + (-2 * x₂ * x₄ * x₇ ^ 2 - 2 * x₃ * x₄ * x₇ ^ 2 - 2 * x₄ ^ 2 * x₇ ^ 2
          - 2 * x₂ * x₆ * x₇ ^ 2 - 2 * x₄ * x₆ * x₇ ^ 2 + 4 * x₆ ^ 2 * x₇ ^ 2 - 2 * x₂ * x₇ ^ 3
          - x₃ * x₇ ^ 3 - 2 * x₄ * x₇ ^ 3 + 2 * x₆ * x₇ ^ 3) * e3 x₃ x₄
      + (x₄ * x₆ * x₇ ^ 2 + 3 * x₆ ^ 2 * x₇ ^ 2 - x₄ * x₇ ^ 3 - x₆ * x₇ ^ 3
          - 2 * x₇ ^ 4) * e3 x₁ x₅
      + (4 * x₂ * x₆ * x₇ ^ 2 + 4 * x₃ * x₆ * x₇ ^ 2 + x₄ * x₆ * x₇ ^ 2
          + 5 * x₆ ^ 2 * x₇ ^ 2 + 2 * x₂ * x₇ ^ 3 + 2 * x₃ * x₇ ^ 3 + 2 * x₄ * x₇ ^ 3
          + 5 * x₆ * x₇ ^ 3 + 2 * x₇ ^ 4) * e3 x₁ x₆
      + (-x₁ * x₄ * x₇ ^ 2 - 3 * x₁ * x₆ * x₇ ^ 2 - 2 * x₁ * x₇ ^ 3 + x₄ * x₇ ^ 3
          + 3 * x₆ * x₇ ^ 3 + 2 * x₇ ^ 4) * e3 x₅ x₆
      + (x₁ * x₄ * x₇ ^ 2 + 3 * x₁ * x₆ * x₇ ^ 2 - x₄ * x₆ * x₇ ^ 2 - 3 * x₆ ^ 2 * x₇ ^ 2
          + 2 * x₁ * x₇ ^ 3 - 2 * x₆ * x₇ ^ 3) * e3 x₅ x₇
      + (-4 * x₂ * x₄ * x₇ ^ 2 - 4 * x₃ * x₄ * x₇ ^ 2 - 2 * x₁ * x₆ * x₇ ^ 2
          - 4 * x₂ * x₆ * x₇ ^ 2 - 4 * x₃ * x₆ * x₇ ^ 2 - x₄ * x₆ * x₇ ^ 2 - 5 * x₆ ^ 2 * x₇ ^ 2
          - x₁ * x₇ ^ 3 + 2 * x₂ * x₇ ^ 3 + 2 * x₃ * x₇ ^ 3 + 6 * x₄ * x₇ ^ 3
          - 3 * x₆ * x₇ ^ 3 + 15 * x₇ ^ 4) * e3 x₆ x₇
      + (6 * x₂ * x₄ * x₇ ^ 2 + 6 * x₃ * x₄ * x₇ ^ 2 + 6 * x₄ ^ 2 * x₇ ^ 2
          - 2 * x₁ * x₆ * x₇ ^ 2 + 2 * x₂ * x₆ * x₇ ^ 2 + 2 * x₃ * x₆ * x₇ ^ 2
          + 6 * x₄ * x₆ * x₇ ^ 2 - 8 * x₆ ^ 2 * x₇ ^ 2 - x₁ * x₇ ^ 3 - 2 * x₂ * x₇ ^ 3
          - 2 * x₃ * x₇ ^ 3 - 10 * x₆ * x₇ ^ 3 - 6 * x₇ ^ 4) * e3 x₄ x₇ := by
  simp only [e3]
  ring

/-- Direct 1-step Nullstellensatz refutation: the 7-vertex Moser Spindle has no complex
3-coloring solution. -/
theorem moser_spindle_not_three_colorable_complex (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℂ)
    (h7 : x₇ ^ 3 = 1)
    (e12 : e3 x₁ x₂ = 0) (e13 : e3 x₁ x₃ = 0) (e23 : e3 x₂ x₃ = 0)
    (e24 : e3 x₂ x₄ = 0) (e34 : e3 x₃ x₄ = 0)
    (e15 : e3 x₁ x₅ = 0) (e16 : e3 x₁ x₆ = 0) (e56 : e3 x₅ x₆ = 0)
    (e57 : e3 x₅ x₇ = 0) (e67 : e3 x₆ x₇ = 0)
    (e47 : e3 x₄ x₇ = 0) : False := by
  have h9 := m2_moser_spindle_nullstellensatz_identity x₁ x₂ x₃ x₄ x₅ x₆ x₇
  have h7' : x₇ ^ 3 - 1 = 0 := sub_eq_zero.mpr h7
  rw [h7', e12, e13, e23, e24, e34, e15, e16, e56, e57, e67, e47] at h9
  norm_num at h9

/-- Primitive cube root of unity `ω = -1/2 + (√3/2) i ∈ ℂ`. -/
noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- `ω² + ω + 1 = 0`. -/
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith
  · simp only [omega, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

/-- `ω³ = 1`. -/
theorem omega_cube : omega ^ 3 = 1 := by
  have h := omega_sq_add_omega_add_one
  linear_combination (omega - 1) * h

/-- Encoding `Fin 3 → ℂ` sending colors `0, 1, 2` to `{1, ω, ω²}`. -/
noncomputable def colorRoot : Fin 3 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => omega
  | ⟨2, _⟩ => omega ^ 2

/-- Every encoded color satisfies `x³ = 1`. -/
theorem colorRoot_cube (c : Fin 3) : (colorRoot c) ^ 3 = 1 := by
  fin_cases c
  · simp [colorRoot]
  · exact omega_cube
  · simp only [colorRoot]
    have h := omega_cube
    linear_combination (omega ^ 3 + 1) * h

/-- Any two distinct colors in `Fin 3` annihilate the edge polynomial `e3`. -/
theorem e3_colorRoot_eq_zero {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    e3 (colorRoot c₁) (colorRoot c₂) = 0 := by
  have h := omega_sq_add_omega_add_one
  have hc := omega_cube
  fin_cases c₁ <;> fin_cases c₂
  · exact absurd rfl hne
  · simp only [e3, colorRoot]; linear_combination h
  · simp only [e3, colorRoot]; linear_combination (omega ^ 2 - omega + 1) * h
  · simp only [e3, colorRoot]; linear_combination h
  · exact absurd rfl hne
  · simp only [e3, colorRoot]; linear_combination omega ^ 2 * h
  · simp only [e3, colorRoot]; linear_combination (omega ^ 2 - omega + 1) * h
  · simp only [e3, colorRoot]; linear_combination omega ^ 2 * h
  · exact absurd rfl hne

end NullstellensatzAlgebra

section MoserSpindleEmbedding

/-- The 7 vertices of the Moser Spindle embedded with exact unit edges in `ℝ × ℝ`. -/
noncomputable def moserVert : Fin 7 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (Real.sqrt 11 / 4 - 1 / (4 * Real.sqrt 3),
                1 / 4 + Real.sqrt 11 / (4 * Real.sqrt 3))
  | ⟨2, _⟩ => (Real.sqrt 11 / 4 + 1 / (4 * Real.sqrt 3),
                1 / 4 - Real.sqrt 11 / (4 * Real.sqrt 3))
  | ⟨3, _⟩ => (Real.sqrt 11 / 2, 1 / 2)
  | ⟨4, _⟩ => (Real.sqrt 11 / 4 - 1 / (4 * Real.sqrt 3),
                -(1 / 4) - Real.sqrt 11 / (4 * Real.sqrt 3))
  | ⟨5, _⟩ => (Real.sqrt 11 / 4 + 1 / (4 * Real.sqrt 3),
                -(1 / 4) + Real.sqrt 11 / (4 * Real.sqrt 3))
  | ⟨6, _⟩ => (Real.sqrt 11 / 2, -(1 / 2))

private lemma moser_edge_aux (s₃ s₁₁ : ℝ) (h3 : s₃ ^ 2 = 3) (h11 : s₁₁ ^ 2 = 11) (hs3 : s₃ ≠ 0) :
    ((0 - (s₁₁ / 4 - 1 / (4 * s₃))) ^ 2 + (0 - (1 / 4 + s₁₁ / (4 * s₃))) ^ 2 = 1) ∧
    ((0 - (s₁₁ / 4 + 1 / (4 * s₃))) ^ 2 + (0 - (1 / 4 - s₁₁ / (4 * s₃))) ^ 2 = 1) ∧
    (((s₁₁ / 4 - 1 / (4 * s₃)) - (s₁₁ / 4 + 1 / (4 * s₃))) ^ 2 +
      ((1 / 4 + s₁₁ / (4 * s₃)) - (1 / 4 - s₁₁ / (4 * s₃))) ^ 2 = 1) ∧
    (((s₁₁ / 4 - 1 / (4 * s₃)) - s₁₁ / 2) ^ 2 +
      ((1 / 4 + s₁₁ / (4 * s₃)) - 1 / 2) ^ 2 = 1) ∧
    (((s₁₁ / 4 + 1 / (4 * s₃)) - s₁₁ / 2) ^ 2 +
      ((1 / 4 - s₁₁ / (4 * s₃)) - 1 / 2) ^ 2 = 1) := by
  have hs3_sq : s₃ ^ 2 ≠ 0 := by rw [h3]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hs3] <;> nlinarith [h3, h11]

/-- **Hadwiger-Nelson Lower Bound (`χ(ℝ²) ≥ 4`):**
Certified via the exact real 7-vertex Moser Spindle embedding and the Macaulay2 7-variable
Nullstellensatz certificate `9 ∈ I₃(MoserSpindle)`. -/
theorem hadwiger_nelson_lower_bound_four : ¬ HasProperPlaneColoring 3 := by
  rintro ⟨c, hc⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨h01, h02, h12, h13, h23⟩ := moser_edge_aux (Real.sqrt 3) (Real.sqrt 11) h3 h11 hs3
  have e01 : UnitDistAdj (moserVert 0) (moserVert 1) := by simpa [UnitDistAdj, moserVert] using h01
  have e02 : UnitDistAdj (moserVert 0) (moserVert 2) := by simpa [UnitDistAdj, moserVert] using h02
  have e12 : UnitDistAdj (moserVert 1) (moserVert 2) := by simpa [UnitDistAdj, moserVert] using h12
  have e13 : UnitDistAdj (moserVert 1) (moserVert 3) := by simpa [UnitDistAdj, moserVert] using h13
  have e23 : UnitDistAdj (moserVert 2) (moserVert 3) := by simpa [UnitDistAdj, moserVert] using h23
  have e04 : UnitDistAdj (moserVert 0) (moserVert 4) := by
    simp only [UnitDistAdj, moserVert]; field_simp [hs3]; nlinarith [h3, h11]
  have e05 : UnitDistAdj (moserVert 0) (moserVert 5) := by
    simp only [UnitDistAdj, moserVert]; field_simp [hs3]; nlinarith [h3, h11]
  have e45 : UnitDistAdj (moserVert 4) (moserVert 5) := by
    simp only [UnitDistAdj, moserVert]; field_simp [hs3]; nlinarith [h3, h11]
  have e46 : UnitDistAdj (moserVert 4) (moserVert 6) := by
    simp only [UnitDistAdj, moserVert]; field_simp [hs3]; nlinarith [h3, h11]
  have e56 : UnitDistAdj (moserVert 5) (moserVert 6) := by
    simp only [UnitDistAdj, moserVert]; field_simp [hs3]; nlinarith [h3, h11]
  have e36 : UnitDistAdj (moserVert 3) (moserVert 6) := by
    simp only [UnitDistAdj, moserVert]; norm_num
  exact moser_spindle_not_three_colorable_complex
    (colorRoot (c (moserVert 0))) (colorRoot (c (moserVert 1)))
    (colorRoot (c (moserVert 2))) (colorRoot (c (moserVert 3)))
    (colorRoot (c (moserVert 4))) (colorRoot (c (moserVert 5)))
    (colorRoot (c (moserVert 6)))
    (colorRoot_cube (c (moserVert 6)))
    (e3_colorRoot_eq_zero (hc _ _ e01))
    (e3_colorRoot_eq_zero (hc _ _ e02))
    (e3_colorRoot_eq_zero (hc _ _ e12))
    (e3_colorRoot_eq_zero (hc _ _ e13))
    (e3_colorRoot_eq_zero (hc _ _ e23))
    (e3_colorRoot_eq_zero (hc _ _ e04))
    (e3_colorRoot_eq_zero (hc _ _ e05))
    (e3_colorRoot_eq_zero (hc _ _ e45))
    (e3_colorRoot_eq_zero (hc _ _ e46))
    (e3_colorRoot_eq_zero (hc _ _ e56))
    (e3_colorRoot_eq_zero (hc _ _ e36))

end MoserSpindleEmbedding

section IsbellSevenColoring

/-- Eisenstein sublattice `L₇ = {(u, v) ∈ ℤ² : 7 ∣ u - 2v}` minimum quadratic norm bound:
every nonzero vector in `L₇` satisfies `u² + uv + v² ≥ 7`. -/
theorem eisenstein_L7_min_norm (u v : ℤ) (hdiv : (7 : ℤ) ∣ u - 2 * v) (hne : u ≠ 0 ∨ v ≠ 0) :
    7 ≤ u ^ 2 + u * v + v ^ 2 := by
  obtain ⟨k, hk⟩ := hdiv
  have hu : u = 2 * v + 7 * k := by linarith
  have hnorm : u ^ 2 + u * v + v ^ 2 = 7 * (v ^ 2 + 5 * v * k + 7 * k ^ 2) := by
    rw [hu]; ring
  have hpos4 : 4 * (v ^ 2 + 5 * v * k + 7 * k ^ 2) = (2 * v + 5 * k) ^ 2 + 3 * k ^ 2 := by ring
  have hvk : v ≠ 0 ∨ k ≠ 0 := by
    rcases hne with hu0 | hv0
    · by_contra hboth
      push Not at hboth
      exact hu0 (by rw [hu, hboth.1, hboth.2]; norm_num)
    · exact Or.inl hv0
  have hgt : 0 < 4 * (v ^ 2 + 5 * v * k + 7 * k ^ 2) := by
    rw [hpos4]
    rcases hvk with hv0 | hk0
    · by_cases hk' : k = 0
      · subst hk'
        have : (2 * v) ^ 2 > 0 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hv0)
        linarith
      · have : k ^ 2 > 0 := sq_pos_of_ne_zero hk'
        nlinarith [sq_nonneg (2 * v + 5 * k)]
    · have : k ^ 2 > 0 := sq_pos_of_ne_zero hk0
      nlinarith [sq_nonneg (2 * v + 5 * k)]
  have hge1 : 1 ≤ v ^ 2 + 5 * v * k + 7 * k ^ 2 := by omega
  linarith

/-- Key separation inequality for scale `s = 3/4`:
inter-tile center distance `(3/4)√7` exceeds `1 + 2 * (√3/4) = 1 + √3/2`. -/
theorem isbell_gap_gt_one : (1 : ℝ) < (3 / 4 : ℝ) * Real.sqrt 7 - Real.sqrt 3 / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h7nn : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
  have h16 : 16 * Real.sqrt 3 < 35 := by nlinarith
  have hsq : (4 + 2 * Real.sqrt 3) ^ 2 < (3 * Real.sqrt 7) ^ 2 := by nlinarith
  have hlt : 4 + 2 * Real.sqrt 3 < 3 * Real.sqrt 7 := by nlinarith
  linarith

/-- Core Voronoi corner inequality in barycentric Eisenstein coordinates:
`a ≥ 0, b ≥ 0, 2a + b ≤ 1, a + 2b ≤ 1 ⟹ 3(a² + ab + b²) ≤ 1`. -/
private lemma voronoi_corner_sq_le {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : 2 * a + b ≤ 1) (h2 : a + 2 * b ≤ 1) :
    3 * (a ^ 2 + a * b + b ^ 2) ≤ 1 := by
  have hid : 1 - 3 * (a ^ 2 + a * b + b ^ 2) =
      (1 - 2 * a - b) * (2 * a + b) + (1 - a - 2 * b) * (a + 2 * b) +
      (1 - 2 * a - b) * (1 - a - 2 * b) := by ring
  have p1 : 0 ≤ (1 - 2 * a - b) * (2 * a + b) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (1 - a - 2 * b) * (a + 2 * b) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ (1 - 2 * a - b) * (1 - a - 2 * b) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Nearest lattice vertex in the unit rhombus `[0, 1)²` using exact 6-region hexagonal Voronoi
partition (zero transcendental functions). -/
noncomputable def nearestRhombusOffset (a b : ℝ) : ℤ × ℤ :=
  if a + b ≤ 1 then
    if 2 * a + b ≤ 1 ∧ a + 2 * b ≤ 1 then (0, 0)
    else if a ≥ b then (1, 0)
    else (0, 1)
  else
    let a' := 1 - a
    let b' := 1 - b
    if 2 * a' + b' ≤ 1 ∧ a' + 2 * b' ≤ 1 then (1, 1)
    else if a' ≥ b' then (0, 1)
    else (1, 0)

private lemma nearestRhombusOffset_norm_le {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let off := nearestRhombusOffset a b
    let da := a - (off.1 : ℝ)
    let db := b - (off.2 : ℝ)
    3 * (da ^ 2 + da * db + db ^ 2) ≤ 1 := by
  dsimp only [nearestRhombusOffset]
  split_ifs with hsum h1 h2 h3 h4
  · simpa using voronoi_corner_sq_le ha0 hb0 h1.1 h1.2
  · have h2a : 1 ≤ 2 * a + b := by
      by_contra hlt
      push Not at hlt
      have h12 : a + 2 * b ≤ 1 := by linarith
      exact h1 ⟨le_of_lt hlt, h12⟩
    have hv := voronoi_corner_sq_le (a := 1 - a - b) (b := b)
      (by linarith) hb0 (by linarith) (by linarith)
    have heq : (a - 1) ^ 2 + (a - 1) * b + b ^ 2 =
        (1 - a - b) ^ 2 + (1 - a - b) * b + b ^ 2 := by ring
    simpa [heq] using hv
  · have hlt : a < b := lt_of_not_ge h2
    have h12 : 1 ≤ a + 2 * b := by
      by_contra hlt2
      push Not at hlt2
      have h2a : 2 * a + b ≤ 1 := by linarith
      exact h1 ⟨h2a, le_of_lt hlt2⟩
    have hv := voronoi_corner_sq_le (a := a) (b := 1 - a - b)
      ha0 (by linarith) (by linarith) (by linarith)
    have heq : a ^ 2 + a * (b - 1) + (b - 1) ^ 2 =
        a ^ 2 + a * (1 - a - b) + (1 - a - b) ^ 2 := by ring
    simpa [heq] using hv
  · have hv := voronoi_corner_sq_le (a := 1 - a) (b := 1 - b)
      (by linarith) (by linarith) h3.1 h3.2
    have heq : (a - 1) ^ 2 + (a - 1) * (b - 1) + (b - 1) ^ 2 =
        (1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2 := by ring
    simpa [heq] using hv
  · have hsum' : (1 - a) + (1 - b) ≤ 1 := by linarith
    have h2a' : 1 ≤ 2 * (1 - a) + (1 - b) := by
      by_contra hlt
      push Not at hlt
      have h12' : (1 - a) + 2 * (1 - b) ≤ 1 := by linarith
      exact h3 ⟨le_of_lt hlt, h12'⟩
    have hv := voronoi_corner_sq_le (a := a + b - 1) (b := 1 - b)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have heq : a ^ 2 + a * (b - 1) + (b - 1) ^ 2 =
        (a + b - 1) ^ 2 + (a + b - 1) * (1 - b) + (1 - b) ^ 2 := by ring
    simpa [heq] using hv
  · have hsum' : (1 - a) + (1 - b) ≤ 1 := by linarith
    have hlt' : 1 - a < 1 - b := lt_of_not_ge h4
    have h12' : 1 ≤ (1 - a) + 2 * (1 - b) := by
      by_contra hlt2
      push Not at hlt2
      have h2a' : 2 * (1 - a) + (1 - b) ≤ 1 := by linarith
      exact h3 ⟨h2a', le_of_lt hlt2⟩
    have hv := voronoi_corner_sq_le (a := 1 - a) (b := a + b - 1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have heq : (a - 1) ^ 2 + (a - 1) * b + b ^ 2 =
        (1 - a) ^ 2 + (1 - a) * (a + b - 1) + (a + b - 1) ^ 2 := by ring
    simpa [heq] using hv

/-- Eisenstein coordinates `(ξ, η)` of `p = (x, y)` relative to basis `e₁ = (3/4, 0)`,
`e₂ = (3/8, 3√3/8)`. -/
noncomputable def eisensteinCoords (p : ℝ × ℝ) : ℝ × ℝ :=
  ((4 / 3 : ℝ) * p.1 - (4 / (3 * Real.sqrt 3)) * p.2, (8 / (3 * Real.sqrt 3)) * p.2)

/-- Reconstructs Euclidean coordinates `(x, y)` from Eisenstein coordinates `(ξ, η)`. -/
noncomputable def fromEisenstein (q : ℝ × ℝ) : ℝ × ℝ :=
  ((3 / 4 : ℝ) * q.1 + (3 / 8 : ℝ) * q.2, (3 * Real.sqrt 3 / 8) * q.2)

private lemma fromEisenstein_eisensteinCoords (p : ℝ × ℝ) :
    fromEisenstein (eisensteinCoords p) = p := by
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine Prod.ext ?_ ?_
  · simp only [fromEisenstein, eisensteinCoords]; field_simp [hs3]; ring
  · simp only [fromEisenstein, eisensteinCoords]; field_simp [hs3]

private lemma sqDist_fromEisenstein (q₁ q₂ : ℝ × ℝ) :
    ((fromEisenstein q₁).1 - (fromEisenstein q₂).1) ^ 2 +
      ((fromEisenstein q₁).2 - (fromEisenstein q₂).2) ^ 2 =
    (9 / 16 : ℝ) * ((q₁.1 - q₂.1) ^ 2 + (q₁.1 - q₂.1) * (q₁.2 - q₂.2) + (q₁.2 - q₂.2) ^ 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [fromEisenstein]
  nlinarith [h3]

/-- Assigned nearest Eisenstein lattice vertex `(u, v) ∈ ℤ × ℤ` for any `p ∈ ℝ × ℝ`. -/
noncomputable def isbellCell (p : ℝ × ℝ) : ℤ × ℤ :=
  let q := eisensteinCoords p
  let u₀ := Int.floor q.1
  let v₀ := Int.floor q.2
  let off := nearestRhombusOffset (q.1 - (u₀ : ℝ)) (q.2 - (v₀ : ℝ))
  (u₀ + off.1, v₀ + off.2)

/-- Isbell's explicit 7-coloring of `ℝ²` via `((u - 2v) mod 7)`. -/
noncomputable def isbellColor (p : ℝ × ℝ) : Fin 7 :=
  let uv := isbellCell p
  ⟨((uv.1 - 2 * uv.2).emod 7).toNat, by
    have hnn : 0 ≤ (uv.1 - 2 * uv.2).emod 7 := Int.emod_nonneg _ (by norm_num)
    have hlt : (uv.1 - 2 * uv.2).emod 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

/-- Every point `p ∈ ℝ × ℝ` has squared distance `≤ 3/16` to its assigned Isbell lattice center. -/
theorem isbellCell_sqDist_le (p : ℝ × ℝ) :
    let uv := isbellCell p
    let c := fromEisenstein ((uv.1 : ℝ), (uv.2 : ℝ))
    (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ 3 / 16 := by
  dsimp only [isbellCell]
  set q := eisensteinCoords p
  set u₀ := Int.floor q.1
  set v₀ := Int.floor q.2
  set a := q.1 - (u₀ : ℝ)
  set b := q.2 - (v₀ : ℝ)
  have ha0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le q.1)
  have ha1 : a ≤ 1 := le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q.1))
  have hb0 : 0 ≤ b := sub_nonneg.mpr (Int.floor_le q.2)
  have hb1 : b ≤ 1 := le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q.2))
  have hnorm := nearestRhombusOffset_norm_le ha0 ha1 hb0 hb1
  have hp : p = fromEisenstein q := (fromEisenstein_eisensteinCoords p).symm
  conv_lhs => rw [hp]
  rw [sqDist_fromEisenstein]
  set off := nearestRhombusOffset a b
  have hda : q.1 - ((u₀ + off.1 : ℤ) : ℝ) = a - (off.1 : ℝ) := by push_cast; ring
  have hdb : q.2 - ((v₀ + off.2 : ℤ) : ℝ) = b - (off.2 : ℝ) := by push_cast; ring
  rw [hda, hdb]
  linarith

private lemma euclid_sq_triangle {x₁ y₁ x₂ y₂ : ℝ} :
    Real.sqrt ((x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2) ≤
      Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  have h1 : 0 ≤ x₁ ^ 2 + y₁ ^ 2 := by positivity
  have h2 : 0 ≤ x₂ ^ 2 + y₂ ^ 2 := by positivity
  have hcs : (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  have hdot : x₁ * x₂ + y₁ * y₂ ≤
      Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2 ≤
      (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + Real.sqrt (x₂ ^ 2 + y₂ ^ 2)) ^ 2 := by
    have s1 : Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt h1
    have s2 : Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 = x₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt h2
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- **Hadwiger-Nelson Upper Bound (`χ(ℝ²) ≤ 7`, Isbell 1950):**
`isbellColor` is a proper 7-coloring of the unit-distance graph of `ℝ²`. -/
theorem hadwiger_nelson_upper_bound_seven : HasProperPlaneColoring 7 := by
  refine ⟨isbellColor, fun p q hpq hcol => ?_⟩
  set uv₁ := isbellCell p
  set uv₂ := isbellCell q
  set c₁ := fromEisenstein ((uv₁.1 : ℝ), (uv₁.2 : ℝ))
  set c₂ := fromEisenstein ((uv₂.1 : ℝ), (uv₂.2 : ℝ))
  have hd1 : (p.1 - c₁.1) ^ 2 + (p.2 - c₁.2) ^ 2 ≤ 3 / 16 := isbellCell_sqDist_le p
  have hd2 : (q.1 - c₂.1) ^ 2 + (q.2 - c₂.2) ^ 2 ≤ 3 / 16 := isbellCell_sqDist_le q
  by_cases hsame : uv₁ = uv₂
  · have hcEq : c₁ = c₂ := by simp only [c₁, c₂, hsame]
    have hsum : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤
        2 * ((p.1 - c₁.1) ^ 2 + (p.2 - c₁.2) ^ 2) +
        2 * ((q.1 - c₂.1) ^ 2 + (q.2 - c₂.2) ^ 2) := by
      rw [hcEq]
      nlinarith [sq_nonneg (p.1 + q.1 - 2 * c₂.1), sq_nonneg (p.2 + q.2 - 2 * c₂.2)]
    rw [UnitDistAdj] at hpq
    linarith
  · have hmod : (uv₁.1 - 2 * uv₁.2) % 7 = (uv₂.1 - 2 * uv₂.2) % 7 := by
      have hval : (isbellColor p).val = (isbellColor q).val := congrArg Fin.val hcol
      change ((uv₁.1 - 2 * uv₁.2).emod 7).toNat = ((uv₂.1 - 2 * uv₂.2).emod 7).toNat at hval
      have hnn1 : 0 ≤ (uv₁.1 - 2 * uv₁.2).emod 7 := Int.emod_nonneg _ (by norm_num)
      have hnn2 : 0 ≤ (uv₂.1 - 2 * uv₂.2).emod 7 := Int.emod_nonneg _ (by norm_num)
      change (uv₁.1 - 2 * uv₁.2).emod 7 = (uv₂.1 - 2 * uv₂.2).emod 7
      omega
    have hdiv : (7 : ℤ) ∣ (uv₁.1 - uv₂.1) - 2 * (uv₁.2 - uv₂.2) := by
      have hsub : (uv₁.1 - uv₂.1) - 2 * (uv₁.2 - uv₂.2) =
          (uv₁.1 - 2 * uv₁.2) - (uv₂.1 - 2 * uv₂.2) := by ring
      rw [hsub]
      exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
    have hne : uv₁.1 - uv₂.1 ≠ 0 ∨ uv₁.2 - uv₂.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hsame (Prod.ext (sub_eq_zero.mp hboth.1) (sub_eq_zero.mp hboth.2))
    have hL7 : (7 : ℤ) ≤
        (uv₁.1 - uv₂.1) ^ 2 + (uv₁.1 - uv₂.1) * (uv₁.2 - uv₂.2) + (uv₁.2 - uv₂.2) ^ 2 :=
      eisenstein_L7_min_norm _ _ hdiv hne
    have hL7R : (7 : ℝ) ≤
        ((uv₁.1 : ℝ) - (uv₂.1 : ℝ)) ^ 2 +
        ((uv₁.1 : ℝ) - (uv₂.1 : ℝ)) * ((uv₁.2 : ℝ) - (uv₂.2 : ℝ)) +
        ((uv₁.2 : ℝ) - (uv₂.2 : ℝ)) ^ 2 := by
      exact_mod_cast hL7
    have hcDistSq : (63 / 16 : ℝ) ≤ (c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2 := by
      have hsc := sqDist_fromEisenstein ((uv₁.1 : ℝ), (uv₁.2 : ℝ)) ((uv₂.1 : ℝ), (uv₂.2 : ℝ))
      dsimp only at hsc
      rw [show c₁ = fromEisenstein ((uv₁.1 : ℝ), (uv₁.2 : ℝ)) from rfl,
          show c₂ = fromEisenstein ((uv₂.1 : ℝ), (uv₂.2 : ℝ)) from rfl, hsc]
      linarith
    have hcDist :
        (3 / 4 : ℝ) * Real.sqrt 7 ≤ Real.sqrt ((c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2) := by
      have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hr1 : Real.sqrt ((c₁.1 - p.1) ^ 2 + (c₁.2 - p.2) ^ 2) ≤ Real.sqrt 3 / 4 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hr2 : Real.sqrt ((q.1 - c₂.1) ^ 2 + (q.2 - c₂.2) ^ 2) ≤ Real.sqrt 3 / 4 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hpqDist : Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 1 := by
      rw [UnitDistAdj] at hpq
      rw [hpq, Real.sqrt_one]
    have htri1 := euclid_sq_triangle (x₁ := c₁.1 - p.1) (y₁ := c₁.2 - p.2)
      (x₂ := p.1 - c₂.1) (y₂ := p.2 - c₂.2)
    have htri2 := euclid_sq_triangle (x₁ := p.1 - q.1) (y₁ := p.2 - q.2)
      (x₂ := q.1 - c₂.1) (y₂ := q.2 - c₂.2)
    have hsimp1 : (c₁.1 - p.1) + (p.1 - c₂.1) = c₁.1 - c₂.1 := by ring
    have hsimp2 : (c₁.2 - p.2) + (p.2 - c₂.2) = c₁.2 - c₂.2 := by ring
    have hsimp3 : (p.1 - q.1) + (q.1 - c₂.1) = p.1 - c₂.1 := by ring
    have hsimp4 : (p.2 - q.2) + (q.2 - c₂.2) = p.2 - c₂.2 := by ring
    rw [hsimp1, hsimp2] at htri1
    rw [hsimp3, hsimp4] at htri2
    have hgap := isbell_gap_gt_one
    linarith

/-- **Complete Two-Sided Hadwiger-Nelson Bracket (`4 ≤ χ(ℝ²) ≤ 7`):**
Machine-checked via Macaulay2 Moser Spindle Nullstellensatz (lower bound) and Isbell's
Eisenstein-Voronoi lattice coloring (upper bound). -/
theorem hadwiger_nelson_bracket :
    ¬ HasProperPlaneColoring 3 ∧ HasProperPlaneColoring 7 :=
  ⟨hadwiger_nelson_lower_bound_four, hadwiger_nelson_upper_bound_seven⟩

end IsbellSevenColoring

#print axioms hasProperPlaneColoring_mono
#print axioms not_hasProperPlaneColoring_two
#print axioms k4_char3_obstruction_tightness
#print axioms m2_k4_nullstellensatz_identity
#print axioms k4_not_three_colorable_complex
#print axioms m2_diamond_equal_color_identity
#print axioms diamond_forces_equal_color_complex
#print axioms m2_moser_spindle_nullstellensatz_identity
#print axioms moser_spindle_not_three_colorable_complex
#print axioms omega_sq_add_omega_add_one
#print axioms omega_cube
#print axioms colorRoot_cube
#print axioms e3_colorRoot_eq_zero
#print axioms hadwiger_nelson_lower_bound_four
#print axioms eisenstein_L7_min_norm
#print axioms isbell_gap_gt_one
#print axioms isbellCell_sqDist_le
#print axioms hadwiger_nelson_upper_bound_seven
#print axioms hadwiger_nelson_bracket

end Wave18OpenCodeM2.HadwigerNelsonM2Nullstellensatz
