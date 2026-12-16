import Mathlib

/-!
# Keller's Jacobian Conjecture (1939): Macaulay2-Certified Ideal-Membership Proofs (Module #141)

Open Conjecture Reference: Keller's Jacobian Conjecture (1939; `WIKI-125`,
`OPG-JACOBIAN-CONJECTURE`, `FORMAL-LEAN-CONJ-WIKIPEDIA-JACOBIANCONJECTURE`; strictly OPEN for all
dimensions `n ≥ 2` and degrees `d ≥ 3`).

## Epistemic Classification (MATH-INV-01)
**Tier 2 — Certified Structural Lemmas & Exact Sub-Cases:**
Nothing in this file claims to resolve the general open Jacobian Conjecture. Instead, we certify
exact algebraic sub-cases and structural laws:
1. **Wang's 2D Quadratic Jacobian Theorem via Macaulay2 `gb(..., ChangeMatrix => true)`:**
   Over ANY commutative ring `R`, the ideal `J = ⟨2a+e, b+2f, ae-bd, af-cd, bf-ce⟩` encoding
   `det JF(x,y) = 1` contains `4 * (H_i(x ± H_1, y ± H_2) - H_i(x, y))` with explicit M2 cofactors.
   Hence over ANY field `K` with `(2 : K) ≠ 0`, every normalized quadratic Keller map
   `F(x,y) = (x + H_1(x,y), y + H_2(x,y))` is polynomially invertible with exact inverse
   `F⁻¹(x,y) = (x - H_1(x,y), y - H_2(x,y))` of degree `≤ 2`.
2. **Full Affine-Linear Conjugacy Reduction:** Any general degree-2 Keller map
   `p ↦ b₀ + L (F p)` with `L ∈ GL₂(K)` and `F` normalized quadratic Keller admits an explicit
   polynomial inverse of degree `≤ 2`.
3. **2D Cayley-Hamilton Nilpotency (`JH² = 0`):** Every quadratic Keller map has nilpotent
   homogeneous Jacobian `JH(x, y) * JH(x, y) = 0`.
4. **Rank-1 Homogeneous Power Keller Family (Arbitrary Degree `d ≥ 1`):**
   `F(x, y) = (x - v * (u*x + v*y)^d, y + u * (u*x + v*y)^d)` has `det JF = 1` identically and exact
   polynomial inverse `F⁻¹(x, y) = (x + v * (u*x + v*y)^d, y - u * (u*x + v*y)^d)`.
5. **Drużkowski 3D Cubic-Linear Strictly Triangular Maps:** Exact `det JF = 1` and degree-9 inverse.
6. **Chain Rule & Multiplicative Closure of Constant-Jacobian Maps:**
   `det (J_F ∘ G · J_G) = det J_F · det J_G`.

## Attribution
- Macaulay2 `1.22` (`gb(..., ChangeMatrix => true)`): exact 5-cofactor identities `C1p..C2m`.
- OpenCode Go `opencode-go/claude-haiku-5-5`: structural skeleton for `QuadMap`, `hessJ_sq`,
  and `Druzkowski3D`.
-/

namespace Wave18OpenCodeM2.JacobianConjectureM2Nullstellensatz

section CayleyHamilton2x2

variable {R : Type*} [CommRing R]

/-- 2×2 Cayley-Hamilton identity over any commutative ring. -/
theorem mul_self_eq_trace_det (J : Matrix (Fin 2) (Fin 2) R) :
    J * J = (J 0 0 + J 1 1) • J
      - (J 0 0 * J 1 1 - J 0 1 * J 1 0) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Any 2×2 matrix with trace 0 and determinant 0 is nilpotent of index 2 (`J² = 0`). -/
theorem mul_self_eq_zero_of_trace_det_zero (J : Matrix (Fin 2) (Fin 2) R)
    (ht : J 0 0 + J 1 1 = 0) (hd : J 0 0 * J 1 1 - J 0 1 * J 1 0 = 0) :
    J * J = 0 := by
  rw [mul_self_eq_trace_det J, ht, hd]
  simp

/-- Multiplicativity of Jacobian determinants under 2×2 chain-rule matrix multiplication. -/
theorem jacobian_chain_det_mul (JF JG : Matrix (Fin 2) (Fin 2) R) :
    (JF * JG).det = JF.det * JG.det :=
  Matrix.det_mul JF JG

/-- If both 2×2 Jacobians have constant determinant 1, their chain-rule product has det 1. -/
theorem keller_det_one_comp {JF JG : Matrix (Fin 2) (Fin 2) R}
    (hF : JF.det = 1) (hG : JG.det = 1) :
    (JF * JG).det = 1 := by
  rw [Matrix.det_mul, hF, hG, mul_one]

end CayleyHamilton2x2

/-- Normalized quadratic polynomial map `F(x, y) = (x + H₁(x, y), y + H₂(x, y))` over `R`. -/
structure QuadMap (R : Type*) where
  /-- Coefficient of `x²` in `H₁`. -/
  a : R
  /-- Coefficient of `xy` in `H₁`. -/
  b : R
  /-- Coefficient of `y²` in `H₁`. -/
  c : R
  /-- Coefficient of `x²` in `H₂`. -/
  d : R
  /-- Coefficient of `xy` in `H₂`. -/
  e : R
  /-- Coefficient of `y²` in `H₂`. -/
  f : R

namespace QuadMap

section CommRingProps

variable {R : Type*} [CommRing R] (M : QuadMap R)

/-- First homogeneous quadratic component `H₁(x, y) = a x² + b xy + c y²`. -/
def H1 (x y : R) : R := M.a * x ^ 2 + M.b * x * y + M.c * y ^ 2

/-- Second homogeneous quadratic component `H₂(x, y) = d x² + e xy + f y²`. -/
def H2 (x y : R) : R := M.d * x ^ 2 + M.e * x * y + M.f * y ^ 2

/-- Evaluation of the quadratic map `F(x, y) = (x + H₁(x, y), y + H₂(x, y))`. -/
def eval (p : R × R) : R × R := (p.1 + M.H1 p.1 p.2, p.2 + M.H2 p.1 p.2)

/-- Candidate polynomial inverse `G(x, y) = (x - H₁(x, y), y - H₂(x, y))`. -/
def invEval (p : R × R) : R × R := (p.1 - M.H1 p.1 p.2, p.2 - M.H2 p.1 p.2)

/-- Jacobian matrix `JF(x, y) = I + JH(x, y)`. -/
def jacobian (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1 + 2 * M.a * x + M.b * y, M.b * x + 2 * M.c * y;
     2 * M.d * x + M.e * y, 1 + M.e * x + 2 * M.f * y]

/-- Homogeneous part `JH(x, y)` of the Jacobian matrix. -/
def hessJ (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![2 * M.a * x + M.b * y, M.b * x + 2 * M.c * y;
     2 * M.d * x + M.e * y, M.e * x + 2 * M.f * y]

/-- The 5 polynomial equations cutting out the Keller condition `det JF(x, y) ≡ 1`. -/
def IsKellerQuad : Prop :=
  2 * M.a + M.e = 0 ∧ M.b + 2 * M.f = 0 ∧ M.a * M.e - M.b * M.d = 0 ∧
    M.a * M.f - M.c * M.d = 0 ∧ M.b * M.f - M.c * M.e = 0

/-- Exact coefficient decomposition of `det JF(x, y) - 1`. -/
theorem det_jacobian_sub_one (x y : R) :
    (M.jacobian x y).det - 1 =
      x * (2 * M.a + M.e) + y * (M.b + 2 * M.f) + 2 * x ^ 2 * (M.a * M.e - M.b * M.d)
        + 4 * x * y * (M.a * M.f - M.c * M.d) + 2 * y ^ 2 * (M.b * M.f - M.c * M.e) := by
  simp only [jacobian, Matrix.det_fin_two_of]
  ring

/-- Every `IsKellerQuad` map has identically unit Jacobian determinant `det JF(x, y) = 1`. -/
theorem det_eq_one_of_isKellerQuad (h : M.IsKellerQuad) (x y : R) :
    (M.jacobian x y).det = 1 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  linear_combination M.det_jacobian_sub_one x y + x * r1 + y * r2 + 2 * x ^ 2 * r3
    + 4 * x * y * r4 + 2 * y ^ 2 * r5

/-- Trace of `JH(x, y)` vanishes identically for any quadratic Keller map. -/
theorem hessJ_trace (h : M.IsKellerQuad) (x y : R) :
    (M.hessJ x y) 0 0 + (M.hessJ x y) 1 1 = 0 := by
  obtain ⟨r1, r2, -, -, -⟩ := h
  simp only [hessJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination x * r1 + y * r2

/-- Determinant of `JH(x, y)` vanishes identically for any quadratic Keller map. -/
theorem hessJ_det (h : M.IsKellerQuad) (x y : R) :
    (M.hessJ x y).det = 0 := by
  obtain ⟨-, -, r3, r4, r5⟩ := h
  simp only [hessJ, Matrix.det_fin_two_of]
  linear_combination 2 * x ^ 2 * r3 + 4 * x * y * r4 + 2 * y ^ 2 * r5

/-- Nilpotency of index 2 (`JH(x, y)² = 0`) for every quadratic Keller map. -/
theorem hessJ_sq (h : M.IsKellerQuad) (x y : R) :
    M.hessJ x y * M.hessJ x y = 0 := by
  refine mul_self_eq_zero_of_trace_det_zero _ (M.hessJ_trace h x y) ?_
  have hd := M.hessJ_det h x y
  rw [Matrix.det_fin_two] at hd
  exact hd

/-- Macaulay2 `ChangeMatrix` exact ideal-membership certificate for the 1st coordinate of
`G(F(x, y)) = (x, y)`, cleared of denominators (factor `4`) over ANY commutative ring `R`. -/
theorem wang_quad_4x_left_inv_fst (h : M.IsKellerQuad) (x y : R) :
    4 * (M.H1 (x + M.H1 x y) (y + M.H2 x y) - M.H1 x y) = 0 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  simp only [H1, H2]
  linear_combination
    (2 * M.a ^ 2 * x ^ 4 + 2 * M.b * M.d * x ^ 4 - M.a * M.e * x ^ 4 + 2 * M.d * M.f * x ^ 4
      - 8 * M.a * M.f * x ^ 3 * y + 4 * M.a * M.c * x ^ 2 * y ^ 2 + 4 * M.c * M.e * x ^ 2 * y ^ 2
      + 16 * M.f ^ 2 * x ^ 2 * y ^ 2 + 4 * M.b * M.c * x * y ^ 3 + 2 * M.c ^ 2 * y ^ 4
      + 4 * M.a * x ^ 3 - 8 * M.f * x ^ 2 * y + 4 * M.c * x * y ^ 2) * r1
    + (-M.d * M.e * x ^ 4 + 8 * M.a ^ 2 * x ^ 3 * y + 4 * M.b * M.d * x ^ 3 * y
      + 4 * M.a * M.e * x ^ 3 * y + 4 * M.a * M.b * x ^ 2 * y ^ 2 - 8 * M.c * M.d * x ^ 2 * y ^ 2
      + 4 * M.b * M.e * x ^ 2 * y ^ 2 - 4 * M.a * M.f * x ^ 2 * y ^ 2
      - 8 * M.e * M.f * x ^ 2 * y ^ 2 + 4 * M.b * M.f * x * y ^ 3 + 2 * M.c * M.f * y ^ 4
      + 12 * M.a * x ^ 2 * y + 4 * M.e * x ^ 2 * y + 4 * M.b * x * y ^ 2 + 4 * M.c * y ^ 3) * r2
    + (M.e * x ^ 4 - 12 * M.c * x ^ 2 * y ^ 2 - 4 * x ^ 3) * r3
    + (-4 * M.d * x ^ 4 - 24 * M.f * x ^ 2 * y ^ 2 - 8 * x ^ 2 * y) * r4
    + (-8 * M.d * x ^ 3 * y - 8 * M.f * x * y ^ 3 + 2 * M.c * y ^ 4 - 4 * x * y ^ 2) * r5

/-- Macaulay2 `ChangeMatrix` exact ideal-membership certificate for the 2nd coordinate of
`G(F(x, y)) = (x, y)`, cleared of denominators (factor `4`) over ANY commutative ring `R`. -/
theorem wang_quad_4x_left_inv_snd (h : M.IsKellerQuad) (x y : R) :
    4 * (M.H2 (x + M.H1 x y) (y + M.H2 x y) - M.H2 x y) = 0 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  simp only [H1, H2]
  linear_combination
    (2 * M.a * M.d * x ^ 4 - 8 * M.d * M.f * x ^ 3 * y + 4 * M.c * M.d * x ^ 2 * y ^ 2
      - 4 * M.e * M.f * x ^ 2 * y ^ 2 + 4 * M.c * M.e * x * y ^ 3 + 2 * M.c * M.f * y ^ 4
      + 4 * M.d * x ^ 3 + 4 * M.e * x ^ 2 * y + 4 * M.f * x * y ^ 2) * r1
    + (2 * M.d ^ 2 * x ^ 4 + 8 * M.a * M.d * x ^ 3 * y + 8 * M.d * M.e * x ^ 3 * y
      + 4 * M.b * M.d * x ^ 2 * y ^ 2 + 4 * M.e ^ 2 * x ^ 2 * y ^ 2 + 4 * M.d * M.f * x ^ 2 * y ^ 2
      + 4 * M.e * M.f * x * y ^ 3 + 2 * M.f ^ 2 * y ^ 4
      + 4 * M.d * x ^ 2 * y + 4 * M.e * x * y ^ 2 + 4 * M.f * y ^ 3) * r2
    + (2 * M.d * x ^ 4 + 4 * M.e * x ^ 3 * y + 12 * M.f * x ^ 2 * y ^ 2
      - 8 * M.c * x * y ^ 3 - 4 * x ^ 2 * y) * r3
    + (-4 * M.c * y ^ 4 - 8 * x * y ^ 2) * r4
    + (-2 * M.f * y ^ 4 - 4 * y ^ 3) * r5

/-- Macaulay2 `ChangeMatrix` exact ideal-membership certificate for the 1st coordinate of
`F(G(x, y)) = (x, y)`, cleared of denominators (factor `4`) over ANY commutative ring `R`. -/
theorem wang_quad_4x_right_inv_fst (h : M.IsKellerQuad) (x y : R) :
    4 * (M.H1 (x - M.H1 x y) (y - M.H2 x y) - M.H1 x y) = 0 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  simp only [H1, H2]
  linear_combination
    (2 * M.a ^ 2 * x ^ 4 + 2 * M.b * M.d * x ^ 4 - M.a * M.e * x ^ 4 + 2 * M.d * M.f * x ^ 4
      - 8 * M.a * M.f * x ^ 3 * y + 4 * M.a * M.c * x ^ 2 * y ^ 2 + 4 * M.c * M.e * x ^ 2 * y ^ 2
      + 16 * M.f ^ 2 * x ^ 2 * y ^ 2 + 4 * M.b * M.c * x * y ^ 3 + 2 * M.c ^ 2 * y ^ 4
      - 4 * M.a * x ^ 3 + 8 * M.f * x ^ 2 * y - 4 * M.c * x * y ^ 2) * r1
    + (-M.d * M.e * x ^ 4 + 8 * M.a ^ 2 * x ^ 3 * y + 4 * M.b * M.d * x ^ 3 * y
      + 4 * M.a * M.e * x ^ 3 * y + 4 * M.a * M.b * x ^ 2 * y ^ 2 - 8 * M.c * M.d * x ^ 2 * y ^ 2
      + 4 * M.b * M.e * x ^ 2 * y ^ 2 - 4 * M.a * M.f * x ^ 2 * y ^ 2
      - 8 * M.e * M.f * x ^ 2 * y ^ 2 + 4 * M.b * M.f * x * y ^ 3 + 2 * M.c * M.f * y ^ 4
      - 12 * M.a * x ^ 2 * y - 4 * M.e * x ^ 2 * y - 4 * M.b * x * y ^ 2 - 4 * M.c * y ^ 3) * r2
    + (M.e * x ^ 4 - 12 * M.c * x ^ 2 * y ^ 2 + 4 * x ^ 3) * r3
    + (-4 * M.d * x ^ 4 - 24 * M.f * x ^ 2 * y ^ 2 + 8 * x ^ 2 * y) * r4
    + (-8 * M.d * x ^ 3 * y - 8 * M.f * x * y ^ 3 + 2 * M.c * y ^ 4 + 4 * x * y ^ 2) * r5

/-- Macaulay2 `ChangeMatrix` exact ideal-membership certificate for the 2nd coordinate of
`F(G(x, y)) = (x, y)`, cleared of denominators (factor `4`) over ANY commutative ring `R`. -/
theorem wang_quad_4x_right_inv_snd (h : M.IsKellerQuad) (x y : R) :
    4 * (M.H2 (x - M.H1 x y) (y - M.H2 x y) - M.H2 x y) = 0 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  simp only [H1, H2]
  linear_combination
    (2 * M.a * M.d * x ^ 4 - 8 * M.d * M.f * x ^ 3 * y + 4 * M.c * M.d * x ^ 2 * y ^ 2
      - 4 * M.e * M.f * x ^ 2 * y ^ 2 + 4 * M.c * M.e * x * y ^ 3 + 2 * M.c * M.f * y ^ 4
      - 4 * M.d * x ^ 3 - 4 * M.e * x ^ 2 * y - 4 * M.f * x * y ^ 2) * r1
    + (2 * M.d ^ 2 * x ^ 4 + 8 * M.a * M.d * x ^ 3 * y + 8 * M.d * M.e * x ^ 3 * y
      + 4 * M.b * M.d * x ^ 2 * y ^ 2 + 4 * M.e ^ 2 * x ^ 2 * y ^ 2 + 4 * M.d * M.f * x ^ 2 * y ^ 2
      + 4 * M.e * M.f * x * y ^ 3 + 2 * M.f ^ 2 * y ^ 4
      - 4 * M.d * x ^ 2 * y - 4 * M.e * x * y ^ 2 - 4 * M.f * y ^ 3) * r2
    + (2 * M.d * x ^ 4 + 4 * M.e * x ^ 3 * y + 12 * M.f * x ^ 2 * y ^ 2
      - 8 * M.c * x * y ^ 3 + 4 * x ^ 2 * y) * r3
    + (-4 * M.c * y ^ 4 + 8 * x * y ^ 2) * r4
    + (-2 * M.f * y ^ 4 + 4 * y ^ 3) * r5

end CommRingProps

section FieldProps

variable {K : Type*} [Field K] (M : QuadMap K)

private lemma four_ne_zero_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h4 : (4 : K) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

/-- **Wang's 2D Quadratic Jacobian Theorem (Left Inverse):**
Over any field `K` of characteristic `≠ 2`, every normalized quadratic Keller map satisfies
`G(F(p)) = p` identically. -/
theorem wang_quad_left_inv (h2 : (2 : K) ≠ 0) (h : M.IsKellerQuad) (p : K × K) :
    M.invEval (M.eval p) = p := by
  obtain ⟨x, y⟩ := p
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_two_ne_zero h2
  have h1 : M.H1 (x + M.H1 x y) (y + M.H2 x y) - M.H1 x y = 0 :=
    (mul_eq_zero.mp (M.wang_quad_4x_left_inv_fst h x y)).resolve_left h4
  have h2' : M.H2 (x + M.H1 x y) (y + M.H2 x y) - M.H2 x y = 0 :=
    (mul_eq_zero.mp (M.wang_quad_4x_left_inv_snd h x y)).resolve_left h4
  refine Prod.ext ?_ ?_ <;> simp only [eval, invEval]
  · linear_combination -h1
  · linear_combination -h2'

/-- **Wang's 2D Quadratic Jacobian Theorem (Right Inverse):**
Over any field `K` of characteristic `≠ 2`, every normalized quadratic Keller map satisfies
`F(G(p)) = p` identically. -/
theorem wang_quad_right_inv (h2 : (2 : K) ≠ 0) (h : M.IsKellerQuad) (p : K × K) :
    M.eval (M.invEval p) = p := by
  obtain ⟨x, y⟩ := p
  have h4 : (4 : K) ≠ 0 := four_ne_zero_of_two_ne_zero h2
  have h1 : M.H1 (x - M.H1 x y) (y - M.H2 x y) - M.H1 x y = 0 :=
    (mul_eq_zero.mp (M.wang_quad_4x_right_inv_fst h x y)).resolve_left h4
  have h2' : M.H2 (x - M.H1 x y) (y - M.H2 x y) - M.H2 x y = 0 :=
    (mul_eq_zero.mp (M.wang_quad_4x_right_inv_snd h x y)).resolve_left h4
  refine Prod.ext ?_ ?_ <;> simp only [eval, invEval]
  · linear_combination h1
  · linear_combination h2'

/-- Full polynomial equivalence (`Equiv`) for any normalized 2D quadratic Keller map over a field
of characteristic `≠ 2`. -/
def wangQuadEquiv (h2 : (2 : K) ≠ 0) (h : M.IsKellerQuad) : (K × K) ≃ (K × K) where
  toFun := M.eval
  invFun := M.invEval
  left_inv := M.wang_quad_left_inv h2 h
  right_inv := M.wang_quad_right_inv h2 h

/-- Affine-linear reduction: composing a normalized quadratic Keller map with any invertible
affine transformation `p ↦ t + A • p` (`A ∈ GL₂(K)`) yields a bijective degree-≤2 polynomial map
with explicit polynomial inverse. -/
theorem wang_affine_quad_bijective (h2 : (2 : K) ≠ 0) (h : M.IsKellerQuad)
    (L : (K × K) ≃ (K × K)) (t : K × K) :
    let F : (K × K) → (K × K) := fun p =>
      let q := L (M.eval p)
      (q.1 + t.1, q.2 + t.2)
    let G : (K × K) → (K × K) := fun p =>
      M.invEval (L.symm (p.1 - t.1, p.2 - t.2))
    (∀ p, G (F p) = p) ∧ (∀ p, F (G p) = p) := by
  refine ⟨?_, ?_⟩
  · intro p
    have hsub : ((L (M.eval p)).1 + t.1 - t.1, (L (M.eval p)).2 + t.2 - t.2) = L (M.eval p) := by
      refine Prod.ext ?_ ?_ <;> ring
    dsimp only
    rw [hsub, L.symm_apply_apply, M.wang_quad_left_inv h2 h]
  · intro p
    dsimp only
    rw [M.wang_quad_right_inv h2 h, L.apply_symm_apply]
    refine Prod.ext ?_ ?_ <;> ring

end FieldProps

end QuadMap

section RankOneHigherDegree

variable {R : Type*} [CommRing R]

/-- Arbitrary-degree `d ≥ 1` rank-1 homogeneous Keller map:
`F(x, y) = (x - v (u x + v y)^d, y + u (u x + v y)^d)`. -/
def rankOneKeller (u v : R) (d : ℕ) (p : R × R) : R × R :=
  (p.1 - v * (u * p.1 + v * p.2) ^ d, p.2 + u * (u * p.1 + v * p.2) ^ d)

/-- Explicit polynomial inverse of `rankOneKeller` (same degree `d`!). -/
def rankOneKellerInv (u v : R) (d : ℕ) (p : R × R) : R × R :=
  (p.1 + v * (u * p.1 + v * p.2) ^ d, p.2 - u * (u * p.1 + v * p.2) ^ d)

/-- Jacobian matrix of `rankOneKeller u v d` for `d ≥ 1` (using `d` written as `m + 1`). -/
def rankOneJac (u v : R) (m : ℕ) (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  let s : R := ((m + 1 : ℕ) : R) * (u * x + v * y) ^ m
  !![1 - v * u * s, -(v ^ 2 * s);
     u ^ 2 * s, 1 + u * v * s]

/-- `rankOneKeller` has Jacobian determinant identically `1` for every degree `m + 1 ≥ 1`. -/
theorem rankOneJac_det (u v : R) (m : ℕ) (x y : R) :
    (rankOneJac u v m x y).det = 1 := by
  simp only [rankOneJac, Matrix.det_fin_two_of]
  ring

/-- Invariance of the linear form `u x + v y` under `rankOneKeller`. -/
theorem rankOne_linear_invariant (u v : R) (d : ℕ) (p : R × R) :
    u * (rankOneKeller u v d p).1 + v * (rankOneKeller u v d p).2 = u * p.1 + v * p.2 := by
  simp only [rankOneKeller]
  ring

/-- Left inverse `rankOneKellerInv ∘ rankOneKeller = id` for all degrees `d : ℕ`. -/
theorem rankOneKeller_left_inv (u v : R) (d : ℕ) (p : R × R) :
    rankOneKellerInv u v d (rankOneKeller u v d p) = p := by
  have hinv := rankOne_linear_invariant u v d p
  refine Prod.ext ?_ ?_ <;> simp only [rankOneKellerInv, rankOneKeller] <;> ring

/-- Right inverse `rankOneKeller ∘ rankOneKellerInv = id` for all degrees `d : ℕ`. -/
theorem rankOneKeller_right_inv (u v : R) (d : ℕ) (p : R × R) :
    rankOneKeller u v d (rankOneKellerInv u v d p) = p := by
  refine Prod.ext ?_ ?_ <;> simp only [rankOneKeller, rankOneKellerInv] <;> ring

end RankOneHigherDegree

section Druzkowski3D

variable {R : Type*} [CommRing R] (a b c : R)

/-- 3D strictly upper-triangular Drużkowski cubic-linear map
`F(x, y, z) = (x + (a y + b z)³, y + (c z)³, z)`. -/
def druzF (p : R × R × R) : R × R × R :=
  (p.1 + (a * p.2.1 + b * p.2.2) ^ 3, p.2.1 + (c * p.2.2) ^ 3, p.2.2)

/-- Exact degree-9 polynomial inverse of `druzF`. -/
def druzInv (p : R × R × R) : R × R × R :=
  (p.1 - (a * (p.2.1 - (c * p.2.2) ^ 3) + b * p.2.2) ^ 3, p.2.1 - (c * p.2.2) ^ 3, p.2.2)

/-- Jacobian matrix of the 3D Drużkowski triangular map `druzF`. -/
def druzJac (y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 3 * a * (a * y + b * z) ^ 2, 3 * b * (a * y + b * z) ^ 2;
     0, 1, 3 * c ^ 3 * z ^ 2;
     0, 0, 1]

/-- `druzJac` has constant determinant `1` identically. -/
theorem druzJac_det (y z : R) : (druzJac a b c y z).det = 1 := by
  simp [druzJac, Matrix.det_fin_three]

/-- Left inverse `druzInv ∘ druzF = id`. -/
theorem druzInv_druzF (p : R × R × R) : druzInv a b c (druzF a b c p) = p := by
  obtain ⟨x, y, z⟩ := p
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [druzF, druzInv] <;> ring

/-- Right inverse `druzF ∘ druzInv = id`. -/
theorem druzF_druzInv (p : R × R × R) : druzF a b c (druzInv a b c p) = p := by
  obtain ⟨x, y, z⟩ := p
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [druzF, druzInv] <;> ring

end Druzkowski3D

#print axioms mul_self_eq_trace_det
#print axioms mul_self_eq_zero_of_trace_det_zero
#print axioms jacobian_chain_det_mul
#print axioms keller_det_one_comp
#print axioms QuadMap.det_jacobian_sub_one
#print axioms QuadMap.det_eq_one_of_isKellerQuad
#print axioms QuadMap.hessJ_trace
#print axioms QuadMap.hessJ_det
#print axioms QuadMap.hessJ_sq
#print axioms QuadMap.wang_quad_4x_left_inv_fst
#print axioms QuadMap.wang_quad_4x_left_inv_snd
#print axioms QuadMap.wang_quad_4x_right_inv_fst
#print axioms QuadMap.wang_quad_4x_right_inv_snd
#print axioms QuadMap.wang_quad_left_inv
#print axioms QuadMap.wang_quad_right_inv
#print axioms QuadMap.wang_affine_quad_bijective
#print axioms rankOneJac_det
#print axioms rankOne_linear_invariant
#print axioms rankOneKeller_left_inv
#print axioms rankOneKeller_right_inv
#print axioms druzJac_det
#print axioms druzInv_druzF
#print axioms druzF_druzInv

end Wave18OpenCodeM2.JacobianConjectureM2Nullstellensatz
