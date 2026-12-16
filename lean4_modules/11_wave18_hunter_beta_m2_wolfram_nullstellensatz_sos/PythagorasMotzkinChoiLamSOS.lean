import Mathlib

/-!
# Quantitative Pythagoras Number & Extremal PSD-non-SOS Cone (Module #143)

Open Conjecture Reference: Quantitative Hilbert 17th / Pythagoras Number & Blekherman-Reznick
SOS-Cone Conjectures (Pfister 1967; Cassels-Ellison-Pfister 1971; Choi-Lam 1977; Reznick 1995;
Blekherman 2006). While Artin (1927) resolved Hilbert's 17th problem qualitatively, the exact
Pythagoras number `p(ℝ(x, y, z)) ∈ {5, 6, 7, 8}` and minimal rational SOS denominators/lengths
for extremal PSD-non-SOS forms in `≥ 3` variables remain strictly OPEN.

## Epistemic Classification (MATH-INV-01)
**Tier 2 — Certified Non-SOS Obstructions, Rational SOS Witnesses & Positive Boundary:**
1. **Unconditional Nonnegativity (PSD):** Machine-checked proofs that Motzkin's ternary sextic `M`,
   Choi-Lam's ternary sextic `S`, and Choi-Lam's quaternary quartic `Q` are globally nonnegative.
2. **Unified Newton-Polytope Half-Support Engine (`MvPolynomial`):**
   Base-`K` additive weight maximization proving that for any `P = ∑ (f_i)²` vanishing above linear
   weight `2 * B`, every summand `f_i` vanishes above weight `B`.
3. **Unconditional Non-SOS Impossibility Theorems (`¬ IsPolySOS`):**
   Machine-checked proofs in `MvPolynomial (Fin 3) ℝ` and `MvPolynomial (Fin 4) ℝ` that NONE of
   Motzkin's sextic `M`, Choi-Lam's ternary sextic `S`, or Choi-Lam's quaternary quartic `Q` is
   a finite sum of polynomial squares over `ℝ`.
4. **Exact WolframScript-Certified Rational SOS Witnesses (Artin-Pfister Bounds):**
   - `(x² + y²) * M(x, y, z)` = exact sum of **3** polynomial squares.
   - `2 * (x² + y² + z²) * S(x, y, z)` = exact sum of **6** polynomial squares (and 5 squares × 4).
   - `2 * (x² + y² + z²) * Q(w, x, y, z)` = exact sum of **9** unweighted integer-coeff squares.
5. **Hilbert's Positive Boundary (`ternary_quadratic_psd_is_sos_three`):**
   Every PSD ternary quadratic form over `ℝ` IS a sum of at most 3 squares of linear forms.
-/

namespace Wave18OpenCodeM2.PythagorasMotzkinChoiLamSOS

open MvPolynomial

/-- A multivariate real polynomial is a finite sum of squares of polynomials. -/
def IsPolySOS {σ : Type*} (P : MvPolynomial σ ℝ) : Prop :=
  ∃ (s : Finset ℕ) (f : ℕ → MvPolynomial σ ℝ), P = ∑ i ∈ s, (f i) ^ 2

section NonnegativityAndRationalSOS

/-- Motzkin's ternary sextic `M(x, y, z) = x⁴y² + x²y⁴ + z⁶ - 3 x²y²z²`. -/
def motzkinEval (x y z : ℝ) : ℝ :=
  x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + z ^ 6 - 3 * x ^ 2 * y ^ 2 * z ^ 2

/-- Choi-Lam's ternary sextic `S(x, y, z) = x⁴y² + y⁴z² + z⁴x² - 3 x²y²z²`. -/
def choiLam3Eval (x y z : ℝ) : ℝ :=
  x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 - 3 * x ^ 2 * y ^ 2 * z ^ 2

/-- Choi-Lam's quaternary quartic `Q(w, x, y, z) = w⁴ + x²y² + y²z² + z²x² - 4 wxyz`. -/
def choiLam4Eval (w x y z : ℝ) : ℝ :=
  w ^ 4 + x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 - 4 * w * x * y * z

/-- Exact WolframScript-certified 3-square rational SOS identity for Motzkin's sextic:
`(x² + y²) * M(x, y, z)` is a sum of 3 polynomial squares over `ℤ[x, y, z]`. -/
theorem motzkin_three_squares_rational_sos (x y z : ℝ) :
    (x ^ 2 + y ^ 2) * motzkinEval x y z =
      (x * y * (x ^ 2 + y ^ 2 - 2 * z ^ 2)) ^ 2 +
      (x * z * (y ^ 2 - z ^ 2)) ^ 2 +
      (y * z * (x ^ 2 - z ^ 2)) ^ 2 := by
  simp only [motzkinEval]
  ring

/-- Exact WolframScript-certified 6-square rational SOS identity for Choi-Lam's ternary sextic. -/
theorem choiLam3_six_squares_rational_sos (x y z : ℝ) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2) * choiLam3Eval x y z =
      2 * (x ^ 3 * y - x * y * z ^ 2) ^ 2 +
      2 * (y ^ 3 * z - x ^ 2 * y * z) ^ 2 +
      2 * (z ^ 3 * x - x * y ^ 2 * z) ^ 2 +
      (x ^ 2 * y ^ 2 - y ^ 2 * z ^ 2) ^ 2 +
      (y ^ 2 * z ^ 2 - z ^ 2 * x ^ 2) ^ 2 +
      (z ^ 2 * x ^ 2 - x ^ 2 * y ^ 2) ^ 2 := by
  simp only [choiLam3Eval]
  ring

/-- Exact WolframScript-certified 9-square rational SOS identity for Choi-Lam's quaternary quartic:
`2 * (x² + y² + z²) * Q(w, x, y, z)` is an unweighted sum of 9 integer-coefficient squares. -/
theorem choiLam4_nine_squares_rational_sos (w x y z : ℝ) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2) * choiLam4Eval w x y z =
      (x * (w ^ 2 - y ^ 2)) ^ 2 +
      (x * (w ^ 2 - z ^ 2)) ^ 2 +
      (y * (w ^ 2 - z ^ 2)) ^ 2 +
      (y * (w ^ 2 - x ^ 2)) ^ 2 +
      (z * (w ^ 2 - x ^ 2)) ^ 2 +
      (z * (w ^ 2 - y ^ 2)) ^ 2 +
      (x * (y ^ 2 + z ^ 2) - 2 * w * y * z) ^ 2 +
      (y * (z ^ 2 + x ^ 2) - 2 * w * z * x) ^ 2 +
      (z * (x ^ 2 + y ^ 2) - 2 * w * x * y) ^ 2 := by
  simp only [choiLam4Eval]
  ring

/-- Motzkin's ternary sextic is globally nonnegative on `ℝ³`. -/
theorem motzkin_nonneg (x y z : ℝ) : 0 ≤ motzkinEval x y z := by
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx; subst hy
    simp only [motzkinEval]
    ring_nf
    positivity
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    have hmul : 0 ≤ (x ^ 2 + y ^ 2) * motzkinEval x y z := by
      rw [motzkin_three_squares_rational_sos]
      positivity
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- Choi-Lam's ternary sextic is globally nonnegative on `ℝ³`. -/
theorem choiLam3_nonneg (x y z : ℝ) : 0 ≤ choiLam3Eval x y z := by
  by_cases hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx
    simp only [choiLam3Eval]
    ring_nf
    positivity
  · have hpos : 0 < 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      have : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxyz)
      linarith
    have hmul : 0 ≤ 2 * (x ^ 2 + y ^ 2 + z ^ 2) * choiLam3Eval x y z := by
      rw [choiLam3_six_squares_rational_sos]
      positivity
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- Choi-Lam's quaternary quartic is globally nonnegative on `ℝ⁴`. -/
theorem choiLam4_nonneg (w x y z : ℝ) : 0 ≤ choiLam4Eval w x y z := by
  by_cases hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx
    simp only [choiLam4Eval]
    ring_nf
    positivity
  · have hpos : 0 < 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
      have : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxyz)
      linarith
    have hmul : 0 ≤ 2 * (x ^ 2 + y ^ 2 + z ^ 2) * choiLam4Eval w x y z := by
      rw [choiLam4_nine_squares_rational_sos]
      positivity
    exact nonneg_of_mul_nonneg_right hmul hpos

end NonnegativityAndRationalSOS

section NewtonPolytopeEngine

private lemma finset_sum_sq_eq_zero_iff {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, (g i) ^ 2 = 0) ↔ ∀ i ∈ s, g i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))]
  exact ⟨fun h i hi => sq_eq_zero_iff.mp (h i hi), fun h i hi => by rw [h i hi]; ring⟩

/-- Coefficient of a sum of polynomial squares via `Finset.HasAntidiagonal.antidiagonal`. -/
private lemma coeff_sum_sq {σ : Type*} [DecidableEq σ] (s : Finset ℕ) (f : ℕ → MvPolynomial σ ℝ)
    (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (∑ i ∈ s, (f i) ^ 2) =
      ∑ i ∈ s, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
        MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i) := by
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, MvPolynomial.coeff_mul]

/-- Base-`K` additive encoding for `Fin 3 →₀ ℕ` preserving linear weight `w` and injective on
monomials with all coordinates `< K`. -/
private def baseK3 (w : (Fin 3 →₀ ℕ) → ℕ) (K : ℕ) (m : Fin 3 →₀ ℕ) : ℕ :=
  w m * K ^ 3 + m 0 * K ^ 2 + m 1 * K + m 2

private lemma baseK3_add (w : (Fin 3 →₀ ℕ) → ℕ)
    (hw : ∀ a b, w (a + b) = w a + w b) (K : ℕ) (a b : Fin 3 →₀ ℕ) :
    baseK3 w K (a + b) = baseK3 w K a + baseK3 w K b := by
  simp only [baseK3, hw, Finsupp.add_apply]
  ring

private lemma baseK3_inj (w : (Fin 3 →₀ ℕ) → ℕ) (K : ℕ) {a b : Fin 3 →₀ ℕ}
    (ha0 : a 0 < K) (ha1 : a 1 < K) (ha2 : a 2 < K)
    (hb0 : b 0 < K) (hb1 : b 1 < K) (hb2 : b 2 < K)
    (heq : baseK3 w K a = baseK3 w K b) : a = b := by
  simp only [baseK3] at heq
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) ha0
  have h2 : a 2 = b 2 := by
    have hmod : (w a * K ^ 3 + a 0 * K ^ 2 + a 1 * K + a 2) % K =
        (w b * K ^ 3 + b 0 * K ^ 2 + b 1 * K + b 2) % K := congrArg (· % K) heq
    have lhs : (w a * K ^ 3 + a 0 * K ^ 2 + a 1 * K + a 2) % K = a 2 := by
      have : w a * K ^ 3 + a 0 * K ^ 2 + a 1 * K + a 2 =
          a 2 + K * (w a * K ^ 2 + a 0 * K + a 1) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
    have rhs : (w b * K ^ 3 + b 0 * K ^ 2 + b 1 * K + b 2) % K = b 2 := by
      have : w b * K ^ 3 + b 0 * K ^ 2 + b 1 * K + b 2 =
          b 2 + K * (w b * K ^ 2 + b 0 * K + b 1) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb2]
    omega
  have h10 : w a * K ^ 2 + a 0 * K + a 1 = w b * K ^ 2 + b 0 * K + b 1 := by
    have hmul : K * (w a * K ^ 2 + a 0 * K + a 1) = K * (w b * K ^ 2 + b 0 * K + b 1) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left hK hmul
  have h1 : a 1 = b 1 := by
    have hmod : (w a * K ^ 2 + a 0 * K + a 1) % K = (w b * K ^ 2 + b 0 * K + b 1) % K :=
      congrArg (· % K) h10
    have lhs : (w a * K ^ 2 + a 0 * K + a 1) % K = a 1 := by
      have : w a * K ^ 2 + a 0 * K + a 1 = a 1 + K * (w a * K + a 0) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
    have rhs : (w b * K ^ 2 + b 0 * K + b 1) % K = b 1 := by
      have : w b * K ^ 2 + b 0 * K + b 1 = b 1 + K * (w b * K + b 0) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
    omega
  have h0w : w a * K + a 0 = w b * K + b 0 := by
    have hmul : K * (w a * K + a 0) = K * (w b * K + b 0) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hK hmul
  have h0 : a 0 = b 0 := by
    have hmod : (w a * K + a 0) % K = (w b * K + b 0) % K := congrArg (· % K) h0w
    have lhs : (w a * K + a 0) % K = a 0 := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
    have rhs : (w b * K + b 0) % K = b 0 := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]
    omega
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- **Newton-Polytope Half-Support Theorem (3 variables):**
If `∑ i ∈ s, (f i)²` has zero coefficient on every monomial of linear weight `> 2 * B`, then every
summand `f i` (`i ∈ s`) has zero coefficient on every monomial of weight `> B`. -/
theorem newton_half_support_fin3 {s : Finset ℕ} {f : ℕ → MvPolynomial (Fin 3) ℝ}
    (w : (Fin 3 →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) = w a + w b) (B : ℕ)
    (hvan : ∀ d : Fin 3 →₀ ℕ, 2 * B < w d → MvPolynomial.coeff d (∑ i ∈ s, (f i) ^ 2) = 0) :
    ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, B < w m → MvPolynomial.coeff m (f i) = 0 := by
  intro i₀ hi₀ m₀ hm₀
  by_contra hne
  let S : Finset (Fin 3 →₀ ℕ) := s.biUnion (fun i => (f i).support)
  have hm₀S : m₀ ∈ S := Finset.mem_biUnion.mpr ⟨i₀, hi₀, MvPolynomial.mem_support_iff.mpr hne⟩
  have hSne : S.Nonempty := ⟨m₀, hm₀S⟩
  let K : ℕ := S.sup (fun m => m 0 + m 1 + m 2) + 1
  have hKlt : ∀ m ∈ S, m 0 < K ∧ m 1 < K ∧ m 2 < K := by
    intro m hm
    have hle : m 0 + m 1 + m 2 ≤ S.sup (fun m => m 0 + m 1 + m 2) :=
      Finset.le_sup (f := fun m => m 0 + m 1 + m 2) hm
    omega
  obtain ⟨mMax, hmMaxS, hmMax⟩ := Finset.exists_max_image S (baseK3 w K) hSne
  have hwmMax : B < w mMax := by
    by_contra hle
    push Not at hle
    have h1 := hmMax m₀ hm₀S
    have hmLt := hKlt mMax hmMaxS
    have hKpos : 0 < K := by omega
    have htail : mMax 0 * K ^ 2 + mMax 1 * K + mMax 2 < K ^ 3 := by
      have t1 : mMax 0 * K ^ 2 ≤ (K - 1) * K ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      have t2 : mMax 1 * K ≤ (K - 1) * K :=
        Nat.mul_le_mul_right _ (by omega)
      have t3 : mMax 2 ≤ K - 1 := by omega
      have hK3 : (K - 1) * K ^ 2 + (K - 1) * K + (K - 1) + 1 = K ^ 3 := by
        dsimp only [K]
        simp only [Nat.add_sub_cancel]
        ring
      omega
    have hstep : baseK3 w K mMax < (w mMax + 1) * K ^ 3 := by
      simp only [baseK3]
      have : (w mMax + 1) * K ^ 3 = w mMax * K ^ 3 + K ^ 3 := by ring
      omega
    have hstep2 : (w mMax + 1) * K ^ 3 ≤ w m₀ * K ^ 3 :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep3 : w m₀ * K ^ 3 ≤ baseK3 w K m₀ := by
      simp only [baseK3]; omega
    omega
  have hzero : MvPolynomial.coeff (mMax + mMax) (∑ i ∈ s, (f i) ^ 2) = 0 :=
    hvan (mMax + mMax) (by rw [hw]; omega)
  rw [coeff_sum_sq] at hzero
  have hdiag : ∀ i ∈ s,
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (mMax + mMax),
        MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
      (MvPolynomial.coeff mMax (f i)) ^ 2 := by
    intro i hi
    rw [Finset.sum_eq_single (mMax, mMax)]
    · ring
    · intro x hx hxne
      by_cases h1 : MvPolynomial.coeff x.1 (f i) = 0
      · simp [h1]
      · by_cases h2 : MvPolynomial.coeff x.2 (f i) = 0
        · simp [h2]
        · exfalso
          have hx1S : x.1 ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, MvPolynomial.mem_support_iff.mpr h1⟩
          have hx2S : x.2 ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, MvPolynomial.mem_support_iff.mpr h2⟩
          have hsum : x.1 + x.2 = mMax + mMax := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hPhiSum : baseK3 w K x.1 + baseK3 w K x.2 = baseK3 w K mMax + baseK3 w K mMax := by
            rw [← baseK3_add w hw K, hsum, baseK3_add w hw K]
          have hle1 := hmMax x.1 hx1S
          have hle2 := hmMax x.2 hx2S
          have heq1 : baseK3 w K x.1 = baseK3 w K mMax := by omega
          have heq2 : baseK3 w K x.2 = baseK3 w K mMax := by omega
          have hlt1 := hKlt x.1 hx1S
          have hlt2 := hKlt x.2 hx2S
          have hltM := hKlt mMax hmMaxS
          have eq1 : x.1 = mMax :=
            baseK3_inj w K hlt1.1 hlt1.2.1 hlt1.2.2 hltM.1 hltM.2.1 hltM.2.2 heq1
          have eq2 : x.2 = mMax :=
            baseK3_inj w K hlt2.1 hlt2.2.1 hlt2.2.2 hltM.1 hltM.2.1 hltM.2.2 heq2
          exact hxne (Prod.ext eq1 eq2)
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
  rw [Finset.sum_congr rfl hdiag] at hzero
  have hall := (finset_sum_sq_eq_zero_iff s (fun i => MvPolynomial.coeff mMax (f i))).mp hzero
  obtain ⟨iMax, hiMaxS, hiMaxMem⟩ := Finset.mem_biUnion.mp hmMaxS
  exact (MvPolynomial.mem_support_iff.mp hiMaxMem) (hall iMax hiMaxS)

/-- Base-`K` additive encoding for `Fin 4 →₀ ℕ`. -/
private def baseK4 (w : (Fin 4 →₀ ℕ) → ℕ) (K : ℕ) (m : Fin 4 →₀ ℕ) : ℕ :=
  w m * K ^ 4 + m 0 * K ^ 3 + m 1 * K ^ 2 + m 2 * K + m 3

private lemma baseK4_add (w : (Fin 4 →₀ ℕ) → ℕ)
    (hw : ∀ a b, w (a + b) = w a + w b) (K : ℕ) (a b : Fin 4 →₀ ℕ) :
    baseK4 w K (a + b) = baseK4 w K a + baseK4 w K b := by
  simp only [baseK4, hw, Finsupp.add_apply]
  ring

private lemma baseK4_inj (w : (Fin 4 →₀ ℕ) → ℕ) (K : ℕ) {a b : Fin 4 →₀ ℕ}
    (ha0 : a 0 < K) (ha1 : a 1 < K) (ha2 : a 2 < K) (ha3 : a 3 < K)
    (hb0 : b 0 < K) (hb1 : b 1 < K) (hb2 : b 2 < K) (hb3 : b 3 < K)
    (heq : baseK4 w K a = baseK4 w K b) : a = b := by
  simp only [baseK4] at heq
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) ha0
  have h3 : a 3 = b 3 := by
    have hmod := congrArg (· % K) heq
    have lhs : (w a * K ^ 4 + a 0 * K ^ 3 + a 1 * K ^ 2 + a 2 * K + a 3) % K = a 3 := by
      have : w a * K ^ 4 + a 0 * K ^ 3 + a 1 * K ^ 2 + a 2 * K + a 3 =
          a 3 + K * (w a * K ^ 3 + a 0 * K ^ 2 + a 1 * K + a 2) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha3]
    have rhs : (w b * K ^ 4 + b 0 * K ^ 3 + b 1 * K ^ 2 + b 2 * K + b 3) % K = b 3 := by
      have : w b * K ^ 4 + b 0 * K ^ 3 + b 1 * K ^ 2 + b 2 * K + b 3 =
          b 3 + K * (w b * K ^ 3 + b 0 * K ^ 2 + b 1 * K + b 2) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb3]
    omega
  have h210 : w a * K ^ 3 + a 0 * K ^ 2 + a 1 * K + a 2 =
      w b * K ^ 3 + b 0 * K ^ 2 + b 1 * K + b 2 :=
    Nat.eq_of_mul_eq_mul_left hK (by linarith)
  have h2 : a 2 = b 2 := by
    have hmod := congrArg (· % K) h210
    have lhs : (w a * K ^ 3 + a 0 * K ^ 2 + a 1 * K + a 2) % K = a 2 := by
      have : w a * K ^ 3 + a 0 * K ^ 2 + a 1 * K + a 2 =
          a 2 + K * (w a * K ^ 2 + a 0 * K + a 1) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
    have rhs : (w b * K ^ 3 + b 0 * K ^ 2 + b 1 * K + b 2) % K = b 2 := by
      have : w b * K ^ 3 + b 0 * K ^ 2 + b 1 * K + b 2 =
          b 2 + K * (w b * K ^ 2 + b 0 * K + b 1) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb2]
    omega
  have h10 : w a * K ^ 2 + a 0 * K + a 1 = w b * K ^ 2 + b 0 * K + b 1 :=
    Nat.eq_of_mul_eq_mul_left hK (by linarith)
  have h1 : a 1 = b 1 := by
    have hmod := congrArg (· % K) h10
    have lhs : (w a * K ^ 2 + a 0 * K + a 1) % K = a 1 := by
      have : w a * K ^ 2 + a 0 * K + a 1 = a 1 + K * (w a * K + a 0) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
    have rhs : (w b * K ^ 2 + b 0 * K + b 1) % K = b 1 := by
      have : w b * K ^ 2 + b 0 * K + b 1 = b 1 + K * (w b * K + b 0) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
    omega
  have h0w : w a * K + a 0 = w b * K + b 0 :=
    Nat.eq_of_mul_eq_mul_left hK (by linarith)
  have h0 : a 0 = b 0 := by
    have hmod := congrArg (· % K) h0w
    have lhs : (w a * K + a 0) % K = a 0 := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
    have rhs : (w b * K + b 0) % K = b 0 := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]
    omega
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **Newton-Polytope Half-Support Theorem (4 variables):**
If `∑ i ∈ s, (f i)²` has zero coefficient on every monomial of linear weight `> 2 * B`, then every
summand `f i` (`i ∈ s`) has zero coefficient on every monomial of weight `> B`. -/
theorem newton_half_support_fin4 {s : Finset ℕ} {f : ℕ → MvPolynomial (Fin 4) ℝ}
    (w : (Fin 4 →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) = w a + w b) (B : ℕ)
    (hvan : ∀ d : Fin 4 →₀ ℕ, 2 * B < w d → MvPolynomial.coeff d (∑ i ∈ s, (f i) ^ 2) = 0) :
    ∀ i ∈ s, ∀ m : Fin 4 →₀ ℕ, B < w m → MvPolynomial.coeff m (f i) = 0 := by
  intro i₀ hi₀ m₀ hm₀
  by_contra hne
  let S : Finset (Fin 4 →₀ ℕ) := s.biUnion (fun i => (f i).support)
  have hm₀S : m₀ ∈ S := Finset.mem_biUnion.mpr ⟨i₀, hi₀, MvPolynomial.mem_support_iff.mpr hne⟩
  have hSne : S.Nonempty := ⟨m₀, hm₀S⟩
  let K : ℕ := S.sup (fun m => m 0 + m 1 + m 2 + m 3) + 1
  have hKlt : ∀ m ∈ S, m 0 < K ∧ m 1 < K ∧ m 2 < K ∧ m 3 < K := by
    intro m hm
    have hle : m 0 + m 1 + m 2 + m 3 ≤ S.sup (fun m => m 0 + m 1 + m 2 + m 3) :=
      Finset.le_sup (f := fun m => m 0 + m 1 + m 2 + m 3) hm
    omega
  obtain ⟨mMax, hmMaxS, hmMax⟩ := Finset.exists_max_image S (baseK4 w K) hSne
  have hwmMax : B < w mMax := by
    by_contra hle
    push Not at hle
    have h1 := hmMax m₀ hm₀S
    have hmLt := hKlt mMax hmMaxS
    have htail : mMax 0 * K ^ 3 + mMax 1 * K ^ 2 + mMax 2 * K + mMax 3 < K ^ 4 := by
      have t0 : mMax 0 * K ^ 3 ≤ (K - 1) * K ^ 3 := Nat.mul_le_mul_right _ (by omega)
      have t1 : mMax 1 * K ^ 2 ≤ (K - 1) * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have t2 : mMax 2 * K ≤ (K - 1) * K := Nat.mul_le_mul_right _ (by omega)
      have t3 : mMax 3 ≤ K - 1 := by omega
      have hK4 : (K - 1) * K ^ 3 + (K - 1) * K ^ 2 + (K - 1) * K + (K - 1) + 1 = K ^ 4 := by
        dsimp only [K]
        simp only [Nat.add_sub_cancel]
        ring
      omega
    have hstep : baseK4 w K mMax < (w mMax + 1) * K ^ 4 := by
      simp only [baseK4]
      have : (w mMax + 1) * K ^ 4 = w mMax * K ^ 4 + K ^ 4 := by ring
      omega
    have hstep2 : (w mMax + 1) * K ^ 4 ≤ w m₀ * K ^ 4 :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep3 : w m₀ * K ^ 4 ≤ baseK4 w K m₀ := by
      simp only [baseK4]; omega
    omega
  have hzero : MvPolynomial.coeff (mMax + mMax) (∑ i ∈ s, (f i) ^ 2) = 0 :=
    hvan (mMax + mMax) (by rw [hw]; omega)
  rw [coeff_sum_sq] at hzero
  have hdiag : ∀ i ∈ s,
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (mMax + mMax),
        MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
      (MvPolynomial.coeff mMax (f i)) ^ 2 := by
    intro i hi
    rw [Finset.sum_eq_single (mMax, mMax)]
    · ring
    · intro x hx hxne
      by_cases h1 : MvPolynomial.coeff x.1 (f i) = 0
      · simp [h1]
      · by_cases h2 : MvPolynomial.coeff x.2 (f i) = 0
        · simp [h2]
        · exfalso
          have hx1S : x.1 ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, MvPolynomial.mem_support_iff.mpr h1⟩
          have hx2S : x.2 ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, MvPolynomial.mem_support_iff.mpr h2⟩
          have hsum : x.1 + x.2 = mMax + mMax := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hPhiSum : baseK4 w K x.1 + baseK4 w K x.2 = baseK4 w K mMax + baseK4 w K mMax := by
            rw [← baseK4_add w hw K, hsum, baseK4_add w hw K]
          have hle1 := hmMax x.1 hx1S
          have hle2 := hmMax x.2 hx2S
          have heq1 : baseK4 w K x.1 = baseK4 w K mMax := by omega
          have heq2 : baseK4 w K x.2 = baseK4 w K mMax := by omega
          have hlt1 := hKlt x.1 hx1S
          have hlt2 := hKlt x.2 hx2S
          have hltM := hKlt mMax hmMaxS
          have eq1 : x.1 = mMax :=
            baseK4_inj w K hlt1.1 hlt1.2.1 hlt1.2.2.1 hlt1.2.2.2
              hltM.1 hltM.2.1 hltM.2.2.1 hltM.2.2.2 heq1
          have eq2 : x.2 = mMax :=
            baseK4_inj w K hlt2.1 hlt2.2.1 hlt2.2.2.1 hlt2.2.2.2
              hltM.1 hltM.2.1 hltM.2.2.1 hltM.2.2.2 heq2
          exact hxne (Prod.ext eq1 eq2)
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
  rw [Finset.sum_congr rfl hdiag] at hzero
  have hall := (finset_sum_sq_eq_zero_iff s (fun i => MvPolynomial.coeff mMax (f i))).mp hzero
  obtain ⟨iMax, hiMaxS, hiMaxMem⟩ := Finset.mem_biUnion.mp hmMaxS
  exact (MvPolynomial.mem_support_iff.mp hiMaxMem) (hall iMax hiMaxS)

end NewtonPolytopeEngine

section NonSOSImpossibility

/-- Helper constructor for an exponent vector `(a, b, c) : Fin 3 →₀ ℕ`. -/
noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma exp3_apply (a b c : ℕ) :
    exp3 a b c 0 = a ∧ exp3 a b c 1 = b ∧ exp3 a b c 2 = c := by
  simp [exp3]

private lemma exp3_eq_iff (d : Fin 3 →₀ ℕ) (a b c : ℕ) :
    d = exp3 a b c ↔ d 0 = a ∧ d 1 = b ∧ d 2 = c := by
  constructor
  · rintro rfl; exact exp3_apply a b c
  · rintro ⟨h0, h1, h2⟩
    ext j
    fin_cases j <;> simp [exp3, h0, h1, h2]

/-- Motzkin's ternary sextic as a formal polynomial in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def motzkinPoly : MvPolynomial (Fin 3) ℝ :=
  monomial (exp3 4 2 0) 1 + monomial (exp3 2 4 0) 1 +
    monomial (exp3 0 0 6) 1 + monomial (exp3 2 2 2) (-3)

/-- `motzkinPoly` evaluates identically to `motzkinEval`. -/
theorem motzkinPoly_eval (v : Fin 3 → ℝ) :
    MvPolynomial.eval v motzkinPoly = motzkinEval (v 0) (v 1) (v 2) := by
  simp [motzkinPoly, exp3, motzkinEval, eval_monomial, Fin.prod_univ_three]
  ring

/-- **Motzkin's Non-SOS Theorem (1967):**
`motzkinPoly` is NOT a finite sum of squares of polynomials in `ℝ[x, y, z]`. -/
theorem motzkin_not_poly_sos : ¬ IsPolySOS motzkinPoly := by
  rintro ⟨s, f, hf⟩
  have hcoeff : ∀ d : Fin 3 →₀ ℕ,
      MvPolynomial.coeff d (∑ i ∈ s, (f i) ^ 2) =
        (if d 0 = 4 ∧ d 1 = 2 ∧ d 2 = 0 then (1 : ℝ) else 0) +
        (if d 0 = 2 ∧ d 1 = 4 ∧ d 2 = 0 then 1 else 0) +
        (if d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 6 then 1 else 0) +
        (if d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 2 then -3 else 0) := by
    intro d
    rw [← hf, motzkinPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have hcm : ∀ a b c (r : ℝ), MvPolynomial.coeff d (monomial (exp3 a b c) r) =
        if d 0 = a ∧ d 1 = b ∧ d 2 = c then r else 0 := by
      intro a b c r
      rw [MvPolynomial.coeff_monomial]
      by_cases h : exp3 a b c = d
      · have h' : d 0 = a ∧ d 1 = b ∧ d 2 = c := (exp3_eq_iff d a b c).mp h.symm
        simp [h, h']
      · have h' : ¬ (d 0 = a ∧ d 1 = b ∧ d 2 = c) := fun hc => h ((exp3_eq_iff d a b c).mpr hc).symm
        simp [h, h']
    rw [hcm, hcm, hcm, hcm]
  have hdeg : ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, 3 < m 0 + m 1 + m 2 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin3 (fun d => d 0 + d 1 + d 2) (fun a b => by simp; ring) 3
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hxB : ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, 2 < m 0 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin3 (fun d => d 0) (fun a b => by simp) 2
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hy : ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, 2 < m 1 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin3 (fun d => d 1) (fun a b => by simp) 2
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hkill_201 : ∀ i ∈ s, MvPolynomial.coeff (exp3 2 0 1) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp3 4 0 2) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp3]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 4 0 2),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp3 2 0 1) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp3 2 0 1, exp3 2 0 1)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 4 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
        have s1 : x.1 1 + x.2 1 = 0 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
        have s2 : x.1 2 + x.2 2 = 2 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
        by_cases c1 : x.1 0 > 2 ∨ x.1 0 + x.1 1 + x.1 2 > 3
        · rcases c1 with c | c
          · rw [hxB i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 0 > 2 ∨ x.2 0 + x.2 1 + x.2 2 > 3
          · rcases c2 with c | c
            · rw [hxB i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            have e1 : x.1 = exp3 2 0 1 := (exp3_eq_iff _ _ _ _).mpr (by omega)
            have e2 : x.2 = exp3 2 0 1 := (exp3_eq_iff _ _ _ _).mpr (by omega)
            exact hxne (Prod.ext e1 e2)
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hkill_021 : ∀ i ∈ s, MvPolynomial.coeff (exp3 0 2 1) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp3 0 4 2) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp3]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 0 4 2),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp3 0 2 1) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp3 0 2 1, exp3 0 2 1)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 0 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
        have s1 : x.1 1 + x.2 1 = 4 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
        have s2 : x.1 2 + x.2 2 = 2 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
        by_cases c1 : x.1 1 > 2 ∨ x.1 0 + x.1 1 + x.1 2 > 3
        · rcases c1 with c | c
          · rw [hy i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 1 > 2 ∨ x.2 0 + x.2 1 + x.2 2 > 3
          · rcases c2 with c | c
            · rw [hy i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            have e1 : x.1 = exp3 0 2 1 := (exp3_eq_iff _ _ _ _).mpr (by omega)
            have e2 : x.2 = exp3 0 2 1 := (exp3_eq_iff _ _ _ _).mpr (by omega)
            exact hxne (Prod.ext e1 e2)
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hkill_102 : ∀ i ∈ s, MvPolynomial.coeff (exp3 1 0 2) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp3 2 0 4) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp3]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 2 0 4),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp3 1 0 2) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp3 1 0 2, exp3 1 0 2)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 2 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
        have s1 : x.1 1 + x.2 1 = 0 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
        have s2 : x.1 2 + x.2 2 = 4 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
        by_cases c1 : x.1 0 + x.1 1 + x.1 2 > 3
        · rw [hdeg i hi x.1 c1, zero_mul]
        · by_cases c2 : x.2 0 + x.2 1 + x.2 2 > 3
          · rw [hdeg i hi x.2 c2, mul_zero]
          · by_cases e1 : x.1 = exp3 2 0 1
            · rw [e1, hkill_201 i hi, zero_mul]
            · by_cases e2 : x.2 = exp3 2 0 1
              · rw [e2, hkill_201 i hi, mul_zero]
              · exfalso
                have : x.1 0 = 2 ∧ x.1 1 = 0 ∧ x.1 2 = 1 ∨
                       x.2 0 = 2 ∧ x.2 1 = 0 ∧ x.2 2 = 1 ∨
                       (x.1 0 = 1 ∧ x.1 1 = 0 ∧ x.1 2 = 2 ∧
                        x.2 0 = 1 ∧ x.2 1 = 0 ∧ x.2 2 = 2) := by omega
                rcases this with h | h | h
                · exact e1 ((exp3_eq_iff _ _ _ _).mpr h)
                · exact e2 ((exp3_eq_iff _ _ _ _).mpr h)
                · exact hxne (Prod.ext ((exp3_eq_iff _ _ _ _).mpr ⟨h.1, h.2.1, h.2.2.1⟩)
                    ((exp3_eq_iff _ _ _ _).mpr ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hkill_012 : ∀ i ∈ s, MvPolynomial.coeff (exp3 0 1 2) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp3 0 2 4) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp3]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 0 2 4),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp3 0 1 2) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp3 0 1 2, exp3 0 1 2)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 0 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
        have s1 : x.1 1 + x.2 1 = 2 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
        have s2 : x.1 2 + x.2 2 = 4 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
        by_cases c1 : x.1 0 + x.1 1 + x.1 2 > 3
        · rw [hdeg i hi x.1 c1, zero_mul]
        · by_cases c2 : x.2 0 + x.2 1 + x.2 2 > 3
          · rw [hdeg i hi x.2 c2, mul_zero]
          · by_cases e1 : x.1 = exp3 0 2 1
            · rw [e1, hkill_021 i hi, zero_mul]
            · by_cases e2 : x.2 = exp3 0 2 1
              · rw [e2, hkill_021 i hi, mul_zero]
              · exfalso
                have : x.1 0 = 0 ∧ x.1 1 = 2 ∧ x.1 2 = 1 ∨
                       x.2 0 = 0 ∧ x.2 1 = 2 ∧ x.2 2 = 1 ∨
                       (x.1 0 = 0 ∧ x.1 1 = 1 ∧ x.1 2 = 2 ∧
                        x.2 0 = 0 ∧ x.2 1 = 1 ∧ x.2 2 = 2) := by omega
                rcases this with h | h | h
                · exact e1 ((exp3_eq_iff _ _ _ _).mpr h)
                · exact e2 ((exp3_eq_iff _ _ _ _).mpr h)
                · exact hxne (Prod.ext ((exp3_eq_iff _ _ _ _).mpr ⟨h.1, h.2.1, h.2.2.1⟩)
                    ((exp3_eq_iff _ _ _ _).mpr ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hmid : MvPolynomial.coeff (exp3 2 2 2) (∑ i ∈ s, (f i) ^ 2) = -3 := by
    rw [hcoeff]; simp [exp3]
  rw [coeff_sum_sq] at hmid
  have hmidEq : ∀ i ∈ s,
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 2 2 2),
        MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
      (MvPolynomial.coeff (exp3 1 1 1) (f i)) ^ 2 := by
    intro i hi
    rw [Finset.sum_eq_single (exp3 1 1 1, exp3 1 1 1)]
    · ring
    · intro x hx hxne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have s0 : x.1 0 + x.2 0 = 2 := by
        have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
      have s1 : x.1 1 + x.2 1 = 2 := by
        have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
      have s2 : x.1 2 + x.2 2 = 2 := by
        have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
      by_cases c1 : x.1 0 + x.1 1 + x.1 2 > 3
      · rw [hdeg i hi x.1 c1, zero_mul]
      · by_cases c2 : x.2 0 + x.2 1 + x.2 2 > 3
        · rw [hdeg i hi x.2 c2, mul_zero]
        · have hx0 : x.1 0 = 0 ∨ x.1 0 = 1 ∨ x.1 0 = 2 := by omega
          have hx1 : x.1 1 = 0 ∨ x.1 1 = 1 ∨ x.1 1 = 2 := by omega
          rcases hx0 with a0 | a0 | a0 <;> rcases hx1 with a1 | a1 | a1
          · omega
          · rw [(exp3_eq_iff x.1 0 1 2).mpr (by omega), hkill_012 i hi, zero_mul]
          · rw [(exp3_eq_iff x.1 0 2 1).mpr (by omega), hkill_021 i hi, zero_mul]
          · rw [(exp3_eq_iff x.1 1 0 2).mpr (by omega), hkill_102 i hi, zero_mul]
          · exfalso
            exact hxne (Prod.ext ((exp3_eq_iff x.1 1 1 1).mpr (by omega))
              ((exp3_eq_iff x.2 1 1 1).mpr (by omega)))
          · rw [(exp3_eq_iff x.2 1 0 2).mpr (by omega), hkill_102 i hi, mul_zero]
          · rw [(exp3_eq_iff x.1 2 0 1).mpr (by omega), hkill_201 i hi, zero_mul]
          · rw [(exp3_eq_iff x.2 0 1 2).mpr (by omega), hkill_012 i hi, mul_zero]
          · omega
    · intro hnot
      exact absurd
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr
          ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
  rw [Finset.sum_congr rfl hmidEq] at hmid
  have hnonneg : 0 ≤ ∑ i ∈ s, (MvPolynomial.coeff (exp3 1 1 1) (f i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Choi-Lam's ternary sextic as a formal polynomial in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def choiLam3Poly : MvPolynomial (Fin 3) ℝ :=
  monomial (exp3 4 2 0) 1 + monomial (exp3 0 4 2) 1 +
    monomial (exp3 2 0 4) 1 + monomial (exp3 2 2 2) (-3)

/-- `choiLam3Poly` evaluates identically to `choiLam3Eval`. -/
theorem choiLam3Poly_eval (v : Fin 3 → ℝ) :
    MvPolynomial.eval v choiLam3Poly = choiLam3Eval (v 0) (v 1) (v 2) := by
  simp [choiLam3Poly, exp3, choiLam3Eval, eval_monomial, Fin.prod_univ_three]
  ring

/-- **Choi-Lam Ternary Sextic Non-SOS Theorem (1977):**
`choiLam3Poly` is NOT a finite sum of squares of polynomials in `ℝ[x, y, z]`. -/
theorem choiLam3_not_poly_sos : ¬ IsPolySOS choiLam3Poly := by
  rintro ⟨s, f, hf⟩
  have hcoeff : ∀ d : Fin 3 →₀ ℕ,
      MvPolynomial.coeff d (∑ i ∈ s, (f i) ^ 2) =
        (if d 0 = 4 ∧ d 1 = 2 ∧ d 2 = 0 then (1 : ℝ) else 0) +
        (if d 0 = 0 ∧ d 1 = 4 ∧ d 2 = 2 then 1 else 0) +
        (if d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 4 then 1 else 0) +
        (if d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 2 then -3 else 0) := by
    intro d
    rw [← hf, choiLam3Poly, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have hcm : ∀ a b c (r : ℝ), MvPolynomial.coeff d (monomial (exp3 a b c) r) =
        if d 0 = a ∧ d 1 = b ∧ d 2 = c then r else 0 := by
      intro a b c r
      rw [MvPolynomial.coeff_monomial]
      by_cases h : exp3 a b c = d
      · have h' : d 0 = a ∧ d 1 = b ∧ d 2 = c := (exp3_eq_iff d a b c).mp h.symm
        simp [h, h']
      · have h' : ¬ (d 0 = a ∧ d 1 = b ∧ d 2 = c) := fun hc => h ((exp3_eq_iff d a b c).mpr hc).symm
        simp [h, h']
    rw [hcm, hcm, hcm, hcm]
  have hdeg : ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, 3 < m 0 + m 1 + m 2 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin3 (fun d => d 0 + d 1 + d 2) (fun a b => by simp; ring) 3
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hxB : ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, 2 < m 0 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin3 (fun d => d 0) (fun a b => by simp) 2
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hy : ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, 2 < m 1 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin3 (fun d => d 1) (fun a b => by simp) 2
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hz : ∀ i ∈ s, ∀ m : Fin 3 →₀ ℕ, 2 < m 2 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin3 (fun d => d 2) (fun a b => by simp) 2
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hkill_201 : ∀ i ∈ s, MvPolynomial.coeff (exp3 2 0 1) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp3 4 0 2) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp3]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 4 0 2),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp3 2 0 1) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp3 2 0 1, exp3 2 0 1)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 4 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
        have s1 : x.1 1 + x.2 1 = 0 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
        have s2 : x.1 2 + x.2 2 = 2 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
        by_cases c1 : x.1 0 > 2 ∨ x.1 0 + x.1 1 + x.1 2 > 3
        · rcases c1 with c | c
          · rw [hxB i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 0 > 2 ∨ x.2 0 + x.2 1 + x.2 2 > 3
          · rcases c2 with c | c
            · rw [hxB i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            exact hxne (Prod.ext ((exp3_eq_iff _ _ _ _).mpr (by omega))
              ((exp3_eq_iff _ _ _ _).mpr (by omega)))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hkill_120 : ∀ i ∈ s, MvPolynomial.coeff (exp3 1 2 0) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp3 2 4 0) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp3]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 2 4 0),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp3 1 2 0) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp3 1 2 0, exp3 1 2 0)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 2 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
        have s1 : x.1 1 + x.2 1 = 4 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
        have s2 : x.1 2 + x.2 2 = 0 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
        by_cases c1 : x.1 1 > 2 ∨ x.1 0 + x.1 1 + x.1 2 > 3
        · rcases c1 with c | c
          · rw [hy i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 1 > 2 ∨ x.2 0 + x.2 1 + x.2 2 > 3
          · rcases c2 with c | c
            · rw [hy i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            exact hxne (Prod.ext ((exp3_eq_iff _ _ _ _).mpr (by omega))
              ((exp3_eq_iff _ _ _ _).mpr (by omega)))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hkill_012 : ∀ i ∈ s, MvPolynomial.coeff (exp3 0 1 2) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp3 0 2 4) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp3]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 0 2 4),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp3 0 1 2) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp3 0 1 2, exp3 0 1 2)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 0 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
        have s1 : x.1 1 + x.2 1 = 2 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
        have s2 : x.1 2 + x.2 2 = 4 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
        by_cases c1 : x.1 2 > 2 ∨ x.1 0 + x.1 1 + x.1 2 > 3
        · rcases c1 with c | c
          · rw [hz i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 2 > 2 ∨ x.2 0 + x.2 1 + x.2 2 > 3
          · rcases c2 with c | c
            · rw [hz i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            exact hxne (Prod.ext ((exp3_eq_iff _ _ _ _).mpr (by omega))
              ((exp3_eq_iff _ _ _ _).mpr (by omega)))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hmid : MvPolynomial.coeff (exp3 2 2 2) (∑ i ∈ s, (f i) ^ 2) = -3 := by
    rw [hcoeff]; simp [exp3]
  rw [coeff_sum_sq] at hmid
  have hmidEq : ∀ i ∈ s,
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp3 2 2 2),
        MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
      (MvPolynomial.coeff (exp3 1 1 1) (f i)) ^ 2 := by
    intro i hi
    rw [Finset.sum_eq_single (exp3 1 1 1, exp3 1 1 1)]
    · ring
    · intro x hx hxne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have s0 : x.1 0 + x.2 0 = 2 := by
        have := congrArg (fun g => g 0) hsum; simpa [exp3] using this
      have s1 : x.1 1 + x.2 1 = 2 := by
        have := congrArg (fun g => g 1) hsum; simpa [exp3] using this
      have s2 : x.1 2 + x.2 2 = 2 := by
        have := congrArg (fun g => g 2) hsum; simpa [exp3] using this
      by_cases c1 : x.1 0 + x.1 1 + x.1 2 > 3
      · rw [hdeg i hi x.1 c1, zero_mul]
      · by_cases c2 : x.2 0 + x.2 1 + x.2 2 > 3
        · rw [hdeg i hi x.2 c2, mul_zero]
        · have hx0 : x.1 0 = 0 ∨ x.1 0 = 1 ∨ x.1 0 = 2 := by omega
          have hx1 : x.1 1 = 0 ∨ x.1 1 = 1 ∨ x.1 1 = 2 := by omega
          rcases hx0 with a0 | a0 | a0 <;> rcases hx1 with a1 | a1 | a1
          · omega
          · rw [(exp3_eq_iff x.1 0 1 2).mpr (by omega), hkill_012 i hi, zero_mul]
          · rw [(exp3_eq_iff x.2 2 0 1).mpr (by omega), hkill_201 i hi, mul_zero]
          · rw [(exp3_eq_iff x.2 1 2 0).mpr (by omega), hkill_120 i hi, mul_zero]
          · exfalso
            exact hxne (Prod.ext ((exp3_eq_iff x.1 1 1 1).mpr (by omega))
              ((exp3_eq_iff x.2 1 1 1).mpr (by omega)))
          · rw [(exp3_eq_iff x.1 1 2 0).mpr (by omega), hkill_120 i hi, zero_mul]
          · rw [(exp3_eq_iff x.1 2 0 1).mpr (by omega), hkill_201 i hi, zero_mul]
          · rw [(exp3_eq_iff x.2 0 1 2).mpr (by omega), hkill_012 i hi, mul_zero]
          · omega
    · intro hnot
      exact absurd
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr
          ((exp3_eq_iff _ _ _ _).mpr (by simp [exp3]))) hnot
  rw [Finset.sum_congr rfl hmidEq] at hmid
  have hnonneg : 0 ≤ ∑ i ∈ s, (MvPolynomial.coeff (exp3 1 1 1) (f i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Helper constructor for an exponent vector `(a, b, c, d) : Fin 4 →₀ ℕ`. -/
noncomputable def exp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

private lemma exp4_eq_iff (m : Fin 4 →₀ ℕ) (a b c d : ℕ) :
    m = exp4 a b c d ↔ m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d := by
  constructor
  · rintro rfl; simp [exp4]
  · rintro ⟨h0, h1, h2, h3⟩
    ext j
    fin_cases j <;> simp [exp4, h0, h1, h2, h3]

/-- Choi-Lam's quaternary quartic as a formal polynomial in `MvPolynomial (Fin 4) ℝ`. -/
noncomputable def choiLam4Poly : MvPolynomial (Fin 4) ℝ :=
  monomial (exp4 4 0 0 0) 1 + monomial (exp4 0 2 2 0) 1 +
    monomial (exp4 0 0 2 2) 1 + monomial (exp4 0 2 0 2) 1 + monomial (exp4 1 1 1 1) (-4)

/-- `choiLam4Poly` evaluates identically to `choiLam4Eval`. -/
theorem choiLam4Poly_eval (v : Fin 4 → ℝ) :
    MvPolynomial.eval v choiLam4Poly = choiLam4Eval (v 0) (v 1) (v 2) (v 3) := by
  simp [choiLam4Poly, exp4, choiLam4Eval, eval_monomial, Fin.prod_univ_four]
  ring

/-- **Choi-Lam Quaternary Quartic Non-SOS Theorem (1977):**
`choiLam4Poly` is NOT a finite sum of squares of polynomials in `ℝ[w, x, y, z]`. -/
theorem choiLam4_not_poly_sos : ¬ IsPolySOS choiLam4Poly := by
  rintro ⟨s, f, hf⟩
  have hcoeff : ∀ m : Fin 4 →₀ ℕ,
      MvPolynomial.coeff m (∑ i ∈ s, (f i) ^ 2) =
        (if m 0 = 4 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 then (1 : ℝ) else 0) +
        (if m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 2 ∧ m 3 = 0 then 1 else 0) +
        (if m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2 ∧ m 3 = 2 then 1 else 0) +
        (if m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0 ∧ m 3 = 2 then 1 else 0) +
        (if m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 1 ∧ m 3 = 1 then -4 else 0) := by
    intro m
    rw [← hf, choiLam4Poly, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have hcm : ∀ a b c d (r : ℝ), MvPolynomial.coeff m (monomial (exp4 a b c d) r) =
        if m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d then r else 0 := by
      intro a b c d r
      rw [MvPolynomial.coeff_monomial]
      by_cases h : exp4 a b c d = m
      · have h' : m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d := (exp4_eq_iff m a b c d).mp h.symm
        simp [h, h']
      · have h' : ¬ (m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d) :=
          fun hc => h ((exp4_eq_iff m a b c d).mpr hc).symm
        simp [h, h']
    rw [hcm, hcm, hcm, hcm, hcm]
  have hdeg : ∀ i ∈ s, ∀ m : Fin 4 →₀ ℕ,
      2 < m 0 + m 1 + m 2 + m 3 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin4 (fun d => d 0 + d 1 + d 2 + d 3) (fun a b => by simp; ring) 2
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have h1 : ∀ i ∈ s, ∀ m : Fin 4 →₀ ℕ, 1 < m 1 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin4 (fun d => d 1) (fun a b => by simp) 1
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have h2 : ∀ i ∈ s, ∀ m : Fin 4 →₀ ℕ, 1 < m 2 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin4 (fun d => d 2) (fun a b => by simp) 1
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have h3 : ∀ i ∈ s, ∀ m : Fin 4 →₀ ℕ, 1 < m 3 → MvPolynomial.coeff m (f i) = 0 :=
    newton_half_support_fin4 (fun d => d 3) (fun a b => by simp) 1
      (fun d hd => by rw [hcoeff]; split_ifs <;> first | omega | norm_num)
  have hkill_1100 : ∀ i ∈ s, MvPolynomial.coeff (exp4 1 1 0 0) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp4 2 2 0 0) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp4]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp4 2 2 0 0),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp4 1 1 0 0) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp4 1 1 0 0, exp4 1 1 0 0)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 2 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp4] using this
        have s1 : x.1 1 + x.2 1 = 2 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp4] using this
        have s2 : x.1 2 + x.2 2 = 0 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp4] using this
        have s3 : x.1 3 + x.2 3 = 0 := by
          have := congrArg (fun g => g 3) hsum; simpa [exp4] using this
        by_cases c1 : x.1 1 > 1 ∨ x.1 0 + x.1 1 + x.1 2 + x.1 3 > 2
        · rcases c1 with c | c
          · rw [h1 i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 1 > 1 ∨ x.2 0 + x.2 1 + x.2 2 + x.2 3 > 2
          · rcases c2 with c | c
            · rw [h1 i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            exact hxne (Prod.ext ((exp4_eq_iff _ _ _ _ _).mpr (by omega))
              ((exp4_eq_iff _ _ _ _ _).mpr (by omega)))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp4_eq_iff _ _ _ _ _).mpr (by simp [exp4]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hkill_1010 : ∀ i ∈ s, MvPolynomial.coeff (exp4 1 0 1 0) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp4 2 0 2 0) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp4]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp4 2 0 2 0),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp4 1 0 1 0) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp4 1 0 1 0, exp4 1 0 1 0)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 2 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp4] using this
        have s1 : x.1 1 + x.2 1 = 0 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp4] using this
        have s2 : x.1 2 + x.2 2 = 2 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp4] using this
        have s3 : x.1 3 + x.2 3 = 0 := by
          have := congrArg (fun g => g 3) hsum; simpa [exp4] using this
        by_cases c1 : x.1 2 > 1 ∨ x.1 0 + x.1 1 + x.1 2 + x.1 3 > 2
        · rcases c1 with c | c
          · rw [h2 i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 2 > 1 ∨ x.2 0 + x.2 1 + x.2 2 + x.2 3 > 2
          · rcases c2 with c | c
            · rw [h2 i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            exact hxne (Prod.ext ((exp4_eq_iff _ _ _ _ _).mpr (by omega))
              ((exp4_eq_iff _ _ _ _ _).mpr (by omega)))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp4_eq_iff _ _ _ _ _).mpr (by simp [exp4]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hkill_1001 : ∀ i ∈ s, MvPolynomial.coeff (exp4 1 0 0 1) (f i) = 0 := by
    have h0 : MvPolynomial.coeff (exp4 2 0 0 2) (∑ i ∈ s, (f i) ^ 2) = 0 := by
      rw [hcoeff]; simp [exp4]
    rw [coeff_sum_sq] at h0
    have hsingle : ∀ i ∈ s,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp4 2 0 0 2),
          MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) =
        (MvPolynomial.coeff (exp4 1 0 0 1) (f i)) ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single (exp4 1 0 0 1, exp4 1 0 0 1)]
      · ring
      · intro x hx hxne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have s0 : x.1 0 + x.2 0 = 2 := by
          have := congrArg (fun g => g 0) hsum; simpa [exp4] using this
        have s1 : x.1 1 + x.2 1 = 0 := by
          have := congrArg (fun g => g 1) hsum; simpa [exp4] using this
        have s2 : x.1 2 + x.2 2 = 0 := by
          have := congrArg (fun g => g 2) hsum; simpa [exp4] using this
        have s3 : x.1 3 + x.2 3 = 2 := by
          have := congrArg (fun g => g 3) hsum; simpa [exp4] using this
        by_cases c1 : x.1 3 > 1 ∨ x.1 0 + x.1 1 + x.1 2 + x.1 3 > 2
        · rcases c1 with c | c
          · rw [h3 i hi x.1 c, zero_mul]
          · rw [hdeg i hi x.1 c, zero_mul]
        · by_cases c2 : x.2 3 > 1 ∨ x.2 0 + x.2 1 + x.2 2 + x.2 3 > 2
          · rcases c2 with c | c
            · rw [h3 i hi x.2 c, mul_zero]
            · rw [hdeg i hi x.2 c, mul_zero]
          · exfalso
            exact hxne (Prod.ext ((exp4_eq_iff _ _ _ _ _).mpr (by omega))
              ((exp4_eq_iff _ _ _ _ _).mpr (by omega)))
      · intro hnot
        exact absurd
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr
            ((exp4_eq_iff _ _ _ _ _).mpr (by simp [exp4]))) hnot
    rw [Finset.sum_congr rfl hsingle] at h0
    exact (finset_sum_sq_eq_zero_iff s _).mp h0
  have hmid : MvPolynomial.coeff (exp4 1 1 1 1) (∑ i ∈ s, (f i) ^ 2) = -4 := by
    rw [hcoeff]; simp [exp4]
  rw [coeff_sum_sq] at hmid
  have hmidZero : ∀ i ∈ s,
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (exp4 1 1 1 1),
        MvPolynomial.coeff x.1 (f i) * MvPolynomial.coeff x.2 (f i)) = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have s0 : x.1 0 + x.2 0 = 1 := by
      have := congrArg (fun g => g 0) hsum; simpa [exp4] using this
    have s1 : x.1 1 + x.2 1 = 1 := by
      have := congrArg (fun g => g 1) hsum; simpa [exp4] using this
    have s2 : x.1 2 + x.2 2 = 1 := by
      have := congrArg (fun g => g 2) hsum; simpa [exp4] using this
    have s3 : x.1 3 + x.2 3 = 1 := by
      have := congrArg (fun g => g 3) hsum; simpa [exp4] using this
    by_cases c1 : x.1 0 + x.1 1 + x.1 2 + x.1 3 > 2
    · rw [hdeg i hi x.1 c1, zero_mul]
    · by_cases c2 : x.2 0 + x.2 1 + x.2 2 + x.2 3 > 2
      · rw [hdeg i hi x.2 c2, mul_zero]
      · have hcases :
            (x.1 0 = 1 ∧ x.1 1 = 1 ∧ x.1 2 = 0 ∧ x.1 3 = 0) ∨
            (x.2 0 = 1 ∧ x.2 1 = 1 ∧ x.2 2 = 0 ∧ x.2 3 = 0) ∨
            (x.1 0 = 1 ∧ x.1 1 = 0 ∧ x.1 2 = 1 ∧ x.1 3 = 0) ∨
            (x.2 0 = 1 ∧ x.2 1 = 0 ∧ x.2 2 = 1 ∧ x.2 3 = 0) ∨
            (x.1 0 = 1 ∧ x.1 1 = 0 ∧ x.1 2 = 0 ∧ x.1 3 = 1) ∨
            (x.2 0 = 1 ∧ x.2 1 = 0 ∧ x.2 2 = 0 ∧ x.2 3 = 1) := by omega
        rcases hcases with h | h | h | h | h | h
        · rw [(exp4_eq_iff _ _ _ _ _).mpr h, hkill_1100 i hi, zero_mul]
        · rw [(exp4_eq_iff _ _ _ _ _).mpr h, hkill_1100 i hi, mul_zero]
        · rw [(exp4_eq_iff _ _ _ _ _).mpr h, hkill_1010 i hi, zero_mul]
        · rw [(exp4_eq_iff _ _ _ _ _).mpr h, hkill_1010 i hi, mul_zero]
        · rw [(exp4_eq_iff _ _ _ _ _).mpr h, hkill_1001 i hi, zero_mul]
        · rw [(exp4_eq_iff _ _ _ _ _).mpr h, hkill_1001 i hi, mul_zero]
  rw [Finset.sum_congr rfl hmidZero] at hmid
  simp at hmid

end NonSOSImpossibility

section HilbertPositiveBoundary

private lemma binary_quad_psd_is_sos_two (b c f : ℝ)
    (h : ∀ y z : ℝ, 0 ≤ b * y ^ 2 + c * z ^ 2 + 2 * f * y * z) :
    ∃ (l₁ l₂ : ℝ → ℝ → ℝ),
      ∀ y z, b * y ^ 2 + c * z ^ 2 + 2 * f * y * z = (l₁ y z) ^ 2 + (l₂ y z) ^ 2 := by
  have hb : 0 ≤ b := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  by_cases hb0 : b = 0
  · subst hb0
    have hf0 : f = 0 := by
      by_contra hne
      have hval := h (-f) 1
      have : 0 ≤ c - 2 * f ^ 2 := by linarith
      have hval2 := h (-((c + 1) / (2 * f))) 1
      have hmul : 2 * f * (-((c + 1) / (2 * f))) = -(c + 1) := by field_simp [hne]
      nlinarith
    subst hf0
    refine ⟨fun _ z => Real.sqrt c * z, fun _ _ => 0, fun y z => ?_⟩
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    nlinarith
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hdisc : 0 ≤ c - f ^ 2 / b := by
      have hval := h (-f / b) 1
      have hsimp : b * (-f / b) ^ 2 + c * 1 ^ 2 + 2 * f * (-f / b) * 1 = c - f ^ 2 / b := by
        field_simp [hb0]; ring
      linarith
    refine ⟨fun y z => Real.sqrt b * (y + (f / b) * z),
            fun _ z => Real.sqrt (c - f ^ 2 / b) * z, fun y z => ?_⟩
    have hsq1 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    have hsq2 : Real.sqrt (c - f ^ 2 / b) ^ 2 = c - f ^ 2 / b := Real.sq_sqrt hdisc
    have hid : b * (y + (f / b) * z) ^ 2 + (c - f ^ 2 / b) * z ^ 2 =
        b * y ^ 2 + c * z ^ 2 + 2 * f * y * z := by
      field_simp [hb0]; ring
    nlinarith

/-- **Hilbert's Positive Boundary (1888):**
Unlike ternary sextics (`motzkinPoly`, `choiLam3Poly`) and quaternary quartics (`choiLam4Poly`),
every PSD ternary quadratic form over `ℝ` IS a sum of at most 3 squares of linear forms. -/
theorem ternary_quadratic_psd_is_sos_three (a b c d e f : ℝ)
    (h : ∀ x y z : ℝ,
      0 ≤ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * x * y + 2 * e * x * z + 2 * f * y * z) :
    ∃ (l₁ l₂ l₃ : ℝ → ℝ → ℝ → ℝ),
      ∀ x y z,
        a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * x * y + 2 * e * x * z + 2 * f * y * z =
          (l₁ x y z) ^ 2 + (l₂ x y z) ^ 2 + (l₃ x y z) ^ 2 := by
  have ha : 0 ≤ a := by simpa using h 1 0 0
  by_cases ha0 : a = 0
  · subst ha0
    have hd0 : d = 0 := by
      by_contra hne
      have hval := h (-((b + 1) / (2 * d))) 1 0
      have hmul : 2 * d * (-((b + 1) / (2 * d))) = -(b + 1) := by field_simp [hne]
      nlinarith
    have he0 : e = 0 := by
      by_contra hne
      have hval := h (-((c + 1) / (2 * e))) 0 1
      have hmul : 2 * e * (-((c + 1) / (2 * e))) = -(c + 1) := by field_simp [hne]
      nlinarith
    subst hd0; subst he0
    have hbin : ∀ y z : ℝ, 0 ≤ b * y ^ 2 + c * z ^ 2 + 2 * f * y * z := fun y z => by
      simpa using h 0 y z
    obtain ⟨l₁, l₂, hl⟩ := binary_quad_psd_is_sos_two b c f hbin
    refine ⟨fun _ _ _ => 0, fun _ y z => l₁ y z, fun _ y z => l₂ y z, fun x y z => ?_⟩
    have := hl y z
    linarith
  · have hbin : ∀ y z : ℝ,
        0 ≤ (b - d ^ 2 / a) * y ^ 2 + (c - e ^ 2 / a) * z ^ 2 +
            2 * (f - d * e / a) * y * z := by
      intro y z
      have hval := h (-(d * y + e * z) / a) y z
      have hsimp :
          a * (-(d * y + e * z) / a) ^ 2 + b * y ^ 2 + c * z ^ 2 +
            2 * d * (-(d * y + e * z) / a) * y + 2 * e * (-(d * y + e * z) / a) * z +
            2 * f * y * z =
          (b - d ^ 2 / a) * y ^ 2 + (c - e ^ 2 / a) * z ^ 2 +
            2 * (f - d * e / a) * y * z := by
        field_simp [ha0]; ring
      linarith
    obtain ⟨l₂, l₃, hl⟩ := binary_quad_psd_is_sos_two _ _ _ hbin
    refine ⟨fun x y z => Real.sqrt a * (x + (d / a) * y + (e / a) * z),
            fun _ y z => l₂ y z, fun _ y z => l₃ y z, fun x y z => ?_⟩
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have h2 := hl y z
    have hid :
        a * (x + (d / a) * y + (e / a) * z) ^ 2 +
          ((b - d ^ 2 / a) * y ^ 2 + (c - e ^ 2 / a) * z ^ 2 +
            2 * (f - d * e / a) * y * z) =
        a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * x * y + 2 * e * x * z + 2 * f * y * z := by
      field_simp [ha0]; ring
    nlinarith

end HilbertPositiveBoundary

#print axioms motzkin_three_squares_rational_sos
#print axioms choiLam3_six_squares_rational_sos
#print axioms choiLam4_nine_squares_rational_sos
#print axioms motzkin_nonneg
#print axioms choiLam3_nonneg
#print axioms choiLam4_nonneg
#print axioms newton_half_support_fin3
#print axioms newton_half_support_fin4
#print axioms motzkinPoly_eval
#print axioms motzkin_not_poly_sos
#print axioms choiLam3Poly_eval
#print axioms choiLam3_not_poly_sos
#print axioms choiLam4Poly_eval
#print axioms choiLam4_not_poly_sos
#print axioms ternary_quadratic_psd_is_sos_three

end Wave18OpenCodeM2.PythagorasMotzkinChoiLamSOS
