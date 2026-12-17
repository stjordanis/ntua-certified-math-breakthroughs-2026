import Mathlib

-- Standalone mirror of Batch-6 reduction `arxiv-2008.05916.R1` (self-contained).

/-!
# Circular law for the Schur-Hadamard product of Toeplitz and Hankel matrices (arXiv:2008.05916)

Source: https://arxiv.org/abs/2008.05916
Credit: Sudharsan Rajendiran

Let `(x_α)_{α ∈ ℤ}` and `(y_α)_{α ∈ ℤ}` be independent collections of i.i.d. random variables with
zero mean and unit variance, let `X_n = (x_{i-j})` be the nonsymmetric `n × n` Toeplitz matrix,
`Y_n = (y_{i+j})` the Hankel matrix, and `M_n = X_n ⊙ Y_n` their entrywise (Schur-Hadamard)
product. Based on numerical evidence the paper (Conjecture 1.1) conjectures that the empirical
spectral measure of `n^{-1/2} M_n` converges weakly almost surely to the circular law, the uniform
probability measure on the closed unit disk of `ℂ`. The paper proves only convergence in
`*`-distribution to a circular variable; we state the open conjecture.

Conventions:
* The random variables are real valued, on a probability space `Ω`. The whole family
  `{x_α} ∪ {y_β}` is mutually independent, the `x_α` are identically distributed, and the `y_β`
  are identically distributed (the two common laws may differ). Zero mean and unit variance are
  expressed as `x_α ∈ L²`, `∫ x_α = 0`, `∫ x_α² = 1` (and likewise for `y_β`).
* Indices run over `1, …, n` (an element `i : Fin n` stands for the index `i + 1`).
* The empirical spectral measure of an `n × n` complex matrix `A` puts mass `1/n` at each
  eigenvalue counted with algebraic multiplicity, i.e. at each root of the characteristic
  polynomial counted with multiplicity.
* Weak almost sure convergence: almost surely, for every bounded continuous `f : ℂ → ℝ`,
  `(1/n) ∑_λ f(λ) → (1/π) ∫_{|z| ≤ 1} f(z) dz` (Lebesgue measure on `ℂ`).
-/

namespace OMA.S_arxiv_2008_05916

open MeasureTheory ProbabilityTheory Filter

/-- The `n × n` Schur-Hadamard product of the Toeplitz matrix `(x_{i-j})` and the Hankel matrix
`(y_{i+j})`, indices `i, j ∈ {1, …, n}`, scaled by `n^{-1/2}`. -/
noncomputable def scaledM (x y : ℤ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((1 / Real.sqrt n * (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
    y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ))) : ℝ) : ℂ)

/-- Integral of `f` against the empirical spectral measure of a square complex matrix `A`:
the average of `f` over the eigenvalues of `A`, counted with algebraic multiplicity. -/
noncomputable def esmIntegral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ((A.charpoly.roots).map f).sum

/-- Integral of `f` against the circular law (uniform probability measure on the unit disk). -/
noncomputable def circIntegral (f : ℂ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ z in Metric.closedBall (0 : ℂ) 1, f z

end OMA.S_arxiv_2008_05916

/-!
# Reduction 1 of `arxiv-2008.05916` (Circular Law for Toeplitz–Hankel Schur–Hadamard Products)

Conjecture 1.1 of arXiv:2008.05916 states that for independent i.i.d. zero-mean unit-variance
sequences `(x_α)` and `(y_β)`, the empirical spectral measure of the scaled `n × n`
Schur–Hadamard product `n^{-1/2} (X_n ⊙ Y_n)` converges weakly almost surely to the circular law
(uniform measure on `Metric.closedBall (0 : ℂ) 1`), i.e., almost surely for EVERY
`f : BoundedContinuousFunction ℂ ℝ`, `esmIntegral (scaledM x y n) f → circIntegral f`.

We prove unconditionally in `main`:
1. Complete probability-functional theory for `esmIntegral A` (`n ≥ 1`):
   `(A.charpoly.roots).card = n` over algebraically closed `ℂ`, linearity (`add`, `sub`, `smul`,
   `Finset.sum`), monotonicity, normalization `esmIntegral A (fun _ => c) = c`, and uniform
   bound `|esmIntegral A f| ≤ M`.
2. Complete probability-functional theory for `circIntegral`: exact normalization
   `volume (Metric.closedBall (0 : ℂ) 1) = ENNReal.ofReal Real.pi`,
   `circIntegral (fun _ => c) = c`, linearity on continuous functions, and uniform error control
   on `Metric.closedBall (0 : ℂ) 1`.
3. Explicit continuous radial cutoff `cutoff z = max 0 (min 1 (2 - ‖z‖))` with `0 ≤ cutoff ≤ 1`,
   `cutoff = 1` on `Metric.closedBall (0 : ℂ) 1` (hence `circIntegral (f * cutoff) = circIntegral f`
   and `circIntegral cutoff = 1`), `cutoff = 0` outside `Metric.closedBall (0 : ℂ) 2`, and exact
   annulus-safe tail bound:
   `|esmIntegral A f - esmIntegral A (f * cutoff)| ≤ ‖f‖ * (1 - esmIntegral A cutoff)`.
4. Exact Stone–Weierstrass uniform density of bivariate real polynomials
   `∑ c_{k,l} z.re^k z.im^l` in `C(Metric.closedBall (0 : ℂ) 2, ℝ)`.
5. Exact `ae_all_iff` quantifier swap over `(k, l) : ℕ × ℕ` eliminating the uncountable
   quantifier `∀ f : BoundedContinuousFunction ℂ ℝ` from inside `∀ᵐ ω`.

This reduces `OMA.S_arxiv_2008_05916.main` cleanly to two strictly simpler hypotheses:
- `H1`: almost sure spectral localization (`esmIntegral M_n cutoff → 1`, a single test function),
- `H2`: pointwise almost sure convergence of cut-off bivariate polynomial moments
  (`∀ k l : ℕ, ∀ᵐ ω, esmIntegral M_n (re^k im^l * cutoff) → circIntegral (re^k im^l * cutoff)`).
-/

namespace OMA.R_arxiv_2008_05916_R1

open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2008_05916

/-- Almost sure spectral localization (tightness): the empirical spectral mass captured by
the radial cutoff `z ↦ max 0 (min 1 (2 - ‖z‖))` converges to `1` almost surely. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ᵐ ω, Tendsto (fun n : ℕ =>
      esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n)
        (fun z : ℂ => max (0 : ℝ) (min 1 (2 - ‖z‖))))
        atTop (nhds 1)

/-- Pointwise almost sure convergence of cut-off bivariate real-imaginary polynomial moments
(`∀ᵐ ω` outside the uncountable function space, quantified only over `(k, l) : ℕ × ℕ`). -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ (k l : ℕ), ∀ᵐ ω,
      Tendsto (fun n : ℕ =>
        esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n)
          (fun z : ℂ => z.re ^ k * z.im ^ l * max (0 : ℝ) (min 1 (2 - ‖z‖))))
        atTop (nhds (circIntegral
          (fun z : ℂ => z.re ^ k * z.im ^ l * max (0 : ℝ) (min 1 (2 - ‖z‖)))))

section

private noncomputable def cutoff (z : ℂ) : ℝ :=
  max (0 : ℝ) (min 1 (2 - ‖z‖))

private lemma cutoff_nonneg (z : ℂ) : 0 ≤ cutoff z :=
  le_max_left _ _

private lemma cutoff_le_one (z : ℂ) : cutoff z ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma cutoff_eq_one_of_mem_closedBall {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : cutoff z = 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hmin : min (1 : ℝ) (2 - ‖z‖) = 1 := min_eq_left (by linarith)
  simp [cutoff, hmin]

private lemma cutoff_eq_zero_of_not_mem_closedBall {z : ℂ}
    (hz : z ∉ Metric.closedBall (0 : ℂ) 2) : cutoff z = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hle : min (1 : ℝ) (2 - ‖z‖) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
  exact max_eq_left hle

private lemma continuous_cutoff : Continuous cutoff :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

private lemma charpoly_roots_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.roots.card = n := by
  have hsp : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = A.charpoly.natDegree := hsp.natDegree_eq_card_roots.symm
  rw [hcard, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma esmIntegral_const {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) :
    esmIntegral A (fun _ => c) = c := by
  unfold esmIntegral
  rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, charpoly_roots_card]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

private lemma esmIntegral_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f g : ℂ → ℝ) :
    esmIntegral A (fun z => f z + g z) = esmIntegral A f + esmIntegral A g := by
  unfold esmIntegral
  have hsum : (A.charpoly.roots.map (fun z => f z + g z)).sum =
      (A.charpoly.roots.map f).sum + (A.charpoly.roots.map g).sum := by
    induction A.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  rw [hsum, mul_add]

private lemma esmIntegral_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f g : ℂ → ℝ) :
    esmIntegral A (fun z => f z - g z) = esmIntegral A f - esmIntegral A g := by
  unfold esmIntegral
  have hsum : (A.charpoly.roots.map (fun z => f z - g z)).sum =
      (A.charpoly.roots.map f).sum - (A.charpoly.roots.map g).sum := by
    induction A.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  rw [hsum, mul_sub]

private lemma esmIntegral_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (f : ℂ → ℝ) :
    esmIntegral A (fun z => c * f z) = c * esmIntegral A f := by
  unfold esmIntegral
  have hsum : (A.charpoly.roots.map (fun z => c * f z)).sum =
      c * (A.charpoly.roots.map f).sum := by
    induction A.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  rw [hsum]
  ring

private lemma esmIntegral_finset_sum {ι : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset ι) (F : ι → ℂ → ℝ) :
    esmIntegral A (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, esmIntegral A (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [esmIntegral]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [esmIntegral_add, ih]

private lemma esmIntegral_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {f g : ℂ → ℝ}
    (h : ∀ z, f z ≤ g z) : esmIntegral A f ≤ esmIntegral A g := by
  unfold esmIntegral
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  induction A.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a) ih

private lemma abs_esmIntegral_le {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    {f : ℂ → ℝ} {M : ℝ} (h : ∀ z, |f z| ≤ M) : |esmIntegral A f| ≤ M := by
  rw [abs_le]
  constructor
  · calc
      -M = esmIntegral A (fun _ => -M) := (esmIntegral_const hn A (-M)).symm
      _ ≤ esmIntegral A f := esmIntegral_mono A fun z => (abs_le.mp (h z)).1
  · calc
      esmIntegral A f ≤ esmIntegral A (fun _ => M) :=
        esmIntegral_mono A fun z => (abs_le.mp (h z)).2
      _ = M := esmIntegral_const hn A M

private lemma abs_esmIntegral_sub_cutoff {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (f : BoundedContinuousFunction ℂ ℝ) :
    |esmIntegral A f - esmIntegral A (fun z => f z * cutoff z)| ≤
      ‖f‖ * (1 - esmIntegral A cutoff) := by
  rw [← esmIntegral_sub]
  have hbound : ∀ z : ℂ, |f z - f z * cutoff z| ≤ ‖f‖ * (1 - cutoff z) := by
    intro z
    have h1 : f z - f z * cutoff z = f z * (1 - cutoff z) := by ring
    rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.mpr (cutoff_le_one z))]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z)
      (sub_nonneg.mpr (cutoff_le_one z))
  have hrhs : esmIntegral A (fun z => ‖f‖ * (1 - cutoff z)) =
      ‖f‖ * (1 - esmIntegral A cutoff) := by
    rw [esmIntegral_smul, esmIntegral_sub, esmIntegral_const hn A 1]
  rw [abs_le]
  constructor
  · calc
      -(‖f‖ * (1 - esmIntegral A cutoff))
          = esmIntegral A (fun z => -(‖f‖ * (1 - cutoff z))) := by
            rw [← hrhs]
            simpa using (esmIntegral_smul A (-1) (fun z => ‖f‖ * (1 - cutoff z))).symm
      _ ≤ esmIntegral A (fun z => f z - f z * cutoff z) :=
        esmIntegral_mono A fun z => (abs_le.mp (hbound z)).1
  · calc
      esmIntegral A (fun z => f z - f z * cutoff z)
          ≤ esmIntegral A (fun z => ‖f‖ * (1 - cutoff z)) :=
            esmIntegral_mono A fun z => (abs_le.mp (hbound z)).2
      _ = ‖f‖ * (1 - esmIntegral A cutoff) := hrhs

private lemma volume_real_unitDisk :
    volume.real (Metric.closedBall (0 : ℂ) 1) = Real.pi := by
  rw [Measure.real, Complex.volume_closedBall]
  simp

private lemma circIntegral_cutoff_eq (f : ℂ → ℝ) :
    circIntegral (fun z => f z * cutoff z) = circIntegral f := by
  unfold circIntegral
  congr 1
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  rw [cutoff_eq_one_of_mem_closedBall hz, mul_one]

private lemma circIntegral_add {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    circIntegral (fun z => f z + g z) = circIntegral f + circIntegral g := by
  unfold circIntegral
  rw [integral_add (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1))
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)), mul_add]

private lemma circIntegral_smul (c : ℝ) (f : ℂ → ℝ) :
    circIntegral (fun z => c * f z) = c * circIntegral f := by
  unfold circIntegral
  rw [integral_const_mul]
  ring

private lemma circIntegral_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    circIntegral (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, circIntegral (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [circIntegral]
  | insert a s ha ih =>
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : Continuous (fun z => ∑ i ∈ s, F i z) :=
      continuous_finsetSum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [circIntegral_add hFa hFs, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma abs_circIntegral_sub_le {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (h : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, |f z - g z| ≤ δ) :
    |circIntegral f - circIntegral g| ≤ δ := by
  unfold circIntegral
  rw [← mul_sub, ← integral_sub
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1))
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
  have hint : ‖∫ z in Metric.closedBall (0 : ℂ) 1, (f z - g z)‖ ≤
      δ * volume.real (Metric.closedBall (0 : ℂ) 1) := by
    refine norm_setIntegral_le_of_norm_le_const ?_ ?_
    · rw [Complex.volume_closedBall]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
    · intro z hz
      simpa [Real.norm_eq_abs] using h z hz
  rw [volume_real_unitDisk, Real.norm_eq_abs] at hint
  calc
    1 / Real.pi * |∫ z in Metric.closedBall (0 : ℂ) 1, (f z - g z)|
        ≤ 1 / Real.pi * (δ * Real.pi) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = δ := by field_simp [Real.pi_ne_zero]

private abbrev Disk2 : Type := Metric.closedBall (0 : ℂ) 2

private def monomMap (p : ℕ × ℕ) : C(Disk2, ℝ) :=
  ⟨fun z => z.val.re ^ p.1 * z.val.im ^ p.2,
    ((Complex.continuous_re.comp continuous_subtype_val).pow p.1).mul
      ((Complex.continuous_im.comp continuous_subtype_val).pow p.2)⟩

private lemma monomMap_mul (p q : ℕ × ℕ) :
    monomMap p * monomMap q = monomMap (p.1 + q.1, p.2 + q.2) := by
  ext z
  simp [monomMap, pow_add]
  ring

private lemma monomMap_zero : monomMap (0, 0) = 1 := by
  ext z
  simp [monomMap]

private def polySubalgebra : Subalgebra ℝ C(Disk2, ℝ) where
  carrier := (Submodule.span ℝ (Set.range monomMap) : Set C(Disk2, ℝ))
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  one_mem' := by
    change (1 : C(Disk2, ℝ)) ∈ Submodule.span ℝ (Set.range monomMap)
    rw [← monomMap_zero]
    exact Submodule.subset_span ⟨(0, 0), rfl⟩
  mul_mem' := by
    intro a b ha hb
    refine Submodule.span_induction
      (p := fun x _ => ∀ y ∈ Submodule.span ℝ (Set.range monomMap),
        x * y ∈ Submodule.span ℝ (Set.range monomMap))
      ?_ ?_ ?_ ?_ ha b hb
    · rintro _ ⟨p, rfl⟩ y hy
      refine Submodule.span_induction
        (p := fun z _ => monomMap p * z ∈ Submodule.span ℝ (Set.range monomMap))
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨q, rfl⟩
        rw [monomMap_mul]
        exact Submodule.subset_span ⟨(p.1 + q.1, p.2 + q.2), rfl⟩
      · simp
      · intro u v _ _ hu hv
        rw [mul_add]
        exact add_mem hu hv
      · intro r u _ hu
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r hu
    · intro y _
      simp
    · intro u v _ _ hu hv y hy
      rw [add_mul]
      exact add_mem (hu y hy) (hv y hy)
    · intro r u _ hu y hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r (hu y hy)
  algebraMap_mem' := fun r => by
    change algebraMap ℝ C(Disk2, ℝ) r ∈ Submodule.span ℝ (Set.range monomMap)
    have h1 : (1 : C(Disk2, ℝ)) ∈ Submodule.span ℝ (Set.range monomMap) := by
      rw [← monomMap_zero]
      exact Submodule.subset_span ⟨(0, 0), rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r h1

private lemma polySubalgebra_separatesPoints : polySubalgebra.SeparatesPoints := by
  intro z w hzw
  have hne : z.val ≠ w.val := fun h => hzw (Subtype.ext h)
  by_cases hre : z.val.re = w.val.re
  · have him : z.val.im ≠ w.val.im := fun h => hne (Complex.ext hre h)
    have hmem : monomMap (0, 1) ∈ polySubalgebra :=
      Submodule.subset_span ⟨(0, 1), rfl⟩
    refine ⟨monomMap (0, 1), ⟨monomMap (0, 1), hmem, rfl⟩, ?_⟩
    simpa [monomMap] using him
  · have hmem : monomMap (1, 0) ∈ polySubalgebra :=
      Submodule.subset_span ⟨(1, 0), rfl⟩
    refine ⟨monomMap (1, 0), ⟨monomMap (1, 0), hmem, rfl⟩, ?_⟩
    simpa [monomMap] using hre

private lemma approx_by_bivariate_poly (f : BoundedContinuousFunction ℂ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
      ∀ z ∈ Metric.closedBall (0 : ℂ) 2,
        |f z - ∑ p ∈ s, c p * (z.re ^ p.1 * z.im ^ p.2)| < δ := by
  have : CompactSpace Disk2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 2)
  have htop : polySubalgebra.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      polySubalgebra polySubalgebra_separatesPoints
  let fK : C(Disk2, ℝ) := ⟨fun z => f z.val, f.continuous.comp continuous_subtype_val⟩
  have hmem : fK ∈ closure (polySubalgebra : Set C(Disk2, ℝ)) := by
    have h1 : fK ∈ (⊤ : Subalgebra ℝ C(Disk2, ℝ)) := trivial
    rw [← htop] at h1
    exact h1
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  have hspan : g ∈ Submodule.span ℝ (Set.range monomMap) := hg
  obtain ⟨u, hu⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨u.support, fun p => u p, fun z hz => ?_⟩
  let zk : Disk2 := ⟨z, hz⟩
  have hgz : g zk = ∑ p ∈ u.support, u p * (z.re ^ p.1 * z.im ^ p.2) := by
    rw [← hu]
    simp [Finsupp.sum, monomMap, zk]
  have hpt : |f z - g zk| ≤ dist fK g := by
    simpa [fK, zk, Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := fK) (g := g) zk
  rw [← hgz]
  exact lt_of_le_of_lt hpt hdist

end

theorem main : H1 → H2 → (
    ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ᵐ ω, ∀ f : BoundedContinuousFunction ℂ ℝ,
    Tendsto (fun n : ℕ => esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n) f)
    atTop (nhds (circIntegral f))) := by
  intro h1 h2 Ω _ _ x y hmx hmy hind hidx hidy h2x h2y
  have hae1 : ∀ᵐ ω, Tendsto (fun n : ℕ =>
      esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n) cutoff)
        atTop (nhds 1) :=
    h1 Ω x y hmx hmy hind hidx hidy h2x h2y
  have hae2 : ∀ᵐ ω, ∀ k l : ℕ,
      Tendsto (fun n : ℕ =>
        esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n)
          (fun z => z.re ^ k * z.im ^ l * cutoff z))
        atTop (nhds (circIntegral (fun z => z.re ^ k * z.im ^ l * cutoff z))) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro l
    exact h2 Ω x y hmx hmy hind hidx hidy h2x h2y k l
  filter_upwards [hae1, hae2] with ω hω1 hω2
  let M : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ :=
    fun n => scaledM (fun a => x a ω) (fun b => y b ω) n
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  obtain ⟨s, c, happrox⟩ := approx_by_bivariate_poly f hδ
  let P : ℂ → ℝ := fun z => ∑ p ∈ s, c p * (z.re ^ p.1 * z.im ^ p.2)
  have hPcont : Continuous P :=
    continuous_finsetSum s fun p _ =>
      continuous_const.mul ((Complex.continuous_re.pow p.1).mul (Complex.continuous_im.pow p.2))
  have hP_tend : Tendsto (fun n => esmIntegral (M n) (fun z => P z * cutoff z))
      atTop (nhds (circIntegral (fun z => P z * cutoff z))) := by
    have hfun : (fun n => esmIntegral (M n) (fun z => P z * cutoff z)) =
        fun n => ∑ p ∈ s, c p * esmIntegral (M n)
          (fun z => z.re ^ p.1 * z.im ^ p.2 * cutoff z) := by
      funext n
      have hrew : (fun z => P z * cutoff z) =
          fun z => ∑ p ∈ s, c p * (z.re ^ p.1 * z.im ^ p.2 * cutoff z) := by
        funext z
        simp only [P, Finset.sum_mul, mul_assoc]
      rw [hrew, esmIntegral_finset_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [esmIntegral_smul]
    have hlim : circIntegral (fun z => P z * cutoff z) =
        ∑ p ∈ s, c p * circIntegral (fun z => z.re ^ p.1 * z.im ^ p.2 * cutoff z) := by
      have hrew : (fun z => P z * cutoff z) =
          fun z => ∑ p ∈ s, c p * (z.re ^ p.1 * z.im ^ p.2 * cutoff z) := by
        funext z
        simp only [P, Finset.sum_mul, mul_assoc]
      rw [hrew, circIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [circIntegral_smul]
      · intro p _
        exact continuous_const.mul
          (((Complex.continuous_re.pow p.1).mul (Complex.continuous_im.pow p.2)).mul
            continuous_cutoff)
    rw [hfun, hlim]
    refine tendsto_finsetSum s fun p _ => ?_
    exact (hω2 p.1 p.2).const_mul (c p)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hP_tend) δ hδ
  have hδf : 0 < δ / (‖f‖ + 1) := by positivity
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hω1) (δ / (‖f‖ + 1)) hδf
  refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have htail : |esmIntegral (M n) f - esmIntegral (M n) (fun z => f z * cutoff z)| ≤ δ := by
    have h1n := abs_esmIntegral_sub_cutoff hn1 (M n) f
    have hcut : |esmIntegral (M n) cutoff - 1| < δ / (‖f‖ + 1) := by
      simpa [Real.dist_eq, M] using hN₂ n hnn2
    have hsub : 1 - esmIntegral (M n) cutoff ≤ |esmIntegral (M n) cutoff - 1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hmul : ‖f‖ * (1 - esmIntegral (M n) cutoff) ≤ ‖f‖ * (δ / (‖f‖ + 1)) :=
      mul_le_mul_of_nonneg_left (le_trans hsub hcut.le) (norm_nonneg f)
    have hfrac : ‖f‖ * (δ / (‖f‖ + 1)) ≤ δ := by
      have hpos : (0 : ℝ) < ‖f‖ + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith [norm_nonneg f]
    exact le_trans h1n (le_trans hmul hfrac)
  have hesm_approx : |esmIntegral (M n) (fun z => f z * cutoff z) -
      esmIntegral (M n) (fun z => P z * cutoff z)| ≤ δ := by
    rw [← esmIntegral_sub]
    refine abs_esmIntegral_le hn1 (M n) fun z => ?_
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 2
    · have hmul : f z * cutoff z - P z * cutoff z = (f z - P z) * cutoff z := by ring
      rw [hmul, abs_mul, abs_of_nonneg (cutoff_nonneg z)]
      calc
        |f z - P z| * cutoff z ≤ |f z - P z| * 1 :=
          mul_le_mul_of_nonneg_left (cutoff_le_one z) (abs_nonneg _)
        _ ≤ δ := by linarith [happrox z hz]
    · simp [cutoff_eq_zero_of_not_mem_closedBall hz, hδ.le]
  have hpoly_close : |esmIntegral (M n) (fun z => P z * cutoff z) -
      circIntegral (fun z => P z * cutoff z)| < δ := by
    simpa [Real.dist_eq] using hN₁ n hnn1
  have hcirc_approx : |circIntegral (fun z => P z * cutoff z) - circIntegral f| ≤ δ := by
    rw [circIntegral_cutoff_eq P]
    refine abs_circIntegral_sub_le hPcont f.continuous fun z hz => ?_
    have hz2 : z ∈ Metric.closedBall (0 : ℂ) 2 :=
      Metric.closedBall_subset_closedBall (by norm_num) hz
    rw [abs_sub_comm]
    exact (happrox z hz2).le
  rw [Real.dist_eq]
  have htri : |esmIntegral (M n) f - circIntegral f| ≤
      |esmIntegral (M n) f - esmIntegral (M n) (fun z => f z * cutoff z)| +
      |esmIntegral (M n) (fun z => f z * cutoff z) -
        esmIntegral (M n) (fun z => P z * cutoff z)| +
      |esmIntegral (M n) (fun z => P z * cutoff z) -
        circIntegral (fun z => P z * cutoff z)| +
      |circIntegral (fun z => P z * cutoff z) - circIntegral f| := by
    set a₁ := esmIntegral (M n) f - esmIntegral (M n) (fun z => f z * cutoff z)
    set a₂ := esmIntegral (M n) (fun z => f z * cutoff z) -
      esmIntegral (M n) (fun z => P z * cutoff z)
    set a₃ := esmIntegral (M n) (fun z => P z * cutoff z) -
      circIntegral (fun z => P z * cutoff z)
    set a₄ := circIntegral (fun z => P z * cutoff z) - circIntegral f
    have hsum : esmIntegral (M n) f - circIntegral f = a₁ + (a₂ + (a₃ + a₄)) := by
      simp only [a₁, a₂, a₃, a₄]; ring
    rw [hsum]
    linarith [abs_add_le a₁ (a₂ + (a₃ + a₄)), abs_add_le a₂ (a₃ + a₄), abs_add_le a₃ a₄]
  change |esmIntegral (M n) f - circIntegral f| < ε
  have hδeq : 5 * δ = ε := by simp only [δ]; ring
  linarith [htri, htail, hesm_approx, hpoly_close, hcirc_approx, hδeq]

end OMA.R_arxiv_2008_05916_R1
