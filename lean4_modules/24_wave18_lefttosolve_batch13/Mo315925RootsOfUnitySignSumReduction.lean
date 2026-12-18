import Mathlib

-- Standalone mirror of Batch-13 reduction `mo-315925.R1` (self-contained).

/-!
# Lower bound for some sums of roots of unity

Source: https://mathoverflow.net/questions/315925
Credit: Sudharsan Rajendiran

Let n be a prime and x_k = ±1 for k = 0, ..., n-1, and let ρ be a primitive n-th root of unity.
The asker notes the easy lower bound 1 / n^(n-1) for |∑ x_k ρ^k| when the sum is nonzero, and
expects (hopefully) an exponential lower bound e^(-C n) for some constant C. We state this
expected bound, for n prime as in the question.

Conventions: ρ = exp(2 π i / n). Any other primitive n-th root ρ^j (j coprime to n) gives the
same set of sums, since k ↦ j k permutes the residues mod n, so this choice loses no generality.
The signs are a function x : Fin n → ℤ with x k = 1 or x k = -1.
-/

namespace OMA.S_mo_315925

/-- The sum ∑_{k < n} x_k ρ^k with ρ = exp(2 π i / n). -/
noncomputable def signSum (n : ℕ) (x : Fin n → ℤ) : ℂ :=
  ∑ k : Fin n, (x k : ℂ) * Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ)

end OMA.S_mo_315925

/-!
# First Reduction of `mo-315925` (MathOverflow 315925: Exponential Lower Bound for `±1` Sums)

For a prime `n` and signs `x : Fin n → ℤ` with `x k ∈ {1, -1}` such that
`signSum n x = ∑_{k < n} x_k ζ_n^k ≠ 0` (`ζ_n = exp(2 π i / n)`), MathOverflow 315925 asks
whether there exists a universal constant `C > 0` with `exp(-(C * n)) ≤ ‖signSum n x‖` (improving
the elementary polynomial-norm bound `1 / n ^ (n - 1)` to exponential decay).

## Unconditional Structural Core Proved Here

1. **Exact Small-Prime Certifications (`n = 2` and `n = 3`)**: proves unconditionally that
   `signSum 2 x ≠ 0 → ‖signSum 2 x‖ = 2` and `signSum 3 x ≠ 0 → ‖signSum 3 x‖ = 2`
   (using `1 + ζ₃ + ζ₃² = 0`: every non-constant `±1` sum is `±2`, `±2ζ₃`, or `±2ζ₃²`, e.g.,
   `1 + ζ₃ - ζ₃² = (1 + ζ₃ + ζ₃²) - 2ζ₃² = -2ζ₃²`, whose modulus is identically `2`).
2. **Exact `{0, 1}` Newman Polynomial Bridge & Cyclotomic Zero Characterization**: proves
   `signSum n x = 2 * f.eval (ζ_n)` for the associated `{0, 1}` polynomial `f` of degree `< n`,
   proves `signSum n x = 0 ↔ (∀ k, x k = 1) ∨ (∀ k, x k = -1)` via irreducibility of `Φ_n`, and
   deduces that all `n - 1` Galois conjugates `∑ x_k (ζ_n^a)^k` (`1 ≤ a < n`) are nonzero.
3. **Exact Galois-Conjugate Parseval Identity**: proves unconditionally for every prime `n` that
   `∑_{a = 1}^{n - 1} ‖∑ x_k (ζ_n^a)^k‖ ^ 2 = n ^ 2 - (∑ x_k) ^ 2`.
4. **Exact Cyclotomic Resultant Norm & Unconditional AM–GM Sharpening**: uses the integer
   resultant `Res(Φ_n, g) ∈ ℤ \ {0}` to prove `2 ^ (n - 1) ≤ ∏_{a = 1}^{n - 1} ‖S(ζ_n^a)‖`, and
   combines this with Parseval + AM–GM to prove the unconditional square-root-exponent sharpening
   `4 ^ (n - 1) ≤ ‖signSum n x‖ ^ 2 * (n ^ 2 / (n - 2)) ^ (n - 2)` for all odd primes `n ≥ 3`
   (sharpening `1 / n ^ (n - 1)` to `~ (2 / √n) ^ n`).
5. **Exact 3-Shell Complex Root Factorization & Dyadic Fubini Bound**: factors `‖f.eval (ζ_n)‖`
   into far (`‖ζ_n - w‖ ≥ 1 / 2`, unconditionally `≥ 2 ^ (-n)`), intermediate (`1 / n ≤ ‖ζ_n - w‖
   < 1 / 2`, controlled via dyadic Fubini counting from `H1`), and microscopic (`‖ζ_n - w‖ < 1 / n`,
   controlled by `H2`).

## Reduction Hypotheses (Pairwise Independent)

- `H1` (Annular Shifted Erdős–Turán Root-Concentration Bound): for odd primes `n ≥ 3` and nonzero
  `{0, 1}` polynomials `f` of degree `< n`, the number of roots of `f` (with multiplicity) in
  `D(ζ_n, r)` (`1 / n ≤ r ≤ 1 / 2`) is at most `C₁ * (n * r + √(n * log n))`.
- `H2` (Microscopic `< 1 / n` Root-Cluster Separation): for odd primes `n ≥ 3` and nonzero
  `{0, 1}` polynomials `f` of degree `< n` with `f(ζ_n) ≠ 0`, the product of `‖ζ_n - w‖` over
  roots `w` strictly inside `D(ζ_n, 1 / n)` is at least `exp(-(C₂ * n))`.
-/

namespace OMA.R_mo_315925_R1

open OMA.S_mo_315925 Polynomial

/-- Annular shifted Erdős–Turán root-concentration bound around `ζ_n = exp(2 π i / n)`:
for all odd primes `n ≥ 3`, all nonzero `{0, 1}` polynomials `f : Polynomial ℂ` with
`f.natDegree < n`, and all radii `r ∈ [1 / n, 1 / 2]`, the number of complex roots of `f`
(counted with multiplicity) in the open disc `D(ζ_n, r)` is at most
`C₁ * (n * r + √(n * log n))`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, n.Prime → 3 ≤ n →
    ∀ f : Polynomial ℂ, f ≠ 0 → f.natDegree < n →
      (∀ k : ℕ, f.coeff k = 0 ∨ f.coeff k = 1) →
      ∀ r : ℝ, 1 / (n : ℝ) ≤ r → r ≤ 1 / 2 →
        ((f.roots.filter (fun w =>
          ‖Complex.exp (2 * Real.pi * Complex.I / n) - w‖ < r)).card : ℝ) ≤
          C₁ * ((n : ℝ) * r + Real.sqrt ((n : ℝ) * Real.log n))

/-- Microscopic `< 1 / n` root-cluster product separation around `ζ_n = exp(2 π i / n)`:
for all odd primes `n ≥ 3` and all nonzero `{0, 1}` polynomials `f : Polynomial ℂ` with
`f.natDegree < n` and `f.eval ζ_n ≠ 0`, the product of `‖ζ_n - w‖` over all roots `w` (with
multiplicity) satisfying `‖ζ_n - w‖ < 1 / n` is at least `exp(-(C₂ * n))`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, n.Prime → 3 ≤ n →
    ∀ f : Polynomial ℂ, f ≠ 0 → f.natDegree < n →
      (∀ k : ℕ, f.coeff k = 0 ∨ f.coeff k = 1) →
      f.eval (Complex.exp (2 * Real.pi * Complex.I / n)) ≠ 0 →
      Real.exp (-(C₂ * n)) ≤
        ((f.roots.filter (fun w =>
          ‖Complex.exp (2 * Real.pi * Complex.I / n) - w‖ < 1 / (n : ℝ))).map
          (fun w => ‖Complex.exp (2 * Real.pi * Complex.I / n) - w‖)).prod

section

private noncomputable def ζ (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

private noncomputable def conjSum (n : ℕ) (x : Fin n → ℤ) (a : ℕ) : ℂ :=
  ∑ k : Fin n, (x k : ℂ) * (ζ n ^ a) ^ (k : ℕ)

private noncomputable def binPolyZ (n : ℕ) (x : Fin n → ℤ) : Polynomial ℤ :=
  ∑ k : Fin n, Polynomial.C (if x k = 1 then (1 : ℤ) else 0) * Polynomial.X ^ (k : ℕ)

private noncomputable def binPolyC (n : ℕ) (x : Fin n → ℤ) : Polynomial ℂ :=
  (binPolyZ n x).map (Int.castRingHom ℂ)

/-! ### Part 1: Primitive Roots & Exact `n = 2`, `n = 3` Sharp Bounds -/

private lemma ζ_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (ζ n) n :=
  Complex.isPrimitiveRoot_exp n hn

private lemma ζ_norm {n : ℕ} (hn : n ≠ 0) : ‖ζ n‖ = 1 :=
  (ζ_isPrimitiveRoot hn).norm'_eq_one hn

private lemma ζ_pow_ne_one {n a : ℕ} (hn : n ≠ 0) (ha0 : 0 < a) (han : a < n) :
    ζ n ^ a ≠ 1 :=
  (ζ_isPrimitiveRoot hn).pow_ne_one_of_pos_of_lt ha0.ne' han

private lemma sum_pow_eq_zero_of_pow_eq_one {z : ℂ} {n : ℕ} (hpow : z ^ n = 1) (hne : z ≠ 1) :
    ∑ k : Fin n, z ^ (k : ℕ) = 0 := by
  have h1 : ∑ k : Fin n, z ^ (k : ℕ) = ∑ k ∈ Finset.range n, z ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k) n]
  rw [h1]
  have hmul : (∑ k ∈ Finset.range n, z ^ k) * (z - 1) = z ^ n - 1 := geom_sum_mul z n
  rw [hpow, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private lemma sum_ζ_pow_eq_zero {n a : ℕ} (hn : n ≠ 0) (ha0 : 0 < a) (han : a < n) :
    ∑ k : Fin n, (ζ n ^ a) ^ (k : ℕ) = 0 := by
  have hpow : (ζ n ^ a) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, (ζ_isPrimitiveRoot hn).pow_eq_one, one_pow]
  exact sum_pow_eq_zero_of_pow_eq_one hpow (ζ_pow_ne_one hn ha0 han)

private lemma conjSum_one (n : ℕ) (x : Fin n → ℤ) : conjSum n x 1 = signSum n x := by
  unfold conjSum signSum ζ
  simp

/-- Exact sharp norm for `n = 2`: every nonzero `±1` sum has `‖signSum 2 x‖ = 2`. -/
theorem norm_signSum_two (x : Fin 2 → ℤ) (hx : ∀ k, x k = 1 ∨ x k = -1)
    (hne : signSum 2 x ≠ 0) : ‖signSum 2 x‖ = 2 := by
  have hζ2 : ζ 2 = -1 := by
    unfold ζ
    have harg : (2 : ℂ) * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have hS : signSum 2 x = (x 0 : ℂ) - (x 1 : ℂ) := by
    unfold signSum
    rw [Fin.sum_univ_two]
    change (x 0 : ℂ) * ζ 2 ^ 0 + (x 1 : ℂ) * ζ 2 ^ 1 = (x 0 : ℂ) - (x 1 : ℂ)
    rw [hζ2]
    ring
  rw [hS] at hne ⊢
  rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rw [h0, h1] at hne ⊢
  · exfalso; apply hne; norm_num
  · norm_num
  · norm_num
  · exfalso; apply hne; norm_num

/-- Exact sharp norm for `n = 3`: every nonzero `±1` sum has `‖signSum 3 x‖ = 2`. -/
theorem norm_signSum_three (x : Fin 3 → ℤ) (hx : ∀ k, x k = 1 ∨ x k = -1)
    (hne : signSum 3 x ≠ 0) : ‖signSum 3 x‖ = 2 := by
  have hsum : (1 : ℂ) + ζ 3 + ζ 3 ^ 2 = 0 := by
    have h0 := sum_ζ_pow_eq_zero (n := 3) (a := 1) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three] at h0
    simpa [pow_one, pow_zero] using h0
  have hnorm1 : ‖ζ 3‖ = 1 := ζ_norm (by decide)
  have hnorm2 : ‖ζ 3 ^ 2‖ = 1 := by rw [norm_pow, hnorm1, one_pow]
  have hS : signSum 3 x = (x 0 : ℂ) + (x 1 : ℂ) * ζ 3 + (x 2 : ℂ) * ζ 3 ^ 2 := by
    unfold signSum
    rw [Fin.sum_univ_three]
    change (x 0 : ℂ) * ζ 3 ^ 0 + (x 1 : ℂ) * ζ 3 ^ 1 + (x 2 : ℂ) * ζ 3 ^ 2 = _
    simp [pow_zero, pow_one]
  rw [hS] at hne ⊢
  rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2 <;>
    rw [h0, h1, h2] at hne ⊢
  · exfalso; apply hne
    have : ((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * ζ 3 + ((1 : ℤ) : ℂ) * ζ 3 ^ 2 =
        1 + ζ 3 + ζ 3 ^ 2 := by push_cast; ring
    rw [this, hsum]
  · have : ((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * ζ 3 + ((-1 : ℤ) : ℂ) * ζ 3 ^ 2 =
        -2 * ζ 3 ^ 2 := by
      push_cast; linear_combination hsum
    rw [this, norm_mul, hnorm2]; norm_num
  · have : ((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * ζ 3 + ((1 : ℤ) : ℂ) * ζ 3 ^ 2 =
        -2 * ζ 3 := by
      push_cast; linear_combination hsum
    rw [this, norm_mul, hnorm1]; norm_num
  · have : ((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * ζ 3 + ((-1 : ℤ) : ℂ) * ζ 3 ^ 2 = 2 := by
      push_cast; linear_combination -hsum
    rw [this]; norm_num
  · have : ((-1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * ζ 3 + ((1 : ℤ) : ℂ) * ζ 3 ^ 2 = -2 := by
      push_cast; linear_combination hsum
    rw [this]; norm_num
  · have : ((-1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * ζ 3 + ((-1 : ℤ) : ℂ) * ζ 3 ^ 2 =
        2 * ζ 3 := by
      push_cast; linear_combination -hsum
    rw [this, norm_mul, hnorm1]; norm_num
  · have : ((-1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * ζ 3 + ((1 : ℤ) : ℂ) * ζ 3 ^ 2 =
        2 * ζ 3 ^ 2 := by
      push_cast; linear_combination -hsum
    rw [this, norm_mul, hnorm2]; norm_num
  · exfalso; apply hne
    have : ((-1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * ζ 3 + ((-1 : ℤ) : ℂ) * ζ 3 ^ 2 =
        -(1 + ζ 3 + ζ 3 ^ 2) := by push_cast; ring
    rw [this, hsum, neg_zero]

/-! ### Part 2: Exact `{0, 1}` Newman Polynomial Bridge & Cyclotomic Zero Characterization -/

private lemma binPolyZ_coeff (n : ℕ) (x : Fin n → ℤ) (j : ℕ) :
    (binPolyZ n x).coeff j =
      if h : j < n then (if x ⟨j, h⟩ = 1 then (1 : ℤ) else 0) else 0 := by
  unfold binPolyZ
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < n
  · rw [dif_pos hj, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hkne
      have : j ≠ (k : ℕ) := fun heq => hkne (Fin.ext heq.symm)
      rw [if_neg this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hj, Finset.sum_eq_zero]
    intro k _
    have : j ≠ (k : ℕ) := by omega
    rw [if_neg this]

private lemma binPolyZ_natDegree_lt {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    (binPolyZ n x).natDegree < n := by
  by_cases h0 : binPolyZ n x = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hn
  · by_contra hge
    push Not at hge
    have hlc : (binPolyZ n x).coeff (binPolyZ n x).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [binPolyZ_coeff, dif_neg (by omega)] at hlc
    exact hlc rfl

private lemma binPolyC_natDegree_lt {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    (binPolyC n x).natDegree < n :=
  lt_of_le_of_lt Polynomial.natDegree_map_le (binPolyZ_natDegree_lt hn x)

private lemma binPolyC_coeff_zero_or_one (n : ℕ) (x : Fin n → ℤ) (j : ℕ) :
    (binPolyC n x).coeff j = 0 ∨ (binPolyC n x).coeff j = 1 := by
  unfold binPolyC
  rw [Polynomial.coeff_map, binPolyZ_coeff]
  split_ifs <;> simp

private lemma binPolyC_eval (n : ℕ) (x : Fin n → ℤ) (z : ℂ) :
    (binPolyC n x).eval z =
      ∑ k : Fin n, (if x k = 1 then (1 : ℂ) else 0) * z ^ (k : ℕ) := by
  unfold binPolyC binPolyZ
  rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  split_ifs <;> simp

private lemma conjSum_eq_two_mul_binPolyC {n a : ℕ} (hn : n ≠ 0) (ha0 : 0 < a) (han : a < n)
    (x : Fin n → ℤ) (hx : ∀ k, x k = 1 ∨ x k = -1) :
    conjSum n x a = 2 * (binPolyC n x).eval (ζ n ^ a) := by
  rw [binPolyC_eval, Finset.mul_sum]
  have hzero := sum_ζ_pow_eq_zero hn ha0 han
  have hsub : conjSum n x a - 2 * ∑ k : Fin n, (if x k = 1 then (1 : ℂ) else 0) *
      (ζ n ^ a) ^ (k : ℕ) = -∑ k : Fin n, (ζ n ^ a) ^ (k : ℕ) := by
    unfold conjSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hx k with hk | hk
    · rw [hk, if_pos rfl]; push_cast; ring
    · rw [hk, if_neg (by decide)]; push_cast; ring
  rw [hzero, neg_zero, sub_eq_zero] at hsub
  simpa [Finset.mul_sum] using hsub

/-- Exact Newman `{0, 1}` polynomial bridge: `signSum n x = 2 * f(ζ_n)` for an explicit `{0, 1}`
polynomial `f : Polynomial ℂ` of degree `< n`. -/
theorem signSum_eq_two_mul_newman {n : ℕ} (hp : n.Prime) (x : Fin n → ℤ)
    (hx : ∀ k, x k = 1 ∨ x k = -1) :
    ∃ f : Polynomial ℂ, f.natDegree < n ∧ (∀ k : ℕ, f.coeff k = 0 ∨ f.coeff k = 1) ∧
      signSum n x = 2 * f.eval (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  refine ⟨binPolyC n x, binPolyC_natDegree_lt hp.pos x, binPolyC_coeff_zero_or_one n x, ?_⟩
  have h := conjSum_eq_two_mul_binPolyC hp.ne_zero Nat.zero_lt_one hp.one_lt x hx
  simpa [conjSum_one, pow_one, ζ] using h

/-- Exact zero characterization via irreducibility of `Φ_n`: for every prime `n` and `x ∈ {±1}^n`,
`signSum n x = 0` if and only if all signs `x_k` are identical. -/
theorem signSum_eq_zero_iff {n : ℕ} (hp : n.Prime) (x : Fin n → ℤ)
    (hx : ∀ k, x k = 1 ∨ x k = -1) :
    signSum n x = 0 ↔ (∀ k, x k = 1) ∨ (∀ k, x k = -1) := by
  have : Fact n.Prime := ⟨hp⟩
  constructor
  · intro hS0
    have hf0 : (binPolyC n x).eval (ζ n) = 0 := by
      have h := conjSum_eq_two_mul_binPolyC hp.ne_zero Nat.zero_lt_one hp.one_lt x hx
      rw [conjSum_one, pow_one, hS0] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
    set gQ : Polynomial ℚ := (binPolyZ n x).map (Int.castRingHom ℚ)
    have haeval : Polynomial.aeval (ζ n) gQ = 0 := by
      have hmap : gQ.map (algebraMap ℚ ℂ) = binPolyC n x := by
        unfold gQ binPolyC
        rw [Polynomial.map_map]
        congr 1
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, hf0]
    have hmin : minpoly ℚ (ζ n) = Polynomial.cyclotomic n ℚ :=
      (Polynomial.cyclotomic_eq_minpoly_rat (ζ_isPrimitiveRoot hp.ne_zero) hp.pos).symm
    have hdvd : Polynomial.cyclotomic n ℚ ∣ gQ := by
      rw [← hmin]
      exact minpoly.dvd ℚ (ζ n) haeval
    obtain ⟨q, hq⟩ := hdvd
    have hcyc_deg : (Polynomial.cyclotomic n ℚ).natDegree = n - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    have hcyc_ne : Polynomial.cyclotomic n ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero n ℚ
    have hgQ_deg : gQ.natDegree ≤ n - 1 := by
      have hlt : gQ.natDegree < n :=
        lt_of_le_of_lt Polynomial.natDegree_map_le (binPolyZ_natDegree_lt hp.pos x)
      omega
    by_cases hq0 : q = 0
    · right
      intro k
      have hg0 : gQ = 0 := by rw [hq, hq0, mul_zero]
      have hc0 : gQ.coeff (k : ℕ) = 0 := by rw [hg0, Polynomial.coeff_zero]
      unfold gQ at hc0
      rw [Polynomial.coeff_map, binPolyZ_coeff, dif_pos k.isLt] at hc0
      rcases hx k with hk | hk
      · simp [hk] at hc0
      · exact hk
    · have hq_deg : q.natDegree = 0 := by
        have hadd := Polynomial.natDegree_mul hcyc_ne hq0
        rw [← hq, hcyc_deg] at hadd
        omega
      have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      have hcyc_sum : Polynomial.cyclotomic n ℚ = ∑ i ∈ Finset.range n, Polynomial.X ^ i :=
        Polynomial.cyclotomic_prime ℚ n
      have hcoeff_all : ∀ k : Fin n, gQ.coeff (k : ℕ) = q.coeff 0 := by
        intro k
        rw [hq, hq_C, hcyc_sum, mul_comm, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single (k : ℕ)]
        · simp
        · intro i _ hik; rw [if_neg (Ne.symm hik)]
        · intro hnot; exact absurd (Finset.mem_range.mpr k.isLt) hnot
      have h0 := hcoeff_all ⟨0, hp.pos⟩
      rcases hx ⟨0, hp.pos⟩ with h0_1 | h0_m1
      · left
        intro k
        have hk_eq : gQ.coeff (k : ℕ) = gQ.coeff 0 := by rw [hcoeff_all k, ← h0]
        unfold gQ at hk_eq
        rw [Polynomial.coeff_map, Polynomial.coeff_map, binPolyZ_coeff, binPolyZ_coeff,
          dif_pos k.isLt, dif_pos hp.pos, if_pos h0_1] at hk_eq
        rcases hx k with hk | hk
        · exact hk
        · simp [hk] at hk_eq
      · right
        intro k
        have hk_eq : gQ.coeff (k : ℕ) = gQ.coeff 0 := by rw [hcoeff_all k, ← h0]
        unfold gQ at hk_eq
        have h0_ne1 : x ⟨0, hp.pos⟩ ≠ 1 := by rw [h0_m1]; decide
        rw [Polynomial.coeff_map, Polynomial.coeff_map, binPolyZ_coeff, binPolyZ_coeff,
          dif_pos k.isLt, dif_pos hp.pos, if_neg h0_ne1] at hk_eq
        rcases hx k with hk | hk
        · rw [if_pos hk] at hk_eq
          norm_num at hk_eq
        · exact hk
  · intro hall
    have h0 := sum_ζ_pow_eq_zero hp.ne_zero Nat.zero_lt_one hp.one_lt
    unfold signSum
    rcases hall with h1 | hm1
    · have : ∑ k : Fin n, (x k : ℂ) * ζ n ^ (k : ℕ) = ∑ k : Fin n, (ζ n ^ 1) ^ (k : ℕ) := by
        refine Finset.sum_congr rfl fun k _ => by rw [h1 k]; simp
      simpa [ζ] using this.trans h0
    · have : ∑ k : Fin n, (x k : ℂ) * ζ n ^ (k : ℕ) = -∑ k : Fin n, (ζ n ^ 1) ^ (k : ℕ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [hm1 k]; simp
      simpa [ζ] using this.trans (by rw [h0, neg_zero])

private lemma binPolyC_eval_conj_ne_zero {n a : ℕ} (hp : n.Prime) (ha0 : 1 ≤ a) (han : a < n)
    (x : Fin n → ℤ) (hx : ∀ k, x k = 1 ∨ x k = -1) (hne : signSum n x ≠ 0) :
    (binPolyC n x).eval (ζ n ^ a) ≠ 0 := by
  intro hzero
  set gQ : Polynomial ℚ := (binPolyZ n x).map (Int.castRingHom ℚ)
  have hmap : gQ.map (algebraMap ℚ ℂ) = binPolyC n x := by
    unfold gQ binPolyC
    rw [Polynomial.map_map]
    congr 1
  have haeval_a : Polynomial.aeval (ζ n ^ a) gQ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, hzero]
  have hcop : a.Coprime n := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) han)
  have hprim_a : IsPrimitiveRoot (ζ n ^ a) n :=
    (ζ_isPrimitiveRoot hp.ne_zero).pow_of_coprime a hcop
  have hmin_a : minpoly ℚ (ζ n ^ a) = Polynomial.cyclotomic n ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hprim_a hp.pos).symm
  have hmin_1 : minpoly ℚ (ζ n) = Polynomial.cyclotomic n ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat (ζ_isPrimitiveRoot hp.ne_zero) hp.pos).symm
  have hdvd : Polynomial.cyclotomic n ℚ ∣ gQ := by
    rw [← hmin_a]
    exact minpoly.dvd ℚ (ζ n ^ a) haeval_a
  obtain ⟨q, hq⟩ := hdvd
  have haeval_1 : Polynomial.aeval (ζ n) gQ = 0 := by
    rw [hq, map_mul, ← hmin_1, minpoly.aeval, zero_mul]
  have hf1 : (binPolyC n x).eval (ζ n) = 0 := by
    rw [← hmap, Polynomial.eval_map, ← Polynomial.aeval_def, haeval_1]
  have hS := conjSum_eq_two_mul_binPolyC hp.ne_zero Nat.zero_lt_one hp.one_lt x hx
  rw [conjSum_one, pow_one, hf1, mul_zero] at hS
  exact hne hS

/-! ### Part 3: Exact Galois-Conjugate Parseval Identity -/

private lemma ζ_pow_mul_conj_eq {n a k j : ℕ} (hn : n ≠ 0) (hj : j < n) :
    (ζ n ^ a) ^ k * starRingEnd ℂ ((ζ n ^ a) ^ j) = (ζ n ^ (n + k - j)) ^ a := by
  have hne : ζ n ≠ 0 := (ζ_isPrimitiveRoot hn).ne_zero hn
  have hnorm_aj : ‖(ζ n ^ a) ^ j‖ = 1 := by
    rw [norm_pow, norm_pow, ζ_norm hn, one_pow, one_pow]
  have hmul_conj : (ζ n ^ a) ^ j * starRingEnd ℂ ((ζ n ^ a) ^ j) = 1 := by
    rw [Complex.mul_conj', hnorm_aj]
    norm_num
  have hpow_ne : (ζ n ^ a) ^ j ≠ 0 := pow_ne_zero j (pow_ne_zero a hne)
  apply mul_right_cancel₀ hpow_ne
  calc (ζ n ^ a) ^ k * starRingEnd ℂ ((ζ n ^ a) ^ j) * (ζ n ^ a) ^ j
      = (ζ n ^ a) ^ k * ((ζ n ^ a) ^ j * starRingEnd ℂ ((ζ n ^ a) ^ j)) := by ring
    _ = (ζ n ^ a) ^ k := by rw [hmul_conj, mul_one]
    _ = ζ n ^ (a * k) := by rw [← pow_mul]
    _ = (ζ n ^ n) ^ a * ζ n ^ (a * k) := by
        rw [(ζ_isPrimitiveRoot hn).pow_eq_one, one_pow, one_mul]
    _ = ζ n ^ (a * n + a * k) := by rw [← pow_mul, mul_comm n a, ← pow_add]
    _ = ζ n ^ ((n + k - j) * a + a * j) := by
        congr 1
        have : a * n + a * k = (n + k - j) * a + a * j := by
          zify [show j ≤ n + k by omega]
          ring
        exact this
    _ = (ζ n ^ (n + k - j)) ^ a * (ζ n ^ a) ^ j := by
        rw [pow_add, pow_mul, pow_mul]

/-- Exact Galois-conjugate Parseval identity: for every prime `n` and `x ∈ {±1}^n`,
`∑_{a = 1}^{n - 1} ‖S(ζ_n^a)‖ ^ 2 = n ^ 2 - (∑ x_k) ^ 2`. -/
theorem galois_parseval {n : ℕ} (hp : n.Prime) (x : Fin n → ℤ)
    (hx : ∀ k, x k = 1 ∨ x k = -1) :
    ∑ a ∈ Finset.Ico 1 n,
      ‖∑ k : Fin n, (x k : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / n) ^ a) ^ (k : ℕ)‖ ^ 2 =
      (n : ℝ) ^ 2 - (∑ k : Fin n, (x k : ℝ)) ^ 2 := by
  have htotC : ∑ a ∈ Finset.range n, (conjSum n x a) * starRingEnd ℂ (conjSum n x a) =
      ((n : ℂ) ^ 2) := by
    have hexpand : ∀ a : ℕ,
        conjSum n x a * starRingEnd ℂ (conjSum n x a) =
          ∑ k : Fin n, ∑ j : Fin n,
            (x k : ℂ) * (x j : ℂ) * (ζ n ^ (n + (k : ℕ) - (j : ℕ))) ^ a := by
      intro a
      unfold conjSum
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_intCast]
      calc (x k : ℂ) * (ζ n ^ a) ^ (k : ℕ) * ((x j : ℂ) * starRingEnd ℂ ((ζ n ^ a) ^ (j : ℕ)))
          = (x k : ℂ) * (x j : ℂ) *
              ((ζ n ^ a) ^ (k : ℕ) * starRingEnd ℂ ((ζ n ^ a) ^ (j : ℕ))) := by ring
        _ = (x k : ℂ) * (x j : ℂ) * (ζ n ^ (n + (k : ℕ) - (j : ℕ))) ^ a := by
            rw [ζ_pow_mul_conj_eq hp.ne_zero j.isLt]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin n,
        ∑ a ∈ Finset.range n, ∑ j : Fin n,
          (x k : ℂ) * (x j : ℂ) * (ζ n ^ (n + (k : ℕ) - (j : ℕ))) ^ a = (n : ℂ) := by
      intro k
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · have hsq : (x k : ℂ) * (x k : ℂ) = 1 := by
          rcases hx k with hk | hk <;> rw [hk] <;> norm_num
        have hsub : n + (k : ℕ) - (k : ℕ) = n := by omega
        simp_rw [hsq, one_mul, hsub, (ζ_isPrimitiveRoot hp.ne_zero).pow_eq_one, one_pow]
        simp
      · intro j _ hjk
        rw [← Finset.mul_sum]
        have hsum0 : ∑ a ∈ Finset.range n, (ζ n ^ (n + (k : ℕ) - (j : ℕ))) ^ a = 0 := by
          have hpow : (ζ n ^ (n + (k : ℕ) - (j : ℕ))) ^ n = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, (ζ_isPrimitiveRoot hp.ne_zero).pow_eq_one, one_pow]
          have hne1 : ζ n ^ (n + (k : ℕ) - (j : ℕ)) ≠ 1 := by
            intro heq
            have hdvd := (ζ_isPrimitiveRoot hp.ne_zero).dvd_of_pow_eq_one _ heq
            have hne_val : (k : ℕ) ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
            have hlt1 : 0 < n + (k : ℕ) - (j : ℕ) := by omega
            have hlt2 : n + (k : ℕ) - (j : ℕ) < 2 * n := by omega
            obtain ⟨m, hm⟩ := hdvd
            have hm_pos : 0 < m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              rw [hm0, mul_zero] at hm
              omega
            have hm_lt2 : m < 2 := by
              by_contra hge
              have h2le : 2 ≤ m := by omega
              have hmul_ge : n * 2 ≤ n * m := Nat.mul_le_mul_left n h2le
              omega
            have hm1 : m = 1 := by omega
            subst hm1
            omega
          have hmul := geom_sum_mul (ζ n ^ (n + (k : ℕ) - (j : ℕ))) n
          rw [hpow, sub_self] at hmul
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)
        rw [hsum0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    simp_rw [hinner]
    simp [sq]
  have htotR : ∑ a ∈ Finset.range n, ‖conjSum n x a‖ ^ 2 = (n : ℝ) ^ 2 := by
    have hre := congrArg Complex.re htotC
    have hlhs : (∑ a ∈ Finset.range n, conjSum n x a * starRingEnd ℂ (conjSum n x a)).re =
        ∑ a ∈ Finset.range n, ‖conjSum n x a‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.mul_conj']
      norm_cast
    have hrhs : ((n : ℂ) ^ 2).re = (n : ℝ) ^ 2 := by norm_cast
    rw [hlhs, hrhs] at hre
    exact hre
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos
    omega
  rw [hrange, Finset.sum_insert (by simp)] at htotR
  have h0 : ‖conjSum n x 0‖ ^ 2 = (∑ k : Fin n, (x k : ℝ)) ^ 2 := by
    have hc0 : conjSum n x 0 = ((∑ k : Fin n, (x k : ℝ) : ℝ) : ℂ) := by
      unfold conjSum
      simp only [pow_zero, one_pow, mul_one]
      push_cast
      rfl
    rw [hc0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have heq : ∑ a ∈ Finset.Ico 1 n, ‖conjSum n x a‖ ^ 2 =
      (n : ℝ) ^ 2 - (∑ k : Fin n, (x k : ℝ)) ^ 2 := by
    linarith
  simpa [conjSum, ζ] using heq

/-! ### Part 4: Exact Cyclotomic Resultant Norm & Unconditional AM–GM Sharpening -/

private lemma cyclotomic_complex_eq_prod {n : ℕ} (hp : n.Prime) :
    Polynomial.cyclotomic n ℂ =
      ((Finset.Ico 1 n).val.map (fun a => Polynomial.X - Polynomial.C (ζ n ^ a))).prod := by
  have : Fact n.Prime := ⟨hp⟩
  set P : Polynomial ℂ := ∏ a ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (ζ n ^ a))
  have hP_eq : P =
      ((Finset.Ico 1 n).val.map (fun a => Polynomial.X - Polynomial.C (ζ n ^ a))).prod := rfl
  rw [← hP_eq]
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)
  have hP_deg : P.natDegree = n - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hC_monic : (Polynomial.cyclotomic n ℂ).Monic := Polynomial.cyclotomic.monic n ℂ
  have hC_deg : (Polynomial.cyclotomic n ℂ).natDegree = n - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hdvd : P ∣ Polynomial.cyclotomic n ℂ := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr ?_))
      intro heq
      have hinj := (ζ_isPrimitiveRoot hp.ne_zero).injOn_pow
      exact hab (hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp ha).2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2)) heq)
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hmul := Polynomial.cyclotomic_prime_mul_X_sub_one ℂ n
      have hev := congrArg (Polynomial.eval (ζ n ^ a)) hmul
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow] at hev
      have hpow : (ζ n ^ a) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, (ζ_isPrimitiveRoot hp.ne_zero).pow_eq_one, one_pow]
      rw [hpow, sub_self] at hev
      exact (mul_eq_zero.mp hev).resolve_right (sub_ne_zero.mpr (ζ_pow_ne_one hp.ne_zero ha.1 ha.2))
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hC_monic.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hadd := Polynomial.natDegree_mul hP_monic.ne_zero hQ_ne
    rw [← hQ, hC_deg, hP_deg] at hadd
    omega
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hC_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg]
    have : Q.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hQ_deg] using hQ_lc
    rw [this, map_one]
  rw [hQ, hQ_one, mul_one]

/-- Exact cyclotomic resultant norm lower bound: for every prime `n` and `x ∈ {±1}^n` with
`signSum n x ≠ 0`, `2 ^ (n - 1) ≤ ∏_{a = 1}^{n - 1} ‖S(ζ_n^a)‖`. -/
theorem cyclotomic_norm_ge {n : ℕ} (hp : n.Prime) (x : Fin n → ℤ)
    (hx : ∀ k, x k = 1 ∨ x k = -1) (hne : signSum n x ≠ 0) :
    (2 : ℝ) ^ (n - 1) ≤ ∏ a ∈ Finset.Ico 1 n,
      ‖∑ k : Fin n, (x k : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / n) ^ a) ^ (k : ℕ)‖ := by
  set ΦZ : Polynomial ℤ := Polynomial.cyclotomic n ℤ
  set ΦC : Polynomial ℂ := Polynomial.cyclotomic n ℂ
  set gZ : Polynomial ℤ := binPolyZ n x
  set gC : Polynomial ℂ := binPolyC n x
  have hΦ_map : ΦZ.map (Int.castRingHom ℂ) = ΦC := Polynomial.map_cyclotomic_int n ℂ
  have hΦ_deg : ΦC.natDegree = n - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hgC_deg : gC.natDegree ≤ n := (binPolyC_natDegree_lt hp.pos x).le
  have hroots : ΦC.roots = (Finset.Ico 1 n).val.map (fun a => ζ n ^ a) := by
    have hprod := cyclotomic_complex_eq_prod hp
    have hmap : ((Finset.Ico 1 n).val.map (fun a => ζ n ^ a)).map
        (fun w => Polynomial.X - Polynomial.C w) =
        (Finset.Ico 1 n).val.map (fun a => Polynomial.X - Polynomial.C (ζ n ^ a)) := by
      rw [Multiset.map_map]
      rfl
    rw [← hmap] at hprod
    rw [show ΦC = _ from hprod, Polynomial.roots_multiset_prod_X_sub_C]
  set resZ : ℤ := Polynomial.resultant ΦZ gZ (n - 1) n
  have hres_cast : (resZ : ℂ) = ∏ a ∈ Finset.Ico 1 n, gC.eval (ζ n ^ a) := by
    have h1 := Polynomial.resultant_map_map (f := ΦZ) (g := gZ) (m := n - 1) (n := n)
      (Int.castRingHom ℂ)
    rw [hΦ_map] at h1
    change Polynomial.resultant ΦC gC (n - 1) n = (resZ : ℂ) at h1
    rw [← h1, ← hΦ_deg]
    rw [Polynomial.resultant_eq_prod_eval ΦC gC n hgC_deg (IsAlgClosed.splits ΦC)]
    rw [(Polynomial.cyclotomic.monic n ℂ).leadingCoeff, one_pow, one_mul, hroots, Multiset.map_map]
    rfl
  have hres_ne : resZ ≠ 0 := by
    intro h0
    have hprod0 : ∏ a ∈ Finset.Ico 1 n, gC.eval (ζ n ^ a) = 0 := by
      rw [← hres_cast, h0, Int.cast_zero]
    rw [Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨a, ha, ha0⟩ := hprod0
    simp only [Finset.mem_Ico] at ha
    exact binPolyC_eval_conj_ne_zero hp ha.1 ha.2 x hx hne ha0
  have hprod_ge_one : (1 : ℝ) ≤ ∏ a ∈ Finset.Ico 1 n, ‖gC.eval (ζ n ^ a)‖ := by
    have hnorm_res : ‖(resZ : ℂ)‖ = ∏ a ∈ Finset.Ico 1 n, ‖gC.eval (ζ n ^ a)‖ := by
      rw [hres_cast, norm_prod]
    rw [← hnorm_res, Complex.norm_intCast]
    have habs : (1 : ℤ) ≤ |resZ| := Int.one_le_abs hres_ne
    exact_mod_cast habs
  have hprod_two : ∏ a ∈ Finset.Ico 1 n, ‖conjSum n x a‖ =
      (2 : ℝ) ^ (n - 1) * ∏ a ∈ Finset.Ico 1 n, ‖gC.eval (ζ n ^ a)‖ := by
    have hterm : ∀ a ∈ Finset.Ico 1 n, ‖conjSum n x a‖ = 2 * ‖gC.eval (ζ n ^ a)‖ := by
      intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [conjSum_eq_two_mul_binPolyC hp.ne_zero ha.1 ha.2 x hx, norm_mul]
      change ‖(2 : ℂ)‖ * ‖gC.eval (ζ n ^ a)‖ = 2 * ‖gC.eval (ζ n ^ a)‖
      norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    simp
  have hge : (2 : ℝ) ^ (n - 1) ≤ ∏ a ∈ Finset.Ico 1 n, ‖conjSum n x a‖ := by
    rw [hprod_two]
    calc (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (n - 1) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (n - 1) * ∏ a ∈ Finset.Ico 1 n, ‖gC.eval (ζ n ^ a)‖ :=
        mul_le_mul_of_nonneg_left hprod_ge_one (by positivity)
  simpa [conjSum, ζ] using hge

/-- Unconditional AM–GM sharpening for all odd primes `n ≥ 3`:
`4 ^ (n - 1) ≤ ‖signSum n x‖ ^ 2 * (n ^ 2 / (n - 2)) ^ (n - 2)`,
improving the naive `1 / n ^ (n - 1)` lower bound to `~ (2 / √n) ^ n`. -/
theorem unconditional_amgm_bound {n : ℕ} (hp : n.Prime) (hn3 : 3 ≤ n) (x : Fin n → ℤ)
    (hx : ∀ k, x k = 1 ∨ x k = -1) (hne : signSum n x ≠ 0) :
    (4 : ℝ) ^ (n - 1) ≤ ‖signSum n x‖ ^ 2 * ((n : ℝ) ^ 2 / ((n : ℝ) - 2)) ^ (n - 2) := by
  have hnorm := cyclotomic_norm_ge hp x hx hne
  have hpars := galois_parseval hp x hx
  have hsplit : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hprod_sq : (4 : ℝ) ^ (n - 1) ≤
      ‖signSum n x‖ ^ 2 * ∏ a ∈ Finset.Ico 2 n, ‖conjSum n x a‖ ^ 2 := by
    have h4 : (4 : ℝ) ^ (n - 1) = ((2 : ℝ) ^ (n - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
    rw [← Finset.prod_pow] at hsq
    have hsq' : ((2 : ℝ) ^ (n - 1)) ^ 2 ≤ ∏ a ∈ Finset.Ico 1 n, ‖conjSum n x a‖ ^ 2 := by
      simpa [conjSum, ζ] using hsq
    rw [hsplit, Finset.prod_insert (by simp), conjSum_one] at hsq'
    exact hsq'
  have hsum_le : ∑ a ∈ Finset.Ico 2 n, ‖conjSum n x a‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hsub : ∑ a ∈ Finset.Ico 2 n, ‖conjSum n x a‖ ^ 2 ≤
        ∑ a ∈ Finset.Ico 1 n, ‖conjSum n x a‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro a ha
      simp only [Finset.mem_Ico] at ha ⊢
      omega
    have hpars' : ∑ a ∈ Finset.Ico 1 n, ‖conjSum n x a‖ ^ 2 =
        (n : ℝ) ^ 2 - (∑ k : Fin n, (x k : ℝ)) ^ 2 := by
      simpa [conjSum, ζ] using hpars
    have hsq_nn : 0 ≤ (∑ k : Fin n, (x k : ℝ)) ^ 2 := sq_nonneg _
    linarith
  set m : ℕ := n - 2
  have hm_pos : 0 < m := by omega
  have hm_r : (m : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcard : (Finset.Ico 2 n).card = m := by simp [m]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.Ico 2 n)
    (fun _ => (1 : ℝ) / (m : ℝ)) (fun a => ‖conjSum n x a‖ ^ 2)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hm_r_pos.ne'])
    (fun _ _ => sq_nonneg _)
  have hamgm_pow := pow_le_pow_left₀
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _) hamgm m
  have hlhs_pow : (∏ a ∈ Finset.Ico 2 n, (‖conjSum n x a‖ ^ 2) ^ ((1 : ℝ) / (m : ℝ))) ^ m =
      ∏ a ∈ Finset.Ico 2 n, ‖conjSum n x a‖ ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hm_r_pos.ne',
      Real.rpow_one]
  rw [hlhs_pow] at hamgm_pow
  have hrhs_le : ∑ a ∈ Finset.Ico 2 n, (1 : ℝ) / (m : ℝ) * ‖conjSum n x a‖ ^ 2 ≤
      (n : ℝ) ^ 2 / (m : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_le hm_r_pos.le
  have hprod_le : ∏ a ∈ Finset.Ico 2 n, ‖conjSum n x a‖ ^ 2 ≤ ((n : ℝ) ^ 2 / (m : ℝ)) ^ m :=
    le_trans hamgm_pow (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)) hrhs_le m)
  rw [hm_r] at hprod_le
  exact le_trans hprod_sq (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _))

/-! ### Part 5: 3-Shell Root Factorization, Dyadic Fubini Lemma, & Main Reduction -/

private lemma half_pow_cnt_le (K : ℕ) {u : ℝ} (hlo : 1 / (2 : ℝ) ^ (K + 1) ≤ u) :
    (1 / 2 : ℝ) ^ (1 + ((Finset.Icc 1 K).filter (fun k => u < 1 / (2 : ℝ) ^ k)).card) ≤ u := by
  set S := (Finset.Icc 1 K).filter (fun k => u < 1 / (2 : ℝ) ^ k)
  have hS_le : S.card ≤ K := by
    calc S.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
      _ = K := by simp
  by_cases hfull : S.card = K
  · rw [hfull, add_comm, one_div_pow]
    exact hlo
  · have hlt : S.card < K := lt_of_le_of_ne hS_le hfull
    set c := S.card
    have hc_mem : c + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc_not : c + 1 ∉ S := by
      intro hmem
      have hu_lt : u < 1 / (2 : ℝ) ^ (c + 1) := (Finset.mem_filter.mp hmem).2
      have hsub : Finset.Icc 1 (c + 1) ⊆ S := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, ?_⟩
        have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (c + 1) :=
          pow_le_pow_right₀ (by norm_num) hj.2
        have hdiv_le : 1 / (2 : ℝ) ^ (c + 1) ≤ 1 / (2 : ℝ) ^ j :=
          one_div_le_one_div_of_le (by positivity) hpow_le
        linarith
      have hcard_le : (Finset.Icc 1 (c + 1)).card ≤ S.card := Finset.card_le_card hsub
      simp only [Nat.card_Icc] at hcard_le
      omega
    have hge : 1 / (2 : ℝ) ^ (c + 1) ≤ u := by
      by_contra hlt_u
      push Not at hlt_u
      exact hc_not (Finset.mem_filter.mpr ⟨hc_mem, hlt_u⟩)
    rw [show 1 + c = c + 1 by omega, one_div_pow]
    exact hge

private lemma geom_half_sum_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
  have heq : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (2 : ℝ) ^ k = 1 - 1 / (2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      field_simp [h2m]
      ring
  rw [heq]
  have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ K := by positivity
  linarith

private lemma dyadic_log_bound {n : ℕ} (hn : 3 ≤ n) :
    (((Nat.log 2 n : ℕ) : ℝ) + 1) * Real.sqrt ((n : ℝ) * Real.log n) ≤ 7 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog_le_n : Real.log n ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) := by
    calc Real.sqrt ((n : ℝ) * Real.log n)
        ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le_n hn_pos.le)
      _ = (n : ℝ) := Real.sqrt_mul_self hn_pos.le
  have hcube : (Real.log n) ^ 3 ≤ 6 * (n : ℝ) := by
    have h4 := Real.sum_le_exp_of_nonneg hlog_nn 4
    rw [Real.exp_log hn_pos] at h4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
    have h0 : 0 ≤ (Real.log n) ^ 0 / (1 : ℝ) := by positivity
    have h1 : 0 ≤ (Real.log n) ^ 1 / (1 : ℝ) := by positivity
    have h2 : 0 ≤ (Real.log n) ^ 2 / (2 : ℝ) := by positivity
    norm_num at h4
    linarith
  have hlog_sqrt : Real.log n * Real.sqrt ((n : ℝ) * Real.log n) ≤ 3 * (n : ℝ) := by
    have hlhs_nn : 0 ≤ Real.log n * Real.sqrt ((n : ℝ) * Real.log n) :=
      mul_nonneg hlog_nn (Real.sqrt_nonneg _)
    have hsq : (Real.log n * Real.sqrt ((n : ℝ) * Real.log n)) ^ 2 ≤ (3 * (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nn)]
      have h6 : (Real.log n) ^ 2 * ((n : ℝ) * Real.log n) = (n : ℝ) * (Real.log n) ^ 3 := by ring
      rw [h6]
      nlinarith
    nlinarith
  have hK_le : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have hpow_nat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow_nat
    have hlog_pow : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log n :=
      Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog_pow
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hK_nn : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by positivity
    nlinarith
  have hmul_K : ((Nat.log 2 n : ℕ) : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) ≤
      2 * Real.log n * Real.sqrt ((n : ℝ) * Real.log n) :=
    mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg _)
  nlinarith

private lemma multiset_filter_sum_card {α β : Type*} (M : Multiset α) (I : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    (M.map (fun a => (I.filter (fun b => P a b)).card)).sum =
      ∑ b ∈ I, (M.filter (fun a => P a b)).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons, Multiset.card_add]
    have hsplit : ∀ b ∈ I,
        (if P a b then ({a} : Multiset α) else 0).card + (s.filter (fun x => P x b)).card =
        (if P a b then 1 else 0) + (s.filter (fun x => P x b)).card := by
      intro b _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_boole]
    simp

private lemma multiset_prod_half_pow {α : Type*} (M : Multiset α) (f : α → ℕ) :
    (M.map (fun a => (1 / 2 : ℝ) ^ (f a))).prod = (1 / 2 : ℝ) ^ ((M.map f).sum) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]

private lemma multiset_prod_le_prod {α : Type*} (M : Multiset α) (f g : α → ℝ)
    (hf : ∀ a ∈ M, 0 ≤ f a) (hfg : ∀ a ∈ M, f a ≤ g a) :
    (M.map f).prod ≤ (M.map g).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Multiset.mem_cons_self a s)
    have hga : f a ≤ g a := hfg a (Multiset.mem_cons_self a s)
    have hfs : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun x hx => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
      exact hf w (Multiset.mem_cons_of_mem hw)
    exact mul_le_mul hga
      (ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
        (fun w hw => hfg w (Multiset.mem_cons_of_mem hw)))
      hfs (le_trans hfa hga)

private lemma multiset_filter_card_le {α : Type*} (M : Multiset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (himp : ∀ a ∈ M, P a → Q a) :
    (M.filter P).card ≤ (M.filter Q).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs := ih (fun x hx => himp x (Multiset.mem_cons_of_mem hx))
    have ha := himp a (Multiset.mem_cons_self a s)
    simp only [Multiset.filter_cons, Multiset.card_add]
    by_cases hP : P a
    · rw [if_pos hP, if_pos (ha hP)]
      simp only [Multiset.card_singleton]
      omega
    · rw [if_neg hP]
      by_cases hQ : Q a
      · rw [if_pos hQ]
        simp only [Multiset.card_zero, zero_add, Multiset.card_singleton]
        omega
      · rw [if_neg hQ]; simpa using hs

private lemma norm_multiset_prod_complex (M : Multiset ℂ) :
    ‖M.prod‖ = (M.map norm).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma exp_neg_log_two_le_half_pow {E : ℕ} {B : ℝ} (hEB : (E : ℝ) ≤ B) :
    Real.exp (-(Real.log 2 * B)) ≤ (1 / 2 : ℝ) ^ E := by
  have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hhalf : (1 / 2 : ℝ) ^ E = Real.exp (-(Real.log 2 * (E : ℝ))) := by
    have h1 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h1, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hhalf]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma mid_shell_prod_ge {n : ℕ} (hn3 : 3 ≤ n)
    {f : Polynomial ℂ} {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (h1 : ∀ r : ℝ, 1 / (n : ℝ) ≤ r → r ≤ 1 / 2 →
      ((f.roots.filter (fun w => ‖ζ n - w‖ < r)).card : ℝ) ≤
        C₁ * ((n : ℝ) * r + Real.sqrt ((n : ℝ) * Real.log n))) :
    Real.exp (-((17 / 2) * Real.log 2 * C₁ * (n : ℝ))) ≤
      ((f.roots.filter (fun w => 1 / (n : ℝ) ≤ ‖ζ n - w‖ ∧ ‖ζ n - w‖ < 1 / 2)).map
        (fun w => ‖ζ n - w‖)).prod := by
  set M := f.roots.filter (fun w => 1 / (n : ℝ) ≤ ‖ζ n - w‖ ∧ ‖ζ n - w‖ < 1 / 2)
  set K : ℕ := Nat.log 2 n
  have hpow_le_n : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_pow : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1_lt : 1 / (2 : ℝ) ^ (K + 1) ≤ 1 / (n : ℝ) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast hn_lt_pow.le
  set cnt : ℂ → ℕ :=
    fun w => 1 + ((Finset.Icc 1 K).filter (fun k => ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k)).card
  have hprod_le : (M.map (fun w => (1 / 2 : ℝ) ^ (cnt w))).prod ≤
      (M.map (fun w => ‖ζ n - w‖)).prod :=
    multiset_prod_le_prod M _ _ (fun _ _ => by positivity) fun w hw =>
      half_pow_cnt_le K (le_trans h1_lt (Multiset.mem_filter.mp hw).2.1)
  rw [multiset_prod_half_pow] at hprod_le
  have hexp_eq : (M.map cnt).sum =
      M.card + ∑ k ∈ Finset.Icc 1 K,
        (M.filter (fun w => ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k)).card := by
    have hsum1 : (M.map cnt).sum = M.card +
        (M.map (fun w =>
          ((Finset.Icc 1 K).filter (fun k => ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k)).card)).sum := by
      clear hprod_le
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, cnt, ih]
        omega
    rw [hsum1, multiset_filter_sum_card]
  have hM_le_half : M.card ≤ (f.roots.filter (fun w => ‖ζ n - w‖ < 1 / 2)).card :=
    multiset_filter_card_le f.roots _ _ (fun _ _ hw => hw.2)
  have hMk_le : ∀ k ∈ Finset.Icc 1 K,
      (M.filter (fun w => ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k)).card ≤
        (f.roots.filter (fun w => ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k)).card := by
    intro k _
    have hff : M.filter (fun w => ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k) =
        f.roots.filter (fun w =>
          ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k ∧ (1 / (n : ℝ) ≤ ‖ζ n - w‖ ∧ ‖ζ n - w‖ < 1 / 2)) := by
      rw [Multiset.filter_filter]
    rw [hff]
    exact multiset_filter_card_le f.roots _ _ (fun _ _ hw => hw.1)
  have h1n_le_half : 1 / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  have hbound_half : (M.card : ℝ) ≤
      C₁ * ((n : ℝ) * (1 / 2) + Real.sqrt ((n : ℝ) * Real.log n)) :=
    le_trans (by exact_mod_cast hM_le_half) (h1 (1 / 2) h1n_le_half le_rfl)
  have hbound_k : ∀ k ∈ Finset.Icc 1 K,
      ((M.filter (fun w => ‖ζ n - w‖ < 1 / (2 : ℝ) ^ k)).card : ℝ) ≤
        C₁ * ((n : ℝ) * (1 / (2 : ℝ) ^ k) + Real.sqrt ((n : ℝ) * Real.log n)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hlo_r : 1 / (n : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hle_nat : 2 ^ k ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hk.2) hpow_le_n
      exact_mod_cast hle_nat
    have hhi_r : 1 / (2 : ℝ) ^ k ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have hge_nat : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
      exact_mod_cast hge_nat
    exact le_trans (by exact_mod_cast hMk_le k (Finset.mem_Icc.mpr hk))
      (h1 (1 / (2 : ℝ) ^ k) hlo_r hhi_r)
  have hexp_le : ((M.map cnt).sum : ℝ) ≤ (17 / 2) * C₁ * (n : ℝ) := by
    rw [hexp_eq, Nat.cast_add, Nat.cast_sum]
    have hsum_bd := Finset.sum_le_sum hbound_k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul] at hsum_bd
    have hgeom := geom_half_sum_le K
    have hlog := dyadic_log_bound hn3
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have h1_geom : (n : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (2 : ℝ) ^ k ≤ (n : ℝ) := by
      calc (n : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (2 : ℝ) ^ k
          ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hgeom hn_nn
        _ = (n : ℝ) := mul_one _
    have htot_in :
        (n : ℝ) * (1 / 2) + Real.sqrt ((n : ℝ) * Real.log n) +
          ((n : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (2 : ℝ) ^ k +
            (K : ℝ) * Real.sqrt ((n : ℝ) * Real.log n)) ≤
        (17 / 2) * (n : ℝ) := by
      have hcomb : Real.sqrt ((n : ℝ) * Real.log n) + (K : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) =
          (((K : ℕ) : ℝ) + 1) * Real.sqrt ((n : ℝ) * Real.log n) := by ring
      linarith
    have hmul_C1 := mul_le_mul_of_nonneg_left htot_in hC₁_pos.le
    linarith
  have hexp_half := exp_neg_log_two_le_half_pow hexp_le
  have harg : -(Real.log 2 * ((17 / 2) * C₁ * (n : ℝ))) =
      -((17 / 2) * Real.log 2 * C₁ * (n : ℝ)) := by ring
  rw [harg] at hexp_half
  exact le_trans hexp_half hprod_le

private lemma far_shell_prod_ge {n : ℕ} {f : Polynomial ℂ} (hfdeg : f.natDegree < n) :
    Real.exp (-(Real.log 2 * (n : ℝ))) ≤
      ((f.roots.filter (fun w => 1 / 2 ≤ ‖ζ n - w‖)).map (fun w => ‖ζ n - w‖)).prod := by
  set M := f.roots.filter (fun w => 1 / 2 ≤ ‖ζ n - w‖)
  have hpt_prod : (1 / 2 : ℝ) ^ M.card ≤ (M.map (fun w => ‖ζ n - w‖)).prod := by
    have hle := multiset_prod_le_prod M (fun _ => (1 / 2 : ℝ)) (fun w => ‖ζ n - w‖)
      (fun _ _ => by positivity) (fun w hw => (Multiset.mem_filter.mp hw).2)
    simpa [Multiset.map_const', Multiset.prod_replicate] using hle
  have hcard_le : M.card ≤ n := by
    calc M.card ≤ f.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ n := hfdeg.le
  exact le_trans (exp_neg_log_two_le_half_pow (by exact_mod_cast hcard_le)) hpt_prod

private lemma three_shell_factorization {n : ℕ} (hn3 : 3 ≤ n) (f : Polynomial ℂ) :
    (f.roots.map (fun w => ‖ζ n - w‖)).prod =
      ((f.roots.filter (fun w => 1 / 2 ≤ ‖ζ n - w‖)).map (fun w => ‖ζ n - w‖)).prod *
      ((f.roots.filter (fun w => 1 / (n : ℝ) ≤ ‖ζ n - w‖ ∧ ‖ζ n - w‖ < 1 / 2)).map
        (fun w => ‖ζ n - w‖)).prod *
      ((f.roots.filter (fun w => ‖ζ n - w‖ < 1 / (n : ℝ))).map (fun w => ‖ζ n - w‖)).prod := by
  have h1n_lt_half : 1 / (n : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (show 2 < n by omega))
  have hsplit1 : f.roots =
      f.roots.filter (fun w => 1 / 2 ≤ ‖ζ n - w‖) +
      f.roots.filter (fun w => ‖ζ n - w‖ < 1 / 2) := by
    have h := (Multiset.filter_add_not (fun w : ℂ => 1 / 2 ≤ ‖ζ n - w‖) f.roots).symm
    have heq : f.roots.filter (fun w => ¬ (1 / 2 ≤ ‖ζ n - w‖)) =
        f.roots.filter (fun w => ‖ζ n - w‖ < 1 / 2) := by
      refine Multiset.filter_congr fun w _ => ?_
      exact not_le
    rw [← heq]
    exact h
  have hsplit2 : f.roots.filter (fun w => ‖ζ n - w‖ < 1 / 2) =
      f.roots.filter (fun w => 1 / (n : ℝ) ≤ ‖ζ n - w‖ ∧ ‖ζ n - w‖ < 1 / 2) +
      f.roots.filter (fun w => ‖ζ n - w‖ < 1 / (n : ℝ)) := by
    have h := (Multiset.filter_add_not (fun w : ℂ => 1 / (n : ℝ) ≤ ‖ζ n - w‖)
      (f.roots.filter (fun w => ‖ζ n - w‖ < 1 / 2))).symm
    rw [Multiset.filter_filter, Multiset.filter_filter] at h
    have heq2 : f.roots.filter (fun w => ¬ (1 / (n : ℝ) ≤ ‖ζ n - w‖) ∧ ‖ζ n - w‖ < 1 / 2) =
        f.roots.filter (fun w => ‖ζ n - w‖ < 1 / (n : ℝ)) := by
      refine Multiset.filter_congr fun w _ => ?_
      constructor
      · intro hw; exact not_le.mp hw.1
      · intro hw; exact ⟨not_le.mpr hw, lt_trans hw h1n_lt_half⟩
    rw [← heq2]
    exact h
  conv_lhs => rw [hsplit1, hsplit2, Multiset.map_add, Multiset.map_add,
    Multiset.prod_add, Multiset.prod_add]
  ring

/-- Main reduction of `OMA.S_mo_315925.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → (
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n.Prime → ∀ x : Fin n → ℤ, (∀ k, x k = 1 ∨ x k = -1) →
    signSum n x ≠ 0 → Real.exp (-(C * n)) ≤ ‖signSum n x‖) := by
  rintro ⟨C₁, hC₁_pos, h1⟩ ⟨C₂, hC₂_pos, h2⟩
  set C : ℝ := Real.log 2 + (17 / 2) * Real.log 2 * C₁ + C₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro n hp x hx hne
  by_cases hn2 : n = 2
  · subst hn2
    rw [norm_signSum_two x hx hne]
    have hle1 : Real.exp (-(C * (2 : ℕ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      push_cast
      linarith
    linarith
  have hn3 : 3 ≤ n := by
    have := hp.two_le
    omega
  set f : Polynomial ℂ := binPolyC n x
  have hf_eq : signSum n x = 2 * f.eval (ζ n) := by
    have h := conjSum_eq_two_mul_binPolyC hp.ne_zero Nat.zero_lt_one hp.one_lt x hx
    simpa [conjSum_one, pow_one] using h
  have hf_eval_ne : f.eval (ζ n) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf_eq
    exact hne hf_eq
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hf_eval_ne
    exact hf_eval_ne rfl
  have hfdeg : f.natDegree < n := binPolyC_natDegree_lt hp.pos x
  have hf01 : ∀ k : ℕ, f.coeff k = 0 ∨ f.coeff k = 1 := binPolyC_coeff_zero_or_one n x
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic]
    rcases hf01 f.natDegree with h0 | h1'
    · exact absurd h0 (Polynomial.leadingCoeff_ne_zero.mpr hf0)
    · exact h1'
  have hnorm_eval : ‖f.eval (ζ n)‖ = (f.roots.map (fun w => ‖ζ n - w‖)).prod := by
    rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf_monic (ζ n),
      norm_multiset_prod_complex, Multiset.map_map]
    rfl
  have hfar := far_shell_prod_ge (n := n) hfdeg
  have hmid := mid_shell_prod_ge hn3 hC₁_pos (h1 n hp hn3 f hf0 hfdeg hf01)
  have hmicro := h2 n hp hn3 f hf0 hfdeg hf01 hf_eval_ne
  change Real.exp (-(C₂ * n)) ≤
    ((f.roots.filter (fun w => ‖ζ n - w‖ < 1 / (n : ℝ))).map (fun w => ‖ζ n - w‖)).prod at hmicro
  have hprod_ge : Real.exp (-(C * (n : ℝ))) ≤ ‖f.eval (ζ n)‖ := by
    rw [hnorm_eval, three_shell_factorization hn3 f]
    have h12 := mul_le_mul hfar hmid (Real.exp_pos _).le
      (Multiset.prod_nonneg fun u hu => by
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hu; exact norm_nonneg _)
    have h123 := mul_le_mul h12 hmicro (Real.exp_pos _).le
      (mul_nonneg
        (Multiset.prod_nonneg fun u hu => by
          obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hu; exact norm_nonneg _)
        (Multiset.prod_nonneg fun u hu => by
          obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hu; exact norm_nonneg _))
    have hexp_mul :
        Real.exp (-(Real.log 2 * (n : ℝ))) *
          Real.exp (-((17 / 2) * Real.log 2 * C₁ * (n : ℝ))) *
          Real.exp (-(C₂ * (n : ℝ))) = Real.exp (-(C * (n : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [C]
      ring
    rw [← hexp_mul]
    exact h123
  have hnorm_S : ‖signSum n x‖ = 2 * ‖f.eval (ζ n)‖ := by
    rw [hf_eq, norm_mul]
    norm_num
  rw [hnorm_S]
  have hnn : 0 ≤ ‖f.eval (ζ n)‖ := norm_nonneg _
  linarith

end

end OMA.R_mo_315925_R1
