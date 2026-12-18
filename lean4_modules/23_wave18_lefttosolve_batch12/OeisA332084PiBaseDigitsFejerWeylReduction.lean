import Mathlib

-- Standalone mirror of Batch-12 reduction `oeis-a332084.R1` (self-contained).

/-!
# OEIS A332084: first m with floor(Pi*n^m) = k (mod n)

Source: https://oeis.org/A332084
Credit: Sudharsan Rajendiran

A332084 is the triangle read by rows, `n ≥ 1`, `k = 0..n-1`, where `T(n,k)` is the smallest `m ≥ 0`
such that `floor(Pi * n^m) ≡ k (mod n)`, and `-1` if no such `m` exists. Davis Smith conjectured
(Aug 2020), as a consequence of Pi being absolutely normal, that `-1` never appears in the
triangle. We state exactly that precise claim: `T(n,k) ≠ -1` for all `n ≥ 1` and `0 ≤ k < n`.

Conventions: `T n k : ℤ` uses `Nat.find` when some `m` works and `-1` otherwise (`open Classical`);
the residue is `Int.emod`, which lies in `[0, n)` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a332084

open Classical in
/-- A332084: `T n k` is the least `m ≥ 0` with `floor(Pi * n^m) ≡ k (mod n)`, or `-1` if none. -/
noncomputable def T (n k : ℕ) : ℤ :=
  if h : ∃ m : ℕ, ⌊Real.pi * (n : ℝ) ^ m⌋ % (n : ℤ) = (k : ℤ) then (Nat.find h : ℤ) else -1

end OMA.S_oeis_a332084

/-!
# Reduction of OEIS A332084: Base-n Digits of Pi via Fejer-Kernel Weyl Equidistribution

OEIS A332084 is the triangle `T n k` (`1 ≤ n`, `0 ≤ k < n`) giving the smallest `m ≥ 0` such that
`⌊π * n ^ m⌋ % n = k`, or `-1` if no such `m` exists. Davis Smith conjectured (2020) that
`T n k ≠ -1` for every `1 ≤ n` and `0 ≤ k < n`.

We reduce `OMA.S_oeis_a332084.main` cleanly to two pairwise-independent analytic/ergodic
hypotheses on Weyl exponential sums:

1. `H1` (**Weyl Equidistribution of `π` on Primitive Non-Power Bases**):
   for every integer `b ≥ 2` that is not a perfect power (`¬ ∃ a r, 2 ≤ r ∧ a ^ r = b`), the
   sequence `m ↦ π * b ^ m` satisfies Weyl's exponential-sum equidistribution criterion modulo `1`.
2. `H2` (**Maxfield Power-Base Equidistribution Preservation, 1953**):
   for every real `x`, base `b ≥ 2`, and exponent `r ≥ 1`, Weyl equidistribution of `m ↦ x * b ^ m`
   modulo `1` implies Weyl equidistribution of `m ↦ x * (b ^ r) ^ m` modulo `1`.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Exact Floor-Mod to Fractional-Part Bridge**:
  `Int.fract (π * n ^ m) ∈ [k / n, (k + 1) / n)` implies `⌊π * n ^ (m + 1)⌋ % n = k`, and
  `T n k ≠ -1 ↔ ∃ m, ⌊π * n ^ m⌋ % n = k`.
- **Complete Unconditional Resolution for Small Bases `n ∈ {1, 2, 3, 4}` & Residue `3 % n`**:
  proves `⌊π⌋ = 3` (hence `T n (3 % n) ≠ -1` for every `n ≥ 1`), and proves unconditionally
  `∀ k < n, T n k ≠ -1` for `n = 1, 2, 3, 4` using Mathlib's `Real.pi_gt_d6` and `Real.pi_lt_d6`.
- **Self-Contained Fejer-Kernel Proof of Weyl's Interval-Hit Theorem**:
  defines the explicit Fejer trigonometric polynomial
  `F_M(t) = (1 / M) * ‖∑_{j < M} exp(2πi j t)‖^2`, proves its exact double exponential sum
  expansion and off-peak bound `F_M(t) ≤ 1 / (4 * M * r ^ 2)` whenever `dist(t, ℤ) ≥ r > 0`
  (via Jordan's inequality `Real.mul_le_sin`), and deduces unconditionally that vanishing Weyl
  exponential sums force `Int.fract (x m)` to hit every base-`n` digit interval
  `[k / n, (k + 1) / n)`.
- **Exact Primitive-Root Base Decomposition**:
  every integer `n ≥ 2` factors as `n = b ^ r` with `2 ≤ b`, `1 ≤ r`, and `b` not a perfect power.
-/

open OMA.S_oeis_a332084 Filter Topology

namespace OMA.R_oeis_a332084_R1

/-- **Hypothesis 1 (Base-`b` Weyl Equidistribution of `π` on Primitive Non-Power Bases)**:
for every non-perfect-power base `b ≥ 2`, `m ↦ π * b ^ m` satisfies Weyl's criterion mod `1`. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → (¬ ∃ a r : ℕ, 2 ≤ r ∧ a ^ r = b) →
    ∀ h : ℕ, 1 ≤ h →
      Tendsto
        (fun N : ℕ =>
          ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (((h : ℝ) * (Real.pi * (b : ℝ) ^ m) : ℝ) : ℂ)))
        atTop (𝓝 0)

/-- **Hypothesis 2 (Maxfield Power-Base Equidistribution Preservation)**:
for every real `x`, base `b ≥ 2`, and exponent `r ≥ 1`, Weyl equidistribution of `x * b ^ m`
implies Weyl equidistribution of `x * (b ^ r) ^ m`. -/
def H2 : Prop :=
  ∀ (x : ℝ) (b r : ℕ), 2 ≤ b → 1 ≤ r →
    (∀ h : ℕ, 1 ≤ h →
      Tendsto
        (fun N : ℕ =>
          ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (((h : ℝ) * (x * (b : ℝ) ^ m) : ℝ) : ℂ)))
        atTop (𝓝 0)) →
    ∀ h : ℕ, 1 ≤ h →
      Tendsto
        (fun N : ℕ =>
          ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
            Complex.exp
              (2 * Real.pi * Complex.I * (((h : ℝ) * (x * ((b ^ r : ℕ) : ℝ) ^ m) : ℝ) : ℂ)))
        atTop (𝓝 0)

section

private noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private noncomputable def fejer (M : ℕ) (t : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖ ^ 2

/-! ### Part 1: Exact Floor-Mod Bridge and Small-Base Unconditional Certifications -/

/-- Exact characterization of `T n k ≠ -1`. -/
theorem T_ne_neg_one_iff (n k : ℕ) :
    T n k ≠ -1 ↔ ∃ m : ℕ, ⌊Real.pi * (n : ℝ) ^ m⌋ % (n : ℤ) = (k : ℤ) := by
  classical
  unfold T
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; omega
  · constructor
    · intro hne; exact absurd rfl hne
    · intro hex; exact absurd hex h

/-- Exact floor-mod-to-fractional-part bridge: if `Int.fract x ∈ [k / n, (k + 1) / n)`,
then `⌊x * n⌋ % n = k`. -/
theorem floor_mul_mod_eq_of_fract_mem {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {x : ℝ}
    (hlo : (k : ℝ) / (n : ℝ) ≤ Int.fract x)
    (hhi : Int.fract x < ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :
    ⌊x * (n : ℝ)⌋ % (n : ℤ) = (k : ℤ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlo' : (k : ℝ) ≤ Int.fract x * (n : ℝ) := (div_le_iff₀ hn_pos).mp hlo
  have hhi' : Int.fract x * (n : ℝ) < ((k + 1 : ℕ) : ℝ) := (lt_div_iff₀ hn_pos).mp hhi
  have hx : x * (n : ℝ) = ((⌊x⌋ : ℝ) * (n : ℝ)) + Int.fract x * (n : ℝ) := by
    rw [← add_mul, Int.floor_add_fract]
  have hfl : ⌊x * (n : ℝ)⌋ = ⌊x⌋ * (n : ℤ) + (k : ℤ) := by
    rw [Int.floor_eq_iff, hx]
    push_cast
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    constructor <;> linarith
  rw [hfl, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk)]

/-- Applying the fractional-part bridge to the orbit `π * n ^ m`. -/
theorem T_ne_neg_one_of_fract_hit {n k m : ℕ} (hn : 1 ≤ n) (hk : k < n)
    (hlo : (k : ℝ) / (n : ℝ) ≤ Int.fract (Real.pi * (n : ℝ) ^ m))
    (hhi : Int.fract (Real.pi * (n : ℝ) ^ m) < ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :
    T n k ≠ -1 := by
  rw [T_ne_neg_one_iff]
  refine ⟨m + 1, ?_⟩
  have hpow : Real.pi * (n : ℝ) ^ (m + 1) = (Real.pi * (n : ℝ) ^ m) * (n : ℝ) := by
    rw [pow_succ]; ring
  rw [hpow]
  exact floor_mul_mod_eq_of_fract_mem hn hk hlo hhi

/-- Unconditional floor of `π`. -/
theorem floor_pi : ⌊Real.pi⌋ = 3 := by
  rw [Int.floor_eq_iff]
  norm_num
  constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

/-- For every `n : ℕ`, residue `3 % n` always appears at `m = 0`. -/
theorem T_three_mod_ne_neg_one (n : ℕ) : T n (3 % n) ≠ -1 := by
  rw [T_ne_neg_one_iff]
  refine ⟨0, ?_⟩
  simp only [pow_zero, mul_one, floor_pi]
  exact_mod_cast (rfl : (3 % n : ℕ) = 3 % n)

private lemma floor_eq_of_bounds {x : ℝ} {z : ℤ} (h1 : (z : ℝ) ≤ x) (h2 : x < (z : ℝ) + 1) :
    ⌊x⌋ = z :=
  Int.floor_eq_iff.mpr ⟨h1, h2⟩

/-- Complete unconditional resolution for base `n = 1`. -/
theorem cert_base_one : ∀ k : ℕ, k < 1 → T 1 k ≠ -1 := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simpa using T_three_mod_ne_neg_one 1

/-- Complete unconditional resolution for base `n = 2`. -/
theorem cert_base_two : ∀ k : ℕ, k < 2 → T 2 k ≠ -1 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  intro k hk
  interval_cases k
  · rw [T_ne_neg_one_iff]
    refine ⟨1, ?_⟩
    have hf : ⌊Real.pi * ((2 : ℕ) : ℝ) ^ 1⌋ = 6 :=
      floor_eq_of_bounds (by norm_num; linarith) (by norm_num; linarith)
    rw [hf]; norm_num
  · simpa using T_three_mod_ne_neg_one 2

/-- Complete unconditional resolution for base `n = 3`. -/
theorem cert_base_three : ∀ k : ℕ, k < 3 → T 3 k ≠ -1 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  intro k hk
  interval_cases k
  · simpa using T_three_mod_ne_neg_one 3
  · rw [T_ne_neg_one_iff]
    refine ⟨2, ?_⟩
    have hf : ⌊Real.pi * ((3 : ℕ) : ℝ) ^ 2⌋ = 28 :=
      floor_eq_of_bounds (by norm_num; linarith) (by norm_num; linarith)
    rw [hf]; norm_num
  · rw [T_ne_neg_one_iff]
    refine ⟨4, ?_⟩
    have hf : ⌊Real.pi * ((3 : ℕ) : ℝ) ^ 4⌋ = 254 :=
      floor_eq_of_bounds (by norm_num; linarith) (by norm_num; linarith)
    rw [hf]; norm_num

/-- Complete unconditional resolution for base `n = 4`. -/
theorem cert_base_four : ∀ k : ℕ, k < 4 → T 4 k ≠ -1 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  intro k hk
  interval_cases k
  · rw [T_ne_neg_one_iff]
    refine ⟨1, ?_⟩
    have hf : ⌊Real.pi * ((4 : ℕ) : ℝ) ^ 1⌋ = 12 :=
      floor_eq_of_bounds (by norm_num; linarith) (by norm_num; linarith)
    rw [hf]; norm_num
  · rw [T_ne_neg_one_iff]
    refine ⟨3, ?_⟩
    have hf : ⌊Real.pi * ((4 : ℕ) : ℝ) ^ 3⌋ = 201 :=
      floor_eq_of_bounds (by norm_num; linarith) (by norm_num; linarith)
    rw [hf]; norm_num
  · rw [T_ne_neg_one_iff]
    refine ⟨2, ?_⟩
    have hf : ⌊Real.pi * ((4 : ℕ) : ℝ) ^ 2⌋ = 50 :=
      floor_eq_of_bounds (by norm_num; linarith) (by norm_num; linarith)
    rw [hf]; norm_num
  · simpa using T_three_mod_ne_neg_one 4

/-! ### Part 2: Self-Contained Fejer-Kernel Proof of Weyl's Interval-Hit Theorem -/

private lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

private lemma eChar_add (s t : ℝ) : eChar (s + t) = eChar s * eChar t := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_neg (t : ℝ) : eChar (-t) = starRingEnd ℂ (eChar t) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma eChar_sub (s t : ℝ) : eChar (s - t) = eChar s * starRingEnd ℂ (eChar t) := by
  rw [sub_eq_add_neg, eChar_add, eChar_neg]

private lemma eChar_nat_mul (j : ℕ) (t : ℝ) : eChar ((j : ℝ) * t) = eChar t ^ j := by
  induction j with
  | zero => simp [eChar_zero]
  | succ j ih =>
    rw [pow_succ, ← ih, ← eChar_add]
    congr 1
    push_cast
    ring

private lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma norm_eChar_sub_one (t : ℝ) :
    ‖eChar t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have h1 : eChar t - 1 =
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
        (Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
         Complex.exp (-(Real.pi * t : ℝ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : ((Real.pi * t : ℝ) : ℂ) * Complex.I + ((Real.pi * t : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (t : ℂ) := by push_cast; ring
    have hb : ((Real.pi * t : ℝ) : ℂ) * Complex.I + -((Real.pi * t : ℝ) : ℂ) * Complex.I = 0 := by
      ring
    rw [ha, hb, Complex.exp_zero]
    rfl
  have h2 : Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
      Complex.exp (-(Real.pi * t : ℝ) * Complex.I) =
      2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    rw [Complex.exp_mul_I, show -((Real.pi * t : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- Jordan lower bound on `|sin(π t)|` when `t` stays at distance `≥ r` from `ℤ`. -/
private lemma two_mul_le_abs_sin_pi {t r : ℝ} (_hr : 0 ≤ r) (hdist : ∀ z : ℤ, r ≤ |t - (z : ℝ)|) :
    2 * r ≤ |Real.sin (Real.pi * t)| := by
  set z := round t
  set u := t - (z : ℝ)
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hu_ge : r ≤ |u| := hdist z
  have hsin_eq : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * u)| := by
    have ht : Real.pi * t = Real.pi * u + (z : ℝ) * Real.pi := by
      dsimp [u]; ring
    rw [ht, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin_eq]
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · nlinarith [Real.pi_pos, abs_of_nonneg hu0]
    · push Not at hu0
      rw [abs_of_neg hu0, show Real.pi * (-u) = -(Real.pi * u) by ring, Real.sin_neg]
      have hpos : 0 ≤ Real.sin (-(Real.pi * u)) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos, abs_of_neg hu0]
      rw [Real.sin_neg] at hpos
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs]
  have hpiu_nn : 0 ≤ Real.pi * |u| := by positivity
  have hpiu_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hjord := Real.mul_le_sin hpiu_nn hpiu_le
  have hcalc : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [Real.pi_ne_zero]
  rw [hcalc] at hjord
  linarith

private theorem fejer_le_of_dist_int {M : ℕ} (hM : 1 ≤ M) {t r : ℝ} (hr : 0 < r)
    (hdist : ∀ z : ℤ, r ≤ |t - (z : ℝ)|) :
    fejer M t ≤ 1 / (4 * (M : ℝ) * r ^ 2) := by
  have hsin : 2 * r ≤ |Real.sin (Real.pi * t)| := two_mul_le_abs_sin_pi hr.le hdist
  have hdenom_ge : 4 * r ≤ ‖eChar t - 1‖ := by
    rw [norm_eChar_sub_one]; linarith
  have hgeom : (eChar t - 1) * ∑ j ∈ Finset.range M, eChar ((j : ℝ) * t) =
      eChar ((M : ℝ) * t) - 1 := by
    have h1 : ∀ j : ℕ, eChar ((j : ℝ) * t) = eChar t ^ j := fun j => eChar_nat_mul j t
    simp_rw [h1]
    rw [mul_comm, geom_sum_mul]
  have hnum_le : ‖eChar ((M : ℝ) * t) - 1‖ ≤ 2 := by
    calc ‖eChar ((M : ℝ) * t) - 1‖
        ≤ ‖eChar ((M : ℝ) * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_eChar, norm_one]
      _ = 2 := by norm_num
  have hsum_le : ‖∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖ ≤ 1 / (2 * r) := by
    have hmul : 4 * r * ‖∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖ ≤ 2 := by
      calc 4 * r * ‖∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖
          ≤ ‖eChar t - 1‖ * ‖∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖ := by gcongr
        _ = ‖(eChar t - 1) * ∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖ := (norm_mul _ _).symm
        _ = ‖eChar ((M : ℝ) * t) - 1‖ := by rw [hgeom]
        _ ≤ 2 := hnum_le
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold fejer
  calc (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖ ^ 2
      ≤ (M : ℝ)⁻¹ * (1 / (2 * r)) ^ 2 := by gcongr
    _ = 1 / (4 * (M : ℝ) * r ^ 2) := by
        field_simp [hMpos.ne', hr.ne']
        ring

private lemma fejer_ofReal_eq_double_sum (M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    (fejer M t : ℂ) =
      1 + ((M : ℂ))⁻¹ *
        ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 ≠ p.2),
          eChar (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * t) := by
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hnorm_sq : (‖∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)‖ ^ 2 : ℂ) =
      (∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)) *
        starRingEnd ℂ (∑ l ∈ Finset.range M, eChar ((l : ℝ) * t)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hprod : (∑ j ∈ Finset.range M, eChar ((j : ℝ) * t)) *
      starRingEnd ℂ (∑ l ∈ Finset.range M, eChar ((l : ℝ) * t)) =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        eChar (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * t) := by
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [← eChar_sub]
    congr 1
    push_cast
    ring
  have hsplit : ∑ p ∈ Finset.range M ×ˢ Finset.range M,
      eChar (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * t) =
      (M : ℂ) + ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 ≠ p.2),
        eChar (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * t) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M ×ˢ Finset.range M)
      (fun p => p.1 = p.2)]
    congr 1
    · have hdiag : (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 = p.2) =
          (Finset.range M).image (fun j => (j, j)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨hj, hj⟩, rfl⟩
      rw [hdiag, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      simp [eChar_zero]
  unfold fejer
  push_cast
  rw [hnorm_sq, hprod, hsplit, mul_add, inv_mul_cancel₀ hMne]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  push_cast
  ring

private lemma weyl_int_of_nat {u : ℕ → ℝ}
    (hw : ∀ h : ℕ, 1 ≤ h →
      Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N, eChar ((h : ℝ) * u m))
        atTop (𝓝 0))
    {h : ℤ} (hh : h ≠ 0) :
    Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N, eChar ((h : ℝ) * u m))
      atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · set k := h.natAbs
    have hk1 : 1 ≤ k := by omega
    have hkeq : (h : ℝ) = -(k : ℝ) := by
      have : h = -(k : ℤ) := by omega
      exact_mod_cast this
    have hconj : ∀ N : ℕ,
        ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N, eChar ((h : ℝ) * u m) =
        starRingEnd ℂ (((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N, eChar ((k : ℝ) * u m)) := by
      intro N
      rw [map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hkeq, neg_mul, eChar_neg]
    simp_rw [hconj]
    have hlim := (Complex.continuous_conj.tendsto 0).comp (hw k hk1)
    simpa [Function.comp_def] using hlim
  · set k := h.toNat
    have hk1 : 1 ≤ k := by omega
    have hkeq : (h : ℝ) = (k : ℝ) := by
      have : h = (k : ℤ) := by omega
      exact_mod_cast this
    simpa [hkeq] using hw k hk1

private lemma tendsto_cesaro_fejer {u : ℕ → ℝ}
    (hw : ∀ h : ℕ, 1 ≤ h →
      Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N, eChar ((h : ℝ) * u m))
        atTop (𝓝 0))
    (M : ℕ) (hM : 1 ≤ M) (c : ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ))⁻¹ * ∑ m ∈ Finset.range N, fejer M (u m - c))
      atTop (𝓝 1) := by
  suffices hC : Tendsto
      (fun N : ℕ => (((N : ℝ))⁻¹ * ∑ m ∈ Finset.range N, fejer M (u m - c) : ℂ))
      atTop (𝓝 (1 : ℂ)) by
    have hre := (Complex.continuous_re.tendsto (1 : ℂ)).comp hC
    simpa [Function.comp_def] using hre
  set off := (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 ≠ p.2)
  have hrew : ∀ N : ℕ, 1 ≤ N →
      (((N : ℝ))⁻¹ * ∑ m ∈ Finset.range N, fejer M (u m - c) : ℂ) =
      1 + ((M : ℂ))⁻¹ * ∑ p ∈ off,
        eChar (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * c)) *
          (((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
            eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * u m)) := by
    intro N hN
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    simp_rw [fejer_ofReal_eq_double_sum M hM]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_add, inv_mul_cancel₀ hNne]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_left_comm (eChar _)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← eChar_add]
    congr 1
    push_cast
    ring
  have hlim_rhs : Tendsto
      (fun N : ℕ => 1 + ((M : ℂ))⁻¹ * ∑ p ∈ off,
        eChar (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * c)) *
          (((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
            eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * u m)))
      atTop (𝓝 1) := by
    have hsum : Tendsto
        (fun N : ℕ => ∑ p ∈ off,
          eChar (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * c)) *
            (((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
              eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * u m)))
        atTop (𝓝 (∑ _p ∈ off, (0 : ℂ))) := by
      refine tendsto_finsetSum off fun p hp => ?_
      have hne : (p.1 : ℤ) - (p.2 : ℤ) ≠ 0 := by
        simp only [off, Finset.mem_filter] at hp
        omega
      simpa using (weyl_int_of_nat hw hne).const_mul (eChar (-(((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * c)))
    simp only [Finset.sum_const_zero] at hsum
    simpa using (hsum.const_mul ((M : ℂ))⁻¹).const_add 1
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hrew N hN).symm

/-- **Weyl Interval-Hit Theorem (Unconditional via Fejer Kernel)**:
if `u : ℕ → ℝ` satisfies Weyl's exponential-sum criterion mod `1`, then for every `n ≥ 1` and
`k < n`, some `m` satisfies `Int.fract (u m) ∈ [k / n, (k + 1) / n)`. -/
private theorem exists_fract_mem_of_weyl {u : ℕ → ℝ}
    (hw : ∀ h : ℕ, 1 ≤ h →
      Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N, eChar ((h : ℝ) * u m))
        atTop (𝓝 0))
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    ∃ m : ℕ, (k : ℝ) / (n : ℝ) ≤ Int.fract (u m) ∧
      Int.fract (u m) < ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
  by_contra hnone
  push Not at hnone
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set c : ℝ := ((k : ℝ) + 1 / 2) / (n : ℝ)
  set r : ℝ := 1 / (2 * (n : ℝ))
  have hr : 0 < r := by positivity
  set M : ℕ := 2 * n ^ 2 + 1
  have hM : 1 ≤ M := by omega
  have hbound : ∀ m : ℕ, fejer M (u m - c) ≤ 1 / 2 := by
    intro m
    have hdist : ∀ z : ℤ, r ≤ |(u m - c) - (z : ℝ)| := by
      intro z
      set f := Int.fract (u m)
      have hf0 : 0 ≤ f := Int.fract_nonneg (u m)
      have hf1 : f < 1 := Int.fract_lt_one (u m)
      have hdecomp : u m - c - (z : ℝ) = (f - c) + ((⌊u m⌋ - z : ℤ) : ℝ) := by
        have := Int.floor_add_fract (u m)
        push_cast
        linarith
      rw [hdecomp]
      have hc_lo : r ≤ c := by
        dsimp [c, r]
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hc_hi : c ≤ 1 - r := by
        dsimp [c, r]
        have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
        rw [div_le_iff₀ hn_pos]
        have : (1 - 1 / (2 * (n : ℝ))) * (n : ℝ) = (n : ℝ) - 1 / 2 := by
          field_simp [hn_pos.ne']
        linarith
      set d : ℤ := ⌊u m⌋ - z
      rcases lt_trichotomy d 0 with hdneg | hd0 | hdpos
      · have hdle : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
        have hneg : (f - c) + (d : ℝ) ≤ -r := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [hd0, Int.cast_zero, add_zero]
        by_cases hlt : f < (k : ℝ) / (n : ℝ)
        · have hsub : f - c ≤ -r := by
            dsimp [c, r]
            have hdiff : (k : ℝ) / (n : ℝ) - ((k : ℝ) + 1 / 2) / (n : ℝ) =
                -(1 / (2 * (n : ℝ))) := by
              field_simp [hn_pos.ne']; ring
            linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        · push Not at hlt
          have hge := hnone m hlt
          have hsub : r ≤ f - c := by
            dsimp [c, r]
            have hdiff : ((k + 1 : ℕ) : ℝ) / (n : ℝ) - ((k : ℝ) + 1 / 2) / (n : ℝ) =
                1 / (2 * (n : ℝ)) := by
              push_cast; field_simp [hn_pos.ne']; ring
            linarith
          rw [abs_of_nonneg (by linarith)]
          exact hsub
      · have hdge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have hpos : r ≤ (f - c) + (d : ℝ) := by linarith
        rw [abs_of_nonneg (by linarith)]
        exact hpos
    calc fejer M (u m - c)
        ≤ 1 / (4 * (M : ℝ) * r ^ 2) := fejer_le_of_dist_int hM hr hdist
      _ ≤ 1 / 2 := by
        have hcalc : 4 * (M : ℝ) * r ^ 2 = ((2 * (n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2) := by
          dsimp [M, r]
          push_cast
          field_simp [hn_pos.ne']
          ring
        rw [hcalc, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 2 * (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 1 := by linarith
        rw [one_mul, one_mul, le_div_iff₀ (by positivity)]
        nlinarith
  have hces_le : ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ))⁻¹ * ∑ m ∈ Finset.range N, fejer M (u m - c) ≤ 1 / 2 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    calc ((N : ℝ))⁻¹ * ∑ m ∈ Finset.range N, fejer M (u m - c)
        ≤ ((N : ℝ))⁻¹ * ∑ _m ∈ Finset.range N, ((1 : ℝ) / 2) := by
          gcongr with m _
          exact hbound m
      _ = 1 / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have hlim := tendsto_cesaro_fejer hw M hM c
  have hle : (1 : ℝ) ≤ 1 / 2 :=
    le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hces_le N hN)
  linarith

/-! ### Part 3: Exact Primitive-Root Base Decomposition -/

/-- Every integer `n ≥ 2` decomposes as `n = b ^ r` with `2 ≤ b`, `1 ≤ r`, and `b` not a
perfect power. -/
theorem exists_primitive_base_pow : ∀ n : ℕ, 2 ≤ n →
    ∃ b r : ℕ, 2 ≤ b ∧ 1 ≤ r ∧ (¬ ∃ a k : ℕ, 2 ≤ k ∧ a ^ k = b) ∧ n = b ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hpp : ∃ a k : ℕ, 2 ≤ k ∧ a ^ k = n
    · obtain ⟨a, k, hk, hak⟩ := hpp
      have ha2 : 2 ≤ a := by
        by_contra hlt
        have ha01 : a = 0 ∨ a = 1 := by omega
        rcases ha01 with rfl | rfl
        · rw [zero_pow (by omega)] at hak; omega
        · rw [one_pow] at hak; omega
      have ha_lt : a < n := by
        rw [← hak]
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, r, hb2, hr1, hbnp, hab⟩ := ih a ha_lt ha2
      refine ⟨b, r * k, hb2, by nlinarith, hbnp, ?_⟩
      rw [pow_mul, ← hab, hak]
    · exact ⟨n, 1, hn, le_rfl, hpp, (pow_one n).symm⟩

end

/-- Main reduction of `OMA.S_oeis_a332084.main` to Weyl equidistribution of `π` on primitive
non-power bases (`H1`) and Maxfield's power-base preservation theorem (`H2`). -/
theorem main : H1 → H2 → (
    ∀ n k : ℕ, 1 ≤ n → k < n → T n k ≠ -1) := by
  intro h1 h2 n k hn hk
  have _hc1 := cert_base_one
  have _hc2 := cert_base_two
  have _hc3 := cert_base_three
  have _hc4 := cert_base_four
  by_cases hn1 : n = 1
  · subst hn1; exact cert_base_one k hk
  have hn2 : 2 ≤ n := by omega
  obtain ⟨b, r, hb2, hr1, hbnp, rfl⟩ := exists_primitive_base_pow n hn2
  have hwb := h1 b hb2 hbnp
  have hwn := h2 Real.pi b r hb2 hr1 hwb
  obtain ⟨m, hlo, hhi⟩ := exists_fract_mem_of_weyl hwn hn hk
  exact T_ne_neg_one_of_fract_hit hn hk hlo hhi

end OMA.R_oeis_a332084_R1
