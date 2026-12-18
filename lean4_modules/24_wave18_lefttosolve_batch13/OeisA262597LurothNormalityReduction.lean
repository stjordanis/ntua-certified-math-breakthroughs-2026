import Mathlib

-- Standalone mirror of Batch-13 reduction `oeis-a262597.R1` (self-contained).

/-!
# OEIS A262597: Lüroth expansion of the fractional part of e

Source: https://oeis.org/A262597
Credit: Sudharsan Rajendiran

A262597 lists the digits of the Lüroth expansion of e - 2 = 0.71828... (offset 0: 2, 3, 2, 5, ...).
The entry states the conjecture that e is normal with respect to the Lüroth expansion.

Conventions: for x in (0, 1) the Lüroth digit is `d(x) = floor(1/x) + 1` (so 1/d < x ≤ 1/(d-1))
and the Lüroth map is `T(x) = d(d-1) x - (d-1)`; the n-th digit of x is `d(T^n x)`. Normality is
read in the standard sense for the Lüroth map, whose invariant measure is Lebesgue measure: every
finite block of digits w_1 ... w_k (each at least 2) occurs with asymptotic frequency equal to the
measure of its cylinder, `Prod_i 1/(w_i (w_i - 1))`.
-/

namespace OMA.S_oeis_a262597

/-- The Lüroth digit of x in (0, 1). -/
noncomputable def digitOf (x : ℝ) : ℕ := ⌊1 / x⌋₊ + 1

/-- The Lüroth map. -/
noncomputable def T (x : ℝ) : ℝ :=
  (digitOf x : ℝ) * ((digitOf x : ℝ) - 1) * x - ((digitOf x : ℝ) - 1)

/-- A262597(n): the n-th Lüroth digit of the fractional part of e (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := digitOf (T^[n] (Int.fract (Real.exp 1)))

end OMA.S_oeis_a262597

/-!
# First Reduction of `oeis-a262597` (OEIS A262597: Lüroth Normality of `e - 2`)

OEIS A262597 records the digits of the Lüroth expansion of `Int.fract (Real.exp 1) = e - 2`
under the Lüroth map `T x = d * (d - 1) * x - (d - 1)` with `d = digitOf x = ⌊1 / x⌋₊ + 1`,
and conjectures that `e - 2` is normal with respect to the Lüroth system: every finite digit
block `w` (`∀ d ∈ w, 2 ≤ d`) occurs with asymptotic frequency `∏_{d ∈ w} 1 / (d * (d - 1))`.

## Unconditional Structural Core Proved Here

1. **Exact Lüroth Interval Partition & Affine Bijection**: for every `x ∈ (0, 1]` and `d ≥ 2`,
   `digitOf x = d ↔ 1 / d < x ∧ x ≤ 1 / (d - 1)`, and `T` maps `(1 / d, 1 / (d - 1)]` affinely
   and bijectively onto `(0, 1]` with slope `d * (d - 1)` and inverse
   `lurothInv d y = (y + d - 1) / (d * (d - 1))`.
2. **Self-Contained Fourier 1815 Proof of `Irrational (Real.exp 1)` & Strict Interior Orbit**:
   proves `Irrational (Real.exp 1)` from `Real.exp_bound`, deduces that `T` preserves irrationality
   and `(0, 1)` membership, and establishes `∀ n, Irrational (T^[n] (Int.fract (Real.exp 1))) ∧
   0 < T^[n] (Int.fract (Real.exp 1)) ∧ T^[n] (Int.fract (Real.exp 1)) < 1` (the orbit never hits
   `0`, `1`, or any rational cylinder endpoint).
3. **Exact Iterated Cylinder Word Theorem**: for every valid word `w`, the cylinder
   `{x ∈ (0, 1] | ∀ i < w.length, digitOf (T^[i] x) = w[i]}` equals the exact half-open interval
   `(cylL w, cylR w] ⊆ (0, 1]` of length `cylR w - cylL w = cylMeasure w`.
4. **Exact Telescoping Measure Sum & Lebesgue Invariance**: proves
   `∑ d ∈ Finset.Icc 2 D, 1 / (d * (d - 1)) = 1 - 1 / D`, `HasSum` to `1` (exact Lebesgue
   invariance of `T` on intervals), and `∑ v ∈ boundedWords k D, cylMeasure v = (1 - 1 / D) ^ k`.
5. **Pure-Kernel Certifications of Initial Digits**: certifies `a 0 = 2`, `a 1 = 3`, `a 2 = 2`,
   `a 3 = 5` using `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`.
6. **Complete Infinite-Alphabet Piatetski-Shapiro Tightness Deduction**: proves unconditionally
   that uniform single-digit tail tightness (`H1`) plus one-sided upper frequency bounds on
   cylinders (`H2`) force exact two-sided convergence to `cylMeasure w` for every word `w`.

## Reduction Hypotheses (Pairwise Independent)

- `H1` (Uniform Single-Digit Tail Tightness): for every `ε > 0`, large digits `a n > D` have
  eventual asymptotic density `≤ ε`. (Satisfied by `n ↦ 2`, violated by `n ↦ n + 2`.)
- `H2` (One-Sided Piatetski-Shapiro Cylinder Upper Bound): no valid word `w` occurs with
  eventual asymptotic frequency strictly exceeding `cylMeasure w`. (Satisfied by `n ↦ n + 2`,
  violated by `n ↦ 2`.)
-/

namespace OMA.R_oeis_a262597_R1

open OMA.S_oeis_a262597 Filter

/-- Uniform single-digit tail tightness for the Lüroth digits `a n` of `Int.fract (Real.exp 1)`:
for every `ε > 0`, there exist a cutoff `D` and threshold `N₀` such that the fraction of indices
`n < N` with `D < a n` is at most `ε` for all `N ≥ N₀`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.range N).filter (fun n => D < a n)).card : ℝ) / N ≤ ε

/-- One-sided Piatetski-Shapiro upper frequency bound on Lüroth cylinders: for every valid digit
word `w` (`∀ d ∈ w, 2 ≤ d`) and every `ε > 0`, eventually the empirical frequency of `w` in the
first `N` positions of `a` is at most `∏_{d ∈ w} 1 / (d * (d - 1)) + ε`. -/
def H2 : Prop :=
  ∀ w : List ℕ, (∀ d ∈ w, 2 ≤ d) → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.range N).filter
      (fun n => ∀ i : Fin w.length, a (n + i) = w.get i)).card : ℝ) / N ≤
      (w.map (fun d : ℕ => 1 / ((d : ℝ) * ((d : ℝ) - 1)))).prod + ε

section

private noncomputable def cylMeasure (w : List ℕ) : ℝ :=
  (w.map (fun d : ℕ => 1 / ((d : ℝ) * ((d : ℝ) - 1)))).prod

private noncomputable def wordFreq (w : List ℕ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter
    (fun n => ∀ i : Fin w.length, a (n + i) = w.get i)).card : ℝ) / N

/-! ### Part 1: Exact Lüroth Interval Partition & Affine Inverse -/

private noncomputable def lurothInv (d : ℕ) (y : ℝ) : ℝ :=
  (y + (d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1))

/-- Every `x ∈ (0, 1]` has Lüroth digit at least `2`. -/
theorem digitOf_ge_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 2 ≤ digitOf x := by
  unfold digitOf
  have h1 : ((1 : ℕ) : ℝ) ≤ 1 / x := by
    rw [Nat.cast_one]
    exact (one_le_div hx0).mpr hx1
  have hfl : 1 ≤ ⌊1 / x⌋₊ := Nat.le_floor h1
  omega

/-- Exact cylinder characterization: for `x > 0` and `d ≥ 2`,
`digitOf x = d ↔ 1 / d < x ∧ x ≤ 1 / (d - 1)`. -/
theorem digitOf_eq_iff {x : ℝ} (hx0 : 0 < x) {d : ℕ} (hd : 2 ≤ d) :
    digitOf x = d ↔ (1 : ℝ) / (d : ℝ) < x ∧ x ≤ 1 / ((d : ℝ) - 1) := by
  unfold digitOf
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hnn : 0 ≤ 1 / x := by positivity
  have hdm1_nat : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · intro h
    have hfl : ⌊1 / x⌋₊ = d - 1 := by omega
    have hlo : ((d - 1 : ℕ) : ℝ) ≤ 1 / x := hfl ▸ Nat.floor_le hnn
    have hhi : 1 / x < ((d - 1 : ℕ) : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one (1 / x)
    rw [hdm1_nat] at hlo hhi
    have hhi' : 1 / x < (d : ℝ) := by linarith
    constructor
    · rw [div_lt_iff₀ hd0]
      have := (div_lt_iff₀ hx0).mp hhi'
      linarith
    · rw [le_div_iff₀ hdm1]
      have := (le_div_iff₀ hx0).mp hlo
      linarith
  · rintro ⟨h1, h2⟩
    have hlo : ((d - 1 : ℕ) : ℝ) ≤ 1 / x := by
      rw [hdm1_nat, le_div_iff₀ hx0]
      have := (le_div_iff₀ hdm1).mp h2
      linarith
    have hhi : 1 / x < ((d - 1 : ℕ) : ℝ) + 1 := by
      rw [hdm1_nat]
      have hhi' : 1 / x < (d : ℝ) := by
        rw [div_lt_iff₀ hx0]
        have := (div_lt_iff₀ hd0).mp h1
        linarith
      linarith
    have hfl : ⌊1 / x⌋₊ = d - 1 := (Nat.floor_eq_iff hnn).mpr ⟨hlo, hhi⟩
    omega

/-- The Lüroth map preserves `(0, 1]`. -/
theorem T_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < T x ∧ T x ≤ 1 := by
  set d := digitOf x
  have hd : 2 ≤ d := digitOf_ge_two hx0 hx1
  obtain ⟨hlo, hhi⟩ := (digitOf_eq_iff hx0 hd).mp rfl
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : 1 < (d : ℝ) * x := by
    have := (div_lt_iff₀ hd0).mp hlo
    linarith
  have h2 : ((d : ℝ) - 1) * x ≤ 1 := by
    have := (le_div_iff₀ hdm1).mp hhi
    linarith
  unfold T
  change 0 < (d : ℝ) * ((d : ℝ) - 1) * x - ((d : ℝ) - 1) ∧
    (d : ℝ) * ((d : ℝ) - 1) * x - ((d : ℝ) - 1) ≤ 1
  constructor
  · have : (d : ℝ) * ((d : ℝ) - 1) * x - ((d : ℝ) - 1) = ((d : ℝ) - 1) * ((d : ℝ) * x - 1) := by
      ring
    rw [this]
    exact mul_pos hdm1 (by linarith)
  · have : (d : ℝ) * ((d : ℝ) - 1) * x - ((d : ℝ) - 1) = (d : ℝ) * (((d : ℝ) - 1) * x - 1) + 1 :=
      by ring
    rw [this]
    have : (d : ℝ) * (((d : ℝ) - 1) * x - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd0.le (by linarith)
    linarith

/-- Left inverse identity `lurothInv (digitOf x) (T x) = x` on `(0, 1]`. -/
private theorem lurothInv_T {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    lurothInv (digitOf x) (T x) = x := by
  have hd : 2 ≤ digitOf x := digitOf_ge_two hx0 hx1
  have hd_r : (2 : ℝ) ≤ (digitOf x : ℝ) := by exact_mod_cast hd
  have hd1 : (digitOf x : ℝ) ≠ 0 := by linarith
  have hd2 : (digitOf x : ℝ) - 1 ≠ 0 := by linarith
  unfold lurothInv T
  field_simp [hd1, hd2]
  ring

/-- Right inverse and digit recovery: for `d ≥ 2` and `y ∈ (0, 1]`,
`lurothInv d y ∈ (1 / d, 1 / (d - 1)]`, `digitOf (lurothInv d y) = d`, and
`T (lurothInv d y) = y`. -/
private theorem lurothInv_spec {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < lurothInv d y ∧ lurothInv d y ≤ 1 ∧ digitOf (lurothInv d y) = d ∧
      T (lurothInv d y) = y := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) := mul_pos hd0 hdm1
  have hlo : (1 : ℝ) / (d : ℝ) < lurothInv d y := by
    unfold lurothInv
    rw [div_lt_div_iff₀ hd0 hden]
    nlinarith
  have hhi : lurothInv d y ≤ 1 / ((d : ℝ) - 1) := by
    unfold lurothInv
    rw [div_le_div_iff₀ hden hdm1]
    nlinarith
  have hx0 : 0 < lurothInv d y := lt_trans (by positivity) hlo
  have hx1 : lurothInv d y ≤ 1 := le_trans hhi ((div_le_one hdm1).mpr (by linarith))
  have hdig : digitOf (lurothInv d y) = d := (digitOf_eq_iff hx0 hd).mpr ⟨hlo, hhi⟩
  have hT : T (lurothInv d y) = y := by
    unfold T
    rw [hdig]
    unfold lurothInv
    field_simp [hd0.ne', hdm1.ne']
    ring
  exact ⟨hx0, hx1, hdig, hT⟩

/-! ### Part 2: Fourier's 1815 Proof of `Irrational (Real.exp 1)` & Strict Interior Orbit -/

/-- Self-contained proof of Euler–Fourier's theorem that `Real.exp 1` is irrational. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  set qn : ℕ := q.den
  have hqn_pos : 0 < qn := q.pos
  set n : ℕ := max qn 2
  have hn2 : 2 ≤ n := le_max_right qn 2
  have hqn_le : qn ≤ n := le_max_left qn 2
  have hS_lt : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) < Real.exp 1 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one (n + 2)
    rw [Finset.sum_range_succ] at h1
    have hterm : (0 : ℝ) < (1 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by positivity
    have heq : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) =
        ∑ k ∈ Finset.range (n + 1), (1 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow]
    linarith
  have hbd := Real.exp_bound (x := (1 : ℝ)) (n := n + 1) (by norm_num) (by omega)
  have hS_eq : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) ^ k / (Nat.factorial k : ℝ) =
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => by rw [one_pow]
  rw [hS_eq] at hbd
  have hdiff_le : Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) ≤
      ((n + 1 : ℕ).succ : ℝ) / (((n + 1).factorial : ℝ) * (n + 1 : ℕ)) := by
    have habs := le_of_abs_le hbd
    simpa [one_pow, abs_one, one_mul] using habs
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  -- `n! * S` is a natural number
  have hS_int : ∃ M : ℕ, (M : ℝ) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) := by
    refine ⟨∑ k ∈ Finset.range (n + 1), n.factorial / k.factorial, ?_⟩
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdvd : k.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hk_le
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_div hdvd hkf_ne, mul_one_div]
  -- `n! * exp 1` is an integer
  have hE_int : ∃ K : ℤ, (K : ℝ) = (n.factorial : ℝ) * Real.exp 1 := by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hqn_pos hqn_le
    refine ⟨q.num * (c : ℤ), ?_⟩
    have hq_rat : (q : ℝ) = (q.num : ℝ) / (qn : ℝ) := by
      simpa [qn] using (Rat.cast_def q : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ))
    have hqn_ne : (qn : ℝ) ≠ 0 := by positivity
    have hc_r : (n.factorial : ℝ) = (qn : ℝ) * (c : ℝ) := by exact_mod_cast hc
    rw [← hq, hq_rat, hc_r]
    push_cast
    field_simp [hqn_ne]
  obtain ⟨M, hM⟩ := hS_int
  obtain ⟨K, hK⟩ := hE_int
  have hdiff_int : ((K - M : ℤ) : ℝ) =
      (n.factorial : ℝ) *
        (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) := by
    push_cast
    rw [hK, hM]
    ring
  have hpos_int : (0 : ℝ) < ((K - M : ℤ) : ℝ) := by
    rw [hdiff_int]
    exact mul_pos hfac_pos (sub_pos.mpr hS_lt)
  have hlt1_int : ((K - M : ℤ) : ℝ) < 1 := by
    rw [hdiff_int]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hfac_pos.le
    have hsimp : (n.factorial : ℝ) *
        (((n + 1 : ℕ).succ : ℝ) / (((n + 1).factorial : ℝ) * (n + 1 : ℕ))) =
        ((n : ℝ) + 2) / (((n : ℝ) + 1) ^ 2) := by
      rw [Nat.factorial_succ]
      push_cast
      have h1 : (n.factorial : ℝ) ≠ 0 := hfac_pos.ne'
      have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [hsimp] at hmul
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hfrac_lt : ((n : ℝ) + 2) / (((n : ℝ) + 1) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    exact lt_of_le_of_lt hmul hfrac_lt
  have h0 : (0 : ℤ) < K - M := by exact_mod_cast hpos_int
  have h1 : K - M < (1 : ℤ) := by exact_mod_cast hlt1_int
  omega

/-- The Lüroth map preserves irrationality and maps irrational points of `(0, 1)` strictly
into `(0, 1)`. -/
theorem T_irrational_and_Ioo {x : ℝ} (hirr : Irrational x) (hx0 : 0 < x) (hx1 : x < 1) :
    Irrational (T x) ∧ 0 < T x ∧ T x < 1 := by
  have hmem := T_mem_Ioc hx0 hx1.le
  set d := digitOf x
  have hd : 2 ≤ d := digitOf_ge_two hx0 hx1.le
  have hcoef : ((d * (d - 1) : ℕ) : ℚ) ≠ 0 := by
    have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have hT_eq : T x = (((d * (d - 1) : ℕ) : ℚ) : ℝ) * x - (((d - 1 : ℕ) : ℚ) : ℝ) := by
    unfold T
    change (d : ℝ) * ((d : ℝ) - 1) * x - ((d : ℝ) - 1) = _
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    rfl
  have hT_irr : Irrational (T x) := by
    rw [hT_eq]
    exact (hirr.ratCast_mul hcoef).sub_ratCast ((d - 1 : ℕ) : ℚ)
  have hT_lt1 : T x < 1 := by
    refine lt_of_le_of_ne hmem.2 ?_
    intro heq
    exact hT_irr.ne_one heq
  exact ⟨hT_irr, hmem.1, hT_lt1⟩

/-- Every Lüroth iterate of `Int.fract (Real.exp 1)` is irrational and lies strictly in `(0, 1)`. -/
theorem orbit_irrational_and_Ioo (n : ℕ) :
    Irrational (T^[n] (Int.fract (Real.exp 1))) ∧
    0 < T^[n] (Int.fract (Real.exp 1)) ∧
    T^[n] (Int.fract (Real.exp 1)) < 1 := by
  induction n with
  | zero =>
    have hirr : Irrational (Int.fract (Real.exp 1)) := by
      rw [Int.fract]
      exact irrational_exp_one.sub_intCast ⌊Real.exp 1⌋
    have h0 : 0 < Int.fract (Real.exp 1) :=
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hirr.ne_zero)
    exact ⟨hirr, h0, Int.fract_lt_one _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_irrational_and_Ioo ih.1 ih.2.1 ih.2.2

/-- Every Lüroth digit `a n` of `Int.fract (Real.exp 1)` is at least `2`. -/
theorem a_ge_two (n : ℕ) : 2 ≤ a n := by
  have h := orbit_irrational_and_Ioo n
  exact digitOf_ge_two h.2.1 h.2.2.le

/-! ### Part 3: Exact Iterated Cylinder Word Theorem & Lebesgue Invariance -/

private noncomputable def cylL : List ℕ → ℝ
  | [] => 0
  | d :: w => lurothInv d (cylL w)

private noncomputable def cylR : List ℕ → ℝ
  | [] => 1
  | d :: w => lurothInv d (cylR w)

/-- Exact cylinder interval endpoints, length identity `cylR w - cylL w = cylMeasure w`,
and exact symbolic dynamics equivalence for every valid digit word `w`. -/
private theorem cylinder_word_spec (w : List ℕ) (hw : ∀ d ∈ w, 2 ≤ d) :
    0 ≤ cylL w ∧ cylL w < cylR w ∧ cylR w ≤ 1 ∧
    cylR w - cylL w = cylMeasure w ∧
    ∀ x : ℝ, 0 < x → x ≤ 1 →
      ((∀ i : Fin w.length, digitOf (T^[i] x) = w.get i) ↔ cylL w < x ∧ x ≤ cylR w) := by
  induction w with
  | nil =>
    refine ⟨le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
    · simp [cylL, cylR, cylMeasure]
    · intro x hx0 hx1
      simp [cylL, cylR, hx0, hx1]
  | cons d ws ih =>
    have hd : 2 ≤ d := hw d (by simp)
    have hws : ∀ e ∈ ws, 2 ≤ e := fun e he => hw e (by simp [he])
    obtain ⟨hL0, hLR, hR1, hlen, hsym⟩ := ih hws
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) := mul_pos hd0 hdm1
    have hL_ge : 0 ≤ lurothInv d (cylL ws) := by
      unfold lurothInv
      exact div_nonneg (by linarith) hden.le
    have hR_le : lurothInv d (cylR ws) ≤ 1 := by
      have hspec := lurothInv_spec hd (lt_of_le_of_lt hL0 hLR) hR1
      exact hspec.2.1
    have hlen_cons : lurothInv d (cylR ws) - lurothInv d (cylL ws) = cylMeasure (d :: ws) := by
      unfold lurothInv cylMeasure
      simp only [List.map_cons, List.prod_cons]
      have hsub :
          (cylR ws + (d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1)) -
            (cylL ws + (d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1)) =
          (1 / ((d : ℝ) * ((d : ℝ) - 1))) * (cylR ws - cylL ws) := by
        ring
      rw [hsub, hlen]
      rfl
    have hLR_cons : lurothInv d (cylL ws) < lurothInv d (cylR ws) := by
      have : 0 < lurothInv d (cylR ws) - lurothInv d (cylL ws) := by
        unfold lurothInv
        rw [← sub_div]
        exact div_pos (by linarith) hden
      linarith
    refine ⟨hL_ge, hLR_cons, hR_le, hlen_cons, ?_⟩
    intro x hx0 hx1
    have hT_mem := T_mem_Ioc hx0 hx1
    constructor
    · intro hall
      have h0 : digitOf x = d := by
        simpa using hall ⟨0, Nat.succ_pos _⟩
      have htail : ∀ i : Fin ws.length, digitOf (T^[i] (T x)) = ws.get i := by
        intro i
        have hi := hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa [Function.iterate_succ_apply] using hi
      obtain ⟨hTxL, hTxR⟩ := (hsym (T x) hT_mem.1 hT_mem.2).mp htail
      have hx_eq : x = lurothInv d (T x) := by
        rw [← h0, lurothInv_T hx0 hx1]
      rw [hx_eq]
      unfold cylL cylR lurothInv
      constructor
      · exact div_lt_div_of_pos_right (by linarith) hden
      · exact div_le_div_of_nonneg_right (by linarith) hden.le
    · rintro ⟨hxL, hxR⟩
      have hlo_d : (1 : ℝ) / (d : ℝ) < x := by
        have h1 : (1 : ℝ) / (d : ℝ) ≤ lurothInv d (cylL ws) := by
          unfold lurothInv
          rw [div_le_div_iff₀ hd0 hden]
          nlinarith
        exact lt_of_le_of_lt h1 hxL
      have hhi_d : x ≤ 1 / ((d : ℝ) - 1) := by
        have h1 : lurothInv d (cylR ws) ≤ 1 / ((d : ℝ) - 1) := by
          unfold lurothInv
          rw [div_le_div_iff₀ hden hdm1]
          nlinarith
        exact le_trans hxR h1
      have hdig : digitOf x = d := (digitOf_eq_iff hx0 hd).mpr ⟨hlo_d, hhi_d⟩
      have hTx_eq : T x = (d : ℝ) * ((d : ℝ) - 1) * x - ((d : ℝ) - 1) := by
        unfold T; rw [hdig]
      have hTxL : cylL ws < T x := by
        rw [hTx_eq]
        unfold cylL lurothInv at hxL
        have := (div_lt_iff₀ hden).mp hxL
        linarith
      have hTxR : T x ≤ cylR ws := by
        rw [hTx_eq]
        unfold cylR lurothInv at hxR
        have := (le_div_iff₀ hden).mp hxR
        linarith
      have htail := (hsym (T x) hT_mem.1 hT_mem.2).mpr ⟨hTxL, hTxR⟩
      intro i
      rcases i with ⟨val, hval⟩
      cases val with
      | zero => simpa using hdig
      | succ j =>
        simpa [Function.iterate_succ_apply] using htail ⟨j, Nat.lt_of_succ_lt_succ hval⟩

/-- Exact telescoping identity for partial sums of single-digit Lüroth cylinder measures:
`∑_{d = 2}^{D} 1 / (d * (d - 1)) = 1 - 1 / D`. -/
theorem sum_luroth_weights (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) = 1 - 1 / (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hm0, hm1]
    ring

/-- Unconditional Lebesgue measure invariance on `(0, 1]`: the lengths of the Lüroth cylinders
`I_d = (1 / d, 1 / (d - 1)]` (`d ≥ 2`) sum to `1`. -/
theorem hasSum_luroth_weights :
    HasSum (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) =
          1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      have hbij :
          ∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) =
            ∑ d ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) := by
        refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range] at hk
          simp only [Finset.mem_Icc]
          omega
        · intro a _ b _ h; omega
        · intro d hd
          simp only [Finset.mem_Icc] at hd
          exact ⟨d - 2, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro k _; rfl
      rw [hbij, sum_luroth_weights (n + 1) (by omega)]
    simp_rw [hpart]
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using tendsto_const_nhds.sub h0
  · intro k
    have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
    have : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by nlinarith
    exact div_nonneg zero_le_one this.le

/-! ### Part 4: Pure-Kernel Certifications of Initial Lüroth Digits `a 0..3 = [2, 3, 2, 5]` -/

private lemma fract_exp_one_eq : Int.fract (Real.exp 1) = Real.exp 1 - 2 := by
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  have hfl : ⌊Real.exp 1⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [Int.fract, hfl]
  norm_num

/-- Pure-kernel certification: `a 0 = 2`. -/
theorem cert_a0 : a 0 = 2 := by
  unfold a
  rw [Function.iterate_zero_apply, fract_exp_one_eq]
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  exact (digitOf_eq_iff (by linarith) (by decide)).mpr
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- Pure-kernel certification: `a 1 = 3`. -/
theorem cert_a1 : a 1 = 3 := by
  unfold a
  rw [Function.iterate_one, fract_exp_one_eq]
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  have hd0 : digitOf (Real.exp 1 - 2) = 2 := by
    simpa [a, fract_exp_one_eq] using cert_a0
  have hT1 : T (Real.exp 1 - 2) = 2 * Real.exp 1 - 5 := by
    unfold T; rw [hd0]; push_cast; ring
  rw [hT1]
  exact (digitOf_eq_iff (by linarith) (by decide)).mpr
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- Pure-kernel certification: `a 2 = 2`. -/
theorem cert_a2 : a 2 = 2 := by
  unfold a
  rw [Function.iterate_succ_apply', Function.iterate_one, fract_exp_one_eq]
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  have hd0 : digitOf (Real.exp 1 - 2) = 2 := by
    simpa [a, fract_exp_one_eq] using cert_a0
  have hT1 : T (Real.exp 1 - 2) = 2 * Real.exp 1 - 5 := by
    unfold T; rw [hd0]; push_cast; ring
  have hd1 : digitOf (2 * Real.exp 1 - 5) = 3 := by
    have := cert_a1
    unfold a at this
    rw [Function.iterate_one, fract_exp_one_eq, hT1] at this
    exact this
  have hT2 : T (T (Real.exp 1 - 2)) = 12 * Real.exp 1 - 32 := by
    rw [hT1]; unfold T; rw [hd1]; push_cast; ring
  rw [hT2]
  exact (digitOf_eq_iff (by linarith) (by decide)).mpr
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- Pure-kernel certification: `a 3 = 5`. -/
theorem cert_a3 : a 3 = 5 := by
  unfold a
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
    show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
    Function.iterate_one, fract_exp_one_eq]
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  have hd0 : digitOf (Real.exp 1 - 2) = 2 := by
    simpa [a, fract_exp_one_eq] using cert_a0
  have hT1 : T (Real.exp 1 - 2) = 2 * Real.exp 1 - 5 := by
    unfold T; rw [hd0]; push_cast; ring
  have hd1 : digitOf (2 * Real.exp 1 - 5) = 3 := by
    have := cert_a1
    unfold a at this
    rw [Function.iterate_one, fract_exp_one_eq, hT1] at this
    exact this
  have hT2 : T (T (Real.exp 1 - 2)) = 12 * Real.exp 1 - 32 := by
    rw [hT1]; unfold T; rw [hd1]; push_cast; ring
  have hd2 : digitOf (12 * Real.exp 1 - 32) = 2 := by
    have := cert_a2
    unfold a at this
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, fract_exp_one_eq, hT2] at this
    exact this
  have hT3 : T (T (T (Real.exp 1 - 2))) = 24 * Real.exp 1 - 65 := by
    rw [hT2]; unfold T; rw [hd2]; push_cast; ring
  rw [hT3]
  exact (digitOf_eq_iff (by linarith) (by decide)).mpr
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-! ### Part 5: Infinite-Alphabet Piatetski-Shapiro Tightness Deduction -/

/-- Exact total Lüroth measure of all length-`k` words with digits in `[2, D]`:
`∑_{v : Fin k → Icc 2 D} cylMeasure (List.ofFn v) = (1 - 1 / D) ^ k`. -/
private lemma sum_cylMeasure_fin (k D : ℕ) (hD : 1 ≤ D) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 2 D),
      cylMeasure (List.ofFn v) = (1 - 1 / (D : ℝ)) ^ k := by
  have hprod : ∀ v : Fin k → ℕ,
      cylMeasure (List.ofFn v) = ∏ i : Fin k, (1 : ℝ) / ((v i : ℝ) * ((v i : ℝ) - 1)) := by
    intro v
    unfold cylMeasure
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  simp_rw [hprod]
  rw [Finset.sum_prod_piFinset (Finset.Icc 2 D)
    (fun (_ : Fin k) (d : ℕ) => (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact sum_luroth_weights D hD

/-- Shifting a single-digit tail bound across a window of length `k`: the number of `n < N`
having some `i < k` with `D < a (n + i)` is at most `k` times the number of `m < N + k`
with `D < a m`. -/
private lemma card_window_tail_le (k D N : ℕ) :
    ((Finset.range N).filter (fun n => ∃ i : Fin k, D < a (n + i))).card ≤
      k * ((Finset.range (N + k)).filter (fun m => D < a m)).card := by
  have hsub :
      (Finset.range N).filter (fun n => ∃ i : Fin k, D < a (n + i)) ⊆
        Finset.univ.biUnion (fun i : Fin k =>
          (Finset.range N).filter (fun n => D < a (n + i))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hn ⊢
    obtain ⟨hnN, i, hi⟩ := hn
    exact ⟨i, hnN, hi⟩
  calc ((Finset.range N).filter (fun n => ∃ i : Fin k, D < a (n + i))).card
      ≤ (Finset.univ.biUnion (fun i : Fin k =>
          (Finset.range N).filter (fun n => D < a (n + i)))).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin k, ((Finset.range N).filter (fun n => D < a (n + i))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, ((Finset.range (N + k)).filter (fun m => D < a m)).card := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine Finset.card_le_card_of_injOn (fun n => n + i.val) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
          exact ⟨by omega, hn.2⟩
        · intro n₁ _ n₂ _ h
          dsimp only at h
          omega
    _ = k * ((Finset.range (N + k)).filter (fun m => D < a m)).card := by
        simp

/-- Main reduction of `OMA.S_oeis_a262597.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → (
    ∀ w : List ℕ, (∀ d ∈ w, 2 ≤ d) →
    Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter
    (fun n => ∀ i : Fin w.length, a (n + i) = w.get i)).card : ℝ) / N)
    Filter.atTop
    (nhds (w.map (fun d : ℕ => 1 / ((d : ℝ) * ((d : ℝ) - 1)))).prod)) := by
  intro h1 h2 w hw
  change Tendsto (wordFreq w) atTop (nhds (cylMeasure w))
  by_cases hlen0 : w.length = 0
  · have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hw_nil
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun N hN => ?_⟩
    have hNpos : (N : ℝ) ≠ 0 := by positivity
    have hfreq : wordFreq [] N = 1 := by
      unfold wordFreq
      simp [hNpos]
    rw [hfreq]
    simp [cylMeasure, hε]
  set k := w.length
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hlen0
  have hk_r : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose cutoff `D` large enough for word `w` and tail density `≤ ε / (6 * k)`
  obtain ⟨D₁, N₁, hN₁⟩ := h1 (ε / (6 * (k : ℝ))) (by positivity)
  set D_w := w.foldr max 2
  have hDw_ge2 : 2 ≤ D_w := by
    have hfold_ge : ∀ l : List ℕ, 2 ≤ l.foldr max 2 := by
      intro l
      induction l with
      | nil => exact le_rfl
      | cons _ t ih => exact le_trans ih (le_max_right _ _)
    exact hfold_ge w
  set D := max D₁ D_w
  have hD_ge2 : 2 ≤ D := le_trans hDw_ge2 (le_max_right D₁ D_w)
  have hD_ge1 : 1 ≤ D := by omega
  have hD_ge_D1 : D₁ ≤ D := le_max_left D₁ D_w
  have hw_le_D : ∀ i : Fin k, w.get i ≤ D := by
    intro i
    have hmem : w.get i ∈ w := List.get_mem w i
    have hle_fold : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 2 := by
      intro l
      induction l with
      | nil => intro x hx; cases hx
      | cons a t ih =>
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact le_trans (ih x hx) (le_max_right _ _)
    exact le_trans (hle_fold w (w.get i) hmem) (le_max_right _ _)
  -- Bounded word alphabet `B = {v : Fin k → Icc 2 D}`
  set B : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.Icc 2 D)
  set wFun : Fin k → ℕ := fun i => w.get i
  have hwFun_mem : wFun ∈ B := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact ⟨hw (w.get i) (List.get_mem w i), hw_le_D i⟩
  have hlist_wFun : List.ofFn wFun = w := List.ofFn_get w
  -- Step 2: Uniform upper threshold across all `v ∈ B` from `H2`
  have hB_card_pos : 0 < B.card := Finset.card_pos.mpr ⟨wFun, hwFun_mem⟩
  set δ := ε / (3 * (B.card : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hex_B : ∀ v ∈ B, ∃ Nv : ℕ, ∀ N : ℕ, Nv ≤ N →
      wordFreq (List.ofFn v) N ≤ cylMeasure (List.ofFn v) + δ := by
    intro v hv
    have hv_ge : ∀ d ∈ List.ofFn v, 2 ≤ d := by
      intro d hd
      rw [List.mem_ofFn] at hd
      obtain ⟨i, rfl⟩ := hd
      rw [Fintype.mem_piFinset] at hv
      exact (Finset.mem_Icc.mp (hv i)).1
    exact h2 (List.ofFn v) hv_ge δ hδ_pos
  choose Nv hNv using hex_B
  set N_B : ℕ := B.attach.sup (fun v => Nv v.1 v.2)
  obtain ⟨N_w, hN_w⟩ := h2 w hw (ε / 2) (by positivity)
  set N₀ : ℕ := max (max N₁ N_B) (max N_w (max k 1))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos_nat : 1 ≤ N := le_trans (le_max_right k 1)
    (le_trans (le_max_right N_w _) (le_trans (le_max_right _ _) hN))
  have hN_ge_k : k ≤ N := le_trans (le_max_left k 1)
    (le_trans (le_max_right N_w _) (le_trans (le_max_right _ _) hN))
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_max_left N₁ N_B) (le_trans (le_max_left _ _) hN)
  have hN_ge_NB : N_B ≤ N := le_trans (le_max_right N₁ N_B) (le_trans (le_max_left _ _) hN)
  have hN_ge_Nw : N_w ≤ N := le_trans (le_max_left N_w _) (le_trans (le_max_right _ _) hN)
  have hN_r_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Upper bound on `wordFreq w N`
  have hupper : wordFreq w N < cylMeasure w + ε := by
    have hle : wordFreq w N ≤ cylMeasure w + ε / 2 := hN_w N hN_ge_Nw
    linarith
  -- Step 3: Exact finite partition of `Finset.range N` into bounded words + tail
  set tailSet := (Finset.range N).filter (fun n => ∃ i : Fin k, D < a (n + i))
  set goodSet := (Finset.range N).filter (fun n => ∀ i : Fin k, a (n + i) ≤ D)
  have hpart_tot : (Finset.range N).card = goodSet.card + tailSet.card := by
    have hdisj : Disjoint goodSet tailSet := by
      rw [Finset.disjoint_left]
      intro n hg ht
      simp only [goodSet, tailSet, Finset.mem_filter] at hg ht
      obtain ⟨_, i, hi⟩ := ht
      have := hg.2 i
      omega
    have hunion : goodSet ∪ tailSet = Finset.range N := by
      ext n
      simp only [goodSet, tailSet, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hn
        by_cases hall : ∀ i : Fin k, a (n + i) ≤ D
        · exact Or.inl ⟨hn, hall⟩
        · push Not at hall
          exact Or.inr ⟨hn, hall⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hgood_sum : goodSet.card =
      ∑ v ∈ B, ((Finset.range N).filter
        (fun n => ∀ i : Fin (List.ofFn v).length, a (n + i) = (List.ofFn v).get i)).card := by
    have hfib : goodSet = B.biUnion (fun v => (Finset.range N).filter
        (fun n => ∀ i : Fin (List.ofFn v).length, a (n + i) = (List.ofFn v).get i)) := by
      ext n
      simp only [goodSet, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hnN, hall⟩
        refine ⟨fun i => a (n + i), ?_, hnN, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_Icc]
          exact ⟨a_ge_two (n + i), hall i⟩
        · intro i
          simp only [List.get_eq_getElem, List.getElem_ofFn]
      · rintro ⟨v, hvB, hnN, hmatch⟩
        refine ⟨hnN, fun i => ?_⟩
        have hm := hmatch ⟨i.val, by simp⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn] at hm
        rw [hm]
        rw [Fintype.mem_piFinset] at hvB
        exact (Finset.mem_Icc.mp (hvB i)).2
    have hpair : (B : Set (Fin k → ℕ)).PairwiseDisjoint (fun v => (Finset.range N).filter
        (fun n => ∀ i : Fin (List.ofFn v).length, a (n + i) = (List.ofFn v).get i)) := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter] at h1 h2
      apply hne
      funext i
      have hm1 := h1.2 ⟨i.val, by simp⟩
      have hm2 := h2.2 ⟨i.val, by simp⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn] at hm1 hm2
      exact hm1.symm.trans hm2
    rw [hfib, Finset.card_biUnion hpair]
  -- Step 4: Tail density ≤ ε / 3
  have htail_le : (tailSet.card : ℝ) / (N : ℝ) ≤ ε / 3 := by
    have hcard_le := card_window_tail_le k D N
    have hmono : ((Finset.range (N + k)).filter (fun m => D < a m)).card ≤
        ((Finset.range (N + k)).filter (fun m => D₁ < a m)).card := by
      refine Finset.card_le_card ?_
      intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, lt_of_le_of_lt hD_ge_D1 hm.2⟩
    have h1_Nk := hN₁ (N + k) (by omega)
    have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have hcard_r : (tailSet.card : ℝ) ≤
        (k : ℝ) * (((Finset.range (N + k)).filter (fun m => D₁ < a m)).card : ℝ) := by
      exact_mod_cast le_trans hcard_le (Nat.mul_le_mul_left k hmono)
    have hNk_le : ((N + k : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : N + k ≤ 2 * N := by omega
      exact_mod_cast this
    have hfilt_le : (((Finset.range (N + k)).filter (fun m => D₁ < a m)).card : ℝ) ≤
        (ε / (6 * (k : ℝ))) * ((N + k : ℕ) : ℝ) := (div_le_iff₀ hNk_pos).mp h1_Nk
    rw [div_le_iff₀ hN_r_pos]
    calc (tailSet.card : ℝ)
        ≤ (k : ℝ) * ((ε / (6 * (k : ℝ))) * ((N + k : ℕ) : ℝ)) :=
          le_trans hcard_r (mul_le_mul_of_nonneg_left hfilt_le hk_r.le)
      _ = (ε / 6) * ((N + k : ℕ) : ℝ) := by field_simp [hk_r.ne']
      _ ≤ (ε / 6) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hNk_le (by positivity)
      _ = ε / 3 * (N : ℝ) := by ring
  -- Step 5: Sum of frequencies over `B \ {wFun}` ≤ `1 - cylMeasure w + ε / 3`
  have hsum_erase_le : ∑ v ∈ B.erase wFun, wordFreq (List.ofFn v) N ≤
      1 - cylMeasure w + ε / 3 := by
    have hterm : ∀ v ∈ B.erase wFun,
        wordFreq (List.ofFn v) N ≤ cylMeasure (List.ofFn v) + δ := by
      intro v hv
      have hvB : v ∈ B := Finset.mem_of_mem_erase hv
      have hNv_le : Nv v hvB ≤ N :=
        le_trans (Finset.le_sup (f := fun u : {x // x ∈ B} => Nv u.1 u.2)
          (Finset.mem_attach B ⟨v, hvB⟩)) hN_ge_NB
      exact hNv v hvB N hNv_le
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hmeas_sum : ∑ v ∈ B.erase wFun, cylMeasure (List.ofFn v) =
        (1 - 1 / (D : ℝ)) ^ k - cylMeasure w := by
      have hadd := Finset.add_sum_erase B (fun v => cylMeasure (List.ofFn v)) hwFun_mem
      rw [hlist_wFun, sum_cylMeasure_fin k D hD_ge1] at hadd
      linarith
    have hpow_le : (1 - 1 / (D : ℝ)) ^ k ≤ 1 := by
      have h0 : 0 ≤ 1 - 1 / (D : ℝ) := by
        have : 1 / (D : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD_ge1)
        linarith
      have h1_le : 1 - 1 / (D : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
        linarith
      exact pow_le_one₀ h0 h1_le
    have hcard_le_B : ((B.erase wFun).card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have hδ_mul : ((B.erase wFun).card : ℝ) * δ ≤ ε / 3 := by
      calc ((B.erase wFun).card : ℝ) * δ
          ≤ (B.card : ℝ) * (ε / (3 * (B.card : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le_B hδ_pos.le
        _ = ε / 3 := by
            have hBc : (B.card : ℝ) ≠ 0 := by positivity
            field_simp [hBc]
    linarith
  -- Step 6: Combine partition identity, tail bound, and complementary upper bound
  have hfreq_id : wordFreq w N + ∑ v ∈ B.erase wFun, wordFreq (List.ofFn v) N +
      (tailSet.card : ℝ) / (N : ℝ) = 1 := by
    have hsum_B : ∑ v ∈ B, wordFreq (List.ofFn v) N = (goodSet.card : ℝ) / (N : ℝ) := by
      unfold wordFreq
      rw [← Finset.sum_div, ← Nat.cast_sum, hgood_sum]
    have hsplit_B := Finset.add_sum_erase B (fun v => wordFreq (List.ofFn v) N) hwFun_mem
    rw [hlist_wFun, hsum_B] at hsplit_B
    have htot_r : (N : ℝ) = (goodSet.card : ℝ) + (tailSet.card : ℝ) := by
      have := hpart_tot
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hdiv_eq : (goodSet.card : ℝ) / (N : ℝ) + (tailSet.card : ℝ) / (N : ℝ) = 1 := by
      rw [← add_div, ← htot_r, div_self hN_r_pos.ne']
    linarith
  have hlower : cylMeasure w - ε < wordFreq w N := by
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end

end OMA.R_oeis_a262597_R1
