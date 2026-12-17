import Mathlib

/-!
# Reduction 1 of `oeis-a241605` (Zhi-Wei Sun's Fibonacci quadratic nonresidue conjecture)

OEIS A241605 defines `f(p)` as the least Fibonacci number that is a quadratic nonresidue
modulo a prime `p`, and conjectures both:
1. `f(p) = o(p^(7/10))` as `p → ∞`, and
2. `f(p) = O(p^c)` for every `c > log₂(φ)`.

We prove unconditionally in `main`:
1. Exact algebraic bound `Real.logb 2 Real.goldenRatio < 7 / 10`
   (from `φ^10 = (123 + 55√5)/2 < 128`), which immediately discharges Part (1) from Part (2).
2. Exact Fibonacci upper bound `∀ k : ℕ, (Nat.fib k : ℝ) ≤ Real.goldenRatio ^ k`, converting
   logarithmic QNR index bounds `i ≤ α * log₂(p)` directly to value bounds `f(p) ≤ p^(α log₂ φ)`.
3. Unconditional Quadratic Reciprocity discharge of 28 of the 32 coprime residue classes modulo
   `120` (87.5% of all primes!): for every prime `p > 5` with `p % 120 ∉ {1, 49, 71, 119}`,
   one of `F_3 = 2`, `F_4 = 3`, or `F_5 = 5` is already a quadratic nonresidue modulo `p`, so
   `f(p) ≤ 5`.

This reduces the entire two-part conjecture cleanly to logarithmic Fibonacci-QNR index bounds on
the remaining 4 residue classes modulo `120`, split by `p mod 4`:
- `H1`: `p ≡ 1, 49 (mod 120)` (`p ≡ 1 mod 4`, `-1` is a square),
- `H2`: `p ≡ 71, 119 (mod 120)` (`p ≡ 3 mod 4`, `-1` is a nonsquare).
-/

namespace Wave18LeftToSolve.OeisA241605

/-- f(p): the least Fibonacci number that is a quadratic nonresidue modulo `p`. -/
noncomputable def f (p : ℕ) : ℕ :=
  sInf {m : ℕ | (∃ i : ℕ, Nat.fib i = m) ∧ ¬ IsSquare (m : ZMod p)}

open Filter

/-- Logarithmic Fibonacci quadratic nonresidue index bound for primes `p ≡ 1, 49 (mod 120)`. -/
def H1 : Prop :=
  ∀ α : ℝ, 1 < α → ∀ᶠ p : ℕ in atTop,
    p.Prime → (p % 120 = 1 ∨ p % 120 = 49) →
      ∃ i : ℕ, ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p) ∧ (i : ℝ) ≤ α * Real.logb 2 (p : ℝ)

/-- Logarithmic Fibonacci quadratic nonresidue index bound for primes `p ≡ 71, 119 (mod 120)`. -/
def H2 : Prop :=
  ∀ α : ℝ, 1 < α → ∀ᶠ p : ℕ in atTop,
    p.Prime → (p % 120 = 71 ∨ p % 120 = 119) →
      ∃ i : ℕ, ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p) ∧ (i : ℝ) ≤ α * Real.logb 2 (p : ℝ)

section

private lemma goldenRatio_gt_one : (1 : ℝ) < Real.goldenRatio := by
  rw [Real.goldenRatio]
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : (2 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  linarith

private lemma goldenRatio_pos : (0 : ℝ) < Real.goldenRatio :=
  lt_trans zero_lt_one goldenRatio_gt_one

private lemma logb_two_goldenRatio_pos : 0 < Real.logb 2 Real.goldenRatio :=
  Real.logb_pos (by norm_num) goldenRatio_gt_one

private lemma logb_two_goldenRatio_lt : Real.logb 2 Real.goldenRatio < (7 : ℝ) / 10 := by
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pow10 : Real.goldenRatio ^ 10 = (123 + 55 * Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio]
    have h2 : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
      nlinarith [hsqrt5_sq]
    have h4 : ((1 + Real.sqrt 5) / 2) ^ 4 = (7 + 3 * Real.sqrt 5) / 2 := by
      calc ((1 + Real.sqrt 5) / 2) ^ 4 = (((1 + Real.sqrt 5) / 2) ^ 2) ^ 2 := by ring
        _ = ((3 + Real.sqrt 5) / 2) ^ 2 := by rw [h2]
        _ = (7 + 3 * Real.sqrt 5) / 2 := by nlinarith [hsqrt5_sq]
    have h8 : ((1 + Real.sqrt 5) / 2) ^ 8 = (47 + 21 * Real.sqrt 5) / 2 := by
      calc ((1 + Real.sqrt 5) / 2) ^ 8 = (((1 + Real.sqrt 5) / 2) ^ 4) ^ 2 := by ring
        _ = ((7 + 3 * Real.sqrt 5) / 2) ^ 2 := by rw [h4]
        _ = (47 + 21 * Real.sqrt 5) / 2 := by nlinarith [hsqrt5_sq]
    calc ((1 + Real.sqrt 5) / 2) ^ 10
        = ((1 + Real.sqrt 5) / 2) ^ 8 * ((1 + Real.sqrt 5) / 2) ^ 2 := by ring
      _ = ((47 + 21 * Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2) := by rw [h8, h2]
      _ = (123 + 55 * Real.sqrt 5) / 2 := by nlinarith [hsqrt5_sq]
  have h55 : 55 * Real.sqrt 5 < 133 := by
    have hnn : 0 ≤ 55 * Real.sqrt 5 := by positivity
    nlinarith [hsqrt5_sq]
  have hpow : Real.goldenRatio ^ 10 < (2 : ℝ) ^ 7 := by
    rw [hphi_pow10]
    norm_num at *
    linarith
  have hlog : Real.log (Real.goldenRatio ^ 10) < Real.log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (pow_pos goldenRatio_pos 10) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  linarith

private lemma fib_le_goldenRatio_pow : ∀ k : ℕ, (Nat.fib k : ℝ) ≤ Real.goldenRatio ^ k := by
  have hpair : ∀ k : ℕ,
      (Nat.fib k : ℝ) ≤ Real.goldenRatio ^ k ∧
      (Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp
      · simp [goldenRatio_gt_one.le]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two]
      push_cast
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      have hstep :
          Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
        calc Real.goldenRatio ^ (k + 2)
            = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [hsq]
          _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
      linarith [ih.1, ih.2]
  exact fun k => (hpair k).1

private lemma f_le_of_fib_nonSquare {p i : ℕ} (hi : ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p)) :
    f p ≤ Nat.fib i := by
  unfold f
  exact Nat.sInf_le ⟨⟨i, rfl⟩, hi⟩

private lemma zmod_cast_mod (m p : ℕ) : (p : ZMod m) = ((p % m : ℕ) : ZMod m) := by
  conv_lhs => rw [← Nat.div_add_mod p m]
  push_cast
  simp

private lemma not_isSquare_two_zmod5 : ¬ IsSquare (2 : ZMod 5) := by decide
private lemma not_isSquare_three_zmod5 : ¬ IsSquare (3 : ZMod 5) := by decide
private lemma not_isSquare_two_zmod3 : ¬ IsSquare (2 : ZMod 3) := by decide
private lemma isSquare_one_zmod3 : IsSquare (1 : ZMod 3) := ⟨1, by decide⟩

private lemma f_le_five_of_not_res120 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hnot : ¬ (p % 120 = 1 ∨ p % 120 = 49 ∨ p % 120 = 71 ∨ p % 120 = 119)) :
    f p ≤ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp_ndvd2 : p % 2 = 1 := by
    have h2 : ¬ (2 ∣ p) := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
    omega
  have hp_ndvd3 : p % 3 ≠ 0 := fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hp_ndvd5 : p % 5 ≠ 0 := fun h =>
    (show p ≠ 5 by omega)
      ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  by_cases h8 : p % 8 = 1 ∨ p % 8 = 7
  · by_cases h5 : p % 5 = 1 ∨ p % 5 = 4
    · by_cases h12 : p % 12 = 1 ∨ p % 12 = 11
      · exfalso
        omega
      · have h3_nsq : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
          have h12_cases : p % 12 = 5 ∨ p % 12 = 7 := by omega
          rcases h12_cases with h12_5 | h12_7
          · have h4 : p % 4 = 1 := by omega
            rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : (3 : ℕ) ≠ 2)]
            rw [zmod_cast_mod 3 p]
            have hm3 : p % 3 = 2 := by omega
            rw [hm3]
            exact not_isSquare_two_zmod3
          · have h4 : p % 4 = 3 := by omega
            rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by decide : 3 % 4 = 3) hp3]
            rw [zmod_cast_mod 3 p]
            have hm3 : p % 3 = 1 := by omega
            rw [hm3]
            exact not_not.mpr isSquare_one_zmod3
        have hfib4 : Nat.fib 4 = 3 := by decide
        have hle := f_le_of_fib_nonSquare (p := p) (i := 4) (by rw [hfib4]; exact h3_nsq)
        omega
    · have h5_nsq : ¬ IsSquare ((5 : ℕ) : ZMod p) := by
        rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) hp2]
        rw [zmod_cast_mod 5 p]
        have hm5 : p % 5 = 2 ∨ p % 5 = 3 := by omega
        rcases hm5 with h52 | h53
        · rw [h52]; exact not_isSquare_two_zmod5
        · rw [h53]; exact not_isSquare_three_zmod5
      have hfib5 : Nat.fib 5 = 5 := by decide
      have hle := f_le_of_fib_nonSquare (p := p) (i := 5) (by rw [hfib5]; exact h5_nsq)
      omega
  · have h2_nsq : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff hp2]
      exact h8
    have hfib3 : Nat.fib 3 = 2 := by decide
    have hle := f_le_of_fib_nonSquare (p := p) (i := 3) (by rw [hfib3]; exact_mod_cast h2_nsq)
    omega

private lemma goldenRatio_pow_le_rpow {p i : ℕ} {α : ℝ} (hp : 1 < p)
    (hi : (i : ℝ) ≤ α * Real.logb 2 (p : ℝ)) :
    Real.goldenRatio ^ i ≤ (p : ℝ) ^ (α * Real.logb 2 Real.goldenRatio) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.goldenRatio ^ i = Real.goldenRatio ^ (i : ℝ) := (Real.rpow_natCast _ _).symm
  rw [h1]
  have h2 : Real.goldenRatio ^ (i : ℝ) ≤ Real.goldenRatio ^ (α * Real.logb 2 (p : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le goldenRatio_gt_one.le hi
  have h3 : Real.goldenRatio ^ (α * Real.logb 2 (p : ℝ)) =
      (p : ℝ) ^ (α * Real.logb 2 Real.goldenRatio) := by
    rw [Real.rpow_def_of_pos goldenRatio_pos, Real.rpow_def_of_pos hp_pos]
    congr 1
    rw [Real.logb, Real.logb]
    field_simp [hlog2_pos.ne']
  exact h2.trans_eq h3

private lemma part2_of_H1_H2 (h1 : H1) (h2 : H2) :
    ∀ c : ℝ, Real.logb 2 Real.goldenRatio < c → ∃ C : ℝ, ∀ᶠ p : ℕ in atTop,
      p.Prime → (f p : ℝ) ≤ C * (p : ℝ) ^ c := by
  intro c hc
  set c0 : ℝ := Real.logb 2 Real.goldenRatio
  have hc0_pos : 0 < c0 := logb_two_goldenRatio_pos
  have hc_pos : 0 < c := lt_trans hc0_pos hc
  set α : ℝ := c / c0
  have hα : 1 < α := (one_lt_div hc0_pos).mpr hc
  have hαc : α * c0 = c := div_mul_cancel₀ c hc0_pos.ne'
  refine ⟨5, ?_⟩
  filter_upwards [h1 α hα, h2 α hα, eventually_ge_atTop 6] with p hp1 hp2 hp6 hprime
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hpc_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ c := Real.one_le_rpow hp_ge1 hc_pos.le
  by_cases hres1 : p % 120 = 1 ∨ p % 120 = 49
  · obtain ⟨i, hi_nsq, hi_le⟩ := hp1 hprime hres1
    have hf_le : (f p : ℝ) ≤ (Nat.fib i : ℝ) := by
      exact_mod_cast f_le_of_fib_nonSquare hi_nsq
    have hpow := goldenRatio_pow_le_rpow (show 1 < p by omega) hi_le
    rw [hαc] at hpow
    have hcomb : (f p : ℝ) ≤ (p : ℝ) ^ c :=
      hf_le.trans ((fib_le_goldenRatio_pow i).trans hpow)
    linarith
  · by_cases hres2 : p % 120 = 71 ∨ p % 120 = 119
    · obtain ⟨i, hi_nsq, hi_le⟩ := hp2 hprime hres2
      have hf_le : (f p : ℝ) ≤ (Nat.fib i : ℝ) := by
        exact_mod_cast f_le_of_fib_nonSquare hi_nsq
      have hpow := goldenRatio_pow_le_rpow (show 1 < p by omega) hi_le
      rw [hαc] at hpow
      have hcomb : (f p : ℝ) ≤ (p : ℝ) ^ c :=
        hf_le.trans ((fib_le_goldenRatio_pow i).trans hpow)
      linarith
    · have hnot : ¬ (p % 120 = 1 ∨ p % 120 = 49 ∨ p % 120 = 71 ∨ p % 120 = 119) := by
        tauto
      have hle5 : (f p : ℝ) ≤ 5 := by
        exact_mod_cast f_le_five_of_not_res120 hprime (by omega) hnot
      linarith

private lemma part1_of_part2
    (hpart2 : ∀ c : ℝ, Real.logb 2 Real.goldenRatio < c → ∃ C : ℝ, ∀ᶠ p : ℕ in atTop,
      p.Prime → (f p : ℝ) ≤ C * (p : ℝ) ^ c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop,
      p.Prime → (f p : ℝ) ≤ ε * (p : ℝ) ^ ((7 : ℝ) / 10) := by
  intro ε hε
  set c : ℝ := (Real.logb 2 Real.goldenRatio + (7 : ℝ) / 10) / 2
  have hc_gt : Real.logb 2 Real.goldenRatio < c := by
    dsimp [c]; linarith [logb_two_goldenRatio_lt]
  have hc_lt : c < (7 : ℝ) / 10 := by
    dsimp [c]; linarith [logb_two_goldenRatio_lt]
  obtain ⟨C, hC⟩ := hpart2 c hc_gt
  have hδ : 0 < (7 : ℝ) / 10 - c := by linarith
  have htend : Tendsto (fun p : ℕ => (p : ℝ) ^ ((7 : ℝ) / 10 - c)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ p : ℕ in atTop, C / ε ≤ (p : ℝ) ^ ((7 : ℝ) / 10 - c) :=
    tendsto_atTop.mp htend (C / ε)
  filter_upwards [hC, hbig, eventually_ge_atTop 1] with p hpC hpbig hp1 hprime
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hC_le : C ≤ ε * (p : ℝ) ^ ((7 : ℝ) / 10 - c) := (div_le_iff₀' hε).mp hpbig
  have hmul := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hp_pos.le c)
  have hadd : (p : ℝ) ^ ((7 : ℝ) / 10 - c) * (p : ℝ) ^ c = (p : ℝ) ^ ((7 : ℝ) / 10) := by
    rw [← Real.rpow_add hp_pos]
    congr 1
    ring
  calc (f p : ℝ)
      ≤ C * (p : ℝ) ^ c := hpC hprime
    _ ≤ ε * (p : ℝ) ^ ((7 : ℝ) / 10 - c) * (p : ℝ) ^ c := hmul
    _ = ε * ((p : ℝ) ^ ((7 : ℝ) / 10 - c) * (p : ℝ) ^ c) := by ring
    _ = ε * (p : ℝ) ^ ((7 : ℝ) / 10) := by rw [hadd]

end

theorem main : H1 → H2 → ((∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in Filter.atTop,
      p.Prime → (f p : ℝ) ≤ ε * (p : ℝ) ^ ((7 : ℝ) / 10)) ∧
    (∀ c : ℝ, Real.logb 2 Real.goldenRatio < c → ∃ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop,
      p.Prime → (f p : ℝ) ≤ C * (p : ℝ) ^ c)) := by
  intro h1 h2
  have hpart2 := part2_of_H1_H2 h1 h2
  exact ⟨part1_of_part2 hpart2, hpart2⟩

end Wave18LeftToSolve.OeisA241605
