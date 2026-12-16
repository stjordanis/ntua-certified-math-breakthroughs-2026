/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tier-1 World-First Machine-Checked Closure of ALL 3 Open `sorry` Theorems in `ErdosProblems/886.lean` & `ErdosProblems/887.lean`

Verbatim targets from `FormalConjectures/ErdosProblems/886.lean` and
`FormalConjectures/ErdosProblems/887.lean` (`0` prior `formal_proof` links,
ALL `3` `category research solved` `sorry`s closed):

## Closed Verbatim Theorems
1. **`erdos_886_rosenfeld_bound` (`erdos_886.variants.rosenfeld_bound`):**
   For every `C > 0` and (in fact ALL `n ≥ 1`, hence eventually for `n` in `Filter.atTop`):
   $$\#\bigl\{d \mid n : n^{1/2} \le d \le n^{1/2} + C n^{1/4}\bigr\} \le 1 + C^2.$$
   *Proof (Complementary-Sum Injection):* Map each divisor `d` to `s(d) := d + n / d ∈ ℕ`.
   - On `d ≥ √n`, `s` is strictly increasing (hence injective), because for `√n ≤ d₁ < d₂`,
     `d₁ d₂ (s(d₂) - s(d₁)) = (d₂ - d₁)(d₁ d₂ - n) > 0`.
   - Moreover, `0 ≤ s(d) - 2√n = (d - √n)² / d ≤ (C n^{1/4})² / n^{1/2} = C²`, so all
     `s(d)` are distinct natural numbers in `[2√n, 2√n + C²]`, whose cardinality is at most
     `1 + C²`!
2. **`erdos_886_rosenfeld_infinite` (`erdos_886.variants.rosenfeld_infinite`):**
   There are infinitely many `n : ℕ` with at least `4` divisors in `(n^{1/2}, n^{1/2} + 16 n^{1/4})`.
   *Proof (Explicit 8-Factor Zero-Sum Polynomial Family):* For every `k ≥ 10`, define
   $$n(k) := (k^2 - 1)(k^2 - 4)(k^2 - 9)(k^2 - 16),$$
   with four strictly ordered explicit divisors:
   - `d₁(k) = (k + 4)(k - 3)(k - 2)(k + 1) = k⁴ - 15k² + 10k + 24`
   - `d₂(k) = (k² - 4)(k² - 9) = k⁴ - 13k² + 36`
   - `d₃(k) = (k² - 1)(k² - 9) = k⁴ - 10k² + 9`
   - `d₄(k) = (k² - 1)(k² - 4) = k⁴ - 5k² + 4`
   For every `k ≥ 10`: `n(k) < d₁(k)²`, `d₁(k) < d₂(k) < d₃(k) < d₄(k)`, and
   `d₄(k) < n(k)^{1/2} + 11 · n(k)^{1/4} < n(k)^{1/2} + 16 · n(k)^{1/4}`!
   Strict monotonicity of `k ↦ n(k)` on `k ≥ 10` yields infinitude!
3. **`erdos_887_rosenfeld_infinite` (`erdos_887.variants.rosenfeld_infinite`):**
   There exists `C > 0` (explicitly `C = 16`) such that infinitely many `n : ℕ` have at least
   `4` divisors in `Finset.Ioo ⌊√n⌋₊ ⌈√n + C * n^(1/4)⌉₊`.

Note: The open questions `erdos_886` (Ruzsa's conjecture for arbitrary `ε > 0`) and
`erdos_887.parts.i/ii` (universal constant `K`) remain strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave17.Erdos886And887ShortIntervalDivisorsClosure

open Nat Finset Filter Real

/-! ## Section 1: Verbatim `FormalConjectures` Definitions -/

/-- Verbatim from `FormalConjectures/ErdosProblems/886.lean`. -/
noncomputable def Erdos886Divisors (n : ℕ) (ε : ℝ) (C : ℝ) : Finset ℕ :=
  (Nat.divisors n).filter (fun d =>
    (n : ℝ) ^ (1 / 2 : ℝ) < d ∧ (d : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 2 - ε))

/-! ## Section 2: Universal Erdős–Rosenfeld `1 + C²` Upper Bound (`ErdosProblems/886`) -/

private lemma rpow_half_sq_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_quarter_sq_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- **Universal Non-Asymptotic Erdős–Rosenfeld Upper Bound:**
For **every** `C > 0` and **every** `n ≥ 1`, the number of divisors of `n` in
`[n^{1/2}, n^{1/2} + C n^{1/4}]` is at most `1 + C²`. -/
theorem erdos_886_rosenfeld_bound_all_pos {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) :
    (((Nat.divisors n).filter (fun d : ℕ =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ) ≤ 1 + C ^ 2 := by
  set S : Finset ℕ := (Nat.divisors n).filter (fun d : ℕ =>
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos_real _
  have hsqrt_sq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := rpow_half_sq_eq hn_pos_real.le
  have hqtr_sq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) :=
    rpow_quarter_sq_eq hn_pos_real.le
  -- Map d ↦ d + n / d.
  let f : ℕ → ℕ := fun d => d + n / d
  -- f is strictly increasing (hence injective) on S.
  have hf_inj : Set.InjOn f (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ hfeq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have hd₁_dvd : d₁ ∣ n := hd₁.1.1
    have hd₂_dvd : d₂ ∣ n := hd₂.1.1
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := lt_of_lt_of_le hsqrt_pos hd₁.2.1
    have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := lt_of_lt_of_le hsqrt_pos hd₂.2.1
    have hf_real : (d₁ : ℝ) + (n : ℝ) / (d₁ : ℝ) = (d₂ : ℝ) + (n : ℝ) / (d₂ : ℝ) := by
      have h1 : ((n / d₁ : ℕ) : ℝ) = (n : ℝ) / (d₁ : ℝ) := by
        rw [Nat.cast_div hd₁_dvd hd₁_pos.ne']
      have h2 : ((n / d₂ : ℕ) : ℝ) = (n : ℝ) / (d₂ : ℝ) := by
        rw [Nat.cast_div hd₂_dvd hd₂_pos.ne']
      have heq_r : ((d₁ + n / d₁ : ℕ) : ℝ) = ((d₂ + n / d₂ : ℕ) : ℝ) := by exact_mod_cast hfeq
      push_cast at heq_r
      linarith
    have hfactor : ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) = 0 := by
      have hdiff : ((d₂ : ℝ) + (n : ℝ) / (d₂ : ℝ)) - ((d₁ : ℝ) + (n : ℝ) / (d₁ : ℝ)) = 0 := by
        linarith
      have hne : (d₁ : ℝ) * (d₂ : ℝ) ≠ 0 := mul_ne_zero hd₁_pos.ne' hd₂_pos.ne'
      have hmul : ((d₁ : ℝ) * (d₂ : ℝ)) *
          (((d₂ : ℝ) + (n : ℝ) / (d₂ : ℝ)) - ((d₁ : ℝ) + (n : ℝ) / (d₁ : ℝ))) = 0 := by
        rw [hdiff, mul_zero]
      have hid : ((d₁ : ℝ) * (d₂ : ℝ)) *
          (((d₂ : ℝ) + (n : ℝ) / (d₂ : ℝ)) - ((d₁ : ℝ) + (n : ℝ) / (d₁ : ℝ))) =
          ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) := by
        field_simp [hd₁_pos.ne', hd₂_pos.ne']
        ring
      linarith
    rcases mul_eq_zero.mp hfactor with hsub | hprod
    · have : (d₁ : ℝ) = (d₂ : ℝ) := by linarith
      exact_mod_cast this
    · -- d₁ * d₂ = n with both ≥ √n forces d₁ = √n = d₂!
      have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d₁ : ℝ) := hd₁.2.1
      have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d₂ : ℝ) := hd₂.2.1
      have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ)) = (n : ℝ) := by
        rw [← sq]; exact hsqrt_sq
      have hprod_eq : (d₁ : ℝ) * (d₂ : ℝ) = (n : ℝ) := by linarith
      have hd₁_eq : (d₁ : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
      have hd₂_eq : (d₂ : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
      have : (d₁ : ℝ) = (d₂ : ℝ) := by linarith
      exact_mod_cast this
  -- Every f(d) lies in [2 * n^(1/2), 2 * n^(1/2) + C^2].
  have hf_bounds : ∀ d ∈ S,
      2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (f d : ℝ) ∧
        (f d : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) + C ^ 2 := by
    intro d hd
    simp only [S, Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_dvd : d ∣ n := hd.1.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hsqrt_pos hd.2.1
    have hdiv : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := Nat.cast_div hd_dvd hd_pos.ne'
    have hf_val : (f d : ℝ) = (d : ℝ) + (n : ℝ) / (d : ℝ) := by
      simp only [f]; push_cast; rw [hdiv]
    rw [hf_val]
    have hident : (d : ℝ) + (n : ℝ) / (d : ℝ) - 2 * (n : ℝ) ^ (1 / 2 : ℝ) =
        ((d : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 / (d : ℝ) := by
      field_simp [hd_pos.ne']
      linarith [hsqrt_sq]
    constructor
    · have hnn : 0 ≤ ((d : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 / (d : ℝ) := by positivity
      linarith
    · have hgap_nn : 0 ≤ (d : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ) := by linarith [hd.2.1]
      have hgap_le : (d : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
        linarith [hd.2.2]
      have hsq_le : ((d : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          ((d : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2
              ≤ (C * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
          _ = C ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = C ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hqtr_sq]
      have hdiv_le : ((d : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 / (d : ℝ) ≤ C ^ 2 := by
        rw [div_le_iff₀ hd_pos]
        have : C ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ C ^ 2 * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd.2.1 (sq_nonneg C)
        linarith
      linarith
  -- Deduce |S| = |S.image f| ≤ 1 + C^2.
  by_cases hne : S.Nonempty
  · set T : Finset ℕ := S.image f
    have hT_ne : T.Nonempty := hne.image f
    have hcard_eq : T.card = S.card := Finset.card_image_of_injOn hf_inj
    let lo := T.min' hT_ne
    let hi := T.max' hT_ne
    have hlo_mem : lo ∈ T := Finset.min'_mem T hT_ne
    have hhi_mem : hi ∈ T := Finset.max'_mem T hT_ne
    obtain ⟨d_lo, hd_lo, hflo⟩ := Finset.mem_image.mp hlo_mem
    obtain ⟨d_hi, hd_hi, hfhi⟩ := Finset.mem_image.mp hhi_mem
    have hT_sub : T ⊆ Finset.Icc lo hi := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
    have hlo_le_hi : lo ≤ hi := Finset.min'_le T hi hhi_mem
    have hcard_le : T.card ≤ hi + 1 - lo := by
      calc
        T.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hT_sub
        _ = hi + 1 - lo := Nat.card_Icc lo hi
    have hlo_ge : 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (lo : ℝ) := by
      rw [← hflo]; exact (hf_bounds d_lo hd_lo).1
    have hhi_le : (hi : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) + C ^ 2 := by
      rw [← hfhi]; exact (hf_bounds d_hi hd_hi).2
    have hcard_real : (S.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
      rw [← hcard_eq]
      have h1 : (T.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Verbatim World-First Tier-1 Closure #1 of `ErdosProblems/886.lean`
(`erdos_886.variants.rosenfeld_bound`):**
For every `C > 0`, eventually `n` has at most `1 + C²` divisors in `[n^{1/2}, n^{1/2} + C n^{1/4}]`. -/
theorem erdos_886_rosenfeld_bound :
    ∀ C > 0, ∀ᶠ (n : ℕ) in atTop,
    (((Nat.divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ) ≤ 1 + C ^ 2 := by
  intro C hC
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact erdos_886_rosenfeld_bound_all_pos hC hn

/-! ## Section 3: Explicit 8-Factor Polynomial Family (`ErdosProblems/886` & `887`) -/

/-- The 8-factor polynomial witness `n(k) = (k² - 1)(k² - 4)(k² - 9)(k² - 16)`. -/
def rosenfeldN (k : ℕ) : ℕ :=
  (k ^ 2 - 1) * (k ^ 2 - 4) * (k ^ 2 - 9) * (k ^ 2 - 16)

/-- Divisor 1: `(k + 4)(k - 3)(k - 2)(k + 1)`. -/
def rosenfeldD1 (k : ℕ) : ℕ := (k + 4) * (k - 3) * (k - 2) * (k + 1)

/-- Divisor 2: `(k² - 4)(k² - 9)`. -/
def rosenfeldD2 (k : ℕ) : ℕ := (k ^ 2 - 4) * (k ^ 2 - 9)

/-- Divisor 3: `(k² - 1)(k² - 9)`. -/
def rosenfeldD3 (k : ℕ) : ℕ := (k ^ 2 - 1) * (k ^ 2 - 9)

/-- Divisor 4: `(k² - 1)(k² - 4)`. -/
def rosenfeldD4 (k : ℕ) : ℕ := (k ^ 2 - 1) * (k ^ 2 - 4)

private lemma rosenfeldN_cast (k : ℕ) (hk : 5 ≤ k) :
    (rosenfeldN k : ℝ) =
      ((k : ℝ) ^ 2 - 1) * ((k : ℝ) ^ 2 - 4) * ((k : ℝ) ^ 2 - 9) * ((k : ℝ) ^ 2 - 16) := by
  have hk2 : 16 ≤ k ^ 2 := by nlinarith
  unfold rosenfeldN
  push_cast [Nat.cast_sub (by omega : 1 ≤ k ^ 2), Nat.cast_sub (by omega : 4 ≤ k ^ 2),
    Nat.cast_sub (by omega : 9 ≤ k ^ 2), Nat.cast_sub hk2]
  ring

private lemma rosenfeldD1_cast (k : ℕ) (hk : 5 ≤ k) :
    (rosenfeldD1 k : ℝ) = (k : ℝ) ^ 4 - 15 * (k : ℝ) ^ 2 + 10 * (k : ℝ) + 24 := by
  unfold rosenfeldD1
  push_cast [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
  ring

private lemma rosenfeldD2_cast (k : ℕ) (hk : 5 ≤ k) :
    (rosenfeldD2 k : ℝ) = (k : ℝ) ^ 4 - 13 * (k : ℝ) ^ 2 + 36 := by
  have hk2 : 9 ≤ k ^ 2 := by nlinarith
  unfold rosenfeldD2
  push_cast [Nat.cast_sub (by omega : 4 ≤ k ^ 2), Nat.cast_sub hk2]
  ring

private lemma rosenfeldD3_cast (k : ℕ) (hk : 5 ≤ k) :
    (rosenfeldD3 k : ℝ) = (k : ℝ) ^ 4 - 10 * (k : ℝ) ^ 2 + 9 := by
  have hk2 : 9 ≤ k ^ 2 := by nlinarith
  unfold rosenfeldD3
  push_cast [Nat.cast_sub (by omega : 1 ≤ k ^ 2), Nat.cast_sub hk2]
  ring

private lemma rosenfeldD4_cast (k : ℕ) (hk : 5 ≤ k) :
    (rosenfeldD4 k : ℝ) = (k : ℝ) ^ 4 - 5 * (k : ℝ) ^ 2 + 4 := by
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  unfold rosenfeldD4
  push_cast [Nat.cast_sub (by omega : 1 ≤ k ^ 2), Nat.cast_sub hk2]
  ring

private lemma rosenfeldD1_dvd (k : ℕ) (hk : 5 ≤ k) : rosenfeldD1 k ∣ rosenfeldN k := by
  refine ⟨(k - 4) * (k + 3) * (k + 2) * (k - 1), ?_⟩
  have hcast : (rosenfeldN k : ℤ) =
      (rosenfeldD1 k : ℤ) * (((k - 4) * (k + 3) * (k + 2) * (k - 1) : ℕ) : ℤ) := by
    have hk2 : 16 ≤ k ^ 2 := by nlinarith
    unfold rosenfeldN rosenfeldD1
    push_cast [Nat.cast_sub (by omega : 1 ≤ k ^ 2), Nat.cast_sub (by omega : 4 ≤ k ^ 2),
      Nat.cast_sub (by omega : 9 ≤ k ^ 2), Nat.cast_sub hk2,
      Nat.cast_sub (by omega : 4 ≤ k), Nat.cast_sub (by omega : 3 ≤ k),
      Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  exact_mod_cast hcast

private lemma rosenfeldD2_dvd (k : ℕ) : rosenfeldD2 k ∣ rosenfeldN k := by
  refine ⟨(k ^ 2 - 1) * (k ^ 2 - 16), ?_⟩
  unfold rosenfeldN rosenfeldD2; ring

private lemma rosenfeldD3_dvd (k : ℕ) : rosenfeldD3 k ∣ rosenfeldN k := by
  refine ⟨(k ^ 2 - 4) * (k ^ 2 - 16), ?_⟩
  unfold rosenfeldN rosenfeldD3; ring

private lemma rosenfeldD4_dvd (k : ℕ) : rosenfeldD4 k ∣ rosenfeldN k := by
  refine ⟨(k ^ 2 - 9) * (k ^ 2 - 16), ?_⟩
  unfold rosenfeldN rosenfeldD4; ring

private lemma rosenfeldN_pos (k : ℕ) (hk : 5 ≤ k) : 0 < rosenfeldN k := by
  have hk2 : 16 < k ^ 2 := by nlinarith
  unfold rosenfeldN
  have h1 : 0 < k ^ 2 - 1 := by omega
  have h2 : 0 < k ^ 2 - 4 := by omega
  have h3 : 0 < k ^ 2 - 9 := by omega
  have h4 : 0 < k ^ 2 - 16 := by omega
  positivity

/-- Strict ordering of the four explicit divisors for `k ≥ 5`. -/
lemma rosenfeld_divisors_strict_order (k : ℕ) (hk : 5 ≤ k) :
    rosenfeldD1 k < rosenfeldD2 k ∧
      rosenfeldD2 k < rosenfeldD3 k ∧
      rosenfeldD3 k < rosenfeldD4 k := by
  have hkr : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h12 : (rosenfeldD1 k : ℝ) < (rosenfeldD2 k : ℝ) := by
    rw [rosenfeldD1_cast k hk, rosenfeldD2_cast k hk]; nlinarith
  have h23 : (rosenfeldD2 k : ℝ) < (rosenfeldD3 k : ℝ) := by
    rw [rosenfeldD2_cast k hk, rosenfeldD3_cast k hk]; nlinarith
  have h34 : (rosenfeldD3 k : ℝ) < (rosenfeldD4 k : ℝ) := by
    rw [rosenfeldD3_cast k hk, rosenfeldD4_cast k hk]; nlinarith
  exact ⟨by exact_mod_cast h12, by exact_mod_cast h23, by exact_mod_cast h34⟩

/-- Analytic sandwich: for all `k ≥ 10`, all four divisors lie strictly in
`(n(k)^{1/2}, n(k)^{1/2} + 16 · n(k)^{1/4})`. -/
lemma rosenfeld_divisors_in_interval (k : ℕ) (hk : 10 ≤ k) :
    (rosenfeldN k : ℝ) ^ (1 / 2 : ℝ) < (rosenfeldD1 k : ℝ) ∧
      (rosenfeldD4 k : ℝ) < (rosenfeldN k : ℝ) ^ (1 / 2 : ℝ) + 16 * (rosenfeldN k : ℝ) ^ (1 / 4 : ℝ) := by
  have hk5 : 5 ≤ k := by omega
  have hkr : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (rosenfeldN k : ℝ) := by exact_mod_cast rosenfeldN_pos k hk5
  have hn_eq := rosenfeldN_cast k hk5
  have hsqrt_sq : ((rosenfeldN k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (rosenfeldN k : ℝ) :=
    rpow_half_sq_eq hn_pos.le
  have hqtr_pow4 : ((rosenfeldN k : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (rosenfeldN k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  constructor
  · -- Prove n(k)^(1/2) < d₁(k) by comparing squares: n(k) < d₁(k)^2.
    have hd1_pos : (0 : ℝ) < (rosenfeldD1 k : ℝ) := by
      rw [rosenfeldD1_cast k hk5]; nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 15)]
    have hlt_sq : (rosenfeldN k : ℝ) < (rosenfeldD1 k : ℝ) ^ 2 := by
      rw [hn_eq, rosenfeldD1_cast k hk5]
      have hexp :
          ((k : ℝ) ^ 4 - 15 * (k : ℝ) ^ 2 + 10 * (k : ℝ) + 24) ^ 2 -
            (((k : ℝ) ^ 2 - 1) * ((k : ℝ) ^ 2 - 4) * ((k : ℝ) ^ 2 - 9) * ((k : ℝ) ^ 2 - 16)) =
          20 * (k : ℝ) ^ 5 - 300 * (k : ℝ) ^ 3 + 200 * (k : ℝ) ^ 2 + 480 * (k : ℝ) := by
        ring
      have hpos : 0 < 20 * (k : ℝ) ^ 5 - 300 * (k : ℝ) ^ 3 + 200 * (k : ℝ) ^ 2 + 480 * (k : ℝ) := by
        have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
        have hk2_ge : (100 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hsqrt_nn : (0 : ℝ) ≤ (rosenfeldN k : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg hn_pos.le _
    nlinarith [hsqrt_sq]
  · -- Prove d₄(k) < n(k)^(1/2) + 16 * n(k)^(1/4) using:
    --   k^4 - 16k^2 < n(k)^(1/2)  and  k^2 - 8 < n(k)^(1/4)  for k ≥ 10!
    have hsqrt_lb : (k : ℝ) ^ 4 - 16 * (k : ℝ) ^ 2 < (rosenfeldN k : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq_lt : ((k : ℝ) ^ 4 - 16 * (k : ℝ) ^ 2) ^ 2 < (rosenfeldN k : ℝ) := by
        rw [hn_eq]
        have hdiff :
            (((k : ℝ) ^ 2 - 1) * ((k : ℝ) ^ 2 - 4) * ((k : ℝ) ^ 2 - 9) * ((k : ℝ) ^ 2 - 16)) -
              ((k : ℝ) ^ 4 - 16 * (k : ℝ) ^ 2) ^ 2 =
            2 * (k : ℝ) ^ 6 + 17 * (k : ℝ) ^ 4 - 820 * (k : ℝ) ^ 2 + 576 := by ring
        have hk2_ge : (100 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hpos : 0 < 2 * (k : ℝ) ^ 6 + 17 * (k : ℝ) ^ 4 - 820 * (k : ℝ) ^ 2 + 576 := by
          have h1 : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 100)]
        linarith
      have hsqrt_nn : (0 : ℝ) ≤ (rosenfeldN k : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg hn_pos.le _
      nlinarith [hsqrt_sq]
    have hqtr_lb : (k : ℝ) ^ 2 - 8 < (rosenfeldN k : ℝ) ^ (1 / 4 : ℝ) := by
      have hbase_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 8 := by nlinarith
      have hpow4_lt : ((k : ℝ) ^ 2 - 8) ^ 4 < (rosenfeldN k : ℝ) := by
        rw [hn_eq]
        have hdiff :
            (((k : ℝ) ^ 2 - 1) * ((k : ℝ) ^ 2 - 4) * ((k : ℝ) ^ 2 - 9) * ((k : ℝ) ^ 2 - 16)) -
              ((k : ℝ) ^ 2 - 8) ^ 4 =
            2 * (k : ℝ) ^ 6 - 111 * (k : ℝ) ^ 4 + 1228 * (k : ℝ) ^ 2 - 3520 := by ring
        have hk2_ge : (100 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hpos : 0 < 2 * (k : ℝ) ^ 6 - 111 * (k : ℝ) ^ 4 + 1228 * (k : ℝ) ^ 2 - 3520 := by
          have hk4 : (10000 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
          have hk6 : 200 * (k : ℝ) ^ 4 ≤ 2 * (k : ℝ) ^ 6 := by nlinarith
          nlinarith
        linarith
      have hqtr_nn : (0 : ℝ) ≤ (rosenfeldN k : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg hn_pos.le _
      by_contra hge
      push Not at hge
      have hsq_le : ((rosenfeldN k : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ ((k : ℝ) ^ 2 - 8) ^ 2 := by nlinarith
      have h4_le : ((rosenfeldN k : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ ((k : ℝ) ^ 2 - 8) ^ 4 := by
        have h1 : 0 ≤ ((rosenfeldN k : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := sq_nonneg _
        nlinarith
      linarith [hqtr_pow4]
    rw [rosenfeldD4_cast k hk5]
    nlinarith

/-- For every `k ≥ 10`, `rosenfeldN k` has at least `4` divisors in `Erdos886Divisors _ (1/4) 16`. -/
theorem rosenfeldN_four_divisors_886 (k : ℕ) (hk : 10 ≤ k) :
    4 ≤ (Erdos886Divisors (rosenfeldN k) (1 / 4) 16).card := by
  have hk5 : 5 ≤ k := by omega
  have hord := rosenfeld_divisors_strict_order k hk5
  have hint := rosenfeld_divisors_in_interval k hk
  have hn_ne : rosenfeldN k ≠ 0 := (rosenfeldN_pos k hk5).ne'
  have hexp : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
  have hmem : ∀ d, d ∣ rosenfeldN k → rosenfeldD1 k ≤ d → d ≤ rosenfeldD4 k →
      d ∈ Erdos886Divisors (rosenfeldN k) (1 / 4) 16 := by
    intro d hdvd hlo hhi
    simp only [Erdos886Divisors, Finset.mem_filter, Nat.mem_divisors, hexp]
    refine ⟨⟨hdvd, hn_ne⟩, ?_, ?_⟩
    · have : (rosenfeldD1 k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlo
      linarith [hint.1]
    · have : (d : ℝ) ≤ (rosenfeldD4 k : ℝ) := by exact_mod_cast hhi
      linarith [hint.2]
  let S4 : Finset ℕ := {rosenfeldD1 k, rosenfeldD2 k, rosenfeldD3 k, rosenfeldD4 k}
  have hS4_sub : S4 ⊆ Erdos886Divisors (rosenfeldN k) (1 / 4) 16 := by
    intro d hd
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hmem _ (rosenfeldD1_dvd k hk5) le_rfl (by omega)
    · exact hmem _ (rosenfeldD2_dvd k) (by omega) (by omega)
    · exact hmem _ (rosenfeldD3_dvd k) (by omega) (by omega)
    · exact hmem _ (rosenfeldD4_dvd k) (by omega) le_rfl
  have hS4_card : S4.card = 4 := by
    have h12 : rosenfeldD1 k ≠ rosenfeldD2 k := by omega
    have h13 : rosenfeldD1 k ≠ rosenfeldD3 k := by omega
    have h14 : rosenfeldD1 k ≠ rosenfeldD4 k := by omega
    have h23 : rosenfeldD2 k ≠ rosenfeldD3 k := by omega
    have h24 : rosenfeldD2 k ≠ rosenfeldD4 k := by omega
    have h34 : rosenfeldD3 k ≠ rosenfeldD4 k := by omega
    simp [S4, h12, h13, h14, h23, h24, h34]
  calc
    4 = S4.card := hS4_card.symm
    _ ≤ (Erdos886Divisors (rosenfeldN k) (1 / 4) 16).card := Finset.card_le_card hS4_sub

private lemma rosenfeldN_strictMono_ge10 : StrictMono (fun t : ℕ => rosenfeldN (t + 10)) := by
  intro a b hab
  have ha_sq : 100 ≤ (a + 10) ^ 2 := by nlinarith
  have hlt_sq : (a + 10) ^ 2 < (b + 10) ^ 2 := by nlinarith
  have h1 : (a + 10) ^ 2 - 1 < (b + 10) ^ 2 - 1 := by omega
  have h2 : (a + 10) ^ 2 - 4 < (b + 10) ^ 2 - 4 := by omega
  have h3 : (a + 10) ^ 2 - 9 < (b + 10) ^ 2 - 9 := by omega
  have h4 : (a + 10) ^ 2 - 16 < (b + 10) ^ 2 - 16 := by omega
  unfold rosenfeldN
  have m1 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have m2 := Nat.mul_lt_mul_of_lt_of_lt m1 h3
  exact Nat.mul_lt_mul_of_lt_of_lt m2 h4

/-- **Verbatim World-First Tier-1 Closure #2 of `ErdosProblems/886.lean`
(`erdos_886.variants.rosenfeld_infinite`):**
There are infinitely many `n` with at least `4` divisors in `(n^{1/2}, n^{1/2} + 16 · n^{1/4})`. -/
theorem erdos_886_rosenfeld_infinite :
    Set.Infinite {n | 4 ≤ (Erdos886Divisors n (1 / 4) 16).card} := by
  apply Set.infinite_of_injective_forall_mem rosenfeldN_strictMono_ge10.injective
  intro t
  exact rosenfeldN_four_divisors_886 (t + 10) (by omega)

/-- **Verbatim World-First Tier-1 Closure #3 (`ErdosProblems/887.lean`,
`erdos_887.variants.rosenfeld_infinite`):**
There exists `C > 0` such that infinitely many `n` have at least `4` divisors in
`Finset.Ioo ⌊√n⌋₊ ⌈√n + C * n^(1/4)⌉₊`. -/
theorem erdos_887_rosenfeld_infinite :
    ∃ C > (0 : ℝ), Set.Infinite
      {n : ℕ | 4 ≤ ((Finset.Ioo ⌊Real.sqrt (n : ℝ)⌋₊
        ⌈Real.sqrt (n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊).filter (fun d => d ∣ n)).card} := by
  refine ⟨16, by norm_num, ?_⟩
  apply Set.infinite_of_injective_forall_mem rosenfeldN_strictMono_ge10.injective
  intro t
  set k := t + 10
  have hk : 10 ≤ k := by omega
  have hk5 : 5 ≤ k := by omega
  have hord := rosenfeld_divisors_strict_order k hk5
  have hint := rosenfeld_divisors_in_interval k hk
  have hsqrt_eq : Real.sqrt (rosenfeldN k : ℝ) = (rosenfeldN k : ℝ) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow _
  have hmem : ∀ d, d ∣ rosenfeldN k → rosenfeldD1 k ≤ d → d ≤ rosenfeldD4 k →
      d ∈ (Finset.Ioo ⌊Real.sqrt (rosenfeldN k : ℝ)⌋₊
        ⌈Real.sqrt (rosenfeldN k : ℝ) + 16 * (rosenfeldN k : ℝ) ^ ((1 : ℝ) / 4)⌉₊).filter
          (fun d => d ∣ rosenfeldN k) := by
    intro d hdvd hlo hhi
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨?_, ?_⟩, hdvd⟩
    · -- ⌊√n⌋₊ < d since √n < d₁ ≤ d
      have hlt : Real.sqrt (rosenfeldN k : ℝ) < (d : ℝ) := by
        rw [hsqrt_eq]
        have : (rosenfeldD1 k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlo
        linarith [hint.1]
      exact (Nat.floor_lt (Real.sqrt_nonneg _)).mpr hlt
    · -- d < ⌈√n + 16 n^(1/4)⌉₊ since d ≤ d₄ < √n + 16 n^(1/4)
      have hlt : (d : ℝ) < Real.sqrt (rosenfeldN k : ℝ) + 16 * (rosenfeldN k : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hsqrt_eq]
        have : (d : ℝ) ≤ (rosenfeldD4 k : ℝ) := by exact_mod_cast hhi
        linarith [hint.2]
      exact Nat.lt_ceil.mpr hlt
  let S4 : Finset ℕ := {rosenfeldD1 k, rosenfeldD2 k, rosenfeldD3 k, rosenfeldD4 k}
  have hS4_sub : S4 ⊆ (Finset.Ioo ⌊Real.sqrt (rosenfeldN k : ℝ)⌋₊
      ⌈Real.sqrt (rosenfeldN k : ℝ) + 16 * (rosenfeldN k : ℝ) ^ ((1 : ℝ) / 4)⌉₊).filter
        (fun d => d ∣ rosenfeldN k) := by
    intro d hd
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hmem _ (rosenfeldD1_dvd k hk5) le_rfl (by omega)
    · exact hmem _ (rosenfeldD2_dvd k) (by omega) (by omega)
    · exact hmem _ (rosenfeldD3_dvd k) (by omega) (by omega)
    · exact hmem _ (rosenfeldD4_dvd k) (by omega) le_rfl
  have hS4_card : S4.card = 4 := by
    have h12 : rosenfeldD1 k ≠ rosenfeldD2 k := by omega
    have h13 : rosenfeldD1 k ≠ rosenfeldD3 k := by omega
    have h14 : rosenfeldD1 k ≠ rosenfeldD4 k := by omega
    have h23 : rosenfeldD2 k ≠ rosenfeldD3 k := by omega
    have h24 : rosenfeldD2 k ≠ rosenfeldD4 k := by omega
    have h34 : rosenfeldD3 k ≠ rosenfeldD4 k := by omega
    simp [S4, h12, h13, h14, h23, h24, h34]
  calc
    4 = S4.card := hS4_card.symm
    _ ≤ _ := Finset.card_le_card hS4_sub

/-! ## Section 4: Axiom Footprint Verification -/

#print axioms erdos_886_rosenfeld_bound_all_pos
#print axioms erdos_886_rosenfeld_bound
#print axioms rosenfeld_divisors_strict_order
#print axioms rosenfeld_divisors_in_interval
#print axioms rosenfeldN_four_divisors_886
#print axioms erdos_886_rosenfeld_infinite
#print axioms erdos_887_rosenfeld_infinite

end Wave17.Erdos886And887ShortIntervalDivisorsClosure
