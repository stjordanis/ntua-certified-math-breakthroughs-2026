import OMAStatements.S_oeis_a347009
import Mathlib

namespace OMA.R_oeis_a347009_R1

open scoped BigOperators

private lemma log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · fun_prop
    · refine Real.continuousOn_log.comp (by fun_prop) (fun t ht => ?_)
      have ht0 : 0 ≤ t := ht
      exact ne_of_gt (by linarith)
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have ht1 : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h := ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 3)
      exact h.congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have hlog := hlin.log ht1.ne'
      simpa only [zero_add, one_div] using hlog
    have hdf : HasDerivAt f ((1 - t + t ^ 2) - 1 / (1 + t)) t := hd1.sub hd2
    rw [hdf.deriv]
    have hEq : (1 - t + t ^ 2) - 1 / (1 + t) = t ^ 3 / (1 + t) := by
      field_simp [ht1.ne']
      ring
    rw [hEq]
    positivity
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        have ht1 : 0 < 1 + t := by linarith
        refine DifferentiableAt.differentiableWithinAt ?_
        refine DifferentiableAt.sub (by fun_prop) ?_
        exact ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log ht1.ne')
      hderiv
  have h0x : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, add_zero, Real.log_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_div] at h0x
  linarith

private lemma log_one_add_ge_quartic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  have hcont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine Real.continuousOn_log.comp (by fun_prop) (fun t ht => ?_)
    have ht0 : 0 ≤ t := ht
    exact ne_of_gt (by linarith)
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have ht1 : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have hlog := hlin.log ht1.ne'
      simpa only [zero_add, one_div] using hlog
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
        (1 - t + t ^ 2 - t ^ 3) t := by
      have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)
      exact h.congr_deriv (by norm_num)
    have hdg : HasDerivAt g (1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3)) t := hd1.sub hd2
    rw [hdg.deriv]
    have hEq : 1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3) = t ^ 4 / (1 + t) := by
      field_simp [ht1.ne']
      ring
    rw [hEq]
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        have ht1 : 0 < 1 + t := by linarith
        refine DifferentiableAt.differentiableWithinAt ?_
        refine DifferentiableAt.sub ?_ (by fun_prop)
        exact ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log ht1.ne')
      hderiv
  have h0x : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero] at h0x
  linarith

private lemma log_stirlingSeq_tendsto :
    Filter.Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
  (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi

private lemma log_stirlingSeq_sub_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hstep : ∀ M : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)) ≤
        1 / (12 * (n : ℝ)) := by
    intro M
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (n + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((n + k : ℕ) : ℝ))
    have hsum : ∀ k ∈ Finset.range M, f k - f (k + 1) ≤ g k - g (k + 1) := by
      intro k _
      have h1 := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hpos1 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + k : ℕ) : ℝ) + 1 := by positivity
      have hEq : (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) =
          g k - g (k + 1) := by
        simp only [g]
        push_cast
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [hEq] at h1
      simpa only [f, Nat.add_assoc] using h1
    have htele := Finset.sum_le_sum hsum
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at htele
    have hgM : 0 ≤ g M := by simp only [g]; positivity
    simp only [f, g, add_zero] at htele
    linarith
  have htend :
      Filter.Tendsto
        (fun M : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)))
        Filter.atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have hshift :
        Filter.Tendsto (fun M : ℕ => Real.log (Stirling.stirlingSeq (n + M)))
          Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
      have h := log_stirlingSeq_tendsto.comp (Filter.tendsto_add_atTop_nat n)
      simpa [Function.comp_def, Nat.add_comm] using h
    exact tendsto_const_nhds.sub hshift
  exact le_of_tendsto htend (Filter.Eventually.of_forall hstep)

private lemma log_stirlingSeq_sdiff_ge (n : ℕ) (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) * ((n : ℝ) + 1)) -
        (1 / (120 * (n : ℝ) ^ 3) - 1 / (120 * ((n : ℝ) + 1) ^ 3)) ≤
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx : 1 ≤ x := by simp only [x]; exact_mod_cast (by omega : 1 ≤ m + 1)
  have hxpos : 0 < x := by linarith
  set r : ℝ := (1 / (2 * x + 1)) ^ 2
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt : r < 1 := by
    have h2 : (1 : ℝ) < 2 * x + 1 := by linarith
    have hdiv : 1 / (2 * x + 1) < 1 := (div_lt_one (by linarith)).mpr h2
    have hpos : 0 ≤ 1 / (2 * x + 1) := by positivity
    nlinarith
  have h1mr : 1 - r = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
    simp only [r]
    have hden : (2 * x + 1) ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hsum_main : HasSum (fun j : ℕ => (1 : ℝ) / (2 * ↑(j + 1) + 1) * r ^ (j + 1))
      (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2))) := by
    simpa [x, r] using Stirling.log_stirlingSeq_sdiff_hasSum m
  have hsum_geo : HasSum (fun j : ℕ => (1 / 3 : ℝ) * r ^ (j + 1))
      (1 / (12 * x * (x + 1))) := by
    have h0 := (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left ((1 / 3 : ℝ) * r)
    have hval : (1 / 3 : ℝ) * r * (1 - r)⁻¹ = 1 / (12 * x * (x + 1)) := by
      rw [h1mr]
      simp only [r]
      have h2x : (2 * x + 1) ≠ 0 := by linarith
      have hx1 : (x + 1) ≠ 0 := by linarith
      field_simp [h2x, hxpos.ne', hx1]
      ring
    rw [hval] at h0
    refine h0.congr_fun (fun j => ?_)
    rw [pow_succ']
    ring
  have hsum_diff :
      HasSum (fun j : ℕ => ((1 / 3 : ℝ) - 1 / (2 * ↑(j + 1) + 1)) * r ^ (j + 1))
        (1 / (12 * x * (x + 1)) -
          (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)))) := by
    have hs := hsum_geo.sub hsum_main
    refine hs.congr_fun (fun j => ?_)
    ring
  have hsum_tail : HasSum (fun j : ℕ => if j = 0 then (0 : ℝ) else (1 / 3 : ℝ) * r ^ (j + 1))
      (1 / (12 * x * (x + 1) * (2 * x + 1) ^ 2)) := by
    have h0 := (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left ((1 / 3 : ℝ) * r ^ 2)
    have hval : (1 / 3 : ℝ) * r ^ 2 * (1 - r)⁻¹ = 1 / (12 * x * (x + 1) * (2 * x + 1) ^ 2) := by
      rw [h1mr]
      simp only [r]
      have h2x : (2 * x + 1) ≠ 0 := by linarith
      have hx1 : (x + 1) ≠ 0 := by linarith
      field_simp [h2x, hxpos.ne', hx1]
      ring
    rw [hval] at h0
    have hshift :
        HasSum (fun j : ℕ => (if j = 0 then (0 : ℝ) else (1 / 3 : ℝ) * r ^ (j + 1)))
          (0 + 1 / (12 * x * (x + 1) * (2 * x + 1) ^ 2)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, zero_add, sub_zero]
      refine h0.congr_fun (fun k => ?_)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]
      ring
    simpa only [zero_add] using hshift
  have hle_diff :
      1 / (12 * x * (x + 1)) -
          (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2))) ≤
        1 / (12 * x * (x + 1) * (2 * x + 1) ^ 2) := by
    refine hasSum_le (fun j => ?_) hsum_diff hsum_tail
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, ↓reduceIte]
      have h3 : (1 / 3 : ℝ) - 1 / (2 * 1 + 1) = 0 := by norm_num
      rw [h3, zero_mul]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hpos1 : (0 : ℝ) ≤ 1 / (2 * ↑(k + 1 + 1) + 1) := by positivity
      have hrp : 0 ≤ r ^ (k + 1 + 1) := pow_nonneg hr_nonneg _
      nlinarith
  have halg : 1 / (12 * x * (x + 1) * (2 * x + 1) ^ 2) ≤
      1 / (120 * x ^ 3) - 1 / (120 * (x + 1) ^ 3) := by
    have hden1 : 0 < 12 * x * (x + 1) * (2 * x + 1) ^ 2 := by positivity
    have hden2 : 0 < 120 * x ^ 3 * (x + 1) ^ 3 := by positivity
    have hsub : 1 / (120 * x ^ 3) - 1 / (120 * (x + 1) ^ 3) =
        (3 * x ^ 2 + 3 * x + 1) / (120 * x ^ 3 * (x + 1) ^ 3) := by
      have hx1 : (x + 1) ≠ 0 := by linarith
      field_simp [hxpos.ne', hx1]
      ring
    rw [hsub, div_le_div_iff₀ hden1 hden2]
    have hdiff_poly :
        (3 * x ^ 2 + 3 * x + 1) * (12 * x * (x + 1) * (2 * x + 1) ^ 2) -
          1 * (120 * x ^ 3 * (x + 1) ^ 3) =
        12 * x * (x + 1) * (2 * x ^ 4 + 4 * x ^ 3 + 9 * x ^ 2 + 7 * x + 1) := by ring
    have hpos_poly : 0 ≤ 12 * x * (x + 1) * (2 * x ^ 4 + 4 * x ^ 3 + 9 * x ^ 2 + 7 * x + 1) := by
      positivity
    linarith
  linarith

private lemma log_stirlingSeq_sub_ge (n : ℕ) (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ)) - 1 / (120 * (n : ℝ) ^ 3) ≤
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  have hstep : ∀ M : ℕ,
      (1 / (12 * (n : ℝ)) - 1 / (12 * ((n + M : ℕ) : ℝ))) -
          (1 / (120 * (n : ℝ) ^ 3) - 1 / (120 * ((n + M : ℕ) : ℝ) ^ 3)) ≤
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)) := by
    intro M
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (n + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((n + k : ℕ) : ℝ)) - 1 / (120 * ((n + k : ℕ) : ℝ) ^ 3)
    have hsum : ∀ k ∈ Finset.range M, g k - g (k + 1) ≤ f k - f (k + 1) := by
      intro k _
      have h1 := log_stirlingSeq_sdiff_ge (n + k) (by omega)
      have hpos1 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + k : ℕ) : ℝ) + 1 := by positivity
      have hEq :
          1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) -
            (1 / (120 * ((n + k : ℕ) : ℝ) ^ 3) - 1 / (120 * (((n + k : ℕ) : ℝ) + 1) ^ 3)) =
          g k - g (k + 1) := by
        simp only [g]
        push_cast
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [hEq] at h1
      simpa only [f, Nat.add_assoc] using h1
    have htele := Finset.sum_le_sum hsum
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at htele
    simp only [f, g, add_zero] at htele
    linarith
  have htend_lhs :
      Filter.Tendsto
        (fun M : ℕ =>
          (1 / (12 * (n : ℝ)) - 1 / (12 * ((n + M : ℕ) : ℝ))) -
            (1 / (120 * (n : ℝ) ^ 3) - 1 / (120 * ((n + M : ℕ) : ℝ) ^ 3)))
        Filter.atTop (nhds (1 / (12 * (n : ℝ)) - 1 / (120 * (n : ℝ) ^ 3))) := by
    have hinv : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / ((n + M : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat n)
      simpa [Function.comp_def, Nat.add_comm] using h
    have h1 : Filter.Tendsto (fun M : ℕ => 1 / (12 * ((n + M : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have h := hinv.const_mul (1 / 12 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have h3 : Filter.Tendsto (fun M : ℕ => 1 / (120 * ((n + M : ℕ) : ℝ) ^ 3))
        Filter.atTop (nhds 0) := by
      have h := ((hinv.pow 3).const_mul (1 / 120 : ℝ))
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have ht := (tendsto_const_nhds (x := (1 : ℝ) / (12 * (n : ℝ))).sub h1).sub
      (tendsto_const_nhds (x := (1 : ℝ) / (120 * (n : ℝ) ^ 3)).sub h3)
    simpa only [sub_zero] using ht
  have htend_rhs :
      Filter.Tendsto
        (fun M : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)))
        Filter.atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have hshift :
        Filter.Tendsto (fun M : ℕ => Real.log (Stirling.stirlingSeq (n + M)))
          Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
      have h := log_stirlingSeq_tendsto.comp (Filter.tendsto_add_atTop_nat n)
      simpa [Function.comp_def, Nat.add_comm] using h
    exact tendsto_const_nhds.sub hshift
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hstep)

private lemma log_stirlingSeq_sub_eq (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) =
      Real.log (n.factorial : ℝ) -
        (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Stirling.log_stirlingSeq_formula n, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) hnR.ne', Real.log_mul (by norm_num) Real.pi_pos.ne',
    Real.log_div hnR.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma exp_tail_ratio_bounds (n : ℕ) :
    let x : ℝ := (n : ℝ)
    let uLo : ℝ := 1 / (x + 2) + 1 / ((x + 2) * (x + 3)) +
      1 / ((x + 2) * (x + 3) * (x + 4))
    let uHi : ℝ := uLo + 1 / ((x + 2) * (x + 3) * (x + 4) ^ 2)
    (1 + uLo) / ((n + 1).factorial : ℝ) <
        Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ) ∧
      Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ) ≤
        (1 + uHi) / ((n + 1).factorial : ℝ) := by
  intro x uLo uHi
  have hhas : HasSum (fun k : ℕ => (1 : ℝ) / (k.factorial : ℝ)) (Real.exp 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)
    simpa [Real.exp_eq_exp_ℝ] using h
  have hsumm : Summable (fun k : ℕ => (1 : ℝ) / (k.factorial : ℝ)) := hhas.summable
  have hsplit := hsumm.sum_add_tsum_nat_add (n + 1)
  rw [hhas.tsum_eq] at hsplit
  have hdiff :
      Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ) =
        ∑' j : ℕ, (1 : ℝ) / ((n + 1 + j).factorial : ℝ) := by
    have hcomm : ∀ j : ℕ, j + (n + 1) = n + 1 + j := fun j => Nat.add_comm j (n + 1)
    simp_rw [hcomm] at hsplit
    linarith
  rw [hdiff]
  have htsumm : Summable (fun j : ℕ => (1 : ℝ) / ((n + 1 + j).factorial : ℝ)) := by
    have h := (summable_nat_add_iff (n + 1)).mpr hsumm
    simpa [Nat.add_comm] using h
  have hsplit4 := htsumm.sum_add_tsum_nat_add 4
  have hsum4 :
      ∑ j ∈ Finset.range 4, (1 : ℝ) / ((n + 1 + j).factorial : ℝ) =
        (1 + uLo) / ((n + 1).factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : (n + 1 + 1).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have h2 : (n + 1 + 2).factorial = (n + 3) * ((n + 2) * (n + 1).factorial) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ,
        show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]
    have h3 : (n + 1 + 3).factorial = (n + 4) * ((n + 3) * ((n + 2) * (n + 1).factorial)) := by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.factorial_succ,
        show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
        show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]
    rw [show n + 1 + 0 = n + 1 by omega, h1, h2, h3]
    simp only [uLo, x]
    push_cast
    have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hx2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hx3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    have hx4 : ((n : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hf, hx2, hx3, hx4]
    ring
  have htail_summ : Summable (fun j : ℕ => (1 : ℝ) / ((n + 1 + (j + 4)).factorial : ℝ)) :=
    (summable_nat_add_iff 4).mpr htsumm
  have htail_pos : 0 < ∑' j : ℕ, (1 : ℝ) / ((n + 1 + (j + 4)).factorial : ℝ) := by
    have hterm0 : (0 : ℝ) < (1 : ℝ) / ((n + 1 + (0 + 4)).factorial : ℝ) := by positivity
    have hle := htail_summ.le_tsum 0 (fun j _ => by positivity)
    linarith
  constructor
  · rw [← hsplit4, hsum4]
    linarith
  · have hterm_le : ∀ j : ℕ,
        (1 : ℝ) / ((n + 1 + (j + 4)).factorial : ℝ) ≤
          ((1 : ℝ) / ((n + 5).factorial : ℝ)) * ((1 : ℝ) / ((n : ℝ) + 5)) ^ j := by
      intro j
      induction j with
      | zero =>
        simp only [zero_add, pow_zero, mul_one]
        rw [show n + 1 + 4 = n + 5 by omega]
      | succ j ih =>
        set m : ℕ := n + 1 + (j + 4)
        have hidx : n + 1 + (j + 1 + 4) = m + 1 := by omega
        rw [hidx, Nat.factorial_succ, pow_succ]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hstep_fac : ((n : ℝ) + 5) ≤ (m : ℝ) + 1 := by
          have hm : n + 5 ≤ m + 1 := by omega
          exact_mod_cast hm
        have hinv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 5) :=
          one_div_le_one_div_of_le (by positivity) hstep_fac
        have hEq : (1 : ℝ) / (((m : ℝ) + 1) * (m.factorial : ℝ)) =
            ((1 : ℝ) / (m.factorial : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1)) := by
          rw [one_div_mul_one_div, mul_comm]
        rw [hEq]
        calc ((1 : ℝ) / (m.factorial : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))
            ≤ (((1 : ℝ) / ((n + 5).factorial : ℝ)) * ((1 : ℝ) / ((n : ℝ) + 5)) ^ j) *
                (1 / ((n : ℝ) + 5)) :=
              mul_le_mul ih hinv (by positivity) (by positivity)
          _ = ((1 : ℝ) / ((n + 5).factorial : ℝ)) *
                (((1 : ℝ) / ((n : ℝ) + 5)) ^ j * (1 / ((n : ℝ) + 5))) := by ring
    have hr_lt : (1 : ℝ) / ((n : ℝ) + 5) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hgeom : Summable (fun j : ℕ =>
        ((1 : ℝ) / ((n + 5).factorial : ℝ)) * ((1 : ℝ) / ((n : ℝ) + 5)) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
    have htsum_le := htail_summ.tsum_le_tsum hterm_le hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt] at htsum_le
    have hgeom_eq :
        ((1 : ℝ) / ((n + 5).factorial : ℝ)) * (1 - (1 : ℝ) / ((n : ℝ) + 5))⁻¹ =
          (1 / ((x + 2) * (x + 3) * (x + 4) ^ 2)) / ((n + 1).factorial : ℝ) := by
      have hf5 : (n + 5).factorial =
          (n + 5) * ((n + 4) * ((n + 3) * ((n + 2) * (n + 1).factorial))) := by
        rw [show n + 5 = (n + 4) + 1 by omega, Nat.factorial_succ,
          show n + 4 = (n + 3) + 1 by omega, Nat.factorial_succ,
          show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
          show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]
      rw [hf5]
      simp only [x]
      push_cast
      have hsub1 : (1 : ℝ) - 1 / ((n : ℝ) + 5) = ((n : ℝ) + 4) / ((n : ℝ) + 5) := by
        have hx5 : ((n : ℝ) + 5) ≠ 0 := by positivity
        field_simp [hx5]
        ring
      rw [hsub1, inv_div]
      have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
      have hx2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      have hx3 : ((n : ℝ) + 3) ≠ 0 := by positivity
      have hx4 : ((n : ℝ) + 4) ≠ 0 := by positivity
      have hx5 : ((n : ℝ) + 5) ≠ 0 := by positivity
      field_simp [hf, hx2, hx3, hx4, hx5]
    rw [hgeom_eq] at htsum_le
    rw [← hsplit4, hsum4]
    have hadd : (1 + uLo) / ((n + 1).factorial : ℝ) +
        (1 / ((x + 2) * (x + 3) * (x + 4) ^ 2)) / ((n + 1).factorial : ℝ) =
        (1 + uHi) / ((n + 1).factorial : ℝ) := by
      simp only [uHi]
      ring
    linarith

/-- Sharp two-sided asymptotic bracket for `-log(e - ∑_{k=0}^n 1/k!)` for every `n ≥ 4`:
`F(n) - 2 / n^3 < -log(r_n) < F(n)`. -/
theorem neg_log_exp_tail_bounds (n : ℕ) (hn : 4 ≤ n) :
    let F : ℝ := ((n : ℝ) + 3 / 2) * Real.log (n : ℝ) - (n : ℝ) +
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 / (12 * (n : ℝ)) + 1 / (n : ℝ) ^ 2
    F - 2 / (n : ℝ) ^ 3 <
        -Real.log (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)) ∧
      -Real.log (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)) < F := by
  intro F
  set x : ℝ := (n : ℝ)
  have hx4 : (4 : ℝ) ≤ x := by simp only [x]; exact_mod_cast hn
  set t : ℝ := x - 4
  have ht : 0 ≤ t := by linarith
  have hxt : x = t + 4 := by linarith
  have hxpos : 0 < x := by linarith
  set r : ℝ := Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)
  set uLo : ℝ := 1 / (x + 2) + 1 / ((x + 2) * (x + 3)) + 1 / ((x + 2) * (x + 3) * (x + 4))
  set uHi : ℝ := uLo + 1 / ((x + 2) * (x + 3) * (x + 4) ^ 2)
  rcases exp_tail_ratio_bounds n with ⟨hr_gt, hr_le⟩
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
  have hfac1_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hlog_fac1 :
      Real.log ((n + 1).factorial : ℝ) =
        Real.log (n.factorial : ℝ) + Real.log x + Real.log (1 + 1 / x) := by
    rw [Nat.factorial_succ]
    push_cast
    have hmul : (x + 1) = x * (1 + 1 / x) := by field_simp [hxpos.ne']
    rw [Real.log_mul (by positivity) (by positivity), hmul,
      Real.log_mul hxpos.ne' (by positivity)]
    ring
  have hst_hi :
      Real.log (n.factorial : ℝ) ≤
        (x + 1 / 2) * Real.log x - x + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 / (12 * x) := by
    have h := log_stirlingSeq_sub_le n (by omega)
    rw [log_stirlingSeq_sub_eq n (by omega)] at h
    linarith
  have hst_lo :
      (x + 1 / 2) * Real.log x - x + (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
          1 / (12 * x) - 1 / (120 * x ^ 3) ≤
        Real.log (n.factorial : ℝ) := by
    have h := log_stirlingSeq_sub_ge n (by omega)
    rw [log_stirlingSeq_sub_eq n (by omega)] at h
    linarith
  have h1x_hi : Real.log (1 + 1 / x) ≤ 1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 :=
    log_one_add_le_cubic (by positivity)
  have h1x_lo :
      1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4 ≤ Real.log (1 + 1 / x) :=
    log_one_add_ge_quartic (by positivity)
  have hu1_le : 1 / x - 1 / x ^ 2 ≤ uLo := by
    have hden : (0 : ℝ) < x ^ 2 * (x + 2) * (x + 3) * (x + 4) := by positivity
    have hdiff : uLo - (1 / x - 1 / x ^ 2) =
        (2 * x + 24) / (x ^ 2 * (x + 2) * (x + 3) * (x + 4)) := by
      simp only [uLo]
      have hx2 : (x + 2) ≠ 0 := by linarith
      have hx3 : (x + 3) ≠ 0 := by linarith
      have hx4' : (x + 4) ≠ 0 := by linarith
      field_simp [hxpos.ne', hx2, hx3, hx4']
      ring
    have hpos : 0 ≤ uLo - (1 / x - 1 / x ^ 2) := by
      rw [hdiff]; positivity
    linarith
  have hu2_ge : uHi ≤ 1 / x - 1 / x ^ 2 + 1 / (2 * x ^ 3) := by
    have hdiff : (1 / x - 1 / x ^ 2 + 1 / (2 * x ^ 3)) - uHi =
        (t ^ 4 + 23 * t ^ 3 + 178 * t ^ 2 + 512 * t + 512) /
          (2 * x ^ 3 * (x + 2) * (x + 3) * (x + 4) ^ 2) := by
      simp only [uHi, uLo]
      have hx2 : (x + 2) ≠ 0 := by linarith
      have hx3 : (x + 3) ≠ 0 := by linarith
      have hx4' : (x + 4) ≠ 0 := by linarith
      field_simp [hxpos.ne', hx2, hx3, hx4']
      rw [hxt]
      ring
    have hpos : 0 ≤ (1 / x - 1 / x ^ 2 + 1 / (2 * x ^ 3)) - uHi := by
      rw [hdiff]; positivity
    linarith
  have hlog_r_gt : Real.log (1 + uLo) - Real.log ((n + 1).factorial : ℝ) < Real.log r := by
    have h := Real.log_lt_log (by positivity) hr_gt
    rwa [Real.log_div (by positivity) hfac1_pos.ne'] at h
  have hlog_r_le : Real.log r ≤ Real.log (1 + uHi) - Real.log ((n + 1).factorial : ℝ) := by
    have h := Real.log_le_log hr_pos hr_le
    rwa [Real.log_div (by positivity) hfac1_pos.ne'] at h
  constructor
  · set u2 : ℝ := 1 / x - 1 / x ^ 2 + 1 / (2 * x ^ 3)
    have hu2_nonneg : 0 ≤ u2 := by
      simp only [u2]
      have hEq : 1 / x - 1 / x ^ 2 + 1 / (2 * x ^ 3) = (2 * x ^ 2 - 2 * x + 1) / (2 * x ^ 3) := by
        field_simp [hxpos.ne']
      rw [hEq]
      have hnum : 0 ≤ 2 * x ^ 2 - 2 * x + 1 := by nlinarith
      positivity
    have hlog_uHi : Real.log (1 + uHi) ≤ u2 - u2 ^ 2 / 2 + u2 ^ 3 / 3 := by
      have hmono : Real.log (1 + uHi) ≤ Real.log (1 + u2) :=
        Real.log_le_log (by positivity) (by linarith)
      exact hmono.trans (log_one_add_le_cubic hu2_nonneg)
    have hpoly_lo :
        0 < (-(1 / (120 * x ^ 3)) + (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4) -
          (u2 - u2 ^ 2 / 2 + u2 ^ 3 / 3) - 1 / x ^ 2) + 2 / x ^ 3 := by
      have hEq :
          (-(1 / (120 * x ^ 3)) + (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4) -
            (u2 - u2 ^ 2 / 2 + u2 ^ 3 / 3) - 1 / x ^ 2) + 2 / x ^ 3 =
          (118 * t ^ 6 + 3252 * t ^ 5 + 36240 * t ^ 4 + 210910 * t ^ 3 +
            679860 * t ^ 2 + 1155132 * t + 810278) / (240 * x ^ 9) := by
        simp only [u2]
        field_simp [hxpos.ne']
        rw [hxt]
        ring
      rw [hEq]
      positivity
    have hF_eq : F = ((x + 1 / 2) * Real.log x - x + (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        1 / (12 * x)) + Real.log x + 1 / x ^ 2 := by
      simp only [F, x]; ring
    change F - 2 / x ^ 3 < -Real.log r
    linarith
  · set u1 : ℝ := 1 / x - 1 / x ^ 2
    have hu1_nonneg : 0 ≤ u1 := by
      simp only [u1]
      have hEq : 1 / x - 1 / x ^ 2 = (x - 1) / x ^ 2 := by field_simp [hxpos.ne']
      rw [hEq]
      have hnum : 0 ≤ x - 1 := by linarith
      positivity
    have hlog_uLo : u1 - u1 ^ 2 / 2 + u1 ^ 3 / 3 - u1 ^ 4 / 4 ≤ Real.log (1 + uLo) := by
      have hmono : Real.log (1 + u1) ≤ Real.log (1 + uLo) :=
        Real.log_le_log (by positivity) (by linarith)
      exact (log_one_add_ge_quartic hu1_nonneg).trans hmono
    have hpoly_hi :
        0 < (u1 - u1 ^ 2 / 2 + u1 ^ 3 / 3 - u1 ^ 4 / 4) -
          (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - 1 / x ^ 2) := by
      have hEq :
          (u1 - u1 ^ 2 / 2 + u1 ^ 3 / 3 - u1 ^ 4 / 4) -
            (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - 1 / x ^ 2) =
          (12 * t ^ 5 + 219 * t ^ 4 + 1608 * t ^ 3 + 5930 * t ^ 2 +
            10972 * t + 8141) / (12 * x ^ 8) := by
        simp only [u1]
        field_simp [hxpos.ne']
        rw [hxt]
        ring
      rw [hEq]
      positivity
    have hF_eq : F = ((x + 1 / 2) * Real.log x - x + (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        1 / (12 * x)) + Real.log x + 1 / x ^ 2 := by
      simp only [F, x]; ring
    change -Real.log r < F
    linarith

def H1 : Prop :=
  (deriv riemannZeta 0).re = -(1 / 2 : ℝ) * Real.log (2 * Real.pi)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    2 / (n : ℝ) ^ 3 <
      Int.fract (((n : ℝ) + 3 / 2) * Real.log (n : ℝ) - (n : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 / (12 * (n : ℝ)) + 1 / (n : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347009.main := by
  intro h1 h2 n hn
  set F : ℝ := ((n : ℝ) + 3 / 2) * Real.log (n : ℝ) - (n : ℝ) +
    (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 / (12 * (n : ℝ)) + 1 / (n : ℝ) ^ 2
  have hF_rhs :
      ((n : ℝ) + 3 / 2) * Real.log (n : ℝ) - (n : ℝ) - (deriv riemannZeta 0).re +
        1 / (12 * (n : ℝ)) + 1 / (n : ℝ) ^ 2 = F := by
    rw [h1]
    simp only [F]
    ring
  rw [hF_rhs]
  set v : ℝ := -Real.log (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ))
  rcases neg_log_exp_tail_bounds n hn with ⟨hv_gt, hv_lt⟩
  change F - 2 / (n : ℝ) ^ 3 < v at hv_gt
  change v < F at hv_lt
  have hfr : 2 / (n : ℝ) ^ 3 < Int.fract F := h2 n hn
  have hfr_def : Int.fract F = F - (⌊F⌋ : ℝ) := rfl
  have hfloor_lt : (⌊F⌋ : ℝ) < v := by linarith
  have hv_le : v ≤ ((⌊F⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.lt_floor_add_one F]
  have hceil : ⌈v⌉ = ⌊F⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, hv_le⟩
    push_cast
    linarith
  unfold OMA.S_oeis_a347009.a
  change ⌈v⌉ - 1 = ⌊F⌋
  omega

end OMA.R_oeis_a347009_R1
