import Mathlib

-- Standalone mirror of Batch-16 reduction `mo-351120.R1` (self-contained).

/-!
# The solutions of ζ(x) = n are irrational

Source: https://mathoverflow.net/questions/351120
Credit: Sudharsan Rajendiran

For every integer `n ≥ 2` there is a unique real `x_n > 1` with `ζ(x_n) = n` (e.g. `x_2 = 1.72865…`,
`x_3 = 1.41785…`). The asker writes that it is likely that all `x_n` are irrational, but that this
is
an open problem, and then studies when a rational solution `ζ(1 + a/b) = n` could exist. We state
the
conjectured irrationality: every real `x > 1` with `ζ(x) = n` for an integer `n ≥ 2` is irrational.

Conventions: `ζ` is Mathlib's `riemannZeta`, evaluated at the real point `x` viewed in `ℂ`
(for real `x > 1` this is the usual real series `∑ k⁻ˣ`).
-/

namespace OMA.S_mo_351120

end OMA.S_mo_351120

/-!
# First Reduction of `mo-351120` (MathOverflow 351120: Irrationality of Preimages `ζ(x) = n`)

MathOverflow 351120 conjectures that for every integer `n ≥ 2` and every real `x > 1` with
`riemannZeta (x : ℂ) = (n : ℂ)`, the real solution `x` is irrational.

## Unconditional Structural Core Proved Here

1. **Real Dirichlet Series Representation**: proves for every real `x > 1` that
   `HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-x)) (riemannZeta (x : ℂ)).re`.
2. **Elementary Convex-Trapezoid & Mean-Value Step Inequalities**: without using measure-theoretic
   integration, proves for all real `x > 1` and `a > 0` via first and second derivatives of the
   trapezoid defect function that
   `(a + 1) ^ (-x) < (a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1) < (a ^ (-x) + (a + 1) ^ (-x)) / 2`.
3. **Unconditional Two-Sided Zeta Enclosure**: telescopes the step inequalities and passes to
   `N → ∞` to prove unconditionally for every real `x > 1` that
   `1 / (x - 1) + 1 / 2 < (riemannZeta (x : ℂ)).re ∧ (riemannZeta (x : ℂ)).re < 1 / (x - 1) + 1`.
4. **Unconditional Diophantine Reduction & Small-Numerator Elimination**: proves that any rational
   solution `x = 1 + a / b` (`Nat.Coprime a b`, `a, b > 0`) to `ζ(x) = n` (`n ≥ 2`) satisfies
   `x < 2`, `2 * (n - 1) * a < 2 * b < (2 * n - 1) * a`, `3 ≤ a`, and `3 * n - 2 ≤ b`.
5. **Pure-Arithmetic Stieltjes-Window Elimination**: proves unconditionally that any coprime pair
   `(a, b)` in the sharpened window `(3 * n - 2) * a < 3 * b` and `2 * b < (2 * n - 1) * a`
   satisfies `5 ≤ a`, `a ≠ 6`, `a ≠ 10` (ruling out `a = 10` by parity contradiction on
   `b = 10 * n - 6`), and `5 * n - 3 ≤ b`.

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Pure real-analytic Stieltjes upper bound on `(1, 2)`:
  `∀ x : ℝ, 1 < x → x < 2 → (riemannZeta (x : ℂ)).re < 1 / (x - 1) + 2 / 3`
  (pure analytic inequality; makes no irrationality or rationality claim).
- `H2`: Diophantine exclusion restricted to the surviving coprime arithmetic window
  `5 ≤ a`, `a ≠ 6`, `a ≠ 10`, `(3 * n - 2) * a < 3 * b`, `2 * b < (2 * n - 1) * a`:
  `riemannZeta ((1 + (a : ℝ) / b : ℝ) : ℂ) ≠ (n : ℂ)`
  (makes no analytic bound claim on `ζ(x) - 1/(x - 1)`).
-/

namespace OMA.R_mo_351120_R1

open OMA.S_mo_351120

/-- Stieltjes-window analytic upper bound on `(1, 2)`:
`(riemannZeta x).re < 1 / (x - 1) + 2 / 3`. -/
def H1 : Prop :=
  ∀ x : ℝ, 1 < x → x < 2 → (riemannZeta (x : ℂ)).re < 1 / (x - 1) + 2 / 3

/-- Diophantine exclusion on the surviving reduced rational window (`5 ≤ a`, `a ≠ 6`, `a ≠ 10`). -/
def H2 : Prop :=
  ∀ n a b : ℕ, 2 ≤ n → 5 ≤ a → a ≠ 6 → a ≠ 10 → 0 < b → Nat.Coprime a b →
    (3 * n - 2) * a < 3 * b → 2 * b < (2 * n - 1) * a →
    riemannZeta ((1 + (a : ℝ) / b : ℝ) : ℂ) ≠ (n : ℂ)

section

/-- Real Dirichlet series convergence for `riemannZeta (x : ℂ)` at every real `x > 1`. -/
theorem hasSum_zeta_re_of_one_lt {x : ℝ} (hx : 1 < x) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-x)) (riemannZeta (x : ℂ)).re := by
  have hre : 1 < ((x : ℂ)).re := by simpa using hx
  have hzeta : riemannZeta (x : ℂ) = ∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ (x : ℂ) :=
    zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hsum_nat : Summable (fun k : ℕ => ((k : ℝ) ^ x)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hx
  have hsum_real : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-x)) := by
    have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ x)⁻¹) :=
      hsum_nat.comp_injective Nat.succ_injective
    refine hshift.congr (fun k => ?_)
    have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos]
  have hterm :
      ∀ k : ℕ, ((((k : ℝ) + 1) ^ (-x) : ℝ) : ℂ) = 1 / ((k : ℂ) + 1) ^ (x : ℂ) := by
    intro k
    have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow hpos, Real.rpow_neg hpos]
    push_cast
    rw [one_div]
  have hhas_c :
      HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ (x : ℂ))
        ((∑' k : ℕ, ((k : ℝ) + 1) ^ (-x) : ℝ) : ℂ) := by
    have h1 := Complex.ofRealCLM.hasSum hsum_real.hasSum
    refine h1.congr_fun (fun k => ?_)
    simpa [Complex.ofRealCLM_apply] using (hterm k).symm
  have hEq : riemannZeta (x : ℂ) = ((∑' k : ℕ, ((k : ℝ) + 1) ^ (-x) : ℝ) : ℂ) := by
    rw [hzeta, hhas_c.tsum_eq]
  have hre_eq : (riemannZeta (x : ℂ)).re = ∑' k : ℕ, ((k : ℝ) + 1) ^ (-x) := by
    rw [hEq, Complex.ofReal_re]
  rw [hre_eq]
  exact hsum_real.hasSum

/-- Mean-value upper step bound: `(a + 1) ^ (-x) < (a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1)`
for all `x > 1` and `a > 0`. -/
theorem step_upper_lt {x a : ℝ} (hx : 1 < x) (ha : 0 < a) :
    (a + 1) ^ (-x) < (a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1) := by
  let F : ℝ → ℝ := fun t => -(t ^ (1 - x)) / (x - 1)
  have hF_deriv : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt F (t ^ (-x)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : HasDerivAt (fun u : ℝ => u ^ (1 - x)) ((1 - x) * t ^ (1 - x - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
    have h2 : HasDerivAt F (-((1 - x) * t ^ (1 - x - 1)) / (x - 1)) t :=
      (h1.neg).div_const (x - 1)
    have hxne : x - 1 ≠ 0 := by linarith
    have hexp : 1 - x - 1 = -x := by ring
    convert h2 using 1
    rw [hexp]
    field_simp [hxne]
    ring
  have hcont : ContinuousOn F (Set.Icc a (a + 1)) :=
    fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo a (a + 1), HasDerivAt F (t ^ (-x)) t :=
    fun t ht => hF_deriv t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => t ^ (-x))
    (by linarith : a < a + 1) hcont hdiff
  have hdiff_eq : F (a + 1) - F a = (a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1) := by
    dsimp [F]
    ring
  have hc_eq : c ^ (-x) = (a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1) := by
    have hden : a + 1 - a = 1 := by ring
    rw [hden, div_one, hdiff_eq] at hslope
    exact hslope
  rw [← hc_eq]
  have hcpos : 0 < c := lt_trans ha hc.1
  have hapos : 0 < a + 1 := by linarith
  have hpow : c ^ x < (a + 1) ^ x :=
    Real.rpow_lt_rpow hcpos.le hc.2 (by linarith)
  rw [Real.rpow_neg hapos.le, Real.rpow_neg hcpos.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hcpos x) hpow

/-- Convex-trapezoid lower step bound:
`(a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1) < (a ^ (-x) + (a + 1) ^ (-x)) / 2`
for all `x > 1` and `a > 0`. -/
theorem step_lower_lt {x a : ℝ} (hx : 1 < x) (ha : 0 < a) :
    (a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1) < (a ^ (-x) + (a + 1) ^ (-x)) / 2 := by
  let g : ℝ → ℝ := fun h =>
    (a ^ (-x) + (a + h) ^ (-x)) / 2 * h - (a ^ (1 - x) - (a + h) ^ (1 - x)) / (x - 1)
  let g' : ℝ → ℝ := fun h =>
    (a ^ (-x) - (a + h) ^ (-x)) / 2 - x * h / 2 * (a + h) ^ (-x - 1)
  let g'' : ℝ → ℝ := fun h =>
    x * (x + 1) / 2 * h * (a + h) ^ (-x - 2)
  have hxne : x - 1 ≠ 0 := by linarith
  have hg_deriv : ∀ h ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' h) h := by
    intro h hh
    have hpos : 0 < a + h := by linarith [hh.1]
    have hadd : HasDerivAt (fun u : ℝ => a + u) 1 h := (hasDerivAt_id h).const_add a
    have hr1 : HasDerivAt (fun u : ℝ => (a + u) ^ (-x))
        ((-x) * (a + h) ^ (-x - 1) * 1) h :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp h hadd
    have hr2 : HasDerivAt (fun u : ℝ => (a + u) ^ (1 - x))
        ((1 - x) * (a + h) ^ (1 - x - 1) * 1) h :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp h hadd
    have hfirst : HasDerivAt (fun u : ℝ => (a ^ (-x) + (a + u) ^ (-x)) / 2)
        (((-x) * (a + h) ^ (-x - 1) * 1) / 2) h :=
      (hr1.const_add (a ^ (-x))).div_const 2
    have hprod : HasDerivAt (fun u : ℝ => (a ^ (-x) + (a + u) ^ (-x)) / 2 * u)
        ((((-x) * (a + h) ^ (-x - 1) * 1) / 2) * h +
          ((a ^ (-x) + (a + h) ^ (-x)) / 2) * 1) h :=
      hfirst.mul (hasDerivAt_id h)
    have hsec : HasDerivAt (fun u : ℝ => (a ^ (1 - x) - (a + u) ^ (1 - x)) / (x - 1))
        ((0 - (1 - x) * (a + h) ^ (1 - x - 1) * 1) / (x - 1)) h :=
      ((hasDerivAt_const h (a ^ (1 - x))).sub hr2).div_const (x - 1)
    have hsub : HasDerivAt g
        ((((-x) * (a + h) ^ (-x - 1) * 1) / 2) * h +
          ((a ^ (-x) + (a + h) ^ (-x)) / 2) * 1 -
          (0 - (1 - x) * (a + h) ^ (1 - x - 1) * 1) / (x - 1)) h := hprod.sub hsec
    refine hsub.congr_deriv ?_
    dsimp [g']
    have hexp : 1 - x - 1 = -x := by ring
    rw [hexp]
    field_simp [hxne]
    ring
  have hg'_deriv : ∀ h ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' h) h := by
    intro h hh
    have hpos : 0 < a + h := by linarith [hh.1]
    have hadd : HasDerivAt (fun u : ℝ => a + u) 1 h := (hasDerivAt_id h).const_add a
    have hr1 : HasDerivAt (fun u : ℝ => (a + u) ^ (-x))
        ((-x) * (a + h) ^ (-x - 1) * 1) h :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp h hadd
    have hr2 : HasDerivAt (fun u : ℝ => (a + u) ^ (-x - 1))
        ((-x - 1) * (a + h) ^ (-x - 1 - 1) * 1) h :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp h hadd
    have hfirst : HasDerivAt (fun u : ℝ => (a ^ (-x) - (a + u) ^ (-x)) / 2)
        ((0 - (-x) * (a + h) ^ (-x - 1) * 1) / 2) h :=
      ((hasDerivAt_const h (a ^ (-x))).sub hr1).div_const 2
    have hlin : HasDerivAt (fun u : ℝ => x * u / 2) (x * 1 / 2) h :=
      ((hasDerivAt_id h).const_mul x).div_const 2
    have hprod : HasDerivAt (fun u : ℝ => x * u / 2 * (a + u) ^ (-x - 1))
        ((x * 1 / 2) * (a + h) ^ (-x - 1) +
          (x * h / 2) * ((-x - 1) * (a + h) ^ (-x - 1 - 1) * 1)) h :=
      hlin.mul hr2
    have hsub : HasDerivAt g'
        ((0 - (-x) * (a + h) ^ (-x - 1) * 1) / 2 -
          ((x * 1 / 2) * (a + h) ^ (-x - 1) +
            (x * h / 2) * ((-x - 1) * (a + h) ^ (-x - 1 - 1) * 1))) h := hfirst.sub hprod
    refine hsub.congr_deriv ?_
    dsimp [g'']
    have hexp : -x - 1 - 1 = -x - 2 := by ring
    rw [hexp]
    ring
  have hg'_pos : ∀ h ∈ Set.Ioo (0 : ℝ) 1, 0 < g' h := by
    intro h hh
    have hcont' : ContinuousOn g' (Set.Icc 0 h) :=
      fun t ht => (hg'_deriv t ⟨ht.1, ht.2.trans hh.2.le⟩).continuousAt.continuousWithinAt
    have hdiff' : ∀ t ∈ Set.Ioo 0 h, HasDerivAt g' (g'' t) t :=
      fun t ht => hg'_deriv t ⟨ht.1.le, (ht.2.trans hh.2).le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' hh.1 hcont' hdiff'
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [hg'0, sub_zero, sub_zero] at hslope
    have hcpos : 0 < c := hc.1
    have hapos : 0 < a + c := by linarith
    have hg''pos : 0 < g'' c := by
      dsimp [g'']
      have hp1 : 0 < x * (x + 1) / 2 := by nlinarith
      have hp2 : 0 < (a + c) ^ (-x - 2) := Real.rpow_pos_of_pos hapos _
      positivity
    have hdiv : 0 < g' h / h := by rw [← hslope]; exact hg''pos
    exact (div_pos_iff_of_pos_right hh.1).mp hdiv
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t :=
    fun t ht => hg_deriv t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1)
    hg_cont hg_diff
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, div_one] at hslope
  have hg1_pos : 0 < g 1 := by rw [← hslope]; exact hg'_pos c hc
  dsimp [g] at hg1_pos
  linarith

/-- Decay of `((N : ℝ) + 1) ^ (-r)` to `0` for every real `r > 0`. -/
private lemma tendsto_nat_add_one_rpow_neg {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-r)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hr).comp h1

/-- Unconditional two-sided real enclosure for `riemannZeta` on `(1, ∞)`:
`1 / (x - 1) + 1 / 2 < (riemannZeta (x : ℂ)).re < 1 / (x - 1) + 1`. -/
theorem zeta_re_enclosure {x : ℝ} (hx : 1 < x) :
    1 / (x - 1) + 1 / 2 < (riemannZeta (x : ℂ)).re ∧
      (riemannZeta (x : ℂ)).re < 1 / (x - 1) + 1 := by
  have hhas := hasSum_zeta_re_of_one_lt hx
  have htend : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-x))
      Filter.atTop (nhds (riemannZeta (x : ℂ)).re) := hhas.tendsto_sum_nat
  let F : ℕ → ℝ := fun k => -(((k : ℝ) + 1) ^ (1 - x)) / (x - 1)
  have hF0 : F 0 = -1 / (x - 1) := by simp [F]
  have hF_tend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hr : 0 < x - 1 := by linarith
    have hpow : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 - x)) Filter.atTop (nhds 0) := by
      have h := tendsto_nat_add_one_rpow_neg hr
      refine h.congr (fun N => ?_)
      congr 1
      ring
    simpa [F] using (hpow.neg).div_const (x - 1)
  have hstep_eq : ∀ k : ℕ,
      F (k + 1) - F k =
        (((k : ℝ) + 1) ^ (1 - x) - (((k : ℝ) + 1) + 1) ^ (1 - x)) / (x - 1) := by
    intro k
    dsimp [F]
    push_cast
    ring
  constructor
  · let δ : ℝ := ((1 : ℝ) + (2 : ℝ) ^ (-x)) / 2 - (F 1 - F 0)
    have hδ : 0 < δ := by
      have h0 := step_lower_lt hx (by norm_num : (0 : ℝ) < 1)
      have heq := hstep_eq 0
      dsimp [δ]
      norm_num at h0 heq ⊢
      linarith
    have hle_N : ∀ N : ℕ, 1 ≤ N →
        δ + (F N - F 0) ≤
          (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-x)) - 1 / 2 +
            ((N : ℝ) + 1) ^ (-x) / 2 := by
      intro N hN
      have hsum_step :
          δ + ∑ k ∈ Finset.range N, (F (k + 1) - F k) ≤
            ∑ k ∈ Finset.range N,
              (((k : ℝ) + 1) ^ (-x) + (((k + 1 : ℕ) : ℝ) + 1) ^ (-x)) / 2 := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail :
            ∑ k ∈ Finset.range M, (F (k + 1 + 1) - F (k + 1)) ≤
              ∑ k ∈ Finset.range M,
                ((((k + 1 : ℕ) : ℝ) + 1) ^ (-x) + (((k + 1 + 1 : ℕ) : ℝ) + 1) ^ (-x)) / 2 := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hst := step_lower_lt hx (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1)
          have heq := hstep_eq (k + 1)
          push_cast at hst heq ⊢
          linarith
        have hfirst :
            δ + (F 1 - F 0) = ((1 : ℝ) ^ (-x) + ((1 : ℝ) + 1) ^ (-x)) / 2 := by
          dsimp [δ]
          norm_num
        push_cast at htail hfirst ⊢
        linarith
      have htele1 : ∑ k ∈ Finset.range N, (F (k + 1) - F k) = F N - F 0 :=
        Finset.sum_range_sub F N
      have htele2 :
          ∑ k ∈ Finset.range N,
              (((k : ℝ) + 1) ^ (-x) + (((k + 1 : ℕ) : ℝ) + 1) ^ (-x)) / 2 =
            (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-x)) - 1 / 2 +
              ((N : ℝ) + 1) ^ (-x) / 2 := by
        have hsplit :
            ∑ k ∈ Finset.range N,
                (((k : ℝ) + 1) ^ (-x) + (((k + 1 : ℕ) : ℝ) + 1) ^ (-x)) / 2 =
              (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-x) +
                ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-x)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
        have hshift :
            ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-x) -
              ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-x) =
              ((N : ℝ) + 1) ^ (-x) - 1 := by
          have h := Finset.sum_range_sub (fun k : ℕ => ((k : ℝ) + 1) ^ (-x)) N
          rw [Finset.sum_sub_distrib] at h
          simpa using h
        rw [hsplit]
        linarith
      rw [htele1, htele2] at hsum_step
      exact hsum_step
    have hL : Filter.Tendsto (fun N : ℕ => δ + (F N - F 0))
        Filter.atTop (nhds (δ + (0 - F 0))) :=
      tendsto_const_nhds.add (hF_tend.sub tendsto_const_nhds)
    have hR : Filter.Tendsto
        (fun N : ℕ =>
          (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-x)) - 1 / 2 + ((N : ℝ) + 1) ^ (-x) / 2)
        Filter.atTop (nhds ((riemannZeta (x : ℂ)).re - 1 / 2 + 0 / 2)) :=
      (htend.sub tendsto_const_nhds).add ((tendsto_nat_add_one_rpow_neg (by linarith)).div_const 2)
    have hlim := le_of_tendsto_of_tendsto hL hR
      (Filter.eventually_atTop.mpr ⟨1, hle_N⟩)
    have hneg_div : -1 / (x - 1) = -(1 / (x - 1)) := neg_div (x - 1) 1
    rw [hF0, hneg_div] at hlim
    linarith
  · let δ : ℝ := (F 1 - F 0) - (2 : ℝ) ^ (-x)
    have hδ : 0 < δ := by
      have h0 := step_upper_lt hx (by norm_num : (0 : ℝ) < 1)
      have heq := hstep_eq 0
      dsimp [δ]
      norm_num at h0 heq ⊢
      linarith
    have hle_N : ∀ N : ℕ, 1 ≤ N →
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ (-x)) ≤ 1 + (F N - F 0) - δ := by
      intro N hN
      rw [Finset.sum_range_succ']
      have h0term : (((0 : ℕ) : ℝ) + 1) ^ (-x) = 1 := by norm_num
      rw [h0term]
      have hsum_step :
          ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-x) ≤
            (∑ k ∈ Finset.range N, (F (k + 1) - F k)) - δ := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail :
            ∑ k ∈ Finset.range M, (((k + 1 + 1 : ℕ) : ℝ) + 1) ^ (-x) ≤
              ∑ k ∈ Finset.range M, (F (k + 1 + 1) - F (k + 1)) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hst := step_upper_lt hx (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1)
          have heq := hstep_eq (k + 1)
          push_cast at hst heq ⊢
          linarith
        have hfirst : (((0 + 1 : ℕ) : ℝ) + 1) ^ (-x) = (F 1 - F 0) - δ := by
          dsimp [δ]
          norm_num
        push_cast at htail hfirst ⊢
        linarith
      have htele : ∑ k ∈ Finset.range N, (F (k + 1) - F k) = F N - F 0 :=
        Finset.sum_range_sub F N
      rw [htele] at hsum_step
      linarith
    have hL : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ (-x))
        Filter.atTop (nhds (riemannZeta (x : ℂ)).re) :=
      htend.comp (Filter.tendsto_add_atTop_nat 1)
    have hR : Filter.Tendsto (fun N : ℕ => 1 + (F N - F 0) - δ)
        Filter.atTop (nhds (1 + (0 - F 0) - δ)) :=
      (tendsto_const_nhds.add (hF_tend.sub tendsto_const_nhds)).sub tendsto_const_nhds
    have hlim := le_of_tendsto_of_tendsto hL hR
      (Filter.eventually_atTop.mpr ⟨1, hle_N⟩)
    have hneg_div : -1 / (x - 1) = -(1 / (x - 1)) := neg_div (x - 1) 1
    rw [hF0, hneg_div] at hlim
    linarith

/-- Any real `x > 1` with `riemannZeta (x : ℂ) = (n : ℂ)` (`n ≥ 2`) satisfies `x < 2`. -/
theorem sol_lt_two {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x)
    (hz : riemannZeta (x : ℂ) = (n : ℂ)) : x < 2 := by
  have hre : (riemannZeta (x : ℂ)).re = (n : ℝ) := by rw [hz]; simp
  have hub := (zeta_re_enclosure hx).2
  rw [hre] at hub
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) < 1 / (x - 1) := by linarith
  have hpos : 0 < x - 1 := by linarith
  have h2 := (lt_div_iff₀ hpos).mp h1
  linarith

/-- Unconditional baseline Diophantine elimination: coprime `a, b > 0` in the unconditional
window `2 * (n - 1) * a < 2 * b < (2 * n - 1) * a` satisfy `3 ≤ a` and `3 * n - 2 ≤ b`. -/
theorem baseline_diophantine_exclusion {n a b : ℕ} (hn : 2 ≤ n) (ha : 0 < a)
    (hcop : Nat.Coprime a b) (hlo : 2 * (n - 1) * a < 2 * b)
    (hhi : 2 * b < (2 * n - 1) * a) : 3 ≤ a ∧ 3 * n - 2 ≤ b := by
  have hne1 : a ≠ 1 := by
    intro h1; subst h1; omega
  have hne2 : a ≠ 2 := by
    intro h2; subst h2
    have hb : b = 2 * n - 2 := by omega
    have h2b : 2 ∣ b := ⟨n - 1, by omega⟩
    have hdvd : 2 ∣ Nat.gcd 2 b := Nat.dvd_gcd (dvd_refl 2) h2b
    rw [hcop.gcd_eq_one] at hdvd
    omega
  have ha3 : 3 ≤ a := by omega
  have hlo' : (n - 1) * a < b := by
    rw [mul_assoc] at hlo
    omega
  have h3n : (n - 1) * 3 ≤ (n - 1) * a := Nat.mul_le_mul_left (n - 1) ha3
  exact ⟨ha3, by omega⟩

/-- Pure-arithmetic Stieltjes-window elimination: coprime `a, b > 0` satisfying
`(3 * n - 2) * a < 3 * b` and `2 * b < (2 * n - 1) * a` must satisfy
`5 ≤ a`, `a ≠ 6`, `a ≠ 10`, and `5 * n - 3 ≤ b`. -/
theorem stieltjes_window_exclusion {n a b : ℕ} (hn : 2 ≤ n) (ha : 0 < a)
    (hcop : Nat.Coprime a b) (hlo : (3 * n - 2) * a < 3 * b)
    (hhi : 2 * b < (2 * n - 1) * a) :
    5 ≤ a ∧ a ≠ 6 ∧ a ≠ 10 ∧ 5 * n - 3 ≤ b := by
  have hne1 : a ≠ 1 := by intro h; subst h; omega
  have hne2 : a ≠ 2 := by intro h; subst h; omega
  have hne3 : a ≠ 3 := by intro h; subst h; omega
  have hne4 : a ≠ 4 := by intro h; subst h; omega
  have hne6 : a ≠ 6 := by intro h; subst h; omega
  have hne10 : a ≠ 10 := by
    intro h10; subst h10
    have hb : b = 10 * n - 6 := by omega
    have h2b : 2 ∣ b := ⟨5 * n - 3, by omega⟩
    have hdvd : 2 ∣ Nat.gcd 10 b := Nat.dvd_gcd (by decide) h2b
    rw [hcop.gcd_eq_one] at hdvd
    omega
  have ha5 : 5 ≤ a := by omega
  have h5lo : (3 * n - 2) * 5 ≤ (3 * n - 2) * a := Nat.mul_le_mul_left (3 * n - 2) ha5
  exact ⟨ha5, hne6, hne10, by omega⟩

end

/-- Main reduction: combining the Stieltjes upper bound on `(1, 2)` (`H1`) with Diophantine
exclusion on the surviving coprime window (`H2`) proves irrationality of every solution `x > 1`
to `riemannZeta (x : ℂ) = (n : ℂ)` (`n ≥ 2`). -/
theorem main : H1 → H2 → (
    ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 1 < x → riemannZeta (x : ℂ) = (n : ℂ) → Irrational x) := by
  intro h1 h2 n hn x hx hz
  rw [Irrational]
  rintro ⟨q, hqx⟩
  have hx2 : x < 2 := sol_lt_two hn hx hz
  have hre : (riemannZeta (x : ℂ)).re = (n : ℝ) := by rw [hz]; simp
  have hlow_re : 1 / (x - 1) + 1 / 2 < (n : ℝ) := by
    have h := (zeta_re_enclosure hx).1
    rwa [hre] at h
  have hup_re : (n : ℝ) < 1 / (x - 1) + 2 / 3 := by
    have h := h1 x hx hx2
    rwa [hre] at h
  let r : ℚ := q - 1
  have hr_cast : (r : ℝ) = x - 1 := by
    dsimp [r]
    push_cast
    linarith
  have hr_pos : 0 < r := by
    have hpos_r : (0 : ℝ) < (r : ℝ) := by rw [hr_cast]; linarith
    exact_mod_cast hpos_r
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have ha_pos : 0 < a := by dsimp [a]; omega
  have hb_pos : 0 < b := r.den_pos
  have hcop : Nat.Coprime a b := by
    have hc := r.reduced
    have habs : r.num.natAbs = a := by dsimp [a]; omega
    rwa [habs] at hc
  have hr_eq : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have hnum : (r.num : ℝ) = (a : ℝ) := by
      dsimp [a]
      exact_mod_cast (Int.toNat_of_nonneg hr_num_pos.le).symm
    rw [hnum]
  have hx_eq : x = 1 + (a : ℝ) / (b : ℝ) := by linarith
  have hinv : 1 / (x - 1) = (b : ℝ) / (a : ℝ) := by
    rw [← hr_cast, hr_eq, one_div_div]
  rw [hinv] at hlow_re hup_re
  have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hlow_mul : (b : ℝ) + (a : ℝ) / 2 < (n : ℝ) * (a : ℝ) := by
    have h := mul_lt_mul_of_pos_right hlow_re ha_r
    field_simp [ha_r.ne'] at h ⊢
    linarith
  have hup_mul : (n : ℝ) * (a : ℝ) < (b : ℝ) + 2 * (a : ℝ) / 3 := by
    have h := mul_lt_mul_of_pos_right hup_re ha_r
    field_simp [ha_r.ne'] at h ⊢
    linarith
  have hhi_nat : 2 * b < (2 * n - 1) * a := by
    have hR : (2 * b : ℝ) < (2 * n - 1 : ℝ) * a := by linarith
    have hR' : ((2 * b : ℕ) : ℝ) < (((2 * n - 1) * a : ℕ) : ℝ) := by
      have hcast : (((2 * n - 1) : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      push_cast
      rw [hcast]
      linarith
    exact_mod_cast hR'
  have hlo_nat : (3 * n - 2) * a < 3 * b := by
    have hR : (3 * n - 2 : ℝ) * a < 3 * (b : ℝ) := by linarith
    have hR' : (((3 * n - 2) * a : ℕ) : ℝ) < ((3 * b : ℕ) : ℝ) := by
      have hcast : (((3 * n - 2) : ℕ) : ℝ) = 3 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      push_cast
      rw [hcast]
      linarith
    exact_mod_cast hR'
  obtain ⟨ha5, hne6, hne10, _⟩ := stieltjes_window_exclusion hn ha_pos hcop hlo_nat hhi_nat
  have hne := h2 n a b hn ha5 hne6 hne10 hb_pos hcop hlo_nat hhi_nat
  rw [← hx_eq] at hne
  exact hne hz

end OMA.R_mo_351120_R1
