import Mathlib

-- Standalone mirror of Batch-21 reduction `mo-271702.R1` (self-contained).

/-!
# The second-stage prime-gap density conjecture (MathOverflow 271702)

Source: https://mathoverflow.net/questions/271702/about-gpy-conjecture-generalization

This is the conjecture on the cardinality of the multiset A₂ in the post.
Index primes from zero, so p(0) = 2. The condition p(i+1) < p(N) then
gives exactly the gap indices in `Finset.range (N - 1)`.
-/

namespace OMA.S_mo_271702

open scoped BigOperators

/-- The gap between consecutive primes at indices `i` and `i + 1`. -/
noncomputable def gap (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i

/-- Mean of the gaps whose upper endpoint is strictly below the prime at
index `i`. The mean is set to zero for an empty range. -/
noncomputable def priorMean (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (i - 1), (gap j : ℝ)) / ((i - 1 : ℕ) : ℝ)

/-- Count qualifying gap indices, not distinct gap sizes. -/
noncomputable def secondStageCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N - 1)).filter
    (fun i => (gap i : ℝ) < priorMean i)).card

end OMA.S_mo_271702

/-!
# First Reduction of `mo-271702` (Second-Stage Prime-Gap Density Conjecture)

MathOverflow 271702 conjectures that the proportion of prime gaps `g_i = p_{i+1} - p_i`
(`i < N - 1`, 0-indexed with `p_0 = 2`) strictly smaller than the average `priorMean i` of the
preceding `i - 1` prime gaps tends to `∫_0^1 exp(-t) dt = 1 - exp(-1)` as `N → ∞`.

## Unconditional Structural Core Proved Here

1. **Exact Prime-Gap Telescoping & Closed Form for `priorMean` (`nth_prime_zero`,
   `nth_prime_strictMono`, `sum_gap_nat`, `sum_gap_real`, `priorMean_eq`)**: proves
   unconditionally that `∑ j ∈ Finset.range k, gap j = p_k - 2`, whence for every `i ≥ 2`,
   `priorMean i = ((p_{i-1} : ℝ) - 2) / ((i - 1 : ℕ) : ℝ)`.
2. **Lower Bounds & Small-Index Certificates (`one_le_gap`, `two_le_gap_of_pos`,
   `small_gap_and_priorMean_values`)**: proves `gap i ≥ 1` everywhere, `gap i ≥ 2` for all
   `i ≥ 1` (odd primes), and certifies `gap 0 = 1`, `gap 1 = 2`, `gap 2 = 2`, `priorMean 2 = 1`,
   `priorMean 3 = 3 / 2`.
3. **Exact Exponential Integral Identity (`integral_exp_neg_zero_one`)**: proves via Mathlib's
   `intervalIntegral` that `∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1)`.
4. **Logarithmic Ratio Shift (`log_pred_div_log_tendsto_one`, `priorMean_div_log_tendsto_one`)**:
   proves unconditionally that the Prime Number Theorem (`H1`) forces
   `priorMean i / Real.log (i : ℝ) → 1` as `i → ∞`.
5. **Exact `ε`-Band Counting Sandwich & Continuity Transfer (`secondStageCount_sandwich`, `main`)**:
   for any `ε ∈ (0, 1)`, once `i ≥ I₀` satisfies `|priorMean i / log i - 1| < ε`, sandwiches
   `secondStageCount N` between the fixed-threshold Gallagher counts at `t = 1 - ε` and `t = 1 + ε`
   up to an additive `O(I₀)` error, and passes to the limit via continuity of `t ↦ 1 - exp(-t)`
   at `t = 1`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1` (Prime Number Theorem for the `n`-th prime — classical unconditional theorem; zero mention
  of `gap`, `priorMean`, `secondStageCount`, or `exp`):
  `Filter.Tendsto (fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / ((i : ℝ) * Real.log (i : ℝ)))`
  `Filter.atTop (nhds 1)`. Alone supplies no information about the distribution of prime gaps
  around their average.
- `H2` (Gallagher's 1976 Exponential Distribution Law for normalized prime gaps — conditional on
  Hardy-Littlewood prime `k`-tuple hypotheses; zero mention of `priorMean` or `secondStageCount`):
  for every `t > 0`, the proportion of indices `i < N` with `(gap i : ℝ) < t * Real.log (i : ℝ)`
  tends to `1 - Real.exp (-t)`. Alone does not identify `priorMean i` with `Real.log (i : ℝ)`.
-/

open scoped BigOperators

namespace OMA.R_mo_271702_R1

open OMA.S_mo_271702

/-- Prime Number Theorem for the `i`-th prime: `p_i / (i * log i) → 1`. -/
def H1 : Prop :=
  Filter.Tendsto (fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / ((i : ℝ) * Real.log (i : ℝ)))
    Filter.atTop (nhds 1)

/-- Gallagher's exponential law for normalized prime gaps: for every `t > 0`,
`#{i < N | gap i < t * log i} / N → 1 - exp(-t)`. -/
def H2 : Prop :=
  open Classical in
  ∀ t : ℝ, 0 < t →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun i => (gap i : ℝ) < t * Real.log (i : ℝ))).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds (1 - Real.exp (-t)))

section

/-- The 0-th prime is `2`. -/
theorem nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two

/-- The prime enumeration `i ↦ Nat.nth Nat.Prime i` is strictly increasing. -/
theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Every prime gap is at least `1`. -/
theorem one_le_gap (i : ℕ) : 1 ≤ gap i := by
  unfold gap
  have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    nth_prime_strictMono (Nat.lt_succ_self i)
  omega

/-- For `i ≥ 1`, both `p_i` and `p_{i+1}` are odd primes, so `gap i ≥ 2`. -/
theorem two_le_gap_of_pos {i : ℕ} (hi : 1 ≤ i) : 2 ≤ gap i := by
  unfold gap
  have hp1 : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  have hp2 : (Nat.nth Nat.Prime (i + 1)).Prime := Nat.prime_nth_prime (i + 1)
  have h2lt1 : 2 < Nat.nth Nat.Prime i := by
    rw [← nth_prime_zero]
    exact nth_prime_strictMono (by omega)
  have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    nth_prime_strictMono (Nat.lt_succ_self i)
  have hodd1 : Odd (Nat.nth Nat.Prime i) := hp1.odd_of_ne_two (by omega)
  have hodd2 : Odd (Nat.nth Nat.Prime (i + 1)) := hp2.odd_of_ne_two (by omega)
  rcases hodd1 with ⟨a, ha⟩
  rcases hodd2 with ⟨b, hb⟩
  omega

/-- Exact natural-number telescoping identity for the sum of the first `k` prime gaps. -/
theorem sum_gap_nat (k : ℕ) : ∑ j ∈ Finset.range k, gap j = Nat.nth Nat.Prime k - 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold gap
    have h2le : 2 ≤ Nat.nth Nat.Prime k := by
      rw [← nth_prime_zero]
      exact nth_prime_strictMono.monotone (Nat.zero_le k)
    have hle : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (k + 1) :=
      nth_prime_strictMono.monotone (Nat.le_succ k)
    omega

/-- Real-valued telescoping identity `∑ j < k, gap j = p_k - 2`. -/
theorem sum_gap_real (k : ℕ) :
    ∑ j ∈ Finset.range k, (gap j : ℝ) = (Nat.nth Nat.Prime k : ℝ) - 2 := by
  have h2le : 2 ≤ Nat.nth Nat.Prime k := by
    rw [← nth_prime_zero]
    exact nth_prime_strictMono.monotone (Nat.zero_le k)
  have hnat := sum_gap_nat k
  have hcast : ((∑ j ∈ Finset.range k, gap j : ℕ) : ℝ) =
      ((Nat.nth Nat.Prime k - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sum] at hcast
  rw [hcast, Nat.cast_sub h2le]
  norm_num

/-- Exact closed form of `priorMean i` for all `i ≥ 2`. -/
theorem priorMean_eq {i : ℕ} (hi : 2 ≤ i) :
    priorMean i = ((Nat.nth Nat.Prime (i - 1) : ℝ) - 2) / ((i - 1 : ℕ) : ℝ) := by
  have _ := hi
  unfold priorMean
  rw [sum_gap_real]

/-- Exact exponential integral identity `∫_0^1 exp(-t) dt = 1 - exp(-1)`. -/
theorem integral_exp_neg_zero_one :
    ∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1) := by
  have h : ∫ t in (0 : ℝ)..1, Real.exp (-t) = ∫ t in (-1 : ℝ)..0, Real.exp t := by
    simp
  rw [h, integral_exp, Real.exp_zero]

/-- Explicit small-index certifications of `gap` and `priorMean`. -/
theorem small_gap_and_priorMean_values :
    gap 0 = 1 ∧ gap 1 = 2 ∧ gap 2 = 2 ∧ priorMean 2 = 1 ∧ priorMean 3 = 3 / 2 := by
  have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
  have hp2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  have hp3 : Nat.nth Nat.Prime 3 = 7 := by
    have hcount : Nat.count Nat.Prime 7 = 3 := by decide
    have h7 := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 7)
    rwa [hcount] at h7
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [gap, hp0, hp1]
  · simp [gap, hp1, hp2]
  · simp [gap, hp2, hp3]
  · rw [priorMean_eq (by omega)]
    simp [hp1]
    norm_num
  · rw [priorMean_eq (by omega)]
    simp [hp2]
    norm_num

/-- Shifting the logarithm by one index has asymptotic ratio `1`:
`log (i - 1) / log i → 1`. -/
theorem log_pred_div_log_tendsto_one :
    Filter.Tendsto (fun i : ℕ => Real.log ((i - 1 : ℕ) : ℝ) / Real.log (i : ℝ))
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun i : ℕ => (1 : ℝ) / (i : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hrat : Filter.Tendsto (fun i : ℕ => (1 : ℝ) - 1 / (i : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hlograt :
      Filter.Tendsto (fun i : ℕ => Real.log ((1 : ℝ) - 1 / (i : ℝ))) Filter.atTop (nhds 0) := by
    have h1 :
        Filter.Tendsto (Real.log ∘ fun i : ℕ => (1 : ℝ) - 1 / (i : ℝ))
          Filter.atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hrat
    rw [Real.log_one] at h1
    exact h1
  have hlog_atTop : Filter.Tendsto (fun i : ℕ => Real.log (i : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hquot :
      Filter.Tendsto (fun i : ℕ => Real.log ((1 : ℝ) - 1 / (i : ℝ)) / Real.log (i : ℝ))
        Filter.atTop (nhds 0) :=
    hlograt.div_atTop hlog_atTop
  have hsum :
      Filter.Tendsto (fun i : ℕ => 1 + Real.log ((1 : ℝ) - 1 / (i : ℝ)) / Real.log (i : ℝ))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hquot
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with i hi
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hlog_ne : Real.log (i : ℝ) ≠ 0 := by
    have h1lt : (1 : ℝ) < (i : ℝ) := by
      have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith
    exact ne_of_gt (Real.log_pos h1lt)
  have hcast_pred : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have hsub_eq : (1 : ℝ) - 1 / (i : ℝ) = ((i : ℝ) - 1) / (i : ℝ) := by
    field_simp [hi0]
  rw [hcast_pred, hsub_eq, Real.log_div (ne_of_gt hi1_pos) hi0]
  field_simp [hlog_ne]
  ring

/-- The Prime Number Theorem (`H1`) implies `priorMean i / log i → 1`. -/
theorem priorMean_div_log_tendsto_one (h1 : H1) :
    Filter.Tendsto (fun i : ℕ => priorMean i / Real.log (i : ℝ)) Filter.atTop (nhds 1) := by
  have hpred : Filter.Tendsto (fun i : ℕ => i - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + 1, fun i hi => by omega⟩
  have h1_shift :
      Filter.Tendsto
        (fun i : ℕ => (Nat.nth Nat.Prime (i - 1) : ℝ) /
          (((i - 1 : ℕ) : ℝ) * Real.log ((i - 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 1) :=
    h1.comp hpred
  have hdenom_atTop :
      Filter.Tendsto (fun i : ℕ => ((i - 1 : ℕ) : ℝ) * Real.log (i : ℝ))
        Filter.atTop Filter.atTop := by
    have h1a : Filter.Tendsto (fun i : ℕ => ((i - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hpred
    have h2a : Filter.Tendsto (fun i : ℕ => Real.log (i : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.atTop_mul_atTop₀ h1a h2a
  have htwo_zero :
      Filter.Tendsto (fun i : ℕ => (2 : ℝ) / (((i - 1 : ℕ) : ℝ) * Real.log (i : ℝ)))
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hdenom_atTop
  have hmain_term :
      Filter.Tendsto
        (fun i : ℕ =>
          ((Nat.nth Nat.Prime (i - 1) : ℝ) /
            (((i - 1 : ℕ) : ℝ) * Real.log ((i - 1 : ℕ) : ℝ))) *
          (Real.log ((i - 1 : ℕ) : ℝ) / Real.log (i : ℝ)) -
          (2 : ℝ) / (((i - 1 : ℕ) : ℝ) * Real.log (i : ℝ)))
        Filter.atTop (nhds 1) := by
    simpa using (h1_shift.mul log_pred_div_log_tendsto_one).sub htwo_zero
  refine hmain_term.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with i hi
  rw [priorMean_eq (by omega)]
  have hi1_ne : ((i - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 2 ≤ i - 1 := by omega
    positivity
  have hlog_pred_ne : Real.log ((i - 1 : ℕ) : ℝ) ≠ 0 := by
    have h1lt : (1 : ℝ) < ((i - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < i - 1 by omega)
    exact ne_of_gt (Real.log_pos h1lt)
  have hlog_ne : Real.log (i : ℝ) ≠ 0 := by
    have h1lt : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
    exact ne_of_gt (Real.log_pos h1lt)
  field_simp [hi1_ne, hlog_pred_ne, hlog_ne]

/-- Exact finite-set counting sandwich comparing `secondStageCount N` to the fixed-threshold
normalized prime-gap counts at `1 ± ε` once `priorMean i` lies inside `(1 ± ε) * log i`
for all `i ≥ I₀`. -/
theorem secondStageCount_sandwich {ε : ℝ} {I₀ : ℕ}
    (hband : ∀ i : ℕ, I₀ ≤ i →
      (1 - ε) * Real.log (i : ℝ) ≤ priorMean i ∧
      priorMean i ≤ (1 + ε) * Real.log (i : ℝ))
    (N : ℕ) :
    open Classical in
    ((((Finset.range N).filter
        (fun i => (gap i : ℝ) < (1 - ε) * Real.log (i : ℝ))).card : ℝ) -
        ((I₀ + 1 : ℕ) : ℝ) ≤ (secondStageCount N : ℝ)) ∧
    ((secondStageCount N : ℝ) ≤
      (((Finset.range N).filter
        (fun i => (gap i : ℝ) < (1 + ε) * Real.log (i : ℝ))).card : ℝ) + (I₀ : ℝ)) := by
  classical
  let A : Finset ℕ := (Finset.range N).filter (fun i => (gap i : ℝ) < (1 - ε) * Real.log (i : ℝ))
  let B : Finset ℕ := (Finset.range (N - 1)).filter (fun i => (gap i : ℝ) < priorMean i)
  let C : Finset ℕ := (Finset.range N).filter (fun i => (gap i : ℝ) < (1 + ε) * Real.log (i : ℝ))
  have hB_eq : secondStageCount N = B.card := by
    unfold secondStageCount
    congr 1
  rw [hB_eq]
  change (A.card : ℝ) - ((I₀ + 1 : ℕ) : ℝ) ≤ (B.card : ℝ) ∧
    (B.card : ℝ) ≤ (C.card : ℝ) + (I₀ : ℝ)
  constructor
  · have hsub : A ⊆ B ∪ (Finset.range I₀ ∪ {N - 1}) := by
      intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_range] at hi
      by_cases hiI : i < I₀
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hiI))
      · by_cases hiN : i < N - 1
        · refine Finset.mem_union_left _ ?_
          simp only [B, Finset.mem_filter, Finset.mem_range]
          exact ⟨hiN, lt_of_lt_of_le hi.2 (hband i (by omega)).1⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [Finset.mem_singleton]
          omega
    have hcard : A.card ≤ B.card + (I₀ + 1) := by
      calc
        A.card ≤ (B ∪ (Finset.range I₀ ∪ {N - 1})).card := Finset.card_le_card hsub
        _ ≤ B.card + (Finset.range I₀ ∪ {N - 1}).card := Finset.card_union_le _ _
        _ ≤ B.card + ((Finset.range I₀).card + ({N - 1} : Finset ℕ).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = B.card + (I₀ + 1) := by simp
    have hcast : (A.card : ℝ) ≤ (B.card : ℝ) + ((I₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    linarith
  · have hsub : B ⊆ C ∪ Finset.range I₀ := by
      intro i hi
      simp only [B, Finset.mem_filter, Finset.mem_range] at hi
      by_cases hiI : i < I₀
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr hiI)
      · refine Finset.mem_union_left _ ?_
        simp only [C, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, lt_of_lt_of_le hi.2 (hband i (by omega)).2⟩
    have hcard : B.card ≤ C.card + I₀ := by
      calc
        B.card ≤ (C ∪ Finset.range I₀).card := Finset.card_le_card hsub
        _ ≤ C.card + (Finset.range I₀).card := Finset.card_union_le _ _
        _ = C.card + I₀ := by simp
    have hcast : (B.card : ℝ) ≤ (C.card : ℝ) + (I₀ : ℝ) := by exact_mod_cast hcard
    linarith

end

/-- Main reduction of `mo-271702` from `H1` (Prime Number Theorem for `p_i`) and `H2`
(Gallagher's exponential distribution law for normalized prime gaps). -/
theorem main : H1 → H2 → (
    Filter.Tendsto (fun N : ℕ => (secondStageCount N : ℝ) / (N : ℝ))
    Filter.atTop (nhds (1 - Real.exp (-1)))) := by
  classical
  intro h1 h2
  have hmean := priorMean_div_log_tendsto_one h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let g : ℝ → ℝ := fun t => 1 - Real.exp (-t)
  have hg_cont : Continuous g := by fun_prop
  have hcont_at : Filter.Tendsto g (nhds 1) (nhds (g 1)) := hg_cont.continuousAt.tendsto
  rw [Metric.tendsto_nhds_nhds] at hcont_at
  rcases hcont_at (δ / 2) (by linarith) with ⟨η, hη_pos, hη⟩
  let ε : ℝ := min (η / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_ltη : ε < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  have hdist_lo : |g (1 - ε) - g 1| < δ / 2 := by
    have := hη (x := 1 - ε) (by
      rw [Real.dist_eq]
      simpa [abs_of_pos hε_pos] using hε_ltη)
    rwa [Real.dist_eq] at this
  have hdist_hi : |g (1 + ε) - g 1| < δ / 2 := by
    have := hη (x := 1 + ε) (by
      rw [Real.dist_eq]
      simpa [abs_of_pos hε_pos] using hε_ltη)
    rwa [Real.dist_eq] at this
  have hI₀_ex :
      ∃ I₀ : ℕ, 2 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i →
        |priorMean i / Real.log (i : ℝ) - 1| < ε := by
    rw [Metric.tendsto_atTop] at hmean
    rcases hmean ε hε_pos with ⟨I₁, hI₁⟩
    refine ⟨max I₁ 2, le_max_right _ _, fun i hi => ?_⟩
    have := hI₁ i (le_trans (le_max_left _ _) hi)
    rwa [Real.dist_eq] at this
  rcases hI₀_ex with ⟨I₀, hI₀2, hI₀⟩
  have hband : ∀ i : ℕ, I₀ ≤ i →
      (1 - ε) * Real.log (i : ℝ) ≤ priorMean i ∧
      priorMean i ≤ (1 + ε) * Real.log (i : ℝ) := by
    intro i hi
    have hlog_pos : 0 < Real.log (i : ℝ) := by
      have h1lt : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
      exact Real.log_pos h1lt
    have habs := hI₀ i hi
    rw [abs_lt] at habs
    have hmul1 : (1 - ε) * Real.log (i : ℝ) < (priorMean i / Real.log (i : ℝ)) * Real.log (i : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hlog_pos
    have hmul2 : (priorMean i / Real.log (i : ℝ)) * Real.log (i : ℝ) < (1 + ε) * Real.log (i : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hlog_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hlog_pos)] at hmul1 hmul2
    exact ⟨le_of_lt hmul1, le_of_lt hmul2⟩
  have hlo_lim := h2 (1 - ε) h1m_pos
  have hhi_lim := h2 (1 + ε) h1p_pos
  rw [Metric.tendsto_atTop] at hlo_lim hhi_lim
  rcases hlo_lim (δ / 4) (by linarith) with ⟨N₁, hN₁⟩
  rcases hhi_lim (δ / 4) (by linarith) with ⟨N₂, hN₂⟩
  obtain ⟨N₃, hN₃⟩ :
      ∃ N₃ : ℕ, 1 ≤ N₃ ∧ ∀ N : ℕ, N₃ ≤ N → ((I₀ + 1 : ℕ) : ℝ) / (N : ℝ) < δ / 4 := by
    have ht : Filter.Tendsto (fun N : ℕ => ((I₀ + 1 : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop] at ht
    rcases ht (δ / 4) (by linarith) with ⟨M, hM⟩
    refine ⟨max M 1, le_max_right _ _, fun N hN => ?_⟩
    have h1' := hM N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1'
    exact h1'
  refine ⟨max (max N₁ N₂) N₃, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans hN₃.1 hN3
    positivity
  have hsand := secondStageCount_sandwich hband N
  have hlo_div :
      (((Finset.range N).filter
          (fun i => (gap i : ℝ) < (1 - ε) * Real.log (i : ℝ))).card : ℝ) / (N : ℝ) -
        ((I₀ + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (secondStageCount N : ℝ) / (N : ℝ) := by
    have := div_le_div_of_nonneg_right hsand.1 (le_of_lt hNpos)
    simpa [sub_div] using this
  have hhi_div :
      (secondStageCount N : ℝ) / (N : ℝ) ≤
        (((Finset.range N).filter
          (fun i => (gap i : ℝ) < (1 + ε) * Real.log (i : ℝ))).card : ℝ) / (N : ℝ) +
        (I₀ : ℝ) / (N : ℝ) := by
    have := div_le_div_of_nonneg_right hsand.2 (le_of_lt hNpos)
    simpa [add_div] using this
  have herr_hi : (I₀ : ℝ) / (N : ℝ) < δ / 4 := by
    have hle : (I₀ : ℝ) / (N : ℝ) ≤ ((I₀ + 1 : ℕ) : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
      exact_mod_cast (Nat.le_succ I₀)
    exact lt_of_le_of_lt hle (hN₃.2 N hN3)
  have herr_lo : ((I₀ + 1 : ℕ) : ℝ) / (N : ℝ) < δ / 4 := hN₃.2 N hN3
  have ha1 := hN₁ N hN1
  have ha2 := hN₂ N hN2
  rw [Real.dist_eq, abs_lt] at ha1 ha2
  rw [abs_lt] at hdist_lo hdist_hi
  rw [Real.dist_eq, abs_lt]
  change -(δ) < (secondStageCount N : ℝ) / (N : ℝ) - g 1 ∧
    (secondStageCount N : ℝ) / (N : ℝ) - g 1 < δ
  constructor <;> linarith

end OMA.R_mo_271702_R1
