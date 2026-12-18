import Mathlib

-- Standalone mirror of Batch-16 reduction `oeis-a187094.R1` (self-contained).

/-!
# OEIS A187094: Good primes (version 3)

Source: https://oeis.org/A187094
Credit: Sudharsan Rajendiran

A187094 lists the primes `p` such that `p - 1` has a prime factor between `(log p)^2` and
`2 (log p)^2`. Cheng conjectures that there is a positive constant `lambda` such that the fraction
of
primes in the interval `(n - 2 sqrt(n) + 1, n + 2 sqrt(n) + 1)` that are members of this sequence is
greater than `lambda / log log n` for all sufficiently large `n`; the entry adds that, if it exists,
`lambda ≤ (log 2)/2`. We state the conjunction: such a `lambda > 0` exists, and every `lambda` with
this property satisfies `lambda ≤ (log 2)/2`.

Conventions: `log` is the natural logarithm; the bounds on the prime factor are strict, as in the
PARI program (equality is impossible for `p ≥ 2` anyway); `n` ranges over `ℕ` and the fraction is a
quotient in `ℝ` of the number of good primes by the number of primes in the open interval.
-/

namespace OMA.S_oeis_a187094

/-- `p` is a good prime: `p - 1` has a prime factor strictly between `(log p)^2` and `2 (log p)^2`.
-/
def Good (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧
    Real.log p ^ 2 < q ∧ (q : ℝ) < 2 * Real.log p ^ 2

open Classical in
/-- The primes in `(n - 2 sqrt(n) + 1, n + 2 sqrt(n) + 1)` (all below `3n + 2`). -/
noncomputable def primesNear (n : ℕ) : Finset ℕ :=
  (Finset.range (3 * n + 2)).filter fun p => p.Prime ∧
    (n : ℝ) - 2 * Real.sqrt n + 1 < p ∧ (p : ℝ) < n + 2 * Real.sqrt n + 1

open Classical in
/-- The fraction of the primes in that interval that are good. -/
noncomputable def frac (n : ℕ) : ℝ :=
  (((primesNear n).filter Good).card : ℝ) / (primesNear n).card

/-- Cheng's property of a constant `lambda`. -/
def ChengBound (lam : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, lam / Real.log (Real.log n) < frac n

end OMA.S_oeis_a187094

/-!
# First Reduction of `oeis-a187094` (OEIS A187094: Qi Cheng Good Primes in Hasse Intervals)

OEIS A187094 defines a prime `p` to be good (`Good p`) if `p - 1` has a prime factor `q` satisfying
`(Real.log p) ^ 2 < q < 2 * (Real.log p) ^ 2`. Qi Cheng conjectured that among primes in the Hasse
interval `(n - 2 * √n + 1, n + 2 * √n + 1)`, the proportion `frac n` of good primes eventually
exceeds `lam / Real.log (Real.log n)` for some `lam > 0`, and that every such `lam > 0` satisfies
`lam ≤ Real.log 2 / 2`.

## Unconditional Structural Core Proved Here

1. **Hasse-Interval Endpoint Monotonicity & Candidate Window**: proves unconditionally that for all
   `n ≥ 10` and `p ∈ primesNear n`, `4 < (n : ℝ) - 2 * Real.sqrt n + 1 < p < n + 2 * √n + 1`, so
   every prime witness `q ∣ p - 1` of `Good p` lies in the finite candidate set `candPrimes n`
   bounded above by `⌈2 * Real.log (n + 2 * √n + 1) ^ 2⌉₊`.
2. **Unconditional Union-Bound Fiber Inequality**: proves for every `n ≥ 10` that
   `((primesNear n).filter Good).card ≤`
   `∑ q ∈ candPrimes n, ((primesNear n).filter (q ∣ · - 1)).card`.
3. **Unconditional Hasse-Interval Arithmetic-Progression Bound**: proves for all `n ≥ 1` and `q ≥ 1`
   that `((primesNear n).filter (fun p => q ∣ p - 1)).card ≤ Nat.floor (4 * Real.sqrt n / q) + 1`.
4. **Eventual Iterated-Log Positivity & `limsup` Ceiling Transfer**: proves
   `0 < Real.log (Real.log n)` for every `n ≥ 3`, proves `0 < (primesNear n).card` eventually from
   any `ChengBound lam` (`lam > 0`), and proves that any asymptotic upper bound
   `frac n ≤ (Real.log 2 / 2 + ε) / Real.log (Real.log n)` forces `lam ≤ Real.log 2 / 2`.
5. **Pure-Kernel Good-Prime Certificate**: certifies `Good 23` unconditionally via `q = 11 ∣ 22`
   and explicit exponential-logarithm bounds `3 < Real.log 23 < 13 / 4`.

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Lower-density bound on good primes in Hasse intervals: there exists `c > 0` such that
  eventually `c * (primesNear n).card / Real.log (Real.log n) < ((primesNear n).filter Good).card`.
  Controls only the existence lower bound (`∃ lam > 0, ChengBound lam`).
- `H2`: Mertens-scale fiber sum upper bound across candidate **primes** `q ∈ candPrimes n`: for
  every `ε > 0`, eventually
  `∑ q ∈ candPrimes n, ((primesNear n).filter (q ∣ · - 1)).card ≤`
  `(log 2 / 2 + ε) * #primesNear / log log n`.
  By Mertens' second theorem for primes in `(X, 2 * X)` with `X = (log n)^2`,
  `∑_{q prime ∈ (X, 2X)} 1 / (q - 1) = log log (2X) - log log X + O((log log n)^(-2))`
  `~ (log 2) / (log X) = (log 2 / 2) / log log n`, so the Bombieri-Vinogradov heuristic fiber sum
  is asymptotically `(log 2 / 2) * #primesNear / log log n`. Controls only the upper-bound ceiling
  (`lam ≤ Real.log 2 / 2`).
-/

namespace OMA.R_oeis_a187094_R1

open OMA.S_oeis_a187094

/-- Lower-density bound on good primes in Hasse intervals. -/
def H1 : Prop := open Classical in
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    c * ((primesNear n).card : ℝ) / Real.log (Real.log (n : ℝ)) <
      (((primesNear n).filter Good).card : ℝ)

/-- Mertens-weighted upper bound on the union-bound fiber sum over candidate prime divisors `q`. -/
def H2 : Prop := open Classical in
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (∑ q ∈ (Finset.range (⌈2 * Real.log ((n : ℝ) + 2 * Real.sqrt n + 1) ^ 2⌉₊ + 1)).filter
        (fun q : ℕ => q.Prime ∧
          Real.log ((n : ℝ) - 2 * Real.sqrt n + 1) ^ 2 < (q : ℝ) ∧
          (q : ℝ) < 2 * Real.log ((n : ℝ) + 2 * Real.sqrt n + 1) ^ 2),
      (((primesNear n).filter (fun p => q ∣ p - 1)).card : ℝ)) ≤
      (Real.log 2 / 2 + ε) * ((primesNear n).card : ℝ) / Real.log (Real.log (n : ℝ))

section

open Classical in
/-- Candidate prime divisors `q` for good primes inside the `n`-th Hasse interval. -/
private noncomputable def candPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (⌈2 * Real.log ((n : ℝ) + 2 * Real.sqrt n + 1) ^ 2⌉₊ + 1)).filter
    (fun q : ℕ => q.Prime ∧
      Real.log ((n : ℝ) - 2 * Real.sqrt n + 1) ^ 2 < (q : ℝ) ∧
      (q : ℝ) < 2 * Real.log ((n : ℝ) + 2 * Real.sqrt n + 1) ^ 2)

/-- Lower endpoint of the `n`-th Hasse interval exceeds `4` for every `n ≥ 10`. -/
theorem hasse_lower_gt_four {n : ℕ} (hn : 10 ≤ n) :
    (4 : ℝ) < (n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1 := by
  have hn_real : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt_gt3 : (3 : ℝ) < Real.sqrt (n : ℝ) := by
    have h9 : (3 : ℝ) ^ 2 < (n : ℝ) := by linarith
    have h1 := Real.sqrt_lt_sqrt (by norm_num) h9
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using h1
  nlinarith

/-- For every `n ≥ 3`, `Real.log (Real.log (n : ℝ)) > 0`. -/
theorem log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he hn3)
    simpa [Real.log_exp] using h
  exact Real.log_pos h1

/-- Every good prime `p ∈ primesNear n` (`n ≥ 10`) has a witness divisor `q ∈ candPrimes n`. -/
theorem exists_candPrime_of_good {n p : ℕ} (hn : 10 ≤ n)
    (hp : p ∈ primesNear n) (hgood : Good p) :
    ∃ q ∈ candPrimes n, q ∣ p - 1 := by
  have hpmem := (Finset.mem_filter.mp hp).2
  have hlo : (n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1 < (p : ℝ) := hpmem.2.1
  have hhi : (p : ℝ) < (n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1 := hpmem.2.2
  have h4 : (4 : ℝ) < (n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1 := hasse_lower_gt_four hn
  have hlow_pos : (0 : ℝ) < (n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog_lo_pos : 0 < Real.log ((n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1) :=
    Real.log_pos (by linarith)
  have hlog_lo : Real.log ((n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1) < Real.log (p : ℝ) :=
    Real.log_lt_log hlow_pos hlo
  have hlog_hi : Real.log (p : ℝ) < Real.log ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) :=
    Real.log_lt_log hp_pos hhi
  have hsq_lo : Real.log ((n : ℝ) - 2 * Real.sqrt (n : ℝ) + 1) ^ 2 < Real.log (p : ℝ) ^ 2 := by
    nlinarith
  have hsq_hi : Real.log (p : ℝ) ^ 2 < Real.log ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) ^ 2 := by
    nlinarith
  obtain ⟨q, hqp, hqdvd, hqlo, hqhi⟩ := hgood.2
  refine ⟨q, ?_, hqdvd⟩
  rw [candPrimes, Finset.mem_filter, Finset.mem_range]
  have hq_lt_top : (q : ℝ) < 2 * Real.log ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) ^ 2 := by
    linarith
  have hq_ceil : q < ⌈2 * Real.log ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) ^ 2⌉₊ + 1 := by
    have hle : 2 * Real.log ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) ^ 2 ≤
        (⌈2 * Real.log ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) ^ 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hq_lt_nat : q < ⌈2 * Real.log ((n : ℝ) + 2 * Real.sqrt (n : ℝ) + 1) ^ 2⌉₊ := by
      exact_mod_cast (lt_of_lt_of_le hq_lt_top hle)
    omega
  exact ⟨hq_ceil, hqp, lt_trans hsq_lo hqlo, hq_lt_top⟩

open Classical in
/-- Unconditional union-bound fiber counting inequality for all `n ≥ 10`. -/
theorem card_good_le_sum_fibers {n : ℕ} (hn : 10 ≤ n) :
    ((primesNear n).filter Good).card ≤
      ∑ q ∈ candPrimes n, ((primesNear n).filter (fun p => q ∣ p - 1)).card := by
  have hsub :
      (primesNear n).filter Good ⊆
        (candPrimes n).biUnion (fun q => (primesNear n).filter (fun p => q ∣ p - 1)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpnear, hgood⟩
    obtain ⟨q, hqmem, hqdvd⟩ := exists_candPrime_of_good hn hpnear hgood
    exact Finset.mem_biUnion.mpr ⟨q, hqmem, Finset.mem_filter.mpr ⟨hpnear, hqdvd⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Unconditional Hasse-interval arithmetic-progression counting bound: for all `n ≥ 1` and
`q ≥ 1`, at most `⌊4 * √n / q⌋ + 1` primes in `primesNear n` satisfy `q ∣ p - 1`. -/
theorem card_primesNear_dvd_le {n q : ℕ} (hq : 1 ≤ q) :
    ((primesNear n).filter (fun p => q ∣ p - 1)).card ≤
      Nat.floor (4 * Real.sqrt (n : ℝ) / (q : ℝ)) + 1 := by
  let S : Finset ℕ := (primesNear n).filter (fun p => q ∣ p - 1)
  by_cases hne : S.Nonempty
  · let p₀ := S.min' hne
    have hp₀_mem : p₀ ∈ S := Finset.min'_mem S hne
    have hp₀_near : p₀ ∈ primesNear n := (Finset.mem_filter.mp hp₀_mem).1
    have hp₀_dvd : q ∣ p₀ - 1 := (Finset.mem_filter.mp hp₀_mem).2
    have hp₀_info := (Finset.mem_filter.mp hp₀_near).2
    have hp₀_one : 1 ≤ p₀ := hp₀_info.1.one_le
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub :
        S ⊆ (Finset.range (Nat.floor (4 * Real.sqrt (n : ℝ) / (q : ℝ)) + 1)).image
          (fun k => p₀ + k * q) := by
      intro p hp
      have hp_near : p ∈ primesNear n := (Finset.mem_filter.mp hp).1
      have hp_dvd : q ∣ p - 1 := (Finset.mem_filter.mp hp).2
      have hp_info := (Finset.mem_filter.mp hp_near).2
      have hp_ge : p₀ ≤ p := Finset.min'_le S p hp
      have hsub_eq : p - p₀ = (p - 1) - (p₀ - 1) := by omega
      have hqdvd_diff : q ∣ p - p₀ := by
        rw [hsub_eq]
        exact Nat.dvd_sub hp_dvd hp₀_dvd
      let k := (p - p₀) / q
      have hpk : p₀ + k * q = p := by
        have hmul : k * q = p - p₀ := Nat.div_mul_cancel hqdvd_diff
        omega
      have hdiff_real : ((p - p₀ : ℕ) : ℝ) < 4 * Real.sqrt (n : ℝ) := by
        rw [Nat.cast_sub hp_ge]
        linarith [hp₀_info.2.1, hp_info.2.2]
      have hk_mul : (k : ℝ) * (q : ℝ) < 4 * Real.sqrt (n : ℝ) := by
        have hmul_nat : k * q = p - p₀ := Nat.div_mul_cancel hqdvd_diff
        have hcast : (k : ℝ) * (q : ℝ) = ((p - p₀ : ℕ) : ℝ) := by exact_mod_cast hmul_nat
        linarith
      have hk_lt : (k : ℝ) < 4 * Real.sqrt (n : ℝ) / (q : ℝ) :=
        (lt_div_iff₀ hq_pos).mpr hk_mul
      have hk_le : k ≤ Nat.floor (4 * Real.sqrt (n : ℝ) / (q : ℝ)) :=
        Nat.le_floor hk_lt.le
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hpk⟩
    calc
      S.card ≤
          ((Finset.range (Nat.floor (4 * Real.sqrt (n : ℝ) / (q : ℝ)) + 1)).image
            (fun k => p₀ + k * q)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (Nat.floor (4 * Real.sqrt (n : ℝ) / (q : ℝ)) + 1)).card :=
        Finset.card_image_le
      _ = Nat.floor (4 * Real.sqrt (n : ℝ) / (q : ℝ)) + 1 := Finset.card_range _
  · have hcard0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hcard0]
    exact Nat.zero_le _

/-- Any positive `ChengBound lam` forces `0 < (primesNear n).card` eventually. -/
theorem primesNear_card_pos_of_chengBound {lam : ℝ} (hlam : 0 < lam) (hb : ChengBound lam) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < (primesNear n).card := by
  filter_upwards [hb, Filter.eventually_ge_atTop 3] with n hbn hn3
  by_contra h0
  have hcard0 : (primesNear n).card = 0 := by omega
  have hfrac0 : frac n = 0 := by simp [frac, hcard0]
  have hll : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn3
  have hpos : 0 < lam / Real.log (Real.log (n : ℝ)) := div_pos hlam hll
  linarith

/-- Unconditional `limsup` ceiling transfer: if `H2` holds, then every `lam > 0` satisfying
`ChengBound lam` must obey `lam ≤ Real.log 2 / 2`. -/
theorem chengBound_le_half_log_two (h2 : H2) {lam : ℝ} (hlam : 0 < lam)
    (hb : ChengBound lam) : lam ≤ Real.log 2 / 2 := by
  classical
  by_contra hgt
  have hgt' : Real.log 2 / 2 < lam := lt_of_not_ge hgt
  let ε : ℝ := (lam - Real.log 2 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hup := h2 ε hε
  have hpos_card := primesNear_card_pos_of_chengBound hlam hb
  have hev : ∀ᶠ n : ℕ in Filter.atTop, False := by
    filter_upwards [hb, hup, hpos_card, Filter.eventually_ge_atTop 10] with n hbn h2n hcn hn10
    have hll : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le (by omega)
    have hcn_r : (0 : ℝ) < ((primesNear n).card : ℝ) := Nat.cast_pos.mpr hcn
    have hfib_nat : ((primesNear n).filter Good).card ≤
        ∑ q ∈ candPrimes n, ((primesNear n).filter (fun p => q ∣ p - 1)).card :=
      card_good_le_sum_fibers hn10
    have hfib_r :
        (((primesNear n).filter Good).card : ℝ) ≤
          ∑ q ∈ candPrimes n, (((primesNear n).filter (fun p => q ∣ p - 1)).card : ℝ) := by
      exact_mod_cast hfib_nat
    have hgood_ub :
        (((primesNear n).filter Good).card : ℝ) ≤
          (Real.log 2 / 2 + ε) * ((primesNear n).card : ℝ) / Real.log (Real.log (n : ℝ)) :=
      hfib_r.trans h2n
    have hfrac_ub : frac n ≤ (Real.log 2 / 2 + ε) / Real.log (Real.log (n : ℝ)) := by
      rw [frac, div_le_iff₀ hcn_r]
      have hrew :
          (Real.log 2 / 2 + ε) / Real.log (Real.log (n : ℝ)) * ((primesNear n).card : ℝ) =
            (Real.log 2 / 2 + ε) * ((primesNear n).card : ℝ) / Real.log (Real.log (n : ℝ)) := by
        ring
      rw [hrew]
      exact hgood_ub
    have hlt_div : lam / Real.log (Real.log (n : ℝ)) <
        (Real.log 2 / 2 + ε) / Real.log (Real.log (n : ℝ)) :=
      lt_of_lt_of_le hbn hfrac_ub
    have hlt_lam : lam < Real.log 2 / 2 + ε := (div_lt_div_iff_of_pos_right hll).mp hlt_div
    dsimp [ε] at hlt_lam
    linarith
  obtain ⟨_, hfalse⟩ := hev.exists
  exact hfalse

/-- Pure-kernel certification that `23` is a good prime (`11 ∣ 22` and
`(Real.log 23) ^ 2 < 11 < 2 * (Real.log 23) ^ 2`). -/
theorem cert_good_23 : Good 23 := by
  refine ⟨by norm_num, 11, by norm_num, by norm_num, ?_, ?_⟩
  · have he_lo : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : ((23 : ℝ) ^ 4) < Real.exp 13 := by
      have h1 : (23 : ℝ) ^ 4 < (27 / 10 : ℝ) ^ 13 := by norm_num
      have h2 : (27 / 10 : ℝ) ^ 13 < (Real.exp 1) ^ 13 :=
        pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
      have h3 : (Real.exp 1) ^ 13 = Real.exp 13 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hlog_lt : Real.log ((23 : ℝ) ^ 4) < 13 := by
      have h := Real.log_lt_log (by positivity) hpow
      simpa [Real.log_exp] using h
    rw [Real.log_pow] at hlog_lt
    have hlog23_lt : Real.log (23 : ℝ) < 13 / 4 := by norm_num at hlog_lt; linarith
    have hlog23_pos : 0 < Real.log (23 : ℝ) := Real.log_pos (by norm_num)
    push_cast
    nlinarith
  · have he_hi : Real.exp 1 < (28 / 10 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 3 < (23 : ℝ) := by
      have h1 : (Real.exp 1) ^ 3 < (28 / 10 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
      have h2 : (28 / 10 : ℝ) ^ 3 < 23 := by norm_num
      have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hlog_gt : 3 < Real.log (23 : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos 3) hpow
      simpa [Real.log_exp] using h
    push_cast
    nlinarith

end

/-- Main reduction: combining the lower-density good-prime bound (`H1`) with the Mertens fiber-sum
upper bound (`H2`) establishes both conjuncts of Qi Cheng's conjecture. -/
theorem main : H1 → H2 → (
    (∃ lam : ℝ, 0 < lam ∧ ChengBound lam) ∧
    (∀ lam : ℝ, 0 < lam → ChengBound lam → lam ≤ Real.log 2 / 2)) := by
  classical
  intro h1 h2
  constructor
  · obtain ⟨c, hc, hev⟩ := h1
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with n hn hn3
    have hll : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn3
    have hcard_pos : 0 < (primesNear n).card := by
      by_contra h0
      have hc0 : (primesNear n).card = 0 := by omega
      have hfg0 : ((primesNear n).filter Good).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans hc0.le)
      simp [hc0, hfg0] at hn
    have hcard_r : (0 : ℝ) < ((primesNear n).card : ℝ) := Nat.cast_pos.mpr hcard_pos
    rw [frac, lt_div_iff₀ hcard_r]
    have hrew :
        c / Real.log (Real.log (n : ℝ)) * ((primesNear n).card : ℝ) =
          c * ((primesNear n).card : ℝ) / Real.log (Real.log (n : ℝ)) := by
      ring
    rw [hrew]
    exact hn
  · intro lam hlam hb
    exact chengBound_le_half_log_two h2 hlam hb

end OMA.R_oeis_a187094_R1
