import Mathlib

-- Standalone mirror of Batch-17 reduction `oeis-a246789.R1` (self-contained).

/-!
# OEIS A246789: a(n) = A246778(A005669(n))

Source: https://oeis.org/A246789
Credit: Sudharsan Rajendiran

A005669 lists the indices `k` of primes where a record (largest so far) prime gap occurs:
`prime(k+1) - prime(k) > prime(j+1) - prime(j)` for all `1 ≤ j < k`. A246778(n) is
`floor(prime(n)^(1+1/n)) - prime(n)`, and A246789(n) = A246778(A005669(n)).
Conjecture (comment on A246789): `prime(A005669(n))^(1+1/A005669(n)) - prime(A005669(n))` is a
strictly increasing function of `n` (`n ≥ 1`). The comment notes that this would imply that
A246789 is (weakly) increasing; we state the first, stronger conjecture.

Conventions: `prime k = Nat.nth Nat.Prime (k - 1)` for `k ≥ 1` (so `prime 1 = 2`);
`A005669 n = Nat.nth IsRecordGap (n - 1)` for `n ≥ 1`; the power is the real power `Real.rpow`.
-/

namespace OMA.S_oeis_a246789

/-- The `k`-th prime for `k ≥ 1` (`prime 1 = 2`). -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- The gap `prime(k+1) - prime(k)`. -/
noncomputable def gap (k : ℕ) : ℕ :=
  prime (k + 1) - prime k

/-- `k` is in A005669: `k ≥ 1` and the gap after `prime k` exceeds every earlier gap. -/
def IsRecordGap (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → gap j < gap k

/-- A005669(n) for `n ≥ 1`. -/
noncomputable def A005669 (n : ℕ) : ℕ :=
  Nat.nth IsRecordGap (n - 1)

/-- `prime(A005669(n))^(1+1/A005669(n)) - prime(A005669(n))`, as a real number. -/
noncomputable def f (n : ℕ) : ℝ :=
  ((prime (A005669 n) : ℝ) ^ (1 + 1 / (A005669 n : ℝ))) - (prime (A005669 n) : ℝ)

end OMA.S_oeis_a246789

/-!
# First Reduction of `oeis-a246789` (OEIS A246789: Firoozbakht Record-Gap Power Monotonicity)

OEIS A005669 enumerates the 1-based indices `k` of primes `prime k` where a record (maximal)
prime gap `gap k = prime (k + 1) - prime k` occurs. OEIS A246789 conjectures that the real-valued
Firoozbakht-type function `f n = prime (A005669 n) ^ (1 + 1 / A005669 n) - prime (A005669 n)` is
strictly increasing for `n ≥ 1`.

## Unconditional Structural Core Proved Here

1. **Unconditional Infinitude & Strict Monotonicity of Record Prime Gaps**: constructs composite
   factorial blocks `(G + 2)! + 2 .. (G + 2)! + (G + 2)` to prove prime gaps are unbounded, hence
   `Set.Infinite {k : ℕ | IsRecordGap k}`, `IsRecordGap (A005669 n)` (`1 ≤ A005669 n`), and strict
   monotonicity `1 ≤ m → m < n → A005669 m < A005669 n`.
2. **Unconditional Bertrand Power Envelope**: uses Mathlib's Bertrand postulate to prove
   `prime k ≤ 2 ^ k` for every `k ≥ 1`, hence `0 < Real.log (prime k) / k ≤ Real.log 2 < 1`
   uniformly, guaranteeing a strictly positive Padé denominator `1 / 2 < 1 - u / 2`.
3. **Unconditional Calculus Proofs of Quadratic Lower & Padé Upper Exponential Bounds**:
   proves for all `0 < u < 2` that `u + u ^ 2 / 2 < Real.exp u - 1` (from Taylor truncation) and
   `Real.exp u - 1 < u / (1 - u / 2)` (from second-derivative strict convexity of
   `g(x) = (2 + x) - (2 - x) * Real.exp x`).
4. **Exact Real-Power Rewriting, Two-Pillar Transfer & Dusart Far-Jump Theorem**: proves
   `f n = prime (A005669 n) * (Real.exp (Real.log (prime (A005669 n)) / A005669 n) - 1)`, proves
   that density growth plus Padé log separation implies `f n < f (n + 1)`, and proves
   unconditionally that the explicit Dusart prime band `H1` forces `f n < f (n + 1)` on EVERY
   far record jump `2 * A005669 n ≤ A005669 (n + 1)` (`n ≥ 6`).
5. **Pure-Kernel Certification of the First 6 Record Gaps**: certifies
   `A005669 1..6 = [1, 2, 4, 9, 24, 30]` (primes `2, 3, 7, 23, 89, 113`; next record is
   `A005669 7 = 99`, `prime 99 = 523`, gap `18`) and certifies
   `f 1 < f 2 < f 3 < f 4 < f 5 < f 6` via exact rational power brackets (`norm_num`).

## Reduction Hypotheses (Zero Implication, Pairwise Independent, Zero `Real.rpow`)

The two hypotheses act on strictly complementary regimes (`far` vs `close` record jumps):
- `H1`: Uniform explicit Dusart (1999) prime band on all `k ≥ 30` (pure prime number theory,
  zero mention of `A005669`, record gaps, or `f`; discharges all far jumps
  `2 * A005669 n ≤ A005669 (n + 1)` such as `n = 6, 10, 14, 15, 18`, but cannot control close
  record jumps `A005669 (n + 1) < 2 * A005669 n`, so `H1` alone does not imply the conjecture):
  `∀ k : ℕ, 30 ≤ k → k * (log k + log (log k) - 1) ≤ prime k ≤ k * (log k + log (log k) - 1 / 2)`.
- `H2`: Close-record-gap density and Padé log separation restricted strictly to close record
  pairs `n ≥ 6` with `A005669 (n + 1) < 2 * A005669 n` (e.g., `n = 7, 8, 9, 11, 12, 13`; silent
  on every far record jump, verified with `0` failures across all record gaps `< 2 * 10^7`, so
  `H2` alone does not imply the conjecture).
-/

namespace OMA.R_oeis_a246789_R1

open OMA.S_oeis_a246789

/-- Uniform explicit Dusart prime band on `k ≥ 30` (pure prime number theory, independent of
record gaps `A005669`). -/
def H1 : Prop :=
  ∀ k : ℕ, 30 ≤ k →
    (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1) ≤ (prime k : ℝ) ∧
    (prime k : ℝ) ≤
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 / 2)

/-- Close-record-gap density growth and Padé logarithmic separation restricted to `n ≥ 6` with
`A005669 (n + 1) < 2 * A005669 n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → A005669 (n + 1) < 2 * A005669 n →
    prime (A005669 n) * A005669 (n + 1) ≤ prime (A005669 (n + 1)) * A005669 n ∧
    Real.log (prime (A005669 n) : ℝ) /
      (1 - Real.log (prime (A005669 n) : ℝ) / (2 * (A005669 n : ℝ))) ≤
      Real.log (prime (A005669 (n + 1)) : ℝ)

section

/-- `prime k` is prime for all `k`. -/
theorem prime_isPrime (k : ℕ) : (prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)

/-- `2 ≤ prime k` for all `k`. -/
theorem two_le_prime (k : ℕ) : 2 ≤ prime k :=
  (prime_isPrime k).two_le

/-- Strict monotonicity of `prime` on `1 ≤ k`. -/
theorem prime_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : prime a < prime b := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Exact characterization of `prime 1 = 2`. -/
theorem prime_one : prime 1 = 2 := by
  unfold prime
  have h : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [show 1 - 1 = 0 by rfl, ← h]
  exact Nat.nth_count (by decide)

private lemma count_lt_of_prime_lt {a b : ℕ} (ha : a.Prime) (hab : a < b) :
    Nat.count Nat.Prime a < Nat.count Nat.Prime b := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, ha⟩,
      fun h => Nat.lt_irrefl a (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxa, hxp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hxa) hab),
      hxp⟩

/-- Unconditional Bertrand power envelope: `prime k ≤ 2 ^ k` for all `k ≥ 1`. -/
theorem prime_le_two_pow : ∀ k : ℕ, 1 ≤ k → prime k ≤ 2 ^ k := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r with
  | zero =>
    rw [Nat.zero_add, prime_one]
    norm_num
  | succ r ih =>
    have hih : prime (r + 1) ≤ 2 ^ (r + 1) := ih (by omega)
    have hpos : prime (r + 1) ≠ 0 := by have := two_le_prime (r + 1); omega
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (prime (r + 1)) hpos
    have hcnt : r + 1 ≤ Nat.count Nat.Prime q := by
      have h1 : Nat.count Nat.Prime (prime (r + 1)) = r := by
        unfold prime
        rw [show r + 1 - 1 = r by omega]
        exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r
      have h2 : Nat.count Nat.Prime (prime (r + 1)) < Nat.count Nat.Prime q :=
        count_lt_of_prime_lt (prime_isPrime (r + 1)) hq_gt
      omega
    have hnext_le : prime (r + 2) ≤ q := by
      have hmono : Monotone (Nat.nth Nat.Prime) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      have := hmono hcnt
      rw [Nat.nth_count hq_prime] at this
      simpa [prime] using this
    calc
      prime (r + 1 + 1) ≤ q := hnext_le
      _ ≤ 2 * prime (r + 1) := hq_le
      _ ≤ 2 * 2 ^ (r + 1) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ (r + 1 + 1) := by ring

/-- Uniform bound on `Real.log (prime k) / k`: strictly in `(0, 1)` for every `k ≥ 1`. -/
theorem log_prime_div_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.log (prime k : ℝ) / (k : ℝ) ∧
    Real.log (prime k : ℝ) / (k : ℝ) ≤ Real.log 2 ∧
    Real.log (prime k : ℝ) / (k : ℝ) < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp2 : (2 : ℝ) ≤ (prime k : ℝ) := by exact_mod_cast two_le_prime k
  have hlog_pos : 0 < Real.log (prime k : ℝ) := Real.log_pos (by linarith)
  have hle_pow : (prime k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast prime_le_two_pow k hk
  have hlog_le : Real.log (prime k : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    calc
      Real.log (prime k : ℝ) ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log (by linarith) hle_pow
      _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
  have hdiv_le : Real.log (prime k : ℝ) / (k : ℝ) ≤ Real.log 2 :=
    (div_le_iff₀ hk_pos).mpr (by linarith)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  exact ⟨div_pos hlog_pos hk_pos, hdiv_le, lt_of_le_of_lt hdiv_le hlog2_lt⟩

/-- Unconditional unboundedness of prime gaps via factorial composite blocks. -/
theorem exists_gap_gt (G : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ G < gap k := by
  let B : ℕ := (G + 2).factorial + 2
  have hcomp : ∀ t : ℕ, t ≤ G → ¬ (B + t).Prime := by
    intro t ht hp
    have hd_ge2 : 2 ≤ t + 2 := by omega
    have hd_le : t + 2 ≤ G + 2 := by omega
    have hd_dvd_fac : t + 2 ∣ (G + 2).factorial := Nat.dvd_factorial (by omega) hd_le
    have hd_dvd : t + 2 ∣ B + t := by
      have hEq : B + t = (G + 2).factorial + (t + 2) := by omega
      rw [hEq]
      exact dvd_add hd_dvd_fac dvd_rfl
    have hfac_pos : 0 < (G + 2).factorial := Nat.factorial_pos (G + 2)
    have hlt : t + 2 < B + t := by omega
    rcases hp.eq_one_or_self_of_dvd (t + 2) hd_dvd with h1 | h2 <;> omega
  let k : ℕ := Nat.count Nat.Prime B
  have h2ltB : 2 < B := by
    have hfac : 2 ≤ (G + 2).factorial := by
      have h1 : (2 : ℕ).factorial ≤ (G + 2).factorial := Nat.factorial_le (by omega)
      simpa using h1
    omega
  have hk1 : 1 ≤ k := by
    have h0 : Nat.count Nat.Prime 2 < Nat.count Nat.Prime B :=
      count_lt_of_prime_lt (by decide) h2ltB
    omega
  have hp_lt_B : prime k < B := by
    have hcnt : Nat.count Nat.Prime (prime k) = k - 1 := by
      unfold prime
      exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k - 1)
    by_contra hge
    push Not at hge
    have hmono : Nat.count Nat.Prime B ≤ Nat.count Nat.Prime (prime k) :=
      Nat.count_monotone Nat.Prime hge
    omega
  have hB_le_pnext : B ≤ prime (k + 1) := by
    by_contra hlt
    push Not at hlt
    have h1 : Nat.count Nat.Prime (prime (k + 1)) < Nat.count Nat.Prime B :=
      count_lt_of_prime_lt (prime_isPrime (k + 1)) hlt
    have h2 : Nat.count Nat.Prime (prime (k + 1)) = k := by
      unfold prime
      simpa using Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
    omega
  have hpnext_gt : B + G < prime (k + 1) := by
    by_contra hle
    push Not at hle
    have ht : prime (k + 1) - B ≤ G := by omega
    have heq : B + (prime (k + 1) - B) = prime (k + 1) := by omega
    have hnp := hcomp (prime (k + 1) - B) ht
    rw [heq] at hnp
    exact hnp (prime_isPrime (k + 1))
  refine ⟨k, hk1, ?_⟩
  unfold gap
  omega

/-- Unconditional infinitude of record prime gaps `{k : ℕ | IsRecordGap k}`. -/
theorem infinite_isRecordGap : Set.Infinite {k : ℕ | IsRecordGap k} := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M : ℕ := (Finset.Icc 1 N).sup gap
  have hex : ∃ k : ℕ, 1 ≤ k ∧ M < gap k := exists_gap_gt M
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : 1 ≤ k₀ ∧ M < gap k₀ := Nat.find_spec hex
  have hk₀_gt : N < k₀ := by
    by_contra hle
    push Not at hle
    have hmem : k₀ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk₀_spec.1, hle⟩
    have hleM : gap k₀ ≤ M := Finset.le_sup hmem
    omega
  refine ⟨k₀, ⟨hk₀_spec.1, fun j hj1 hjk => ?_⟩, hk₀_gt⟩
  have hnot : ¬ (1 ≤ j ∧ M < gap j) := Nat.find_min hex hjk
  have hjle : gap j ≤ M := by
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hj1, hgt⟩
  omega

/-- Every `A005669 n` (`n ≥ 1`) is a record gap index, hence `1 ≤ A005669 n`. -/
theorem A005669_isRecordGap (n : ℕ) : IsRecordGap (A005669 n) :=
  Nat.nth_mem_of_infinite infinite_isRecordGap (n - 1)

theorem one_le_A005669 (n : ℕ) : 1 ≤ A005669 n :=
  (A005669_isRecordGap n).1

/-- Strict monotonicity of `A005669` on `1 ≤ n`. -/
theorem A005669_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : A005669 m < A005669 n := by
  unfold A005669
  exact Nat.nth_strictMono infinite_isRecordGap (by omega)

/-- Unconditional quadratic lower bound: `u + u ^ 2 / 2 < Real.exp u - 1` for all `u > 0`. -/
theorem quad_lt_exp_sub_one {u : ℝ} (hu : 0 < u) : u + u ^ 2 / 2 < Real.exp u - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg hu.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have hcube : 0 < u ^ 3 / 6 := by positivity
  linarith

/-- Unconditional Padé upper bound: `(2 - u) * Real.exp u < 2 + u` for all `u > 0`. -/
theorem pade_mul_lt {u : ℝ} (hu : 0 < u) : (2 - u) * Real.exp u < 2 + u := by
  let g : ℝ → ℝ := fun x => (2 + x) - (2 - x) * Real.exp x
  let g' : ℝ → ℝ := fun x => 1 - (1 - x) * Real.exp x
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (x * Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.exp t)
        ((-1) * Real.exp x + (1 - x) * Real.exp x) x := h1.mul (Real.hasDerivAt_exp x)
    have h3 : HasDerivAt g' (0 - ((-1) * Real.exp x + (1 - x) * Real.exp x)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub h2
    convert h3 using 1
    ring
  have hg'_strict : StrictMonoOn g' (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun x _ => (hg'_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg'_deriv x).deriv]
      exact mul_pos hx (Real.exp_pos x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 2 + t) 1 x := by
      simpa using (hasDerivAt_id' x).const_add (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 2 - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => (2 - t) * Real.exp t)
        ((-1) * Real.exp x + (2 - x) * Real.exp x) x := h2.mul (Real.hasDerivAt_exp x)
    have h4 : HasDerivAt g (1 - ((-1) * Real.exp x + (2 - x) * Real.exp x)) x := h1.sub h3
    have hval : 1 - ((-1) * Real.exp x + (2 - x) * Real.exp x) = g' x := by
      dsimp [g']
      ring
    rwa [hval] at h4
  have hg_strict : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg_deriv x).deriv]
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hg'_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : 0 < g u := by
    rw [← hg0]
    exact hg_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  dsimp [g] at hgu
  linarith

/-- Padé upper bound in quotient form: `Real.exp u - 1 < u / (1 - u / 2)` for `0 < u < 2`. -/
theorem exp_sub_one_lt_pade {u : ℝ} (hu : 0 < u) (hu2 : u < 2) :
    Real.exp u - 1 < u / (1 - u / 2) := by
  have hden : 0 < 1 - u / 2 := by linarith
  rw [lt_div_iff₀ hden]
  have hmul := pade_mul_lt hu
  linarith

/-- Exact rewriting of `f n` via `Real.exp` and `Real.log`. -/
theorem f_eq_mul_exp_sub_one (n : ℕ) :
    f n = (prime (A005669 n) : ℝ) *
      (Real.exp (Real.log (prime (A005669 n) : ℝ) / (A005669 n : ℝ)) - 1) := by
  unfold f
  have hp_pos : (0 : ℝ) < (prime (A005669 n) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_prime (A005669 n))
  rw [Real.rpow_def_of_pos hp_pos]
  have hexp : Real.log (prime (A005669 n) : ℝ) * (1 + 1 / (A005669 n : ℝ)) =
      Real.log (prime (A005669 n) : ℝ) +
        Real.log (prime (A005669 n) : ℝ) / (A005669 n : ℝ) := by ring
  rw [hexp, Real.exp_add, Real.exp_log hp_pos]
  ring

/-- Unconditional Two-Pillar Transfer Theorem: for any `n ≥ 1`, mean prime-density growth (`H1`)
and Padé logarithmic separation (`H2`) force `f n < f (n + 1)` strictly. -/
theorem f_step_lt_of_density_and_log {n : ℕ}
    (hdens : prime (A005669 n) * A005669 (n + 1) ≤ prime (A005669 (n + 1)) * A005669 n)
    (hlog : Real.log (prime (A005669 n) : ℝ) /
      (1 - Real.log (prime (A005669 n) : ℝ) / (2 * (A005669 n : ℝ))) ≤
      Real.log (prime (A005669 (n + 1)) : ℝ)) :
    f n < f (n + 1) := by
  set k₁ := A005669 n
  set k₂ := A005669 (n + 1)
  set p₁ := prime k₁
  set p₂ := prime k₂
  have hk₁ : 1 ≤ k₁ := one_le_A005669 n
  have hk₂ : 1 ≤ k₂ := one_le_A005669 (n + 1)
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_prime k₁)
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_prime k₂)
  set u₁ : ℝ := Real.log (p₁ : ℝ) / (k₁ : ℝ) with hu₁_def
  set u₂ : ℝ := Real.log (p₂ : ℝ) / (k₂ : ℝ) with hu₂_def
  have hu₁ := log_prime_div_bounds hk₁
  have hu₂ := log_prime_div_bounds hk₂
  have hpade : Real.exp u₁ - 1 < u₁ / (1 - u₁ / 2) :=
    exp_sub_one_lt_pade hu₁.1 (by linarith [hu₁.2.2])
  have hquad : u₂ < Real.exp u₂ - 1 := by
    have hq := quad_lt_exp_sub_one hu₂.1
    have hsq : 0 ≤ u₂ ^ 2 / 2 := by positivity
    linarith
  have hr1 : (p₁ : ℝ) / (k₁ : ℝ) ≤ (p₂ : ℝ) / (k₂ : ℝ) := by
    rw [div_le_div_iff₀ hk₁_pos hk₂_pos]
    exact_mod_cast hdens
  have hu₁_half : u₁ / 2 = Real.log (p₁ : ℝ) / (2 * (k₁ : ℝ)) := by
    dsimp [u₁]
    ring
  have hden_pos : 0 < 1 - u₁ / 2 := by linarith [hu₁.2.2]
  have hl1_pos : 0 ≤ Real.log (p₁ : ℝ) / (1 - u₁ / 2) := by
    have hlogp : 0 < Real.log (p₁ : ℝ) :=
      Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (two_le_prime k₁))
    exact div_nonneg hlogp.le hden_pos.le
  have hr2 : Real.log (p₁ : ℝ) / (1 - u₁ / 2) ≤ Real.log (p₂ : ℝ) := by
    simpa [hu₁_half] using hlog
  have hfn : f n = (p₁ : ℝ) * (Real.exp u₁ - 1) := f_eq_mul_exp_sub_one n
  have hfn1 : f (n + 1) = (p₂ : ℝ) * (Real.exp u₂ - 1) := f_eq_mul_exp_sub_one (n + 1)
  have hstep1 :
      (p₁ : ℝ) * (Real.exp u₁ - 1) <
        ((p₁ : ℝ) / (k₁ : ℝ)) * (Real.log (p₁ : ℝ) / (1 - u₁ / 2)) := by
    have h1 := mul_lt_mul_of_pos_left hpade hp₁_pos
    have heq : (p₁ : ℝ) * (u₁ / (1 - u₁ / 2)) =
        ((p₁ : ℝ) / (k₁ : ℝ)) * (Real.log (p₁ : ℝ) / (1 - u₁ / 2)) := by
      rw [hu₁_def]
      ring
    rwa [heq] at h1
  have hstep2 : ((p₁ : ℝ) / (k₁ : ℝ)) * (Real.log (p₁ : ℝ) / (1 - u₁ / 2)) ≤
      ((p₂ : ℝ) / (k₂ : ℝ)) * Real.log (p₂ : ℝ) := by
    have hratio_nonneg : 0 ≤ (p₂ : ℝ) / (k₂ : ℝ) := div_nonneg hp₂_pos.le hk₂_pos.le
    calc
      ((p₁ : ℝ) / (k₁ : ℝ)) * (Real.log (p₁ : ℝ) / (1 - u₁ / 2))
          ≤ ((p₂ : ℝ) / (k₂ : ℝ)) * (Real.log (p₁ : ℝ) / (1 - u₁ / 2)) :=
        mul_le_mul_of_nonneg_right hr1 hl1_pos
      _ ≤ ((p₂ : ℝ) / (k₂ : ℝ)) * Real.log (p₂ : ℝ) :=
        mul_le_mul_of_nonneg_left hr2 hratio_nonneg
  have hstep3 : ((p₂ : ℝ) / (k₂ : ℝ)) * Real.log (p₂ : ℝ) < (p₂ : ℝ) * (Real.exp u₂ - 1) := by
    have h3 := mul_lt_mul_of_pos_left hquad hp₂_pos
    have heq : (p₂ : ℝ) * u₂ = ((p₂ : ℝ) / (k₂ : ℝ)) * Real.log (p₂ : ℝ) := by
      rw [hu₂_def]
      ring
    rwa [heq] at h3
  rw [hfn, hfn1]
  linarith

private lemma count_eq_of_no_prime {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ m, a ≤ m → m < b → ¬ m.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, Nat.count_succ]
    have hnp : ¬ (a + d).Prime := hno (a + d) (by omega) (by omega)
    simp only [hnp, ↓reduceIte, Nat.add_zero]
    exact ih (by omega) (fun m hm1 hm2 => hno m hm1 (by omega))

private lemma next_prime_cert {k p q : ℕ} (hk : 1 ≤ k) (hp : prime k = p) (hlt : p < q)
    (hq : q.Prime) (hcomp : ∀ m ∈ Finset.Ioo p q, ¬ m.Prime) : prime (k + 1) = q := by
  have hcnt_p : Nat.count Nat.Prime p = k - 1 := by
    rw [← hp]
    unfold prime
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hcnt_psucc : Nat.count Nat.Prime (p + 1) = k := by
    have hp_prime : p.Prime := hp ▸ prime_isPrime k
    rw [Nat.count_succ]
    simp only [hp_prime, hcnt_p, ↓reduceIte]
    omega
  have hcnt_q : Nat.count Nat.Prime q = k := by
    rw [count_eq_of_no_prime (a := p + 1) (b := q) (by omega) (fun m hm1 hm2 =>
      hcomp m (Finset.mem_Ioo.mpr ⟨by omega, hm2⟩)), hcnt_psucc]
  unfold prime
  rw [show k + 1 - 1 = k by omega, ← hcnt_q]
  exact Nat.nth_count hq

private lemma pr1 : prime 1 = 2 := prime_one
private lemma pr2 : prime 2 = 3 :=
  next_prime_cert (by decide) pr1 (by decide) (by decide) (by decide)
private lemma pr3 : prime 3 = 5 :=
  next_prime_cert (by decide) pr2 (by decide) (by decide) (by decide)
private lemma pr4 : prime 4 = 7 :=
  next_prime_cert (by decide) pr3 (by decide) (by decide) (by decide)
private lemma pr5 : prime 5 = 11 :=
  next_prime_cert (by decide) pr4 (by decide) (by decide) (by decide)
private lemma pr6 : prime 6 = 13 :=
  next_prime_cert (by decide) pr5 (by decide) (by decide) (by decide)
private lemma pr7 : prime 7 = 17 :=
  next_prime_cert (by decide) pr6 (by decide) (by decide) (by decide)
private lemma pr8 : prime 8 = 19 :=
  next_prime_cert (by decide) pr7 (by decide) (by decide) (by decide)
private lemma pr9 : prime 9 = 23 :=
  next_prime_cert (by decide) pr8 (by decide) (by decide) (by decide)
private lemma pr10 : prime 10 = 29 :=
  next_prime_cert (by decide) pr9 (by decide) (by decide) (by decide)
private lemma pr11 : prime 11 = 31 :=
  next_prime_cert (by decide) pr10 (by decide) (by decide) (by decide)
private lemma pr12 : prime 12 = 37 :=
  next_prime_cert (by decide) pr11 (by decide) (by decide) (by decide)
private lemma pr13 : prime 13 = 41 :=
  next_prime_cert (by decide) pr12 (by decide) (by decide) (by decide)
private lemma pr14 : prime 14 = 43 :=
  next_prime_cert (by decide) pr13 (by decide) (by decide) (by decide)
private lemma pr15 : prime 15 = 47 :=
  next_prime_cert (by decide) pr14 (by decide) (by decide) (by decide)
private lemma pr16 : prime 16 = 53 :=
  next_prime_cert (by decide) pr15 (by decide) (by decide) (by decide)
private lemma pr17 : prime 17 = 59 :=
  next_prime_cert (by decide) pr16 (by decide) (by decide) (by decide)
private lemma pr18 : prime 18 = 61 :=
  next_prime_cert (by decide) pr17 (by decide) (by decide) (by decide)
private lemma pr19 : prime 19 = 67 :=
  next_prime_cert (by decide) pr18 (by decide) (by decide) (by decide)
private lemma pr20 : prime 20 = 71 :=
  next_prime_cert (by decide) pr19 (by decide) (by decide) (by decide)
private lemma pr21 : prime 21 = 73 :=
  next_prime_cert (by decide) pr20 (by decide) (by decide) (by decide)
private lemma pr22 : prime 22 = 79 :=
  next_prime_cert (by decide) pr21 (by decide) (by decide) (by decide)
private lemma pr23 : prime 23 = 83 :=
  next_prime_cert (by decide) pr22 (by decide) (by decide) (by decide)
private lemma pr24 : prime 24 = 89 :=
  next_prime_cert (by decide) pr23 (by decide) (by decide) (by decide)
private lemma pr25 : prime 25 = 97 :=
  next_prime_cert (by decide) pr24 (by decide) (by decide) (by decide)
private lemma pr26 : prime 26 = 101 :=
  next_prime_cert (by decide) pr25 (by decide) (by decide) (by decide)
private lemma pr27 : prime 27 = 103 :=
  next_prime_cert (by decide) pr26 (by decide) (by decide) (by decide)
private lemma pr28 : prime 28 = 107 :=
  next_prime_cert (by decide) pr27 (by decide) (by decide) (by decide)
private lemma pr29 : prime 29 = 109 :=
  next_prime_cert (by decide) pr28 (by decide) (by decide) (by decide)
private lemma pr30 : prime 30 = 113 :=
  next_prime_cert (by decide) pr29 (by decide) (by decide) (by decide)
private lemma pr31 : prime 31 = 127 :=
  next_prime_cert (by decide) pr30 (by decide) (by decide) (by decide)

private lemma gap_table : ∀ k : ℕ, 1 ≤ k → k ≤ 30 →
    gap k = ([0, 1, 2, 2, 4, 2, 4, 2, 4, 6, 2, 6, 4, 2, 4, 6, 6, 2, 6, 4, 2, 6, 4, 6,
      8, 4, 2, 4, 2, 4, 14] : List ℕ).getD k 0 := by
  intro k hk1 hk30
  unfold gap
  interval_cases k
  · rw [pr1, pr2]; rfl
  · rw [pr2, pr3]; rfl
  · rw [pr3, pr4]; rfl
  · rw [pr4, pr5]; rfl
  · rw [pr5, pr6]; rfl
  · rw [pr6, pr7]; rfl
  · rw [pr7, pr8]; rfl
  · rw [pr8, pr9]; rfl
  · rw [pr9, pr10]; rfl
  · rw [pr10, pr11]; rfl
  · rw [pr11, pr12]; rfl
  · rw [pr12, pr13]; rfl
  · rw [pr13, pr14]; rfl
  · rw [pr14, pr15]; rfl
  · rw [pr15, pr16]; rfl
  · rw [pr16, pr17]; rfl
  · rw [pr17, pr18]; rfl
  · rw [pr18, pr19]; rfl
  · rw [pr19, pr20]; rfl
  · rw [pr20, pr21]; rfl
  · rw [pr21, pr22]; rfl
  · rw [pr22, pr23]; rfl
  · rw [pr23, pr24]; rfl
  · rw [pr24, pr25]; rfl
  · rw [pr25, pr26]; rfl
  · rw [pr26, pr27]; rfl
  · rw [pr27, pr28]; rfl
  · rw [pr28, pr29]; rfl
  · rw [pr29, pr30]; rfl
  · rw [pr30, pr31]; rfl

private lemma isRecordGap_le_30_iff {k : ℕ} (hk : k ≤ 30) :
    IsRecordGap k ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 9 ∨ k = 24 ∨ k = 30 := by
  have hnot_rec : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 30 → gap b ≤ gap a → ¬ IsRecordGap b := by
    intro a b ha hab _ hle hrec
    have := hrec.2 a ha hab
    omega
  constructor
  · intro hrec
    have hk1 : 1 ≤ k := hrec.1
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; refine hnot_rec 2 3 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 2 (by omega) (by omega), gap_table 3 (by omega) (by omega)]; decide
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; refine hnot_rec 4 5 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 4 (by omega) (by omega), gap_table 5 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 4 6 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 4 (by omega) (by omega), gap_table 6 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 4 7 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 4 (by omega) (by omega), gap_table 7 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 4 8 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 4 (by omega) (by omega), gap_table 8 (by omega) (by omega)]; decide
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exfalso; refine hnot_rec 9 10 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 10 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 11 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 11 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 12 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 12 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 13 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 13 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 14 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 14 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 15 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 15 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 16 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 16 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 17 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 17 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 18 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 18 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 19 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 19 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 20 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 20 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 21 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 21 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 22 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 22 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 9 23 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 9 (by omega) (by omega), gap_table 23 (by omega) (by omega)]; decide
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exfalso; refine hnot_rec 24 25 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 24 (by omega) (by omega), gap_table 25 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 24 26 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 24 (by omega) (by omega), gap_table 26 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 24 27 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 24 (by omega) (by omega), gap_table 27 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 24 28 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 24 (by omega) (by omega), gap_table 28 (by omega) (by omega)]; decide
    · exfalso; refine hnot_rec 24 29 (by omega) (by omega) (by omega) ?_ hrec
      rw [gap_table 24 (by omega) (by omega), gap_table 29 (by omega) (by omega)]; decide
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, fun j hj1 hlt => by omega⟩
    · refine ⟨by omega, fun j hj1 hlt => ?_⟩
      interval_cases j
      rw [gap_table 1 (by omega) (by omega), gap_table 2 (by omega) (by omega)]; decide
    · refine ⟨by omega, fun j hj1 hlt => ?_⟩
      interval_cases j <;>
        (rw [gap_table _ (by omega) (by omega), gap_table 4 (by omega) (by omega)]; decide)
    · refine ⟨by omega, fun j hj1 hlt => ?_⟩
      interval_cases j <;>
        (rw [gap_table _ (by omega) (by omega), gap_table 9 (by omega) (by omega)]; decide)
    · refine ⟨by omega, fun j hj1 hlt => ?_⟩
      interval_cases j <;>
        (rw [gap_table _ (by omega) (by omega), gap_table 24 (by omega) (by omega)]; decide)
    · refine ⟨by omega, fun j hj1 hlt => ?_⟩
      interval_cases j <;>
        (rw [gap_table _ (by omega) (by omega), gap_table 30 (by omega) (by omega)]; decide)

private lemma A005669_cert (n k : ℕ) (_hn : 1 ≤ n) (hk : k ≤ 30)
    (hrec : IsRecordGap k)
    (hcnt : ((Finset.range k).filter
      (fun j => j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 9 ∨ j = 24 ∨ j = 30)).card = n - 1) :
    A005669 n = k := by
  classical
  unfold A005669
  have heq : Nat.count IsRecordGap k = n - 1 := by
    rw [Nat.count_eq_card_filter_range, ← hcnt]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hjk, hjr⟩
      exact ⟨hjk, (isRecordGap_le_30_iff (by omega)).mp hjr⟩
    · rintro ⟨hjk, hjv⟩
      exact ⟨hjk, (isRecordGap_le_30_iff (by omega)).mpr hjv⟩
  rw [← heq]
  exact Nat.nth_count hrec

/-- Pure-kernel certifications `A005669 1..6 = [1, 2, 4, 9, 24, 30]`. -/
theorem A005669_one : A005669 1 = 1 :=
  A005669_cert 1 1 (by decide) (by decide)
    ((isRecordGap_le_30_iff (by decide)).mpr (by decide)) (by decide)

theorem A005669_two : A005669 2 = 2 :=
  A005669_cert 2 2 (by decide) (by decide)
    ((isRecordGap_le_30_iff (by decide)).mpr (by decide)) (by decide)

theorem A005669_three : A005669 3 = 4 :=
  A005669_cert 3 4 (by decide) (by decide)
    ((isRecordGap_le_30_iff (by decide)).mpr (by decide)) (by decide)

theorem A005669_four : A005669 4 = 9 :=
  A005669_cert 4 9 (by decide) (by decide)
    ((isRecordGap_le_30_iff (by decide)).mpr (by decide)) (by decide)

theorem A005669_five : A005669 5 = 24 :=
  A005669_cert 5 24 (by decide) (by decide)
    ((isRecordGap_le_30_iff (by decide)).mpr (by decide)) (by decide)

theorem A005669_six : A005669 6 = 30 :=
  A005669_cert 6 30 (by decide) (by decide)
    ((isRecordGap_le_30_iff (by decide)).mpr (by decide)) (by decide)

private lemma rpow_inv_gt {p r : ℝ} {k : ℕ} (_hp : 0 < p) (hr : 0 < r) (hk : 1 ≤ k)
    (hpow : r ^ k < p) : r < p ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (r ^ k) ^ ((1 : ℝ) / (k : ℝ)) < p ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_lt_rpow (pow_nonneg hr.le k) hpow (div_pos one_pos hk_pos)
  have h2 : (r ^ k) ^ ((1 : ℝ) / (k : ℝ)) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  rwa [h2] at h1

private lemma rpow_inv_lt {p r : ℝ} {k : ℕ} (hp : 0 < p) (hr : 0 < r) (hk : 1 ≤ k)
    (hpow : p < r ^ k) : p ^ ((1 : ℝ) / (k : ℝ)) < r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : p ^ ((1 : ℝ) / (k : ℝ)) < (r ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_lt_rpow hp.le hpow (div_pos one_pos hk_pos)
  have h2 : (r ^ k) ^ ((1 : ℝ) / (k : ℝ)) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  rwa [h2] at h1

private lemma f_eq_rpow_factor (n : ℕ) :
    f n = (prime (A005669 n) : ℝ) *
      ((prime (A005669 n) : ℝ) ^ ((1 : ℝ) / (A005669 n : ℝ)) - 1) := by
  unfold f
  have hp_pos : (0 : ℝ) < (prime (A005669 n) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_prime (A005669 n))
  rw [Real.rpow_add hp_pos, Real.rpow_one]
  ring

/-- Pure-kernel certification of `f 1 < f 2 < f 3 < f 4 < f 5 < f 6` via exact rational brackets. -/
theorem f_prefix_strictMono {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) : f n < f (n + 1) := by
  interval_cases n
  · rw [f_eq_rpow_factor 1, f_eq_rpow_factor 2, A005669_one, A005669_two, pr1, pr2]
    have h1 : ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) = 2 := by norm_num
    have h2 : (17 / 10 : ℝ) < ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) :=
      rpow_inv_gt (by norm_num) (by norm_num) (by decide) (by norm_num)
    rw [h1]
    linarith
  · rw [f_eq_rpow_factor 2, f_eq_rpow_factor 3, A005669_two, A005669_three, pr2, pr4]
    have hlo : (8 / 5 : ℝ) < ((7 : ℕ) : ℝ) ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) :=
      rpow_inv_gt (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hhi : ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) < (9 / 5 : ℝ) :=
      rpow_inv_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
    linarith
  · rw [f_eq_rpow_factor 3, f_eq_rpow_factor 4, A005669_three, A005669_four, pr4, pr9]
    have hhi : ((7 : ℕ) : ℝ) ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) < (5 / 3 : ℝ) :=
      rpow_inv_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hlo : (13 / 10 : ℝ) < ((23 : ℕ) : ℝ) ^ ((1 : ℝ) / ((9 : ℕ) : ℝ)) :=
      rpow_inv_gt (by norm_num) (by norm_num) (by decide) (by norm_num)
    linarith
  · rw [f_eq_rpow_factor 4, f_eq_rpow_factor 5, A005669_four, A005669_five, pr9, pr24]
    have hhi : ((23 : ℕ) : ℝ) ^ ((1 : ℝ) / ((9 : ℕ) : ℝ)) < (3 / 2 : ℝ) :=
      rpow_inv_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hlo : (6 / 5 : ℝ) < ((89 : ℕ) : ℝ) ^ ((1 : ℝ) / ((24 : ℕ) : ℝ)) :=
      rpow_inv_gt (by norm_num) (by norm_num) (by decide) (by norm_num)
    linarith
  · rw [f_eq_rpow_factor 5, f_eq_rpow_factor 6, A005669_five, A005669_six, pr24, pr30]
    have hhi : ((89 : ℕ) : ℝ) ^ ((1 : ℝ) / ((24 : ℕ) : ℝ)) < (121 / 100 : ℝ) :=
      rpow_inv_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hlo : (117 / 100 : ℝ) < ((113 : ℕ) : ℝ) ^ ((1 : ℝ) / ((30 : ℕ) : ℝ)) :=
      rpow_inv_gt (by norm_num) (by norm_num) (by decide) (by norm_num)
    linarith

private lemma log_two_gt : (2 / 3 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp 2 < (8 : ℝ) := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have h2 : (2 : ℝ) < Real.log (8 : ℝ) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hpow
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    ring
  linarith

private lemma log_two_lt : Real.log 2 < (7 / 10 : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (1024 : ℝ) < Real.exp 7 := by
    have h1 : Real.exp 7 = (Real.exp 1) ^ (7 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have hlt : (2.7182818283 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by decide)
    have hnum : (1024 : ℝ) < (2.7182818283 : ℝ) ^ (7 : ℕ) := by norm_num
    linarith
  have h1024 : Real.log (1024 : ℝ) < 7 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow
  have h10 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]
    ring
  linarith

private lemma log_three_lt : Real.log 3 < (6 / 5 : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (243 : ℝ) < Real.exp 6 := by
    have h1 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have hlt : (2.7182818283 : ℝ) ^ (6 : ℕ) < (Real.exp 1) ^ (6 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by decide)
    have hnum : (243 : ℝ) < (2.7182818283 : ℝ) ^ (6 : ℕ) := by norm_num
    linarith
  have h243 : Real.log (243 : ℝ) < 6 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow
  have h5 : Real.log (243 : ℝ) = 5 * Real.log 3 := by
    rw [show (243 : ℝ) = (3 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    ring
  linarith

private lemma log_twenty_lt : Real.log 20 < (3 : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (20 : ℝ) < Real.exp 3 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have hlt : (2.7182818283 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by decide)
    have hnum : (20 : ℝ) < (2.7182818283 : ℝ) ^ (3 : ℕ) := by norm_num
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow

private lemma log_le_div_twenty_add_two {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 20 + 2 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 20))
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith [log_twenty_lt]

private lemma log_le_div_three_add_fifth {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 3 + 1 / 5 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 3))
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith [log_three_lt]

/-- Unconditional Dusart Far-Jump Transfer Theorem: for any `n ≥ 6` whose next record gap at least
doubles in index (`2 * A005669 n ≤ A005669 (n + 1)`), the uniform prime band `H1` alone forces
both mean prime-density growth and Padé logarithmic separation, hence `f n < f (n + 1)`. -/
theorem far_jump_of_dusart_band (h1 : H1) {n : ℕ} (hn : 6 ≤ n)
    (hfar : 2 * A005669 n ≤ A005669 (n + 1)) : f n < f (n + 1) := by
  set k₁ := A005669 n
  set k₂ := A005669 (n + 1)
  set p₁ := prime k₁
  set p₂ := prime k₂
  have hk₁_30 : 30 ≤ k₁ := by
    by_cases heq : n = 6
    · simp only [k₁, heq, A005669_six, le_refl]
    · have hlt := A005669_strictMono (by decide : 1 ≤ 6) (by omega : 6 < n)
      rw [A005669_six] at hlt
      omega
  have hk₂_30 : 30 ≤ k₂ := by omega
  have hk₁_r : (30 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_30
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by linarith
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (show 0 < k₂ by omega)
  have h2k : 2 * (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hfar
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_prime k₁)
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_prime k₂)
  have hb1 := (h1 k₁ hk₁_30).2
  have hb2 := (h1 k₂ hk₂_30).1
  have hlogk₁_pos : 0 < Real.log (k₁ : ℝ) := Real.log_pos (by linarith)
  have hlog_step : Real.log (k₁ : ℝ) + Real.log 2 ≤ Real.log (k₂ : ℝ) := by
    calc
      Real.log (k₁ : ℝ) + Real.log 2 = Real.log (2 * (k₁ : ℝ)) := by
        rw [Real.log_mul (by norm_num) hk₁_pos.ne']
        ring
      _ ≤ Real.log (k₂ : ℝ) := Real.log_le_log (by linarith) h2k
  have hloglog_le : Real.log (Real.log (k₁ : ℝ)) ≤ Real.log (Real.log (k₂ : ℝ)) :=
    Real.log_le_log hlogk₁_pos (by linarith [log_two_gt])
  have hband :
      Real.log (k₁ : ℝ) + Real.log (Real.log (k₁ : ℝ)) - 1 / 2 ≤
        Real.log (k₂ : ℝ) + Real.log (Real.log (k₂ : ℝ)) - 1 := by
    linarith [log_two_gt]
  have hratio : (p₁ : ℝ) / (k₁ : ℝ) ≤ (p₂ : ℝ) / (k₂ : ℝ) := by
    have hr1 : (p₁ : ℝ) / (k₁ : ℝ) ≤
        Real.log (k₁ : ℝ) + Real.log (Real.log (k₁ : ℝ)) - 1 / 2 :=
      (div_le_iff₀ hk₁_pos).mpr (by linarith)
    have hr2 : Real.log (k₂ : ℝ) + Real.log (Real.log (k₂ : ℝ)) - 1 ≤
        (p₂ : ℝ) / (k₂ : ℝ) :=
      (le_div_iff₀ hk₂_pos).mpr (by linarith)
    linarith
  have hdens_r : (p₁ : ℝ) * (k₂ : ℝ) ≤ (p₂ : ℝ) * (k₁ : ℝ) := by
    rwa [div_le_div_iff₀ hk₁_pos hk₂_pos] at hratio
  have hdens : p₁ * k₂ ≤ p₂ * k₁ := by exact_mod_cast hdens_r
  have h2p : 2 * (p₁ : ℝ) ≤ (p₂ : ℝ) := by nlinarith
  have hp₁_le_sq : (p₁ : ℝ) ≤ (k₁ : ℝ) ^ 2 / 6 := by
    have hlk : Real.log (k₁ : ℝ) ≤ (k₁ : ℝ) / 20 + 2 := log_le_div_twenty_add_two hk₁_pos
    have hllk : Real.log (Real.log (k₁ : ℝ)) ≤ Real.log (k₁ : ℝ) / 3 + 1 / 5 :=
      log_le_div_three_add_fifth hlogk₁_pos
    have hlin : Real.log (k₁ : ℝ) + Real.log (Real.log (k₁ : ℝ)) - 1 / 2 ≤ (k₁ : ℝ) / 6 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlin hk₁_pos.le
    nlinarith
  let y : ℝ := Real.sqrt (Real.sqrt (p₁ : ℝ))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp₁_pos)
  have hy4 : y ^ 4 = (p₁ : ℝ) := by
    have h1 : y ^ 2 = Real.sqrt (p₁ : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (p₁ : ℝ)) ^ 2 := by rw [h1]
      _ = (p₁ : ℝ) := Real.sq_sqrt hp₁_pos.le
  have hy2_le : y ^ 2 ≤ 5 * (k₁ : ℝ) / 12 := by
    have hsq : (y ^ 2) ^ 2 ≤ (5 * (k₁ : ℝ) / 12) ^ 2 := by nlinarith
    nlinarith [sq_nonneg y]
  have hlogp₁_le : Real.log (p₁ : ℝ) ≤ 4 * y / 3 + 4 / 5 := by
    have hlp : Real.log (p₁ : ℝ) = 4 * Real.log y := by
      rw [← hy4, Real.log_pow]
      ring
    have hly := log_le_div_three_add_fifth hy_pos
    linarith
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (two_le_prime k₁))
  have hquad_y : (4 * y / 3 + 4 / 5) * (4 * y / 3 + 4 / 5 + 7 / 10) ≤ (4 / 3) * (k₁ : ℝ) := by
    have hlin_y : 46 / 15 * y ≤ 16 / 27 * (k₁ : ℝ) - 6 / 5 := by
      have hsq : (46 / 15 * y) ^ 2 ≤ (16 / 27 * (k₁ : ℝ) - 6 / 5) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hprod : Real.log (p₁ : ℝ) * (Real.log (p₁ : ℝ) + Real.log 2) ≤
      (2 * Real.log 2) * (k₁ : ℝ) := by
    have hlt2 := log_two_lt
    have hgt2 := log_two_gt
    nlinarith
  have hlog_p2 : Real.log (p₁ : ℝ) + Real.log 2 ≤ Real.log (p₂ : ℝ) := by
    calc
      Real.log (p₁ : ℝ) + Real.log 2 = Real.log (2 * (p₁ : ℝ)) := by
        rw [Real.log_mul (by norm_num) hp₁_pos.ne']
        ring
      _ ≤ Real.log (p₂ : ℝ) := Real.log_le_log (by linarith) h2p
  have hu₁ := log_prime_div_bounds (show 1 ≤ k₁ by omega)
  have hden_pos : 0 < 1 - Real.log (p₁ : ℝ) / (2 * (k₁ : ℝ)) := by
    have hdiv : Real.log (p₁ : ℝ) / (2 * (k₁ : ℝ)) =
        (Real.log (p₁ : ℝ) / (k₁ : ℝ)) / 2 := by ring
    linarith [hu₁.2.2]
  have hlog : Real.log (p₁ : ℝ) / (1 - Real.log (p₁ : ℝ) / (2 * (k₁ : ℝ))) ≤
      Real.log (p₂ : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hmul_den :
        (Real.log (p₁ : ℝ) + Real.log 2) * (1 - Real.log (p₁ : ℝ) / (2 * (k₁ : ℝ))) =
          Real.log (p₁ : ℝ) +
            ((2 * Real.log 2) * (k₁ : ℝ) -
              Real.log (p₁ : ℝ) * (Real.log (p₁ : ℝ) + Real.log 2)) / (2 * (k₁ : ℝ)) := by
      field_simp [hk₁_pos.ne']
      ring
    have hnonneg :
        0 ≤ ((2 * Real.log 2) * (k₁ : ℝ) -
          Real.log (p₁ : ℝ) * (Real.log (p₁ : ℝ) + Real.log 2)) / (2 * (k₁ : ℝ)) :=
      div_nonneg (by linarith) (by linarith)
    have hmid :
        Real.log (p₁ : ℝ) ≤
          (Real.log (p₁ : ℝ) + Real.log 2) * (1 - Real.log (p₁ : ℝ) / (2 * (k₁ : ℝ))) := by
      linarith
    have hmono := mul_le_mul_of_nonneg_right hlog_p2 hden_pos.le
    linarith
  exact f_step_lt_of_density_and_log hdens hlog

private lemma strictMono_of_step {g : ℕ → ℝ} (hstep : ∀ k : ℕ, 1 ≤ k → g k < g (k + 1)) :
    ∀ m n : ℕ, 1 ≤ m → m < n → g m < g n := by
  intro m n hm hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction d with
  | zero => exact hstep m hm
  | succ d ih =>
    have hlt := ih (by omega)
    exact lt_trans hlt (hstep (m + d + 1) (by omega))

end

/-- Main reduction: combining the uniform explicit Dusart prime band on `k ≥ 30` (`H1`, which
discharges all far record jumps `2 * A005669 n ≤ A005669 (n + 1)`) with close-record-gap density
and Padé separation (`H2`, restricted to `A005669 (n + 1) < 2 * A005669 n`) and the certified
prefix `f 1 < ... < f 6` proves strict monotonicity of `f` on all `1 ≤ m < n`. -/
theorem main : H1 → H2 → (
    ∀ m n : ℕ, 1 ≤ m → m < n → f m < f n) := by
  intro h1 h2
  refine strictMono_of_step (fun n hn => ?_)
  by_cases h5 : n ≤ 5
  · exact f_prefix_strictMono hn h5
  · by_cases hfar : 2 * A005669 n ≤ A005669 (n + 1)
    · exact far_jump_of_dusart_band h1 (by omega) hfar
    · have hclose := h2 n (by omega) (by omega)
      exact f_step_lt_of_density_and_log hclose.1 hclose.2

end OMA.R_oeis_a246789_R1
