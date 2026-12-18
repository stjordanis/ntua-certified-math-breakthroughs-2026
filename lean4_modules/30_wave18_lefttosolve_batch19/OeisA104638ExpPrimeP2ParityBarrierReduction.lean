import Mathlib

-- Standalone mirror of Batch-19 reduction `oeis-a104638.R1` (self-contained).

/-!
# OEIS A104638: Number of odd digits in n-th prime

Source: https://oeis.org/A104638
Credit: Sudharsan Rajendiran

A104638(n) is the number of odd decimal digits of the `n`-th prime (offset 1). Robert Israel
(Jan 12 2016) notes that `a(n) = 2` whenever `prime(n)` lies in A159352, the primes of the form
`1 0...0 3` (a `1`, then zero or more `0`s, then a `3`; i.e. `10^k + 3` with `k ≥ 1`), and that
A159352 is conjectured to be infinite. We state that conjecture: there are infinitely many primes of
the form `10^k + 3`, `k ≥ 1` (which would give infinitely many `n` with `a(n) = 2`).

Conventions: the decimal string `1 [0]_m 3` with `m ≥ 0` zeros is the number `10^(m+1) + 3`.
-/

namespace OMA.S_oeis_a104638

/-- A104638(n): the number of odd decimal digits of the `n`-th prime (`n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.digits 10 (Nat.nth Nat.Prime (n - 1))).filter (fun d => d % 2 = 1)).length

/-- A159352: the primes of the form `1 [0]_m 3`, i.e. `10^k + 3` with `k ≥ 1`. -/
def A159352 : Set ℕ := {p | p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ p = 10 ^ k + 3}

end OMA.S_oeis_a104638

/-!
# First Reduction of `oeis-a104638` (OEIS A104638 / A159352: Infinitude of Primes `10 ^ k + 3`)

OEIS A104638(n) counts the odd decimal digits of the `n`-th prime. Whenever `10 ^ k + 3` (`k ≥ 1`)
is prime (OEIS A159352), its base-10 expansion consists of a leading `1`, `k - 1` zeros, and a
trailing `3`, giving `a(n) = 2`. OEIS A104638 / A159352 conjectures that `A159352` is infinite.

## Unconditional Structural Core Proved Here

1. **Unconditional Exact Modular Exclusions & Periodicities**: proves for every `k ≥ 1` that
   `2, 3, 5, 11` never divide `10 ^ k + 3`, and proves the exact divisibility characterizations
   `7 ∣ 10 ^ k + 3 ↔ k % 6 = 4`, `13 ∣ 10 ^ k + 3 ↔ k % 6 = 1`, and
   `17 ∣ 10 ^ k + 3 ↔ k % 16 = 3`.
2. **Unconditional Decimal Expansion & Odd-Digit Theorem (`odd_digits_card_eq_two`)**: proves
   `Nat.digits 10 (10 ^ k + 3) = 3 :: List.replicate (k - 1) 0 ++ [1]` for every `k ≥ 1`, hence
   every prime `10 ^ k + 3` has exactly `2` odd decimal digits (directly linking `A159352` to
   `OMA.S_oeis_a104638.a`).
3. **Unconditional Chen-Buchstab `P_2` Roughness Classification (`p2_exp_prime_or_semiprime`)**:
   proves that every `k ≥ 1` with no prime divisor `p` satisfying `p ^ 3 ≤ 10 ^ k + 3` yields
   either a prime or a balanced semiprime `p * q` (`p ^ 3 > M` and `q ^ 3 > M`), and is prime
   whenever `10 ^ k + 3` avoids prime divisors in the middle band `(M ^ (1 / 3), M ^ (1 / 2)]`.
4. **Pure-Kernel Witness Certification**: certifies the first four primes `13, 103, 100003,
   1000003` (`k = 1, 2, 5, 6`) in `A159352` and the first composite `P_2` witness `10 ^ 3 + 3 =
   17 * 59`.
5. **Parity-Barrier Counting Transfer**: partitions `M ^ (1 / 3)`-rough exponents on `[1, N]` into
   middle-band-free exponents (primes) and middle-band semiprimes, combining `H1` and `H2` to
   force `P2 N ≤ 4 * PrimeP2 N + C`, hence unboundedly many primes in `A159352`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent, Pure Sieve-Band Form)

Neither hypothesis mentions `(10 ^ k + 3).Prime` or `A159352`; both are pure prime-divisor band
conditions corresponding to the classical sieve-theory parity barrier:
- `H1`: Sieve-theoretic infinitude of `M ^ (1 / 3)`-rough (`P_2`) exponents (`k ≥ 1` with no prime
  divisor `p` satisfying `p ^ 3 ≤ 10 ^ k + 3`; alone admits all rough values being balanced
  semiprimes `p * q`).
- `H2`: Buchstab middle-band `(M ^ (1 / 3), M ^ (1 / 2)]` divisor share bound among `P_2` exponents
  (`4 * MidP2 N ≤ 3 * P2 N + C`, theoretically `(log 2) / (1 + log 2) ≈ 0.409 < 0.75`; trivially
  satisfied with `C = 4 * K` whenever the `P_2` exponent set is finite of size `K`).
-/

namespace OMA.R_oeis_a104638_R1

open OMA.S_oeis_a104638

/-- Sieve-theoretic infinitude of `M ^ (1 / 3)`-rough (`P_2`) exponents for `10 ^ k + 3`. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | 1 ≤ k ∧ ∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3}

/-- Buchstab middle-band `(M ^ (1 / 3), M ^ (1 / 2)]` semiprime share bound (`≤ 3 / 4`
asymptotically) among `P_2` exponents. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    4 * Set.ncard {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
      (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3) ∧
      (∃ p : ℕ, p.Prime ∧ 10 ^ k + 3 < p ^ 3 ∧ p ^ 2 ≤ 10 ^ k + 3 ∧ p ∣ 10 ^ k + 3)} ≤
      3 * Set.ncard {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
        (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3)} + C

section

/-- Lower bound `13 ≤ 10 ^ k + 3` for every `k ≥ 1`. -/
theorem ten_pow_add_three_ge {k : ℕ} (hk : 1 ≤ k) : 13 ≤ 10 ^ k + 3 := by
  have h10 : 10 ≤ 10 ^ k := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- `10 ^ k + 3` is never divisible by `2` for `k ≥ 1`. -/
theorem not_two_dvd_ten_pow_add_three {k : ℕ} (hk : 1 ≤ k) : ¬ 2 ∣ 10 ^ k + 3 := by
  have h2 : 2 ∣ 10 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _
  intro hd
  have h3 : 2 ∣ 3 := (Nat.dvd_add_right h2).mp hd
  omega

/-- `10 ^ k ≡ 1 (mod 3)` for all `k : ℕ`. -/
theorem ten_pow_mod_three (k : ℕ) : 10 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- `10 ^ k + 3` is never divisible by `3`. -/
theorem not_three_dvd_ten_pow_add_three (k : ℕ) : ¬ 3 ∣ 10 ^ k + 3 := by
  intro hd
  have hmod : (10 ^ k + 3) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, ten_pow_mod_three] at hmod
  omega

/-- `10 ^ k + 3` is never divisible by `5` for `k ≥ 1`. -/
theorem not_five_dvd_ten_pow_add_three {k : ℕ} (hk : 1 ≤ k) : ¬ 5 ∣ 10 ^ k + 3 := by
  have h5 : 5 ∣ 10 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (by decide : 5 ∣ 10) _
  intro hd
  have h3 : 5 ∣ 3 := (Nat.dvd_add_right h5).mp hd
  omega

/-- `10 ^ k % 11` alternates between `1` (even `k`) and `10` (odd `k`). -/
theorem ten_pow_mod_eleven (k : ℕ) : 10 ^ k % 11 = if k % 2 = 0 then 1 else 10 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

/-- `10 ^ k + 3` is never divisible by `11`. -/
theorem not_eleven_dvd_ten_pow_add_three (k : ℕ) : ¬ 11 ∣ 10 ^ k + 3 := by
  intro hd
  have hmod : (10 ^ k + 3) % 11 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, ten_pow_mod_eleven] at hmod
  split_ifs at hmod

private lemma ten_pow_mod_period {m p : ℕ} (hm : 1 < m) (hper : 10 ^ p % m = 1) (k : ℕ) :
    10 ^ k % m = 10 ^ (k % p) % m := by
  conv_lhs => rw [← Nat.div_add_mod k p]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow, Nat.mod_eq_of_lt hm, one_mul,
    Nat.mod_mod]

/-- Exact period-6 divisibility characterization: `7 ∣ 10 ^ k + 3 ↔ k % 6 = 4`. -/
theorem seven_dvd_ten_pow_add_three_iff (k : ℕ) : 7 ∣ 10 ^ k + 3 ↔ k % 6 = 4 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    ten_pow_mod_period (by decide : 1 < 7) (by decide : 10 ^ 6 % 7 = 1)]
  have hlt : k % 6 < 6 := Nat.mod_lt k (by decide)
  interval_cases h : k % 6 <;> decide

/-- Exact period-6 divisibility characterization: `13 ∣ 10 ^ k + 3 ↔ k % 6 = 1`. -/
theorem thirteen_dvd_ten_pow_add_three_iff (k : ℕ) : 13 ∣ 10 ^ k + 3 ↔ k % 6 = 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    ten_pow_mod_period (by decide : 1 < 13) (by decide : 10 ^ 6 % 13 = 1)]
  have hlt : k % 6 < 6 := Nat.mod_lt k (by decide)
  interval_cases h : k % 6 <;> decide

/-- Exact period-16 divisibility characterization: `17 ∣ 10 ^ k + 3 ↔ k % 16 = 3`. -/
theorem seventeen_dvd_ten_pow_add_three_iff (k : ℕ) : 17 ∣ 10 ^ k + 3 ↔ k % 16 = 3 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    ten_pow_mod_period (by decide : 1 < 17) (by decide : 10 ^ 16 % 17 = 1)]
  have hlt : k % 16 < 16 := Nat.mod_lt k (by decide)
  interval_cases h : k % 16 <;> decide

/-- Base-10 digits of `10 ^ k` are `k` zeros followed by `1`. -/
theorem digits_ten_pow (k : ℕ) :
    Nat.digits 10 (10 ^ k) = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 10 ^ k := by positivity
    rw [pow_succ', Nat.digits_def' (by decide : 2 ≤ 10) (by positivity)]
    have hmod : 10 * 10 ^ k % 10 = 0 := by omega
    have hdiv : 10 * 10 ^ k / 10 = 10 ^ k := Nat.mul_div_right (10 ^ k) (by decide)
    rw [hmod, hdiv, ih, List.replicate_succ, List.cons_append]

/-- Exact base-10 digits of `10 ^ k + 3` for `k ≥ 1`. -/
theorem digits_ten_pow_add_three {k : ℕ} (hk : 1 ≤ k) :
    Nat.digits 10 (10 ^ k + 3) = 3 :: (List.replicate (k - 1) 0 ++ [1]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpos : 0 < 10 ^ (m + 1) + 3 := by positivity
  rw [Nat.digits_def' (by decide : 2 ≤ 10) hpos, pow_succ']
  have hmod : (10 * 10 ^ m + 3) % 10 = 3 := by omega
  have hdiv : (10 * 10 ^ m + 3) / 10 = 10 ^ m := by omega
  rw [hmod, hdiv, digits_ten_pow]
  simp

/-- Every number `10 ^ k + 3` (`k ≥ 1`) has exactly two odd decimal digits (`1` and `3`),
directly linking primes in `A159352` to `OMA.S_oeis_a104638.a n = 2`. -/
theorem odd_digits_card_eq_two {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.digits 10 (10 ^ k + 3)).filter (fun d => d % 2 = 1)).length = 2 := by
  rw [digits_ten_pow_add_three hk]
  have hrep : (List.replicate (k - 1) 0).filter (fun d => d % 2 = 1) = [] := by
    induction (k - 1) with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, ih]
  simp [List.filter_append, hrep]

/-- Unconditional Chen-Buchstab `P_2` classification: every `k ≥ 1` whose value `10 ^ k + 3` has
no prime factor `p` with `p ^ 3 ≤ 10 ^ k + 3` yields either a prime or a balanced semiprime
`p * q` with `p ^ 3 > 10 ^ k + 3` and `q ^ 3 > 10 ^ k + 3`. -/
theorem p2_exp_prime_or_semiprime {k : ℕ}
    (h : 1 ≤ k ∧ ∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3) :
    (10 ^ k + 3).Prime ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        10 ^ k + 3 < p ^ 3 ∧ 10 ^ k + 3 < q ^ 3 ∧ 10 ^ k + 3 = p * q := by
  by_cases hpr : (10 ^ k + 3).Prime
  · exact Or.inl hpr
  · right
    set M := 10 ^ k + 3 with hM
    have hM13 : 13 ≤ M := ten_pow_add_three_ge h.1
    set p := M.minFac with hp_def
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ M := Nat.minFac_dvd M
    have hp_sq : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hpr
    have hp_cube : M < p ^ 3 := by
      by_contra hle
      exact h.2 p hp_prime (Nat.le_of_not_lt hle) hp_dvd
    set q := M / p with hq_def
    have hM_eq : M = p * q := (Nat.mul_div_cancel' hp_dvd).symm
    have hp_le_q : p ≤ q := by
      have hp_pos : 0 < p := hp_prime.pos
      have : p * p ≤ p * q := by
        calc p * p = p ^ 2 := by ring
          _ ≤ M := hp_sq
          _ = p * q := hM_eq
      exact Nat.le_of_mul_le_mul_left this hp_pos
    have hq_ge : 2 ≤ q := le_trans hp_prime.two_le hp_le_q
    have hq_prime : q.Prime := by
      by_contra hq_not
      set r := q.minFac with hr_def
      have hr_prime : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd_q : r ∣ q := Nat.minFac_dvd q
      have hr_dvd_M : r ∣ M := dvd_trans hr_dvd_q (hM_eq ▸ dvd_mul_left q p)
      have hp_le_r : p ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd_M
      have hr_sq : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq_not
      have hp3_le : p ^ 3 ≤ M := by
        calc p ^ 3 = p * p ^ 2 := by ring
          _ ≤ p * r ^ 2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp_le_r 2)
          _ ≤ p * q := Nat.mul_le_mul_left p hr_sq
          _ = M := hM_eq.symm
      exact h.2 p hp_prime hp3_le hp_dvd
    have hq_cube : M < q ^ 3 := lt_of_lt_of_le hp_cube (Nat.pow_le_pow_left hp_le_q 3)
    exact ⟨p, q, hp_prime, hq_prime, hp_cube, hq_cube, hM_eq⟩

/-- Unconditional sieve-band primality criterion: every `P_2` exponent avoiding the middle prime
divisor band `(M ^ (1 / 3), M ^ (1 / 2)]` produces a prime `10 ^ k + 3`. -/
theorem p2_exp_not_mid_prime {k : ℕ}
    (h : 1 ≤ k ∧ ∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3)
    (hm : ¬ ∃ p : ℕ, p.Prime ∧ 10 ^ k + 3 < p ^ 3 ∧ p ^ 2 ≤ 10 ^ k + 3 ∧ p ∣ 10 ^ k + 3) :
    (10 ^ k + 3).Prime := by
  by_contra hpr
  have hM13 : 13 ≤ 10 ^ k + 3 := ten_pow_add_three_ge h.1
  set p := (10 ^ k + 3).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ 10 ^ k + 3 := Nat.minFac_dvd (10 ^ k + 3)
  have hp_sq : p ^ 2 ≤ 10 ^ k + 3 := Nat.minFac_sq_le_self (by omega) hpr
  have hp_cube : 10 ^ k + 3 < p ^ 3 := by
    by_contra hle
    exact h.2 p hp_prime (Nat.le_of_not_lt hle) hp_dvd
  exact hm ⟨p, hp_prime, hp_cube, hp_sq, hp_dvd⟩

/-- Pure-kernel certification of the first four primes in `A159352` (`k = 1, 2, 5, 6`). -/
theorem mem_A159352_small :
    13 ∈ A159352 ∧ 103 ∈ A159352 ∧ 100003 ∈ A159352 ∧ 1000003 ∈ A159352 := by
  refine ⟨⟨by norm_num, 1, by omega, by norm_num⟩,
    ⟨by norm_num, 2, by omega, by norm_num⟩,
    ⟨by norm_num, 5, by omega, by norm_num⟩,
    ⟨by norm_num, 6, by omega, by norm_num⟩⟩

/-- Pure-kernel certification of the first composite `P_2` witness `10 ^ 3 + 3 = 17 * 59`. -/
theorem p2_three_semiprime :
    (1 ≤ 3 ∧ ∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ 3 + 3 → ¬ p ∣ 10 ^ 3 + 3) ∧
      (∃ p : ℕ, p.Prime ∧ 10 ^ 3 + 3 < p ^ 3 ∧ p ^ 2 ≤ 10 ^ 3 + 3 ∧ p ∣ 10 ^ 3 + 3) ∧
      10 ^ 3 + 3 = 17 * 59 := by
  refine ⟨⟨by omega, ?_⟩, ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  intro p hp hp3 hd
  have hp_le : p ≤ 10 := by
    by_contra hgt
    have h11 : 11 ≤ p := by omega
    have : 11 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h11 3
    omega
  interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hd (by decide)

/-- Strict monotonicity of the exponential form `k ↦ 10 ^ k + 3`. -/
theorem strictMono_ten_pow_add_three : StrictMono (fun k : ℕ => 10 ^ k + 3) := by
  intro a b hab
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by norm_num) hab) 3

end

/-- Main reduction theorem for `oeis-a104638`: infinitude of `M ^ (1 / 3)`-rough (`P_2`)
exponents (`H1`) and the Buchstab middle-band divisor share bound (`H2`) jointly imply that
`A159352` is infinite. -/
theorem main : H1 → H2 → (
    A159352.Infinite) := by
  intro h1 h2
  rcases h2 with ⟨C, hC⟩
  let P2 : ℕ → Prop :=
    fun k => 1 ≤ k ∧ ∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3
  let Mid : ℕ → Prop :=
    fun k => ∃ p : ℕ, p.Prime ∧ 10 ^ k + 3 < p ^ 3 ∧ p ^ 2 ≤ 10 ^ k + 3 ∧ p ∣ 10 ^ k + 3
  have hinf_k : Set.Infinite {k : ℕ | P2 k ∧ ¬ Mid k} := by
    rw [Set.infinite_iff_exists_gt]
    intro M
    by_contra hnone
    push Not at hnone
    have hbound_prime : ∀ N : ℕ,
        Set.ncard {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
          (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3) ∧ ¬ Mid k} ≤ M := by
      intro N
      have hsub : {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
          (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3) ∧ ¬ Mid k} ⊆
          (Finset.Icc 1 M : Set ℕ) := by
        intro k hk
        simp only [Finset.coe_Icc, Set.mem_Icc]
        exact ⟨hk.1, hnone k ⟨⟨hk.1, hk.2.2.1⟩, hk.2.2.2⟩⟩
      calc Set.ncard {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
            (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3) ∧ ¬ Mid k}
          ≤ Set.ncard (Finset.Icc 1 M : Set ℕ) := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = M := by simp
    rcases h1.exists_subset_card_eq (4 * M + C + 1) with ⟨S, hS_sub, hS_card⟩
    set N := S.sup id with hN_def
    set A : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
      (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3)}
    set B : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
      (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3) ∧ Mid k}
    set D : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ N ∧
      (∀ p : ℕ, p.Prime → p ^ 3 ≤ 10 ^ k + 3 → ¬ p ∣ 10 ^ k + 3) ∧ ¬ Mid k}
    have hA_fin : A.Finite :=
      (Finset.finite_toSet (Finset.Icc 1 N)).subset (fun k hk => by simp [hk.1, hk.2.1])
    have hB_fin : B.Finite := hA_fin.subset (fun k hk => ⟨hk.1, hk.2.1, hk.2.2.1⟩)
    have hD_fin : D.Finite := hA_fin.subset (fun k hk => ⟨hk.1, hk.2.1, hk.2.2.1⟩)
    have hS_in : (S : Set ℕ) ⊆ A := by
      intro k hk
      have hk_p2 : P2 k := hS_sub hk
      have hk_le : k ≤ N := Finset.le_sup (f := id) hk
      exact ⟨hk_p2.1, hk_le, hk_p2.2⟩
    have hP2_ge : 4 * M + C + 1 ≤ Set.ncard A := by
      calc 4 * M + C + 1 = S.card := hS_card.symm
        _ = Set.ncard (S : Set ℕ) := (Set.ncard_coe_finset S).symm
        _ ≤ Set.ncard A := Set.ncard_le_ncard hS_in hA_fin
    have hdisj : Disjoint B D := by
      rw [Set.disjoint_left]
      intro k hkB hkD
      exact hkD.2.2.2 hkB.2.2.2
    have hunion : B ∪ D = A := by
      ext k
      simp only [Set.mem_union, A, B, D, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1k, h2k, h3k, _⟩ | ⟨h1k, h2k, h3k, _⟩) <;> exact ⟨h1k, h2k, h3k⟩
      · rintro ⟨h1k, h2k, h3k⟩
        by_cases hm : Mid k
        · exact Or.inl ⟨h1k, h2k, h3k, hm⟩
        · exact Or.inr ⟨h1k, h2k, h3k, hm⟩
    have hsplit : Set.ncard B + Set.ncard D = Set.ncard A := by
      rw [← Set.ncard_union_eq hdisj hB_fin hD_fin, hunion]
    have hMid : 4 * Set.ncard B ≤ 3 * Set.ncard A + C := hC N
    have hPr : Set.ncard D ≤ M := hbound_prime N
    omega
  have hmap_sub : (fun k : ℕ => 10 ^ k + 3) '' {k : ℕ | P2 k ∧ ¬ Mid k} ⊆ A159352 := by
    rintro p ⟨k, ⟨hk_p2, hk_nmid⟩, rfl⟩
    exact ⟨p2_exp_not_mid_prime hk_p2 hk_nmid, k, hk_p2.1, rfl⟩
  exact (hinf_k.image strictMono_ten_pow_add_three.injective.injOn).mono hmap_sub

end OMA.R_oeis_a104638_R1
