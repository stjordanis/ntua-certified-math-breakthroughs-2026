import Mathlib

-- Standalone mirror of Batch-13 reduction `oeis-a336485.R1` (self-contained).

/-!
# OEIS A336485: least k with p q s^k and r s^(2k+1) having equal phi and sigma

Source: https://oeis.org/A336485
Credit: Sudharsan Rajendiran

A336485(n) is the least positive integer `k` for which there exist primes `p, q, r` such that
`phi(p q s^k) = phi(r s^(2k+1))` and `sigma(p q s^k) = sigma(r s^(2k+1))`, where `s` is the `n`-th
prime. In the entry, positive integers `a` and `b` are called similar when `phi(a) = phi(b)`,
`tau(a) = tau(b)` and `sigma(a) = sigma(b)`. Vladimir Letsko conjectured (Jul 2020): for each prime
`s` there are infinitely many positive integers `k` such that `p q s^k` and `r s^(2k+1)` are similar
for some primes `p, q, r`. We state exactly this.

Conventions: `phi` is `Nat.totient`, `tau(m)` is `m.divisors.card` and `sigma(m)` is
`ArithmeticFunction.sigma 1 m`.
-/

namespace OMA.S_oeis_a336485

/-- Positive integers `a` and `b` are similar: equal totient, number of divisors and sum of
divisors. -/
def Similar (a b : ℕ) : Prop :=
  Nat.totient a = Nat.totient b ∧ a.divisors.card = b.divisors.card ∧
    ArithmeticFunction.sigma 1 a = ArithmeticFunction.sigma 1 b

end OMA.S_oeis_a336485

/-!
# First Reduction of `oeis-a336485` (OEIS A336485, Vladimir Letsko)

For any prime `s`, OEIS A336485 asks whether there are infinitely many `k ≥ 1` for which there
exist primes `p, q, r` such that `p * q * s ^ k` and `r * s ^ (2 * k + 1)` are `Similar`
(equal Euler totient `φ`, divisor count `τ`, and divisor sum `σ`).

## Unconditional Structural Core Proved Here

1. **Exact Multiplicativity of `φ`, `τ`, `σ`**: for distinct primes `p, q, r ≠ s` (`p ≠ q`) and
   `k ≥ 1`, `τ(p * q * s ^ k) = 4 * (k + 1) = τ(r * s ^ (2 * k + 1))` holds identically, while
   `φ`- and `σ`-equality reduce to `(p - 1) * (q - 1) = (r - 1) * S` and
   `(p + 1) * (q + 1) = (r + 1) * (S + 1)` where `S = s ^ (k + 1)`.
2. **Complete Universal Hyperbola Classification (All Primes `s`, Including `s = 2`)**:
   - *Impossibility of `2 ∈ {p, q, r}`* (for `p, q, r ≠ s`, `p ≠ q`, `k ≥ 1`).
   - *Necessity*: every odd-prime solution `p = 2 * a + 1`, `q = 2 * b + 1`, `r = 2 * c + 1`
     satisfies `2 * (a - S) * (b - S) = S * (S + 1)` over `ℤ` (both branches: either
     `S < a ∧ S < b` or `a < S ∧ b < S`) and `c + S = 2 * (a + b) + 1`.
   - *Sufficiency & Parametric Divisor Lift*: for any divisor `t` with `2 * t ∣ S * (S + 1)` and
     `2 * t ^ 2 < S * (S + 1)`, the explicit triple
       `p = 2 * S + 2 * t + 1`,
       `q = 2 * S + S * (S + 1) / t + 1`,
       `r = 6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3`
     satisfies `p ≠ q`, `p, q, r > s`, and whenever all three are prime yields
     `Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))`.
   - *Automatic Cofinite Non-Degeneracy (`strict_divisor_sep_eventually`)*: because `t` is fixed
     outside `m` while `S = s ^ (k₀ + m * M + 1)` grows exponentially with `m`, the strict
     separation `2 * t ^ 2 < S * (S + 1)` (hence `p < q` and `τ = 4 * (k + 1)`) holds
     unconditionally for every `m ≥ 2 * t`; `main` deletes the finite prefix `{m | m < 2 * t}`,
     so no degenerate `p = q` coincidence can occur along the infinite tail.
3. **Pure-Kernel Certifications**: certifies exact `Similar` instances for `s = 2` (`k = 1, 2`),
   `s = 3` (`k = 1`), `s = 5` (`k = 1`), and `s = 7` (`k = 1`).

## Reduction Hypotheses

- `H1`: Universal modular admissibility of fixed-`t` hyperbola divisor progressions `(t, k₀, M)`
  with `2 * t ∣ S * (S + 1)` avoiding all fixed prime divisors `ℓ` (non-degeneracy
  `2 * t ^ 2 < S * (S + 1)` is automatic for all `m ≥ 2 * t`).
- `H2`: Exponential-argument simultaneous prime-triple conjecture on admissible progressions
  (strictly stronger than polynomial Schinzel's Hypothesis H, since `S = s ^ (k₀ + m * M + 1)`
  grows exponentially in `m`).
-/

namespace OMA.R_oeis_a336485_R1

open OMA.S_oeis_a336485

/-- Universal modular admissibility of hyperbola divisor progressions: for every prime `s`,
there exist a divisor parameter `t ≥ 1`, offset `k₀ ≥ 1`, and period `M ≥ 1` such that
`2 * t ∣ S * (S + 1)` along `k = k₀ + m * M` (`S = s ^ (k + 1)`) and no prime `ℓ` divides every
triple product `(2*S + 2*t + 1) * (2*S + S*(S + 1)/t + 1) * (6*S + 4*t + 2*(S*(S + 1)/t) + 3)`. -/
def H1 : Prop :=
  ∀ s : ℕ, s.Prime →
    ∃ t k₀ M : ℕ, 1 ≤ t ∧ 1 ≤ k₀ ∧ 1 ≤ M ∧
      (∀ m : ℕ, 2 * t ∣ s ^ (k₀ + m * M + 1) * (s ^ (k₀ + m * M + 1) + 1)) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ∃ m : ℕ,
        let S := s ^ (k₀ + m * M + 1)
        ¬ ℓ ∣ (2 * S + 2 * t + 1) *
          (2 * S + S * (S + 1) / t + 1) *
          (6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3))

/-- Exponential-argument Schinzel prime-triple realization: every locally admissible hyperbola
progression `(2*S + 2*t + 1, 2*S + S*(S + 1)/t + 1, 6*S + 4*t + 2*(S*(S + 1)/t) + 3)` produces
infinitely many simultaneous prime triples. -/
def H2 : Prop :=
  ∀ s t k₀ M : ℕ, s.Prime → 1 ≤ t → 1 ≤ k₀ → 1 ≤ M →
    (∀ m : ℕ, 2 * t ∣ s ^ (k₀ + m * M + 1) * (s ^ (k₀ + m * M + 1) + 1)) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ m : ℕ,
      let S := s ^ (k₀ + m * M + 1)
      ¬ ℓ ∣ (2 * S + 2 * t + 1) *
        (2 * S + S * (S + 1) / t + 1) *
        (6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3)) →
    Set.Infinite {m : ℕ |
      let S := s ^ (k₀ + m * M + 1)
      (2 * S + 2 * t + 1).Prime ∧
      (2 * S + S * (S + 1) / t + 1).Prime ∧
      (6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3).Prime}

section

/-! ### Part 1: Multiplicativity of `φ`, `τ`, `σ` on `p * q * s ^ k` and `r * s ^ (2 * k + 1)` -/

private lemma geom_sum_double (s k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 2), s ^ i =
      (s ^ (k + 1) + 1) * ∑ i ∈ Finset.range (k + 1), s ^ i := by
  have hsplit : 2 * k + 2 = (k + 1) + (k + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hshift :
      ∑ i ∈ Finset.range (k + 1), s ^ (k + 1 + i) =
        s ^ (k + 1) * ∑ i ∈ Finset.range (k + 1), s ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]
  rw [hshift]
  ring

private lemma sigma_one_prime (p : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
  simpa [Finset.sum_range_succ, pow_one, add_comm] using h

private lemma sigma_one_prime_pow (s k : ℕ) (hs : s.Prime) :
    ArithmeticFunction.sigma 1 (s ^ k) = ∑ i ∈ Finset.range (k + 1), s ^ i := by
  simpa [pow_one] using ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := k) hs

private lemma sigma_one_prime_pow_pos (s k : ℕ) (hs : s.Prime) :
    0 < ArithmeticFunction.sigma 1 (s ^ k) := by
  rw [sigma_one_prime_pow s k hs, Finset.sum_range_succ']
  simp

private lemma sigma_one_prime_pow_double (s k : ℕ) (hs : s.Prime) :
    ArithmeticFunction.sigma 1 (s ^ (2 * k + 1)) =
      (s ^ (k + 1) + 1) * ArithmeticFunction.sigma 1 (s ^ k) := by
  rw [sigma_one_prime_pow s (2 * k + 1) hs, sigma_one_prime_pow s k hs]
  exact geom_sum_double s k

private lemma totient_prime_pow_double (s k : ℕ) (hs : s.Prime) (hk : 0 < k) :
    Nat.totient (s ^ (2 * k + 1)) = s ^ (k + 1) * Nat.totient (s ^ k) := by
  rw [Nat.totient_prime_pow hs (by omega), Nat.totient_prime_pow hs hk]
  have hexp : 2 * k + 1 - 1 = (k + 1) + (k - 1) := by omega
  rw [hexp, pow_add, mul_assoc]

private lemma totient_prime_pow_pos (s k : ℕ) (hs : s.Prime) (hk : 0 < k) :
    0 < Nat.totient (s ^ k) := by
  rw [Nat.totient_prime_pow hs hk]
  exact Nat.mul_pos (pow_pos hs.pos _) (Nat.sub_pos_of_lt hs.one_lt)

private lemma coprime_of_ne_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime p q :=
  (hp.coprime_iff_not_dvd).mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

private lemma totient_pqs {p q s k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    Nat.totient (p * q * s ^ k) = (p - 1) * (q - 1) * Nat.totient (s ^ k) := by
  have hcpq : Nat.Coprime p q := coprime_of_ne_primes hp hq hpq
  have hcps : Nat.Coprime p (s ^ k) := (coprime_of_ne_primes hp hs hps).pow_right k
  have hcqs : Nat.Coprime q (s ^ k) := (coprime_of_ne_primes hq hs hqs).pow_right k
  have hcpqs : Nat.Coprime (p * q) (s ^ k) := hcps.mul_left hcqs
  rw [Nat.totient_mul hcpqs, Nat.totient_mul hcpq, Nat.totient_prime hp, Nat.totient_prime hq]

private lemma totient_rs {r s m : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    Nat.totient (r * s ^ m) = (r - 1) * Nat.totient (s ^ m) := by
  have hcrs : Nat.Coprime r (s ^ m) := (coprime_of_ne_primes hr hs hrs).pow_right m
  rw [Nat.totient_mul hcrs, Nat.totient_prime hr]

private lemma sigma_one_pqs {p q s k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    ArithmeticFunction.sigma 1 (p * q * s ^ k) =
      (p + 1) * (q + 1) * ArithmeticFunction.sigma 1 (s ^ k) := by
  have hcpq : Nat.Coprime p q := coprime_of_ne_primes hp hq hpq
  have hcps : Nat.Coprime p (s ^ k) := (coprime_of_ne_primes hp hs hps).pow_right k
  have hcqs : Nat.Coprime q (s ^ k) := (coprime_of_ne_primes hq hs hqs).pow_right k
  have hcpqs : Nat.Coprime (p * q) (s ^ k) := hcps.mul_left hcqs
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcpqs,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcpq,
    sigma_one_prime p hp, sigma_one_prime q hq]

private lemma sigma_one_rs {r s m : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    ArithmeticFunction.sigma 1 (r * s ^ m) = (r + 1) * ArithmeticFunction.sigma 1 (s ^ m) := by
  have hcrs : Nat.Coprime r (s ^ m) := (coprime_of_ne_primes hr hs hrs).pow_right m
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcrs, sigma_one_prime r hr]

private lemma card_divisors_prime_pow (s k : ℕ) (hs : s.Prime) :
    (s ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hs, Finset.card_map, Finset.card_range]

private lemma card_divisors_prime (p : ℕ) (hp : p.Prime) : p.divisors.card = 2 := by
  simpa [pow_one] using card_divisors_prime_pow p 1 hp

private lemma card_divisors_pqs {p q s k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    (p * q * s ^ k).divisors.card = 4 * (k + 1) := by
  have hcpq : Nat.Coprime p q := coprime_of_ne_primes hp hq hpq
  have hcpqs : Nat.Coprime (p * q) (s ^ k) :=
    ((coprime_of_ne_primes hp hs hps).pow_right k).mul_left
      ((coprime_of_ne_primes hq hs hqs).pow_right k)
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcpqs,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcpq,
    ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply,
    card_divisors_prime p hp, card_divisors_prime q hq, card_divisors_prime_pow s k hs]
  ring

private lemma card_divisors_rs {r s k : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    (r * s ^ (2 * k + 1)).divisors.card = 4 * (k + 1) := by
  have hcrs : Nat.Coprime r (s ^ (2 * k + 1)) :=
    (coprime_of_ne_primes hr hs hrs).pow_right (2 * k + 1)
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcrs,
    ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply,
    card_divisors_prime r hr, card_divisors_prime_pow s (2 * k + 1) hs]
  ring

/-- Exact reduction of `Similar` for distinct primes `p, q, r ≠ s` (`p ≠ q`, `k ≥ 1`) to the
two elementary polynomial equations in `S = s ^ (k + 1)`. -/
theorem similar_iff_equations {p q r s k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : 0 < k) (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) :
    S_oeis_a336485.Similar (p * q * s ^ k) (r * s ^ (2 * k + 1)) ↔
      (p - 1) * (q - 1) = (r - 1) * s ^ (k + 1) ∧
      (p + 1) * (q + 1) = (r + 1) * (s ^ (k + 1) + 1) := by
  unfold S_oeis_a336485.Similar
  rw [totient_pqs hp hq hs hpq hps hqs, totient_rs hr hs hrs,
    totient_prime_pow_double s k hs hk,
    card_divisors_pqs hp hq hs hpq hps hqs, card_divisors_rs hr hs hrs,
    sigma_one_pqs hp hq hs hpq hps hqs, sigma_one_rs hr hs hrs,
    sigma_one_prime_pow_double s k hs]
  have hφ : 0 < Nat.totient (s ^ k) := totient_prime_pow_pos s k hs hk
  have hσ : 0 < ArithmeticFunction.sigma 1 (s ^ k) := sigma_one_prime_pow_pos s k hs
  constructor
  · rintro ⟨h1, _, h3⟩
    have h1' : (p - 1) * (q - 1) * Nat.totient (s ^ k) =
        (r - 1) * s ^ (k + 1) * Nat.totient (s ^ k) := by
      simpa [mul_assoc] using h1
    have h3' : (p + 1) * (q + 1) * ArithmeticFunction.sigma 1 (s ^ k) =
        (r + 1) * (s ^ (k + 1) + 1) * ArithmeticFunction.sigma 1 (s ^ k) := by
      simpa [mul_assoc] using h3
    exact ⟨Nat.eq_of_mul_eq_mul_right hφ h1', Nat.eq_of_mul_eq_mul_right hσ h3'⟩
  · rintro ⟨h1, h3⟩
    refine ⟨?_, rfl, ?_⟩
    · rw [← mul_assoc, h1]
    · rw [← mul_assoc, h3]

/-! ### Part 2: Complete Universal Hyperbola Classification -/

/-- Unconditional impossibility of `2 ∈ {p, q, r}` for any distinct-prime solution
(`p, q, r ≠ s`, `p ≠ q`, `k ≥ 1`). -/
theorem two_not_mem_solution {p q r s k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : 0 < k) (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (hsim : S_oeis_a336485.Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))) :
    p ≠ 2 ∧ q ≠ 2 ∧ r ≠ 2 := by
  obtain ⟨hφ, hσ⟩ := (similar_iff_equations hp hq hr hs hk hpq hps hqs hrs).mp hsim
  have hS : 4 ≤ s ^ (k + 1) := by
    have hs2 : 2 ≤ s := hs.two_le
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ s ^ 2 := Nat.pow_le_pow_left hs2 2
      _ ≤ s ^ (k + 1) := Nat.pow_le_pow_right hs.pos (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hSz : (4 : ℤ) ≤ (s ^ (k + 1) : ℕ) := by exact_mod_cast hS
  have hnot_p : p ≠ 2 := by
    intro hpeq
    subst hpeq
    have h1 : q - 1 = (r - 1) * s ^ (k + 1) := by simpa using hφ
    have h2 : 3 * (q + 1) = (r + 1) * (s ^ (k + 1) + 1) := by simpa using hσ
    have h1z : (q : ℤ) - 1 = ((r : ℤ) - 1) * ((s ^ (k + 1) : ℕ) : ℤ) := by
      have hq1 : 1 ≤ q := by omega
      have hr1 : 1 ≤ r := by omega
      have hcast := congrArg (Nat.cast (R := ℤ)) h1
      rw [Nat.cast_sub hq1, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one] at hcast
      exact hcast
    have h2z : 3 * ((q : ℤ) + 1) = ((r : ℤ) + 1) * (((s ^ (k + 1) : ℕ) : ℤ) + 1) := by
      exact_mod_cast h2
    have hrz : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
    have heq : (2 * (r : ℤ) - 4) * ((s ^ (k + 1) : ℕ) : ℤ) + 5 = (r : ℤ) := by linarith
    by_cases hr_eq : r = 2
    · subst hr_eq; norm_num at heq
    · have hr3z : (3 : ℤ) ≤ (r : ℤ) := by omega
      nlinarith
  have hnot_q : q ≠ 2 := by
    intro hqeq
    subst hqeq
    have h1 : p - 1 = (r - 1) * s ^ (k + 1) := by simpa using hφ
    have h2 : 3 * (p + 1) = (r + 1) * (s ^ (k + 1) + 1) := by
      simpa [mul_comm] using hσ
    have h1z : (p : ℤ) - 1 = ((r : ℤ) - 1) * ((s ^ (k + 1) : ℕ) : ℤ) := by
      have hp1 : 1 ≤ p := by omega
      have hr1 : 1 ≤ r := by omega
      have hcast := congrArg (Nat.cast (R := ℤ)) h1
      rw [Nat.cast_sub hp1, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one] at hcast
      exact hcast
    have h2z : 3 * ((p : ℤ) + 1) = ((r : ℤ) + 1) * (((s ^ (k + 1) : ℕ) : ℤ) + 1) := by
      exact_mod_cast h2
    have hrz : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
    have heq : (2 * (r : ℤ) - 4) * ((s ^ (k + 1) : ℕ) : ℤ) + 5 = (r : ℤ) := by linarith
    by_cases hr_eq : r = 2
    · subst hr_eq; norm_num at heq
    · have hr3z : (3 : ℤ) ≤ (r : ℤ) := by omega
      nlinarith
  have hnot_r : r ≠ 2 := by
    intro hreq
    subst hreq
    have hp3 : 3 ≤ p := by omega
    have hq3 : 3 ≤ q := by omega
    have h1 : (p - 1) * (q - 1) = s ^ (k + 1) := by simpa using hφ
    have h2 : (p + 1) * (q + 1) = 3 * (s ^ (k + 1) + 1) := by simpa using hσ
    have h1z : ((p : ℤ) - 1) * ((q : ℤ) - 1) = ((s ^ (k + 1) : ℕ) : ℤ) := by
      have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      have hcast := congrArg (Nat.cast (R := ℤ)) h1
      rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hq1, Nat.cast_one] at hcast
      exact hcast
    have h2z : ((p : ℤ) + 1) * ((q : ℤ) + 1) = 3 * (((s ^ (k + 1) : ℕ) : ℤ) + 1) := by
      exact_mod_cast h2
    have hprod : ((p : ℤ) - 2) * ((q : ℤ) - 2) = 2 := by nlinarith
    have hp_ge : (1 : ℤ) ≤ (p : ℤ) - 2 := by omega
    have hq_ge : (1 : ℤ) ≤ (q : ℤ) - 2 := by omega
    have hp_le : (p : ℤ) ≤ 4 := by nlinarith
    have hq_le : (q : ℤ) ≤ 4 := by nlinarith
    have hp_or : p = 3 ∧ q = 4 ∨ p = 4 ∧ q = 3 := by omega
    rcases hp_or with ⟨_, hq4⟩ | ⟨hp4, _⟩
    · subst hq4; exact absurd hq (by decide)
    · subst hp4; exact absurd hp (by decide)
  exact ⟨hnot_p, hnot_q, hnot_r⟩

/-- Necessity direction of the universal hyperbola classification: every distinct-prime solution
`Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))` (`p, q, r ≠ s`, `p ≠ q`, `k ≥ 1`) has
`p = 2 * a + 1`, `q = 2 * b + 1`, `r = 2 * c + 1` satisfying
`2 * (a - S) * (b - S) = S * (S + 1)` over `ℤ` (upper branch `S < a ∧ S < b` or lower branch
`a < S ∧ b < S`) and `c + S = 2 * (a + b) + 1`. -/
theorem hyperbola_necessity {p q r s k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk : 0 < k) (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (hsim : S_oeis_a336485.Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))) :
    let S := s ^ (k + 1)
    ∃ a b c : ℕ,
      p = 2 * a + 1 ∧ q = 2 * b + 1 ∧ r = 2 * c + 1 ∧
      ((S < a ∧ S < b) ∨ (a < S ∧ b < S)) ∧
      2 * ((a : ℤ) - S) * ((b : ℤ) - S) = (S : ℤ) * ((S : ℤ) + 1) ∧
      c + S = 2 * (a + b) + 1 := by
  intro S
  obtain ⟨hp2, hq2, hr2⟩ := two_not_mem_solution hp hq hr hs hk hpq hps hqs hrs hsim
  obtain ⟨hφ, hσ⟩ := (similar_iff_equations hp hq hr hs hk hpq hps hqs hrs).mp hsim
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
  obtain ⟨c, hc⟩ := hr.odd_of_ne_two hr2
  have h1z : 2 * (a : ℤ) * (b : ℤ) = (c : ℤ) * (S : ℤ) := by
    have hnat : (2 * a) * (2 * b) = (2 * c) * S := by
      simpa [ha, hb, hc, S] using hφ
    have hZ : (2 * (a : ℤ)) * (2 * (b : ℤ)) = (2 * (c : ℤ)) * (S : ℤ) := by exact_mod_cast hnat
    linarith
  have h2z : 2 * ((a : ℤ) + (b : ℤ)) + 1 = (c : ℤ) + (S : ℤ) := by
    have hnat : (2 * a + 2) * (2 * b + 2) = (2 * c + 2) * (S + 1) := by
      simpa [ha, hb, hc, S] using hσ
    have hZ : (2 * (a : ℤ) + 2) * (2 * (b : ℤ) + 2) = (2 * (c : ℤ) + 2) * ((S : ℤ) + 1) := by
      exact_mod_cast hnat
    linarith
  have h2 : c + S = 2 * (a + b) + 1 := by exact_mod_cast h2z.symm
  have hS_pos : (0 : ℤ) < (S : ℤ) := by
    have : 0 < S := pow_pos hs.pos (k + 1)
    exact_mod_cast this
  have hhypZ : 2 * ((a : ℤ) - (S : ℤ)) * ((b : ℤ) - (S : ℤ)) = (S : ℤ) * ((S : ℤ) + 1) := by
    calc 2 * ((a : ℤ) - (S : ℤ)) * ((b : ℤ) - (S : ℤ))
        = 2 * (S : ℤ) ^ 2 - (S : ℤ) * (2 * ((a : ℤ) + (b : ℤ))) + 2 * (a : ℤ) * (b : ℤ) := by
          ring
      _ = 2 * (S : ℤ) ^ 2 - (S : ℤ) * ((c : ℤ) + (S : ℤ) - 1) + (c : ℤ) * (S : ℤ) := by
          rw [h1z, show 2 * ((a : ℤ) + (b : ℤ)) = (c : ℤ) + (S : ℤ) - 1 by linarith]
      _ = (S : ℤ) * ((S : ℤ) + 1) := by ring
  have hprod_pos : (0 : ℤ) < ((a : ℤ) - (S : ℤ)) * ((b : ℤ) - (S : ℤ)) := by
    have hrhs : (0 : ℤ) < (S : ℤ) * ((S : ℤ) + 1) := by nlinarith
    linarith
  have hbranch : (S < a ∧ S < b) ∨ (a < S ∧ b < S) := by
    rcases lt_trichotomy a S with hlt | heq | hgt
    · right
      refine ⟨hlt, ?_⟩
      have ha_neg : (a : ℤ) - (S : ℤ) < 0 := by omega
      have hb_neg : (b : ℤ) - (S : ℤ) < 0 := by nlinarith
      omega
    · subst heq
      simp at hprod_pos
    · left
      refine ⟨hgt, ?_⟩
      have ha_pos : 0 < (a : ℤ) - (S : ℤ) := by omega
      have hb_pos : 0 < (b : ℤ) - (S : ℤ) := by nlinarith
      omega
  exact ⟨a, b, c, ha, hb, hc, hbranch, hhypZ, h2⟩

/-- Sufficiency and parametric divisor lift: whenever `2 * t ∣ S * (S + 1)` with `t ≥ 1`,
`2 * t ^ 2 < S * (S + 1)`, and `p = 2*S + 2*t + 1`, `q = 2*S + S*(S+1)/t + 1`,
`r = 6*S + 4*t + 2*(S*(S+1)/t) + 3` (`S = s ^ (k + 1)`) are all prime, they yield an exact
`Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))` instance with `p ≠ q` and `p, q, r > s`. -/
theorem hyperbola_sufficiency {s t k : ℕ}
    (hs : s.Prime) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hdiv : 2 * t ∣ s ^ (k + 1) * (s ^ (k + 1) + 1))
    (hlt : 2 * t ^ 2 < s ^ (k + 1) * (s ^ (k + 1) + 1))
    (hp : (2 * s ^ (k + 1) + 2 * t + 1).Prime)
    (hq : (2 * s ^ (k + 1) + s ^ (k + 1) * (s ^ (k + 1) + 1) / t + 1).Prime)
    (hr : (6 * s ^ (k + 1) + 4 * t +
      2 * (s ^ (k + 1) * (s ^ (k + 1) + 1) / t) + 3).Prime) :
    let S := s ^ (k + 1)
    let p := 2 * S + 2 * t + 1
    let q := 2 * S + S * (S + 1) / t + 1
    let r := 6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3
    S_oeis_a336485.Similar (p * q * s ^ k) (r * s ^ (2 * k + 1)) := by
  intro S p q r
  obtain ⟨u, hu⟩ := hdiv
  have hquot : S * (S + 1) / t = 2 * u := by
    have hrewrite : S * (S + 1) = t * (2 * u) := by
      calc S * (S + 1) = 2 * t * u := hu
        _ = t * (2 * u) := by ring
    rw [hrewrite, Nat.mul_div_cancel_left (2 * u) (by omega)]
  have hp_eq : p = 2 * S + 2 * t + 1 := rfl
  have hq_eq : q = 2 * S + 2 * u + 1 := by
    change 2 * S + S * (S + 1) / t + 1 = 2 * S + 2 * u + 1
    rw [hquot]
  have hr_eq : r = 6 * S + 4 * t + 4 * u + 3 := by
    change 6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3 = 6 * S + 4 * t + 4 * u + 3
    rw [hquot]
    ring
  have htu : t < u := by
    have : 2 * t * t < 2 * t * u := by
      calc 2 * t * t = 2 * t ^ 2 := by ring
        _ < S * (S + 1) := hlt
        _ = 2 * t * u := hu
    exact Nat.lt_of_mul_lt_mul_left this
  have hS_gt : s < S := by
    calc s = s ^ 1 := (pow_one s).symm
      _ < s ^ (k + 1) := Nat.pow_lt_pow_right hs.one_lt (by omega)
  have hpq : p ≠ q := by omega
  have hps : p ≠ s := by omega
  have hqs : q ≠ s := by omega
  have hrs : r ≠ s := by omega
  rw [similar_iff_equations hp hq hr hs (by omega) hpq hps hqs hrs]
  change (p - 1) * (q - 1) = (r - 1) * S ∧ (p + 1) * (q + 1) = (r + 1) * (S + 1)
  rw [hp_eq, hq_eq, hr_eq]
  have htu_eq : 2 * t * u = S * (S + 1) := hu.symm
  constructor
  · have h1 : 2 * S + 2 * t + 1 - 1 = 2 * (S + t) := by omega
    have h2 : 2 * S + 2 * u + 1 - 1 = 2 * (S + u) := by omega
    have h3 : 6 * S + 4 * t + 4 * u + 3 - 1 = 2 * (3 * S + 2 * t + 2 * u + 1) := by omega
    rw [h1, h2, h3]
    calc 2 * (S + t) * (2 * (S + u))
        = 4 * S * S + 4 * S * t + 4 * S * u + 2 * (2 * t * u) := by ring
      _ = 4 * S * S + 4 * S * t + 4 * S * u + 2 * (S * (S + 1)) := by rw [htu_eq]
      _ = 2 * (3 * S + 2 * t + 2 * u + 1) * S := by ring
  · calc (2 * S + 2 * t + 1 + 1) * (2 * S + 2 * u + 1 + 1)
        = 4 * S * S + 4 * S * t + 4 * S * u + 8 * S + 4 * t + 4 * u + 4 +
            2 * (2 * t * u) := by ring
      _ = 4 * S * S + 4 * S * t + 4 * S * u + 8 * S + 4 * t + 4 * u + 4 +
            2 * (S * (S + 1)) := by rw [htu_eq]
      _ = (6 * S + 4 * t + 4 * u + 3 + 1) * (S + 1) := by ring

/-! ### Part 3: Pure-Kernel Certifications for `s = 2, 3, 5, 7` -/

/-- Pure-kernel certification for `s = 2, k = 1, t = 1`: `(p, q, r) = (11, 29, 71)`. -/
theorem cert_s2_k1 : S_oeis_a336485.Similar (11 * 29 * 2 ^ 1) (71 * 2 ^ (2 * 1 + 1)) := by
  have h := hyperbola_sufficiency (s := 2) (t := 1) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Pure-kernel certification for `s = 2, k = 2, t = 1`: `(p, q, r) = (19, 89, 199)`. -/
theorem cert_s2_k2 : S_oeis_a336485.Similar (19 * 89 * 2 ^ 2) (199 * 2 ^ (2 * 2 + 1)) := by
  have h := hyperbola_sufficiency (s := 2) (t := 1) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Pure-kernel certification for `s = 3, k = 1, t = 5`: `(p, q, r) = (29, 37, 113)`. -/
theorem cert_s3_k1 : S_oeis_a336485.Similar (29 * 37 * 3 ^ 1) (113 * 3 ^ (2 * 1 + 1)) := by
  have h := hyperbola_sufficiency (s := 3) (t := 5) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Pure-kernel certification for `s = 5, k = 1, t = 5`: `(p, q, r) = (61, 181, 433)`. -/
theorem cert_s5_k1 : S_oeis_a336485.Similar (61 * 181 * 5 ^ 1) (433 * 5 ^ (2 * 1 + 1)) := by
  have h := hyperbola_sufficiency (s := 5) (t := 5) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Pure-kernel certification for `s = 7, k = 1, t = 25`: `(p, q, r) = (149, 197, 593)`. -/
theorem cert_s7_k1 : S_oeis_a336485.Similar (149 * 197 * 7 ^ 1) (593 * 7 ^ (2 * 1 + 1)) := by
  have h := hyperbola_sufficiency (s := 7) (t := 25) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-! ### Part 4: Cofinite Separation & Main Reduction Theorem -/

private lemma strict_divisor_sep_eventually {s t k₀ M : ℕ}
    (hs : s.Prime) (hM : 1 ≤ M) :
    ∀ m : ℕ, 2 * t ≤ m →
      2 * t ^ 2 < s ^ (k₀ + m * M + 1) * (s ^ (k₀ + m * M + 1) + 1) := by
  intro m hm
  have hs2 : 2 ≤ s := hs.two_le
  have hexp : m < k₀ + m * M + 1 := by
    have : m ≤ m * M := Nat.le_mul_of_pos_right m hM
    omega
  have hpow : 2 * t < s ^ (k₀ + m * M + 1) := by
    calc 2 * t ≤ m := hm
      _ < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ s ^ m := Nat.pow_le_pow_left hs2 m
      _ < s ^ (k₀ + m * M + 1) := Nat.pow_lt_pow_right hs.one_lt hexp
  nlinarith

/-- Main reduction of `OMA.S_oeis_a336485.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → (
    ∀ s : ℕ, s.Prime →
    Set.Infinite {k : ℕ | 0 < k ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))}) := by
  intro h1 h2 s hs
  obtain ⟨t, k₀, M, ht, hk₀, hM, hdiv, hadm⟩ := h1 s hs
  have hinf_m : Set.Infinite {m : ℕ |
      let S := s ^ (k₀ + m * M + 1)
      (2 * S + 2 * t + 1).Prime ∧
      (2 * S + S * (S + 1) / t + 1).Prime ∧
      (6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3).Prime} :=
    h2 s t k₀ M hs ht hk₀ hM hdiv hadm
  have hfin_small : ({m : ℕ | m < 2 * t} : Set ℕ).Finite := Set.finite_lt_nat (2 * t)
  have hinf_large : Set.Infinite ({m : ℕ |
      let S := s ^ (k₀ + m * M + 1)
      (2 * S + 2 * t + 1).Prime ∧
      (2 * S + S * (S + 1) / t + 1).Prime ∧
      (6 * S + 4 * t + 2 * (S * (S + 1) / t) + 3).Prime} \ {m : ℕ | m < 2 * t}) :=
    hinf_m.sdiff hfin_small
  have hinj : Function.Injective (fun m : ℕ => k₀ + m * M) := by
    intro m₁ m₂ heq
    have : m₁ * M = m₂ * M := Nat.add_left_cancel heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  refine (hinf_large.image hinj.injOn).mono ?_
  rintro k ⟨m, ⟨⟨hp, hq, hr⟩, hge⟩, rfl⟩
  have hm_ge : 2 * t ≤ m := not_lt.mp hge
  have hk_ge1 : 1 ≤ k₀ + m * M := le_trans hk₀ (Nat.le_add_right k₀ (m * M))
  refine ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hk_ge1,
    2 * s ^ (k₀ + m * M + 1) + 2 * t + 1,
    2 * s ^ (k₀ + m * M + 1) + s ^ (k₀ + m * M + 1) * (s ^ (k₀ + m * M + 1) + 1) / t + 1,
    6 * s ^ (k₀ + m * M + 1) + 4 * t +
      2 * (s ^ (k₀ + m * M + 1) * (s ^ (k₀ + m * M + 1) + 1) / t) + 3,
    hp, hq, hr, ?_⟩
  exact hyperbola_sufficiency hs ht hk_ge1 (hdiv m)
    (strict_divisor_sep_eventually hs hM m hm_ge) hp hq hr

end

end OMA.R_oeis_a336485_R1
