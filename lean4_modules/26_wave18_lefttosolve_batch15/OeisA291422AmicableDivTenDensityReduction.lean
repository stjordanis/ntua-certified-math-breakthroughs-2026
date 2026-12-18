import Mathlib

-- Standalone mirror of Batch-15 reduction `oeis-a291422.R1` (self-contained).

/-!
# OEIS A291422: amicable pairs whose sum is divisible by 10

Source: https://oeis.org/A291422
Credit: Sudharsan Rajendiran

A291422 lists the amicable pairs (m, n) whose sum m + n is divisible by 10. The entry
conjectures that, as the number of amicable pairs considered tends to infinity, the percentage of
amicable pairs whose sum is divisible by ten tends to 100%.

Conventions: an amicable pair is (m, n) with m < n, s(m) = n and s(n) = m, where s is the sum of
proper divisors; pairs are ordered by their smaller member m. The proportion among the pairs
considered so far is taken over the pairs with smaller member m ≤ x, and the conjecture is that
this proportion tends to 1 as x tends to infinity (the proportion along the first N pairs has the
same limit when there are infinitely many pairs).
-/

namespace OMA.S_oeis_a291422

/-- The sum of the proper divisors of m. -/
def s (m : ℕ) : ℕ :=
  ∑ d ∈ m.properDivisors, d

/-- m is the smaller member of an amicable pair (m, s(m)). -/
def IsAmicableSmall (m : ℕ) : Prop :=
  m < s m ∧ s (s m) = m

instance : DecidablePred IsAmicableSmall := fun m =>
  inferInstanceAs (Decidable (m < s m ∧ s (s m) = m))

end OMA.S_oeis_a291422

/-!
# First Reduction of `oeis-a291422` (OEIS A291422: Amicable Pairs with Sum Divisible by 10)

OEIS A291422 lists amicable pairs `(m, n)` (`m < n`, `s m = n`, `s n = m`, where `s` is the sum
of proper divisors) whose sum `m + n` is divisible by `10`. The OEIS conjecture asserts that
among all amicable pairs with smaller member `m ≤ x`, the proportion satisfying `10 ∣ m + s m`
tends to `1` as `x → ∞`.

## Unconditional Structural Core Proved Here

1. **Exact Divisor-Sum Identities & Multiplicativity**: proves `m + s m = ∑ d ∈ m.divisors, d`
   for `0 < m`, `σ m = σ (s m)` for every amicable pair `(m, s m)`, and the complete prime-power
   factorization `σ m = ∏ p ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i`.
2. **Classical Odd-`σ` Square Classification**: proves unconditionally for every `m ≥ 1` that
   `Odd (∑ d ∈ m.divisors, d) ↔ IsSquare m ∨ ∃ b : ℕ, m = 2 * b ^ 2`.
3. **Unconditional `O(√x)` Odd-Sum Amicable Bound**: proves that the count of amicable pairs with
   `m ≤ x` and `¬ 2 ∣ m + s m` is at most `2 * Nat.sqrt x + 2` for every `x : ℕ`.
4. **Unconditional Mod-5 Prime-Power Criterion**: proves that for every `m ≥ 1` with
   `¬ 5 ∣ m + s m`, no prime factor `p ∈ m.primeFactors` satisfies
   `5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i`.
5. **Unconditional CRT Union-Bound Squeeze**: proves for all `x ≥ 220` that
   `1 - (4 * (Nat.sqrt x : ℝ) / A x + A_5 x / A x) ≤ A_10 x / A x ≤ 1`.
6. **Pure-Kernel Certifications**: certifies exact amicable pairs `(220, 284)` (`10 ∤ 504`),
   `(1184, 1210)` (`10 ∤ 2394`), and `(6232, 6368)` (`10 ∣ 12600`, first A291422 member).

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Super-`√x` growth of amicable pairs (`Nat.sqrt x / A(x) → 0`), consistent with Erdős and
  Pomerance heuristics. Controls only the odd-sum (`¬ 2 ∣ m + s m`) exceptional set via the
  unconditional `2 * √x + 2` bound; says nothing about divisibility by `5`.
- `H2`: Asymptotic vanishing among amicable pairs of numbers avoiding `5 ∣ σ(p ^ v_p(m))` at
  every prime factor `p`. Controls only the mod-5 exceptional set; says nothing about parity
  (`2 ∣ m + s m`).
-/

namespace OMA.R_oeis_a291422_R1

open OMA.S_oeis_a291422

/-- Super-`√x` growth of amicable pairs: `Nat.sqrt x / A(x) → 0` as `x → ∞`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun x : ℕ =>
      (Nat.sqrt x : ℝ) / (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ))
    Filter.atTop (nhds 0)

/-- Asymptotic vanishing of `5`-avoiding amicable pairs: the proportion of amicable pairs with
`m ≤ x` whose every prime power `p ^ v_p(m)` satisfies `¬ 5 ∣ ∑_{i=0}^{v_p(m)} p^i` tends to `0`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun x : ℕ =>
      ((((Finset.range (x + 1)).filter
        (fun m => IsAmicableSmall m ∧
          ∀ p ∈ m.primeFactors,
            ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card : ℝ) /
        (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)))
    Filter.atTop (nhds 0)

section

/-- Sum of all positive divisors of `m`. -/
private def sigma1 (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, d

/-- `sigma1 m` coincides with Mathlib's `ArithmeticFunction.sigma 1 m`. -/
private lemma sigma1_eq_arith_sigma (m : ℕ) :
    sigma1 m = ArithmeticFunction.sigma 1 m := by
  simp [sigma1, ArithmeticFunction.sigma_apply]

/-- For `m > 0`, `m.divisors` is `insert m m.properDivisors`. -/
private lemma divisors_eq_insert_properDivisors {m : ℕ} (hm : 0 < m) :
    m.divisors = insert m m.properDivisors := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hd, _⟩
    rcases lt_or_eq_of_le (Nat.le_of_dvd hm hd) with hlt | rfl
    · exact Or.inr ⟨hd, hlt⟩
    · exact Or.inl rfl
  · rintro (hdm | ⟨hd, _⟩)
    · rw [hdm]
      exact ⟨dvd_refl m, hm.ne'⟩
    · exact ⟨hd, hm.ne'⟩

/-- Fundamental identity: `m + s m = sigma1 m` for every positive `m`. -/
theorem add_s_eq_sigma1 {m : ℕ} (hm : 0 < m) : m + s m = sigma1 m := by
  have hnot : m ∉ m.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma1, divisors_eq_insert_properDivisors hm, Finset.sum_insert hnot, s]

/-- Every smaller member of an amicable pair is positive. -/
theorem amicable_pos {m : ℕ} (hm : IsAmicableSmall m) : 0 < m := by
  by_contra h
  have hm0 : m = 0 := by omega
  subst hm0
  have hs0 : s 0 = 0 := by simp [s]
  have hlt := hm.1
  omega

/-- Both members of an amicable pair have the same divisor sum `sigma1`. -/
theorem sigma1_eq_sigma1_s {m : ℕ} (hm : IsAmicableSmall m) :
    sigma1 m = sigma1 (s m) := by
  have hm0 : 0 < m := amicable_pos hm
  have hs0 : 0 < s m := lt_trans hm0 hm.1
  rw [← add_s_eq_sigma1 hm0, ← add_s_eq_sigma1 hs0, hm.2, add_comm]

/-- Multiplicativity of `sigma1` on coprime arguments. -/
theorem sigma1_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma1 (a * b) = sigma1 a * sigma1 b := by
  rw [sigma1_eq_arith_sigma, sigma1_eq_arith_sigma, sigma1_eq_arith_sigma]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

/-- Prime-power evaluation of `sigma1`. -/
theorem sigma1_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma1, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

/-- Product over a finite set of distinct prime powers distributes through `sigma1`. -/
private lemma sigma1_prod_prime_pow (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    sigma1 (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, ∑ i ∈ Finset.range (f p + 1), p ^ i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [sigma1]
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ s, q ^ f q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact ((hp.coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd))).pow_left (f p)).pow_right (f q)
    rw [sigma1_mul_of_coprime hcop, sigma1_prime_pow hp (f p), ih hs]

/-- Product of prime powers over `n.primeFactors` reconstructs any nonzero `n`. -/
private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

/-- Complete multiplicative prime-power formula for `sigma1 m` (`m > 0`). -/
theorem sigma1_eq_prod_primeFactors {m : ℕ} (hm : 0 < m) :
    sigma1 m =
      ∏ p ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    prod_primeFactors_pow_eq_self hm.ne'
  conv_lhs => rw [← hprod]
  exact sigma1_prod_prime_pow m.primeFactors (fun p => m.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- Every prime-power geometric sum at `p = 2` is odd. -/
private lemma odd_geom_sum_two (k : ℕ) : Odd (∑ i ∈ Finset.range (k + 1), 2 ^ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hev : Even (2 ^ (k + 1)) := by
      rw [pow_succ']
      exact even_two_mul (2 ^ k)
    exact ih.add_even hev

/-- For an odd prime `p`, `∑_{i=0}^k p^i` is odd if and only if `k` is even. -/
private lemma odd_geom_sum_odd_prime {p : ℕ} (hp : Odd p) (k : ℕ) :
    Odd (∑ i ∈ Finset.range (k + 1), p ^ i) ↔ Even k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : Odd (p ^ (k + 1)) := hp.pow
    have hnev : ¬ Even (p ^ (k + 1)) := Nat.not_even_iff_odd.mpr hpow
    rw [Nat.odd_add, iff_false_intro hnev, iff_false, Nat.even_add_one, ← ih]

/-- A finite product of natural numbers is odd iff every factor is odd. -/
private lemma odd_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    Odd (∏ x ∈ S, f x) ↔ ∀ x ∈ S, Odd (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Nat.odd_mul, ih]
    simp

/-- Parity characterization of `sigma1 m`: `Odd (sigma1 m)` iff every odd prime factor of `m`
appears with even exponent. -/
theorem odd_sigma1_iff_even_odd_prime_exponents {m : ℕ} (hm : 0 < m) :
    Odd (sigma1 m) ↔ ∀ p ∈ m.primeFactors, p ≠ 2 → Even (m.factorization p) := by
  rw [sigma1_eq_prod_primeFactors hm, odd_finset_prod]
  constructor
  · intro h p hp hp2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hop : Odd p := hprime.odd_of_ne_two hp2
    exact (odd_geom_sum_odd_prime hop (m.factorization p)).mp (h p hp)
  · intro h p hp
    by_cases hp2 : p = 2
    · subst hp2
      exact odd_geom_sum_two (m.factorization 2)
    · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hop : Odd p := hprime.odd_of_ne_two hp2
      exact (odd_geom_sum_odd_prime hop (m.factorization p)).mpr (h p hp hp2)

/-- Classical odd-`σ` square classification: for `m ≥ 1`, `Odd (sigma1 m)` holds if and only if
`m` is a square or twice a square. -/
theorem odd_sigma1_iff_square_or_two_mul_square {m : ℕ} (hm : 0 < m) :
    Odd (sigma1 m) ↔ IsSquare m ∨ ∃ b : ℕ, m = 2 * b ^ 2 := by
  rw [odd_sigma1_iff_even_odd_prime_exponents hm]
  constructor
  · intro h
    by_cases h2 : Even (m.factorization 2)
    · left
      let b := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
      refine ⟨b, ?_⟩
      have hb : b * b = ∏ p ∈ m.primeFactors, p ^ (2 * (m.factorization p / 2)) := by
        dsimp [b]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        rw [← pow_add, two_mul]
      rw [hb]
      have hcongr :
          ∏ p ∈ m.primeFactors, p ^ (2 * (m.factorization p / 2)) =
            ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        refine Finset.prod_congr rfl (fun p hp => ?_)
        have hev : Even (m.factorization p) := by
          by_cases hp2 : p = 2
          · subst hp2; exact h2
          · exact h p hp hp2
        rcases hev with ⟨k, hk⟩
        have hdiv : 2 * ((k + k) / 2) = k + k := by omega
        rw [hk, hdiv]
      rw [hcongr, prod_primeFactors_pow_eq_self hm.ne']
    · right
      have hodd2 : Odd (m.factorization 2) := Nat.not_even_iff_odd.mp h2
      have h2mem : 2 ∈ m.primeFactors := by
        rw [Nat.mem_primeFactors]
        refine ⟨Nat.prime_two, ?_, hm.ne'⟩
        have hpos : 0 < m.factorization 2 := by
          rcases hodd2 with ⟨k, hk⟩; omega
        exact Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hm.ne' |>.mpr hpos
      let b := 2 ^ (m.factorization 2 / 2) *
        ∏ p ∈ m.primeFactors.erase 2, p ^ (m.factorization p / 2)
      refine ⟨b, ?_⟩
      have h2pow : 2 * (2 ^ (m.factorization 2 / 2)) ^ 2 = 2 ^ m.factorization 2 := by
        rcases hodd2 with ⟨k, hk⟩
        have hdiv : (2 * k + 1) / 2 = k := by omega
        rw [hk, hdiv, ← pow_mul, mul_comm k 2, ← pow_succ']
      have hrest :
          (∏ p ∈ m.primeFactors.erase 2, p ^ (m.factorization p / 2)) ^ 2 =
            ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl (fun p hp => ?_)
        have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpmem : p ∈ m.primeFactors := (Finset.mem_erase.mp hp).2
        rcases h p hpmem hpne with ⟨k, hk⟩
        rw [hk, ← pow_mul]
        congr 1
        omega
      have hmul : 2 * b ^ 2 =
          2 ^ m.factorization 2 * ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p := by
        dsimp [b]
        rw [mul_pow, ← mul_assoc, h2pow, hrest]
      rw [hmul,
        Finset.mul_prod_erase m.primeFactors (fun p => p ^ m.factorization p) h2mem,
        prod_primeFactors_pow_eq_self hm.ne']
  · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩) p hp hp2
    · have hb0 : b ≠ 0 := by
        intro hb; subst hb; simp at hm
      rw [Nat.factorization_mul hb0 hb0, Finsupp.add_apply]
      exact ⟨b.factorization p, rfl⟩
    · have hb0 : b ≠ 0 := by
        intro hb; subst hb; simp at hm
      have hb20 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hb20, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h2p : (2 : ℕ).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp hd))
      rw [h2p, zero_add]
      exact even_two_mul (b.factorization p)

/-- Unconditional `O(√x)` upper bound on amicable pairs with odd sum `m + s m`. -/
theorem card_odd_amicable_le (x : ℕ) :
    ((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ ¬ 2 ∣ m + s m)).card ≤
      2 * Nat.sqrt x + 2 := by
  let S1 := (Finset.range (Nat.sqrt x + 1)).image (fun b => b ^ 2)
  let S2 := (Finset.range (Nat.sqrt x + 1)).image (fun b => 2 * b ^ 2)
  have hsub :
      (Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ ¬ 2 ∣ m + s m) ⊆ S1 ∪ S2 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    rcases hm with ⟨hmx, ham, hndvd⟩
    have hm0 : 0 < m := amicable_pos ham
    have hodd : Odd (sigma1 m) := by
      rw [← add_s_eq_sigma1 hm0]
      exact Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hndvd ⟨k, by omega⟩)
    rw [Finset.mem_union]
    rcases (odd_sigma1_iff_square_or_two_mul_square hm0).mp hodd with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · left
      refine Finset.mem_image.mpr ⟨b, ?_, sq b⟩
      rw [Finset.mem_range]
      have hbx : b * b ≤ x := by omega
      have hle : b ≤ Nat.sqrt x := Nat.le_sqrt.mpr hbx
      omega
    · right
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      rw [Finset.mem_range]
      have hbx : b * b ≤ x := by nlinarith
      have hle : b ≤ Nat.sqrt x := Nat.le_sqrt.mpr hbx
      omega
  have hcard1 : S1.card ≤ Nat.sqrt x + 1 :=
    (Finset.card_image_le).trans (by simp)
  have hcard2 : S2.card ≤ Nat.sqrt x + 1 :=
    (Finset.card_image_le).trans (by simp)
  calc
    ((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ ¬ 2 ∣ m + s m)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ (Nat.sqrt x + 1) + (Nat.sqrt x + 1) := add_le_add hcard1 hcard2
    _ = 2 * Nat.sqrt x + 2 := by ring

/-- Unconditional mod-5 prime-power obstruction: if `¬ 5 ∣ m + s m` (`m > 0`), then every prime
factor `p` of `m` satisfies `¬ 5 ∣ ∑_{i=0}^{v_p(m)} p^i`. -/
theorem not_five_dvd_prime_pow_sum {m : ℕ} (hm : 0 < m) (h5 : ¬ 5 ∣ m + s m) :
    ∀ p ∈ m.primeFactors, ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i := by
  intro p hp hdvd
  apply h5
  rw [add_s_eq_sigma1 hm, sigma1_eq_prod_primeFactors hm]
  exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ hp)

/-- Pure-kernel certification of the first amicable pair `(220, 284)` (`10 ∤ 504`). -/
theorem cert_amicable_220 : IsAmicableSmall 220 ∧ s 220 = 284 ∧ ¬ 10 ∣ 220 + s 220 := by
  have h220 : sigma1 220 = 504 := by
    have hfac : (220 : ℕ) = 2 ^ 2 * (5 ^ 1 * 11 ^ 1) := by norm_num
    rw [hfac, sigma1_mul_of_coprime (by norm_num), sigma1_mul_of_coprime (by norm_num),
      sigma1_prime_pow (by norm_num) 2, sigma1_prime_pow (by norm_num) 1,
      sigma1_prime_pow (by norm_num) 1]
    norm_num [Finset.sum_range_succ]
  have h284 : sigma1 284 = 504 := by
    have hfac : (284 : ℕ) = 2 ^ 2 * 71 ^ 1 := by norm_num
    rw [hfac, sigma1_mul_of_coprime (by norm_num),
      sigma1_prime_pow (by norm_num) 2, sigma1_prime_pow (by norm_num) 1]
    norm_num [Finset.sum_range_succ]
  have hs220 : s 220 = 284 := by
    have h := add_s_eq_sigma1 (by norm_num : 0 < 220)
    omega
  have hs284 : s 284 = 220 := by
    have h := add_s_eq_sigma1 (by norm_num : 0 < 284)
    omega
  refine ⟨⟨?_, ?_⟩, hs220, ?_⟩
  · omega
  · rw [hs220, hs284]
  · rw [hs220]; norm_num

/-- Pure-kernel certification of the second amicable pair `(1184, 1210)` (`10 ∤ 2394`). -/
theorem cert_amicable_1184 : IsAmicableSmall 1184 ∧ s 1184 = 1210 ∧ ¬ 10 ∣ 1184 + s 1184 := by
  have h1184 : sigma1 1184 = 2394 := by
    have hfac : (1184 : ℕ) = 2 ^ 5 * 37 ^ 1 := by norm_num
    rw [hfac, sigma1_mul_of_coprime (by norm_num),
      sigma1_prime_pow (by norm_num) 5, sigma1_prime_pow (by norm_num) 1]
    norm_num [Finset.sum_range_succ]
  have h1210 : sigma1 1210 = 2394 := by
    have hfac : (1210 : ℕ) = 2 ^ 1 * (5 ^ 1 * 11 ^ 2) := by norm_num
    rw [hfac, sigma1_mul_of_coprime (by norm_num), sigma1_mul_of_coprime (by norm_num),
      sigma1_prime_pow (by norm_num) 1, sigma1_prime_pow (by norm_num) 1,
      sigma1_prime_pow (by norm_num) 2]
    norm_num [Finset.sum_range_succ]
  have hs1184 : s 1184 = 1210 := by
    have h := add_s_eq_sigma1 (by norm_num : 0 < 1184)
    omega
  have hs1210 : s 1210 = 1184 := by
    have h := add_s_eq_sigma1 (by norm_num : 0 < 1210)
    omega
  refine ⟨⟨?_, ?_⟩, hs1184, ?_⟩
  · omega
  · rw [hs1184, hs1210]
  · rw [hs1184]; norm_num

/-- Pure-kernel certification of `(6232, 6368)` (`10 ∣ 12600`), the first member of A291422. -/
theorem cert_amicable_6232 : IsAmicableSmall 6232 ∧ s 6232 = 6368 ∧ 10 ∣ 6232 + s 6232 := by
  have h6232 : sigma1 6232 = 12600 := by
    have hfac : (6232 : ℕ) = 2 ^ 3 * (19 ^ 1 * 41 ^ 1) := by norm_num
    rw [hfac, sigma1_mul_of_coprime (by norm_num), sigma1_mul_of_coprime (by norm_num),
      sigma1_prime_pow (by norm_num) 3, sigma1_prime_pow (by norm_num) 1,
      sigma1_prime_pow (by norm_num) 1]
    norm_num [Finset.sum_range_succ]
  have h6368 : sigma1 6368 = 12600 := by
    have hfac : (6368 : ℕ) = 2 ^ 5 * 199 ^ 1 := by norm_num
    rw [hfac, sigma1_mul_of_coprime (by norm_num),
      sigma1_prime_pow (by norm_num) 5, sigma1_prime_pow (by norm_num) 1]
    norm_num [Finset.sum_range_succ]
  have hs6232 : s 6232 = 6368 := by
    have h := add_s_eq_sigma1 (by norm_num : 0 < 6232)
    omega
  have hs6368 : s 6368 = 6232 := by
    have h := add_s_eq_sigma1 (by norm_num : 0 < 6368)
    omega
  refine ⟨⟨?_, ?_⟩, hs6232, ?_⟩
  · omega
  · rw [hs6232, hs6368]
  · rw [hs6232]; norm_num

/-- For `x ≥ 220`, the amicable pair count `A(x)` is positive. -/
theorem amicable_card_pos {x : ℕ} (hx : 220 ≤ x) :
    0 < ((Finset.range (x + 1)).filter IsAmicableSmall).card := by
  refine Finset.card_pos.mpr ⟨220, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, cert_amicable_220.1⟩

/-- Unconditional CRT counting inequality: every amicable `m ≤ x` satisfies `10 ∣ m + s m`,
has odd `m + s m`, or avoids `5 ∣ σ(p ^ v_p(m))` at all prime factors `p`. -/
theorem card_amicable_le_div10_add_exceptional (x : ℕ) :
    ((Finset.range (x + 1)).filter IsAmicableSmall).card ≤
      ((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card +
      (2 * Nat.sqrt x + 2) +
      ((Finset.range (x + 1)).filter
        (fun m => IsAmicableSmall m ∧
          ∀ p ∈ m.primeFactors,
            ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card := by
  let A := (Finset.range (x + 1)).filter IsAmicableSmall
  let A10 := (Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)
  let A2 := (Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ ¬ 2 ∣ m + s m)
  let A5 := (Finset.range (x + 1)).filter
    (fun m => IsAmicableSmall m ∧
      ∀ p ∈ m.primeFactors, ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)
  have hsub : A ⊆ A10 ∪ (A2 ∪ A5) := by
    intro m hm
    simp only [A, Finset.mem_filter, Finset.mem_range] at hm
    rcases hm with ⟨hmx, ham⟩
    by_cases h10 : 10 ∣ m + s m
    · exact Finset.mem_union_left _ (by simp [A10, hmx, ham, h10])
    · apply Finset.mem_union_right
      by_cases h2 : 2 ∣ m + s m
      · apply Finset.mem_union_right
        have h5 : ¬ 5 ∣ m + s m := by
          intro h5
          apply h10
          have hcop : Nat.Coprime 2 5 := by norm_num
          simpa using hcop.mul_dvd_of_dvd_of_dvd h2 h5
        have hcrit := not_five_dvd_prime_pow_sum (amicable_pos ham) h5
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmx, ham, hcrit⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmx, ham, h2⟩)
  have hcard : A.card ≤ A10.card + A2.card + A5.card := by
    calc
      A.card ≤ (A10 ∪ (A2 ∪ A5)).card := Finset.card_le_card hsub
      _ ≤ A10.card + (A2 ∪ A5).card := Finset.card_union_le _ _
      _ ≤ A10.card + (A2.card + A5.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = A10.card + A2.card + A5.card := by ring
  have hodd := card_odd_amicable_le x
  dsimp [A, A10, A2, A5] at hcard
  omega

/-- Unconditional CRT density squeeze for all `x ≥ 220`. -/
theorem density_squeeze {x : ℕ} (hx : 220 ≤ x) :
    (1 : ℝ) -
      (4 * ((Nat.sqrt x : ℝ) / (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)) +
        (((Finset.range (x + 1)).filter
          (fun m => IsAmicableSmall m ∧
            ∀ p ∈ m.primeFactors,
              ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card : ℝ) /
          (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)) ≤
      (((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) /
        (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ) ∧
    (((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) /
      (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ) ≤ 1 := by
  have hpos_nat : 0 < ((Finset.range (x + 1)).filter IsAmicableSmall).card :=
    amicable_card_pos hx
  have hpos : (0 : ℝ) < (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ) :=
    Nat.cast_pos.mpr hpos_nat
  have hsqrt1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hcount_nat := card_amicable_le_div10_add_exceptional x
  have hcount_le :
      ((Finset.range (x + 1)).filter IsAmicableSmall).card ≤
        ((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card +
        4 * Nat.sqrt x +
        ((Finset.range (x + 1)).filter
          (fun m => IsAmicableSmall m ∧
            ∀ p ∈ m.primeFactors,
              ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card := by
    omega
  have hcount_real :
      ((((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)) ≤
        (((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) +
        4 * (Nat.sqrt x : ℝ) +
        (((Finset.range (x + 1)).filter
          (fun m => IsAmicableSmall m ∧
            ∀ p ∈ m.primeFactors,
              ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card : ℝ) := by
    exact_mod_cast hcount_le
  have hsub_card :
      ((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card ≤
        ((Finset.range (x + 1)).filter IsAmicableSmall).card := by
    refine Finset.card_le_card (fun m hm => ?_)
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1⟩
  have hsub_real :
      (((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) ≤
        (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ) := by
    exact_mod_cast hsub_card
  constructor
  · have hdiv := div_le_div_of_nonneg_right hcount_real hpos.le
    rw [div_self hpos.ne'] at hdiv
    have hsplit :
        ((((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) +
          4 * (Nat.sqrt x : ℝ) +
          (((Finset.range (x + 1)).filter
            (fun m => IsAmicableSmall m ∧
              ∀ p ∈ m.primeFactors,
                ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card : ℝ)) /
          (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ) =
        (((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) /
          (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ) +
        4 * ((Nat.sqrt x : ℝ) / (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)) +
        (((Finset.range (x + 1)).filter
          (fun m => IsAmicableSmall m ∧
            ∀ p ∈ m.primeFactors,
              ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card : ℝ) /
          (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ) := by
      ring
    linarith
  · exact (div_le_one hpos).mpr hsub_real

end

/-- Main reduction: super-`√x` amicable growth (`H1`) and vanishing of `5`-avoiding amicable pairs
(`H2`) jointly imply that 100% of amicable pairs have sum divisible by `10`. -/
theorem main : H1 → H2 → (
    Filter.Tendsto
    (fun x : ℕ =>
    ((((Finset.range (x + 1)).filter (fun m => IsAmicableSmall m ∧ 10 ∣ m + s m)).card : ℝ) /
    (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)))
    Filter.atTop (nhds 1)) := by
  intro h1 h2
  have hlower :
      Filter.Tendsto
        (fun x : ℕ =>
          (1 : ℝ) -
            (4 * ((Nat.sqrt x : ℝ) /
                (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)) +
              (((Finset.range (x + 1)).filter
                (fun m => IsAmicableSmall m ∧
                  ∀ p ∈ m.primeFactors,
                    ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card : ℝ) /
                (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)))
        Filter.atTop (nhds 1) := by
    have h4 : Filter.Tendsto
        (fun x : ℕ =>
          4 * ((Nat.sqrt x : ℝ) / (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h1.const_mul (4 : ℝ)
    have hsum : Filter.Tendsto
        (fun x : ℕ =>
          4 * ((Nat.sqrt x : ℝ) / (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ)) +
            (((Finset.range (x + 1)).filter
              (fun m => IsAmicableSmall m ∧
                ∀ p ∈ m.primeFactors,
                  ¬ 5 ∣ ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i)).card : ℝ) /
              (((Finset.range (x + 1)).filter IsAmicableSmall).card : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using h4.add h2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨220, fun x hx => (density_squeeze hx).1⟩
  · exact Filter.eventually_atTop.mpr ⟨220, fun x hx => (density_squeeze hx).2⟩

end OMA.R_oeis_a291422_R1
