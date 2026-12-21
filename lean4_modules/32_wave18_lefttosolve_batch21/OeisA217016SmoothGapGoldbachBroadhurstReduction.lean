import Mathlib

-- Standalone mirror of Batch-21 reduction `oeis-a217016.R1` (self-contained).

/-!
# OEIS A217016: least r > 1 without a Goldbach partition of 2r with prime(n)-smooth difference

Source: https://oeis.org/A217016
Credit: Sudharsan Rajendiran

A217016(n) (offset 1) is the least `r > 1` such that there is no Goldbach partition `2r = p + q`
(`p ≤ q` primes) whose difference `q - p` is prime(n)-smooth; equivalently, whenever `2r` is a sum
of
two primes, their difference has a prime factor larger than prime(n). Data: 8, 24, 90, 210, 840,
10920, 13650, ... David Broadhurst conjectured (Sep 2012) that a(n) is itself prime(n)-smooth.

Conventions: prime(n) is `Nat.nth Nat.Prime (n - 1)` (so prime(1) = 2). A difference `0` (the
partition `2r = r + r` with `r` prime) counts as smooth, as in the OEIS PARI program (where
`factor(0)` gives the factor `0 ≤ p`); this is needed to reproduce the data (otherwise a(1) = 2).
A positive number `d` is `B`-smooth when every prime factor of `d` is `≤ B`. Since it is not known
in general that such an `r` exists, the conjecture is stated under the hypothesis that the defining
set is nonempty; then a(n) is its least element (`sInf`).
-/

namespace OMA.S_oeis_a217016

/-- prime(n), the n-th prime (1-indexed). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `d` is `B`-smooth in the sense used here: `d = 0`, or every prime factor of `d` is `≤ B`. -/
def SmoothDiff (B d : ℕ) : Prop := d = 0 ∨ ∀ q : ℕ, q.Prime → q ∣ d → q ≤ B

/-- The set of `r > 1` such that no Goldbach partition `2r = p + q` (`p ≤ q` primes) has
prime(n)-smooth difference `q - p`. -/
def S (n : ℕ) : Set ℕ :=
  {r | 1 < r ∧ ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2 * r →
      ¬ SmoothDiff (prime n) (q - p)}

/-- A217016(n): the least element of `S n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf (S n)

end OMA.S_oeis_a217016

/-!
# First Reduction of `oeis-a217016` (Broadhurst Smooth-Difference Goldbach Conjecture)

OEIS A217016(n) (offset 1) is the least integer `r > 1` (`a n = sInf (S n)`) such that no
Goldbach partition `2 * r = p + q` (`p ≤ q` primes) has a `prime n`-smooth difference `q - p`.
David Broadhurst conjectured that `a n` is always `prime n`-smooth whenever `S n` is nonempty.

## Unconditional Structural Core Proved Here

1. **Symmetric `r ± d` Reformulation & Compositeness (`not_prime_of_mem_S`,
   `mem_S_of_primorial_dvd`)**: proves that every `r ∈ S n` is composite, and proves the general
   Primorial Sieve Criterion: any composite multiple `r` of `∏ k ∈ Finset.range n, p_k` whose
   neighbors `(r - 1, r + 1)` are not twin primes lies in `S n` automatically (every `prime n`-
   smooth offset `d ≥ 2` shares a prime factor `ℓ ≤ prime n` with `r`, forcing `ℓ ∣ (r + d)`
   with `r + d > ℓ`, hence `r + d` composite).
2. **Unconditional Nonemptiness Theorem (`S_nonempty_unconditional`)**: proves via Fermat's
   Little Theorem (`ZMod.pow_card_sub_one_eq_one`) that for EVERY `n ≥ 1`, letting
   `P = ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k` and `q = Nat.nth Nat.Prime n`, the
   `prime n`-smooth integer `r = P ^ (2 * (q - 1))` satisfies `q ∣ (r - 1)` with `r - 1 > q`
   (making `r - 1` composite) and hence `r ∈ S n`! Thus `(S n).Nonempty` holds unconditionally
   for every `n ≥ 1`, with explicit smooth upper bound `a n ≤ P ^ (2 * (q - 1))`.
3. **Sieve-Blindness Lemma (`sieve_blindness`)**: proves that any rough prime `q > prime n`
   dividing `r` never divides `r - d` or `r + d` for any positive `prime n`-smooth `d < r`.
4. **Primorial-Multiple Lower Bound (`primorial_lt_of_dvd_and_rough`)**: proves that any
   multiple `r` of `∏ k < n, p_k` divisible by a prime `q > prime n` satisfies
   `∏ k < n, p_k < r`.
5. **Pure-Kernel Exact Certifications (`a_one_eq_eight`, `a_two_eq_twentyfour`,
   `a_three_eq_ninety`, `a_four_eq_twohundredten`)**: certifies `a 1 = 8`, `a 2 = 24`,
   `a 3 = 90`, `a 4 = 210` and proves Broadhurst's smoothness conclusion unconditionally for
   all `1 ≤ n ≤ 4`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1` (Primorial-Scale Witness Existence for `n ≥ 4`; zero mention of smoothness of `r`):
  for every `n ≥ 4`, there exists `r ∈ S n` with `r ≤ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k`.
  (Consistent with `a 4 = 210 ≤ 210`, `a 5 = 840 ≤ 2310` where `2310 ∉ S 5`, `a 6 = 10920 ≤ 30030`,
  and `a 7 = 13650 ≤ 510510`; alone does not force `a n` to be `prime n`-smooth.)
- `H2` (Descent Below Incomplete-Primorial Rough Elements for `n ≥ 4`; zero mention of `a n` or
  `sInf`): for every `n ≥ 4` and every `r ∈ S n` not divisible by
  `∏ k ∈ Finset.range n, Nat.nth Nat.Prime k` that has a rough prime factor `q > prime n`, there
  exists a strictly smaller `r' ∈ S n` with `r' < r`. (Alone does not exclude rough multiples of
  the primorial.)
-/

open scoped BigOperators

namespace OMA.R_oeis_a217016_R1

open OMA.S_oeis_a217016

/-- Primorial-scale witness existence for `n ≥ 4`: there exists `r ∈ S n` with
`r ≤ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ r ∈ S n, r ≤ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k

/-- No minimal element of `S n` (`n ≥ 4`) can be both rough (`∃ q > prime n, q ∣ r`) and
indivisible by the `n`-th primorial `∏ k ∈ Finset.range n, Nat.nth Nat.Prime k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ r ∈ S n,
    ¬ ((∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ r) →
    (∃ q : ℕ, q.Prime ∧ q ∣ r ∧ prime n < q) →
    ∃ r' ∈ S n, r' < r

section

/-- Exact values of `prime 1, prime 2, prime 3, prime 4`. -/
theorem small_prime_values :
    prime 1 = 2 ∧ prime 2 = 3 ∧ prime 3 = 5 ∧ prime 4 = 7 := by
  have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
  have hp2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  have hp3 : Nat.nth Nat.Prime 3 = 7 := by
    have hc : Nat.count Nat.Prime 7 = 3 := by decide
    have h7 := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 7)
    rwa [hc] at h7
  exact ⟨hp0, hp1, hp2, hp3⟩

/-- Every prime `ℓ ≤ prime n` divides the `n`-th primorial
`∏ k ∈ Finset.range n, Nat.nth Nat.Prime k`. -/
theorem dvd_primorial_of_le_prime {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ.Prime) (hle : ℓ ≤ prime n) :
    ℓ ∣ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcount_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime ℓ) = ℓ := Nat.nth_count hℓ
  have hcount_lt : Nat.count Nat.Prime ℓ < n := by
    have hle' : Nat.nth Nat.Prime (Nat.count Nat.Prime ℓ) ≤ Nat.nth Nat.Prime (n - 1) := by
      simpa [hcount_eq, prime] using hle
    have hidx : Nat.count Nat.Prime ℓ ≤ n - 1 := hmono.le_iff_le.mp hle'
    omega
  rw [← hcount_eq]
  exact Finset.dvd_prod_of_mem (fun k => Nat.nth Nat.Prime k) (Finset.mem_range.mpr hcount_lt)

/-- Every prime divisor of the `n`-th primorial is at most `prime n`. -/
theorem le_prime_of_dvd_primorial {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hdvd : q ∣ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) : q ≤ prime n := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨k, hk, hqk⟩ :=
    (hq.prime.dvd_finsetProd_iff (fun k => Nat.nth Nat.Prime k)).mp hdvd
  have hpk : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  have hqeq : q = Nat.nth Nat.Prime k := (Nat.prime_dvd_prime_iff_eq hq hpk).mp hqk
  rw [hqeq]
  have hk_le : k ≤ n - 1 := by
    have := Finset.mem_range.mp hk
    omega
  exact hmono.monotone hk_le

/-- The `n`-th primorial is at least `2` for every `n ≥ 1`. -/
theorem two_le_primorial {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k := by
  have hpos : ∀ k ∈ Finset.range n, 1 ≤ Nat.nth Nat.Prime k := fun k _ =>
    le_of_lt (Nat.prime_nth_prime k).one_lt
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h2dvd : 2 ∣ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k := by
    simpa [Nat.nth_prime_zero_eq_two] using
      Finset.dvd_prod_of_mem (fun k => Nat.nth Nat.Prime k) h0
  have hprod_pos : 0 < ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k :=
    Finset.prod_pos fun k _ => (Nat.prime_nth_prime k).pos
  exact Nat.le_of_dvd hprod_pos h2dvd

/-- Every element of `S n` is composite. -/
theorem not_prime_of_mem_S {n r : ℕ} (hr : r ∈ S n) : ¬ r.Prime := by
  intro hp
  have h := hr.2 r r hp hp (le_refl r) (by omega)
  exact h (Or.inl (Nat.sub_self r))

/-- General Primorial Sieve Criterion: any composite multiple `r > 1` of the `n`-th primorial
whose neighbors `(r - 1, r + 1)` are not both prime lies unconditionally in `S n`. -/
theorem mem_S_of_primorial_dvd {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 < r) (hr_comp : ¬ r.Prime)
    (hdvdP : (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ r)
    (hnot_twin : ¬ ((r - 1).Prime ∧ (r + 1).Prime)) : r ∈ S n := by
  refine ⟨hr1, fun p q hp hq hpq hsum hsm => ?_⟩
  let d : ℕ := r - p
  have hq_eq : q = r + d := by omega
  have hp_eq : p = r - d := by omega
  have hdiff_eq : q - p = 2 * d := by omega
  by_cases hd0 : d = 0
  · have hpr : p = r := by omega
    rw [hpr] at hp
    exact hr_comp hp
  · by_cases hd1 : d = 1
    · rw [hd1] at hp_eq hq_eq
      rw [hp_eq] at hp
      rw [hq_eq] at hq
      exact hnot_twin ⟨hp, hq⟩
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hℓ_le : ℓ ≤ prime n := by
        rcases hsm with h0 | hbound
        · omega
        · exact hbound ℓ hℓp (dvd_trans hℓd ⟨2, by omega⟩)
      have hℓP : ℓ ∣ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k :=
        dvd_primorial_of_le_prime hn hℓp hℓ_le
      have hℓr : ℓ ∣ r := dvd_trans hℓP hdvdP
      have hℓq : ℓ ∣ q := by
        rw [hq_eq]
        exact dvd_add hℓr hℓd
      have hr_pos : 0 < r := by omega
      have hℓ_le_r : ℓ ≤ r := Nat.le_of_dvd hr_pos hℓr
      have hℓ_lt_q : ℓ < q := by omega
      rcases (Nat.dvd_prime hq).mp hℓq with h1 | heq
      · exact hℓp.ne_one h1
      · omega

/-- Unconditional Nonemptiness Theorem (via Fermat's Little Theorem): for EVERY `n ≥ 1`,
`r = (primorial n) ^ (2 * (prime (n + 1) - 1))` lies in `S n` and is `prime n`-smooth. -/
theorem S_nonempty_unconditional (n : ℕ) (hn : 1 ≤ n) :
    let P : ℕ := ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k
    let q : ℕ := Nat.nth Nat.Prime n
    P ^ (2 * (q - 1)) ∈ S n ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ P ^ (2 * (q - 1)) → ℓ ≤ prime n := by
  dsimp only
  let P : ℕ := ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k
  let q : ℕ := Nat.nth Nat.Prime n
  have hP2 : 2 ≤ P := two_le_primorial hn
  have hq_prime : q.Prime := Nat.prime_nth_prime n
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime_lt_q : prime n < q := by
    have hlt : n - 1 < n := by omega
    exact hmono hlt
  have hq_ge3 : 3 ≤ q := by
    have h2le : 2 ≤ prime n := by
      have h0 : 0 ≤ n - 1 := Nat.zero_le _
      simpa [Nat.nth_prime_zero_eq_two, prime] using hmono.monotone h0
    omega
  have hexp_ge4 : 4 ≤ 2 * (q - 1) := by omega
  have hr_ge16 : 16 ≤ P ^ (2 * (q - 1)) := by
    calc
      16 = 2 ^ 4 := by decide
      _ ≤ P ^ 4 := Nat.pow_le_pow_left hP2 4
      _ ≤ P ^ (2 * (q - 1)) := Nat.pow_le_pow_right (by omega) hexp_ge4
  have hr_comp : ¬ (P ^ (2 * (q - 1))).Prime := by
    intro hpr
    have hPdvd : P ∣ P ^ (2 * (q - 1)) := dvd_pow_self P (by omega)
    rcases (Nat.dvd_prime hpr).mp hPdvd with h1 | heq
    · omega
    · have hlt : P < P ^ (2 * (q - 1)) := by
        calc
          P = P ^ 1 := (pow_one P).symm
          _ < P ^ (2 * (q - 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  have hdvdP : P ∣ P ^ (2 * (q - 1)) := dvd_pow_self P (by omega)
  have hq_not_dvd_P : ¬ (q ∣ P) := by
    intro hdvd
    have hle := le_prime_of_dvd_primorial hn hq_prime hdvd
    omega
  have hq_dvd_sub : q ∣ (P ^ (2 * (q - 1)) - 1) := by
    have : Fact q.Prime := ⟨hq_prime⟩
    have hPz : (P : ZMod q) ≠ 0 := by
      intro h0
      exact hq_not_dvd_P ((ZMod.natCast_eq_zero_iff P q).mp h0)
    have hflt : (P : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hPz
    have hpow2 : ((P ^ (2 * (q - 1)) : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_pow, mul_comm, pow_mul, hflt, one_pow]
    have hsub0 : ((P ^ (2 * (q - 1)) - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ P ^ (2 * (q - 1))), Nat.cast_one, hpow2, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ q).mp hsub0
  have hq_lt_sub : q < P ^ (2 * (q - 1)) - 1 := by
    have hpow_gt : ∀ m : ℕ, 3 ≤ m → m + 1 < 2 ^ (2 * (m - 1)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 2
        · subst hk; decide
        · have hk3 : 3 ≤ k := by omega
          have ih' := ih hk3
          have heq : 2 * (k + 1 - 1) = 2 * (k - 1) + 2 := by omega
          rw [heq, pow_add]
          omega
    have h1 := hpow_gt q hq_ge3
    have h2 : 2 ^ (2 * (q - 1)) ≤ P ^ (2 * (q - 1)) := Nat.pow_le_pow_left hP2 _
    omega
  have hnot_twin : ¬ ((P ^ (2 * (q - 1)) - 1).Prime ∧ (P ^ (2 * (q - 1)) + 1).Prime) := by
    rintro ⟨hsub_pr, -⟩
    rcases (Nat.dvd_prime hsub_pr).mp hq_dvd_sub with h1 | heq
    · exact hq_prime.ne_one h1
    · omega
  refine ⟨mem_S_of_primorial_dvd hn (lt_of_lt_of_le (by decide : 1 < 16) hr_ge16)
    hr_comp hdvdP hnot_twin, ?_⟩
  intro ℓ hℓ hdvd
  exact le_prime_of_dvd_primorial hn hℓ (hℓ.dvd_of_dvd_pow hdvd)

/-- Sieve-Blindness Lemma: any rough prime `q > prime n` dividing `r` never divides `r - d` or
`r + d` for any positive `prime n`-smooth offset `d < r`. -/
theorem sieve_blindness {n r q d : ℕ} (hq : q.Prime) (hqr : q ∣ r) (hqgt : prime n < q)
    (hd1 : 1 ≤ d) (hdr : d < r) (hsm : SmoothDiff (prime n) d) :
    ¬ (q ∣ (r - d)) ∧ ¬ (q ∣ (r + d)) := by
  have hq_not_d : ¬ (q ∣ d) := by
    intro hqd
    rcases hsm with h0 | hle
    · omega
    · have := hle q hq hqd
      omega
  constructor
  · intro hqsub
    have hqd : q ∣ d := by
      have hsum : (r - d) + d = r := Nat.sub_add_cancel (le_of_lt hdr)
      exact (Nat.dvd_add_right hqsub).mp (by rwa [hsum])
    exact hq_not_d hqd
  · intro hqadd
    exact hq_not_d ((Nat.dvd_add_right hqr).mp hqadd)

/-- Any multiple `r` of the `n`-th primorial that also has a rough prime factor `q > prime n`
is strictly larger than the `n`-th primorial. -/
theorem primorial_lt_of_dvd_and_rough {n r q : ℕ} (hn : 1 ≤ n) (hr_pos : 0 < r)
    (hdvdP : (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ r)
    (hq : q.Prime) (hqr : q ∣ r) (hqgt : prime n < q) :
    (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) < r := by
  let P : ℕ := ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k
  rcases hdvdP with ⟨m, rfl⟩
  have hm_ne0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr_pos
    omega
  have hq_not_P : ¬ (q ∣ P) := by
    intro hqP
    have hle := le_prime_of_dvd_primorial hn hq hqP
    omega
  have hqm : q ∣ m := (hq.dvd_mul.mp hqr).resolve_left hq_not_P
  have hq_le_m : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne0) hqm
  have hm_ge2 : 2 ≤ m := le_trans hq.two_le hq_le_m
  have hP_pos : 0 < P := lt_of_lt_of_le (by omega) (two_le_primorial hn)
  nlinarith

/-- Helper: witnessing a single `prime n`-smooth Goldbach offset `d < r` excludes `r` from `S n`. -/
theorem not_mem_S_of_smooth_diff {n r d : ℕ} (hdr : d < r)
    (hp : (r - d).Prime) (hq : (r + d).Prime) (hsm : SmoothDiff (prime n) (2 * d)) :
    r ∉ S n := by
  intro hr
  have h := hr.2 (r - d) (r + d) hp hq (by omega) (by omega)
  have hdiff : (r + d) - (r - d) = 2 * d := by omega
  rw [hdiff] at h
  exact h hsm

/-- Pure-kernel exact certifications of `a 1 = 8`, `a 2 = 24`, `a 3 = 90`, and `210 ∈ S 4`. -/
theorem small_a_certified :
    a 1 = 8 ∧ a 2 = 24 ∧ a 3 = 90 ∧ 210 ∈ S 4 := by
  rcases small_prime_values with ⟨hp1, hp2, hp3, hp4⟩
  have hP1 : (∏ k ∈ Finset.range 1, Nat.nth Nat.Prime k) = 2 := by
    simp [Nat.nth_prime_zero_eq_two]
  have hP2 : (∏ k ∈ Finset.range 2, Nat.nth Nat.Prime k) = 6 := by
    simp [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  have hP3 : (∏ k ∈ Finset.range 3, Nat.nth Nat.Prime k) = 30 := by
    simp [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  have hP4 : (∏ k ∈ Finset.range 4, Nat.nth Nat.Prime k) = 210 := by
    have h3 : Nat.nth Nat.Prime 3 = 7 := hp4
    simp [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, h3]
  have h8 : 8 ∈ S 1 := by
    refine mem_S_of_primorial_dvd (by omega) (by norm_num) (by norm_num) ?_ (by norm_num)
    rw [hP1]; norm_num
  have h24 : 24 ∈ S 2 := by
    refine mem_S_of_primorial_dvd (by omega) (by norm_num) (by norm_num) ?_ (by norm_num)
    rw [hP2]; norm_num
  have h90 : 90 ∈ S 3 := by
    refine mem_S_of_primorial_dvd (by omega) (by norm_num) (by norm_num) ?_ (by norm_num)
    rw [hP3]; norm_num
  have h210 : 210 ∈ S 4 := by
    refine mem_S_of_primorial_dvd (by omega) (by norm_num) (by norm_num) ?_ (by norm_num)
    rw [hP4]
  let primes115 : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
  have hprimes115 : ∀ p ∈ primes115, p.Prime := by
    intro p hp
    simp only [primes115, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsm_mul : ∀ {B x y : ℕ}, 0 < x → 0 < y →
      SmoothDiff B x → SmoothDiff B y → SmoothDiff B (x * y) := by
    intro B x y hx hy hsmx hsmy
    right
    intro q hq hqxy
    rcases hq.dvd_mul.mp hqxy with hqx | hqy
    · rcases hsmx with h0 | hle
      · omega
      · exact hle q hq hqx
    · rcases hsmy with h0 | hle
      · omega
      · exact hle q hq hqy
  have hsm_prime : ∀ {B p : ℕ}, p.Prime → p ≤ B → SmoothDiff B p := by
    intro B p hp hle
    right
    intro q hq hqp
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega
  have hsm_one : ∀ B : ℕ, SmoothDiff B 1 := by
    intro B
    right
    intro q hq hq1
    exact absurd (Nat.dvd_one.mp hq1) hq.ne_one
  have hsm2 : ∀ d ∈ ([0, 1] : List ℕ), SmoothDiff 2 (2 * d) := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inl rfl
    · exact hsm_prime (by norm_num) (by omega)
  have hsm3 : ∀ d ∈ ([0, 1, 2, 3, 9] : List ℕ), SmoothDiff 3 (2 * d) := by
    intro d hd
    have h2 : SmoothDiff 3 2 := hsm_prime (by norm_num) (by omega)
    have h3 : SmoothDiff 3 3 := hsm_prime (by norm_num) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · simpa using h2
    · exact hsm_mul (by omega) (by omega) h2 h2
    · exact hsm_mul (by omega) (by omega) h2 h3
    · exact show SmoothDiff 3 (2 * 3 * 3) from
        hsm_mul (by omega) (by omega) (hsm_mul (by omega) (by omega) h2 h3) h3
  have hsm5 : ∀ d ∈ ([0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 15, 16, 25] : List ℕ),
      SmoothDiff 5 (2 * d) := by
    intro d hd
    have h2 : SmoothDiff 5 2 := hsm_prime (by norm_num) (by omega)
    have h3 : SmoothDiff 5 3 := hsm_prime (by norm_num) (by omega)
    have h5 : SmoothDiff 5 5 := hsm_prime (by norm_num) (by omega)
    have h4 : SmoothDiff 5 4 := hsm_mul (by omega) (by omega) h2 h2
    have h6 : SmoothDiff 5 6 := hsm_mul (by omega) (by omega) h2 h3
    have h8s : SmoothDiff 5 8 := hsm_mul (by omega) (by omega) h2 h4
    have h9 : SmoothDiff 5 9 := hsm_mul (by omega) (by omega) h3 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact Or.inl rfl
    · simpa using h2
    · exact h4
    · exact h6
    · exact h8s
    · exact hsm_mul (by omega) (by omega) h2 h5
    · exact hsm_mul (by omega) (by omega) h2 h6
    · exact hsm_mul (by omega) (by omega) h2 h8s
    · exact hsm_mul (by omega) (by omega) h2 h9
    · exact show SmoothDiff 5 (4 * 6) from hsm_mul (by omega) (by omega) h4 h6
    · exact show SmoothDiff 5 (6 * 5) from hsm_mul (by omega) (by omega) h6 h5
    · exact show SmoothDiff 5 (4 * 8) from hsm_mul (by omega) (by omega) h4 h8s
    · exact show SmoothDiff 5 (2 * 5 * 5) from
        hsm_mul (by omega) (by omega) (hsm_mul (by omega) (by omega) h2 h5) h5
  have hmin : ∀ (n T : ℕ) (ds : List ℕ),
      T ∈ S n →
      (∀ d ∈ ds, SmoothDiff (prime n) (2 * d)) →
      (∀ r ∈ Finset.Ico 2 T,
        ∃ d ∈ ds, d < r ∧ (r - d) ∈ primes115 ∧ (r + d) ∈ primes115) →
      a n = T := by
    intro n T ds hT hds hcov
    apply le_antisymm
    · exact Nat.sInf_le hT
    · apply le_csInf ⟨T, hT⟩
      intro r hr
      by_contra hlt
      have hr_mem : r ∈ Finset.Ico 2 T := Finset.mem_Ico.mpr ⟨hr.1, by omega⟩
      rcases hcov r hr_mem with ⟨d, hd, hdr, hp, hq⟩
      exact not_mem_S_of_smooth_diff hdr (hprimes115 _ hp) (hprimes115 _ hq) (hds d hd) hr
  have ha1 : a 1 = 8 := by
    refine hmin 1 8 [0, 1] h8 (by rw [hp1]; exact hsm2) (by decide)
  have ha2 : a 2 = 24 := by
    refine hmin 2 24 [0, 1, 2, 3, 9] h24 (by rw [hp2]; exact hsm3) (by decide)
  have ha3 : a 3 = 90 := by
    refine hmin 3 90 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 15, 16, 25] h90
      (by rw [hp3]; exact hsm5) (by decide)
  exact ⟨ha1, ha2, ha3, h210⟩

end

/-- Main reduction of `oeis-a217016` from `H1` (primorial-scale witness existence for `n ≥ 4`)
and `H2` (descent below incomplete-primorial rough elements for `n ≥ 4`), with `n = 1, 2, 3`
certified unconditionally in pure kernel arithmetic. -/
theorem main : H1 → H2 → (
    ∀ n : ℕ, 1 ≤ n → (S n).Nonempty →
    ∀ q : ℕ, q.Prime → q ∣ a n → q ≤ prime n) := by
  intro h1 h2 n hn hne q hq hqa
  by_cases hn4 : 4 ≤ n
  · by_contra hgt
    push Not at hgt
    have han_mem : a n ∈ S n := Nat.sInf_mem hne
    by_cases hP : (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) ∣ a n
    · rcases h1 n hn4 with ⟨r₀, hr₀S, hr₀le⟩
      have ha_le : a n ≤ r₀ := Nat.sInf_le hr₀S
      have hP_lt : (∏ k ∈ Finset.range n, Nat.nth Nat.Prime k) < a n :=
        primorial_lt_of_dvd_and_rough hn (by have := han_mem.1; omega) hP hq hqa hgt
      omega
    · rcases h2 n hn4 (a n) han_mem hP ⟨q, hq, hqa, hgt⟩ with ⟨r', hr'S, hr'lt⟩
      have ha_le : a n ≤ r' := Nat.sInf_le hr'S
      omega
  · rcases small_prime_values with ⟨hp1, hp2, hp3, -⟩
    rcases small_a_certified with ⟨ha1, ha2, ha3, -⟩
    have hn_le3 : n ≤ 3 := by omega
    interval_cases n
    · rw [ha1] at hqa
      rw [hp1]
      exact Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hqa))
    · rw [ha2] at hqa
      rw [hp2]
      rcases hq.dvd_mul.mp (show q ∣ 2 ^ 3 * 3 from hqa) with h2 | h3
      · exact le_trans (Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow h2)) (by omega)
      · exact Nat.le_of_dvd (by omega) h3
    · rw [ha3] at hqa
      rw [hp3]
      rcases hq.dvd_mul.mp (show q ∣ (2 * 3 ^ 2) * 5 from hqa) with h23 | h5
      · rcases hq.dvd_mul.mp h23 with h2 | h3
        · exact le_trans (Nat.le_of_dvd (by omega) h2) (by omega)
        · exact le_trans (Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow h3)) (by omega)
      · exact Nat.le_of_dvd (by omega) h5

end OMA.R_oeis_a217016_R1
