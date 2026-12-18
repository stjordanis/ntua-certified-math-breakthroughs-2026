import Mathlib

-- Standalone mirror of Batch-15 reduction `oeis-a260965.R1` (self-contained).

/-!
# OEIS A260965: representations of k - 3 + prime(n) as x_1 ... x_k + x_1 + ... + x_k

Source: https://oeis.org/A260965
Credit: Sudharsan Rajendiran

A260965(n) is the smallest number `r ≥ 3` such that for every `k ≥ r` the number `k - 3 + prime(n)`
can be represented in the form `x_1 * ... * x_k + x_1 + ... + x_k` with `1 ≤ x_1 ≤ ... ≤ x_k`, or
`a(n) = 0` if there is no such `r`. Vladimir Shevelev (Aug 2015) conjectures that the sequence
contains only a finite number of zero terms.

Conventions: `prime n` is the `n`-th prime with `prime 1 = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`;
the offset is 1. A representation with `k` parts is a monotone `x : Fin k → ℕ` with all entries at
least 1. Since `k ≥ 3`, the natural-number expression `k - 3 + prime n` involves no truncation.
-/

namespace OMA.S_oeis_a260965

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `m` is of the form `x_1 * ... * x_k + x_1 + ... + x_k` with `1 ≤ x_1 ≤ ... ≤ x_k`. -/
def Rep (k m : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, Monotone x ∧ (∀ i, 1 ≤ x i) ∧ ∏ i, x i + ∑ i, x i = m

open Classical in
/-- A260965(n): the least `r ≥ 3` such that `k - 3 + prime n` is representable for all `k ≥ r`,
or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ r, 3 ≤ r ∧ ∀ k, r ≤ k → Rep k (k - 3 + prime n) then Nat.find h else 0

end OMA.S_oeis_a260965

/-!
# First Reduction of `oeis-a260965` (OEIS A260965: Zeros of Product-Sum Prime Representations)

OEIS A260965(n) is the smallest `r ≥ 3` such that for every `k ≥ r`, `k - 3 + prime n` can be
represented as `∏ i, x i + ∑ i, x i` for a monotone `x : Fin k → ℕ` with `∀ i, 1 ≤ x i`, or `0`
if no such `r` exists. Vladimir Shevelev (2015) conjectured that only finitely many `n ≥ 1` have
`a n = 0`.

## Unconditional Structural Core Proved Here

1. **Exact Padding-Monotonicity Theorem**: proves `Rep k m → Rep (k + 1) (m + 1)` by prepending
   `1`, yielding `3 ≤ r → Rep r (r - 3 + m) → ∀ k ≥ r, Rep k (k - 3 + m)` and the exact zero
   characterization `a n = 0 ↔ ∀ r ≥ 3, ¬ Rep r (r - 3 + prime n)`.
2. **Unconditional `2p - 3` Primality Obstruction**: proves for every `n ≥ 3` (`5 ≤ prime n`)
   that `a n = 0 → (2 * prime n - 3).Prime` (any nontrivial odd factorization
   `2p - 3 = (2b + 1)(2c + 1)` with `b, c ≥ 2` yields `Rep 3 p` via `[2, b, c]`).
3. **Unconditional Mod-5 Congruence Exclusion**: proves for `14 ≤ prime n` that
   `a n = 0 → prime n % 5 ≠ 4` (via `[2, 2, t]` giving `5t + 4`).
4. **Unconditional `4p - 11` Prime-or-`(3 mod 4)`-Semiprime Dichotomy**: proves for every `n`
   with `14 ≤ prime n` and `a n = 0` that `4 * prime n - 11` has no proper divisor congruent to
   `1 (mod 4)` (otherwise `[2, 2, b, c]` yields `Rep 4 (1 + prime n)`), forcing unconditionally
   that either `(4 * prime n - 11).Prime` or `4 * prime n - 11 = q₁ * q₂` with `q₁, q₂` primes
   congruent to `3 (mod 4)`. Moreover, when `prime n % 3 = 2`, the prime branch is excluded and
   `4 * prime n - 11 = 3 * q` with `q` prime and `q % 4 = 3`.
5. **Pure-Kernel Certifications**: certifies exact zeros `a 1 = 0`, `a 2 = 0`, `a 3 = 0`
   (`p = 2, 3, 5`) and exact non-zeros `a 8 = 3` (`p = 19`, `[2, 2, 3]`) and `a 9 = 4`
   (`p = 23`, `[2, 2, 2, 2]`).

## Reduction Hypotheses (Pairwise Independent, Strictly Disjoint Branches, Zero Implication)

- `H1`: Finiteness of the prime-triple branch (`(2 * prime n - 3).Prime` and
  `(4 * prime n - 11).Prime` among unrepresentable indices). Alone says nothing about the
  semiprime branch (which contains all zeros with `prime n % 3 = 2`).
- `H2`: Finiteness of the `(3 mod 4)`-semiprime branch (`(2 * prime n - 3).Prime` and
  `4 * prime n - 11 = q₁ * q₂` with `q₁, q₂` primes `≡ 3 (mod 4)` among unrepresentable indices).
  Alone says nothing about the prime branch.
-/

namespace OMA.R_oeis_a260965_R1

open OMA.S_oeis_a260965

/-- Prime-triple branch: only finitely many unrepresentable `n ≥ 1` have both `2 * prime n - 3`
and `4 * prime n - 11` prime. -/
def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ (2 * prime n - 3).Prime ∧ (4 * prime n - 11).Prime ∧
    ∀ r : ℕ, 3 ≤ r → ¬ Rep r (r - 3 + prime n)}.Finite

/-- `(3 mod 4)`-semiprime branch: only finitely many unrepresentable `n ≥ 1` have
`2 * prime n - 3` prime and `4 * prime n - 11 = q₁ * q₂` for primes `q₁, q₂ ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  {n : ℕ | 1 ≤ n ∧ (2 * prime n - 3).Prime ∧
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 4 = 3 ∧ q₂ % 4 = 3 ∧
      4 * prime n - 11 = q₁ * q₂) ∧
    ∀ r : ℕ, 3 ≤ r → ¬ Rep r (r - 3 + prime n)}.Finite

section

/-- Prepending `1` increments both the tuple length `k` and the product-sum `m` by `1`. -/
theorem rep_succ {k m : ℕ} (h : Rep k m) : Rep (k + 1) (m + 1) := by
  rcases h with ⟨x, hx_mono, hx_pos, hx_eq⟩
  refine ⟨Fin.cons 1 x, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simpa using hx_pos j'
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact False.elim ((Fin.succ_pos i').not_ge hij)
      · intro hij
        simpa using hx_mono (Fin.succ_le_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp
    · simpa using hx_pos i'
  · rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
    omega

/-- Exact padding-monotonicity theorem: a single representation at length `r ≥ 3` propagates to
all lengths `k ≥ r`. -/
theorem padding_monotonicity {r m : ℕ} (hr : 3 ≤ r) (h : Rep r (r - 3 + m)) :
    ∀ k : ℕ, r ≤ k → Rep k (k - 3 + m) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hstep : r + (d + 1) - 3 + m = (r + d - 3 + m) + 1 := by omega
    rw [hstep]
    exact rep_succ (ih (by omega))

/-- Exact characterization of zeros of `A260965`. -/
theorem a_eq_zero_iff (n : ℕ) :
    a n = 0 ↔ ∀ r : ℕ, 3 ≤ r → ¬ Rep r (r - 3 + prime n) := by
  classical
  unfold a
  split_ifs with h
  · constructor
    · intro h0
      have h3 : 3 ≤ Nat.find h := (Nat.find_spec h).1
      omega
    · intro hno
      have hspec := Nat.find_spec h
      exact False.elim (hno (Nat.find h) hspec.1 (hspec.2 (Nat.find h) le_rfl))
  · constructor
    · intro _ r hr hrep
      exact h ⟨r, hr, padding_monotonicity hr hrep⟩
    · intro _; rfl

/-- Explicit `k = 3` representation witness from any sorted triple `1 ≤ x₁ ≤ x₂ ≤ x₃`. -/
private lemma rep_three_of_triple {x₁ x₂ x₃ : ℕ} (h1 : 1 ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) :
    Rep 3 (x₁ * x₂ * x₃ + x₁ + x₂ + x₃) := by
  refine ⟨![x₁, x₂, x₃], ?_, ?_, ?_⟩
  · intro i j hij
    (fin_cases i <;> fin_cases j <;> simp_all); omega
  · intro i
    fin_cases i <;> simp <;> omega
  · rw [Fin.prod_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Explicit `k = 4` representation witness from any sorted quadruple `1 ≤ x₁ ≤ x₂ ≤ x₃ ≤ x₄`. -/
private lemma rep_four_of_quad {x₁ x₂ x₃ x₄ : ℕ}
    (h1 : 1 ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (h34 : x₃ ≤ x₄) :
    Rep 4 (x₁ * x₂ * x₃ * x₄ + x₁ + x₂ + x₃ + x₄) := by
  refine ⟨![x₁, x₂, x₃, x₄], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · rw [Fin.prod_univ_four, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Every `prime n` is prime. -/
theorem prime_isPrime (n : ℕ) : (prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

/-- Strict monotonicity of `prime` on `1 ≤ m < n`. -/
theorem prime_lt_prime {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : prime m < prime n := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Helper computing `Nat.nth Nat.Prime` via `Nat.count Nat.Prime`. -/
private lemma prime_eq_of_count {n p : ℕ} (hp : p.Prime)
    (hcnt : Nat.count Nat.Prime p = n - 1) : prime n = p := by
  unfold prime
  rw [← hcnt, Nat.nth_count hp]

/-- Pure-kernel certifications of the first 9 primes `prime 1..9`. -/
theorem cert_small_primes :
    prime 1 = 2 ∧ prime 2 = 3 ∧ prime 3 = 5 ∧ prime 4 = 7 ∧
    prime 5 = 11 ∧ prime 6 = 13 ∧ prime 7 = 17 ∧ prime 8 = 19 ∧ prime 9 = 23 := by
  refine ⟨prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide),
    prime_eq_of_count (by decide) (by decide)⟩

/-- Unconditional `2p - 3` primality obstruction: for every `n ≥ 3`, `a n = 0` forces
`(2 * prime n - 3).Prime`. -/
theorem zero_imp_two_mul_sub_three_prime {n : ℕ} (hn : 3 ≤ n) (h0 : a n = 0) :
    (2 * prime n - 3).Prime := by
  have hp : (prime n).Prime := prime_isPrime n
  have hp5 : 5 ≤ prime n := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [cert_small_primes.2.2.1]
    · have h5 := cert_small_primes.2.2.1
      have hgt := prime_lt_prime (by omega) hlt
      omega
  set N := 2 * prime n - 3
  have hN2 : 2 ≤ N := by omega
  by_contra hnotp
  set u := N.minFac
  set v := N / u
  have hu_prime : u.Prime := Nat.minFac_prime (by omega)
  have hu_dvd : u ∣ N := Nat.minFac_dvd N
  have huv : u * v = N := Nat.mul_div_cancel' hu_dvd
  have hu_ne_N : u ≠ N := fun heq => hnotp (heq ▸ hu_prime)
  have hu_lt_N : u < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hu_dvd) hu_ne_N
  have hu2 : 2 ≤ u := hu_prime.two_le
  have hv2 : 2 ≤ v := by
    by_contra hvlt
    have hv1 : v ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv1 with hv0 | hv1'
    · rw [hv0, mul_zero] at huv; omega
    · rw [hv1', mul_one] at huv; omega
  have hN_odd : N % 2 = 1 := by omega
  have hu_odd : u % 2 = 1 := by
    by_contra hev
    have h2u : 2 ∣ u := by omega
    have h2N : 2 ∣ N := dvd_trans h2u hu_dvd
    omega
  have hv_odd : v % 2 = 1 := by
    by_contra hev
    have h2v : 2 ∣ v := by omega
    have h2N : 2 ∣ N := dvd_trans h2v ⟨u, by rw [mul_comm]; exact huv.symm⟩
    omega
  have h3_ndvd_N : ¬ 3 ∣ N := by
    intro h3
    have h3_2p : 3 ∣ 2 * prime n := by
      have : 2 * prime n = N + 3 := by omega
      rw [this]
      exact dvd_add h3 (dvd_refl 3)
    have h3p : 3 ∣ prime n :=
      (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3_2p |>.resolve_left (by decide)
    have hp3 : prime n = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3p).symm
    omega
  have hu_ne3 : u ≠ 3 := fun h => h3_ndvd_N (h ▸ hu_dvd)
  have hv_ne3 : v ≠ 3 := fun h => h3_ndvd_N (h ▸ ⟨u, by rw [mul_comm]; exact huv.symm⟩)
  have hu5 : 5 ≤ u := by omega
  have hv5 : 5 ≤ v := by omega
  set b := u / 2
  set c := v / 2
  have hu_eq : u = 2 * b + 1 := by omega
  have hv_eq : v = 2 * c + 1 := by omega
  have hb2 : 2 ≤ b := by omega
  have hc2 : 2 ≤ c := by omega
  have hrep3 : Rep 3 (3 - 3 + prime n) := by
    have hval : 2 * b * c + 2 + b + c = 3 - 3 + prime n := by
      have hmul : (2 * b + 1) * (2 * c + 1) = 2 * prime n - 3 := by
        rw [← hu_eq, ← hv_eq, huv]
      have hsub : 2 * prime n - 3 + 3 = 2 * prime n := by omega
      have h33 : 3 - 3 + prime n = prime n := by omega
      rw [h33]
      nlinarith
    rcases le_total b c with hbc | hcb
    · simpa [hval] using rep_three_of_triple (by omega : 1 ≤ 2) hb2 hbc
    · have hval' : 2 * c * b + 2 + c + b = 3 - 3 + prime n := by linarith
      simpa [hval'] using rep_three_of_triple (by omega : 1 ≤ 2) hc2 hcb
  exact (a_eq_zero_iff n).mp h0 3 le_rfl hrep3

/-- Unconditional mod-5 congruence exclusion: for `14 ≤ prime n`, `a n = 0` implies
`prime n % 5 ≠ 4`. -/
theorem zero_imp_mod_five_ne_four {n : ℕ} (hp14 : 14 ≤ prime n) (h0 : a n = 0) :
    prime n % 5 ≠ 4 := by
  intro hmod
  set t := prime n / 5
  have ht2 : 2 ≤ t := by omega
  have hval : 2 * 2 * t + 2 + 2 + t = 3 - 3 + prime n := by omega
  have hrep3 : Rep 3 (3 - 3 + prime n) := by
    simpa [hval] using rep_three_of_triple (by omega : 1 ≤ 2) le_rfl ht2
  exact (a_eq_zero_iff n).mp h0 3 le_rfl hrep3

/-- Pure arithmetic factor-counting theorem: any `M ≥ 2` with `M % 4 = 1` and no nontrivial
divisor congruent to `1 (mod 4)` is either prime or a product of two primes congruent to
`3 (mod 4)`. -/
theorem eq_prime_or_semiprime_mod4_three {M : ℕ} (hM2 : 2 ≤ M) (hM1 : M % 4 = 1)
    (hno : ∀ u v : ℕ, u * v = M → 1 < u → 1 < v → u % 4 ≠ 1) :
    M.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 4 = 3 ∧ q₂ % 4 = 3 ∧ M = q₁ * q₂ := by
  by_cases hMp : M.Prime
  · exact Or.inl hMp
  · right
    set q₁ := M.minFac
    set r := M / q₁
    have hq₁_prime : q₁.Prime := Nat.minFac_prime (by omega)
    have hq₁_dvd : q₁ ∣ M := Nat.minFac_dvd M
    have hq₁r : q₁ * r = M := Nat.mul_div_cancel' hq₁_dvd
    have hq₁_gt1 : 1 < q₁ := hq₁_prime.one_lt
    have hq₁_ne_M : q₁ ≠ M := fun heq => hMp (heq ▸ hq₁_prime)
    have hr_gt1 : 1 < r := by
      by_contra hle
      have hr1 : r ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with hr0 | hr1'
      · rw [hr0, mul_zero] at hq₁r; omega
      · rw [hr1', mul_one] at hq₁r; exact hq₁_ne_M hq₁r
    have hM_odd : M % 2 = 1 := by omega
    have hq₁_odd : q₁ % 2 = 1 := by
      by_contra hev
      have h2q : 2 ∣ q₁ := by omega
      have h2M : 2 ∣ M := dvd_trans h2q hq₁_dvd
      omega
    have hq₁_ne1 : q₁ % 4 ≠ 1 := hno q₁ r hq₁r hq₁_gt1 hr_gt1
    have hq₁_mod3 : q₁ % 4 = 3 := by omega
    have hr_mod3 : r % 4 = 3 := by
      have hmul_mod : (q₁ * r) % 4 = (q₁ % 4 * (r % 4)) % 4 := Nat.mul_mod q₁ r 4
      rw [hq₁r, hM1, hq₁_mod3] at hmul_mod
      omega
    have hr_prime : r.Prime := by
      by_contra hr_notp
      set q₂ := r.minFac
      set s := r / q₂
      have hq₂_prime : q₂.Prime := Nat.minFac_prime (by omega)
      have hq₂_dvd : q₂ ∣ r := Nat.minFac_dvd r
      have hq₂s : q₂ * s = r := Nat.mul_div_cancel' hq₂_dvd
      have hq₂_gt1 : 1 < q₂ := hq₂_prime.one_lt
      have hq₂_ne_r : q₂ ≠ r := fun heq => hr_notp (heq ▸ hq₂_prime)
      have hs_gt1 : 1 < s := by
        by_contra hle
        have hs1 : s ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with hs0 | hs1'
        · rw [hs0, mul_zero] at hq₂s; omega
        · rw [hs1', mul_one] at hq₂s; exact hq₂_ne_r hq₂s
      have hq₂_odd : q₂ % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q₂ := by omega
        have h2r : 2 ∣ r := dvd_trans h2q hq₂_dvd
        omega
      by_cases hq₂_1 : q₂ % 4 = 1
      · have hfac : q₂ * (q₁ * s) = M := by
          calc
            q₂ * (q₁ * s) = q₁ * (q₂ * s) := by ring
            _ = q₁ * r := by rw [hq₂s]
            _ = M := hq₁r
        have hgt : 1 < q₁ * s := by nlinarith
        exact hno q₂ (q₁ * s) hfac hq₂_gt1 hgt hq₂_1
      · have hq₂_3 : q₂ % 4 = 3 := by omega
        have hfac : (q₁ * q₂) * s = M := by
          calc
            (q₁ * q₂) * s = q₁ * (q₂ * s) := by ring
            _ = q₁ * r := by rw [hq₂s]
            _ = M := hq₁r
        have hgt : 1 < q₁ * q₂ := by nlinarith
        have hmod1 : (q₁ * q₂) % 4 = 1 := by
          rw [Nat.mul_mod, hq₁_mod3, hq₂_3]
        exact hno (q₁ * q₂) s hfac hgt hs_gt1 hmod1
    exact ⟨q₁, r, hq₁_prime, hr_prime, hq₁_mod3, hr_mod3, hq₁r.symm⟩

/-- Unconditional `4p - 11` prime-or-`(3 mod 4)`-semiprime dichotomy: for every `n` with
`14 ≤ prime n` and `a n = 0`, `4 * prime n - 11` is either prime or a product of two primes
congruent to `3 (mod 4)`. -/
theorem zero_imp_four_mul_sub_eleven_dichotomy {n : ℕ} (hp14 : 14 ≤ prime n) (h0 : a n = 0) :
    (4 * prime n - 11).Prime ∨
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 4 = 3 ∧ q₂ % 4 = 3 ∧
      4 * prime n - 11 = q₁ * q₂ := by
  have hmod5 : prime n % 5 ≠ 4 := zero_imp_mod_five_ne_four hp14 h0
  set M := 4 * prime n - 11
  have hM2 : 2 ≤ M := by omega
  have hM1 : M % 4 = 1 := by omega
  refine eq_prime_or_semiprime_mod4_three hM2 hM1 ?_
  intro u v huv hu1 hv1 hu_mod1
  have hv_mod1 : v % 4 = 1 := by
    have hmul_mod : (u * v) % 4 = (u % 4 * (v % 4)) % 4 := Nat.mul_mod u v 4
    rw [huv, hM1, hu_mod1] at hmul_mod
    omega
  have h5_ndvd_M : ¬ 5 ∣ M := by
    intro h5
    omega
  have hu_ne5 : u ≠ 5 := fun h => h5_ndvd_M (h ▸ ⟨v, huv.symm⟩)
  have hv_ne5 : v ≠ 5 := fun h => h5_ndvd_M (h ▸ ⟨u, by rw [mul_comm]; exact huv.symm⟩)
  have hu9 : 9 ≤ u := by omega
  have hv9 : 9 ≤ v := by omega
  set b := u / 4
  set c := v / 4
  have hu_eq : u = 4 * b + 1 := by omega
  have hv_eq : v = 4 * c + 1 := by omega
  have hb2 : 2 ≤ b := by omega
  have hc2 : 2 ≤ c := by omega
  have hrep4 : Rep 4 (4 - 3 + prime n) := by
    have hval : 2 * 2 * b * c + 2 + 2 + b + c = 4 - 3 + prime n := by
      have hmul : (4 * b + 1) * (4 * c + 1) = 4 * prime n - 11 := by
        rw [← hu_eq, ← hv_eq, huv]
      have hsub : 4 * prime n - 11 + 11 = 4 * prime n := by omega
      have h43 : 4 - 3 + prime n = 1 + prime n := by omega
      rw [h43]
      nlinarith
    rcases le_total b c with hbc | hcb
    · simpa [hval] using rep_four_of_quad (by omega : 1 ≤ 2) le_rfl hb2 hbc
    · have hval' : 2 * 2 * c * b + 2 + 2 + c + b = 4 - 3 + prime n := by linarith
      simpa [hval'] using rep_four_of_quad (by omega : 1 ≤ 2) le_rfl hc2 hcb
  exact (a_eq_zero_iff n).mp h0 4 (by omega) hrep4

/-- Structural refinement: whenever `14 ≤ prime n`, `a n = 0`, and `prime n % 3 = 2`,
`4 * prime n - 11` is forced out of the prime branch into `3 * q` with `q` prime and
`q % 4 = 3`. -/
theorem zero_mod_three_eq_two_imp_three_mul_prime {n : ℕ} (hp14 : 14 ≤ prime n)
    (h0 : a n = 0) (hmod3 : prime n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ 4 * prime n - 11 = 3 * q := by
  have h3dvd : 3 ∣ 4 * prime n - 11 := by omega
  rcases zero_imp_four_mul_sub_eleven_dichotomy hp14 h0 with
    hprime | ⟨q₁, q₂, hq1, hq2, hm1, hm2, heq⟩
  · have h3eq : 4 * prime n - 11 = 3 :=
      ((Nat.prime_dvd_prime_iff_eq (by decide) hprime).mp h3dvd).symm
    omega
  · rw [heq] at h3dvd
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3dvd with h3q1 | h3q2
    · have h1 : q₁ = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hq1).mp h3q1).symm
      exact ⟨q₂, hq2, hm2, by rw [heq, h1]⟩
    · have h2 : q₂ = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hq2).mp h3q2).symm
      exact ⟨q₁, hq1, hm1, by rw [heq, h2, mul_comm]⟩

/-- Lower bound `r + 1 ≤ ∏ x + ∑ x` for any tuple `x : Fin r → ℕ` with entries `≥ 1`. -/
private lemma prod_add_sum_ge {r : ℕ} (x : Fin r → ℕ) (hx : ∀ i, 1 ≤ x i) :
    r + 1 ≤ ∏ i, x i + ∑ i, x i := by
  have hprod : 1 ≤ ∏ i, x i := Finset.one_le_prod' (fun i _ => hx i)
  have hsum : r ≤ ∑ i : Fin r, x i := by
    calc
      r = ∑ _i : Fin r, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin r, x i := Finset.sum_le_sum (fun i _ => hx i)
  omega

/-- Pure-kernel certifications of the exact zeros `a 1 = 0`, `a 2 = 0`, `a 3 = 0`. -/
theorem cert_zeros_123 : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq_zero_iff, cert_small_primes.1]
    rintro r hr ⟨x, _, hx_pos, hx_eq⟩
    have hge := prod_add_sum_ge x hx_pos
    omega
  · rw [a_eq_zero_iff, cert_small_primes.2.1]
    rintro r hr ⟨x, _, hx_pos, hx_eq⟩
    have hge := prod_add_sum_ge x hx_pos
    omega
  · rw [a_eq_zero_iff, cert_small_primes.2.2.1]
    rintro r hr ⟨x, _, hx_pos, hx_eq⟩
    by_cases hall : ∀ i : Fin r, x i = 1
    · have hprod : ∏ i : Fin r, x i = 1 := Finset.prod_eq_one (fun i _ => hall i)
      have hsum : ∑ i : Fin r, x i = r := by
        simp [hall]
      omega
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hge2 : 2 ≤ x i₀ := by have := hx_pos i₀; omega
      have hprod : x i₀ ≤ ∏ i : Fin r, x i := by
        have hsplit := Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i₀)
        have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, x i :=
          Finset.one_le_prod' (fun i _ => hx_pos i)
        nlinarith
      have hsum : x i₀ + (r - 1) ≤ ∑ i : Fin r, x i := by
        have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)
        have hrest : r - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, x i := by
          calc
            r - 1 = (Finset.univ.erase i₀).card := by simp
            _ = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℕ) := by simp
            _ ≤ ∑ i ∈ Finset.univ.erase i₀, x i := Finset.sum_le_sum (fun i _ => hx_pos i)
        omega
      omega

/-- Pure-kernel certifications of exact non-zeros `a 8 = 3` (`p = 19`) and `a 9 = 4` (`p = 23`). -/
theorem cert_nonzeros_8_9 : a 8 = 3 ∧ a 9 = 4 := by
  classical
  constructor
  · have hrep : Rep 3 (3 - 3 + prime 8) := by
      rw [cert_small_primes.2.2.2.2.2.2.2.1]
      simpa using rep_three_of_triple (by omega : 1 ≤ 2) le_rfl (by omega : 2 ≤ 3)
    have hex : ∃ r, 3 ≤ r ∧ ∀ k, r ≤ k → Rep k (k - 3 + prime 8) :=
      ⟨3, le_rfl, padding_monotonicity le_rfl hrep⟩
    unfold a
    rw [dif_pos hex]
    have hle : Nat.find hex ≤ 3 := Nat.find_min' hex ⟨le_rfl, padding_monotonicity le_rfl hrep⟩
    have hge : 3 ≤ Nat.find hex := (Nat.find_spec hex).1
    omega
  · have hrep4 : Rep 4 (4 - 3 + prime 9) := by
      rw [cert_small_primes.2.2.2.2.2.2.2.2]
      simpa using rep_four_of_quad (by omega : 1 ≤ 2) le_rfl le_rfl le_rfl
    have hnot3 : ¬ Rep 3 (3 - 3 + prime 9) := by
      rw [cert_small_primes.2.2.2.2.2.2.2.2]
      rintro ⟨x, hx_mono, hx_pos, hx_eq⟩
      rw [Fin.prod_univ_three, Fin.sum_univ_three] at hx_eq
      set x0 := x 0
      set x1 := x 1
      set x2 := x 2
      have h01 : x0 ≤ x1 := hx_mono (by decide)
      have h12 : x1 ≤ x2 := hx_mono (by decide)
      have h0p : 1 ≤ x0 := hx_pos 0
      have h23eq : x0 * x1 * x2 + (x0 + x1 + x2) = 23 := by simpa using hx_eq
      have hlt3 : x0 ≤ 2 := by
        by_contra hge
        have hx03 : 3 ≤ x0 := by omega
        have hx13 : 3 ≤ x1 := by omega
        have hx23 : 3 ≤ x2 := by omega
        have hmul : 27 ≤ x0 * x1 * x2 := by
          have h1 : 9 ≤ x0 * x1 := by nlinarith
          nlinarith
        omega
      rcases (by omega : x0 = 1 ∨ x0 = 2) with hx01 | hx02
      · rw [hx01] at h23eq
        have hprod : (x1 + 1) * (x2 + 1) = 23 := by nlinarith
        have h23 : Nat.Prime 23 := by decide
        have hdvd : x1 + 1 ∣ 23 := ⟨x2 + 1, hprod.symm⟩
        rcases h23.eq_one_or_self_of_dvd (x1 + 1) hdvd with h1 | h23'
        · omega
        · nlinarith
      · rw [hx02] at h23eq
        have hprod : (2 * x1 + 1) * (2 * x2 + 1) = 43 := by nlinarith
        have h43 : Nat.Prime 43 := by decide
        have hdvd : 2 * x1 + 1 ∣ 43 := ⟨2 * x2 + 1, hprod.symm⟩
        rcases h43.eq_one_or_self_of_dvd (2 * x1 + 1) hdvd with h1 | h43'
        · omega
        · nlinarith
    have hex : ∃ r, 3 ≤ r ∧ ∀ k, r ≤ k → Rep k (k - 3 + prime 9) :=
      ⟨4, by omega, padding_monotonicity (by omega) hrep4⟩
    unfold a
    rw [dif_pos hex]
    have hle : Nat.find hex ≤ 4 :=
      Nat.find_min' hex ⟨by omega, padding_monotonicity (by omega) hrep4⟩
    have hge : 3 ≤ Nat.find hex := (Nat.find_spec hex).1
    have hne3 : Nat.find hex ≠ 3 := by
      intro h3
      have hspec := (Nat.find_spec hex).2 3 (by omega)
      exact hnot3 hspec
    omega

end

/-- Main reduction: finiteness of the prime-triple branch (`H1`) and finiteness of the
`(3 mod 4)`-semiprime branch (`H2`) jointly force `{n ≥ 1 | a n = 0}` to be finite. -/
theorem main : H1 → H2 → (
    {n : ℕ | 1 ≤ n ∧ a n = 0}.Finite) := by
  intro h1 h2
  have hfin : ({n : ℕ | n ≤ 6} ∪
      ({n : ℕ | 1 ≤ n ∧ (2 * prime n - 3).Prime ∧ (4 * prime n - 11).Prime ∧
        ∀ r : ℕ, 3 ≤ r → ¬ Rep r (r - 3 + prime n)} ∪
      {n : ℕ | 1 ≤ n ∧ (2 * prime n - 3).Prime ∧
        (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 4 = 3 ∧ q₂ % 4 = 3 ∧
          4 * prime n - 11 = q₁ * q₂) ∧
        ∀ r : ℕ, 3 ≤ r → ¬ Rep r (r - 3 + prime n)})).Finite :=
    (Set.finite_le_nat 6).union (h1.union h2)
  refine hfin.subset ?_
  rintro n ⟨hn1, ha0⟩
  by_cases hn6 : n ≤ 6
  · exact Or.inl hn6
  · right
    have hn7 : 7 ≤ n := by omega
    have hp17 : 17 ≤ prime n := by
      rcases eq_or_lt_of_le hn7 with rfl | hlt
      · rw [cert_small_primes.2.2.2.2.2.2.1]
      · have h17 := cert_small_primes.2.2.2.2.2.2.1
        have hgt := prime_lt_prime (by omega) hlt
        omega
    have hp14 : 14 ≤ prime n := by omega
    have h2p3 : (2 * prime n - 3).Prime := zero_imp_two_mul_sub_three_prime (by omega) ha0
    have hnorep : ∀ r : ℕ, 3 ≤ r → ¬ Rep r (r - 3 + prime n) := (a_eq_zero_iff n).mp ha0
    rcases zero_imp_four_mul_sub_eleven_dichotomy hp14 ha0 with hprime | hsemi
    · exact Or.inl ⟨hn1, h2p3, hprime, hnorep⟩
    · exact Or.inr ⟨hn1, h2p3, hsemi, hnorep⟩

end OMA.R_oeis_a260965_R1
