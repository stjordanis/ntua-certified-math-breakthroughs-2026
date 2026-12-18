import Mathlib

-- Standalone mirror of Batch-14 reduction `oeis-a344448.R1` (self-contained).

/-!
# OEIS A344448: primes p with p^(2*3^k) + p^(3^k) + 1 prime

Source: https://oeis.org/A344448
Credit: Sudharsan Rajendiran

A344448 is the square array read by antidiagonals upwards with `T(n,k)` (for `k ≥ 0`) the `n`-th
prime `p` such that `p^(2*3^k) + p^(3^k) + 1` is prime. Martin Becker (May 2021) writes that it is
conjectured that all columns are infinite. We state this: for every `k ≥ 0` there are infinitely
many primes `p` with `p^(2*3^k) + p^(3^k) + 1` prime.
-/

namespace OMA.S_oeis_a344448

/-- The set of primes `p` such that `p^(2*3^k) + p^(3^k) + 1` is prime (column `k` of A344448). -/
def column (k : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1).Prime}

end OMA.S_oeis_a344448

/-!
# First Reduction of `oeis-a344448` (OEIS A344448: Cyclotomic Primes `p^(2*3^k) + p^(3^k) + 1`)

OEIS A344448 lists, in column `k`, all primes `p` such that `p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1`
is prime. Martin Becker (2021) conjectured that every column `k ≥ 0` is infinite.

## Unconditional Structural Core Proved Here

1. **Exact Cyclotomic Polynomial Identification & Irreducibility**: proves unconditionally that
   `Polynomial.cyclotomic (3 ^ (k + 1)) ℤ = X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1` and is irreducible
   over `ℤ` for every `k : ℕ`.
2. **Exact Mod-3 Obstruction, Non-Divisibility & Universal Local Admissibility**:
   - Proves `x ^ (3 ^ k) % 3 = x % 3` for all `x, k : ℕ`.
   - Proves the exact converse exclusion: every prime `p ≡ 1 (mod 3)` satisfies
     `3 ∣ (p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1)` and `3 < p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1`, so
     `p ∉ column k`.
   - Proves that every `p ≡ 2 (mod 3)` satisfies `(p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1) % 3 = 1`,
     hence `¬ (3 ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1)`.
   - Proves universal Bunyakovsky local admissibility for every `k : ℕ` and every prime `ℓ`.
3. **Nagell-Euler Cyclotomic Prime-Divisor Congruence Theorem**: proves unconditionally via exact
   multiplicative order `orderOf (p : (ZMod q)ˣ) = 3 ^ (k + 1)` that every prime divisor `q` of
   `p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1` satisfies `q = 3 ∨ q ≡ 1 [MOD 3 ^ (k + 1)]`.
4. **Cube-Root Roughness Dichotomy**: proves unconditionally that every `N ≥ 2` whose prime
   divisors all satisfy `N < q ^ 3` is either prime or a `P_2` semiprime `q₁ * q₂` with
   `N < q₁ ^ 3` and `N < q₂ ^ 3`; combined with items 2-3, every `p ≡ 2 (mod 3)` in the
   cyclotomic `P_2` set has `Φ_{3^(k+1)}(p)` either prime or a `P_2` semiprime `q₁ * q₂` with
   `q₁ ≡ q₂ ≡ 1 [MOD 3 ^ (k + 1)]`.
5. **Pure-Kernel Certifications**: certifies `2, 3, 5, 17 ∈ column 0`, `2, 3 ∈ column 1`
   (`73`, `757`), and `2 ∈ column 2` (`262657`).

## Reduction Hypotheses (Zero-Implication Quantitative Sieve Split)

- `H1`: Infinitude of primes `p ≡ 2 (mod 3)` whose cyclotomic value `Φ_{3^(k+1)}(p)` is
  cube-root rough among primes `q ≡ 1 [MOD 3 ^ (k + 1)]` (classical Selberg/Richert `P_2` bound).
  Alone permits 100% of rough values to be semiprimes (`column k` finite).
- `H2`: Strict upper semiprime share `θ < 1` among those cube-root-rough `P_2` cyclotomic values
  (sieve parity-barrier breaking; heuristically `θ ≈ log 2 / (1 + log 2) < 1`). Alone permits
  empty `P_2` sets (`0 ≤ θ * 0`).
-/

namespace OMA.R_oeis_a344448_R1

open OMA.S_oeis_a344448

/-- Cyclotomic `P_2` roughness infinitude: for every `k : ℕ`, infinitely many primes `p ≡ 2 (mod 3)`
have every prime divisor `q ≡ 1 [MOD 3 ^ (k + 1)]` of `p^(2*3^k) + p^(3^k) + 1` strictly exceeding
the cube root of `p^(2*3^k) + p^(3^k) + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Set.Infinite
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 3 ^ (k + 1)] →
        q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3}

/-- Strict upper semiprime share `< 1` within the cyclotomic `P_2` rough set: for every `k : ℕ`,
there exist `θ < 1` and `X` such that for all `x ≥ X`, the count of `p ≤ x` (`p` prime,
`p % 3 = 2`) for which `p^(2*3^k) + p^(3^k) + 1` is a cube-root-rough semiprime `q₁ * q₂` with
`q₁ ≡ q₂ ≡ 1 [MOD 3 ^ (k + 1)]` is at most `θ` times the full cyclotomic `P_2` rough count. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ θ : ℝ, θ < 1 ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    (Nat.card
      {p : ℕ // p ≤ x ∧ p.Prime ∧ p % 3 = 2 ∧
        ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
          q₁ ≡ 1 [MOD 3 ^ (k + 1)] ∧ q₂ ≡ 1 [MOD 3 ^ (k + 1)] ∧
          p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q₁ ^ 3 ∧
          p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q₂ ^ 3 ∧
          p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 = q₁ * q₂} : ℝ) ≤
    θ * (Nat.card
      {p : ℕ // p ≤ x ∧ p.Prime ∧ p % 3 = 2 ∧
        ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 3 ^ (k + 1)] →
          q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
          p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3} : ℝ)

section

/-! ### Part 1: Cyclotomic Polynomial Identification & Irreducibility -/

private theorem cyclotomic_three_pow_eq (k : ℕ) :
    Polynomial.cyclotomic (3 ^ (k + 1)) ℤ =
      Polynomial.X ^ (2 * 3 ^ k) + Polynomial.X ^ (3 ^ k) + 1 := by
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  have hsq : (Polynomial.X ^ (3 ^ k) : Polynomial ℤ) ^ 2 = Polynomial.X ^ (2 * 3 ^ k) := by
    rw [← pow_mul, mul_comm]
  rw [hsq]
  ring

private theorem cyclotomic_three_pow_irreducible (k : ℕ) :
    Irreducible (Polynomial.X ^ (2 * 3 ^ k) + Polynomial.X ^ (3 ^ k) + 1 : Polynomial ℤ) := by
  rw [← cyclotomic_three_pow_eq k]
  exact Polynomial.cyclotomic.irreducible (by positivity)

/-! ### Part 2: Mod-3 Obstruction, Non-Divisibility & Universal Local Admissibility -/

private lemma pow_three_pow_mod_three (x k : ℕ) : x ^ (3 ^ k) % 3 = x % 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, Nat.pow_mod, ih]
    have hlt : x % 3 < 3 := Nat.mod_lt x (by omega)
    interval_cases (x % 3) <;> norm_num

private lemma phi_mod_three_of_mod_one (p k : ℕ) (hp : p % 3 = 1) :
    (p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1) % 3 = 0 := by
  have h1 : p ^ (3 ^ k) % 3 = 1 := by rw [pow_three_pow_mod_three, hp]
  have h2 : p ^ (2 * 3 ^ k) % 3 = 1 := by
    rw [mul_comm, pow_mul, Nat.pow_mod, h1]
  omega

private theorem not_mem_column_of_mod_three_eq_one {p k : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    p ∉ column k := by
  rintro ⟨_, hprime⟩
  have hdvd : 3 ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 :=
    Nat.dvd_of_mod_eq_zero (phi_mod_three_of_mod_one p k hmod)
  have hgt : 3 < p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpow1 : 2 ≤ p ^ (3 ^ k) := by
      calc
        2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (3 ^ k) := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow k 3 (by omega))
    have hpow2 : 2 ≤ p ^ (2 * 3 ^ k) := by
      calc
        2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (2 * 3 ^ k) := Nat.pow_le_pow_right (by omega) (by
          have := Nat.one_le_pow k 3 (by omega)
          omega)
    omega
  rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h31 | h3eq
  · omega
  · omega

private lemma phi_mod_three_of_mod_two (p k : ℕ) (hp : p % 3 = 2) :
    (p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1) % 3 = 1 := by
  have h1 : p ^ (3 ^ k) % 3 = 2 := by rw [pow_three_pow_mod_three, hp]
  have h2 : p ^ (2 * 3 ^ k) % 3 = 1 := by
    rw [mul_comm, pow_mul, Nat.pow_mod, h1]
  omega

private theorem not_three_dvd_phi_of_mod_two {p k : ℕ} (hp : p % 3 = 2) :
    ¬ (3 ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1) := by
  intro hdvd
  have h0 : (p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h1 := phi_mod_three_of_mod_two p k hp
  omega

private theorem local_admissibility (k ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ x : ℕ, ¬ (ℓ ∣ x * (x ^ (2 * 3 ^ k) + x ^ (3 ^ k) + 1)) := by
  by_cases h3 : ℓ = 3
  · subst h3
    refine ⟨2, ?_⟩
    intro hdvd
    rcases Nat.prime_three.dvd_mul.mp hdvd with h2 | hphi
    · revert h2
      decide
    · exact not_three_dvd_phi_of_mod_two (by decide : 2 % 3 = 2) hphi
  · refine ⟨1, ?_⟩
    simp only [one_pow, one_mul]
    intro hdvd
    have hle : ℓ ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    have h2 := hℓ.two_le
    interval_cases ℓ
    · revert hdvd
      decide
    · exact h3 rfl

/-! ### Part 3: Nagell-Euler Cyclotomic Prime-Divisor Congruence Theorem -/

private theorem prime_dvd_phi_eq_three_or_mod {p k q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1) :
    q = 3 ∨ q ≡ 1 [MOD 3 ^ (k + 1)] := by
  by_cases hq3 : q = 3
  · exact Or.inl hq3
  · right
    have : Fact q.Prime := ⟨hq⟩
    let u : ZMod q := (p : ZMod q)
    have hphi : u ^ (2 * 3 ^ k) + u ^ (3 ^ k) + 1 = 0 := by
      have hz : ((p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
      simpa [u] using hz
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hpos1 : 2 * 3 ^ k ≠ 0 := by positivity
      have hpos2 : 3 ^ k ≠ 0 := by positivity
      simp [hu0, zero_pow hpos1, zero_pow hpos2] at hphi
    have hpow_succ : u ^ (3 ^ (k + 1)) = 1 := by
      have hfactor :
          u ^ (3 ^ (k + 1)) - 1 = (u ^ (3 ^ k) - 1) * (u ^ (2 * 3 ^ k) + u ^ (3 ^ k) + 1) := by
        have h3 : 3 ^ (k + 1) = 3 ^ k + 2 * 3 ^ k := by
          rw [pow_succ]
          ring
        have h2 : 2 * 3 ^ k = 3 ^ k + 3 ^ k := by ring
        rw [h3, pow_add]
        conv_rhs =>
          rw [h2, pow_add]
        ring
      rw [hphi, mul_zero] at hfactor
      exact sub_eq_zero.mp hfactor
    have hpow_ne : u ^ (3 ^ k) ≠ 1 := by
      intro h1
      have h2 : u ^ (2 * 3 ^ k) = 1 := by
        rw [mul_comm, pow_mul, h1, one_pow]
      have h3z : (3 : ZMod q) = 0 := by
        have : (1 : ZMod q) + 1 + 1 = 0 := by simpa [h1, h2] using hphi
        norm_num at this ⊢
        exact this
      have hdvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h3z)
      have hle : q ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
      have hq2 := hq.two_le
      interval_cases q
      · revert hdvd3
        decide
      · exact hq3 rfl
    let ux : (ZMod q)ˣ := Units.mk0 u hu_ne
    have hux_pow : ux ^ (3 ^ (k + 1)) = 1 := by
      ext
      simpa [ux] using hpow_succ
    have hux_ne : ux ^ (3 ^ k) ≠ 1 := by
      intro h1
      apply hpow_ne
      have := congrArg Units.val h1
      simpa [ux] using this
    have hord_dvd : orderOf ux ∣ 3 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hux_pow
    have hord_ndvd : ¬ (orderOf ux ∣ 3 ^ k) := by
      intro hd
      exact hux_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
    obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord_dvd
    have hj_eq : j = k + 1 := by
      by_contra hne
      have hjk : j ≤ k := by omega
      apply hord_ndvd
      rw [hj]
      exact Nat.pow_dvd_pow 3 hjk
    have hord_eq : orderOf ux = 3 ^ (k + 1) := by rw [hj, hj_eq]
    have hlag : orderOf ux ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rw [hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hlag
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨m, hm⟩ := hlag
    have hq_eq : q = 3 ^ (k + 1) * m + 1 := by omega
    rw [Nat.ModEq, hq_eq]
    simp

/-! ### Part 4: Cube-Root Roughness Dichotomy -/

private theorem cube_root_rough_dichotomy {N : ℕ} (hN : 2 ≤ N)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ N → N < q ^ 3) :
    N.Prime ∨
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ N < q₁ ^ 3 ∧ N < q₂ ^ 3 ∧ N = q₁ * q₂ := by
  by_cases hp : N.Prime
  · exact Or.inl hp
  · right
    let q₁ : ℕ := N.minFac
    have hq₁_prime : q₁.Prime := Nat.minFac_prime (by omega)
    have hq₁_dvd : q₁ ∣ N := Nat.minFac_dvd N
    obtain ⟨m, hm⟩ := hq₁_dvd
    have hq₁_lt : q₁ < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) ⟨m, hm⟩) (by
      intro heq
      rw [heq] at hq₁_prime
      exact hp hq₁_prime)
    have hm_ge2 : 2 ≤ m := by
      rcases m with _ | _ | m'
      · simp at hm
        omega
      · simp at hm
        omega
      · omega
    have hm_prime : m.Prime := by
      by_contra hmp
      let q₂ : ℕ := m.minFac
      have hq₂_prime : q₂.Prime := Nat.minFac_prime (by omega)
      have hq₂_dvd_m : q₂ ∣ m := Nat.minFac_dvd m
      have hq₂_dvd_N : q₂ ∣ N := dvd_trans hq₂_dvd_m ⟨q₁, by rw [hm, mul_comm]⟩
      have hq₁_le_q₂ : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂_prime.two_le hq₂_dvd_N
      have hq₂_sq : q₂ ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
      have hcube : q₁ ^ 3 ≤ N := by
        calc
          q₁ ^ 3 = q₁ * q₁ ^ 2 := by ring
          _ ≤ q₁ * q₂ ^ 2 := Nat.mul_le_mul_left q₁ (Nat.pow_le_pow_left hq₁_le_q₂ 2)
          _ ≤ q₁ * m := Nat.mul_le_mul_left q₁ hq₂_sq
          _ = N := hm.symm
      exact not_lt_of_ge hcube (hrough q₁ hq₁_prime ⟨m, hm⟩)
    refine ⟨q₁, m, hq₁_prime, hm_prime, hrough q₁ hq₁_prime ⟨m, hm⟩,
      hrough m hm_prime ⟨q₁, by rw [hm, mul_comm]⟩, hm⟩

/-! ### Part 5: Pure-Kernel Certifications of OEIS A344448 Terms -/

private theorem cert_column_0 :
    2 ∈ column 0 ∧ 3 ∈ column 0 ∧ 5 ∈ column 0 ∧ 17 ∈ column 0 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;> norm_num

private theorem cert_column_1 : 2 ∈ column 1 ∧ 3 ∈ column 1 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;> norm_num

private theorem cert_column_2 : 2 ∈ column 2 := by
  refine ⟨by decide, ?_⟩
  norm_num

/-! ### Part 6: Cardinality Unboundedness & Sieve Subtraction -/

private lemma infinite_natCard_unbounded {S : Set ℕ} (hS : S.Infinite) (M : ℕ) :
    ∃ x : ℕ, M ≤ Nat.card {p : ℕ // p ≤ x ∧ p ∈ S} := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := hS.exists_subset_card_eq M
  let x : ℕ := T.sup id
  refine ⟨x, ?_⟩
  let A : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p ∈ S)
  have hsub : T ⊆ A := by
    intro p hpT
    simp only [A, Finset.mem_filter, Finset.mem_range]
    have hpx : p ≤ x := Finset.le_sup (f := id) hpT
    exact ⟨by omega, hTS hpT⟩
  have hcard_eq : Nat.card {p : ℕ // p ≤ x ∧ p ∈ S} = A.card := by
    have hEq : {p : ℕ // p ≤ x ∧ p ∈ S} ≃ {p : ℕ // p ∈ A} :=
      { toFun := fun p =>
          ⟨p.1, by
            simp only [A, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, p.2.2⟩⟩
        invFun := fun p =>
          ⟨p.1, by
            have hpA := p.2
            simp only [A, Finset.mem_filter, Finset.mem_range] at hpA
            exact ⟨by omega, hpA.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_eq, ← hTcard]
  exact Finset.card_le_card hsub

private lemma natCard_le_add_of_subset_union {x : ℕ} {R C S : Set ℕ}
    (hcover : ∀ p : ℕ, p ≤ x → p ∈ R → p ∈ C ∨ p ∈ S) :
    Nat.card {p : ℕ // p ≤ x ∧ p ∈ R} ≤
      Nat.card {p : ℕ // p ≤ x ∧ p ∈ C} + Nat.card {p : ℕ // p ≤ x ∧ p ∈ S} := by
  classical
  let fR : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p ∈ R)
  let fC : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p ∈ C)
  let fS : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p ∈ S)
  have hEq : ∀ (P : Set ℕ),
      Nat.card {p : ℕ // p ≤ x ∧ p ∈ P} =
        ((Finset.range (x + 1)).filter (fun p => p ∈ P)).card := by
    intro P
    let F : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p ∈ P)
    have e : {p : ℕ // p ≤ x ∧ p ∈ P} ≃ {p : ℕ // p ∈ F} :=
      { toFun := fun p =>
          ⟨p.1, by
            simp only [F, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, p.2.2⟩⟩
        invFun := fun p =>
          ⟨p.1, by
            have hpF := p.2
            simp only [F, Finset.mem_filter, Finset.mem_range] at hpF
            exact ⟨by omega, hpF.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hEq R, hEq C, hEq S]
  have hsub : fR ⊆ fC ∪ fS := by
    intro p hpR
    simp only [fR, fC, fS, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hpR ⊢
    rcases hcover p (by omega) hpR.2 with hpC | hpS
    · exact Or.inl ⟨hpR.1, hpC⟩
    · exact Or.inr ⟨hpR.1, hpS⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le fC fS)

end

theorem main : H1 → H2 → (
    ∀ k : ℕ, (column k).Infinite) := by
  intro h1 h2 k
  obtain ⟨θ, hθ, X, hX⟩ := h2 k
  by_contra hfin
  have hF : (column k).Finite := Set.not_infinite.mp hfin
  let C : ℕ := hF.toFinset.card
  have h1mθ : 0 < 1 - θ := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((C + 1 : ℝ) / (1 - θ))
  let Rset : Set ℕ :=
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 3 ^ (k + 1)] →
        q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3}
  let Sset : Set ℕ :=
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
        q₁ ≡ 1 [MOD 3 ^ (k + 1)] ∧ q₂ ≡ 1 [MOD 3 ^ (k + 1)] ∧
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q₁ ^ 3 ∧
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q₂ ^ 3 ∧
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 = q₁ * q₂}
  obtain ⟨x₀, hx₀⟩ := infinite_natCard_unbounded (h1 k) M
  let x : ℕ := max X x₀
  have hRx_ge : M ≤ Nat.card {p : ℕ // p ≤ x ∧ p ∈ Rset} := by
    have hmono : Nat.card {p : ℕ // p ≤ x₀ ∧ p ∈ Rset} ≤ Nat.card {p : ℕ // p ≤ x ∧ p ∈ Rset} := by
      classical
      have h1_eq : Nat.card {p : ℕ // p ≤ x₀ ∧ p ∈ Rset} =
          ((Finset.range (x₀ + 1)).filter (fun p => p ∈ Rset)).card := by
        let F := (Finset.range (x₀ + 1)).filter (fun p => p ∈ Rset)
        have e : {p : ℕ // p ≤ x₀ ∧ p ∈ Rset} ≃ {p : ℕ // p ∈ F} :=
          { toFun := fun p =>
              ⟨p.1, by
                simp only [F, Finset.mem_filter, Finset.mem_range]
                exact ⟨by omega, p.2.2⟩⟩
            invFun := fun p =>
              ⟨p.1, by
                have hp := p.2
                simp only [F, Finset.mem_filter, Finset.mem_range] at hp
                exact ⟨by omega, hp.2⟩⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
      have h2_eq : Nat.card {p : ℕ // p ≤ x ∧ p ∈ Rset} =
          ((Finset.range (x + 1)).filter (fun p => p ∈ Rset)).card := by
        let F := (Finset.range (x + 1)).filter (fun p => p ∈ Rset)
        have e : {p : ℕ // p ≤ x ∧ p ∈ Rset} ≃ {p : ℕ // p ∈ F} :=
          { toFun := fun p =>
              ⟨p.1, by
                simp only [F, Finset.mem_filter, Finset.mem_range]
                exact ⟨by omega, p.2.2⟩⟩
            invFun := fun p =>
              ⟨p.1, by
                have hp := p.2
                simp only [F, Finset.mem_filter, Finset.mem_range] at hp
                exact ⟨by omega, hp.2⟩⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [h1_eq, h2_eq]
      refine Finset.card_le_card fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    exact le_trans hx₀ hmono
  have hcover : ∀ p : ℕ, p ≤ x → p ∈ Rset → p ∈ column k ∨ p ∈ Sset := by
    intro p _ hpR
    rcases hpR with ⟨hpPrime, hpMod, hrough_mod⟩
    have hN2 : 2 ≤ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 := by
      have hp2 := hpPrime.two_le
      have : 1 ≤ p ^ (3 ^ k) := Nat.one_le_pow _ _ (by omega)
      omega
    have hrough_all :
        ∀ q : ℕ, q.Prime → q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
          p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3 := by
      intro q hq hdvd
      rcases prime_dvd_phi_eq_three_or_mod hq hdvd with rfl | hqmod
      · exact False.elim (not_three_dvd_phi_of_mod_two hpMod hdvd)
      · exact hrough_mod q hq hqmod hdvd
    rcases cube_root_rough_dichotomy hN2 hrough_all with hP | ⟨q₁, q₂, hq₁, hq₂, hc₁, hc₂, heq⟩
    · exact Or.inl ⟨hpPrime, hP⟩
    · have hq₁_mod : q₁ ≡ 1 [MOD 3 ^ (k + 1)] := by
        rcases prime_dvd_phi_eq_three_or_mod hq₁ ⟨q₂, heq⟩ with rfl | hm
        · exact False.elim (not_three_dvd_phi_of_mod_two hpMod ⟨q₂, heq⟩)
        · exact hm
      have hq₂_mod : q₂ ≡ 1 [MOD 3 ^ (k + 1)] := by
        rcases prime_dvd_phi_eq_three_or_mod hq₂ ⟨q₁, by rw [heq, mul_comm]⟩ with rfl | hm
        · exact False.elim (not_three_dvd_phi_of_mod_two hpMod ⟨q₁, by rw [heq, mul_comm]⟩)
        · exact hm
      exact Or.inr ⟨hpPrime, hpMod, q₁, q₂, hq₁, hq₂, hq₁_mod, hq₂_mod, hc₁, hc₂, heq⟩
  have hsum_nat := natCard_le_add_of_subset_union hcover
  have hsum_real :
      (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Rset} : ℝ) ≤
        (Nat.card {p : ℕ // p ≤ x ∧ p ∈ column k} : ℝ) +
          (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Sset} : ℝ) := by
    exact_mod_cast hsum_nat
  have hS_le :
      (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Sset} : ℝ) ≤
        θ * (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Rset} : ℝ) := by
    simpa [Rset, Sset] using hX x (le_max_left X x₀)
  have hcol_le_C : Nat.card {p : ℕ // p ≤ x ∧ p ∈ column k} ≤ C := by
    classical
    let F := (Finset.range (x + 1)).filter (fun p => p ∈ column k)
    have hEq : Nat.card {p : ℕ // p ≤ x ∧ p ∈ column k} = F.card := by
      have e : {p : ℕ // p ≤ x ∧ p ∈ column k} ≃ {p : ℕ // p ∈ F} :=
        { toFun := fun p =>
            ⟨p.1, by
              simp only [F, Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, p.2.2⟩⟩
          invFun := fun p =>
            ⟨p.1, by
              have hp := p.2
              simp only [F, Finset.mem_filter, Finset.mem_range] at hp
              exact ⟨by omega, hp.2⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hEq]
    refine Finset.card_le_card fun p hp => ?_
    simp only [F, Finset.mem_filter] at hp
    exact hF.mem_toFinset.mpr hp.2
  have hC_real : (Nat.card {p : ℕ // p ≤ x ∧ p ∈ column k} : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast hcol_le_C
  have hR_real : (M : ℝ) ≤ (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Rset} : ℝ) := by
    exact_mod_cast hRx_ge
  have hmul : (C + 1 : ℝ) < (1 - θ) * (M : ℝ) := by
    have h := (div_lt_iff₀ h1mθ).mp hM
    linarith
  have hmul2 : (1 - θ) * (M : ℝ) ≤ (1 - θ) * (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Rset} : ℝ) :=
    mul_le_mul_of_nonneg_left hR_real (le_of_lt h1mθ)
  linarith

end OMA.R_oeis_a344448_R1
