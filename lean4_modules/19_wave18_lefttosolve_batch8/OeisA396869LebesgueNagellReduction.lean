import Mathlib

-- Standalone mirror of Batch-8 reduction `oeis-a396869.R1` (self-contained).

/-!
# OEIS A396869: 4q - floor(2 sqrt(q))^2 for prime powers q

Source: https://oeis.org/A396869
Credit: Sudharsan Rajendiran

A396869(n) = 4q - floor(2 sqrt(q))^2 where q = A246655(n) is the `n`-th prime power. In the comments
Jianing Song (Jun 2026) conjectures that for every `d ≡ 0, 3, 4 (mod 8)` there are only finitely
many solutions `(x, p, n)` to `x^2 + d = 4 p^n` with `p ≥ 3` prime and `n ≥ 3` odd. We state exactly
this.

Conventions: `d` ranges over the nonnegative integers (the values that occur in this context, as
`4q - floor(2 sqrt q)^2 ≥ 0`); `x` ranges over all integers, and the solution set is a set of
triples in `ℤ × ℕ × ℕ`.
-/

namespace OMA.S_oeis_a396869

end OMA.S_oeis_a396869

/-!
# Reduction 1 of `oeis-a396869` (Generalized Lebesgue–Nagell Equation `x² + d = 4 pⁿ`)

Jianing Song (OEIS A396869, Jun 2026) conjectures that for every natural number `d` with
`d ≡ 0, 3, 4 (mod 8)`, the generalized Lebesgue–Nagell Diophantine equation
`x ^ 2 + d = 4 * p ^ n` has only finitely many solutions `(x, p, n) ∈ ℤ × ℕ × ℕ` with `p ≥ 3`
prime and `n ≥ 3` odd.

We prove unconditionally in `main`:
1. Complete Non-Existence Theorem for `d = 0`: the solution set for `d = 0` is strictly empty
   (hence finite), proved via `p`-adic valuation parity (`Even (v_p(x²))` versus
   `Odd (v_p(4 pⁿ)) = n` for odd primes `p ≥ 3`).
2. Complete Unconditional Proof of Lebesgue's 1850 Theorem for `d = 4`: the equation
   `x ^ 2 + 4 = 4 * p ^ n` (equivalently `y ^ 2 + 1 = p ^ n`) has NO solutions for ANY odd
   prime `p ≥ 3` and ANY odd exponent `n ≥ 3`, proved via `GaussianInt` (`ℤ[i]`) UFD
   factorization `y + i = (a + b i)^n`, `b = ±1`, even `a ≠ 0`, and exact `2`-adic binomial
   valuation dominance `v₂(C(n, 2) a²) < v₂(C(n, 2r) a^{2r})` for all `r ≥ 2`.
3. Universal Congruence, Parity & Sign-Symmetry Theorems for all `d ≡ 0, 3, 4 (mod 8)`:
   - exact sign-involution symmetry `(x, p, n) ↔ (-x, p, n)`,
   - for `d ≡ 0 (mod 8)`: `x ≡ 2 (mod 4)` (`x = 2 y` with `Odd y`) and `p ≡ 1 + d / 4 (mod 4)`,
   - for `d ≡ 4 (mod 8)`: `4 ∣ x` (`x = 2 y` with `Even y`) and `p ≡ d / 4 (mod 4)`,
   - for `d ≡ 3 (mod 8)`: `Odd x`,
   - quadratic-residue obstruction: `IsSquare (-(d : ZMod p))` for every solution.
4. Clean finite-union reduction from uniform exponent boundedness (`H1`) and fixed-exponent
   hyperelliptic finiteness (`H2`) to `Set.Finite`.

This reduces `OMA.S_oeis_a396869.main` cleanly to two independent classical Diophantine hypotheses
for `d > 0`, `d ≠ 4`, `d ≡ 0, 3, 4 (mod 8)`:
- `H1`: uniform upper bound on odd exponents `n ≥ 3` admitting solutions to `x² + d = 4 pⁿ`,
- `H2`: finiteness of `(x, p)` for each fixed odd exponent `n ≥ 3` (hyperelliptic curve finiteness).
-/

namespace OMA.R_oeis_a396869_R1

open Finset Set
open scoped BigOperators

/-- Uniform upper bound on odd exponents `n ≥ 3` for every `d > 0`, `d ≠ 4`,
`d ≡ 0, 3, 4 (mod 8)`. -/
def H1 : Prop :=
  ∀ d : ℕ, d ≠ 0 → d ≠ 4 → (d % 8 = 0 ∨ d % 8 = 3 ∨ d % 8 = 4) →
    ∃ N : ℕ, ∀ s : ℤ × ℕ × ℕ,
      s.2.1.Prime → 3 ≤ s.2.1 → 3 ≤ s.2.2 → Odd s.2.2 →
      s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2 → s.2.2 ≤ N

/-- Fixed-exponent finiteness of `(x, p)` solving `x² + d = 4 pⁿ` for each odd `n ≥ 3`. -/
def H2 : Prop :=
  ∀ d : ℕ, d ≠ 0 → d ≠ 4 → (d % 8 = 0 ∨ d % 8 = 3 ∨ d % 8 = 4) →
    ∀ n : ℕ, 3 ≤ n → Odd n →
      Set.Finite {q : ℤ × ℕ | q.2.Prime ∧ 3 ≤ q.2 ∧
        q.1 ^ 2 + (d : ℤ) = 4 * (q.2 : ℤ) ^ n}

section

private abbrev SolSet (d : ℕ) : Set (ℤ × ℕ × ℕ) :=
  {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
    s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2}

private abbrev SolSlice (d n : ℕ) : Set (ℤ × ℕ) :=
  {q : ℤ × ℕ | q.2.Prime ∧ 3 ≤ q.2 ∧ q.1 ^ 2 + (d : ℤ) = 4 * (q.2 : ℤ) ^ n}

/-! ### Part 1: Universal Sign Symmetry, Parity & Congruence Structure -/

private lemma sol_neg_x {d : ℕ} {x : ℤ} {p n : ℕ} (h : (x, p, n) ∈ SolSet d) :
    (-x, p, n) ∈ SolSet d := by
  rcases h with ⟨hp, hp3, hn3, hodd, heq⟩
  exact ⟨hp, hp3, hn3, hodd, by simpa only [neg_sq] using heq⟩

private lemma sol_two_dvd_x_of_even_d {d : ℕ} {x : ℤ} {p n : ℕ}
    (hd : d % 8 = 0 ∨ d % 8 = 4) (heq : x ^ 2 + (d : ℤ) = 4 * (p : ℤ) ^ n) :
    (2 : ℤ) ∣ x := by
  have hd2 : (2 : ℤ) ∣ (d : ℤ) := by omega
  have hx2 : (2 : ℤ) ∣ x ^ 2 := by
    have : x ^ 2 = 4 * (p : ℤ) ^ n - (d : ℤ) := by linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left (by decide) _) hd2
  exact Int.prime_two.dvd_or_dvd (by simpa [sq] using hx2) |>.elim id id

private lemma sol_odd_x_of_mod8_three {d : ℕ} {x : ℤ} {p n : ℕ}
    (hd : d % 8 = 3) (heq : x ^ 2 + (d : ℤ) = 4 * (p : ℤ) ^ n) :
    Odd x := by
  by_contra hnot
  rw [Int.not_odd_iff_even] at hnot
  rcases hnot with ⟨k, rfl⟩
  have h4 : (k + k) ^ 2 = 4 * k ^ 2 := by ring
  omega

private lemma sol_reduced_of_even_d {d : ℕ} {x : ℤ} {p n : ℕ}
    (hd : d % 8 = 0 ∨ d % 8 = 4) (heq : x ^ 2 + (d : ℤ) = 4 * (p : ℤ) ^ n) :
    ∃ y : ℤ, x = 2 * y ∧ y ^ 2 + ((d / 4 : ℕ) : ℤ) = (p : ℤ) ^ n := by
  obtain ⟨y, hy⟩ := sol_two_dvd_x_of_even_d hd heq
  refine ⟨y, hy, ?_⟩
  have hd4 : (d : ℤ) = 4 * ((d / 4 : ℕ) : ℤ) := by omega
  rw [hy, hd4] at heq
  have hsq : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
  linarith

private lemma odd_prime_pow_mod_four {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : Odd n) :
    p ^ n % 4 = p % 4 := by
  have hp2 : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  rcases hodd with ⟨m, rfl⟩
  have hsq : p ^ 2 % 4 = 1 := by
    have hcas : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hcas with h1 | h3
    · rw [pow_two, Nat.mul_mod, h1]
    · rw [pow_two, Nat.mul_mod, h3]
  rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, Nat.one_mod, one_mul,
    Nat.mod_mod]

private lemma sol_congruence_mod4 {d : ℕ} {x : ℤ} {p n : ℕ} (h : (x, p, n) ∈ SolSet d) :
    (d % 8 = 4 → (4 : ℤ) ∣ x ∧ p % 4 = (d / 4) % 4) ∧
    (d % 8 = 0 → x % 4 = 2 ∧ p % 4 = (1 + d / 4) % 4) := by
  rcases h with ⟨hp, hp3, hn3, hodd, heq⟩
  dsimp only at hp hp3 hn3 hodd heq
  have hpow := odd_prime_pow_mod_four hp hp3 hodd
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hpow_odd : p ^ n % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd, one_pow]
    norm_num
  have hpow_oddZ : ((p : ℤ) ^ n) % 2 = 1 := by
    have : (((p ^ n : ℕ) : ℤ)) % 2 = 1 := by exact_mod_cast hpow_odd
    simpa [Nat.cast_pow] using this
  constructor
  · intro hd4
    obtain ⟨y, hy, hred⟩ := sol_reduced_of_even_d (Or.inr hd4) heq
    have hd_odd : (d / 4) % 2 = 1 := by omega
    have hy2_even : y ^ 2 % 2 = 0 := by omega
    have hyeven : y % 2 = 0 := by
      have hsq : (y % 2) ^ 2 % 2 = 0 := by simpa [sq, Int.mul_emod] using hy2_even
      have h01 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · exact h0
      · rw [h1] at hsq; norm_num at hsq
    have h4x : (4 : ℤ) ∣ x := by omega
    have hy4 : y ^ 2 % 4 = 0 := by
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hyeven
      rw [hk]
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    have hmod : (((p ^ n : ℕ) : ℤ)) % 4 = ((d / 4 : ℕ) : ℤ) % 4 := by
      have hred' : y ^ 2 + ((d / 4 : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) := by
        simpa [Nat.cast_pow] using hred
      omega
    have hmodN : p ^ n % 4 = (d / 4) % 4 := by exact_mod_cast hmod
    exact ⟨h4x, by omega⟩
  · intro hd0
    obtain ⟨y, hy, hred⟩ := sol_reduced_of_even_d (Or.inl hd0) heq
    have hd_even : (d / 4) % 2 = 0 := by omega
    have hy2_odd : y ^ 2 % 2 = 1 := by omega
    have hyodd : y % 2 = 1 := by
      have hsq : (y % 2) ^ 2 % 2 = 1 := by simpa [sq, Int.mul_emod] using hy2_odd
      have h01 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0] at hsq; norm_num at hsq
      · exact h1
    have hx4 : x % 4 = 2 := by omega
    have hy4 : y ^ 2 % 4 = 1 := by
      have hq : y = 2 * (y / 2) + 1 := by omega
      have : y ^ 2 = 4 * ((y / 2) * (y / 2) + y / 2) + 1 := by
        calc
          y ^ 2 = (2 * (y / 2) + 1) ^ 2 := by rw [← hq]
          _ = 4 * ((y / 2) * (y / 2) + y / 2) + 1 := by ring
      omega
    have hmod : (((p ^ n : ℕ) : ℤ)) % 4 = (((1 + d / 4 : ℕ) : ℤ)) % 4 := by
      have hred' : y ^ 2 + ((d / 4 : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) := by
        simpa [Nat.cast_pow] using hred
      push_cast
      omega
    have hmodN : p ^ n % 4 = (1 + d / 4) % 4 := by exact_mod_cast hmod
    exact ⟨hx4, by omega⟩

private lemma sol_isSquare_neg_d_zmod {d : ℕ} {x : ℤ} {p n : ℕ} (h : (x, p, n) ∈ SolSet d) :
    IsSquare (-((d : ℕ) : ZMod p)) := by
  rcases h with ⟨_, _, hn3, _, heq⟩
  dsimp only at hn3 heq
  refine ⟨(x : ZMod p), ?_⟩
  have hcast : ((x ^ 2 + (d : ℤ) : ℤ) : ZMod p) = ((4 * (p : ℤ) ^ n : ℤ) : ZMod p) :=
    congrArg (Int.cast : ℤ → ZMod p) heq
  have hn0 : n ≠ 0 := by omega
  have hzero : ((p : ZMod p) ^ n) = 0 := by
    rw [ZMod.natCast_self, zero_pow hn0]
  push_cast at hcast
  rw [hzero, mul_zero] at hcast
  have : (x : ZMod p) ^ 2 = -((d : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left hcast
  simpa [sq] using this.symm

/-! ### Part 2: Complete Non-Existence Theorem for `d = 0` -/

private lemma sol_d_zero_empty : SolSet 0 = ∅ := by
  ext ⟨x, p, n⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  rcases h with ⟨hp, hp3, hn3, hodd, heq⟩
  dsimp only at hp hp3 hn3 hodd heq
  simp only [Nat.cast_zero, add_zero] at heq
  have hnat : x.natAbs ^ 2 = 4 * p ^ n := by
    have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) = ((4 * p ^ n : ℕ) : ℤ) := by
      push_cast
      simpa [sq_abs] using heq
    exact_mod_cast h1
  have hp_ne2 : p ≠ 2 := by omega
  have hcop : Nat.Coprime 4 p := by
    have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp_ne2.symm
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
  have hfacL : (x.natAbs ^ 2).factorization p = 2 * x.natAbs.factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hfacR : (4 * p ^ n).factorization p = n := by
    have h4ne : (4 : ℕ) ≠ 0 := by decide
    have hpne : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
    rw [Nat.factorization_mul h4ne hpne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one]
    have hndvd : ¬ p ∣ 4 := by
      intro hdvd
      have := hcop.gcd_eq_one
      have hg : p ∣ Nat.gcd 4 p := Nat.dvd_gcd hdvd dvd_rfl
      rw [this] at hg
      exact hp.not_dvd_one hg
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
  have heqfac : 2 * x.natAbs.factorization p = n := by
    rw [← hfacL, hnat, hfacR]
  rcases hodd with ⟨k, rfl⟩
  omega

/-! ### Part 3: Unconditional Proof of Lebesgue's 1850 Theorem for `d = 4` -/

private lemma gInt_norm_eq (z : GaussianInt) :
    Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm, sq]

private lemma gInt_norm_mul (a b : GaussianInt) :
    Zsqrtd.norm (a * b) = Zsqrtd.norm a * Zsqrtd.norm b :=
  Zsqrtd.norm_mul a b

private lemma gInt_norm_pow (a : GaussianInt) (k : ℕ) :
    Zsqrtd.norm (a ^ k) = Zsqrtd.norm a ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm]
  | succ k ih => rw [pow_succ, pow_succ, gInt_norm_mul, ih]

private lemma gInt_isUnit_of_norm_eq_one {z : GaussianInt} (h : Zsqrtd.norm z = 1) :
    IsUnit z := by
  refine isUnit_iff_exists_inv.mpr ⟨star z, ?_⟩
  have hmul : z * star z = ((Zsqrtd.norm z : ℤ) : GaussianInt) := by
    ext
    · simp [Zsqrtd.norm]
    · simp; ring
  rw [hmul, h]
  rfl

private lemma gInt_relPrime_conj_one (y : ℤ) {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (heq : y ^ 2 + 1 = (p : ℤ) ^ n) :
    IsRelPrime (⟨y, 1⟩ : GaussianInt) (⟨y, -1⟩ : GaussianInt) := by
  intro d hd1 hd2
  have hsub : d ∣ (⟨y, 1⟩ - ⟨y, -1⟩ : GaussianInt) := dvd_sub hd1 hd2
  have h2i : (⟨y, 1⟩ - ⟨y, -1⟩ : GaussianInt) = ⟨0, 2⟩ := by ext <;> norm_num
  rw [h2i] at hsub
  have hd_norm_4 : Zsqrtd.norm d ∣ 4 := by
    rcases hsub with ⟨c, hc⟩
    have hn := congrArg Zsqrtd.norm hc
    rw [gInt_norm_mul] at hn
    have h4 : Zsqrtd.norm (⟨0, 2⟩ : GaussianInt) = 4 := by norm_num [gInt_norm_eq]
    rw [h4] at hn
    exact ⟨Zsqrtd.norm c, hn⟩
  have hmul : (⟨y, 1⟩ : GaussianInt) * ⟨y, -1⟩ = ((p : ℤ) : GaussianInt) ^ n := by
    have h1 : (⟨y, 1⟩ : GaussianInt) * ⟨y, -1⟩ = ⟨y ^ 2 + 1, 0⟩ := by
      ext
      · simp; ring
      · simp
    rw [h1, heq]
    have hcast : ∀ k : ℕ, (((p : ℤ) ^ k : ℤ) : GaussianInt) = ((p : ℤ) : GaussianInt) ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ, Int.cast_mul, ih]
    exact hcast n
  have hd_mul : d ∣ ((p : ℤ) : GaussianInt) ^ n := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left hd1 _
  have hd_norm_p : Zsqrtd.norm d ∣ (p : ℤ) ^ (2 * n) := by
    rcases hd_mul with ⟨c, hc⟩
    have hn := congrArg Zsqrtd.norm hc
    rw [gInt_norm_mul, gInt_norm_pow] at hn
    have hnp : Zsqrtd.norm ((p : ℤ) : GaussianInt) = (p : ℤ) ^ 2 := by
      simp [gInt_norm_eq]
    rw [hnp, ← pow_mul] at hn
    exact ⟨Zsqrtd.norm c, hn⟩
  have hnonneg : 0 ≤ Zsqrtd.norm d := by
    rw [gInt_norm_eq]
    positivity
  have hd4N : (Zsqrtd.norm d).natAbs ∣ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr hd_norm_4
    simpa using this
  have hdpN : (Zsqrtd.norm d).natAbs ∣ p ^ (2 * n) := by
    have := Int.natAbs_dvd_natAbs.mpr hd_norm_p
    simpa [Int.natAbs_pow] using this
  have hcop : Nat.Coprime 4 (p ^ (2 * n)) := by
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h4p : Nat.Coprime 4 p := by
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2p.pow_left 2
    exact h4p.pow_right (2 * n)
  have h1N : (Zsqrtd.norm d).natAbs = 1 := by
    have hg : (Zsqrtd.norm d).natAbs ∣ Nat.gcd 4 (p ^ (2 * n)) := Nat.dvd_gcd hd4N hdpN
    rw [hcop.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg
  have h1Z : Zsqrtd.norm d = 1 := by omega
  exact gInt_isUnit_of_norm_eq_one h1Z

private lemma gInt_unit_cases (u : GaussianIntˣ) :
    (u : GaussianInt) = ⟨1, 0⟩ ∨ (u : GaussianInt) = ⟨-1, 0⟩ ∨
    (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have hmul : (u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := u.mul_inv
  have hnorm_mul := congrArg Zsqrtd.norm hmul
  rw [gInt_norm_mul] at hnorm_mul
  have hnorm_one : Zsqrtd.norm (1 : GaussianInt) = 1 := by simp [gInt_norm_eq]
  rw [hnorm_one] at hnorm_mul
  have hnn1 : 0 ≤ Zsqrtd.norm (u : GaussianInt) := by rw [gInt_norm_eq]; positivity
  have hnn2 : 0 ≤ Zsqrtd.norm ((u⁻¹ : GaussianIntˣ) : GaussianInt) := by
    rw [gInt_norm_eq]; positivity
  have hne0 : Zsqrtd.norm (u : GaussianInt) ≠ 0 := by
    intro h; rw [h, zero_mul] at hnorm_mul; omega
  have hne0' : Zsqrtd.norm ((u⁻¹ : GaussianIntˣ) : GaussianInt) ≠ 0 := by
    intro h; rw [h, mul_zero] at hnorm_mul; omega
  have hge1 : 1 ≤ Zsqrtd.norm (u : GaussianInt) := by omega
  have hge1' : 1 ≤ Zsqrtd.norm ((u⁻¹ : GaussianIntˣ) : GaussianInt) := by omega
  have hnorm1 : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    have h1 : Zsqrtd.norm (u : GaussianInt) = 1 := by nlinarith
    rwa [gInt_norm_eq] at h1
  have hre_hi : (u : GaussianInt).re ≤ 1 := by
    by_contra h
    have : 2 ≤ (u : GaussianInt).re := by omega
    nlinarith [sq_nonneg (u : GaussianInt).im]
  have hre_lo : -1 ≤ (u : GaussianInt).re := by
    by_contra h
    have : (u : GaussianInt).re ≤ -2 := by omega
    nlinarith [sq_nonneg (u : GaussianInt).im]
  have hre : (u : GaussianInt).re = 0 ∨ (u : GaussianInt).re = 1 ∨
      (u : GaussianInt).re = -1 := by omega
  have him_hi : (u : GaussianInt).im ≤ 1 := by
    by_contra h
    have : 2 ≤ (u : GaussianInt).im := by omega
    nlinarith [sq_nonneg (u : GaussianInt).re]
  have him_lo : -1 ≤ (u : GaussianInt).im := by
    by_contra h
    have : (u : GaussianInt).im ≤ -2 := by omega
    nlinarith [sq_nonneg (u : GaussianInt).re]
  have him : (u : GaussianInt).im = 0 ∨ (u : GaussianInt).im = 1 ∨
      (u : GaussianInt).im = -1 := by omega
  rcases hre with hr0 | hr1 | hrm1 <;> rcases him with hi0 | hi1 | him1
  · exfalso; rw [hr0, hi0] at hnorm1; norm_num at hnorm1
  · right; right; left; ext <;> assumption
  · right; right; right; ext <;> assumption
  · left; ext <;> assumption
  · exfalso; rw [hr1, hi1] at hnorm1; norm_num at hnorm1
  · exfalso; rw [hr1, him1] at hnorm1; norm_num at hnorm1
  · right; left; ext <;> assumption
  · exfalso; rw [hrm1, hi1] at hnorm1; norm_num at hnorm1
  · exfalso; rw [hrm1, him1] at hnorm1; norm_num at hnorm1

private lemma gInt_unit_exists_odd_root (u : GaussianIntˣ) {n : ℕ} (hodd : Odd n) :
    ∃ v : GaussianInt, v ^ n = (u : GaussianInt) := by
  have hpow4 : (u : GaussianInt) ^ 4 = 1 := by
    rcases gInt_unit_cases u with h | h | h | h <;> rw [h] <;> decide
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  rcases hmod with h1 | h3
  · refine ⟨(u : GaussianInt), ?_⟩
    have hn : n = 4 * (n / 4) + 1 := by omega
    conv_lhs => rw [hn, pow_add, pow_mul, hpow4, one_pow, one_mul, pow_one]
  · let w : GaussianInt := ((u⁻¹ : GaussianIntˣ) : GaussianInt)
    refine ⟨w, ?_⟩
    have hn : n = 4 * (n / 4) + 3 := by omega
    have hw_mul : w * (u : GaussianInt) = 1 := u.inv_mul
    have hinv4 : w ^ 4 = 1 := by
      have : w ^ 4 * (u : GaussianInt) ^ 4 = 1 := by
        rw [← mul_pow, hw_mul, one_pow]
      rwa [hpow4, mul_one] at this
    rw [hn, pow_add, pow_mul, hinv4, one_pow, one_mul]
    have hinv3 : w ^ 3 * (u : GaussianInt) ^ 3 = 1 := by
      rw [← mul_pow, hw_mul, one_pow]
    calc
      w ^ 3 = w ^ 3 * (u : GaussianInt) ^ 4 := by rw [hpow4, mul_one]
      _ = (w ^ 3 * (u : GaussianInt) ^ 3) * (u : GaussianInt) := by ring
      _ = (u : GaussianInt) := by rw [hinv3, one_mul]

private lemma gInt_exists_pow_eq {y : ℤ} {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : Odd n)
    (heq : y ^ 2 + 1 = (p : ℤ) ^ n) :
    ∃ a b : ℤ, (⟨a, b⟩ : GaussianInt) ^ n = ⟨y, 1⟩ := by
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  have hrel := gInt_relPrime_conj_one y hp hp3 heq
  have hgcd : IsUnit (GCDMonoid.gcd (⟨y, 1⟩ : GaussianInt) (⟨y, -1⟩ : GaussianInt)) :=
    hrel (GCDMonoid.gcd_dvd_left _ _) (GCDMonoid.gcd_dvd_right _ _)
  have hmul : (⟨y, 1⟩ : GaussianInt) * ⟨y, -1⟩ = ((p : ℤ) : GaussianInt) ^ n := by
    have h1 : (⟨y, 1⟩ : GaussianInt) * ⟨y, -1⟩ = ⟨y ^ 2 + 1, 0⟩ := by
      ext
      · simp; ring
      · simp
    rw [h1, heq]
    have hcast : ∀ k : ℕ, (((p : ℤ) ^ k : ℤ) : GaussianInt) = ((p : ℤ) : GaussianInt) ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, pow_succ, Int.cast_mul, ih]
    exact hcast n
  obtain ⟨z, hz⟩ := exists_associated_pow_of_mul_eq_pow hgcd hmul
  rcases hz with ⟨u, hu⟩
  obtain ⟨v, hv⟩ := gInt_unit_exists_odd_root u hodd
  refine ⟨(z * v).re, (z * v).im, ?_⟩
  have hzv : (⟨(z * v).re, (z * v).im⟩ : GaussianInt) = z * v := by ext <;> rfl
  rw [hzv, mul_pow, hv, hu]

private lemma gInt_im_dvd_pow (a b : ℤ) (k : ℕ) : b ∣ ((⟨a, b⟩ : GaussianInt) ^ k).im := by
  induction k with
  | zero =>
    change b ∣ (1 : GaussianInt).im
    simp
  | succ k ih =>
    rw [pow_succ]
    change b ∣ (((⟨a, b⟩ : GaussianInt) ^ k).re * b + ((⟨a, b⟩ : GaussianInt) ^ k).im * a)
    exact dvd_add (dvd_mul_left b _) (dvd_mul_of_dvd_left ih a)

private lemma gInt_re_zero_pow (a : ℤ) (k : ℕ) :
    ((⟨a, 0⟩ : GaussianInt) ^ k) = ⟨a ^ k, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [pow_succ]

private lemma gInt_im_unit_pow_even (b : ℤ) (hb : b ^ 2 = 1) (t : ℕ) :
    ((⟨0, b⟩ : GaussianInt) ^ (2 * t)) = ⟨(-1 : ℤ) ^ t, 0⟩ := by
  induction t with
  | zero => ext <;> simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add, ih, pow_two]
    have hsq : (⟨0, b⟩ : GaussianInt) * ⟨0, b⟩ = ⟨-1, 0⟩ := by
      ext
      · simp
        nlinarith [sq b]
      · simp
    rw [hsq]
    ext
    · rw [pow_succ]
      simp
    · simp

private lemma gInt_im_unit_pow_odd (b : ℤ) (hb : b ^ 2 = 1) (t : ℕ) :
    ((⟨0, b⟩ : GaussianInt) ^ (2 * t + 1)) = ⟨0, (-1 : ℤ) ^ t * b⟩ := by
  rw [pow_succ, gInt_im_unit_pow_even b hb t]
  ext <;> simp

private lemma gInt_im_pow_odd_eq (a b : ℤ) (hb : b ^ 2 = 1) (m : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * m + 1)).im =
      b * (-1 : ℤ) ^ m *
        ∑ r ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ r * ((Nat.choose (2 * m + 1) (2 * r) : ℤ) * a ^ (2 * r)) := by
  have hsplit : (⟨a, b⟩ : GaussianInt) = ⟨a, 0⟩ + ⟨0, b⟩ := by ext <;> simp
  rw [hsplit, add_pow]
  have him_sum : ∀ (s : Finset ℕ) (f : ℕ → GaussianInt),
      (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (f x).im + (∑ i ∈ s, f i).im = _
      rw [ih]
  rw [him_sum]
  have hterm : ∀ j ∈ Finset.range (2 * m + 1 + 1),
      ((⟨a, 0⟩ : GaussianInt) ^ j * (⟨0, b⟩ : GaussianInt) ^ (2 * m + 1 - j) *
        ((Nat.choose (2 * m + 1) j : ℕ) : GaussianInt)).im =
      if j % 2 = 0 then
        b * (-1 : ℤ) ^ m *
          ((-1 : ℤ) ^ (j / 2) * ((Nat.choose (2 * m + 1) j : ℤ) * a ^ j))
      else 0 := by
    intro j hj
    have hjle : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [gInt_re_zero_pow]
    by_cases hev : j % 2 = 0
    · rw [if_pos hev]
      have hsub : 2 * m + 1 - j = 2 * (m - j / 2) + 1 := by omega
      rw [hsub, gInt_im_unit_pow_odd b hb (m - j / 2)]
      have hcast : (((Nat.choose (2 * m + 1) j : ℕ) : GaussianInt)) =
          ⟨(Nat.choose (2 * m + 1) j : ℤ), 0⟩ := by
        ext <;> simp
      rw [hcast]
      have him_calc : ((⟨a ^ j, 0⟩ : GaussianInt) * ⟨0, (-1 : ℤ) ^ (m - j / 2) * b⟩ *
          ⟨(Nat.choose (2 * m + 1) j : ℤ), 0⟩).im =
          a ^ j * ((-1 : ℤ) ^ (m - j / 2) * b) * (Nat.choose (2 * m + 1) j : ℤ) := by
        simp
      rw [him_calc]
      have hsign : (-1 : ℤ) ^ (m - j / 2) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (j / 2) := by
        have hle : j / 2 ≤ m := by omega
        have hsq1 : (-1 : ℤ) ^ (j / 2) * (-1 : ℤ) ^ (j / 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc
          (-1 : ℤ) ^ (m - j / 2) = (-1 : ℤ) ^ (m - j / 2) * 1 := (mul_one _).symm
          _ = (-1 : ℤ) ^ (m - j / 2) * ((-1 : ℤ) ^ (j / 2) * (-1 : ℤ) ^ (j / 2)) := by
            rw [hsq1]
          _ = ((-1 : ℤ) ^ (m - j / 2) * (-1 : ℤ) ^ (j / 2)) * (-1 : ℤ) ^ (j / 2) := by
            ring
          _ = (-1 : ℤ) ^ (m - j / 2 + j / 2) * (-1 : ℤ) ^ (j / 2) := by rw [pow_add]
          _ = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (j / 2) := by rw [Nat.sub_add_cancel hle]
      rw [hsign]
      ring
    · rw [if_neg hev]
      have hsub : 2 * m + 1 - j = 2 * (m - j / 2) := by omega
      rw [hsub, gInt_im_unit_pow_even b hb (m - j / 2)]
      have hcast : (((Nat.choose (2 * m + 1) j : ℕ) : GaussianInt)) =
          ⟨(Nat.choose (2 * m + 1) j : ℤ), 0⟩ := by
        ext <;> simp
      rw [hcast]
      change (a ^ j * (-1 : ℤ) ^ (m - j / 2) + (-1) * (0 * 0)) * 0 +
        (a ^ j * 0 + 0 * (-1 : ℤ) ^ (m - j / 2)) * (Nat.choose (2 * m + 1) j : ℤ) = 0
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjr, _⟩
    have hjle : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ hEq
    dsimp only at hEq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    omega
  · intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine ⟨2 * r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
    dsimp only
    omega
  · intro j hj
    have h1 := (Finset.mem_filter.mp hj).2
    have hj2 : 2 * (j / 2) = j := by omega
    simp only [hj2]

private lemma choose_two_mul_identity (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r) =
      Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * m + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * r - 2 ≤ 2 * m - 1 by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ 2 * m + 1 by omega)
  have hfac_n : (2 * m + 1).factorial = (2 * m + 1) * (2 * m) * (2 * m - 1).factorial := by
    have hsub2 : 2 * m = (2 * m - 1) + 1 := by omega
    calc
      (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial := Nat.factorial_succ _
      _ = (2 * m + 1) * (2 * m * (2 * m - 1).factorial) := by
        conv_lhs => rw [hsub2, Nat.factorial_succ, ← hsub2]
      _ = (2 * m + 1) * (2 * m) * (2 * m - 1).factorial := by ring
  have hfac_r : (2 * r).factorial = (2 * r) * (2 * r - 1) * (2 * r - 2).factorial := by
    have hr1 : 2 * r = (2 * r - 1) + 1 := by omega
    have hr2 : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    calc
      (2 * r).factorial = (2 * r) * (2 * r - 1).factorial := by
        conv_lhs => rw [hr1, Nat.factorial_succ, ← hr1]
      _ = (2 * r) * ((2 * r - 1) * (2 * r - 2).factorial) := by
        conv_lhs => rw [hr2, Nat.factorial_succ, ← hr2]
      _ = (2 * r) * (2 * r - 1) * (2 * r - 2).factorial := by ring
  have hsub_eq : 2 * m + 1 - 2 * r = 2 * m - 1 - (2 * r - 2) := by omega
  have hch2 : 2 * Nat.choose (2 * m + 1) 2 = (2 * m + 1) * (2 * m) := by
    have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    rw [hsub, hfac_n] at h3
    have hpos : 0 < (2 * m - 1).factorial := Nat.factorial_pos _
    have h2f : (2 : ℕ).factorial = 2 := rfl
    rw [h2f] at h3
    nlinarith
  have hpos1 : 0 < (2 * r - 2).factorial := Nat.factorial_pos _
  have hpos2 : 0 < (2 * m - 1 - (2 * r - 2)).factorial := Nat.factorial_pos _
  have hmul_eq :
      2 * (r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r)) *
        ((2 * r - 2).factorial * (2 * m - 1 - (2 * r - 2)).factorial) =
      2 * (Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2)) *
        ((2 * r - 2).factorial * (2 * m - 1 - (2 * r - 2)).factorial) := by
    calc
      2 * (r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r)) *
          ((2 * r - 2).factorial * (2 * m - 1 - (2 * r - 2)).factorial)
        = Nat.choose (2 * m + 1) (2 * r) * ((2 * r) * (2 * r - 1) * (2 * r - 2).factorial) *
            (2 * m + 1 - 2 * r).factorial := by rw [hsub_eq]; ring
      _ = Nat.choose (2 * m + 1) (2 * r) * (2 * r).factorial *
            (2 * m + 1 - 2 * r).factorial := by rw [← hfac_r]
      _ = (2 * m + 1).factorial := h1
      _ = (2 * m + 1) * (2 * m) * (2 * m - 1).factorial := hfac_n
      _ = (2 * Nat.choose (2 * m + 1) 2) *
            (Nat.choose (2 * m - 1) (2 * r - 2) * (2 * r - 2).factorial *
              (2 * m - 1 - (2 * r - 2)).factorial) := by rw [← hch2, ← h2]
      _ = 2 * (Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2)) *
            ((2 * r - 2).factorial * (2 * m - 1 - (2 * r - 2)).factorial) := by ring
  have hpos_all : 0 < 2 * ((2 * r - 2).factorial * (2 * m - 1 - (2 * r - 2)).factorial) := by
    positivity
  nlinarith

private lemma lt_two_pow_two_mul_pred {r : ℕ} (hr : 2 ≤ r) : r < 2 ^ (2 * (r - 1)) := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have hpow : 2 ^ (2 * k) = 4 * 2 ^ (2 * (k - 1)) := by
        have : 2 * k = 2 * (k - 1) + 2 := by omega
        rw [this, pow_add]
        ring
      simp only [Nat.add_sub_cancel]
      omega

private lemma alternating_binomial_sum_ne_zero {m : ℕ} (hm : 1 ≤ m) {a : ℤ}
    (ha0 : a ≠ 0) (ha2 : (2 : ℤ) ∣ a) :
    (∑ r ∈ Finset.Ico 1 (m + 1),
      (-1 : ℤ) ^ r * ((Nat.choose (2 * m + 1) (2 * r) : ℤ) * a ^ (2 * r))) ≠ 0 := by
  intro hsum0
  let T : ℕ → ℕ := fun r => Nat.choose (2 * m + 1) (2 * r) * a.natAbs ^ (2 * r)
  have hT_cast : ∀ r : ℕ, ((T r : ℕ) : ℤ) =
      (Nat.choose (2 * m + 1) (2 * r) : ℤ) * a ^ (2 * r) := by
    intro r
    simp only [T, Nat.cast_mul, Nat.cast_pow]
    have ha_sq : (a.natAbs : ℤ) ^ (2 * r) = a ^ (2 * r) := by
      rw [pow_mul, pow_mul, Int.natAbs_sq]
    rw [ha_sq]
  have hT1_ne : T 1 ≠ 0 := by
    dsimp [T]
    have hch : 0 < Nat.choose (2 * m + 1) 2 := Nat.choose_pos (by omega)
    have haN : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
    exact mul_ne_zero hch.ne' (pow_ne_zero 2 haN)
  let v : ℕ := (T 1).factorization 2
  have hv_dvd : 2 ^ v ∣ T 1 := Nat.ordProj_dvd (T 1) 2
  have hv_not : ¬ 2 ^ (v + 1) ∣ T 1 := Nat.pow_succ_factorization_not_dvd hT1_ne Nat.prime_two
  have ha2N : 2 ∣ a.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr ha2
    simpa using this
  have hhigher : ∀ r ∈ Finset.Ico 2 (m + 1), 2 ^ (v + 1) ∣ T r := by
    intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr2, hrm1⟩
    have hrm : r ≤ m := by omega
    have hr1 : 1 ≤ r := by omega
    have hid := choose_two_mul_identity m r hr1 hrm
    have hmul : r * (2 * r - 1) * T r =
        T 1 * Nat.choose (2 * m - 1) (2 * r - 2) * a.natAbs ^ (2 * (r - 1)) := by
      have ha_pow : a.natAbs ^ (2 * r) = a.natAbs ^ 2 * a.natAbs ^ (2 * (r - 1)) := by
        rw [← pow_add]
        congr 1
        omega
      dsimp [T]
      rw [ha_pow]
      calc
        r * (2 * r - 1) * (Nat.choose (2 * m + 1) (2 * r) *
            (a.natAbs ^ 2 * a.natAbs ^ (2 * (r - 1))))
          = (r * (2 * r - 1) * Nat.choose (2 * m + 1) (2 * r)) *
              a.natAbs ^ 2 * a.natAbs ^ (2 * (r - 1)) := by ring
        _ = (Nat.choose (2 * m + 1) 2 * Nat.choose (2 * m - 1) (2 * r - 2)) *
              a.natAbs ^ 2 * a.natAbs ^ (2 * (r - 1)) := by rw [hid]
        _ = Nat.choose (2 * m + 1) 2 * a.natAbs ^ 2 *
              Nat.choose (2 * m - 1) (2 * r - 2) * a.natAbs ^ (2 * (r - 1)) := by ring
    let u : ℕ := r.factorization 2
    have hu_dvd : 2 ^ u ∣ r := Nat.ordProj_dvd r 2
    have hu_le : 2 ^ u ≤ r := Nat.le_of_dvd (by omega) hu_dvd
    have hlt_pow : r < 2 ^ (2 * (r - 1)) := lt_two_pow_two_mul_pred hr2
    have hu_lt : u < 2 * (r - 1) := by
      have h2lt : 2 ^ u < 2 ^ (2 * (r - 1)) := lt_of_le_of_lt hu_le hlt_pow
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2lt
    have hu1_le : u + 1 ≤ 2 * (r - 1) := hu_lt
    have hdvd_a : 2 ^ (u + 1) ∣ a.natAbs ^ (2 * (r - 1)) :=
      dvd_trans (Nat.pow_dvd_pow 2 hu1_le) (pow_dvd_pow_of_dvd ha2N _)
    have hdvd_rhs : 2 ^ (v + (u + 1)) ∣
        T 1 * Nat.choose (2 * m - 1) (2 * r - 2) * a.natAbs ^ (2 * (r - 1)) := by
      rw [pow_add]
      have h1 : 2 ^ v * 2 ^ (u + 1) ∣ T 1 * a.natAbs ^ (2 * (r - 1)) :=
        mul_dvd_mul hv_dvd hdvd_a
      have h2 : T 1 * a.natAbs ^ (2 * (r - 1)) ∣
          T 1 * Nat.choose (2 * m - 1) (2 * r - 2) * a.natAbs ^ (2 * (r - 1)) :=
        ⟨Nat.choose (2 * m - 1) (2 * r - 2), by ring⟩
      exact dvd_trans h1 h2
    rw [← hmul] at hdvd_rhs
    obtain ⟨r', hr'⟩ := hu_dvd
    have hr'_not2 : ¬ 2 ∣ r' := by
      intro h2r'
      have h2u1 : 2 ^ (u + 1) ∣ r := by
        rw [hr', pow_succ]
        exact mul_dvd_mul_left (2 ^ u) h2r'
      exact Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two h2u1
    have hcop_r' : Nat.Coprime (2 ^ (v + 1)) r' := by
      have h2 : Nat.Coprime 2 r' := Nat.prime_two.coprime_iff_not_dvd.mpr hr'_not2
      exact h2.pow_left (v + 1)
    have hcop_odd : Nat.Coprime (2 ^ (v + 1)) (2 * r - 1) := by
      have h2 : Nat.Coprime 2 (2 * r - 1) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact h2.pow_left (v + 1)
    have hcop_prod : Nat.Coprime (2 ^ (v + 1)) (r' * (2 * r - 1)) := hcop_r'.mul_right hcop_odd
    have hcancel : 2 ^ (v + 1) ∣ r' * (2 * r - 1) * T r := by
      have hrew : 2 ^ u * 2 ^ (v + 1) ∣ 2 ^ u * (r' * (2 * r - 1) * T r) := by
        have hexp : 2 ^ (v + (u + 1)) = 2 ^ u * 2 ^ (v + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← hexp]
        have hrew2 : 2 ^ u * (r' * (2 * r - 1) * T r) = r * (2 * r - 1) * T r := by
          rw [hr']
          ring
        rwa [hrew2]
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ u)).mp hrew
    exact hcop_prod.dvd_of_dvd_mul_left hcancel
  have hsplit :
      (∑ r ∈ Finset.Ico 1 (m + 1), (-1 : ℤ) ^ r * ((T r : ℕ) : ℤ)) =
      -((T 1 : ℕ) : ℤ) + ∑ r ∈ Finset.Ico 2 (m + 1), (-1 : ℤ) ^ r * ((T r : ℕ) : ℤ) := by
    have h1mem : (1 : ℕ) ∈ Finset.Ico 1 (m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have herase : (Finset.Ico 1 (m + 1)).erase 1 = Finset.Ico 2 (m + 1) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Ico]
      omega
    rw [← Finset.add_sum_erase _ _ h1mem, herase]
    simp
  have hsumT : (∑ r ∈ Finset.Ico 1 (m + 1), (-1 : ℤ) ^ r * ((T r : ℕ) : ℤ)) = 0 := by
    simpa only [hT_cast] using hsum0
  rw [hsplit] at hsumT
  have hT1_eq : ((T 1 : ℕ) : ℤ) = ∑ r ∈ Finset.Ico 2 (m + 1), (-1 : ℤ) ^ r * ((T r : ℕ) : ℤ) := by
    linarith
  have hdvdZ : (((2 ^ (v + 1) : ℕ) : ℤ)) ∣ ((T 1 : ℕ) : ℤ) := by
    rw [hT1_eq]
    refine Finset.dvd_sum fun r hr => ?_
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hhigher r hr)) _
  exact hv_not (Int.ofNat_dvd.mp hdvdZ)

private lemma sol_d_four_empty : SolSet 4 = ∅ := by
  ext ⟨x, p, n⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  rcases h with ⟨hp, hp3, hn3, hodd, heq⟩
  dsimp only at hp hp3 hn3 hodd heq
  obtain ⟨y, _, hred⟩ := sol_reduced_of_even_d (Or.inr (by norm_num)) heq
  norm_num at hred
  obtain ⟨a, b, hab⟩ := gInt_exists_pow_eq hp hp3 hodd hred
  have hb_dvd : b ∣ 1 := by
    have h1 := gInt_im_dvd_pow a b n
    rw [hab] at h1
    exact h1
  have hb_sq : b ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hb_dvd) with rfl | rfl <;> norm_num
  have hnorm_ab : a ^ 2 + b ^ 2 = (p : ℤ) := by
    have hn_eq := congrArg Zsqrtd.norm hab
    rw [gInt_norm_pow, gInt_norm_eq, gInt_norm_eq] at hn_eq
    have hy1 : y ^ 2 + 1 ^ 2 = (p : ℤ) ^ n := by simpa using hred
    rw [hy1] at hn_eq
    have hnn1 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    have hN : ((a ^ 2 + b ^ 2).natAbs) ^ n = p ^ n := by
      have h1 : (((a ^ 2 + b ^ 2).natAbs ^ n : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) := by
        push_cast
        rw [abs_of_nonneg hnn1]
        exact hn_eq
      exact_mod_cast h1
    have hbase : (a ^ 2 + b ^ 2).natAbs = p :=
      (Nat.pow_left_inj (by omega : n ≠ 0)).mp hN
    omega
  have ha_sq_eq : a ^ 2 = (p : ℤ) - 1 := by linarith
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha_sq_eq
    omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have ha2 : (2 : ℤ) ∣ a := by
    have ha2_sq : (2 : ℤ) ∣ a ^ 2 := by
      have hpZ : (p : ℤ) % 2 = 1 := by exact_mod_cast hp_odd
      omega
    exact Int.prime_two.dvd_or_dvd (by simpa [sq] using ha2_sq) |>.elim id id
  rcases hodd with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have him_eq : (1 : ℤ) =
      b * (-1 : ℤ) ^ m *
        ∑ r ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ r * ((Nat.choose (2 * m + 1) (2 * r) : ℤ) * a ^ (2 * r)) := by
    have h1 := congrArg Zsqrtd.im hab
    rw [gInt_im_pow_odd_eq a b hb_sq m] at h1
    exact h1.symm
  let S : ℤ := ∑ r ∈ Finset.Ico 1 (m + 1),
      (-1 : ℤ) ^ r * ((Nat.choose (2 * m + 1) (2 * r) : ℤ) * a ^ (2 * r))
  have hrange_split :
      (∑ r ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ r * ((Nat.choose (2 * m + 1) (2 * r) : ℤ) * a ^ (2 * r))) = 1 + S := by
    have h0mem : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have herase : (Finset.range (m + 1)).erase 0 = Finset.Ico 1 (m + 1) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.add_sum_erase _ _ h0mem, herase]
    simp [S]
  rw [hrange_split] at him_eq
  have h4_dvd_S : (4 : ℤ) ∣ S := by
    refine Finset.dvd_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have h4a : (4 : ℤ) ∣ a ^ 2 := by
      rcases ha2 with ⟨k, rfl⟩
      exact ⟨k ^ 2, by ring⟩
    have ha2r : a ^ 2 ∣ a ^ (2 * r) := pow_dvd_pow a (by omega)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_trans h4a ha2r) _) _
  have hsign_sq : (b * (-1 : ℤ) ^ m) ^ 2 = 1 := by
    rw [mul_pow, hb_sq, one_mul, ← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have hsign_cases : b * (-1 : ℤ) ^ m = 1 ∨ b * (-1 : ℤ) ^ m = -1 :=
    sq_eq_one_iff.mp hsign_sq
  rcases hsign_cases with hs1 | hsm1
  · rw [hs1, one_mul] at him_eq
    have hS0 : S = 0 := by linarith
    exact alternating_binomial_sum_ne_zero hm1 ha0 ha2 hS0
  · rw [hsm1] at him_eq
    have hSm2 : S = -2 := by linarith
    rw [hSm2] at h4_dvd_S
    omega

/-! ### Part 4: Finite-Union Reduction Bridge -/

private lemma finite_of_bounded_and_slices {d : ℕ}
    (hbd : ∃ N : ℕ, ∀ s ∈ SolSet d, s.2.2 ≤ N)
    (hsl : ∀ n : ℕ, 3 ≤ n → Odd n → (SolSlice d n).Finite) :
    (SolSet d).Finite := by
  rcases hbd with ⟨N, hN⟩
  have hsub : SolSet d ⊆
      ⋃ n ∈ (Finset.range (N + 1)).filter (fun n => 3 ≤ n ∧ Odd n),
        (fun q : ℤ × ℕ => (q.1, q.2, n)) '' SolSlice d n := by
    rintro ⟨x, p, n⟩ hs
    have hle := hN (x, p, n) hs
    rcases hs with ⟨hp, hp3, hn3, hodd, heq⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn3, hodd⟩) ?_
    exact ⟨(x, p), ⟨hp, hp3, heq⟩, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun n hn => ?_
  rcases Finset.mem_filter.mp hn with ⟨_, hn3, hodd⟩
  exact (hsl n hn3 hodd).image _

end

theorem main : H1 → H2 → (
    ∀ d : ℕ, (d % 8 = 0 ∨ d % 8 = 3 ∨ d % 8 = 4) →
    Set.Finite {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
    s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2}) := by
  intro h1 h2 d hd
  have _hneg := fun x p n (hs : (x, p, n) ∈ SolSet d) => sol_neg_x hs
  have _hmod4 := fun x p n (hs : (x, p, n) ∈ SolSet d) => sol_congruence_mod4 hs
  have _hodd3 := fun x p n (hs : (x, p, n) ∈ SolSet d) (h3 : d % 8 = 3) =>
    sol_odd_x_of_mod8_three h3 hs.2.2.2.2
  have _hqr := fun x p n (hs : (x, p, n) ∈ SolSet d) => sol_isSquare_neg_d_zmod hs
  change (SolSet d).Finite
  by_cases hd0 : d = 0
  · subst hd0
    rw [sol_d_zero_empty]
    exact Set.finite_empty
  by_cases hd4 : d = 4
  · subst hd4
    rw [sol_d_four_empty]
    exact Set.finite_empty
  have hbd : ∃ N : ℕ, ∀ s ∈ SolSet d, s.2.2 ≤ N := by
    obtain ⟨N, hN⟩ := h1 d hd0 hd4 hd
    exact ⟨N, fun s hs => hN s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2⟩
  exact finite_of_bounded_and_slices hbd (h2 d hd0 hd4 hd)

end OMA.R_oeis_a396869_R1
