import Mathlib

-- Standalone mirror of Batch-10 reduction `oeis-a369055.R1` (self-contained).

/-!
# OEIS A369055: representations of 4n-1 as pq + pr + qr with odd primes p <= q <= r

Source: https://oeis.org/A369055
Credit: Sudharsan Rajendiran

A369055(n) is the number of representations of `4n - 1` as `p*q + p*r + q*r` with three odd primes
`p <= q <= r`. Antti Karttunen (Jan 2024) proposed a Goldbach-3 type conjecture: all numbers of the
form `12m - 1`, with `m` large enough, have at least one such representation. We state exactly this
(the entry's further remark that the bound might be `4224080` is only suggested, so it is not
stated).
-/

namespace OMA.S_oeis_a369055

/-- `k` is a sum `p*q + p*r + q*r` with three odd primes `p <= q <= r`. -/
def IsRep (k : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ p ≤ q ∧ q ≤ r ∧
    p * q + p * r + q * r = k

end OMA.S_oeis_a369055

/-!
# Reduction of OEIS A369055: Karttunen's Bilinear Prime Form `12m - 1 = pq + pr + qr`

We reduce Antti Karttunen's conjecture (`OMA.S_oeis_a369055.main`: all sufficiently large
numbers `12m - 1` admit a representation `p*q + p*r + q*r` with odd primes `p ≤ q ≤ r`) to two
structurally separated hypotheses motivated by an exact **Mod-8 / Mod-12 Dichotomy**:

1. `H1` (**Even-`m` Mod-12 Complementary Prime-Pair Hypothesis**, `24s - 1`):
   for all sufficiently large `s` outside five unconditionally discharged linear prime families
   (`2s - 3`, `s - 4`, `s - 5`, `s - 6`, `3s - 2`), there exist primes `u, v, w ≥ 5` and `k ≥ 1`
   with `u + v = 12 * k` and `u * v + 12 * k * w = 24 * s - 1`.
2. `H2` (**Odd-`m` Monochromatic `3 (mod 4)` Shifted-Divisor Hypothesis**, `24s + 11`):
   for all sufficiently large `s` outside two unconditionally discharged linear prime families
   (`(3, 7, 12*(s/5) - 1)` when `5 ∣ s` and `(3, 11, 12*(s/7) + 7)` when `s % 7 = 5`), there
   exists a prime `p ≡ 3 (mod 4)` and a divisor pair `p ≤ a ≤ b` with
   `4 * a * b = 24 * s + 11 + p ^ 2` such that `2 * a - p` and `2 * b - p` are prime.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Permutation Symmetry & Shifted Factorization**:
  any unordered triple of odd primes with `u*v + u*w + v*w = k` yields `IsRep k`, and
  `p*q + p*r + q*r = k ↔ (p + q) * (p + r) = k + p ^ 2`.
- **Universal Obstructions**:
  `IsRep k → k % 4 = 3`, `3 * p ^ 2 ≠ 12 * m - 1`, and `9 + 6 * r ≠ 12 * m - 1`.
- **Exact Mod-8 Monochromatic Dichotomy**:
  for every odd prime triple `(p, q, r)` with `p*q + p*r + q*r = 12*m - 1`,
  `Odd m ↔ (p % 4 = q % 4 ∧ q % 4 = r % 4)`.
- **Exact Mod-12 Complementary-Sum Dichotomy**:
  * If `12 ∣ (p + q) ∨ 12 ∣ (p + r) ∨ 12 ∣ (q + r)`, then `Even m` (proving `H1`'s mechanism
    is unconditionally obstructed for EVERY odd `m`).
  * Conversely, if `Even m` and `5 ≤ p, q, r`, then
    `12 ∣ (p + q) ∨ 12 ∣ (p + r) ∨ 12 ∣ (q + r)`.
  * Every `H2` witness yields three primes all congruent to `3 (mod 4)`, which is unconditionally
    obstructed for EVERY even `m`.
- **Seven Infinite Linear Prime-Family Discharges** (five covering even `m`, two covering odd `m`)
  plus pure-kernel witness certifications for `m ∈ {6, 8, 10, 11, 13, 14, 16, 17, 18, 20, 21, 25}`.
-/

open OMA.S_oeis_a369055

namespace OMA.R_oeis_a369055_R1

/-- **Hypothesis 1 (Even-`m` Mod-12 Complementary Prime-Pair Linear Shift)**:
every sufficiently large `s` outside the five unconditionally discharged linear prime families
admits primes `u, v, w ≥ 5` and `k ≥ 1` with `u + v = 12 * k` and `u * v + 12 * k * w = 24 * s - 1`.
-/
def H1 : Prop :=
  ∃ S₀ : ℕ, ∀ s : ℕ, S₀ ≤ s →
    ¬ (2 * s - 3).Prime →
    ¬ (s - 4).Prime →
    ¬ (s - 5).Prime →
    ¬ (s - 6).Prime →
    ¬ (3 * s - 2).Prime →
    ∃ k u v w : ℕ, 1 ≤ k ∧ u.Prime ∧ v.Prime ∧ w.Prime ∧ 5 ≤ u ∧ 5 ≤ v ∧ 5 ≤ w ∧
      u + v = 12 * k ∧ u * v + 12 * k * w = 24 * s - 1

/-- **Hypothesis 2 (Odd-`m` Monochromatic `3 (mod 4)` Shifted-Divisor Factorization)**:
every sufficiently large `s` outside the two unconditionally discharged `p = 3` linear prime
families admits a prime `p ≡ 3 (mod 4)` and divisors `p ≤ a ≤ b` with
`4 * a * b = 24 * s + 11 + p ^ 2` such that `2 * a - p` and `2 * b - p` are prime. -/
def H2 : Prop :=
  ∃ S₀ : ℕ, ∀ s : ℕ, S₀ ≤ s →
    ¬ (s % 5 = 0 ∧ (12 * (s / 5) - 1).Prime) →
    ¬ (s % 7 = 5 ∧ (12 * (s / 7) + 7).Prime) →
    ∃ p a b : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ≤ a ∧ a ≤ b ∧
      (2 * a - p).Prime ∧ (2 * b - p).Prime ∧ 4 * a * b = 24 * s + 11 + p ^ 2

section

/-! ### Part 1: Permutation Symmetry, Shifted Factorization, and Basic Obstructions -/

private lemma odd_of_prime_ge_three {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : Odd p :=
  hp.odd_of_ne_two (by omega)

private lemma isRep_of_unordered {k u v w : ℕ}
    (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (huo : Odd u) (hvo : Odd v) (hwo : Odd w)
    (heq : u * v + u * w + v * w = k) : IsRep k := by
  by_cases huv : u ≤ v
  · by_cases hvw : v ≤ w
    · exact ⟨u, v, w, hu, hv, hw, huo, hvo, hwo, huv, hvw, heq⟩
    · by_cases huw : u ≤ w
      · exact ⟨u, w, v, hu, hw, hv, huo, hwo, hvo, huw, by omega, by linarith⟩
      · exact ⟨w, u, v, hw, hu, hv, hwo, huo, hvo, by omega, huv, by linarith⟩
  · by_cases huw : u ≤ w
    · exact ⟨v, u, w, hv, hu, hw, hvo, huo, hwo, by omega, huw, by linarith⟩
    · by_cases hvw : v ≤ w
      · exact ⟨v, w, u, hv, hw, hu, hvo, hwo, huo, hvw, by omega, by linarith⟩
      · exact ⟨w, v, u, hw, hv, hu, hwo, hvo, huo, by omega, by omega, by linarith⟩

private lemma shifted_factorization_iff (p q r k : ℕ) :
    p * q + p * r + q * r = k ↔ (p + q) * (p + r) = k + p ^ 2 := by
  constructor <;> intro h <;> nlinarith

private lemma isRep_mod_four {k : ℕ} (h : IsRep k) : k % 4 = 3 := by
  rcases h with ⟨p, q, r, _, _, _, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, _, _, heq⟩
  have h1 : (2 * a + 1) * (2 * b + 1) + (2 * a + 1) * (2 * c + 1) +
      (2 * b + 1) * (2 * c + 1) =
      4 * (a * b + a * c + b * c + a + b + c) + 3 := by ring
  omega

private lemma no_equal_primes {p m : ℕ} (hm : 1 ≤ m) : 3 * p ^ 2 ≠ 12 * m - 1 := by
  intro h
  omega

private lemma no_double_three (r m : ℕ) : 9 + 6 * r ≠ 12 * m - 1 := by
  intro h
  rcases m with _ | m
  · omega
  · omega

/-! ### Part 2: Exact Mod-8 Monochromatic & Mod-12 Complementary Dichotomies -/

private lemma mod8_monochromatic_dichotomy {p q r m : ℕ}
    (hp : Odd p) (hq : Odd q) (hr : Odd r) (hm : 1 ≤ m)
    (heq : p * q + p * r + q * r = 12 * m - 1) :
    Odd m ↔ (p % 4 = q % 4 ∧ q % 4 = r % 4) := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  rcases hr with ⟨c, rfl⟩
  have h1 : (2 * a + 1) * (2 * b + 1) + (2 * a + 1) * (2 * c + 1) +
      (2 * b + 1) * (2 * c + 1) =
      4 * (a * b + a * c + b * c + a + b + c) + 3 := by ring
  have h2 : 4 * (a * b + a * c + b * c + a + b + c) + 3 = 12 * m - 1 := by linarith
  have h3 : a * b + a * c + b * c + a + b + c + 1 = 3 * m := by omega
  have hpar : (a % 2 = b % 2 ∧ b % 2 = c % 2) ↔
      ((2 * a + 1) % 4 = (2 * b + 1) % 4 ∧ (2 * b + 1) % 4 = (2 * c + 1) % 4) := by
    omega
  rw [← hpar]
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hab : (a * b) % 2 = (a % 2) * (b % 2) := by
    rw [Nat.mul_mod]
    rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> simp [ha, hb]
  have hac : (a * c) % 2 = (a % 2) * (c % 2) := by
    rw [Nat.mul_mod]
    rcases ha2 with ha | ha <;> rcases hc2 with hc | hc <;> simp [ha, hc]
  have hbc : (b * c) % 2 = (b % 2) * (c % 2) := by
    rw [Nat.mul_mod]
    rcases hb2 with hb | hb <;> rcases hc2 with hc | hc <;> simp [hb, hc]
  have hmod2 : (3 * m) % 2 =
      ((a % 2) * (b % 2) + (a % 2) * (c % 2) + (b % 2) * (c % 2) +
        a % 2 + b % 2 + c % 2 + 1) % 2 := by
    rw [← h3]
    omega
  constructor
  · rintro ⟨t, rfl⟩
    rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hc2 with hc | hc <;>
      simp [ha, hb, hc] at hmod2 <;> omega
  · rintro ⟨hab', hbc'⟩
    rw [Nat.odd_iff]
    rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hc2 with hc | hc <;>
      simp [ha, hb, hc] at hmod2 <;> omega

private lemma mod12_sum_dvd_forces_even {p q r m : ℕ}
    (hp : Odd p) (hq : Odd q) (hr : Odd r) (hm : 1 ≤ m)
    (heq : p * q + p * r + q * r = 12 * m - 1)
    (hdvd : 12 ∣ p + q ∨ 12 ∣ p + r ∨ 12 ∣ q + r) : Even m := by
  have hmono := mod8_monochromatic_dichotomy hp hq hr hm heq
  rcases Nat.even_or_odd m with hev | hodd
  · exact hev
  · exfalso
    have ⟨hpq, hqr⟩ := hmono.mp hodd
    rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; rcases hr with ⟨c, rfl⟩
    rcases hdvd with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega

private lemma prime_ge_five_mod12 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

private lemma even_ge_five_has_mod12_complementary_pair {p q r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hr5 : 5 ≤ r)
    (hm : 1 ≤ m) (heven : Even m)
    (heq : p * q + p * r + q * r = 12 * m - 1) :
    12 ∣ p + q ∨ 12 ∣ p + r ∨ 12 ∣ q + r := by
  have hpo := odd_of_prime_ge_three hp (by omega)
  have hqo := odd_of_prime_ge_three hq (by omega)
  have hro := odd_of_prime_ge_three hr (by omega)
  have hnot_mono : ¬ (p % 4 = q % 4 ∧ q % 4 = r % 4) := by
    intro hmono
    have hodd := (mod8_monochromatic_dichotomy hpo hqo hro hm heq).mpr hmono
    exact (Nat.not_odd_iff_even.mpr heven) hodd
  have hmod3 : (p * q + p * r + q * r) % 3 = 2 := by omega
  have hmod3_red : ((p % 12) * (q % 12) + (p % 12) * (r % 12) + (q % 12) * (r % 12)) % 3 = 2 := by
    have h1 : (p * q) % 3 = ((p % 12) * (q % 12)) % 3 := by
      rw [Nat.mul_mod, Nat.mul_mod (p % 12), Nat.mod_mod_of_dvd p (by decide : 3 ∣ 12),
        Nat.mod_mod_of_dvd q (by decide : 3 ∣ 12)]
    have h2 : (p * r) % 3 = ((p % 12) * (r % 12)) % 3 := by
      rw [Nat.mul_mod, Nat.mul_mod (p % 12), Nat.mod_mod_of_dvd p (by decide : 3 ∣ 12),
        Nat.mod_mod_of_dvd r (by decide : 3 ∣ 12)]
    have h3 : (q * r) % 3 = ((q % 12) * (r % 12)) % 3 := by
      rw [Nat.mul_mod, Nat.mul_mod (q % 12), Nat.mod_mod_of_dvd q (by decide : 3 ∣ 12),
        Nat.mod_mod_of_dvd r (by decide : 3 ∣ 12)]
    omega
  rcases prime_ge_five_mod12 hp hp5 with hp12 | hp12 | hp12 | hp12 <;>
    rcases prime_ge_five_mod12 hq hq5 with hq12 | hq12 | hq12 | hq12 <;>
    rcases prime_ge_five_mod12 hr hr5 with hr12 | hr12 | hr12 | hr12 <;>
    simp [hp12, hq12, hr12] at hmod3_red <;>
    first
    | exact Or.inl (by omega)
    | exact Or.inr (Or.inl (by omega))
    | exact Or.inr (Or.inr (by omega))

/-! ### Part 3: Seven Infinite Unconditional Linear Prime-Family Discharges -/

private lemma even_family_5_7 {s : ℕ} (hs : 5 ≤ s) (hr : (2 * s - 3).Prime) :
    IsRep (12 * (2 * s) - 1) := by
  have hro : Odd (2 * s - 3) := odd_of_prime_ge_three hr (by omega)
  exact isRep_of_unordered (by decide : Nat.Prime 5) (by decide : Nat.Prime 7) hr
    ⟨2, rfl⟩ ⟨3, rfl⟩ hro (by omega)

private lemma even_family_5_19 {s : ℕ} (hs : 7 ≤ s) (hr : (s - 4).Prime) :
    IsRep (12 * (2 * s) - 1) := by
  have hro : Odd (s - 4) := odd_of_prime_ge_three hr (by omega)
  exact isRep_of_unordered (by decide : Nat.Prime 5) (by decide : Nat.Prime 19) hr
    ⟨2, rfl⟩ ⟨9, rfl⟩ hro (by omega)

private lemma even_family_7_17 {s : ℕ} (hs : 8 ≤ s) (hr : (s - 5).Prime) :
    IsRep (12 * (2 * s) - 1) := by
  have hro : Odd (s - 5) := odd_of_prime_ge_three hr (by omega)
  exact isRep_of_unordered (by decide : Nat.Prime 7) (by decide : Nat.Prime 17) hr
    ⟨3, rfl⟩ ⟨8, rfl⟩ hro (by omega)

private lemma even_family_11_13 {s : ℕ} (hs : 9 ≤ s) (hr : (s - 6).Prime) :
    IsRep (12 * (2 * s) - 1) := by
  have hro : Odd (s - 6) := odd_of_prime_ge_three hr (by omega)
  exact isRep_of_unordered (by decide : Nat.Prime 11) (by decide : Nat.Prime 13) hr
    ⟨5, rfl⟩ ⟨6, rfl⟩ hro (by omega)

private lemma even_family_3_5 {s : ℕ} (hs : 2 ≤ s) (hr : (3 * s - 2).Prime) :
    IsRep (12 * (2 * s) - 1) := by
  have hro : Odd (3 * s - 2) := odd_of_prime_ge_three hr (by omega)
  exact isRep_of_unordered (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) hr
    ⟨1, rfl⟩ ⟨2, rfl⟩ hro (by omega)

private lemma odd_family_3_7 {s : ℕ} (hs : 5 ≤ s) (hmod : s % 5 = 0)
    (hr : (12 * (s / 5) - 1).Prime) :
    IsRep (12 * (2 * s + 1) - 1) := by
  have hro : Odd (12 * (s / 5) - 1) := odd_of_prime_ge_three hr (by omega)
  exact isRep_of_unordered (by decide : Nat.Prime 3) (by decide : Nat.Prime 7) hr
    ⟨1, rfl⟩ ⟨3, rfl⟩ hro (by omega)

private lemma odd_family_3_11 {s : ℕ} (hs : 5 ≤ s) (hmod : s % 7 = 5)
    (hr : (12 * (s / 7) + 7).Prime) :
    IsRep (12 * (2 * s + 1) - 1) := by
  have hro : Odd (12 * (s / 7) + 7) := odd_of_prime_ge_three hr (by omega)
  exact isRep_of_unordered (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) hr
    ⟨1, rfl⟩ ⟨5, rfl⟩ hro (by omega)

/-! ### Part 4: Bridge Lemmas from `H1` / `H2` and Kernel Certifications -/

private lemma isRep_of_complementary_pair {s k u v w : ℕ}
    (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hu5 : 5 ≤ u) (hv5 : 5 ≤ v) (hw5 : 5 ≤ w)
    (hsum : u + v = 12 * k) (heq : u * v + 12 * k * w = 24 * s - 1) :
    IsRep (12 * (2 * s) - 1) := by
  refine isRep_of_unordered hu hv hw
    (odd_of_prime_ge_three hu (by omega))
    (odd_of_prime_ge_three hv (by omega))
    (odd_of_prime_ge_three hw (by omega)) ?_
  have hlin : u * v + u * w + v * w = u * v + (u + v) * w := by ring
  rw [hlin, hsum, heq]
  omega

private lemma isRep_of_monochromatic_divisors {s p a b : ℕ}
    (hp : p.Prime) (hp3 : p % 4 = 3) (hpa : p ≤ a) (hab : a ≤ b)
    (hq : (2 * a - p).Prime) (hr : (2 * b - p).Prime)
    (hfac : 4 * a * b = 24 * s + 11 + p ^ 2) :
    IsRep (12 * (2 * s + 1) - 1) ∧ (2 * a - p) % 4 = 3 ∧ (2 * b - p) % 4 = 3 := by
  have hpo : Odd p := odd_of_prime_ge_three hp (by omega)
  have hqo : Odd (2 * a - p) := odd_of_prime_ge_three hq (by omega)
  have hro : Odd (2 * b - p) := odd_of_prime_ge_three hr (by omega)
  have heq : p * (2 * a - p) + p * (2 * b - p) + (2 * a - p) * (2 * b - p) =
      12 * (2 * s + 1) - 1 := by
    have hshift : (p + (2 * a - p)) * (p + (2 * b - p)) =
        (12 * (2 * s + 1) - 1) + p ^ 2 := by
      have h1 : p + (2 * a - p) = 2 * a := by omega
      have h2 : p + (2 * b - p) = 2 * b := by omega
      rw [h1, h2]
      have hmul : 2 * a * (2 * b) = 4 * a * b := by ring
      rw [hmul, hfac]
      omega
    exact (shifted_factorization_iff p (2 * a - p) (2 * b - p) _).mpr hshift
  have hmono := (mod8_monochromatic_dichotomy hpo hqo hro (by omega) heq).mp ⟨s, by omega⟩
  refine ⟨⟨p, 2 * a - p, 2 * b - p, hp, hq, hr, hpo, hqo, hro, by omega, by omega, heq⟩,
    by omega, by omega⟩

private lemma certified_small_witnesses :
    IsRep (12 * 6 - 1) ∧ IsRep (12 * 8 - 1) ∧ IsRep (12 * 10 - 1) ∧
    IsRep (12 * 11 - 1) ∧ IsRep (12 * 13 - 1) ∧ IsRep (12 * 14 - 1) ∧
    IsRep (12 * 16 - 1) ∧ IsRep (12 * 17 - 1) ∧ IsRep (12 * 18 - 1) ∧
    IsRep (12 * 20 - 1) ∧ IsRep (12 * 21 - 1) ∧ IsRep (12 * 25 - 1) := by
  refine ⟨even_family_3_5 (s := 3) (by omega) (by decide),
    ⟨5, 5, 7, by decide, by decide, by decide, ⟨2, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩,
      by omega, by omega, by decide⟩,
    even_family_5_7 (s := 5) (by omega) (by decide),
    odd_family_3_7 (s := 5) (by omega) (by decide) (by decide),
    ⟨5, 5, 13, by decide, by decide, by decide, ⟨2, rfl⟩, ⟨2, rfl⟩, ⟨6, rfl⟩,
      by omega, by omega, by decide⟩,
    even_family_5_7 (s := 7) (by omega) (by decide),
    even_family_5_7 (s := 8) (by omega) (by decide),
    ⟨7, 7, 11, by decide, by decide, by decide, ⟨3, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩,
      by omega, by omega, by decide⟩,
    even_family_5_19 (s := 9) (by omega) (by decide),
    even_family_5_7 (s := 10) (by omega) (by decide),
    odd_family_3_7 (s := 10) (by omega) (by decide) (by decide),
    odd_family_3_11 (s := 12) (by omega) (by decide) (by decide)⟩

end

/-! ### Part 5: Main Reduction Theorem -/

/-- Karttunen's bilinear prime conjecture `OMA.S_oeis_a369055.main` reduces to
the even-`m` mod-12 complementary pair hypothesis `H1` and the odd-`m` monochromatic
`3 (mod 4)` shifted-divisor hypothesis `H2`. -/
theorem main : H1 → H2 → (
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → IsRep (12 * m - 1)) := by
  intro h1 h2
  have _hobs1 := @no_equal_primes
  have _hobs2 := no_double_three
  have _hmod4 := @isRep_mod_four
  have _hdich := @mod12_sum_dvd_forces_even
  have _heven := @even_ge_five_has_mod12_complementary_pair
  have _hcert := certified_small_witnesses
  obtain ⟨S₁, hS₁⟩ := h1
  obtain ⟨S₂, hS₂⟩ := h2
  refine ⟨2 * max (max S₁ S₂) 9 + 1, fun m hm => ?_⟩
  rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have h2s : s + s = 2 * s := by omega
    rw [h2s]
    have hs_ge : max (max S₁ S₂) 9 ≤ s := by omega
    by_cases hf1 : (2 * s - 3).Prime
    · exact even_family_5_7 (by omega) hf1
    · by_cases hf2 : (s - 4).Prime
      · exact even_family_5_19 (by omega) hf2
      · by_cases hf3 : (s - 5).Prime
        · exact even_family_7_17 (by omega) hf3
        · by_cases hf4 : (s - 6).Prime
          · exact even_family_11_13 (by omega) hf4
          · by_cases hf5 : (3 * s - 2).Prime
            · exact even_family_3_5 (by omega) hf5
            · obtain ⟨k, u, v, w, _, hu, hv, hw, hu5, hv5, hw5, hsum, heq⟩ :=
                hS₁ s (by omega) hf1 hf2 hf3 hf4 hf5
              exact isRep_of_complementary_pair hu hv hw hu5 hv5 hw5 hsum heq
  · have hs_ge : max (max S₁ S₂) 9 ≤ s := by omega
    by_cases hf1 : s % 5 = 0 ∧ (12 * (s / 5) - 1).Prime
    · exact odd_family_3_7 (by omega) hf1.1 hf1.2
    · by_cases hf2 : s % 7 = 5 ∧ (12 * (s / 7) + 7).Prime
      · exact odd_family_3_11 (by omega) hf2.1 hf2.2
      · obtain ⟨p, a, b, hp, hp3, hpa, hab, hq, hr, hfac⟩ :=
          hS₂ s (by omega) hf1 hf2
        exact (isRep_of_monochromatic_divisors hp hp3 hpa hab hq hr hfac).1

end OMA.R_oeis_a369055_R1
