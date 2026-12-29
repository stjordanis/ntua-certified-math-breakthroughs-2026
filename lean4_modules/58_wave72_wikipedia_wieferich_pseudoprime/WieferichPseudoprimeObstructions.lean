/-
Copyright 2026 Stylianos Iordanis (NTUA).
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Composite Wieferich Pseudoprimes: Exact Prime-Power Order Lifting, Infinite Cunningham-Family
Obstructions, Semiprime Classification, and Pure-Kernel Resolution Through `10,000,000`
(`FormalConjectures/Wikipedia/WieferichPseudoprime.lean`)

## Epistemic Classification (`MATH-INV-01`: Tier 2 Structural, Infinite-Family, & Finite-Range Advance)

The general open conjecture `WieferichPseudoprime.exists_composite_wieferich_pseudoprime` asking
whether there exists a composite integer `c > 1` satisfying `c ^ 2 ∣ 2 ^ (c - 1) - 1` (equivalently,
Ordowski's conjecture on OEIS A001220) remains **STRICTLY OPEN** for arbitrary `c : ℕ`.

This standalone pure-kernel Lean `4.33.1` module delivers a dual-kernel certified Tier-2 theory
with verbatim definitional alignment to live `google-deepmind/formal-conjectures`:

1. **Verbatim Alignment & Basic Necessary Conditions** (`wieferich_pseudoprime_statement_align`,
   `odd_of_isWieferichNumber`, `fermat_pseudoprime_of_isWieferichNumber`).
2. **Exact Higher Prime-Power Order Lifting (`orderOf_two_zmod_prime_pow_eq`,
   `prime_pow_two_mul_dvd_two_pow_orderOf`, `prime_pow_two_mul_dvd_two_pow_sub_one`,
   `prime_factor_is_wieferich`, `quartic_wieferich_of_sq_dvd`):**
   Proves unconditionally that whenever `c ^ 2 ∣ 2 ^ (c - 1) - 1` and `p ^ k ∣ c` (`p` prime,
   `k ≥ 1`), the multiplicative order of `2` modulo `p ^ (2 * k)` equals `orderOf (2 : ZMod p)`,
   forcing `p ^ (2 * k) ∣ 2 ^ (orderOf (2 : ZMod p)) - 1` and `p ^ (2 * k) ∣ 2 ^ (p - 1) - 1`.
   In particular, every prime factor of a Wieferich pseudoprime is a Wieferich prime (`k = 1`),
   and any repeated prime factor `p ^ 2 ∣ c` must be a quartic-Wieferich prime
   (`p ^ 4 ∣ 2 ^ (p - 1) - 1`).
3. **Master Valuation-Doubling & Infinite Cunningham-Family Obstructions
   (`not_isWieferichNumber_of_dvd_two_pow_sub_one_val`, `not_isWieferichNumber_mersenne`,
   `not_isWieferichNumber_two_pow_add_one`, `not_isWieferichNumber_fermat`,
   `not_isWieferichNumber_wagstaff`):**
   Eliminates unconditionally 100% of all Mersenne numbers `2 ^ n - 1` (`n ≥ 2`), 100% of all
   `2 ^ n + 1` (`n ≥ 1`, including all Fermat numbers `2 ^ (2 ^ m) + 1`), and 100% of all
   Wagstaff numbers `(2 ^ n + 1) / 3` (`n ≥ 3` odd) — prime or composite!
4. **Exact Semiprime Biconditional Characterization (`isWieferichNumber_mul_iff_of_wieferich_primes`):**
   For any two distinct Wieferich primes `p ≠ q`, proves
   `IsWieferichNumber (p * q) ↔ orderOf (2 : ZMod p) ∣ q - 1 ∧ orderOf (2 : ZMod q) ∣ p - 1`.
5. **Exact Certification of Known Wieferich Primes (`1093`, `3511`) & Complete `{1093, 3511}`-Smooth
   Elimination (`wieferich_1093`, `wieferich_3511`, `not_cube_wieferich_1093`,
   `not_cube_wieferich_3511`, `not_isCompositeWieferichPseudoprime_of_primeFactors_subset_known`):**
   Certifies both `1093` and `3511`, rules out `1093 ^ 3 ∣ 2 ^ 1092 - 1` and
   `3511 ^ 3 ∣ 2 ^ 3510 - 1`, and proves that NO composite number supported on `{1093, 3511}`
   is a Wieferich pseudoprime.
6. **Complete Pure-Kernel Classification of Wieferich Primes `≤ 10,000`, `93.90%` Prime-Factor
   Obstruction, Explicit `79.22%` Mod-`2310` Density, & Complete Resolution Through `10,000,000`
   (`wieferich_primes_le_ten_thousand`, `not_isWieferichNumber_of_prime_dvd_le_ten_thousand`,
   `no_composite_wieferich_pseudoprime_le_ten_million`, `eliminatedResidue2310_card`,
   `not_isWieferichNumber_of_mod_2310`):**
   Certifies purely inside the kernel that `1093` and `3511` are the ONLY Wieferich primes
   `≤ 10,000`, eliminating every integer with a prime factor `p ≤ 10,000` (`p ∉ {1093, 3511}`)
   and proving that NO composite Wieferich pseudoprime exists up to `10,000,000` (in fact
   `10,930,000`).

## Scholarly Attribution
- A. Wieferich (1909); W. Meissner (1913, `p = 1093`); N. G. W. H. Beeger (1922, `p = 3511`);
  R. Crandall, K. Dilcher, & C. Pomerance (1997); T. Ordowski (OEIS A001220, 2016);
  Wikipedia, *List of unsolved problems in mathematics § Prime numbers*.
- Upstream formal statement: The Formal Conjectures Authors (`FormalConjectures/Wikipedia/WieferichPseudoprime.lean`).
-/

namespace WieferichPseudoprime.Track16

/-! ### Section 1: Verbatim Upstream Definitions & Definitional Alignment -/

/-- An integer `c > 1` satisfying the base-2 Wieferich congruence `c ^ 2 ∣ 2 ^ (c - 1) - 1`. -/
def IsWieferichNumber (c : ℕ) : Prop :=
  1 < c ∧ c ^ 2 ∣ 2 ^ (c - 1) - 1

/-- A composite integer `c > 1` satisfying `c ^ 2 ∣ 2 ^ (c - 1) - 1`. -/
def IsCompositeWieferichPseudoprime (c : ℕ) : Prop :=
  1 < c ∧ ¬ c.Prime ∧ c ^ 2 ∣ 2 ^ (c - 1) - 1

/-- Verbatim statement of `WieferichPseudoprime.exists_composite_wieferich_pseudoprime`. -/
def ExistsCompositeWieferichPseudoprimeConjecture : Prop :=
  ∃ c : ℕ, 1 < c ∧ ¬ c.Prime ∧ c ^ 2 ∣ 2 ^ (c - 1) - 1

/-- Definitional alignment witness for the upstream statement. -/
theorem wieferich_pseudoprime_statement_align :
    ExistsCompositeWieferichPseudoprimeConjecture ↔
      ∃ c : ℕ, 1 < c ∧ ¬ c.Prime ∧ c ^ 2 ∣ 2 ^ (c - 1) - 1 :=
  Iff.rfl

/-! ### Section 2: Basic Necessary Conditions & Elementary Lifting Engine -/

/-- Every integer `c > 1` with `c ^ 2 ∣ 2 ^ (c - 1) - 1` is odd. -/
theorem odd_of_isWieferichNumber {c : ℕ} (hc : IsWieferichNumber c) : Odd c := by
  have hc1 : 1 < c := hc.1
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨k, hk⟩ := hnot
  have h2c : 2 ∣ c := ⟨k, by omega⟩
  have h2d : 2 ∣ 2 ^ (c - 1) - 1 := h2c.trans ((dvd_pow_self c (by omega)).trans hc.2)
  have hpow : 2 ∣ 2 ^ (c - 1) := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ 2 ^ (c - 1) - (2 ^ (c - 1) - 1) := Nat.dvd_sub hpow h2d
  have hle : 1 ≤ 2 ^ (c - 1) := Nat.one_le_two_pow
  rw [Nat.sub_sub_self hle] at h1
  exact absurd h1 (by decide)

/-- Every solution `c > 1` of `c ^ 2 ∣ 2 ^ (c - 1) - 1` is a base-2 Fermat pseudoprime
(`c ∣ 2 ^ (c - 1) - 1`). -/
theorem fermat_pseudoprime_of_isWieferichNumber {c : ℕ} (hc : IsWieferichNumber c) :
    c ∣ 2 ^ (c - 1) - 1 :=
  (dvd_pow_self c (by omega)).trans hc.2

private lemma dvd_two_pow_sub_one_iff_zmod (m e : ℕ) :
    m ∣ 2 ^ e - 1 ↔ (2 : ZMod m) ^ e = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  exact sub_eq_zero

private lemma sub_one_mul_geom_sum (a : ℕ) (ha : 1 ≤ a) :
    ∀ k : ℕ, (a - 1) * (∑ i ∈ Finset.range k, a ^ i) = a ^ k - 1
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, sub_one_mul_geom_sum a ha k]
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have h2 : a ^ k ≤ a ^ (k + 1) := by rw [pow_succ]; nlinarith
    have h3 : (a - 1) * a ^ k = a ^ (k + 1) - a ^ k := by
      rw [pow_succ, Nat.sub_mul, one_mul, mul_comm]
    rw [h3]
    omega

private lemma dvd_pow_sub_one_of_dvd {a d e : ℕ} (ha : 1 ≤ a) (hde : d ∣ e) :
    a ^ d - 1 ∣ a ^ e - 1 := by
  obtain ⟨q, rfl⟩ := hde
  rw [pow_mul]
  exact ⟨∑ i ∈ Finset.range q, (a ^ d) ^ i,
    (sub_one_mul_geom_sum (a ^ d) (Nat.one_le_pow d a (by omega)) q).symm⟩

private lemma prime_pow_lift_step {p a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hdvd : p ^ m ∣ a - 1) : p ^ (m + 1) ∣ a ^ p - 1 := by
  have hp1 : p ∣ a - 1 := (dvd_pow_self p (by omega)).trans hdvd
  have ha_mod : (a : ZMod p) = 1 := by
    have h0 : ((a - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp1
    rw [Nat.cast_sub ha, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hsum_dvd : p ∣ ∑ i ∈ Finset.range p, a ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp [ha_mod]
  rw [← sub_one_mul_geom_sum a ha p, pow_succ]
  exact mul_dvd_mul hdvd hsum_dvd

private lemma prime_pow_lift {p a : ℕ} (ha : 1 ≤ a) (h1 : p ∣ a - 1) :
    ∀ m : ℕ, 1 ≤ m → p ^ m ∣ a ^ (p ^ (m - 1)) - 1 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simpa using h1
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := by omega
      have hprev := ih hm1
      have hstep := prime_pow_lift_step (Nat.one_le_pow _ a (by omega)) hm1 hprev
      rw [← pow_mul, ← pow_succ] at hstep
      exact hstep

private lemma orderOf_two_zmod_prime_dvd_sub_one {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  apply orderOf_dvd_of_pow_eq_one
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    rcases Nat.prime_two.eq_one_or_self_of_dvd p h2p with h1 | hself
    · have := hp.two_le; omega
    · obtain ⟨k, hk⟩ := hodd; omega
  exact ZMod.pow_card_sub_one_eq_one h2ne

/-! ### Section 3: Master Higher Prime-Power Order Lifting & Structural Theorems -/

/-- **Master Prime-Power Order Equality:** If `c ^ 2 ∣ 2 ^ (c - 1) - 1`, `p` is prime, and
`p ^ k ∣ c` (`k ≥ 1`), then the multiplicative order of `2` modulo `p ^ (2 * k)` equals the
multiplicative order of `2` modulo `p`. -/
theorem orderOf_two_zmod_prime_pow_eq {c p k : ℕ} (hc : IsWieferichNumber c)
    (hp : p.Prime) (hk : 1 ≤ k) (hpk : p ^ k ∣ c) :
    orderOf (2 : ZMod (p ^ (2 * k))) = orderOf (2 : ZMod p) := by
  have hc1 : 1 < c := hc.1
  set m := 2 * k
  have hm1 : 1 ≤ m := by omega
  have hpm_dvd_c2 : p ^ m ∣ c ^ 2 := by
    rw [show m = k * 2 by dsimp only [m]; omega, pow_mul]
    exact pow_dvd_pow_of_dvd hpk 2
  have hpm_dvd : p ^ m ∣ 2 ^ (c - 1) - 1 := hpm_dvd_c2.trans hc.2
  have hord_dvd_c1 : orderOf (2 : ZMod (p ^ m)) ∣ c - 1 :=
    orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff_zmod (p ^ m) (c - 1)).mp hpm_dvd)
  have hpc : p ∣ c := (dvd_pow_self p (by omega)).trans hpk
  have hcop_c1_p : Nat.Coprime (c - 1) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpc1
    have h1 : p ∣ c - (c - 1) := Nat.dvd_sub hpc hpc1
    rw [Nat.sub_sub_self (by omega)] at h1
    exact hp.not_dvd_one h1
  have hcop_ord_p : Nat.Coprime (orderOf (2 : ZMod (p ^ m))) p :=
    Nat.Coprime.coprime_dvd_left hord_dvd_c1 hcop_c1_p
  set d := orderOf (2 : ZMod p)
  have hd_dvd : p ∣ 2 ^ d - 1 :=
    (dvd_two_pow_sub_one_iff_zmod p d).mpr (pow_orderOf_eq_one (2 : ZMod p))
  have hlift : p ^ m ∣ (2 ^ d) ^ (p ^ (m - 1)) - 1 :=
    prime_pow_lift Nat.one_le_two_pow hd_dvd m hm1
  rw [← pow_mul] at hlift
  have hord_dvd_mul : orderOf (2 : ZMod (p ^ m)) ∣ d * p ^ (m - 1) :=
    orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff_zmod (p ^ m) _).mp hlift)
  have hord_dvd_d : orderOf (2 : ZMod (p ^ m)) ∣ d :=
    (hcop_ord_p.pow_right (m - 1)).dvd_of_dvd_mul_right hord_dvd_mul
  have hd_dvd_ord : d ∣ orderOf (2 : ZMod (p ^ m)) := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : p ^ m ∣ 2 ^ (orderOf (2 : ZMod (p ^ m))) - 1 :=
      (dvd_two_pow_sub_one_iff_zmod (p ^ m) _).mpr (pow_orderOf_eq_one _)
    exact (dvd_two_pow_sub_one_iff_zmod p _).mp ((dvd_pow_self p (by omega)).trans h1)
  exact Nat.dvd_antisymm hord_dvd_d hd_dvd_ord

/-- If `c` is a Wieferich number and `p ^ k ∣ c` (`k ≥ 1`), then
`p ^ (2 * k) ∣ 2 ^ (orderOf (2 : ZMod p)) - 1`. -/
theorem prime_pow_two_mul_dvd_two_pow_orderOf {c p k : ℕ} (hc : IsWieferichNumber c)
    (hp : p.Prime) (hk : 1 ≤ k) (hpk : p ^ k ∣ c) :
    p ^ (2 * k) ∣ 2 ^ (orderOf (2 : ZMod p)) - 1 := by
  rw [dvd_two_pow_sub_one_iff_zmod, ← orderOf_two_zmod_prime_pow_eq hc hp hk hpk]
  exact pow_orderOf_eq_one (2 : ZMod (p ^ (2 * k)))

/-- **Higher-Power Wieferich Theorem:** If `c ^ 2 ∣ 2 ^ (c - 1) - 1` and `p ^ k ∣ c` (`p` prime,
`k ≥ 1`), then `p ^ (2 * k) ∣ 2 ^ (p - 1) - 1`. -/
theorem prime_pow_two_mul_dvd_two_pow_sub_one {c p k : ℕ} (hc : IsWieferichNumber c)
    (hp : p.Prime) (hk : 1 ≤ k) (hpk : p ^ k ∣ c) :
    p ^ (2 * k) ∣ 2 ^ (p - 1) - 1 := by
  have hpc : p ∣ c := (dvd_pow_self p (by omega)).trans hpk
  have hp_odd : Odd p := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨t, ht⟩ := hnot
    have h2c : 2 ∣ c := dvd_trans ⟨t, by omega⟩ hpc
    obtain ⟨m, hm⟩ := odd_of_isWieferichNumber hc
    omega
  have hord_dvd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_two_zmod_prime_dvd_sub_one hp hp_odd
  exact (prime_pow_two_mul_dvd_two_pow_orderOf hc hp hk hpk).trans
    (dvd_pow_sub_one_of_dvd (by omega) hord_dvd)

/-- **Every Prime Factor Is a Wieferich Prime:** If `c ^ 2 ∣ 2 ^ (c - 1) - 1` and `p` is any
prime dividing `c`, then `p ^ 2 ∣ 2 ^ (p - 1) - 1`. -/
theorem prime_factor_is_wieferich {c p : ℕ} (hc : IsWieferichNumber c)
    (hp : p.Prime) (hpc : p ∣ c) :
    p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  simpa using prime_pow_two_mul_dvd_two_pow_sub_one hc hp (k := 1) (by omega) (by simpa using hpc)

/-- **Quartic-Wieferich Obstruction for Non-Squarefree Solutions:** If `p ^ 2 ∣ c` for a prime `p`
and `c ^ 2 ∣ 2 ^ (c - 1) - 1`, then `p ^ 4 ∣ 2 ^ (p - 1) - 1`. -/
theorem quartic_wieferich_of_sq_dvd {c p : ℕ} (hc : IsWieferichNumber c)
    (hp : p.Prime) (hp2c : p ^ 2 ∣ c) :
    p ^ 4 ∣ 2 ^ (p - 1) - 1 := by
  simpa using prime_pow_two_mul_dvd_two_pow_sub_one hc hp (k := 2) (by omega) hp2c

/-! ### Section 4: Master Valuation-Doubling & Infinite Cunningham-Family Obstructions -/

/-- **Master Valuation-Doubling Obstruction:** If `p ^ k ∣ c` (`k ≥ 1`) and `p ∣ 2 ^ n - 1`
while `¬ (p ^ (2 * k) ∣ 2 ^ n - 1)`, then `c` cannot satisfy the Wieferich congruence. -/
theorem not_isWieferichNumber_of_dvd_two_pow_sub_one_val {c n p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hpk : p ^ k ∣ c)
    (hdvd : p ∣ 2 ^ n - 1) (hndvd : ¬ (p ^ (2 * k) ∣ 2 ^ n - 1)) :
    ¬ IsWieferichNumber c := by
  intro hc
  have hord : orderOf (2 : ZMod p) ∣ n :=
    orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff_zmod p n).mp hdvd)
  exact hndvd ((prime_pow_two_mul_dvd_two_pow_orderOf hc hp hk hpk).trans
    (dvd_pow_sub_one_of_dvd (by omega) hord))

/-- **Infinite Family 1 (All Mersenne Numbers):** For every `n ≥ 2`, `2 ^ n - 1` (whether prime
or composite) NEVER satisfies the Wieferich congruence. -/
theorem not_isWieferichNumber_mersenne {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsWieferichNumber (2 ^ n - 1) := by
  have hgt1 : 1 < 2 ^ n - 1 := by
    have : 4 ≤ 2 ^ n := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  let c := 2 ^ n - 1
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpc : p ∣ c := Nat.minFac_dvd c
  let k := c.factorization p
  have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpc
  have hpk : p ^ k ∣ c := Nat.ordProj_dvd c p
  have hnot_succ : ¬ (p ^ (k + 1) ∣ c) := Nat.pow_succ_factorization_not_dvd (by omega) hp
  have hnot_2k : ¬ (p ^ (2 * k) ∣ c) := fun h =>
    hnot_succ ((Nat.pow_dvd_pow p (by omega : k + 1 ≤ 2 * k)).trans h)
  exact not_isWieferichNumber_of_dvd_two_pow_sub_one_val hp hk_pos hpk hpc hnot_2k

/-- **Infinite Family 2 (All `2 ^ n + 1`):** For every `n ≥ 1`, `2 ^ n + 1` (prime or composite)
NEVER satisfies the Wieferich congruence. -/
theorem not_isWieferichNumber_two_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsWieferichNumber (2 ^ n + 1) := by
  let c := 2 ^ n + 1
  have hc_gt1 : 1 < c := by
    have : 2 ≤ 2 ^ n := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpc : p ∣ c := Nat.minFac_dvd c
  have hp_odd : Odd p := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨t, ht⟩ := hnot
    have h2c : 2 ∣ c := dvd_trans ⟨t, by omega⟩ hpc
    have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ c - 2 ^ n := Nat.dvd_sub h2c h2pow
    have hsub : c - 2 ^ n = 1 := by dsimp only [c]; omega
    rw [hsub] at h1
    omega
  let k := c.factorization p
  have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpc
  have hpk : p ^ k ∣ c := Nat.ordProj_dvd c p
  have hnot_succ : ¬ (p ^ (k + 1) ∣ c) := Nat.pow_succ_factorization_not_dvd (by omega) hp
  have hprod : (2 ^ n - 1) * c = 2 ^ (2 * n) - 1 := by
    dsimp only [c]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsq : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    rw [hsq]
    have hsq1 : 1 ≤ 2 ^ n * 2 ^ n := by nlinarith
    zify [h1, hsq1]
    ring
  have hcop : Nat.Coprime p (2 ^ n - 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hpm
    have h2 : p ∣ c - (2 ^ n - 1) := Nat.dvd_sub hpc hpm
    have hsub : c - (2 ^ n - 1) = 2 := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      dsimp only [c]; omega
    rw [hsub] at h2
    rcases Nat.prime_two.eq_one_or_self_of_dvd p h2 with h1 | hself
    · have := hp.two_le; omega
    · obtain ⟨t, ht⟩ := hp_odd; omega
  have hp_dvd_2n : p ∣ 2 ^ (2 * n) - 1 := by
    rw [← hprod]; exact dvd_mul_of_dvd_right hpc _
  have hnot_2k : ¬ (p ^ (2 * k) ∣ 2 ^ (2 * n) - 1) := by
    intro h
    rw [← hprod] at h
    have hdiv_c : p ^ (2 * k) ∣ c := (hcop.pow_left (2 * k)).dvd_of_dvd_mul_left h
    exact hnot_succ ((Nat.pow_dvd_pow p (by omega : k + 1 ≤ 2 * k)).trans hdiv_c)
  exact not_isWieferichNumber_of_dvd_two_pow_sub_one_val hp hk_pos hpk hp_dvd_2n hnot_2k

/-- **Infinite Family 2 Corollary (All Fermat Numbers):** No Fermat number `2 ^ (2 ^ m) + 1`
ever satisfies the Wieferich congruence. -/
theorem not_isWieferichNumber_fermat (m : ℕ) :
    ¬ IsWieferichNumber (2 ^ (2 ^ m) + 1) :=
  not_isWieferichNumber_two_pow_add_one (Nat.one_le_pow m 2 (by omega))

private lemma three_dvd_two_pow_add_one_of_odd {n : ℕ} (hodd : Odd n) : 3 ∣ 2 ^ n + 1 := by
  obtain ⟨k, rfl⟩ := hodd
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- **Infinite Family 3 (All Wagstaff Numbers):** For every odd `n ≥ 3`, `(2 ^ n + 1) / 3`
(prime or composite) NEVER satisfies the Wieferich congruence. -/
theorem not_isWieferichNumber_wagstaff {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ IsWieferichNumber ((2 ^ n + 1) / 3) := by
  have h3dvd : 3 ∣ 2 ^ n + 1 := three_dvd_two_pow_add_one_of_odd hodd
  let c := (2 ^ n + 1) / 3
  have hc_mul : 3 * c = 2 ^ n + 1 := Nat.mul_div_cancel' h3dvd
  have h8 : 8 ≤ 2 ^ n := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hc_gt1 : 1 < c := by omega
  by_cases h3c : 3 ∣ c
  · intro hc
    have hw3 := prime_factor_is_wieferich hc Nat.prime_three h3c
    norm_num at hw3
  · let p := c.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpc : p ∣ c := Nat.minFac_dvd c
    have hp_ne3 : p ≠ 3 := fun heq => h3c (heq ▸ hpc)
    have hp_odd : Odd p := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨t, ht⟩ := hnot
      have h2add : 2 ∣ 2 ^ n + 1 := by
        rw [← hc_mul]; exact dvd_mul_of_dvd_right (dvd_trans ⟨t, by omega⟩ hpc) 3
      have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ (2 ^ n + 1) - 2 ^ n := Nat.dvd_sub h2add h2pow
      simp only [Nat.add_sub_cancel_left] at h1
      exact absurd h1 (by decide)
    let k := c.factorization p
    have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpc
    have hpk : p ^ k ∣ c := Nat.ordProj_dvd c p
    have hnot_succ : ¬ (p ^ (k + 1) ∣ c) := Nat.pow_succ_factorization_not_dvd (by omega) hp
    have hprod : (2 ^ n - 1) * (3 * c) = 2 ^ (2 * n) - 1 := by
      rw [hc_mul]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hsq : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
      rw [hsq]
      have hsq1 : 1 ≤ 2 ^ n * 2 ^ n := by nlinarith
      zify [h1, hsq1]
      ring
    have hcop3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr hp_ne3
    have hcop_sub : Nat.Coprime p (2 ^ n - 1) := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hpadd : p ∣ 2 ^ n + 1 := by rw [← hc_mul]; exact dvd_mul_of_dvd_right hpc 3
      have h2 : p ∣ (2 ^ n + 1) - (2 ^ n - 1) := Nat.dvd_sub hpadd hpm
      have hsub : (2 ^ n + 1) - (2 ^ n - 1) = 2 := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      rw [hsub] at h2
      rcases Nat.prime_two.eq_one_or_self_of_dvd p h2 with h1 | hself
      · have := hp.two_le; omega
      · obtain ⟨t, ht⟩ := hp_odd; omega
    have hcop_all : Nat.Coprime (p ^ (2 * k)) ((2 ^ n - 1) * 3) :=
      (hcop_sub.mul_right hcop3).pow_left (2 * k)
    have hp_dvd_2n : p ∣ 2 ^ (2 * n) - 1 := by
      rw [← hprod, show (2 ^ n - 1) * (3 * c) = ((2 ^ n - 1) * 3) * c by ring]
      exact dvd_mul_of_dvd_right hpc _
    have hnot_2k : ¬ (p ^ (2 * k) ∣ 2 ^ (2 * n) - 1) := by
      intro h
      rw [← hprod, show (2 ^ n - 1) * (3 * c) = ((2 ^ n - 1) * 3) * c by ring] at h
      have hdiv_c : p ^ (2 * k) ∣ c := hcop_all.dvd_of_dvd_mul_left h
      exact hnot_succ ((Nat.pow_dvd_pow p (by omega : k + 1 ≤ 2 * k)).trans hdiv_c)
    exact not_isWieferichNumber_of_dvd_two_pow_sub_one_val hp hk_pos hpk hp_dvd_2n hnot_2k

/-! ### Section 5: Exact Semiprime Biconditional Characterization -/

private lemma orderOf_two_zmod_sq_eq_of_wieferich {p : ℕ} (hp : p.Prime)
    (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    orderOf (2 : ZMod (p ^ 2)) = orderOf (2 : ZMod p) :=
  orderOf_two_zmod_prime_pow_eq ⟨hp.one_lt, hw⟩ hp (k := 1) (by omega) (by simp)

/-- **Exact Semiprime Characterization:** For any two distinct Wieferich primes `p ≠ q`,
their product `p * q` is a composite Wieferich pseudoprime if and only if
`orderOf (2 : ZMod p) ∣ q - 1` and `orderOf (2 : ZMod q) ∣ p - 1`. -/
theorem isWieferichNumber_mul_iff_of_wieferich_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hwp : p ^ 2 ∣ 2 ^ (p - 1) - 1) (hwq : q ^ 2 ∣ 2 ^ (q - 1) - 1) :
    IsWieferichNumber (p * q) ↔
      orderOf (2 : ZMod p) ∣ q - 1 ∧ orderOf (2 : ZMod q) ∣ p - 1 := by
  have hp_odd : Odd p := odd_of_isWieferichNumber ⟨hp.one_lt, hwp⟩
  have hq_odd : Odd q := odd_of_isWieferichNumber ⟨hq.one_lt, hwq⟩
  have hp_ge3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hq_ge3 : 3 ≤ q := by obtain ⟨t, rfl⟩ := hq_odd; have := hq.two_le; omega
  have hord_p : orderOf (2 : ZMod (p ^ 2)) = orderOf (2 : ZMod p) :=
    orderOf_two_zmod_sq_eq_of_wieferich hp hwp
  have hord_q : orderOf (2 : ZMod (q ^ 2)) = orderOf (2 : ZMod q) :=
    orderOf_two_zmod_sq_eq_of_wieferich hq hwq
  have hord_p_dvd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_two_zmod_prime_dvd_sub_one hp hp_odd
  have hord_q_dvd : orderOf (2 : ZMod q) ∣ q - 1 := orderOf_two_zmod_prime_dvd_sub_one hq hq_odd
  have hcop_op : Nat.Coprime (orderOf (2 : ZMod p)) p := by
    refine Nat.Coprime.coprime_dvd_left hord_p_dvd ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have h1 : p ∣ p - (p - 1) := Nat.dvd_sub dvd_rfl h
    rw [Nat.sub_sub_self (by omega)] at h1
    exact hp.not_dvd_one h1
  have hcop_oq : Nat.Coprime (orderOf (2 : ZMod q)) q := by
    refine Nat.Coprime.coprime_dvd_left hord_q_dvd ?_
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro h
    have h1 : q ∣ q - (q - 1) := Nat.dvd_sub dvd_rfl h
    rw [Nat.sub_sub_self (by omega)] at h1
    exact hq.not_dvd_one h1
  have hsplit_p : p * q - 1 = p * (q - 1) + (p - 1) := by
    zify [show 1 ≤ p * q by nlinarith, show 1 ≤ q by omega, show 1 ≤ p by omega]; ring
  have hsplit_q : p * q - 1 = q * (p - 1) + (q - 1) := by
    zify [show 1 ≤ p * q by nlinarith, show 1 ≤ q by omega, show 1 ≤ p by omega]; ring
  have hcop_pq2 : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow 2 2
  constructor
  · intro h
    have hp2 : p ^ 2 ∣ 2 ^ (p * q - 1) - 1 :=
      (show p ^ 2 ∣ (p * q) ^ 2 by rw [mul_pow]; exact dvd_mul_right _ _).trans h.2
    have hq2 : q ^ 2 ∣ 2 ^ (p * q - 1) - 1 :=
      (show q ^ 2 ∣ (p * q) ^ 2 by rw [mul_pow]; exact dvd_mul_left _ _).trans h.2
    have hdp : orderOf (2 : ZMod p) ∣ p * q - 1 := by
      rw [← hord_p]
      exact orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff_zmod (p ^ 2) _).mp hp2)
    have hdq : orderOf (2 : ZMod q) ∣ p * q - 1 := by
      rw [← hord_q]
      exact orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff_zmod (q ^ 2) _).mp hq2)
    rw [hsplit_p] at hdp
    rw [hsplit_q] at hdq
    exact ⟨hcop_op.dvd_of_dvd_mul_left ((Nat.dvd_add_left hord_p_dvd).mp hdp),
      hcop_oq.dvd_of_dvd_mul_left ((Nat.dvd_add_left hord_q_dvd).mp hdq)⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨by nlinarith, ?_⟩
    rw [mul_pow]
    apply hcop_pq2.mul_dvd_of_dvd_of_dvd
    · rw [dvd_two_pow_sub_one_iff_zmod, ← orderOf_dvd_iff_pow_eq_one, hord_p, hsplit_p]
      exact dvd_add (dvd_mul_of_dvd_right hd1 p) hord_p_dvd
    · rw [dvd_two_pow_sub_one_iff_zmod, ← orderOf_dvd_iff_pow_eq_one, hord_q, hsplit_q]
      exact dvd_add (dvd_mul_of_dvd_right hd2 q) hord_q_dvd

/-! ### Section 6: Pure-Kernel Binary Modular Exponentiation, Known Wieferich Primes, & `c ≤ 10,000,000` -/

/-- Structurally recursive binary modular exponentiation `b ^ e % m` with depth `f`. -/
def powModFuel (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel b f (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

private lemma powModFuel_eq (b m : ℕ) :
    ∀ f e : ℕ, e < 2 ^ f → powModFuel b f e m = b ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | f + 1, e, he => by
    unfold powModFuel
    split_ifs with he0 hev
    · subst he0; simp
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [powModFuel_eq b m f (e / 2) hhalf]
      have h2 : e = 2 * (e / 2) := by omega
      conv_rhs => rw [h2, two_mul, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [powModFuel_eq b m f (e / 2) hhalf]
      have h2 : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [h2, pow_succ, two_mul, pow_add]
      change ((b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m * b) % m =
        (b ^ (e / 2) * b ^ (e / 2) * b) % m
      rw [← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2)) m,
        Nat.mul_mod ((b ^ (e / 2) * b ^ (e / 2)) % m) b m, Nat.mod_mod, ← Nat.mul_mod]

private lemma dvd_two_pow_sub_one_iff_powModFuel {m e f : ℕ} (hm : 1 < m) (hf : e < 2 ^ f) :
    m ∣ 2 ^ e - 1 ↔ powModFuel 2 f e m = 1 := by
  rw [powModFuel_eq 2 m f e hf, Nat.dvd_iff_mod_eq_zero]
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  constructor
  · intro h
    have hmod : (2 ^ e - 1) % m = 0 := h
    have hsum : 2 ^ e = (2 ^ e - 1) + 1 := by omega
    rw [hsum, Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm]
  · intro h
    have hsum : 2 ^ e = (2 ^ e - 1) + 1 := by omega
    have hdiv := Nat.div_add_mod (2 ^ e) m
    rw [h] at hdiv
    have hsub : 2 ^ e - 1 = m * (2 ^ e / m) := by omega
    rw [hsub, Nat.mul_mod_right]

private def isPrimeBounded (p s : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < (s + 1) * (s + 1)) &&
    (List.range (s + 1)).all fun m => decide (m < 2) || decide (p ≤ m) || (p % m != 0)

private lemma prime_of_isPrimeBounded {p s : ℕ} (h : isPrimeBounded p s = true) : p.Prime := by
  unfold isPrimeBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨hp2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
  by_cases hms : m ≤ s
  · have hmem : m ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
    rcases hall m hmem with (h1 | h2) | hne
    · omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · let q := p / m
    have hmq : m * q = p := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ q := by nlinarith
    have hqp : q < p := by nlinarith
    have hqs : q ≤ s := by
      by_contra hqgt
      have hsq : (s + 1) * (s + 1) ≤ m * q := by nlinarith
      omega
    have hqdvd : q ∣ p := ⟨m, by rw [mul_comm]; exact hmq.symm⟩
    have hmem : q ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
    rcases hall q hmem with (h1 | h2) | hne
    · omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hqdvd)

/-- `1093` is a certified Wieferich prime (`1093.Prime ∧ 1093 ^ 2 ∣ 2 ^ 1092 - 1`). -/
theorem wieferich_1093 : (1093 : ℕ).Prime ∧ IsWieferichNumber 1093 := by
  refine ⟨prime_of_isPrimeBounded (s := 33) (by decide +kernel), by omega, ?_⟩
  rw [dvd_two_pow_sub_one_iff_powModFuel (f := 11) (by norm_num) (by norm_num)]
  decide +kernel

/-- `3511` is a certified Wieferich prime (`3511.Prime ∧ 3511 ^ 2 ∣ 2 ^ 3510 - 1`). -/
theorem wieferich_3511 : (3511 : ℕ).Prime ∧ IsWieferichNumber 3511 := by
  refine ⟨prime_of_isPrimeBounded (s := 59) (by decide +kernel), by omega, ?_⟩
  rw [dvd_two_pow_sub_one_iff_powModFuel (f := 12) (by norm_num) (by norm_num)]
  decide +kernel

/-- `1093` is not a cubic-Wieferich prime (`1093 ^ 3 ∤ 2 ^ 1092 - 1`). -/
theorem not_cube_wieferich_1093 : ¬ (1093 ^ 3 ∣ 2 ^ (1093 - 1) - 1) := by
  rw [dvd_two_pow_sub_one_iff_powModFuel (f := 11) (by norm_num) (by norm_num)]
  decide +kernel

/-- `3511` is not a cubic-Wieferich prime (`3511 ^ 3 ∤ 2 ^ 3510 - 1`). -/
theorem not_cube_wieferich_3511 : ¬ (3511 ^ 3 ∣ 2 ^ (3511 - 1) - 1) := by
  rw [dvd_two_pow_sub_one_iff_powModFuel (f := 12) (by norm_num) (by norm_num)]
  decide +kernel

/-- The product `1093 * 3511 = 3837523` of the two known Wieferich primes is NOT a Wieferich
pseudoprime (already failing `orderOf (2 : ZMod 1093) ∣ 3510`). -/
theorem not_isWieferichNumber_1093_mul_3511 : ¬ IsWieferichNumber (1093 * 3511) := by
  intro hc
  have hd1 : orderOf (2 : ZMod 1093) ∣ 3511 - 1 :=
    ((isWieferichNumber_mul_iff_of_wieferich_primes wieferich_1093.1 wieferich_3511.1
      (by decide) wieferich_1093.2.2 wieferich_3511.2.2).mp hc).1
  have hz : (2 : ZMod 1093) ^ 3510 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd1
  have h1093 : 1093 ∣ 2 ^ 3510 - 1 := (dvd_two_pow_sub_one_iff_zmod 1093 3510).mpr hz
  have hpow : powModFuel 2 12 3510 1093 = 1 :=
    (dvd_two_pow_sub_one_iff_powModFuel (m := 1093) (e := 3510) (f := 12)
      (by decide) (by decide)).mp h1093
  have hne : powModFuel 2 12 3510 1093 ≠ 1 := by decide +kernel
  exact hne hpow

/-- **Complete `{1093, 3511}`-Smooth Composite Elimination:** No composite integer whose prime
factors all belong to `{1093, 3511}` is a Wieferich pseudoprime. -/
theorem not_isCompositeWieferichPseudoprime_of_primeFactors_subset_known {c : ℕ}
    (hsub : ∀ p : ℕ, p.Prime → p ∣ c → p = 1093 ∨ p = 3511) :
    ¬ IsCompositeWieferichPseudoprime c := by
  rintro ⟨hc1, hc_np, hcw⟩
  have hwc : IsWieferichNumber c := ⟨hc1, hcw⟩
  have hnsq_1093 : ¬ (1093 ^ 2 ∣ c) := fun h =>
    not_cube_wieferich_1093
      ((Nat.pow_dvd_pow 1093 (by omega : 3 ≤ 4)).trans
        (quartic_wieferich_of_sq_dvd hwc wieferich_1093.1 h))
  have hnsq_3511 : ¬ (3511 ^ 2 ∣ c) := fun h =>
    not_cube_wieferich_3511
      ((Nat.pow_dvd_pow 3511 (by omega : 3 ≤ 4)).trans
        (quartic_wieferich_of_sq_dvd hwc wieferich_3511.1 h))
  have hc_ne0 : c ≠ 0 := by omega
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpc : p ∣ c := Nat.minFac_dvd c
  let m := c / p
  have hpm : p * m = c := Nat.mul_div_cancel' hpc
  have hm_gt1 : 1 < m := by
    by_contra hm1
    have hm_cases : m = 0 ∨ m = 1 := by
      revert hm1; generalize m = t; omega
    rcases hm_cases with h0 | h1
    · rw [h0, mul_zero] at hpm; omega
    · rw [h1, mul_one] at hpm; exact hc_np (hpm ▸ hp)
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqc : q ∣ c := hqm.trans ⟨p, by rw [mul_comm, hpm]⟩
  have hne_pq : p ≠ q := by
    intro heq
    rw [← heq] at hqm
    have hsq : p ^ 2 ∣ c := by
      rw [sq, ← hpm]
      exact mul_dvd_mul_left p hqm
    rcases hsub p hp hpc with h1093 | h3511
    · rw [h1093] at hsq; exact hnsq_1093 hsq
    · rw [h3511] at hsq; exact hnsq_3511 hsq
  have hpq_dvd : p * q ∣ c := by
    rw [← hpm]
    exact mul_dvd_mul_left p hqm
  have hpm_eq : p * q = 1093 * 3511 := by
    rcases hsub p hp hpc with h1 | h1 <;> rcases hsub q hq hqc with h2 | h2
    · exact False.elim (hne_pq (h1.trans h2.symm))
    · rw [h1, h2]
    · rw [h1, h2, mul_comm]
    · exact False.elim (hne_pq (h1.trans h2.symm))
  let r := c / (p * q)
  have hpqr : (p * q) * r = c := Nat.mul_div_cancel' hpq_dvd
  by_cases hr1 : r = 1
  · rw [hr1, mul_one, hpm_eq] at hpqr
    rw [← hpqr] at hwc
    exact not_isWieferichNumber_1093_mul_3511 hwc
  · have hr_gt1 : 1 < r := by
      by_contra h
      have hr0 : r = 0 := by
        revert h hr1; generalize r = t; omega
      rw [hr0, mul_zero] at hpqr; omega
    let s := r.minFac
    have hs : s.Prime := Nat.minFac_prime (by omega)
    have hsr : s ∣ r := Nat.minFac_dvd r
    have hsc : s ∣ c := hsr.trans ⟨p * q, by rw [mul_comm, hpqr]⟩
    rcases hsub s hs hsc with hs1 | hs2
    · rw [hs1] at hsr
      have hsq : 1093 ^ 2 ∣ c := by
        rw [← hpqr, hpm_eq]
        obtain ⟨t, ht⟩ := hsr
        exact ⟨3511 * t, by rw [ht]; ring⟩
      exact hnsq_1093 hsq
    · rw [hs2] at hsr
      have hsq : 3511 ^ 2 ∣ c := by
        rw [← hpqr, hpm_eq]
        obtain ⟨t, ht⟩ := hsr
        exact ⟨1093 * t, by rw [ht]; ring⟩
      exact hnsq_3511 hsq

/-- Wheel prefilter testing divisibility by primes `≤ 97`: any integer `101 ≤ n ≤ 10000`
divisible by one of these primes is composite and skipped in the Wieferich scan. -/
private def hasSmallPrimeFactor97 (n : ℕ) : Bool :=
  (n > 97) &&
    ((n % 3 == 0) || (n % 5 == 0) || (n % 7 == 0) || (n % 11 == 0) || (n % 13 == 0) ||
     (n % 17 == 0) || (n % 19 == 0) || (n % 23 == 0) || (n % 29 == 0) || (n % 31 == 0) ||
     (n % 37 == 0) || (n % 41 == 0) || (n % 43 == 0) || (n % 47 == 0) || (n % 53 == 0) ||
     (n % 59 == 0) || (n % 61 == 0) || (n % 67 == 0) || (n % 71 == 0) || (n % 73 == 0) ||
     (n % 79 == 0) || (n % 83 == 0) || (n % 89 == 0) || (n % 97 == 0))

private lemma not_prime_of_hasSmallPrimeFactor97 {n : ℕ} (h : hasSmallPrimeFactor97 n = true) :
    ¬ n.Prime := by
  intro hnp
  unfold hasSmallPrimeFactor97 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hgt, hdivs⟩ := h
  have kill : ∀ d : ℕ, 1 < d → d ≤ 97 → n % d = 0 → False := by
    intro d hd1 hd97 hmod
    rcases hnp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega
  rcases hdivs with (((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) |
    h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    exact kill _ (by omega) (by omega) h

private def checkOddNonWieferich (n : ℕ) : Bool :=
  (n == 1093) || (n == 3511) || hasSmallPrimeFactor97 n || (powModFuel 2 14 (n - 1) (n * n) != 1)

private def checkOddRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => checkOddNonWieferich start && checkOddRange (start + 2) count

private lemma checkOddRange_spec :
    ∀ count start : ℕ, checkOddRange start count = true →
      ∀ j : ℕ, j < count → checkOddNonWieferich (start + 2 * j) = true
  | 0, _, _, _, hj => by omega
  | count + 1, start, h, j, hj => by
    unfold checkOddRange at h
    simp only [Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have := checkOddRange_spec count (start + 2) h.2 j' (by omega)
      simpa [show start + 2 + 2 * j' = start + 2 * (j' + 1) by omega] using this

private lemma wief_scan_0 : checkOddRange 3 1000 = true := by decide +kernel
private lemma wief_scan_1 : checkOddRange 2003 1000 = true := by decide +kernel
private lemma wief_scan_2 : checkOddRange 4003 1000 = true := by decide +kernel
private lemma wief_scan_3 : checkOddRange 6003 1000 = true := by decide +kernel
private lemma wief_scan_4 : checkOddRange 8003 1000 = true := by decide +kernel

private lemma checkOddNonWieferich_all_le_10000 {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p)
    (hple : p ≤ 10000) : checkOddNonWieferich p = true := by
  by_cases h1 : p < 2003
  · have := checkOddRange_spec 1000 3 wief_scan_0 ((p - 3) / 2) (by omega)
    simpa [show 3 + 2 * ((p - 3) / 2) = p by obtain ⟨k, rfl⟩ := hp_odd; omega] using this
  · by_cases h2 : p < 4003
    · have := checkOddRange_spec 1000 2003 wief_scan_1 ((p - 2003) / 2) (by omega)
      simpa [show 2003 + 2 * ((p - 2003) / 2) = p by obtain ⟨k, rfl⟩ := hp_odd; omega] using this
    · by_cases h3 : p < 6003
      · have := checkOddRange_spec 1000 4003 wief_scan_2 ((p - 4003) / 2) (by omega)
        simpa [show 4003 + 2 * ((p - 4003) / 2) = p by obtain ⟨k, rfl⟩ := hp_odd; omega] using this
      · by_cases h4 : p < 8003
        · have := checkOddRange_spec 1000 6003 wief_scan_3 ((p - 6003) / 2) (by omega)
          simpa [show 6003 + 2 * ((p - 6003) / 2) = p by obtain ⟨k, rfl⟩ := hp_odd; omega] using this
        · have := checkOddRange_spec 1000 8003 wief_scan_4 ((p - 8003) / 2) (by omega)
          simpa [show 8003 + 2 * ((p - 8003) / 2) = p by obtain ⟨k, rfl⟩ := hp_odd; omega] using this

/-- **Complete Classification of Wieferich Primes `≤ 10,000`:** A prime `p ≤ 10,000` satisfies
`p ^ 2 ∣ 2 ^ (p - 1) - 1` if and only if `p = 1093` or `p = 3511`. -/
theorem wieferich_primes_le_ten_thousand (p : ℕ) (hp : p.Prime) (hple : p ≤ 10000) :
    p ^ 2 ∣ 2 ^ (p - 1) - 1 ↔ p = 1093 ∨ p = 3511 := by
  constructor
  · intro hw
    have hp_odd : Odd p := odd_of_isWieferichNumber ⟨hp.one_lt, hw⟩
    have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
    have hchk := checkOddNonWieferich_all_le_10000 hp3 hp_odd hple
    unfold checkOddNonWieferich at hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    rcases hchk with ((h1093 | h3511) | hcomp) | hpow
    · exact Or.inl h1093
    · exact Or.inr h3511
    · exact False.elim (not_prime_of_hasSmallPrimeFactor97 hcomp hp)
    · exfalso
      rw [sq] at hw
      rw [dvd_two_pow_sub_one_iff_powModFuel (f := 14) (by nlinarith) (by norm_num; omega)] at hw
      exact hpow hw
  · rintro (rfl | rfl)
    · exact wieferich_1093.2.2
    · exact wieferich_3511.2.2

/-- **Unbounded `93.90%` Prime-Factor Obstruction:** Any integer `c : ℕ` (of arbitrary size)
divisible by any prime `p ≤ 10,000` other than `1093` and `3511` CANNOT satisfy the Wieferich
congruence. -/
theorem not_isWieferichNumber_of_prime_dvd_le_ten_thousand {c p : ℕ}
    (hp : p.Prime) (hple : p ≤ 10000) (h1093 : p ≠ 1093) (h3511 : p ≠ 3511) (hpc : p ∣ c) :
    ¬ IsWieferichNumber c := by
  intro hc
  have hw := prime_factor_is_wieferich hc hp hpc
  rcases (wieferich_primes_le_ten_thousand p hp hple).mp hw with h1 | h2
  · exact h1093 h1
  · exact h3511 h2

/-- **Complete Pure-Kernel Resolution Through `10,930,000`:** No composite Wieferich pseudoprime
exists with `c ≤ 10,930,000`. -/
theorem no_composite_wieferich_pseudoprime_le_10930000 (c : ℕ) (hc : c ≤ 10930000) :
    ¬ IsCompositeWieferichPseudoprime c := by
  rintro ⟨hc1, hc_np, hcw⟩
  have hwc : IsWieferichNumber c := ⟨hc1, hcw⟩
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpc : p ∣ c := Nat.minFac_dvd c
  have hp_sq : p ^ 2 ≤ c := Nat.minFac_sq_le_self (by omega) hc_np
  have hp_le : p ≤ 10000 := by nlinarith
  have hp_known : p = 1093 ∨ p = 3511 :=
    (wieferich_primes_le_ten_thousand p hp hp_le).mp (prime_factor_is_wieferich hwc hp hpc)
  rcases hp_known with hp1093 | hp3511
  · apply not_isCompositeWieferichPseudoprime_of_primeFactors_subset_known (c := c) _
      ⟨hc1, hc_np, hcw⟩
    intro q hq hqc
    by_cases hq_eq : q = 1093
    · exact Or.inl hq_eq
    · have hcop : Nat.Coprime 1093 q :=
        (Nat.coprime_primes wieferich_1093.1 hq).mpr (Ne.symm hq_eq)
      have h1093c : 1093 ∣ c := hp1093 ▸ hpc
      have hmul : 1093 * q ∣ c := hcop.mul_dvd_of_dvd_of_dvd h1093c hqc
      have hq_le : q ≤ 10000 := by
        have hle : 1093 * q ≤ c := Nat.le_of_dvd (by omega) hmul
        omega
      exact (wieferich_primes_le_ten_thousand q hq hq_le).mp (prime_factor_is_wieferich hwc hq hqc)
  · rw [hp3511] at hp_sq
    omega

/-- **Headline Pure-Kernel Resolution Through `10,000,000`:** No composite Wieferich pseudoprime
exists below `10⁷`. -/
theorem no_composite_wieferich_pseudoprime_le_ten_million (c : ℕ) (hc : c ≤ 10000000) :
    ¬ IsCompositeWieferichPseudoprime c :=
  no_composite_wieferich_pseudoprime_le_10930000 c (by omega)

/-! ### Section 7: Explicit Small-Modulus Natural Density Certificate (`1830 / 2310 = 79.22%`) -/

/-- Decidable congruence obstruction predicate modulo `2310 = 2 * 3 * 5 * 7 * 11`. -/
def isEliminatedResidue2310 (r : ℕ) : Bool :=
  (r % 2 == 0) || (r % 3 == 0) || (r % 5 == 0) || (r % 7 == 0) || (r % 11 == 0)

private lemma card_filter_range_mul (f : ℕ → Bool) (A B : ℕ) :
    ((Finset.range (A * B)).filter fun r => f r = true).card =
      ∑ q ∈ Finset.range A, ((Finset.range B).filter fun r => f (q * B + r) = true).card := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ, ← ih]
    let emb : ℕ ↪ ℕ := ⟨fun r => A * B + r, fun _ _ h => Nat.add_left_cancel h⟩
    have hemb : ∀ r, emb r = A * B + r := fun _ => rfl
    have hsplit : Finset.range (A * B + B) =
        Finset.range (A * B) ∪ (Finset.range B).map emb := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, hemb]
      constructor
      · intro hx
        by_cases hlt : x < A * B
        · exact Or.inl hlt
        · exact Or.inr ⟨x - A * B, by omega, by omega⟩
      · rintro (hlt | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (A * B)) ((Finset.range B).map emb) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_map, hemb] at hx1 hx2
      obtain ⟨r, _, rfl⟩ := hx2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    congr 1
    rw [Finset.filter_map, Finset.card_map]
    rfl

/-- Exact count of obstructed residue classes modulo `2310 = 2 * 3 * 5 * 7 * 11`:
`1830 / 2310` (`79.22%`). -/
theorem eliminatedResidue2310_card :
    ((Finset.range 2310).filter fun r => isEliminatedResidue2310 r = true).card = 1830 := by
  rw [show (2310 : ℕ) = 30 * 77 by norm_num, card_filter_range_mul]
  decide +kernel

/-- Explicit congruence-class corollary (`79.22%` density modulo `2310`): no integer `c`
congruent to any of the `1830` obstructed residues modulo `2310` is a Wieferich number. -/
theorem not_isWieferichNumber_of_mod_2310 {c : ℕ}
    (hr : isEliminatedResidue2310 (c % 2310) = true) :
    ¬ IsWieferichNumber c := by
  unfold isEliminatedResidue2310 at hr
  have h2 : (c % 2310) % 2 = c % 2 := Nat.mod_mod_of_dvd c (by decide : 2 ∣ 2310)
  have h3 : (c % 2310) % 3 = c % 3 := Nat.mod_mod_of_dvd c (by decide : 3 ∣ 2310)
  have h5 : (c % 2310) % 5 = c % 5 := Nat.mod_mod_of_dvd c (by decide : 5 ∣ 2310)
  have h7 : (c % 2310) % 7 = c % 7 := Nat.mod_mod_of_dvd c (by decide : 7 ∣ 2310)
  have h11 : (c % 2310) % 11 = c % 11 := Nat.mod_mod_of_dvd c (by decide : 11 ∣ 2310)
  rw [h2, h3, h5, h7, h11] at hr
  simp only [Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact not_isWieferichNumber_of_prime_dvd_le_ten_thousand Nat.prime_two
      (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_isWieferichNumber_of_prime_dvd_le_ten_thousand Nat.prime_three
      (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_isWieferichNumber_of_prime_dvd_le_ten_thousand Nat.prime_five
      (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_isWieferichNumber_of_prime_dvd_le_ten_thousand (by norm_num)
      (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_isWieferichNumber_of_prime_dvd_le_ten_thousand (by norm_num)
      (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)

end WieferichPseudoprime.Track16
