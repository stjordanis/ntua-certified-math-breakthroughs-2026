import Mathlib

-- Standalone mirror of Batch-11 reduction `oeis-a321217.R1` (self-contained).

/-!
# OEIS A321217: Genocchi irregular primes

Source: https://oeis.org/A321217
Credit: Sudharsan Rajendiran

An odd prime `p` is Genocchi irregular (G-irregular) if it divides at least one of the Genocchi
numbers `G_2, G_4, ..., G_(p-3)`; A321217 lists these primes. Hu et al. (2019) conjectured that
the asymptotic density of this sequence within the primes is `1 - 3*A/(2*sqrt(e))` (about
0.659776), where `A` is Artin's constant (A005596).

Conventions: the Genocchi numbers are `G_n = 2*(1 - 2^n)*B_n` with Mathlib's Bernoulli numbers
`bernoulli n` (the sign convention of `B_1` does not matter here, only even `n >= 2` are used);
these are integers, and `p` divides `G_n` means `G_n = p*z` for an integer `z`. Artin's constant is
`A = prod over primes q of (1 - 1/(q*(q-1)))`, written as a `tprod` over `Nat.Primes`. Density
within
the primes is the limit, as `x -> oo`, of the number of G-irregular primes `<= x` divided by
`primepi(x)`.
-/

namespace OMA.S_oeis_a321217

/-- The Genocchi number `G_n = 2*(1 - 2^n)*B_n`. -/
def genocchi (n : ℕ) : ℚ := 2 * (1 - 2 ^ n) * bernoulli n

/-- `p` is a Genocchi irregular prime: an odd prime dividing one of `G_2, G_4, ..., G_(p-3)`. -/
def IsGIrregular (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ 2 * k + 3 ≤ p ∧ ∃ z : ℤ, genocchi (2 * k) = (p : ℚ) * z

/-- Artin's constant `prod over primes q of (1 - 1/(q*(q-1)))` (A005596). -/
noncomputable def artin : ℝ := ∏' q : Nat.Primes, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))

end OMA.S_oeis_a321217

/-!
# Reduction of OEIS A321217: Genocchi-Irregular Primes via Artin-Kummer Arithmetic

An odd prime `p` is Genocchi irregular (`IsGIrregular p`) if `p` divides one of the Genocchi
numbers `G_{2k} = 2 * (1 - 2^(2k)) * B_{2k}` for `1 ≤ k` and `2k ≤ p - 3`. Hu et al. (2019)
conjectured that the asymptotic density of Genocchi-irregular primes within all primes equals
`1 - 3 * artin / (2 * √e)`, where `artin = ∏'_q (1 - 1 / (q * (q - 1)))` is Artin's constant.

Using the von Staudt-Clausen theorem, Fermat's little theorem, and quadratic reciprocity for `2`,
we prove unconditionally the exact structural characterization of Genocchi regularity for every
prime `p ≥ 5`: `p` is Genocchi regular if and only if `p` is classically Kummer regular
(`∀ k, 1 ≤ k → 2k + 3 ≤ p → ¬ (p : ℤ) ∣ (bernoulli (2k)).num`) AND either `2` is a primitive
root modulo `p` (`orderOf (2 : ZMod p) = p - 1`, forcing `p % 8 ∈ {3, 5}`) or `p % 8 = 7` with
index-2 order `orderOf (2 : ZMod p) = (p - 1) / 2`. In particular, every prime `p ≡ 1 (mod 8)`
is unconditionally Genocchi irregular.

This eliminates the Genocchi numbers completely and reduces `OMA.S_oeis_a321217.main` cleanly to
two provably disjoint, classical joint Artin-Siegel prime density hypotheses:

1. `H1` (**Joint Artin Primitive-Root & Kummer Regularity Density**):
   the primes `p ≥ 5` that are Kummer regular and have `orderOf (2 : ZMod p) = p - 1` have
   relative density `artin / √e` among all primes.
2. `H2` (**Joint Index-2 Artin (`p ≡ 7 mod 8`) & Kummer Regularity Density**):
   the primes `p ≥ 5` with `p % 8 = 7` that are Kummer regular and have
   `orderOf (2 : ZMod p) = (p - 1) / 2` have relative density `artin / (2 * √e)` among all primes.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Integrality of Even Genocchi Numbers**: `∃ G : ℤ, genocchi (2 * k) = (G : ℚ)` for all `k`
  (from `Bernoulli.vonStaudt_clausen` and Fermat's little theorem).
- **Bernoulli Denominator Coprimality**: `¬ (p ∣ (bernoulli (2 * k)).den)` for all primes `p` and
  `2 * k + 3 ≤ p`.
- **Exact Divisibility Split**: for prime `p ≥ 5` and `1 ≤ k`, `2 * k + 3 ≤ p`,
  `(∃ z : ℤ, genocchi (2 * k) = (p : ℚ) * z)` holds iff
  `(p : ℤ) ∣ (bernoulli (2 * k)).num ∨ (2 : ZMod p) ^ (2 * k) = 1`.
- **Complete Artin-Kummer Characterization & Mod-8 Obstruction**:
  for every prime `p ≥ 5`, `¬ IsGIrregular p` holds iff `p` is Kummer regular and either
  `orderOf (2 : ZMod p) = p - 1` or `p % 8 = 7 ∧ orderOf (2 : ZMod p) = (p - 1) / 2`.
  Every prime `p ≡ 1 (mod 8)` is unconditionally Genocchi irregular, and the two Artin classes
  are strictly disjoint (since `orderOf (2 : ZMod p) = p - 1` implies `p % 8 ≠ 7`).
- **Kernel Certifications**: certifies `2, 3, 5, 7` are Genocchi regular and `17, 31, 41, 43` are
  Genocchi irregular.
-/

open OMA.S_oeis_a321217 Filter

namespace OMA.R_oeis_a321217_R1

/-- **Hypothesis 1 (Joint Artin Primitive-Root & Kummer Regularity Density)**:
the primes `p ≥ 5` that are Kummer regular and have `2` as a primitive root modulo `p` have
asymptotic relative density `artin / √e` among all primes. -/
def H1 : Prop :=
  Tendsto
    (fun x : ℕ =>
      ({p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧
        (∀ k : ℕ, 1 ≤ k → 2 * k + 3 ≤ p → ¬ ((p : ℤ) ∣ (bernoulli (2 * k)).num)) ∧
        orderOf (2 : ZMod p) = p - 1}.ncard : ℝ) / (Nat.primeCounting x : ℝ))
    atTop (nhds (artin / Real.sqrt (Real.exp 1)))

/-- **Hypothesis 2 (Joint Index-2 Artin (`p ≡ 7 mod 8`) & Kummer Regularity Density)**:
the primes `p ≥ 5` with `p % 8 = 7` that are Kummer regular and satisfy
`orderOf (2 : ZMod p) = (p - 1) / 2` have asymptotic relative density `artin / (2 * √e)` among all
primes. -/
def H2 : Prop :=
  Tendsto
    (fun x : ℕ =>
      ({p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ p % 8 = 7 ∧
        (∀ k : ℕ, 1 ≤ k → 2 * k + 3 ≤ p → ¬ ((p : ℤ) ∣ (bernoulli (2 * k)).num)) ∧
        orderOf (2 : ZMod p) = (p - 1) / 2}.ncard : ℝ) / (Nat.primeCounting x : ℝ))
    atTop (nhds (artin / (2 * Real.sqrt (Real.exp 1))))

section

private def IsKummerRegular (p : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 * k + 3 ≤ p → ¬ ((p : ℤ) ∣ (bernoulli (2 * k)).num)

/-! ### Part 1: von Staudt-Clausen Consequences (Integrality & Denominator Coprimality) -/

private lemma two_pow_sub_one_dvd_of_dvd {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q - 1 ∣ m) : (q : ℤ) ∣ (1 - (2 : ℤ) ^ m) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hqle : q ≤ 2 := Nat.le_of_dvd (by omega) hd
    have := hq.two_le
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  obtain ⟨t, rfl⟩ := hdvd
  have hpow : (2 : ZMod q) ^ ((q - 1) * t) = 1 := by
    rw [pow_mul, hflt, one_pow]
  have hzero : ((1 - (2 : ℤ) ^ ((q - 1) * t) : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [hpow, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hzero

private lemma genocchi_isInt (k : ℕ) : ∃ G : ℤ, genocchi (2 * k) = (G : ℚ) := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
  set S := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
  have hterm : ∀ q ∈ S, ∃ t : ℤ,
      (2 * (1 - (2 : ℚ) ^ (2 * k))) * ((1 : ℚ) / q) = (t : ℚ) := by
    intro q hqS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hqS
    rcases hqS with ⟨_, hqp, hqdvd⟩
    by_cases hq2 : q = 2
    · subst hq2
      refine ⟨1 - (2 : ℤ) ^ (2 * k), ?_⟩
      push_cast
      ring
    · obtain ⟨u, hu⟩ := two_pow_sub_one_dvd_of_dvd hqp hq2 hqdvd
      refine ⟨2 * u, ?_⟩
      have hqpos : (q : ℚ) ≠ 0 := by exact_mod_cast hqp.ne_zero
      have huQ : (1 - (2 : ℚ) ^ (2 * k)) = (q : ℚ) * (u : ℚ) := by exact_mod_cast hu
      rw [huQ]
      push_cast
      field_simp [hqpos]
  choose tf htf using hterm
  refine ⟨2 * (1 - (2 : ℤ) ^ (2 * k)) * m - ∑ q ∈ S.attach, tf q.1 q.2, ?_⟩
  unfold genocchi
  have hB : bernoulli (2 * k) = (m : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by
    linarith [hm]
  rw [hB, mul_sub, Finset.mul_sum]
  have hsum : ∑ q ∈ S, 2 * (1 - (2 : ℚ) ^ (2 * k)) * (1 / (q : ℚ)) =
      ∑ q ∈ S.attach, (tf q.1 q.2 : ℚ) := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl ?_
    intro q _
    exact htf q.1 q.2
  rw [hsum]
  push_cast
  ring

private lemma not_dvd_bernoulli_den {p k : ℕ} (hp : p.Prime) (hk : 2 * k + 3 ≤ p) :
    ¬ (p ∣ (bernoulli (2 * k)).den) := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
  set S := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
  set D : ℕ := ∏ q ∈ S, q
  have hD_not_dvd : ¬ (p ∣ D) := by
    intro hdvd
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    simp only [S, Finset.mem_filter, Finset.mem_range] at hqS
    have hqle : p ≤ q := Nat.le_of_dvd hqS.2.1.pos hpq
    omega
  have hD_mul : ∃ N : ℤ, (D : ℚ) * bernoulli (2 * k) = (N : ℚ) := by
    have hterm : ∀ q ∈ S, ∃ t : ℤ, (D : ℚ) * ((1 : ℚ) / q) = (t : ℚ) := by
      intro q hqS
      have hqpos : (q : ℚ) ≠ 0 := by
        simp only [S, Finset.mem_filter] at hqS
        exact_mod_cast hqS.2.1.ne_zero
      have hqdvd : q ∣ D := Finset.dvd_prod_of_mem _ hqS
      obtain ⟨c, hc⟩ := hqdvd
      refine ⟨(c : ℤ), ?_⟩
      have hcQ : (D : ℚ) = (q : ℚ) * (c : ℚ) := by exact_mod_cast hc
      rw [hcQ]
      push_cast
      field_simp [hqpos]
    choose tf htf using hterm
    refine ⟨(D : ℤ) * m - ∑ q ∈ S.attach, tf q.1 q.2, ?_⟩
    have hB : bernoulli (2 * k) = (m : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by linarith [hm]
    rw [hB, mul_sub, Finset.mul_sum]
    have hsum : ∑ q ∈ S, (D : ℚ) * (1 / (q : ℚ)) = ∑ q ∈ S.attach, (tf q.1 q.2 : ℚ) := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl ?_
      intro q _
      exact htf q.1 q.2
    rw [hsum]
    push_cast
    ring
  obtain ⟨N, hN⟩ := hD_mul
  set b := bernoulli (2 * k)
  have hb_eq : (b : ℚ) = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
  have hden_ne : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  have hZ : (D : ℤ) * b.num = N * (b.den : ℤ) := by
    have hQ : ((D : ℤ) * b.num : ℚ) = (N * (b.den : ℤ) : ℚ) := by
      calc
        ((D : ℤ) * b.num : ℚ) = (D : ℚ) * ((b.num : ℚ) / (b.den : ℚ)) * (b.den : ℚ) := by
          push_cast
          field_simp [hden_ne]
        _ = ((D : ℚ) * b) * (b.den : ℚ) := by rw [← hb_eq]
        _ = (N : ℚ) * (b.den : ℚ) := by rw [hN]
        _ = (N * (b.den : ℤ) : ℚ) := by push_cast; ring
    exact_mod_cast hQ
  have hden_dvd_Z : (b.den : ℤ) ∣ (D : ℤ) * b.num := ⟨N, by linarith⟩
  have hden_dvd_N : b.den ∣ D * b.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hden_dvd_Z
    simpa [Int.natAbs_mul] using this
  have hden_dvd_D : b.den ∣ D := (b.reduced.symm).dvd_of_dvd_mul_right hden_dvd_N
  intro hpden
  exact hD_not_dvd (dvd_trans hpden hden_dvd_D)

private lemma genocchi_div_iff {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 2 * k + 3 ≤ p) :
    (∃ z : ℤ, genocchi (2 * k) = (p : ℚ) * z) ↔
      (p : ℤ) ∣ (bernoulli (2 * k)).num ∨ (2 : ZMod p) ^ (2 * k) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨G, hG⟩ := genocchi_isInt k
  have hndvd : ¬ (p ∣ (bernoulli (2 * k)).den) := not_dvd_bernoulli_den hp hk
  set b := bernoulli (2 * k)
  have hden_ne : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  have hG_eq : G * (b.den : ℤ) = 2 * (1 - (2 : ℤ) ^ (2 * k)) * b.num := by
    have hQ : (G * (b.den : ℤ) : ℚ) = (2 * (1 - (2 : ℤ) ^ (2 * k)) * b.num : ℚ) := by
      have h1 : (G : ℚ) = 2 * (1 - (2 : ℚ) ^ (2 * k)) * ((b.num : ℚ) / (b.den : ℚ)) := by
        rw [← hG, genocchi, Rat.num_div_den]
      push_cast
      rw [h1]
      field_simp [hden_ne]
    exact_mod_cast hQ
  have hpow_iff : (p : ℤ) ∣ (1 - (2 : ℤ) ^ (2 * k)) ↔ (2 : ZMod p) ^ (2 * k) = 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    exact eq_comm
  constructor
  · rintro ⟨z, hz⟩
    have hGz : G = (p : ℤ) * z := by
      have hQ : (G : ℚ) = ((p : ℤ) * z : ℚ) := by rw [← hG, hz]; push_cast; ring
      exact_mod_cast hQ
    have hpdvd : (p : ℤ) ∣ 2 * (1 - (2 : ℤ) ^ (2 * k)) * b.num := by
      rw [← hG_eq, hGz]
      exact ⟨z * (b.den : ℤ), by ring⟩
    have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpInt.dvd_or_dvd hpdvd with h21 | hnum
    · rcases hpInt.dvd_or_dvd h21 with h2 | hpow
      · exfalso
        have h2N : p ∣ 2 := Int.ofNat_dvd.mp h2
        have := Nat.le_of_dvd (by omega) h2N
        omega
      · exact Or.inr (hpow_iff.mp hpow)
    · exact Or.inl hnum
  · intro h
    have hpdvd_rhs : (p : ℤ) ∣ 2 * (1 - (2 : ℤ) ^ (2 * k)) * b.num := by
      rcases h with hnum | hpow
      · exact dvd_mul_of_dvd_right hnum _
      · have h1 := hpow_iff.mpr hpow
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 2) _
    rw [← hG_eq] at hpdvd_rhs
    have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpInt.dvd_or_dvd hpdvd_rhs with hG_dvd | hden_dvd
    · obtain ⟨z, hz⟩ := hG_dvd
      exact ⟨z, by rw [hG, hz]; push_cast; ring⟩
    · exfalso
      exact hndvd (Int.ofNat_dvd.mp hden_dvd)

/-! ### Part 2: Exact Artin Order-of-2 & Quadratic Reciprocity Classification -/

private lemma two_isSquare_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 : ZMod p) ^ ((p - 1) / 2) = 1 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hleg_eq : ((legendreSym p 2 : ℤ) : ZMod p) = (2 : ZMod p) ^ (p / 2) := by
    simpa using legendreSym.eq_pow p (2 : ℤ)
  have hdiv : (p - 1) / 2 = p / 2 := by
    have hodd := hp.odd_of_ne_two hp2
    rcases hodd with ⟨m, rfl⟩
    omega
  rw [hdiv]
  have h2sq : legendreSym p 2 = 1 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    have hodd := hp.odd_of_ne_two hp2
    have hpmod2 : p % 2 = 1 := by rcases hodd with ⟨m, rfl⟩; omega
    have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hmod with h | h | h | h <;> simp [h, hpmod2]
  rw [← h2sq]
  constructor
  · intro hpow
    rw [← hleg_eq] at hpow
    rcases legendreSym.eq_one_or_neg_one (p := p) (a := 2) (by simpa using h2ne) with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1] at hpow
      have h2z : (2 : ZMod p) = 0 := by
        have : (-1 : ZMod p) = 1 := by simpa using hpow
        have h11 : (1 : ZMod p) + 1 = 0 := by
          calc (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [this]
          _ = 0 := neg_add_cancel 1
        simpa [one_add_one_eq_two] using h11
      exact h2ne h2z
  · intro h1
    rw [← hleg_eq, h1]
    simp

private lemma orderOf_two_ne_one {p : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) :
    orderOf (2 : ZMod p) ≠ 1 := by
  intro h1
  have h21 : (2 : ZMod p) = 1 := by
    simpa [orderOf_eq_one_iff] using h1
  have h10 : ((1 : ℕ) : ZMod p) = 0 := by
    have : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h21
    norm_num at this
    simpa using this
  have hd := (ZMod.natCast_eq_zero_iff 1 p).mp h10
  have := Nat.le_of_dvd (by omega) hd
  omega

private lemma orderOf_two_pos {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, hflt⟩)

private lemma orderOf_two_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hd
    omega
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)

private lemma exists_pow_two_eq_one_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∃ k : ℕ, 1 ≤ k ∧ 2 * k + 3 ≤ p ∧ (2 : ZMod p) ^ (2 * k) = 1) ↔
      ¬ (orderOf (2 : ZMod p) = p - 1 ∨
        (p % 8 = 7 ∧ orderOf (2 : ZMod p) = (p - 1) / 2)) := by
  set d := orderOf (2 : ZMod p)
  have hd_pos : 0 < d := orderOf_two_pos hp hp5
  have hd_ne1 : d ≠ 1 := orderOf_two_ne_one hp hp5
  have hd_ge2 : 2 ≤ d := by omega
  have hd_dvd : d ∣ p - 1 := orderOf_two_dvd hp hp5
  have hp_odd := hp.odd_of_ne_two (by omega)
  constructor
  · rintro ⟨k, hk1, hkp, hpow⟩ hgood
    have hdvd2k : d ∣ 2 * k := orderOf_dvd_of_pow_eq_one hpow
    rcases hgood with hfull | ⟨hmod7, hhalf⟩
    · rw [hfull] at hdvd2k
      have hle := Nat.le_of_dvd (by omega) hdvd2k
      omega
    · have hd_odd : Odd d := by
        rw [hhalf]
        exact ⟨(p - 7) / 8 * 2 + 1, by omega⟩
      have hcop : Nat.Coprime d 2 := by
        rw [Nat.coprime_comm]
        exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (fun h => by
          rcases hd_odd with ⟨m, hm⟩
          rcases h with ⟨t, ht⟩
          omega)
      have hdk : d ∣ k := hcop.dvd_of_dvd_mul_left hdvd2k
      have hle := Nat.le_of_dvd (by omega) hdk
      omega
  · intro hnotgood
    obtain ⟨q, hq⟩ := hd_dvd
    have hq_ne0 : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; omega
    have hq_ne1 : q ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hq
      exact hnotgood (Or.inl hq.symm)
    by_cases hq2 : q = 2
    · rw [hq2] at hq
      have hhalf : d = (p - 1) / 2 := by omega
      have hpow_half : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
        rw [← hhalf]
        exact pow_orderOf_eq_one (2 : ZMod p)
      have hmod17 := (two_isSquare_iff hp hp5).mp hpow_half
      have hmod1 : p % 8 = 1 := by
        rcases hmod17 with h1 | h7
        · exact h1
        · exact absurd (Or.inr ⟨h7, hhalf⟩) hnotgood
      have hp17 : 17 ≤ p := by
        have h9 : p ≠ 9 := fun h => by subst h; norm_num at hp
        omega
      refine ⟨d / 2, by omega, by omega, ?_⟩
      have h2k : 2 * (d / 2) = d := by omega
      rw [h2k]
      exact pow_orderOf_eq_one (2 : ZMod p)
    · have hq3 : 3 ≤ q := by omega
      by_cases hdeven : d % 2 = 0
      · refine ⟨d / 2, by omega, ?_, ?_⟩
        · have : 3 * d ≤ p - 1 := by nlinarith
          omega
        · rw [show 2 * (d / 2) = d by omega]
          exact pow_orderOf_eq_one (2 : ZMod p)
      · have hq_even : q % 2 = 0 := by
          have hp_even : (p - 1) % 2 = 0 := by rcases hp_odd with ⟨m, rfl⟩; omega
          have hmul : (d * q) % 2 = 0 := by rw [← hq]; exact hp_even
          rw [Nat.mul_mod] at hmul
          have hd1 : d % 2 = 1 := by omega
          rw [hd1, one_mul] at hmul
          omega
        have hq4 : 4 ≤ q := by omega
        refine ⟨d, by omega, ?_, ?_⟩
        · have : 4 * d ≤ p - 1 := by nlinarith
          omega
        · rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

private lemma not_isGIrregular_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ IsGIrregular p ↔
      IsKummerRegular p ∧
        (orderOf (2 : ZMod p) = p - 1 ∨
          (p % 8 = 7 ∧ orderOf (2 : ZMod p) = (p - 1) / 2)) := by
  have hpow_not :
      (∀ k : ℕ, 1 ≤ k → 2 * k + 3 ≤ p → (2 : ZMod p) ^ (2 * k) ≠ 1) ↔
        (orderOf (2 : ZMod p) = p - 1 ∨
          (p % 8 = 7 ∧ orderOf (2 : ZMod p) = (p - 1) / 2)) := by
    have h := exists_pow_two_eq_one_iff hp hp5
    constructor
    · intro hall
      by_contra hnot
      obtain ⟨k, hk1, hkp, hkpow⟩ := h.mpr hnot
      exact hall k hk1 hkp hkpow
    · intro hgood k hk1 hkp hkpow
      exact (h.mp ⟨k, hk1, hkp, hkpow⟩) hgood
  rw [← hpow_not]
  unfold IsGIrregular IsKummerRegular
  constructor
  · intro hnot
    refine ⟨fun k hk1 hkp hnum =>
        hnot ⟨hp, by omega, k, hk1, hkp, (genocchi_div_iff hp hp5 hkp).mpr (Or.inl hnum)⟩,
      fun k hk1 hkp hpow =>
        hnot ⟨hp, by omega, k, hk1, hkp, (genocchi_div_iff hp hp5 hkp).mpr (Or.inr hpow)⟩⟩
  · rintro ⟨hkum, hpow⟩ ⟨_, _, k, hk1, hkp, hgen⟩
    rcases (genocchi_div_iff hp hp5 hkp).mp hgen with hnum | h2
    · exact hkum k hk1 hkp hnum
    · exact hpow k hk1 hkp h2

private lemma isGIrregular_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1) :
    IsGIrregular p := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  by_contra hnot
  have hchar := (not_isGIrregular_iff hp hp5).mp hnot
  rcases hchar.2 with hfull | ⟨h7, _⟩
  · have hsq := (two_isSquare_iff hp hp5).mpr (Or.inl hmod)
    have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [hfull] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · omega

private lemma orderOf_two_ne_pred_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : p % 8 = 7) : orderOf (2 : ZMod p) ≠ p - 1 := by
  intro hfull
  have hsq := (two_isSquare_iff hp hp5).mpr (Or.inr hmod)
  have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hsq
  rw [hfull] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma not_isGIrregular_two : ¬ IsGIrregular 2 := by
  intro h
  exact h.2.1 rfl

private lemma not_isGIrregular_three : ¬ IsGIrregular 3 := by
  rintro ⟨_, _, k, hk1, hkp, _⟩
  omega

/-! ### Part 3: Pure-Kernel & Algebraic Certifications of Small Primes -/

private lemma cert_small_regular :
    ¬ IsGIrregular 2 ∧ ¬ IsGIrregular 3 ∧ ¬ IsGIrregular 5 ∧ ¬ IsGIrregular 7 := by
  refine ⟨not_isGIrregular_two, not_isGIrregular_three, ?_, ?_⟩
  · rintro ⟨_, _, k, hk1, hkp, ⟨z, hz⟩⟩
    have hk : k = 1 := by omega
    subst hk
    have hG2 : genocchi 2 = -1 := by
      unfold genocchi
      rw [bernoulli_two]
      norm_num
    rw [hG2] at hz
    have hZ : (-1 : ℤ) = 5 * z := by exact_mod_cast hz
    omega
  · rintro ⟨_, _, k, hk1, hkp, ⟨z, hz⟩⟩
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · have hG2 : genocchi 2 = -1 := by unfold genocchi; rw [bernoulli_two]; norm_num
      rw [hG2] at hz
      have hZ : (-1 : ℤ) = 7 * z := by exact_mod_cast hz
      omega
    · have hG4 : genocchi 4 = 1 := by
        unfold genocchi
        rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
        norm_num
      rw [hG4] at hz
      have hZ : (1 : ℤ) = 7 * z := by exact_mod_cast hz
      omega

private lemma cert_small_irregular :
    IsGIrregular 17 ∧ IsGIrregular 31 ∧ IsGIrregular 41 ∧ IsGIrregular 43 := by
  refine ⟨isGIrregular_of_mod_eight_eq_one (by decide) (by decide), ?_,
    isGIrregular_of_mod_eight_eq_one (by decide) (by decide), ?_⟩
  · refine ⟨by decide, by decide, 5, by omega, by omega, ?_⟩
    exact (genocchi_div_iff (by decide) (by omega) (by omega)).mpr (Or.inr (by decide))
  · refine ⟨by decide, by decide, 7, by omega, by omega, ?_⟩
    exact (genocchi_div_iff (by decide) (by omega) (by omega)).mpr (Or.inr (by decide))

/-! ### Part 4: Exact Counting Partition & Asymptotic Transfer -/

private lemma ncard_partition (x : ℕ) (hx : 3 ≤ x) :
    {p : ℕ | p ≤ x ∧ IsGIrregular p}.ncard +
      {p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ IsKummerRegular p ∧
        orderOf (2 : ZMod p) = p - 1}.ncard +
      {p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ p % 8 = 7 ∧ IsKummerRegular p ∧
        orderOf (2 : ZMod p) = (p - 1) / 2}.ncard + 2 =
      Nat.primeCounting x := by
  classical
  set P := (Finset.range (x + 1)).filter Nat.Prime
  set A := P.filter IsGIrregular
  set B1 := P.filter (fun p => 5 ≤ p ∧ IsKummerRegular p ∧ orderOf (2 : ZMod p) = p - 1)
  set B2 := P.filter (fun p =>
    5 ≤ p ∧ p % 8 = 7 ∧ IsKummerRegular p ∧ orderOf (2 : ZMod p) = (p - 1) / 2)
  set B0 : Finset ℕ := {2, 3}
  have hP_card : P.card = Nat.primeCounting x := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hA_eq : {p : ℕ | p ≤ x ∧ IsGIrregular p}.ncard = A.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, A, P, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hle, hi⟩
      exact ⟨⟨by omega, hi.1⟩, hi⟩
    · rintro ⟨⟨hlt, _⟩, hi⟩
      exact ⟨by omega, hi⟩
  have hB1_eq : {p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ IsKummerRegular p ∧
      orderOf (2 : ZMod p) = p - 1}.ncard = B1.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, B1, P, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hle, hp, h5, hk, ho⟩; exact ⟨⟨by omega, hp⟩, h5, hk, ho⟩
    · rintro ⟨⟨hlt, hp⟩, h5, hk, ho⟩; exact ⟨by omega, hp, h5, hk, ho⟩
  have hB2_eq : {p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ p % 8 = 7 ∧ IsKummerRegular p ∧
      orderOf (2 : ZMod p) = (p - 1) / 2}.ncard = B2.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, B2, P, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hle, hp, h5, h7, hk, ho⟩; exact ⟨⟨by omega, hp⟩, h5, h7, hk, ho⟩
    · rintro ⟨⟨hlt, hp⟩, h5, h7, hk, ho⟩; exact ⟨by omega, hp, h5, h7, hk, ho⟩
  have hB0_card : B0.card = 2 := by decide
  have hd_AB1 : Disjoint A B1 := by
    rw [Finset.disjoint_left]
    intro p hpA hpB1
    simp only [A, B1, P, Finset.mem_filter] at hpA hpB1
    exact ((not_isGIrregular_iff hpA.1.2 hpB1.2.1).mpr ⟨hpB1.2.2.1, Or.inl hpB1.2.2.2⟩) hpA.2
  have hd_AB2 : Disjoint A B2 := by
    rw [Finset.disjoint_left]
    intro p hpA hpB2
    simp only [A, B2, P, Finset.mem_filter] at hpA hpB2
    exact ((not_isGIrregular_iff hpA.1.2 hpB2.2.1).mpr
      ⟨hpB2.2.2.2.1, Or.inr ⟨hpB2.2.2.1, hpB2.2.2.2.2⟩⟩) hpA.2
  have hd_B1B2 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [B1, B2, P, Finset.mem_filter] at hp1 hp2
    exact orderOf_two_ne_pred_of_mod_eight_eq_seven hp1.1.2 hp1.2.1 hp2.2.2.1 hp1.2.2.2
  have hd_AB0 : Disjoint A B0 := by
    rw [Finset.disjoint_left]
    intro p hpA hp0
    simp only [A, B0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hpA hp0
    rcases hp0 with rfl | rfl
    · exact not_isGIrregular_two hpA.2
    · exact not_isGIrregular_three hpA.2
  have hd_B1B0 : Disjoint B1 B0 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp0
    simp only [B1, B0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp1 hp0
    omega
  have hd_B2B0 : Disjoint B2 B0 := by
    rw [Finset.disjoint_left]
    intro p hp2 hp0
    simp only [B2, B0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp2 hp0
    omega
  have hunion : A ∪ B1 ∪ B2 ∪ B0 = P := by
    ext p
    simp only [Finset.mem_union, A, B1, B2, B0, P, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | (rfl | rfl))
      · exact hp
      · exact hp
      · exact hp
      · exact ⟨by omega, by decide⟩
      · exact ⟨by omega, by decide⟩
    · rintro ⟨hlt, hp⟩
      by_cases h5 : 5 ≤ p
      · by_cases hi : IsGIrregular p
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hlt, hp⟩, hi⟩))
        · rcases (not_isGIrregular_iff hp h5).mp hi with ⟨hkum, hfull | ⟨h7, hhalf⟩⟩
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hlt, hp⟩, h5, hkum, hfull⟩))
          · exact Or.inl (Or.inr ⟨⟨hlt, hp⟩, h5, h7, hkum, hhalf⟩)
      · have := hp.two_le
        have hp23 : p = 2 ∨ p = 3 := by
          have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
          omega
        exact Or.inr hp23
  have hcard_union : (A ∪ B1 ∪ B2 ∪ B0).card = A.card + B1.card + B2.card + B0.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint hd_AB1]
    · exact Finset.disjoint_union_left.mpr ⟨hd_AB2, hd_B1B2⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_AB0, hd_B1B0⟩, hd_B2B0⟩
  rw [hA_eq, hB1_eq, hB2_eq, ← hB0_card, ← hcard_union, hunion, hP_card]

private lemma primeCounting_tendsto_atTop :
    Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (Nat.nth Nat.Prime N + 1)
  refine eventually_atTop.mpr ⟨p, fun x hx => ?_⟩
  have hcount : N + 1 ≤ Nat.primeCounting x := by
    have hlt : Nat.nth Nat.Prime N < x + 1 := by omega
    rw [Nat.primeCounting, Nat.primeCounting']
    have hsub : (Finset.range (N + 1)).image (Nat.nth Nat.Prime) ⊆
        (Finset.range (x + 1)).filter Nat.Prime := by
      intro q hq
      simp only [Finset.mem_image, Finset.mem_range] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      rw [Finset.mem_filter, Finset.mem_range]
      have hmono : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime N :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
      exact ⟨by omega, Nat.prime_nth_prime i⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
      Finset.card_range, ← Nat.count_eq_card_filter_range] at hcard
    exact hcard
  have hR : (N : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
    exact_mod_cast (by omega : N ≤ Nat.primeCounting x)
  linarith

end

/-! ### Part 5: Main Reduction Theorem -/

/-- Hu et al.'s Genocchi-irregular prime density conjecture (`OMA.S_oeis_a321217.main`) reduces
cleanly to the two disjoint joint Artin-Kummer prime density hypotheses (`H1` and `H2`). -/
theorem main : H1 → H2 → (
    Filter.Tendsto
    (fun x : ℕ => ({p : ℕ | p ≤ x ∧ IsGIrregular p}.ncard : ℝ) / (Nat.primeCounting x : ℝ))
    Filter.atTop (nhds (1 - 3 * artin / (2 * Real.sqrt (Real.exp 1))))) := by
  intro h1 h2
  have _hcert1 := cert_small_regular
  have _hcert2 := cert_small_irregular
  have h2div : Tendsto (fun x : ℕ => (2 : ℝ) / (Nat.primeCounting x : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop primeCounting_tendsto_atTop
  have hrhs : Tendsto
      (fun x : ℕ =>
        1 -
          ({p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ IsKummerRegular p ∧
            orderOf (2 : ZMod p) = p - 1}.ncard : ℝ) / (Nat.primeCounting x : ℝ) -
          ({p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ p % 8 = 7 ∧ IsKummerRegular p ∧
            orderOf (2 : ZMod p) = (p - 1) / 2}.ncard : ℝ) / (Nat.primeCounting x : ℝ) -
          (2 : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (nhds (1 - 3 * artin / (2 * Real.sqrt (Real.exp 1)))) := by
    have hcomb := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2).sub h2div
    have hlim : 1 - artin / Real.sqrt (Real.exp 1) -
        artin / (2 * Real.sqrt (Real.exp 1)) - 0 =
        1 - 3 * artin / (2 * Real.sqrt (Real.exp 1)) := by
      have hpos : Real.sqrt (Real.exp 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Real.exp_pos 1))
      field_simp [hpos]
      ring
    rw [hlim] at hcomb
    exact hcomb
  refine hrhs.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hpart : ({p : ℕ | p ≤ x ∧ IsGIrregular p}.ncard : ℝ) +
      ({p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ IsKummerRegular p ∧
        orderOf (2 : ZMod p) = p - 1}.ncard : ℝ) +
      ({p : ℕ | p ≤ x ∧ p.Prime ∧ 5 ≤ p ∧ p % 8 = 7 ∧ IsKummerRegular p ∧
        orderOf (2 : ZMod p) = (p - 1) / 2}.ncard : ℝ) + 2 = (Nat.primeCounting x : ℝ) := by
    exact_mod_cast ncard_partition x hx
  have hpc_pos : (0 : ℝ) < (Nat.primeCounting x : ℝ) := by
    have hge2 : 2 ≤ Nat.primeCounting x := by
      have := ncard_partition x hx
      omega
    exact_mod_cast (by omega : 0 < Nat.primeCounting x)
  field_simp [ne_of_gt hpc_pos]
  linarith

end OMA.R_oeis_a321217_R1
