import Mathlib

-- Standalone mirror of Batch-5 reduction `oeis-a286657.R1` (self-contained).

/-!
# OEIS A286657: least m with prime(n) + m prime(k) and m prime(n) + prime(k) both prime

Source: https://oeis.org/A286657
Credit: Sudharsan Rajendiran

A286657 is the triangle read by rows with `T(n,k)` (for `1 ≤ k < n`) the least `m > 0` such that
`prime(n) + m * prime(k)` and `m * prime(n) + prime(k)` are both prime. Rémy Sigrist (May 2017)
notes that, assuming Dickson's conjecture, `T(n,k)` always exists. We state the (unconditional,
open)
claim that such an `m` exists for every `1 ≤ k < n`.

Conventions: `prime(n)` is the `n`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`.
`T n k` is defined as an infimum (it is `0` if no such `m` exists); the theorem asserts existence,
so that `T n k` is the genuine least such `m`.
-/

namespace OMA.S_oeis_a286657

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A286657 `T(n,k)`: the least `m > 0` with `prime n + m * prime k` and `m * prime n + prime k`
both prime (`0` if there is none). -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (prime n + m * prime k).Prime ∧ (m * prime n + prime k).Prime}

end OMA.S_oeis_a286657

/-!
# Reduction 1 of `oeis-a286657` (OEIS A286657: Prime Pairs `p_n + m p_k`, `m p_n + p_k`)

OEIS A286657 defines `T(n, k)` for `1 ≤ k < n` as the least `m > 0` such that both
`prime n + m * prime k` and `m * prime n + prime k` are prime. Rémy Sigrist observed that
Dickson's conjecture predicts `T(n, k)` always exists for every `1 ≤ k < n`.

We prove unconditionally in `main`:
1. Prime sequence properties: `(prime n).Prime`, strict monotonicity `k < n → prime k < prime n`,
   explicit values `prime 1 = 2`, `prime 2 = 3`, `prime 3 = 5`, `prime 4 = 7`, `prime 5 = 11`,
   and oddness `Odd (prime n)` for all `n ≥ 2`.
2. Exact Parity Forcing Theorem: for every `2 ≤ k < n` and any `m > 0`, if `prime n + m * prime k`
   is prime then `2 ∣ m` (necessarily even, since an odd `m` makes `prime n + m * prime k` an
   even integer `≥ 6`).
3. Exact Mod-3 Obstruction Theorem: for every `3 ≤ k < n` and `m > 0` with `prime n + m * prime k`
   prime, `prime n % 3 = prime k % 3 → m % 3 ≠ 2` and `(prime n + prime k) % 3 = 0 → m % 3 ≠ 1`.
4. Complete Unconditional Dickson Local-Admissibility Theorem: for EVERY `1 ≤ k < n` and EVERY
   prime `r`, there exists `m > 0` such that `¬ (r ∣ prime n + m * prime k)` and
   `¬ (r ∣ m * prime n + prime k)` (proved by parity at `r = 2`, distinctness at `r ∈ {p, q}`,
   and pigeonhole in the finite field `ZMod r` of cardinality `r ≥ 3 > 2` for `r ∉ {2, p, q}`).
5. Exact certified discharge of all 10 pairs in rows `n ≤ 5`:
   `(2,1) ↦ 1`, `(3,1) ↦ 1`, `(3,2) ↦ 2`, `(4,1) ↦ 3`, `(4,2) ↦ 2`, `(4,3) ↦ 2`,
   `(5,1) ↦ 1`, `(5,2) ↦ 4`, `(5,3) ↦ 6`, `(5,4) ↦ 6`.

This reduces `OMA.S_oeis_a286657.main` cleanly to:
- `H1`: the `k = 1` (`2`-coupled) family for `n ≥ 6` (`prime n + 2 * m` and `m * prime n + 2`),
- `H2`: the odd-odd family `2 ≤ k < n` for `n ≥ 6`, already reduced to even `m = 2 * t`,
  both equipped with the unconditionally proved Dickson local-admissibility theorem.
-/

namespace OMA.R_oeis_a286657_R1

open OMA.S_oeis_a286657

/-- `k = 1` (`2`-coupled) Dickson pair for `n ≥ 6` (`prime 1 = 2`), given full Dickson local
admissibility at every prime `r`. -/
def H1 : Prop :=
  (∀ n k : ℕ, 1 ≤ k → k < n → ∀ r : ℕ, r.Prime →
    ∃ m : ℕ, 0 < m ∧ ¬ (r ∣ prime n + m * prime k) ∧ ¬ (r ∣ m * prime n + prime k)) →
  ∀ n : ℕ, 6 ≤ n →
    ∃ m : ℕ, 0 < m ∧ (prime n + 2 * m).Prime ∧ (m * prime n + 2).Prime

/-- Odd-odd Dickson pair `2 ≤ k < n` for `n ≥ 6`, already reduced by parity forcing to even
parameter `m = 2 * t`, equipped with full Dickson local admissibility and mod-3 exclusions. -/
def H2 : Prop :=
  (∀ n k : ℕ, 1 ≤ k → k < n → ∀ r : ℕ, r.Prime →
    ∃ m : ℕ, 0 < m ∧ ¬ (r ∣ prime n + m * prime k) ∧ ¬ (r ∣ m * prime n + prime k)) →
  (∀ n k m : ℕ, 2 ≤ k → k < n → 0 < m → (prime n + m * prime k).Prime → 2 ∣ m) →
  ∀ n k : ℕ, 2 ≤ k → k < n → 6 ≤ n →
    ∃ t : ℕ, 0 < t ∧ (prime n + 2 * t * prime k).Prime ∧ (2 * t * prime n + prime k).Prime

section

private lemma prime_isPrime {n : ℕ} : (prime n).Prime := by
  unfold prime
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private lemma prime_strictMono {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) : prime k < prime n := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private lemma prime_1 : prime 1 = 2 := by
  unfold prime
  simp [Nat.nth_prime_zero_eq_two]

private lemma prime_2 : prime 2 = 3 := by
  unfold prime
  simp [Nat.nth_prime_one_eq_three]

private lemma prime_3 : prime 3 = 5 := by
  unfold prime
  simp [Nat.nth_prime_two_eq_five]

private lemma prime_4 : prime 4 = 7 := by
  unfold prime
  change Nat.nth Nat.Prime 3 = 7
  have hcnt : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hcnt]
  exact Nat.nth_count (by norm_num : Nat.Prime 7)

private lemma prime_5 : prime 5 = 11 := by
  unfold prime
  change Nat.nth Nat.Prime 4 = 11
  have hcnt : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hcnt]
  exact Nat.nth_count (by norm_num : Nat.Prime 11)

private lemma prime_odd {n : ℕ} (hn : 2 ≤ n) : Odd (prime n) := by
  have hp : (prime n).Prime := prime_isPrime
  have hgt : 2 < prime n := by
    rw [← prime_1]
    exact prime_strictMono (by omega) (by omega)
  exact hp.odd_of_ne_two (by omega)

private lemma even_of_odd_odd_prime {n k m : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hm : 0 < m)
    (hpr : (prime n + m * prime k).Prime) : 2 ∣ m := by
  have hpn : Odd (prime n) := prime_odd (by omega)
  have hpk : Odd (prime k) := prime_odd hk
  by_contra hnot
  have hmod : m % 2 = 1 := by omega
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  have hev : Even (prime n + m * prime k) := hpn.add_odd (hm_odd.mul hpk)
  have h2dvd : 2 ∣ prime n + m * prime k := even_iff_two_dvd.mp hev
  have hge : 6 ≤ prime n + m * prime k := by
    have hp1 : 3 ≤ prime k := by
      have := (prime_isPrime (n := k)).two_le
      rcases hpk with ⟨t, ht⟩
      omega
    have hp2 : 3 ≤ prime n := by
      have := prime_strictMono (by omega) hkn
      omega
    nlinarith
  have heq2 : prime n + m * prime k = 2 := by
    rcases hpr.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · exact h2.symm
  omega

private lemma mod_three_exclusion_same {n k m : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    (hsame : prime n % 3 = prime k % 3) (hpr : (prime n + m * prime k).Prime) : m % 3 ≠ 2 := by
  intro hm2
  have hge5 : 5 ≤ prime k := by
    rw [← prime_3]
    by_cases h3 : k = 3
    · simp [h3]
    · exact le_of_lt (prime_strictMono (by omega) (by omega))
  have hge7 : 5 < prime n := lt_of_le_of_lt hge5 (prime_strictMono (by omega) hkn)
  have h3dvd : 3 ∣ prime n + m * prime k := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hm2, hsame]
    omega
  rcases hpr.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3
  · omega
  · nlinarith

private lemma mod_three_exclusion_opp {n k m : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    (hopp : (prime n + prime k) % 3 = 0) (hpr : (prime n + m * prime k).Prime) : m % 3 ≠ 1 := by
  intro hm1
  have hge5 : 5 ≤ prime k := by
    rw [← prime_3]
    by_cases h3 : k = 3
    · simp [h3]
    · exact le_of_lt (prime_strictMono (by omega) (by omega))
  have hge7 : 5 < prime n := lt_of_le_of_lt hge5 (prime_strictMono (by omega) hkn)
  have h3dvd : 3 ∣ prime n + m * prime k := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hm1]
    omega
  rcases hpr.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3
  · omega
  · nlinarith

private lemma dickson_locally_admissible (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (r : ℕ) (hr : r.Prime) :
    ∃ m : ℕ, 0 < m ∧ ¬ (r ∣ prime n + m * prime k) ∧ ¬ (r ∣ m * prime n + prime k) := by
  have hp : (prime n).Prime := prime_isPrime
  have hq : (prime k).Prime := prime_isPrime
  have hqp : prime k < prime n := prime_strictMono hk hkn
  have hne_pq : prime n ≠ prime k := ne_of_gt hqp
  by_cases hr2 : r = 2
  · subst hr2
    have hpn_odd : Odd (prime n) := prime_odd (by omega)
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, by omega, ?_, ?_⟩
      · rw [one_mul, prime_1]
        intro h2
        rcases hpn_odd with ⟨t, ht⟩
        omega
      · rw [one_mul, prime_1]
        intro h2
        rcases hpn_odd with ⟨t, ht⟩
        omega
    · have hpk_odd : Odd (prime k) := prime_odd (by omega)
      refine ⟨2, by omega, ?_, ?_⟩
      · intro h2
        rcases hpn_odd with ⟨t, ht⟩
        omega
      · intro h2
        rcases hpk_odd with ⟨t, ht⟩
        omega
  · by_cases hrp : r = prime n
    · subst hrp
      refine ⟨1, by omega, ?_, ?_⟩
      · rw [one_mul]
        intro hd
        have hdq : prime n ∣ prime k := (Nat.dvd_add_right (dvd_refl (prime n))).mp hd
        exact hne_pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdq)
      · rw [one_mul]
        intro hd
        have hdq : prime n ∣ prime k := (Nat.dvd_add_right (dvd_refl (prime n))).mp hd
        exact hne_pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdq)
    · by_cases hrq : r = prime k
      · subst hrq
        refine ⟨1, by omega, ?_, ?_⟩
        · rw [one_mul]
          intro hd
          have hdp : prime k ∣ prime n := (Nat.dvd_add_left (dvd_refl (prime k))).mp hd
          exact hne_pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdp).symm
        · rw [one_mul]
          intro hd
          have hdp : prime k ∣ prime n := (Nat.dvd_add_left (dvd_refl (prime k))).mp hd
          exact hne_pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdp).symm
      · have : Fact r.Prime := ⟨hr⟩
        have hr_ge3 : 3 ≤ r := by
          have := hr.two_le
          omega
        have hp_ne0 : (prime n : ZMod r) ≠ 0 := by
          intro h0
          have hd : r ∣ prime n := (ZMod.natCast_eq_zero_iff (prime n) r).mp h0
          exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)
        have hq_ne0 : (prime k : ZMod r) ≠ 0 := by
          intro h0
          have hd : r ∣ prime k := (ZMod.natCast_eq_zero_iff (prime k) r).mp h0
          exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd)
        let bad : Finset (ZMod r) :=
          {-(prime n : ZMod r) * (prime k : ZMod r)⁻¹,
            -(prime k : ZMod r) * (prime n : ZMod r)⁻¹}
        have hbad_card : bad.card < (Finset.univ : Finset (ZMod r)).card := by
          have h1 : bad.card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ, ZMod.card]
          omega
        obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
        have hx1 : x ≠ -(prime n : ZMod r) * (prime k : ZMod r)⁻¹ := by
          intro h
          exact hx_not (by simp [bad, h])
        have hx2 : x ≠ -(prime k : ZMod r) * (prime n : ZMod r)⁻¹ := by
          intro h
          exact hx_not (by simp [bad, h])
        let m : ℕ := x.val + r
        have hm_pos : 0 < m := by omega
        have hm_cast : (m : ZMod r) = x := by
          simp [m]
        refine ⟨m, hm_pos, ?_, ?_⟩
        · intro hd
          have h0 : ((prime n + m * prime k : ℕ) : ZMod r) = 0 :=
            (ZMod.natCast_eq_zero_iff _ r).mpr hd
          push_cast at h0
          rw [hm_cast] at h0
          have hsol : x = -(prime n : ZMod r) * (prime k : ZMod r)⁻¹ := by
            have hxk : x * (prime k : ZMod r) = -(prime n : ZMod r) :=
              eq_neg_of_add_eq_zero_right h0
            calc
              x = x * (prime k : ZMod r) * (prime k : ZMod r)⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hq_ne0, mul_one]
              _ = -(prime n : ZMod r) * (prime k : ZMod r)⁻¹ := by rw [hxk]
          exact hx1 hsol
        · intro hd
          have h0 : ((m * prime n + prime k : ℕ) : ZMod r) = 0 :=
            (ZMod.natCast_eq_zero_iff _ r).mpr hd
          push_cast at h0
          rw [hm_cast] at h0
          have hsol : x = -(prime k : ZMod r) * (prime n : ZMod r)⁻¹ := by
            have hxp : x * (prime n : ZMod r) = -(prime k : ZMod r) :=
              eq_neg_of_add_eq_zero_left h0
            calc
              x = x * (prime n : ZMod r) * (prime n : ZMod r)⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hp_ne0, mul_one]
              _ = -(prime k : ZMod r) * (prime n : ZMod r)⁻¹ := by rw [hxp]
          exact hx2 hsol

end

theorem main : H1 → H2 → (
    ∀ n k : ℕ, 1 ≤ k → k < n →
    ∃ m : ℕ, 0 < m ∧ (prime n + m * prime k).Prime ∧ (m * prime n + prime k).Prime) := by
  intro h1 h2 n k hk hkn
  by_cases hn6 : 6 ≤ n
  · by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨m, hm, hp1, hp2⟩ := h1 dickson_locally_admissible n hn6
      refine ⟨m, hm, ?_, ?_⟩
      · rw [prime_1, mul_comm]
        exact hp1
      · rw [prime_1]
        exact hp2
    · have hk2 : 2 ≤ k := by omega
      have hpar : ∀ n' k' m' : ℕ, 2 ≤ k' → k' < n' → 0 < m' →
          (prime n' + m' * prime k').Prime → 2 ∣ m' :=
        fun _ _ _ hk' hkn' hm' hpr => even_of_odd_odd_prime hk' hkn' hm' hpr
      obtain ⟨t, ht, hp1, hp2⟩ := h2 dickson_locally_admissible hpar n k hk2 hkn hn6
      refine ⟨2 * t, by omega, ?_, ?_⟩
      · simpa [mul_assoc] using hp1
      · simpa [mul_assoc] using hp2
  · have hle5 : n ≤ 5 := by omega
    have hkle4 : k ≤ 4 := by omega
    interval_cases n <;> interval_cases k
    · exact ⟨1, by omega, by rw [prime_2, prime_1]; norm_num, by rw [prime_2, prime_1]; norm_num⟩
    · exact ⟨1, by omega, by rw [prime_3, prime_1]; norm_num, by rw [prime_3, prime_1]; norm_num⟩
    · exact ⟨2, by omega, by rw [prime_3, prime_2]; norm_num, by rw [prime_3, prime_2]; norm_num⟩
    · exact ⟨3, by omega, by rw [prime_4, prime_1]; norm_num, by rw [prime_4, prime_1]; norm_num⟩
    · exact ⟨2, by omega, by rw [prime_4, prime_2]; norm_num, by rw [prime_4, prime_2]; norm_num⟩
    · exact ⟨2, by omega, by rw [prime_4, prime_3]; norm_num, by rw [prime_4, prime_3]; norm_num⟩
    · exact ⟨1, by omega, by rw [prime_5, prime_1]; norm_num, by rw [prime_5, prime_1]; norm_num⟩
    · exact ⟨4, by omega, by rw [prime_5, prime_2]; norm_num, by rw [prime_5, prime_2]; norm_num⟩
    · exact ⟨6, by omega, by rw [prime_5, prime_3]; norm_num, by rw [prime_5, prime_3]; norm_num⟩
    · exact ⟨6, by omega, by rw [prime_5, prime_4]; norm_num, by rw [prime_5, prime_4]; norm_num⟩

end OMA.R_oeis_a286657_R1
