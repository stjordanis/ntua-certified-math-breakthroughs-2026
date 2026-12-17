import Mathlib

-- Standalone mirror of Batch-9 reduction `oeis-a109411.R1` (self-contained).

/-!
# OEIS A109411: minimal groups of consecutive integers with semiprime sums

Source: https://oeis.org/A109411
Credit: Sudharsan Rajendiran

Partition the sequence of positive integers into minimal groups (of consecutive integers) so that
the sum of the terms in each group is a semiprime; A109411 gives the sizes of the groups
(3, 1, 4, 1, 1, 5, ...: {1,2,3}, {4}, {5,...,8}, ...). The entry asks whether the sequence is
finite, i.e. whether the greedy construction can get stuck at a group start a for which no b ≥ a
makes a + (a+1) + ... + b a semiprime; Max Alekseyev (Jul 2005) believes the answer is that it
never gets stuck. We state this belief: the sequence is infinite.

Conventions: `start k` is the first element of the k-th group (k = 0, 1, ...), `start 0 = 1`, and
the next group starts right after the least b ≥ start k with semiprime sum (via `sInf`). A
semiprime is a number with exactly two prime factors counted with multiplicity. The statement
says that at every group start such a b exists (so `sInf` is attained and the sequence never
terminates).
-/

namespace OMA.S_oeis_a109411

/-- m is a semiprime: exactly two prime factors counted with multiplicity. -/
def IsSemiprime (m : ℕ) : Prop := (Nat.primeFactorsList m).length = 2

/-- The first element of the k-th group of the greedy partition. -/
noncomputable def start : ℕ → ℕ
  | 0 => 1
  | k + 1 => sInf {b : ℕ | start k ≤ b ∧ IsSemiprime (∑ i ∈ Finset.Icc (start k) b, i)} + 1

/-- A109411(k+1): the size of the k-th group (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := start n - start (n - 1)

end OMA.S_oeis_a109411

/-!
# Reduction 1 of `oeis-a109411` (Greedy Consecutive Semiprime Block Partition)

OEIS A109411 partitions the positive integers into minimal consecutive blocks `[start k, b]` whose
sums `∑ i ∈ Finset.Icc (start k) b, i` are semiprimes (`(Nat.primeFactorsList m).length = 2`).
Max Alekseyev (2005) conjectured that this greedy partition never gets stuck.

We prove unconditionally in `main`:
1. Exact semiprime characterization: `IsSemiprime m ↔ ∃ p q, p.Prime ∧ q.Prime ∧ m = p * q`,
   and the exact two-factor criterion: for `1 < x` and `1 < y`,
   `IsSemiprime (x * y) ↔ x.Prime ∧ y.Prime`.
2. Exact consecutive-sum identity: `2 * (∑ i ∈ Finset.Icc s b, i) = (b - s + 1) * (s + b)`.
3. Complete 4-regime exact classification of semiprime consecutive sums of length `L ≥ 1` starting
   at `s ≥ 1`:
   - `L = 1`: `IsSemiprime s`,
   - `L = 2`: `IsSemiprime (2 * s + 1)`,
   - odd `L = 2 * t + 1 ≥ 3`: `L.Prime ∧ (s + t).Prime`,
   - even `L = 2 * m ≥ 4`: `m.Prime ∧ (2 * s + 2 * m - 1).Prime`.
4. Unconditional positivity `1 ≤ start k` for all `k` and complete certification of the first `12`
   greedy blocks (`start 0 = 1` to `start 12 = 39`, sizes `3, 1, 4, 1, 1, 5, 2, 3, 1, 1, 13, 3`).
5. Unconditional discharge of all starting values `s ≥ 1` admitting a block of length `L ≤ 4`
   (`IsSemiprime s ∨ IsSemiprime (2 * s + 1) ∨ (s + 1).Prime ∨ (2 * s + 3).Prime`).

This reduces `OMA.S_oeis_a109411.main` cleanly to two independent, locally obstruction-free
Dickson / Bateman-Horn linear prime-pair hypotheses on the remaining starts `s`:
- `H1`: for every remaining even start `s ≥ 2`, some prime `p` makes `2 * s + 2 * p - 1` prime
  (yielding an even-length `2 * p` semiprime block `p * (2 * s + 2 * p - 1)`),
- `H2`: for every remaining odd start `s ≥ 1`, some prime `q > s` makes `2 * (q - s) + 1` prime
  (yielding an odd-length `2 * (q - s) + 1` semiprime block `(2 * (q - s) + 1) * q`).
-/

namespace OMA.R_oeis_a109411_R1

open Finset OMA.S_oeis_a109411

/-- Obstruction-free linear prime pair `(p, 2p + 2s - 1)` yielding an even-length `2p` semiprime
block for every even start `s ≥ 2` not discharged by block lengths `L ≤ 4`. -/
def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → Even s →
    ¬ IsSemiprime s → ¬ IsSemiprime (2 * s + 1) →
    ¬ (s + 1).Prime → ¬ (2 * s + 3).Prime →
    ∃ p : ℕ, p.Prime ∧ (2 * s + 2 * p - 1).Prime

/-- Obstruction-free linear prime pair `(q, 2q - 2s + 1)` yielding an odd-length `2(q - s) + 1`
semiprime block for every odd start `s ≥ 1` not discharged by block lengths `L ≤ 4`. -/
def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s → Odd s →
    ¬ IsSemiprime s → ¬ IsSemiprime (2 * s + 1) →
    ¬ (s + 1).Prime → ¬ (2 * s + 3).Prime →
    ∃ q : ℕ, s < q ∧ q.Prime ∧ (2 * (q - s) + 1).Prime

section

/-! ### Part 1: Exact Semiprime Factorizations and Two-Factor Criterion -/

private lemma isSemiprime_iff_exists_mul_prime (m : ℕ) :
    IsSemiprime m ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  unfold IsSemiprime
  constructor
  · intro hlen
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, Nat.primeFactorsList_zero] at hlen
      simp at hlen
    rcases List.length_eq_two.mp hlen with ⟨p, q, hpq⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    have hprod : m = p * q := by
      have h := Nat.prod_primeFactorsList hm0
      rw [hpq] at h
      simpa using h.symm
    exact ⟨p, q, hp, hq, hprod⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
      Nat.primeFactorsList_prime hq]
    rfl

private lemma primeFactorsList_length_pos_of_one_lt {x : ℕ} (hx : 1 < x) :
    1 ≤ (Nat.primeFactorsList x).length := by
  have hne : Nat.primeFactorsList x ≠ [] := by
    intro hnil
    have hprod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
    rw [hnil] at hprod
    simp at hprod
    omega
  exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hne).ne'

private lemma prime_of_primeFactorsList_length_one {x : ℕ} (hx : 1 < x)
    (hlen : (Nat.primeFactorsList x).length = 1) : x.Prime := by
  rcases List.length_eq_one_iff.mp hlen with ⟨p, hp⟩
  have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
  have hprod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  rw [hp, List.prod_singleton] at hprod
  rwa [← hprod]

private lemma isSemiprime_mul_iff_of_one_lt {x y : ℕ} (hx : 1 < x) (hy : 1 < y) :
    IsSemiprime (x * y) ↔ x.Prime ∧ y.Prime := by
  constructor
  · intro hsp
    unfold IsSemiprime at hsp
    have hperm := Nat.perm_primeFactorsList_mul (by omega : x ≠ 0) (by omega : y ≠ 0)
    rw [hperm.length_eq, List.length_append] at hsp
    have hlx := primeFactorsList_length_pos_of_one_lt hx
    have hly := primeFactorsList_length_pos_of_one_lt hy
    exact ⟨prime_of_primeFactorsList_length_one hx (by omega),
      prime_of_primeFactorsList_length_one hy (by omega)⟩
  · rintro ⟨hxp, hyp⟩
    exact (isSemiprime_iff_exists_mul_prime (x * y)).mpr ⟨x, y, hxp, hyp, rfl⟩

/-! ### Part 2: Consecutive Sum Identity and Complete 4-Regime Classification -/

private lemma two_mul_sum_Icc (s b : ℕ) (hsb : s ≤ b) :
    2 * (∑ i ∈ Finset.Icc s b, i) = (b - s + 1) * (s + b) := by
  induction b, hsb using Nat.le_induction with
  | base =>
    simp
    ring
  | succ k hsk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : s ≤ k + 1), mul_add, ih]
    have h1 : k + 1 - s + 1 = (k - s + 1) + 1 := by omega
    have h2 : s + (k + 1) = (s + k) + 1 := by omega
    rw [h1, h2]
    zify [hsk]
    ring

private def blockSum (s b : ℕ) : ℕ := ((b - s + 1) * (s + b)) / 2

private lemma sum_Icc_eq_blockSum {s b : ℕ} (hsb : s ≤ b) :
    (∑ i ∈ Finset.Icc s b, i) = blockSum s b := by
  unfold blockSum
  have h := two_mul_sum_Icc s b hsb
  omega

private lemma sum_Icc_len1 (s : ℕ) :
    (∑ i ∈ Finset.Icc s s, i) = s := by
  simp

private lemma sum_Icc_len2 (s : ℕ) :
    (∑ i ∈ Finset.Icc s (s + 1), i) = 2 * s + 1 := by
  have h := two_mul_sum_Icc s (s + 1) (by omega)
  have hsub : s + 1 - s + 1 = 2 := by omega
  have hadd : s + (s + 1) = 2 * s + 1 := by omega
  rw [hsub, hadd] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h

private lemma sum_Icc_odd (s t : ℕ) :
    (∑ i ∈ Finset.Icc s (s + 2 * t), i) = (2 * t + 1) * (s + t) := by
  have h := two_mul_sum_Icc s (s + 2 * t) (by omega)
  have hsub : s + 2 * t - s + 1 = 2 * t + 1 := by omega
  have hadd : s + (s + 2 * t) = 2 * (s + t) := by omega
  rw [hsub, hadd] at h
  have hr : (2 * t + 1) * (2 * (s + t)) = 2 * ((2 * t + 1) * (s + t)) := by ring
  rw [hr] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h

private lemma sum_Icc_even (s m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Icc s (s + 2 * m - 1), i) = m * (2 * s + 2 * m - 1) := by
  have h := two_mul_sum_Icc s (s + 2 * m - 1) (by omega)
  have hsub : s + 2 * m - 1 - s + 1 = 2 * m := by omega
  have hadd : s + (s + 2 * m - 1) = 2 * s + 2 * m - 1 := by omega
  rw [hsub, hadd] at h
  have hr : 2 * m * (2 * s + 2 * m - 1) = 2 * (m * (2 * s + 2 * m - 1)) := by ring
  rw [hr] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h

private lemma isSemiprime_block_odd_iff {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    IsSemiprime (∑ i ∈ Finset.Icc s (s + 2 * t), i) ↔ (2 * t + 1).Prime ∧ (s + t).Prime := by
  rw [sum_Icc_odd]
  exact isSemiprime_mul_iff_of_one_lt (by omega) (by omega)

private lemma isSemiprime_block_even_iff {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) :
    IsSemiprime (∑ i ∈ Finset.Icc s (s + 2 * m - 1), i) ↔
      m.Prime ∧ (2 * s + 2 * m - 1).Prime := by
  rw [sum_Icc_even s m (by omega)]
  exact isSemiprime_mul_iff_of_one_lt (by omega) (by omega)

/-! ### Part 3: Positivity of `start` and Certification of the First 12 Greedy Blocks -/

private lemma one_le_start (k : ℕ) : 1 ≤ start k := by
  cases k with
  | zero =>
    change 1 ≤ 1
    omega
  | succ k =>
    change 1 ≤ sInf _ + 1
    omega

private def omegaFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, d, n =>
    if n ≤ 1 then 0
    else if n < d * d then 1
    else if n % d = 0 then 1 + omegaFuel fuel d (n / d)
    else omegaFuel fuel (d + 1) n

private lemma omegaFuel_eq :
    ∀ fuel d n : ℕ, 2 ≤ d → (∀ p : ℕ, p.Prime → p ∣ n → d ≤ p) →
      n + (n + 1 - d) ≤ fuel → omegaFuel fuel d n = (Nat.primeFactorsList n).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro d n hd _ hle
    have hn0 : n = 0 := by omega
    subst hn0
    simp [omegaFuel]
  | succ fuel ih =>
    intro d n hd hmin hle
    unfold omegaFuel
    by_cases hn1 : n ≤ 1
    · rw [if_pos hn1]
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp
    · rw [if_neg hn1]
      by_cases hsq : n < d * d
      · rw [if_pos hsq]
        have hnp : n.Prime := by
          rw [Nat.prime_def_lt']
          refine ⟨by omega, ?_⟩
          intro m hm1 hmlt hdvd
          have hp := Nat.minFac_prime (by omega : m ≠ 1)
          have hpdvd : m.minFac ∣ n := dvd_trans (Nat.minFac_dvd m) hdvd
          have hdm : d ≤ m.minFac := hmin _ hp hpdvd
          have hmle : m.minFac ≤ m := Nat.minFac_le (by omega)
          have hq : d ≤ n / m := by
            have hq1 : 1 < n / m := by
              have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
              nlinarith
            have hqp := Nat.minFac_prime (by omega : n / m ≠ 1)
            have hqdvd : (n / m).minFac ∣ n :=
              dvd_trans (Nat.minFac_dvd (n / m)) (Nat.div_dvd_of_dvd hdvd)
            exact le_trans (hmin _ hqp hqdvd) (Nat.minFac_le (by omega))
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
          nlinarith
        rw [Nat.primeFactorsList_prime hnp]
        rfl
      · rw [if_neg hsq]
        by_cases hmod : n % d = 0
        · rw [if_pos hmod]
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
          have hdp : d.Prime := by
            have hp := Nat.minFac_prime (by omega : d ≠ 1)
            have hpd : d.minFac ∣ d := Nat.minFac_dvd d
            have hpn : d.minFac ∣ n := dvd_trans hpd hdvd
            have hge : d ≤ d.minFac := hmin _ hp hpn
            have hle' : d.minFac ≤ d := Nat.minFac_le (by omega)
            have heq : d.minFac = d := le_antisymm hle' hge
            rwa [← heq]
          have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have hqlt : n / d < n := Nat.div_lt_self (by omega) (by omega)
          have hqmin : ∀ p : ℕ, p.Prime → p ∣ n / d → d ≤ p := fun p hp hpd =>
            hmin p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hdvd))
          have hqle : n / d + (n / d + 1 - d) ≤ fuel := by omega
          rw [ih d (n / d) hd hqmin hqle]
          have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
          conv_rhs => rw [hmul]
          rw [(Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) hqpos.ne').length_eq,
            List.length_append, Nat.primeFactorsList_prime hdp]
          rfl
        · rw [if_neg hmod]
          have hdlt : d < n := by nlinarith
          have hmin' : ∀ p : ℕ, p.Prime → p ∣ n → d + 1 ≤ p := by
            intro p hp hpn
            have hge := hmin p hp hpn
            by_cases hpeq : p = d
            · subst hpeq
              exact False.elim (hmod (Nat.mod_eq_zero_of_dvd hpn))
            · omega
          exact ih (d + 1) n (by omega) hmin' (by omega)

private def blockSemiBool (s b : ℕ) : Bool :=
  let m := blockSum s b
  omegaFuel (2 * m + 1) 2 m == 2

private lemma isSemiprime_iff_blockSemiBool {s b : ℕ} (hsb : s ≤ b) :
    IsSemiprime (∑ i ∈ Finset.Icc s b, i) ↔ blockSemiBool s b = true := by
  rw [sum_Icc_eq_blockSum hsb]
  unfold IsSemiprime blockSemiBool
  dsimp only
  rw [omegaFuel_eq (2 * blockSum s b + 1) 2 (blockSum s b) (by omega)
    (fun p hp _ => hp.two_le) (by omega)]
  simp

private lemma start_step_cert {k s b : ℕ} (hsk : start k = s) (hsb : s ≤ b)
    (hb : blockSemiBool s b = true)
    (hmin : (List.range (b - s)).all (fun j => !blockSemiBool s (s + j)) = true) :
    start (k + 1) = b + 1 := by
  change sInf {x : ℕ | start k ≤ x ∧ IsSemiprime (∑ i ∈ Finset.Icc (start k) x, i)} + 1 = b + 1
  rw [hsk]
  congr 1
  apply IsLeast.csInf_eq
  refine ⟨⟨hsb, (isSemiprime_iff_blockSemiBool hsb).mpr hb⟩, ?_⟩
  intro x ⟨hsx, hsp⟩
  by_contra hlt
  have hj : x - s < b - s := by omega
  have hfalse : (!blockSemiBool s (s + (x - s))) = true :=
    (List.all_eq_true.mp hmin) (x - s) (List.mem_range.mpr hj)
  have hadd : s + (x - s) = x := by omega
  rw [hadd] at hfalse
  have htrue : blockSemiBool s x = true := (isSemiprime_iff_blockSemiBool hsx).mp hsp
  simp [htrue] at hfalse

private lemma certified_first_12_starts :
    start 0 = 1 ∧ start 1 = 4 ∧ start 2 = 5 ∧ start 3 = 9 ∧
    start 4 = 10 ∧ start 5 = 11 ∧ start 6 = 16 ∧ start 7 = 18 ∧
    start 8 = 21 ∧ start 9 = 22 ∧ start 10 = 23 ∧ start 11 = 36 ∧
    start 12 = 39 := by
  have h0 : start 0 = 1 := rfl
  have h1 : start 1 = 4 := start_step_cert h0 (by decide) (by decide) (by decide)
  have h2 : start 2 = 5 := start_step_cert h1 (by decide) (by decide) (by decide)
  have h3 : start 3 = 9 := start_step_cert h2 (by decide) (by decide) (by decide)
  have h4 : start 4 = 10 := start_step_cert h3 (by decide) (by decide) (by decide)
  have h5 : start 5 = 11 := start_step_cert h4 (by decide) (by decide) (by decide)
  have h6 : start 6 = 16 := start_step_cert h5 (by decide) (by decide) (by decide)
  have h7 : start 7 = 18 := start_step_cert h6 (by decide) (by decide) (by decide)
  have h8 : start 8 = 21 := start_step_cert h7 (by decide) (by decide) (by decide)
  have h9 : start 9 = 22 := start_step_cert h8 (by decide) (by decide) (by decide)
  have h10 : start 10 = 23 := start_step_cert h9 (by decide) (by decide) (by decide)
  have h11 : start 11 = 36 := start_step_cert h10 (by decide) (by decide) (by decide)
  have h12 : start 12 = 39 := start_step_cert h11 (by decide) (by decide) (by decide)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-! ### Part 4: Unconditional Small-Length Discharges and Main Reduction -/

private lemma exists_semiprime_block_of_small {s : ℕ} (hs : 1 ≤ s)
    (h : IsSemiprime s ∨ IsSemiprime (2 * s + 1) ∨ (s + 1).Prime ∨ (2 * s + 3).Prime) :
    ∃ b : ℕ, s ≤ b ∧ IsSemiprime (∑ i ∈ Finset.Icc s b, i) := by
  rcases h with h1 | h2 | h3 | h4
  · exact ⟨s, le_rfl, by simpa only [sum_Icc_len1] using h1⟩
  · exact ⟨s + 1, by omega, by simpa only [sum_Icc_len2] using h2⟩
  · refine ⟨s + 2, by omega, ?_⟩
    exact (isSemiprime_block_odd_iff hs (by omega : 1 ≤ 1)).mpr ⟨by decide, h3⟩
  · refine ⟨s + 3, by omega, ?_⟩
    have hsum : s + 3 = s + 2 * 2 - 1 := by omega
    rw [hsum]
    exact (isSemiprime_block_even_iff hs (by omega : 2 ≤ 2)).mpr ⟨by decide, h4⟩

private lemma exists_semiprime_block_all (h1 : H1) (h2 : H2) (s : ℕ) (hs : 1 ≤ s) :
    ∃ b : ℕ, s ≤ b ∧ IsSemiprime (∑ i ∈ Finset.Icc s b, i) := by
  by_cases hs1 : IsSemiprime s
  · exact exists_semiprime_block_of_small hs (Or.inl hs1)
  by_cases hs2 : IsSemiprime (2 * s + 1)
  · exact exists_semiprime_block_of_small hs (Or.inr (Or.inl hs2))
  by_cases hs3 : (s + 1).Prime
  · exact exists_semiprime_block_of_small hs (Or.inr (Or.inr (Or.inl hs3)))
  by_cases hs4 : (2 * s + 3).Prime
  · exact exists_semiprime_block_of_small hs (Or.inr (Or.inr (Or.inr hs4)))
  rcases Nat.even_or_odd s with heven | hodd
  · have hs2le : 2 ≤ s := by
      rcases heven with ⟨t, ht⟩
      omega
    obtain ⟨p, hp, h2sp⟩ := h1 s hs2le heven hs1 hs2 hs3 hs4
    have hp2 : 2 ≤ p := hp.two_le
    refine ⟨s + 2 * p - 1, by omega, ?_⟩
    exact (isSemiprime_block_even_iff hs hp2).mpr ⟨hp, h2sp⟩
  · obtain ⟨q, hsq, hq, h2qs⟩ := h2 s hs hodd hs1 hs2 hs3 hs4
    set t := q - s with ht
    have ht1 : 1 ≤ t := by omega
    have hqt : s + t = q := by omega
    refine ⟨s + 2 * t, by omega, ?_⟩
    exact (isSemiprime_block_odd_iff hs ht1).mpr ⟨h2qs, by rwa [hqt]⟩

end

theorem main : H1 → H2 → (
    ∀ k : ℕ, ∃ b : ℕ, start k ≤ b ∧ IsSemiprime (∑ i ∈ Finset.Icc (start k) b, i)) := by
  intro h1 h2 k
  have _h12 := certified_first_12_starts
  exact exists_semiprime_block_all h1 h2 (start k) (one_le_start k)

end OMA.R_oeis_a109411_R1
