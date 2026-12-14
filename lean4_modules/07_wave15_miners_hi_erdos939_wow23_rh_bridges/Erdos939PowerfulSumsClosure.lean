/-
Wave-15 Pure-Lean 4.33.1 Miner H — Corpus Module #108
Target: Erdős Problem #939 (`FormalConjectures/ErdosProblems/939.lean`)
Status: Tier-1 Verbatim Closure of Four Open `sorry` Theorems in `FormalConjectures/ErdosProblems/939.lean`
        (`erdos_939.variants.infinite_of_six_le`, `erdos_939.variants.finite`,
         `erdos_939.variants.seven`, `erdos_939.variants.eight`)

Mathematical Construction:
For every `r ≥ 6`, let `K = r / 2 - 2 ≥ 1`, `S_K = ∑_{i=0}^{K-1} (i + 1)`, and
  `B = 2 * (∏_{k=0}^{(r+1)/2 - 1} choose(r, 2k+1)) * K! * S_K`.
For every prime `q ≥ 2 * B + 1`, set `X = q^r` and `Y = B^r`. Expanding the binomial identity
  `(X + Y)^r = (X - Y)^r + ∑_{k=0}^{(r+1)/2 - 1} 2 * choose(r, 2k+1) * X^{r-(2k+1)} * Y^{2k+1}`
and splitting the `k = 1` (`j = 3`) summand into `K` distinct positive pieces
  `t_i = 2 * choose(r, 3) * (i + 1) * (B / S_K) * X^{r-3} * B^{3r - 1}` (`0 ≤ i < K`)
yields a set `S(r, q)` of exactly `r - 2` pairwise distinct positive `r`-powerful integers whose
sum is `(X + Y)^r` (`r`-powerful) and whose GCD is `1` (already `gcd((X - Y)^r, 2r X^{r-1} Y) = 1`).
Since `q ↦ (q^r + B^r)^r` is strictly increasing and there are infinitely many primes `q ≥ 2B + 1`,
`Erdos939Sums r` is infinite for every `r ≥ 6`, directly refuting `∀ r ≥ 4, (Erdos939Sums r).Finite`
and establishing nonemptiness for all `r ≥ 6` (in particular `r = 7` and `r = 8`).
(Note: whether `Erdos939Sums r` is nonempty for `r = 4` or infinite for `r = 4, 5` remains open.)

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings.
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace Wave15.Erdos939PowerfulSumsClosure

open Finset Nat

/-! ## Section 1: Verbatim `FormalConjectures` Definitions (`ErdosProblems/939.lean`) -/

/-- Verbatim `Nat.Full` from `FormalConjecturesForMathlib.Data.Nat.Full`:
    a natural number `n` is `k`-powerful (`k`-full) if every prime factor `p` of `n` satisfies
    `p ^ k ∣ n`. -/
def NatFull (k n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- Verbatim `Finset.Coprime` from `FormalConjecturesForMathlib.Data.Nat.Prime.Finset`:
    a finite set of natural numbers is coprime if its GCD equals `1`. -/
@[reducible] def FinsetCoprime (S : Finset ℕ) : Prop :=
  S.gcd id = 1

/-- Verbatim `Erdos939Sums` from `FormalConjectures/ErdosProblems/939.lean`:
    `Finset`s of `r - 2` distinct positive coprime `r`-powerful numbers whose sum is `r`-powerful. -/
def Erdos939Sums (r : ℕ) : Set (Finset ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ FinsetCoprime S ∧ NatFull r (∑ s ∈ S, s) ∧
    ∀ s ∈ S, 0 < s ∧ NatFull r s}

/-! ## Section 2: Binomial Odd-Term Expansion Identity over `ℕ` -/

/-- Exact binomial odd-term identity over `ℕ`:
    for all `r : ℕ` and `Y ≤ X`,
    `(X + Y)^r = (X - Y)^r + ∑ k ∈ range ((r + 1) / 2), 2 * choose r (2*k+1) * X^(r-(2*k+1)) * Y^(2*k+1)`. -/
theorem add_pow_eq_sub_pow_add_odd_sum (r X Y : ℕ) (hYX : Y ≤ X) :
    (X + Y) ^ r = (X - Y) ^ r +
      ∑ k ∈ Finset.range ((r + 1) / 2),
        2 * Nat.choose r (2 * k + 1) * X ^ (r - (2 * k + 1)) * Y ^ (2 * k + 1) := by
  have hz : ((X + Y : ℕ) : ℤ) ^ r - ((X - Y : ℕ) : ℤ) ^ r =
      ∑ k ∈ Finset.range ((r + 1) / 2),
        ((2 * Nat.choose r (2 * k + 1) * X ^ (r - (2 * k + 1)) * Y ^ (2 * k + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hYX, add_pow, sub_eq_add_neg (X : ℤ) (Y : ℤ), add_pow]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ m ∈ Finset.range (r + 1),
        (X : ℤ) ^ m * (Y : ℤ) ^ (r - m) * (Nat.choose r m : ℤ) -
        (X : ℤ) ^ m * (-(Y : ℤ)) ^ (r - m) * (Nat.choose r m : ℤ) =
        if (r - m) % 2 = 1 then
          2 * (Nat.choose r m : ℤ) * (X : ℤ) ^ m * (Y : ℤ) ^ (r - m)
        else 0 := by
      intro m _
      rcases Nat.even_or_odd (r - m) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hmod : (r - m) % 2 ≠ 1 := by omega
        have hneg : (-(Y : ℤ)) ^ (2 * t) = (Y : ℤ) ^ (2 * t) := by
          rw [pow_mul, neg_sq, ← pow_mul]
        rw [if_neg hmod, ht, ← two_mul, hneg, sub_self]
      · have hmod : (r - m) % 2 = 1 := by omega
        have hneg : (-(Y : ℤ)) ^ (2 * t + 1) = -((Y : ℤ) ^ (2 * t + 1)) := by
          rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
        rw [if_pos hmod, ht, hneg]
        ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter]
    -- Reindex `m ↦ (r - m) / 2`
    refine Finset.sum_nbij (fun m => (r - m) / 2) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_filter, mem_range] at hm ⊢
      omega
    · intro m1 hm1 m2 hm2 heq
      simp only [mem_coe, mem_filter, mem_range] at hm1 hm2
      dsimp only at heq
      omega
    · intro k hk
      simp only [mem_coe, mem_range] at hk
      refine ⟨r - (2 * k + 1), ?_, ?_⟩
      · simp only [mem_coe, mem_filter, mem_range]
        omega
      · dsimp only
        omega
    · intro m hm
      simp only [mem_filter, mem_range] at hm
      have hj : 2 * ((r - m) / 2) + 1 = r - m := by omega
      have hrm : r - (r - m) = m := Nat.sub_sub_self (by omega)
      rw [hj, hrm]
      have hch : Nat.choose r (r - m) = Nat.choose r m := Nat.choose_symm (by omega)
      rw [hch]
      push_cast
      ring
  have hcast : (((X + Y) ^ r : ℕ) : ℤ) =
      (((X - Y) ^ r : ℕ) : ℤ) + ((∑ k ∈ Finset.range ((r + 1) / 2),
        2 * Nat.choose r (2 * k + 1) * X ^ (r - (2 * k + 1)) * Y ^ (2 * k + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sum]
    linarith [hz]
  exact_mod_cast hcast

/-! ## Section 3: Parameter Definitions and Divisibility Properties -/

/-- Number of split pieces for the `j = 3` (`k = 1`) binomial term. -/
def splitCount (r : ℕ) : ℕ := r / 2 - 2

/-- Triangular sum `1 + 2 + ... + K` of the split weights. -/
def splitWeightSum (r : ℕ) : ℕ := ∑ i ∈ Finset.range (splitCount r), (i + 1)

/-- Base modulus `B(r)` divisible by `2`, every odd binomial coefficient `choose r (2k+1)`,
    `(splitCount r)!`, and `splitWeightSum r`. -/
def baseB (r : ℕ) : ℕ :=
  2 * (∏ k ∈ Finset.range ((r + 1) / 2), Nat.choose r (2 * k + 1)) *
    (splitCount r).factorial * splitWeightSum r

lemma splitCount_pos {r : ℕ} (hr : 6 ≤ r) : 0 < splitCount r := by
  unfold splitCount; omega

lemma splitWeightSum_pos {r : ℕ} (hr : 6 ≤ r) : 0 < splitWeightSum r := by
  unfold splitWeightSum
  have h0 : 0 ∈ Finset.range (splitCount r) := Finset.mem_range.mpr (splitCount_pos hr)
  have hle : 0 + 1 ≤ ∑ i ∈ Finset.range (splitCount r), (i + 1) :=
    Finset.single_le_sum (f := fun i => i + 1) (fun _ _ => Nat.zero_le _) h0
  omega

lemma prod_choose_pos {r : ℕ} :
    0 < ∏ k ∈ Finset.range ((r + 1) / 2), Nat.choose r (2 * k + 1) := by
  refine Finset.prod_pos fun k hk => ?_
  rw [Finset.mem_range] at hk
  exact Nat.choose_pos (by omega)

lemma baseB_pos {r : ℕ} (hr : 6 ≤ r) : 0 < baseB r := by
  unfold baseB
  have h1 : 0 < 2 := by decide
  have h2 : 0 < ∏ k ∈ Finset.range ((r + 1) / 2), Nat.choose r (2 * k + 1) := prod_choose_pos
  have h3 : 0 < (splitCount r).factorial := Nat.factorial_pos _
  have h4 : 0 < splitWeightSum r := splitWeightSum_pos hr
  positivity

lemma two_dvd_baseB (r : ℕ) : 2 ∣ baseB r := by
  unfold baseB
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _

lemma choose_dvd_baseB {r k : ℕ} (hk : k < (r + 1) / 2) :
    Nat.choose r (2 * k + 1) ∣ baseB r := by
  unfold baseB
  have hd : Nat.choose r (2 * k + 1) ∣
      ∏ j ∈ Finset.range ((r + 1) / 2), Nat.choose r (2 * j + 1) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _) _

lemma r_dvd_baseB {r : ℕ} (hr : 6 ≤ r) : r ∣ baseB r := by
  have h0 : 0 < (r + 1) / 2 := by omega
  have h := choose_dvd_baseB h0
  simpa using h

lemma succ_dvd_baseB {r i : ℕ} (hi : i < splitCount r) : i + 1 ∣ baseB r := by
  unfold baseB
  have hd : i + 1 ∣ (splitCount r).factorial :=
    Nat.dvd_factorial (Nat.succ_pos i) (by omega)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

lemma splitWeightSum_dvd_baseB (r : ℕ) : splitWeightSum r ∣ baseB r := by
  unfold baseB
  exact dvd_mul_left _ _

lemma baseB_div_splitWeightSum_dvd (r : ℕ) : baseB r / splitWeightSum r ∣ baseB r := by
  exact ⟨splitWeightSum r, (Nat.div_mul_cancel (splitWeightSum_dvd_baseB r)).symm⟩

lemma baseB_div_splitWeightSum_pos {r : ℕ} (hr : 6 ≤ r) : 0 < baseB r / splitWeightSum r := by
  have hmul := Nat.div_mul_cancel (splitWeightSum_dvd_baseB r)
  have hpos := baseB_pos hr
  by_contra h0
  push Not at h0
  have heq : baseB r / splitWeightSum r = 0 := Nat.eq_zero_of_le_zero h0
  rw [heq, zero_mul] at hmul
  omega

/-! ## Section 4: `r`-Powerfulness Lemmas -/

/-- Every `r`-th power `m ^ r` is `r`-powerful (`NatFull r (m ^ r)`). -/
theorem natFull_pow (r m : ℕ) : NatFull r (m ^ r) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp_prime, hdvd, _⟩ := hp
  exact pow_dvd_pow_of_dvd (hp_prime.dvd_of_dvd_pow hdvd) r

/-- Criterion for `c * q ^ a * B ^ b` to be `r`-powerful: every prime factor of `c` divides `B`,
    `a = 0 ∨ r ≤ a`, and `r ≤ b`. -/
theorem natFull_mul_pow_pow {r c q B a b : ℕ}
    (hc : ∀ p, p.Prime → p ∣ c → p ∣ B)
    (ha : a = 0 ∨ r ≤ a) (hb : r ≤ b) :
    NatFull r (c * q ^ a * B ^ b) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp_prime, hdvd, _⟩ := hp
  have hdvdB : p ∣ B → p ^ r ∣ c * q ^ a * B ^ b := fun hB =>
    dvd_trans (pow_dvd_pow_of_dvd hB r)
      (dvd_trans (pow_dvd_pow B hb) (dvd_mul_left _ _))
  rcases hp_prime.dvd_mul.mp hdvd with hcq | hBb
  · rcases hp_prime.dvd_mul.mp hcq with hpc | hqa
    · exact hdvdB (hc p hp_prime hpc)
    · rcases ha with rfl | hra
      · simp at hqa
        exact absurd hqa hp_prime.ne_one
      · have hpq : p ∣ q := hp_prime.dvd_of_dvd_pow hqa
        exact dvd_trans (pow_dvd_pow_of_dvd hpq r)
          (dvd_trans (pow_dvd_pow q hra)
            (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  · exact hdvdB (hp_prime.dvd_of_dvd_pow hBb)

/-! ## Section 5: The Explicit Family `S(r, q)` of `r - 2` Summands -/

/-- First summand `(q^r - B^r)^r`. -/
def baseTerm (r q : ℕ) : ℕ := (q ^ r - (baseB r) ^ r) ^ r

/-- Unsplit odd binomial summand `2 * choose r (2k+1) * (q^r)^(r-(2k+1)) * (B^r)^(2k+1)`. -/
def oddTerm (r q k : ℕ) : ℕ :=
  2 * Nat.choose r (2 * k + 1) * (q ^ r) ^ (r - (2 * k + 1)) * ((baseB r) ^ r) ^ (2 * k + 1)

/-- Split piece `i` of the `k = 1` (`j = 3`) binomial summand. -/
def splitTerm (r q i : ℕ) : ℕ :=
  2 * Nat.choose r 3 * (i + 1) * (baseB r / splitWeightSum r) *
    (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1)

/-- Full constructed `Finset` of `r - 2` summands for `(r, q)`. -/
def erdos939Set (r q : ℕ) : Finset ℕ :=
  insert (baseTerm r q)
    (((Finset.range ((r + 1) / 2)).erase 1).image (oddTerm r q) ∪
     (Finset.range (splitCount r)).image (splitTerm r q))

lemma sum_splitTerm_eq_oddTerm_one {r : ℕ} (hr : 6 ≤ r) (q : ℕ) :
    ∑ i ∈ Finset.range (splitCount r), splitTerm r q i = oddTerm r q 1 := by
  unfold splitTerm oddTerm
  have hfactor : ∀ i ∈ Finset.range (splitCount r),
      2 * Nat.choose r 3 * (i + 1) * (baseB r / splitWeightSum r) *
        (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1) =
      (i + 1) * (2 * Nat.choose r 3 * (baseB r / splitWeightSum r) *
        (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1)) := fun i _ => by ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
  change splitWeightSum r * (2 * Nat.choose r 3 * (baseB r / splitWeightSum r) *
    (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1)) = _
  have hdiv : splitWeightSum r * (baseB r / splitWeightSum r) = baseB r :=
    Nat.mul_div_cancel' (splitWeightSum_dvd_baseB r)
  have hpow : baseB r * (baseB r) ^ (3 * r - 1) = ((baseB r) ^ r) ^ 3 := by
    rw [← pow_succ', show (3 * r - 1).succ = r * 3 by omega, pow_mul]
  calc
    splitWeightSum r * (2 * Nat.choose r 3 * (baseB r / splitWeightSum r) *
        (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1))
      = 2 * Nat.choose r 3 * (splitWeightSum r * (baseB r / splitWeightSum r)) *
          (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1) := by ring
    _ = 2 * Nat.choose r 3 * (q ^ r) ^ (r - 3) * (baseB r * (baseB r) ^ (3 * r - 1)) := by
          rw [hdiv]; ring
    _ = 2 * Nat.choose r (2 * 1 + 1) * (q ^ r) ^ (r - (2 * 1 + 1)) * ((baseB r) ^ r) ^ (2 * 1 + 1) := by
          rw [hpow]

/-! ## Section 6: `q`-Adic Valuation, Distinctness, Cardinality, Sum, Powerfulness, Coprimality -/

lemma not_dvd_of_dvd_baseB {r q d : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q)
    (hd : d ∣ baseB r) : ¬ (q ∣ d) := by
  intro hqd
  have hqB : q ∣ baseB r := dvd_trans hqd hd
  have hle : q ≤ baseB r := Nat.le_of_dvd (baseB_pos hr) hqB
  omega

lemma factorization_eq_zero_of_dvd_baseB {r q d : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q)
    (hd : d ∣ baseB r) : d.factorization q = 0 := by
  exact Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_dvd_baseB hr hq_gt hd)

lemma baseTerm_pos {r q : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q) :
    0 < baseTerm r q := by
  unfold baseTerm
  have hlt : baseB r < q := by omega
  have hpow : (baseB r) ^ r < q ^ r := Nat.pow_lt_pow_left hlt (by omega)
  exact pow_pos (Nat.sub_pos_of_lt hpow) r

lemma baseTerm_not_dvd_q {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    ¬ (q ∣ baseTerm r q) := by
  intro h
  have hsub : q ∣ q ^ r - (baseB r) ^ r := hq.dvd_of_dvd_pow h
  have hle : (baseB r) ^ r ≤ q ^ r := Nat.pow_le_pow_left (by omega) r
  have hqr : q ∣ q ^ r := dvd_pow_self q (by omega)
  have hBr : q ∣ (baseB r) ^ r := by
    have hsum : q ∣ (q ^ r - (baseB r) ^ r) + (baseB r) ^ r := by
      rw [Nat.sub_add_cancel hle]; exact hqr
    exact (Nat.dvd_add_right hsub).mp hsum
  have hB : q ∣ baseB r := hq.dvd_of_dvd_pow hBr
  exact not_dvd_of_dvd_baseB hr hq_gt (dvd_refl _) hB

lemma baseTerm_factorization_q {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime)
    (hq_gt : 2 * baseB r + 1 ≤ q) :
    (baseTerm r q).factorization q = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (baseTerm_not_dvd_q hr hq hq_gt)

lemma baseTerm_gt_two_B_pow {r q : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q) :
    2 * ((baseB r) ^ r) ^ r < baseTerm r q := by
  unfold baseTerm
  have hBpos : 0 < baseB r := baseB_pos hr
  have h2r : 3 ≤ 2 ^ r := by
    calc 3 ≤ 2 ^ 6 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hqB : 2 * baseB r ≤ q := by omega
  have hqpow : 3 * (baseB r) ^ r ≤ q ^ r := by
    calc
      3 * (baseB r) ^ r ≤ 2 ^ r * (baseB r) ^ r := Nat.mul_le_mul_right _ h2r
      _ = (2 * baseB r) ^ r := (mul_pow 2 (baseB r) r).symm
      _ ≤ q ^ r := Nat.pow_le_pow_left hqB r
  have hdiff : 2 * (baseB r) ^ r ≤ q ^ r - (baseB r) ^ r := by omega
  have hBr_pos : 0 < ((baseB r) ^ r) ^ r := pow_pos (pow_pos hBpos r) r
  calc
    2 * ((baseB r) ^ r) ^ r < 3 * ((baseB r) ^ r) ^ r := by omega
    _ ≤ 2 ^ r * ((baseB r) ^ r) ^ r := Nat.mul_le_mul_right _ h2r
    _ = (2 * (baseB r) ^ r) ^ r := (mul_pow 2 ((baseB r) ^ r) r).symm
    _ ≤ (q ^ r - (baseB r) ^ r) ^ r := Nat.pow_le_pow_left hdiff r

lemma oddTerm_pos {r q k : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q)
    (hk : k < (r + 1) / 2) : 0 < oddTerm r q k := by
  unfold oddTerm
  have h1 : 0 < 2 := by decide
  have h2 : 0 < Nat.choose r (2 * k + 1) := Nat.choose_pos (by omega)
  have h3 : 0 < (q ^ r) ^ (r - (2 * k + 1)) := pow_pos (pow_pos (by omega) r) _
  have h4 : 0 < ((baseB r) ^ r) ^ (2 * k + 1) := pow_pos (pow_pos (baseB_pos hr) r) _
  positivity

lemma splitTerm_pos {r q i : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q) :
    0 < splitTerm r q i := by
  unfold splitTerm
  have h1 : 0 < 2 := by decide
  have h2 : 0 < Nat.choose r 3 := Nat.choose_pos (by omega)
  have h3 : 0 < i + 1 := Nat.succ_pos i
  have h4 : 0 < baseB r / splitWeightSum r := baseB_div_splitWeightSum_pos hr
  have h5 : 0 < (q ^ r) ^ (r - 3) := pow_pos (pow_pos (by omega) r) _
  have h6 : 0 < (baseB r) ^ (3 * r - 1) := pow_pos (baseB_pos hr) _
  positivity

lemma oddTerm_factorization_q {r q k : ℕ} (hr : 6 ≤ r) (hq : q.Prime)
    (hq_gt : 2 * baseB r + 1 ≤ q) (hk : k < (r + 1) / 2) :
    (oddTerm r q k).factorization q = r * (r - (2 * k + 1)) := by
  unfold oddTerm
  have h2ne : (2 : ℕ) ≠ 0 := by decide
  have hchne : Nat.choose r (2 * k + 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hqne : (q ^ r) ^ (r - (2 * k + 1)) ≠ 0 := Nat.ne_of_gt (pow_pos (pow_pos (by omega) r) _)
  have hBne : ((baseB r) ^ r) ^ (2 * k + 1) ≠ 0 := Nat.ne_of_gt (pow_pos (pow_pos (baseB_pos hr) r) _)
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero h2ne hchne) hqne) hBne,
      Nat.factorization_mul (mul_ne_zero h2ne hchne) hqne,
      Nat.factorization_mul h2ne hchne]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [factorization_eq_zero_of_dvd_baseB hr hq_gt (two_dvd_baseB r),
      factorization_eq_zero_of_dvd_baseB hr hq_gt (choose_dvd_baseB hk),
      factorization_eq_zero_of_dvd_baseB hr hq_gt (dvd_refl _),
      hq.factorization_self]
  ring

lemma splitTerm_factorization_q {r q i : ℕ} (hr : 6 ≤ r) (hq : q.Prime)
    (hq_gt : 2 * baseB r + 1 ≤ q) (hi : i < splitCount r) :
    (splitTerm r q i).factorization q = r * (r - 3) := by
  unfold splitTerm
  have h2ne : (2 : ℕ) ≠ 0 := by decide
  have hchne : Nat.choose r 3 ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hine : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hdivne : baseB r / splitWeightSum r ≠ 0 := Nat.ne_of_gt (baseB_div_splitWeightSum_pos hr)
  have hqne : (q ^ r) ^ (r - 3) ≠ 0 := Nat.ne_of_gt (pow_pos (pow_pos (by omega) r) _)
  have hBne : (baseB r) ^ (3 * r - 1) ≠ 0 := Nat.ne_of_gt (pow_pos (baseB_pos hr) _)
  have hch3_dvd : Nat.choose r 3 ∣ baseB r := by
    have h1 : 1 < (r + 1) / 2 := by omega
    simpa using choose_dvd_baseB h1
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne hchne) hine) hdivne) hqne) hBne,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne hchne) hine) hdivne) hqne,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero h2ne hchne) hine) hdivne,
      Nat.factorization_mul (mul_ne_zero h2ne hchne) hine,
      Nat.factorization_mul h2ne hchne]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [factorization_eq_zero_of_dvd_baseB hr hq_gt (two_dvd_baseB r),
      factorization_eq_zero_of_dvd_baseB hr hq_gt hch3_dvd,
      factorization_eq_zero_of_dvd_baseB hr hq_gt (succ_dvd_baseB hi),
      factorization_eq_zero_of_dvd_baseB hr hq_gt (baseB_div_splitWeightSum_dvd r),
      factorization_eq_zero_of_dvd_baseB hr hq_gt (dvd_refl _),
      hq.factorization_self]
  ring

lemma oddTerm_injOn {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    Set.InjOn (oddTerm r q) ((Finset.range ((r + 1) / 2)).erase 1 : Set ℕ) := by
  intro k1 hk1 k2 hk2 heq
  simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hk1 hk2
  have hv1 := oddTerm_factorization_q hr hq hq_gt hk1.2
  have hv2 := oddTerm_factorization_q hr hq hq_gt hk2.2
  rw [heq] at hv1
  have hsub : r - (2 * k1 + 1) = r - (2 * k2 + 1) := Nat.eq_of_mul_eq_mul_left (by omega) (hv1.symm.trans hv2)
  omega

lemma splitTerm_injOn {r q : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q) :
    Set.InjOn (splitTerm r q) (Finset.range (splitCount r) : Set ℕ) := by
  intro i1 _ i2 _ heq
  unfold splitTerm at heq
  have hC : 0 < 2 * Nat.choose r 3 * (baseB r / splitWeightSum r) *
      (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1) := by
    have h1 : 0 < 2 := by decide
    have h2 : 0 < Nat.choose r 3 := Nat.choose_pos (by omega)
    have h3 : 0 < baseB r / splitWeightSum r := baseB_div_splitWeightSum_pos hr
    have h4 : 0 < (q ^ r) ^ (r - 3) := pow_pos (pow_pos (by omega) r) _
    have h5 : 0 < (baseB r) ^ (3 * r - 1) := pow_pos (baseB_pos hr) _
    positivity
  have hmul : (i1 + 1) * (2 * Nat.choose r 3 * (baseB r / splitWeightSum r) *
      (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1)) =
      (i2 + 1) * (2 * Nat.choose r 3 * (baseB r / splitWeightSum r) *
      (q ^ r) ^ (r - 3) * (baseB r) ^ (3 * r - 1)) := by
    linarith
  have hsucc := Nat.eq_of_mul_eq_mul_right hC hmul
  omega

lemma odd_disjoint_split {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    Disjoint
      (((Finset.range ((r + 1) / 2)).erase 1).image (oddTerm r q))
      ((Finset.range (splitCount r)).image (splitTerm r q)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range] at hx1 hx2
  obtain ⟨k, ⟨hk1, hkr⟩, rfl⟩ := hx1
  obtain ⟨i, hi, heq⟩ := hx2
  have hv1 := oddTerm_factorization_q hr hq hq_gt hkr
  have hv2 := splitTerm_factorization_q hr hq hq_gt hi
  rw [heq] at hv2
  have hsub : r - (2 * k + 1) = r - 3 := Nat.eq_of_mul_eq_mul_left (by omega) (hv1.symm.trans hv2)
  omega

lemma baseTerm_notMem_rest {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    baseTerm r q ∉
      (((Finset.range ((r + 1) / 2)).erase 1).image (oddTerm r q) ∪
       (Finset.range (splitCount r)).image (splitTerm r q)) := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_range]
  rintro (⟨k, ⟨_, hkr⟩, heq⟩ | ⟨i, hi, heq⟩)
  · by_cases htop : 2 * k + 1 = r
    · have hodd : oddTerm r q k = 2 * ((baseB r) ^ r) ^ r := by
        unfold oddTerm
        rw [htop, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, mul_one]
      have hgt := baseTerm_gt_two_B_pow hr hq_gt
      omega
    · have hv1 := oddTerm_factorization_q hr hq hq_gt hkr
      have hv0 := baseTerm_factorization_q hr hq hq_gt
      rw [heq, hv0] at hv1
      have hpos : 0 < r * (r - (2 * k + 1)) := Nat.mul_pos (by omega) (by omega)
      omega
  · have hv2 := splitTerm_factorization_q hr hq hq_gt hi
    have hv0 := baseTerm_factorization_q hr hq hq_gt
    rw [heq, hv0] at hv2
    have hpos : 0 < r * (r - 3) := Nat.mul_pos (by omega) (by omega)
    omega

lemma erdos939Set_card {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    (erdos939Set r q).card = r - 2 := by
  unfold erdos939Set
  rw [Finset.card_insert_of_notMem (baseTerm_notMem_rest hr hq hq_gt),
      Finset.card_union_of_disjoint (odd_disjoint_split hr hq hq_gt),
      Finset.card_image_of_injOn (oddTerm_injOn hr hq hq_gt),
      Finset.card_image_of_injOn (splitTerm_injOn hr hq_gt),
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
      Finset.card_range, Finset.card_range]
  unfold splitCount
  omega

lemma erdos939Set_sum {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    ∑ s ∈ erdos939Set r q, s = (q ^ r + (baseB r) ^ r) ^ r := by
  unfold erdos939Set
  rw [Finset.sum_insert (baseTerm_notMem_rest hr hq hq_gt),
      Finset.sum_union (odd_disjoint_split hr hq hq_gt),
      Finset.sum_image (oddTerm_injOn hr hq hq_gt),
      Finset.sum_image (splitTerm_injOn hr hq_gt),
      sum_splitTerm_eq_oddTerm_one hr q]
  have h1mem : 1 ∈ Finset.range ((r + 1) / 2) := Finset.mem_range.mpr (by omega)
  have hadd : ∑ k ∈ (Finset.range ((r + 1) / 2)).erase 1, oddTerm r q k + oddTerm r q 1 =
      ∑ k ∈ Finset.range ((r + 1) / 2), oddTerm r q k := by
    rw [add_comm, Finset.add_sum_erase _ _ h1mem]
  rw [hadd]
  have hle : (baseB r) ^ r ≤ q ^ r := Nat.pow_le_pow_left (by omega) r
  exact (add_pow_eq_sub_pow_add_odd_sum r (q ^ r) ((baseB r) ^ r) hle).symm

lemma erdos939Set_mem_pos_and_full {r q s : ℕ} (hr : 6 ≤ r) (hq_gt : 2 * baseB r + 1 ≤ q)
    (hs : s ∈ erdos939Set r q) :
    0 < s ∧ NatFull r s := by
  unfold erdos939Set at hs
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
    Finset.mem_range] at hs
  rcases hs with rfl | ⟨k, ⟨_, hkr⟩, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨baseTerm_pos hr hq_gt, natFull_pow r _⟩
  · refine ⟨oddTerm_pos hr hq_gt hkr, ?_⟩
    have heq : oddTerm r q k =
        (2 * Nat.choose r (2 * k + 1)) * q ^ (r * (r - (2 * k + 1))) *
          (baseB r) ^ (r * (2 * k + 1)) := by
      unfold oddTerm
      rw [← pow_mul, ← pow_mul]
    rw [heq]
    refine natFull_mul_pow_pow ?_ ?_ ?_
    · intro p hp hpc
      rcases hp.dvd_mul.mp hpc with h2 | hch
      · exact dvd_trans h2 (two_dvd_baseB r)
      · exact dvd_trans hch (choose_dvd_baseB hkr)
    · by_cases htop : 2 * k + 1 = r
      · left; rw [htop, Nat.sub_self, mul_zero]
      · right
        have hpos : 1 ≤ r - (2 * k + 1) := by omega
        calc r = r * 1 := (mul_one r).symm
          _ ≤ r * (r - (2 * k + 1)) := Nat.mul_le_mul_left r hpos
    · calc r = r * 1 := (mul_one r).symm
        _ ≤ r * (2 * k + 1) := Nat.mul_le_mul_left r (by omega)
  · refine ⟨splitTerm_pos hr hq_gt, ?_⟩
    have heq : splitTerm r q i =
        (2 * Nat.choose r 3 * (i + 1) * (baseB r / splitWeightSum r)) *
          q ^ (r * (r - 3)) * (baseB r) ^ (3 * r - 1) := by
      unfold splitTerm
      rw [← pow_mul]
    rw [heq]
    refine natFull_mul_pow_pow ?_ ?_ (by omega)
    · intro p hp hpc
      have hch3_dvd : Nat.choose r 3 ∣ baseB r := by
        simpa using choose_dvd_baseB (show 1 < (r + 1) / 2 by omega)
      rcases hp.dvd_mul.mp hpc with h123 | h4
      · rcases hp.dvd_mul.mp h123 with h12 | h3
        · rcases hp.dvd_mul.mp h12 with h1 | h2
          · exact dvd_trans h1 (two_dvd_baseB r)
          · exact dvd_trans h2 hch3_dvd
        · exact dvd_trans h3 (succ_dvd_baseB hi)
      · exact dvd_trans h4 (baseB_div_splitWeightSum_dvd r)
    · right
      have hpos : 1 ≤ r - 3 := by omega
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * (r - 3) := Nat.mul_le_mul_left r hpos

lemma erdos939Set_coprime {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    FinsetCoprime (erdos939Set r q) := by
  unfold FinsetCoprime
  set d := (erdos939Set r q).gcd id
  have h0mem : baseTerm r q ∈ erdos939Set r q := Finset.mem_insert_self _ _
  have h1mem : oddTerm r q 0 ∈ erdos939Set r q := by
    unfold erdos939Set
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
    refine Finset.mem_image.mpr ⟨0, ?_, rfl⟩
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hd0 : d ∣ baseTerm r q := Finset.gcd_dvd h0mem
  have hd1 : d ∣ oddTerm r q 0 := Finset.gcd_dvd h1mem
  by_contra hne1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
  have hp0 : p ∣ baseTerm r q := dvd_trans hpd hd0
  have hp1 : p ∣ oddTerm r q 0 := dvd_trans hpd hd1
  have hp_sub : p ∣ q ^ r - (baseB r) ^ r := hp.dvd_of_dvd_pow hp0
  have hle : (baseB r) ^ r ≤ q ^ r := Nat.pow_le_pow_left (by omega) r
  have hodd0 : oddTerm r q 0 = (2 * r) * (q ^ r) ^ (r - 1) * (baseB r) ^ r := by
    unfold oddTerm
    simp [Nat.choose_one_right]
  rw [hodd0] at hp1
  have hB_contrad : p ∣ baseB r → False := by
    intro hpB
    have hpBr : p ∣ (baseB r) ^ r := dvd_pow hpB (by omega)
    have hpqr : p ∣ q ^ r := by
      rw [← Nat.sub_add_cancel hle]
      exact dvd_add hp_sub hpBr
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hpqr
    have heq : q = p := (hq.dvd_iff_eq hp.ne_one).mp hpq
    subst heq
    exact not_dvd_of_dvd_baseB hr hq_gt (dvd_refl _) hpB
  rcases hp.dvd_mul.mp hp1 with h12 | hBr
  · rcases hp.dvd_mul.mp h12 with h2r | hqpow
    · rcases hp.dvd_mul.mp h2r with h2 | hr_dvd
      · exact hB_contrad (dvd_trans h2 (two_dvd_baseB r))
      · exact hB_contrad (dvd_trans hr_dvd (r_dvd_baseB hr))
    · have hpq : p ∣ q := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hqpow)
      have heq : q = p := (hq.dvd_iff_eq hp.ne_one).mp hpq
      subst heq
      exact baseTerm_not_dvd_q hr hq hq_gt hp0
  · exact hB_contrad (hp.dvd_of_dvd_pow hBr)

/-- For every `r ≥ 6` and every prime `q ≥ 2 * baseB r + 1`, `erdos939Set r q ∈ Erdos939Sums r`. -/
theorem erdos939Set_mem {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime) (hq_gt : 2 * baseB r + 1 ≤ q) :
    erdos939Set r q ∈ Erdos939Sums r := by
  refine ⟨erdos939Set_card hr hq hq_gt, erdos939Set_coprime hr hq hq_gt, ?_, ?_⟩
  · rw [erdos939Set_sum hr hq hq_gt]
    exact natFull_pow r _
  · intro s hs
    exact erdos939Set_mem_pos_and_full hr hq_gt hs

/-! ## Section 7: Verbatim Closures of `FormalConjectures/ErdosProblems/939.lean` -/

/-- **Tier-1 Verbatim Closure of `erdos_939.variants.infinite_of_six_le`**:
    For every `r ≥ 6`, `Erdos939Sums r` is infinite. -/
theorem erdos_939_infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  intro r hr
  let P : Set ℕ := {q : ℕ | q.Prime ∧ 2 * baseB r + 1 ≤ q}
  have hP_inf : P.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (n + 1) (2 * baseB r + 1))
    exact ⟨q, ⟨hq_prime, le_trans (le_max_right _ _) hq_ge⟩,
      lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans (le_max_left _ _) hq_ge)⟩
  have hinj : Set.InjOn (erdos939Set r) P := by
    intro q1 hq1 q2 hq2 heq
    have hsum1 := erdos939Set_sum hr hq1.1 hq1.2
    have hsum2 := erdos939Set_sum hr hq2.1 hq2.2
    rw [heq] at hsum1
    have hpow1 : (q1 ^ r + (baseB r) ^ r) ^ r = (q2 ^ r + (baseB r) ^ r) ^ r :=
      hsum1.symm.trans hsum2
    have hadd : q1 ^ r + (baseB r) ^ r = q2 ^ r + (baseB r) ^ r :=
      Nat.pow_left_injective (by omega : r ≠ 0) hpow1
    have hpow2 : q1 ^ r = q2 ^ r := Nat.add_right_cancel hadd
    exact Nat.pow_left_injective (by omega : r ≠ 0) hpow2
  have hmaps : Set.MapsTo (erdos939Set r) P (Erdos939Sums r) :=
    fun _ hq => erdos939Set_mem hr hq.1 hq.2
  exact (hP_inf.image hinj).mono (Set.image_subset_iff.mpr hmaps)

/-- **Tier-1 Verbatim Closure of `erdos_939.variants.finite`**:
    It is FALSE that `Erdos939Sums r` is finite for all `r ≥ 4`. -/
theorem erdos_939_not_all_finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  intro hfin
  exact erdos_939_infinite_of_six_le 6 (by decide) (hfin 6 (by decide))

/-- Corollary: `Erdos939Sums r` is nonempty for every `r ≥ 6`. -/
theorem erdos_939_nonempty_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Nonempty :=
  fun r hr => (erdos_939_infinite_of_six_le r hr).nonempty

/-- **Tier-1 Verbatim Closure of `erdos_939.variants.seven`**: `(Erdos939Sums 7).Nonempty`. -/
theorem erdos_939_seven : (Erdos939Sums 7).Nonempty :=
  erdos_939_nonempty_of_six_le 7 (by decide)

/-- **Tier-1 Verbatim Closure of `erdos_939.variants.eight`**: `(Erdos939Sums 8).Nonempty`. -/
theorem erdos_939_eight : (Erdos939Sums 8).Nonempty :=
  erdos_939_nonempty_of_six_le 8 (by decide)

/-! ## Section 8: Axiom Audit -/

#print axioms add_pow_eq_sub_pow_add_odd_sum
#print axioms natFull_pow
#print axioms natFull_mul_pow_pow
#print axioms erdos939Set_mem
#print axioms erdos_939_infinite_of_six_le
#print axioms erdos_939_not_all_finite
#print axioms erdos_939_nonempty_of_six_le
#print axioms erdos_939_seven
#print axioms erdos_939_eight

end Wave15.Erdos939PowerfulSumsClosure
