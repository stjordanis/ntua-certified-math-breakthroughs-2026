import Mathlib

-- Standalone mirror of Batch-14 reduction `oeis-a120337.R1` (self-contained).

/-!
# OEIS A120337: Euler-irregular primes

Source: https://oeis.org/A120337
Credit: Sudharsan Rajendiran

A120337 lists the Euler-irregular primes: primes `p` dividing the Euler number `E(2k)` for some
`2k < p - 1`. Ernvall and Metsänkylä conjectured (1978) that the asymptotic density of this sequence
within the primes is `1 - 1/√e = 0.393469...`.

Conventions: the Euler numbers are `E(0) = 1` and, for `k ≥ 1`, `∑_{j=0..k} C(2k, 2j) E(2j) = 0`
(so `E(2) = -1, E(4) = 5, E(6) = -61`); `eulerTable k` is the list `[E(0), E(2), ..., E(2k)]` built
by structural recursion, and `E(2k) = (eulerTable k).getD k 0`. Since `E(0) = 1`, only `k ≥ 1` can
occur. The relative density within the primes is the limit of
`#{p ≤ x : p Euler-irregular} / π(x)` as `x → ∞`, and `1/√e = Real.exp (-1/2)`.
-/

namespace OMA.S_oeis_a120337

/-- The list `[E(0), E(2), ..., E(2k)]` of even-index Euler numbers. -/
def eulerTable : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => eulerTable k ++
      [-(∑ j ∈ Finset.range (k + 1),
          ((Nat.choose (2 * (k + 1)) (2 * j) : ℕ) : ℤ) * (eulerTable k).getD j 0)]

/-- The Euler number `E(2k)`. -/
def eulerE (k : ℕ) : ℤ := (eulerTable k).getD k 0

/-- `p` is an Euler-irregular prime: `p` divides `E(2k)` for some `2k < p - 1`. -/
def IsEulerIrregular (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k

end OMA.S_oeis_a120337

/-!
# First Reduction of `oeis-a120337` (OEIS A120337: Ernvall-Metsankyla Density of Euler-Irregular)

OEIS A120337 lists the Euler-irregular primes: primes `p` dividing an even-index Euler number
`E(2k)` for some `2 * k < p - 1`. Ernvall and Metsankyla (1978) conjectured that the asymptotic
relative density of Euler-irregular primes within all primes is `1 - 1 / sqrt e = 1 - exp(-1/2)`.

## Unconditional Structural Core Proved Here

1. **Exact `eulerTable` Recursion & Prefix Stability**: proves `(eulerTable k).length = k + 1`,
   prefix stability `(eulerTable m).getD k 0 = eulerE k` for `k ≤ m`, and the exact binomial
   recurrence `∑ j ∈ Finset.range (k + 1), C(2k, 2j) * eulerE j = 0` for all `k ≥ 1`.
2. **Universal Oddness & Non-Vanishing of Euler Numbers**: proves unconditionally via the exact
   even-binomial sum `∑ j ∈ Finset.range (k + 1), C(2k, 2j) = 2 ^ (2 * k - 1)` that `Odd (eulerE k)`
   for every `k : ℕ`, yielding `eulerE k ≠ 0` and `¬ IsEulerIrregular 2`.
3. **Pure-Kernel Certifications**: certifies exact values `eulerE 0 = 1`, `eulerE 1 = -1`,
   `eulerE 2 = 5`, `eulerE 3 = -61`, `eulerE 4 = 1385`, `eulerE 5 = -50521`, certifies
   Euler-regularity for all primes `p ∈ {2, 3, 5, 7, 11, 13, 17}`, and certifies the smallest
   Euler-irregular prime `IsEulerIrregular 19` (`k = 5`, `19 ∣ -50521`).
4. **Exact Finite Bonferroni Inclusion-Exclusion Inequalities**: defines the Euler-irregularity
   index `i_E(p) = #{k < p : 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k}` and its `r`-th factorial moment
   `M_r(x) = ∑_{p ≤ x prime} Nat.choose (i_E p) r`. Proves unconditionally for every truncation
   depth `m` and every `x` that
   `∑_{r=1}^{2m} (-1)^(r-1) M_r(x) ≤ #{p ≤ x : IsEulerIrregular p}` and the matching upper bound
   `#{p ≤ x : IsEulerIrregular p} ≤ ∑_{r=1}^{2m+1} (-1)^(r-1) M_r(x)`.
5. **Exact Alternating Exponential Limit & Two-Sided Bonferroni Squeeze**: proves unconditionally
   that `∑_{r=1}^M (-1)^(r-1) (1/2)^r / r! → 1 - Real.exp (-1 / 2)` as `M → ∞`, and deduces
   `main` from the upper (`H1`) and lower (`H2`) Poisson factorial-moment bounds.

## Reduction Hypotheses (Pairwise Independent)

- `H1`: Asymptotic upper bound `(M_r x : ℝ) / π(x) ≤ (1 / 2)^r / r! + ε` for every fixed `r ≥ 1`.
  Alone permits zero Euler-irregular primes (`M_r = 0`, density `0 ≠ 1 - exp(-1/2)`).
- `H2`: Asymptotic lower bound `(1 / 2)^r / r! - ε ≤ (M_r x : ℝ) / π(x)` for every fixed `r ≥ 1`.
  Alone permits excess divisibility (`M_r / π(x) → ∞`, density `1 ≠ 1 - exp(-1/2)`).
-/

namespace OMA.R_oeis_a120337_R1

open OMA.S_oeis_a120337

/-- Asymptotic upper bound for every `r`-th Euler-irregularity factorial moment: for each `r ≥ 1`
and `ε > 0`, eventually `M_r(x) / π(x) ≤ (1 / 2) ^ r / r! + ε`. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        Nat.choose
          (((Finset.range p).filter (fun k => 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k)).card)
          r : ℕ) : ℝ) / (Nat.primeCounting x : ℝ) ≤
      (1 / 2 : ℝ) ^ r / (r.factorial : ℝ) + ε

/-- Asymptotic lower bound for every `r`-th Euler-irregularity factorial moment: for each `r ≥ 1`
and `ε > 0`, eventually `(1 / 2) ^ r / r! - ε ≤ M_r(x) / π(x)`. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    (1 / 2 : ℝ) ^ r / (r.factorial : ℝ) - ε ≤
      ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
          Nat.choose
            (((Finset.range p).filter (fun k => 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k)).card)
            r : ℕ) : ℝ) / (Nat.primeCounting x : ℝ)

section

/-! ### Part 1: `eulerTable` Recursion, Prefix Stability, and Universal Oddness -/

private lemma eulerTable_length (k : ℕ) : (eulerTable k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [eulerTable, ih]

private lemma eulerTable_getD_eq {k m : ℕ} (hk : k ≤ m) :
    (eulerTable m).getD k 0 = eulerE k := by
  induction m with
  | zero =>
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkm : k ≤ m := Nat.le_of_lt_succ hlt
      have hklen : k < (eulerTable m).length := by
        rw [eulerTable_length]
        omega
      simp only [eulerTable, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hklen]
      simpa [List.getD_eq_getElem?_getD] using ih hkm

private lemma eulerE_succ (k : ℕ) :
    eulerE (k + 1) =
      -(∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (2 * (k + 1)) (2 * j) : ℕ) : ℤ) * eulerE j) := by
  have hlen : (eulerTable k).length = k + 1 := eulerTable_length k
  have hget : (eulerTable (k + 1)).getD (k + 1) 0 =
      -(∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (2 * (k + 1)) (2 * j) : ℕ) : ℤ) * (eulerTable k).getD j 0) := by
    simp [eulerTable, List.getD_eq_getElem?_getD, hlen]
  rw [eulerE, hget]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [eulerTable_getD_eq hjk]

private theorem eulerE_recurrence (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose (2 * k) (2 * j) : ℕ) : ℤ) * eulerE j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, eulerE_succ]
  ring

private lemma choose_two_mul_even_sum (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (2 * k) (2 * j) = 2 ^ (2 * k - 1) := by
  have h1 : (∑ i ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) i : ℤ)) = (2 : ℤ) ^ (2 * k) := by
    exact_mod_cast Nat.sum_range_choose (2 * k)
  have h2 :
      (∑ i ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ i * (Nat.choose (2 * k) i : ℤ)) = 0 := by
    simpa [mul_comm] using Int.alternating_sum_range_choose_of_ne (by omega : 2 * k ≠ 0)
  have hadd :
      ∑ i ∈ Finset.range (2 * k + 1),
        (1 + (-1 : ℤ) ^ i) * (Nat.choose (2 * k) i : ℤ) = (2 : ℤ) ^ (2 * k) := by
    have hsplit :
        ∑ i ∈ Finset.range (2 * k + 1),
          (1 + (-1 : ℤ) ^ i) * (Nat.choose (2 * k) i : ℤ) =
        (∑ i ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) i : ℤ)) +
          ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ i * (Nat.choose (2 * k) i : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit, h1, h2, add_zero]
  have hfilt :
      ∑ i ∈ Finset.range (2 * k + 1),
        (1 + (-1 : ℤ) ^ i) * (Nat.choose (2 * k) i : ℤ) =
      ∑ i ∈ (Finset.range (2 * k + 1)).filter (fun i => i % 2 = 0),
        (1 + (-1 : ℤ) ^ i) * (Nat.choose (2 * k) i : ℤ) := by
    symm
    refine Finset.sum_filter_of_ne fun i _ hne => ?_
    by_contra hodd
    have hmod : i % 2 = 1 := by omega
    have hpow : (-1 : ℤ) ^ i = -1 := by
      rw [← Nat.div_add_mod i 2, hmod, pow_add, pow_mul]
      norm_num
    apply hne
    rw [hpow]
    ring
  have hbij :
      ∑ i ∈ (Finset.range (2 * k + 1)).filter (fun i => i % 2 = 0),
        (1 + (-1 : ℤ) ^ i) * (Nat.choose (2 * k) i : ℤ) =
      2 * ∑ j ∈ Finset.range (k + 1), (Nat.choose (2 * k) (2 * j) : ℤ) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (fun j => 2 * j) (fun i => i / 2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro j _
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      omega
    · intro j _
      have hpow : (-1 : ℤ) ^ (2 * j) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hpow]
      ring
  have h2z :
      2 * (∑ j ∈ Finset.range (k + 1), (Nat.choose (2 * k) (2 * j) : ℤ)) =
        2 * (2 : ℤ) ^ (2 * k - 1) := by
    have hp : (2 : ℤ) ^ (2 * k) = 2 * (2 : ℤ) ^ (2 * k - 1) := by
      have hexp : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      ring
    linarith [hadd, hfilt, hbij, hp]
  have hnat :
      ((∑ j ∈ Finset.range (k + 1), Nat.choose (2 * k) (2 * j) : ℕ) : ℤ) =
        ((2 ^ (2 * k - 1) : ℕ) : ℤ) := by
    push_cast at h2z ⊢
    linarith
  exact Int.ofNat.inj hnat

private theorem eulerE_odd : ∀ k : ℕ, Odd (eulerE k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | m
    · exact ⟨0, by decide⟩
    · have hk : 1 ≤ m + 1 := by omega
      have hsum_mod :
          (∑ j ∈ Finset.range (m + 1),
            ((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ) * eulerE j) % 2 =
          (∑ j ∈ Finset.range (m + 1),
            ((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ)) % 2 := by
        have hdvd :
            (2 : ℤ) ∣
              (∑ j ∈ Finset.range (m + 1),
                ((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ) * eulerE j) -
              (∑ j ∈ Finset.range (m + 1),
                ((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun j hj => ?_
          have hlt : j < m + 1 := Finset.mem_range.mp hj
          obtain ⟨t, ht⟩ := ih j hlt
          refine ⟨((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ) * t, ?_⟩
          rw [ht]
          ring
        omega
      have hchoose :
          ∑ j ∈ Finset.range (m + 1), Nat.choose (2 * (m + 1)) (2 * j) =
            2 ^ (2 * (m + 1) - 1) - 1 := by
        have htot := choose_two_mul_even_sum (m + 1) hk
        rw [Finset.sum_range_succ, Nat.choose_self] at htot
        omega
      have hpow_even : 2 ∣ 2 ^ (2 * (m + 1) - 1) :=
        dvd_pow_self 2 (by omega : 2 * (m + 1) - 1 ≠ 0)
      have hpow_pos : 1 ≤ 2 ^ (2 * (m + 1) - 1) := Nat.one_le_two_pow
      have hchoose_mod :
          (∑ j ∈ Finset.range (m + 1),
            ((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ)) % 2 = 1 := by
        have hcast :
            (∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ)) =
            ((∑ j ∈ Finset.range (m + 1), Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ) := by
          push_cast
          rfl
        rw [hcast, hchoose]
        obtain ⟨u, hu⟩ := hpow_even
        have hupos : 1 ≤ u := by omega
        omega
      rw [eulerE_succ]
      have hodd_mod :
          (-(∑ j ∈ Finset.range (m + 1),
            ((Nat.choose (2 * (m + 1)) (2 * j) : ℕ) : ℤ) * eulerE j)) % 2 = 1 := by
        omega
      exact Int.odd_iff.mpr hodd_mod

private theorem eulerE_ne_zero (k : ℕ) : eulerE k ≠ 0 := by
  obtain ⟨t, ht⟩ := eulerE_odd k
  omega

private theorem not_isEulerIrregular_two : ¬ IsEulerIrregular 2 := by
  rintro ⟨_, k, hk, hdvd⟩
  obtain ⟨t, ht⟩ := eulerE_odd k
  obtain ⟨q, hq⟩ := hdvd
  omega

/-! ### Part 2: Pure-Kernel Certifications of `eulerE` and Small Primes -/

private theorem cert_eulerE_values :
    eulerE 0 = 1 ∧ eulerE 1 = -1 ∧ eulerE 2 = 5 ∧
    eulerE 3 = -61 ∧ eulerE 4 = 1385 ∧ eulerE 5 = -50521 := by
  decide

private theorem cert_not_irreg_small :
    ¬ IsEulerIrregular 3 ∧ ¬ IsEulerIrregular 5 ∧ ¬ IsEulerIrregular 7 ∧
    ¬ IsEulerIrregular 11 ∧ ¬ IsEulerIrregular 13 ∧ ¬ IsEulerIrregular 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, k, hk, hdvd⟩
    have : k = 0 := by omega
    subst this
    revert hdvd
    decide
  · rintro ⟨_, k, hk, hdvd⟩
    have : k ≤ 1 := by omega
    interval_cases k <;> (revert hdvd; decide)
  · rintro ⟨_, k, hk, hdvd⟩
    have : k ≤ 2 := by omega
    interval_cases k <;> (revert hdvd; decide)
  · rintro ⟨_, k, hk, hdvd⟩
    have : k ≤ 4 := by omega
    interval_cases k <;> (revert hdvd; decide)
  · rintro ⟨_, k, hk, hdvd⟩
    have : k ≤ 5 := by omega
    interval_cases k <;> (revert hdvd; decide)
  · rintro ⟨_, k, hk, hdvd⟩
    have : k ≤ 7 := by omega
    interval_cases k <;> (revert hdvd; decide)

private theorem cert_isEulerIrregular_19 : IsEulerIrregular 19 := by
  refine ⟨by decide, 5, by omega, ?_⟩
  decide

/-! ### Part 3: Exact Finite Bonferroni Inclusion-Exclusion Inequalities -/

private def irregIdx (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun k => 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k)).card

private def facMoment (r x : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Nat.choose (irregIdx p) r

private lemma isEulerIrregular_iff_pos_irregIdx {p : ℕ} (hp : p.Prime) :
    IsEulerIrregular p ↔ 0 < irregIdx p := by
  simp only [IsEulerIrregular, irregIdx, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨_, k, hk, hdvd⟩
    exact ⟨k, by omega, hk, hdvd⟩
  · rintro ⟨k, _, hk, hdvd⟩
    exact ⟨hp, k, hk, hdvd⟩

private lemma alternating_choose_sum {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose n r : ℝ) =
      (-1 : ℝ) ^ M * (Nat.choose (n - 1) M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : Nat.choose n (M + 1) = Nat.choose (n - 1) M + Nat.choose (n - 1) (M + 1) := by
      have hsucc : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsucc, Nat.choose_succ_succ]
    rw [hpas, Nat.cast_add]
    ring

private lemma bonferroni_pointwise_lower (n m : ℕ) :
    ∑ r ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (r - 1) * (Nat.choose n r : ℝ) ≤
      if 0 < n then (1 : ℝ) else 0 := by
  by_cases hn : 0 < n
  · rw [if_pos hn]
    have hsplit :
        (1 : ℝ) - ∑ r ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (r - 1) * (Nat.choose n r : ℝ) =
          ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * (Nat.choose n r : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_comm]
      have hshift :
          ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ (k + 1) * (Nat.choose n (k + 1) : ℝ) =
            -(∑ r ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (r - 1) * (Nat.choose n r : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun k => k + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
          omega
        · intro r hr
          simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
          omega
        · intro k _
          omega
        · intro r hr
          simp only [Finset.mem_Icc] at hr
          omega
        · intro k _
          simp only [Nat.add_sub_cancel]
          ring
      linarith
    have halt := alternating_choose_sum hn (2 * m)
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    have hnonneg : (0 : ℝ) ≤ (Nat.choose (n - 1) (2 * m) : ℝ) := Nat.cast_nonneg _
    rw [heven, one_mul] at halt
    linarith
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [if_neg (by omega)]
    have hz :
        ∑ r ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (r - 1) * (Nat.choose 0 r : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hc : Nat.choose 0 r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc]
    linarith

private lemma bonferroni_pointwise_upper (n m : ℕ) :
    (if 0 < n then (1 : ℝ) else 0) ≤
      ∑ r ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (r - 1) * (Nat.choose n r : ℝ) := by
  by_cases hn : 0 < n
  · rw [if_pos hn]
    have hsplit :
        (1 : ℝ) - ∑ r ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (r - 1) * (Nat.choose n r : ℝ) =
          ∑ r ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ r * (Nat.choose n r : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hshift :
          ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ (k + 1) * (Nat.choose n (k + 1) : ℝ) =
            -(∑ r ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (r - 1) * (Nat.choose n r : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun k => k + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
          omega
        · intro r hr
          simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
          omega
        · intro k _
          omega
        · intro r hr
          simp only [Finset.mem_Icc] at hr
          omega
        · intro k _
          simp only [Nat.add_sub_cancel]
          ring
      linarith
    have halt := alternating_choose_sum hn (2 * m + 1)
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hnonneg : (0 : ℝ) ≤ (Nat.choose (n - 1) (2 * m + 1) : ℝ) := Nat.cast_nonneg _
    rw [hodd] at halt
    linarith
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [if_neg (by omega)]
    have hz :
        ∑ r ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (r - 1) * (Nat.choose 0 r : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hc : Nat.choose 0 r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc]
    linarith

private lemma natCard_irreg_eq_sum (x : ℕ) :
    (Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} : ℝ) =
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        if 0 < irregIdx p then (1 : ℝ) else 0 := by
  classical
  have hcard :
      Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} =
        (((Finset.range (x + 1)).filter Nat.Prime).filter (fun p => 0 < irregIdx p)).card := by
    let S : Finset ℕ :=
      ((Finset.range (x + 1)).filter Nat.Prime).filter (fun p => 0 < irregIdx p)
    have hEq : {p : ℕ // p ≤ x ∧ IsEulerIrregular p} ≃ {p : ℕ // p ∈ S} :=
      { toFun := fun p =>
          ⟨p.1, by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨⟨by omega, p.2.2.1⟩, (isEulerIrregular_iff_pos_irregIdx p.2.2.1).mp p.2.2⟩⟩
        invFun := fun p =>
          ⟨p.1, by
            have hpS := p.2
            simp only [S, Finset.mem_filter, Finset.mem_range] at hpS
            exact ⟨by omega, (isEulerIrregular_iff_pos_irregIdx hpS.1.2).mpr hpS.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard]
  simp [Finset.sum_boole]

private theorem bonferroni_lower (x m : ℕ) :
    ∑ r ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (r - 1) * (facMoment r x : ℝ) ≤
      (Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} : ℝ) := by
  rw [natCard_irreg_eq_sum]
  calc
    ∑ r ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (r - 1) * (facMoment r x : ℝ)
        = ∑ r ∈ Finset.Icc 1 (2 * m),
            ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
              (-1 : ℝ) ^ (r - 1) * (Nat.choose (irregIdx p) r : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [facMoment, Nat.cast_sum, Finset.mul_sum]
    _ = ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
          ∑ r ∈ Finset.Icc 1 (2 * m),
            (-1 : ℝ) ^ (r - 1) * (Nat.choose (irregIdx p) r : ℝ) := Finset.sum_comm
    _ ≤ ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
          if 0 < irregIdx p then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun p _ => bonferroni_pointwise_lower (irregIdx p) m

private theorem bonferroni_upper (x m : ℕ) :
    (Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (r - 1) * (facMoment r x : ℝ) := by
  rw [natCard_irreg_eq_sum]
  calc
    (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        if 0 < irregIdx p then (1 : ℝ) else 0)
        ≤ ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            ∑ r ∈ Finset.Icc 1 (2 * m + 1),
              (-1 : ℝ) ^ (r - 1) * (Nat.choose (irregIdx p) r : ℝ) := by
          refine Finset.sum_le_sum fun p _ => bonferroni_pointwise_upper (irregIdx p) m
    _ = ∑ r ∈ Finset.Icc 1 (2 * m + 1),
          ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
            (-1 : ℝ) ^ (r - 1) * (Nat.choose (irregIdx p) r : ℝ) := Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (r - 1) * (facMoment r x : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [facMoment, Nat.cast_sum, Finset.mul_sum]

/-! ### Part 4: Alternating Exponential Limit & Prime Counting Positivity -/

private lemma primeCounting_pos {x : ℕ} (hx : 2 ≤ x) : 0 < Nat.primeCounting x := by
  have h2 : Nat.primeCounting 2 = 1 := by decide
  have hmono : Nat.primeCounting 2 ≤ Nat.primeCounting x := Nat.monotone_primeCounting hx
  omega

private lemma partial_exp_alt_eq (M : ℕ) :
    ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)) =
      1 - ∑ r ∈ Finset.range (M + 1), (-1 / 2 : ℝ) ^ r / (r.factorial : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hshift :
      ∑ k ∈ Finset.range M, (-1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        -(∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => k + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
      omega
    · intro r hr
      simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
      omega
    · intro k _
      omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      omega
    · intro k _
      simp only [Nat.add_sub_cancel]
      have hpow : (-1 / 2 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1)) := by
        have hrew : (-1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) := by ring
        rw [hrew, mul_pow, pow_succ]
        ring
      rw [hpow]
      ring
  linarith

private theorem tendsto_exp_alt :
    Filter.Tendsto
      (fun M : ℕ =>
        ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)))
      Filter.atTop (nhds (1 - Real.exp (-1 / 2))) := by
  have hsum : HasSum (fun r : ℕ => (-1 / 2 : ℝ) ^ r / (r.factorial : ℝ)) (Real.exp (-1 / 2)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-1 / 2 : ℝ)
  have htend :
      Filter.Tendsto
        (fun M : ℕ => ∑ r ∈ Finset.range (M + 1), (-1 / 2 : ℝ) ^ r / (r.factorial : ℝ))
        Filter.atTop (nhds (Real.exp (-1 / 2))) :=
    hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hsub :
      Filter.Tendsto
        (fun M : ℕ => 1 - ∑ r ∈ Finset.range (M + 1), (-1 / 2 : ℝ) ^ r / (r.factorial : ℝ))
        Filter.atTop (nhds (1 - Real.exp (-1 / 2))) :=
    tendsto_const_nhds.sub htend
  refine hsub.congr fun M => (partial_exp_alt_eq M).symm

/-! ### Part 5: Finite Uniform Threshold & Two-Sided Bonferroni Squeeze -/

private lemma uniform_moment_close (h1 : H1) (h2 : H2) (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : ℕ, 2 ≤ X ∧ ∀ x : ℕ, X ≤ x → ∀ r ∈ Finset.Icc 1 R,
      |(facMoment r x : ℝ) / (Nat.primeCounting x : ℝ) -
        (1 / 2 : ℝ) ^ r / (r.factorial : ℝ)| ≤ δ := by
  induction R with
  | zero =>
    refine ⟨2, le_rfl, fun _ _ r hr => ?_⟩
    simp only [Finset.mem_Icc] at hr
    omega
  | succ R ih =>
    obtain ⟨X₀, hX₀2, hX₀⟩ := ih
    obtain ⟨X₁, hX₁⟩ := h1 (R + 1) (by omega) δ hδ
    obtain ⟨X₂, hX₂⟩ := h2 (R + 1) (by omega) δ hδ
    refine ⟨max X₀ (max X₁ X₂), le_trans hX₀2 (le_max_left _ _), fun x hx r hr => ?_⟩
    have hx₀ : X₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    simp only [Finset.mem_Icc] at hr
    by_cases hlast : r = R + 1
    · subst hlast
      have hu := hX₁ x hx₁
      have hl := hX₂ x hx₂
      rw [abs_le]
      dsimp [facMoment, irregIdx]
      constructor
      · linarith [hl]
      · linarith [hu]
    · exact hX₀ x hx₀ r (Finset.mem_Icc.mpr ⟨hr.1, by omega⟩)

private lemma signed_sum_diff_le (M : ℕ) (a b : ℕ → ℝ) {δ : ℝ}
    (hclose : ∀ r ∈ Finset.Icc 1 M, |a r - b r| ≤ δ) :
    |(∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * a r) -
      (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * b r)| ≤ (M : ℝ) * δ := by
  have hsub :
      (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * a r) -
        (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * b r) =
      ∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * (a r - b r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsub]
  calc
    |∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * (a r - b r)|
        ≤ ∑ r ∈ Finset.Icc 1 M, |(-1 : ℝ) ^ (r - 1) * (a r - b r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.Icc 1 M, δ := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hclose r hr
    _ = ((Finset.Icc 1 M).card : ℝ) * δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (M : ℝ) * δ := by
          simp [Nat.card_Icc]

end

theorem main : H1 → H2 → (
    Filter.Tendsto
    (fun x : ℕ => (Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} : ℝ) / Nat.primeCounting x)
    Filter.atTop (nhds (1 - Real.exp (-1 / 2)))) := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht := (Metric.tendsto_atTop.mp tendsto_exp_alt) (ε / 2) (by linarith)
  obtain ⟨M₀, hM₀⟩ := ht
  let m : ℕ := M₀ + 1
  have h2m_ge : M₀ ≤ 2 * m := by omega
  have h2m1_ge : M₀ ≤ 2 * m + 1 := by omega
  have hS_even :
      |(∑ r ∈ Finset.Icc 1 (2 * m),
          (-1 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))) -
        (1 - Real.exp (-1 / 2))| < ε / 2 := by
    have h := hM₀ (2 * m) h2m_ge
    rwa [Real.dist_eq] at h
  have hS_odd :
      |(∑ r ∈ Finset.Icc 1 (2 * m + 1),
          (-1 : ℝ) ^ (r - 1) * ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))) -
        (1 - Real.exp (-1 / 2))| < ε / 2 := by
    have h := hM₀ (2 * m + 1) h2m1_ge
    rwa [Real.dist_eq] at h
  let δ : ℝ := ε / (2 * (2 * (m : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨X, hX2, hX⟩ := uniform_moment_close h1 h2 (2 * m + 1) hδ
  refine ⟨X, fun x hx => ?_⟩
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting x : ℝ) := by
    exact_mod_cast primeCounting_pos (le_trans hX2 hx)
  have hlow_raw := bonferroni_lower x m
  have hupp_raw := bonferroni_upper x m
  have hlow_div :
      ∑ r ∈ Finset.Icc 1 (2 * m),
        (-1 : ℝ) ^ (r - 1) * ((facMoment r x : ℝ) / (Nat.primeCounting x : ℝ)) ≤
      (Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} : ℝ) / (Nat.primeCounting x : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hlow_raw (le_of_lt hpi_pos)
    have hsum_div :
        (∑ r ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (r - 1) * (facMoment r x : ℝ)) /
          (Nat.primeCounting x : ℝ) =
        ∑ r ∈ Finset.Icc 1 (2 * m),
          (-1 : ℝ) ^ (r - 1) * ((facMoment r x : ℝ) / (Nat.primeCounting x : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    linarith
  have hupp_div :
      (Nat.card {p : ℕ // p ≤ x ∧ IsEulerIrregular p} : ℝ) / (Nat.primeCounting x : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 (2 * m + 1),
        (-1 : ℝ) ^ (r - 1) * ((facMoment r x : ℝ) / (Nat.primeCounting x : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hupp_raw (le_of_lt hpi_pos)
    have hsum_div :
        (∑ r ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (r - 1) * (facMoment r x : ℝ)) /
          (Nat.primeCounting x : ℝ) =
        ∑ r ∈ Finset.Icc 1 (2 * m + 1),
          (-1 : ℝ) ^ (r - 1) * ((facMoment r x : ℝ) / (Nat.primeCounting x : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    linarith
  have hclose_even :
      ∀ r ∈ Finset.Icc 1 (2 * m),
        |(facMoment r x : ℝ) / (Nat.primeCounting x : ℝ) -
          (1 / 2 : ℝ) ^ r / (r.factorial : ℝ)| ≤ δ := by
    intro r hr
    apply hX x hx r
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  have hdiff_even :=
    signed_sum_diff_le (2 * m)
      (fun r => (facMoment r x : ℝ) / (Nat.primeCounting x : ℝ))
      (fun r => (1 / 2 : ℝ) ^ r / (r.factorial : ℝ))
      hclose_even
  have hdiff_odd :=
    signed_sum_diff_le (2 * m + 1)
      (fun r => (facMoment r x : ℝ) / (Nat.primeCounting x : ℝ))
      (fun r => (1 / 2 : ℝ) ^ r / (r.factorial : ℝ))
      (hX x hx)
  have hbound_odd : ((2 * m + 1 : ℕ) : ℝ) * δ = ε / 2 := by
    have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    dsimp [δ]
    field_simp [hne]
  have hbound_even : ((2 * m : ℕ) : ℝ) * δ ≤ ε / 2 := by
    have hle : ((2 * m : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (2 * m)
    nlinarith [hδ, hbound_odd]
  rw [Real.dist_eq, abs_lt]
  have h1e := abs_lt.mp hS_even
  have h1o := abs_lt.mp hS_odd
  have h2e := abs_le.mp hdiff_even
  have h2o := abs_le.mp hdiff_odd
  constructor <;> linarith

end OMA.R_oeis_a120337_R1
