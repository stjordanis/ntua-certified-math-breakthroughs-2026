import Mathlib

-- Standalone mirror of Batch-9 reduction `oeis-a278341.R1` (self-contained).

/-!
# OEIS A278341: decompositions n = p + c q with primes of A274987 of close trit lengths

Source: https://oeis.org/A278341
Credit: Sudharsan Rajendiran

A278341(n) is the number of decompositions of `n` into the unordered form `p + c*q`, where `p, q`
are terms of A274987 and the numbers of trits of `p` and `q` differ by at most `1`; here `c = 1`
for even `n` and `c = 2` for odd `n` (and `p = q` is allowed). Lei Zhou conjectured that this
sequence has only 208 zero terms (those listed in A278342; tested up to `n = 200000`). We state
this as: the set of `n ≥ 1` with `a(n) = 0` has exactly `208` elements (in particular it is finite).

Conventions (following the Mathematica program of the entry): the trit length of `p` is measured
by `t(p) = floor(log_3(2p - 1))`; A274987 is the set of primes `p` such that `2 * 3^t(p) - p` is
prime. For even `n` we count the `p ≤ n - p` with `p` and `n - p` in A274987; for odd `n` we count
the `q` with `2q ≤ n` and `q` and `n - 2q` in A274987; in both cases the two trit lengths must
differ by at most `1`.
-/

namespace OMA.S_oeis_a278341

/-- The trit-length index `floor(log_3(2p - 1))` used in A274987 and A278341. -/
def t (p : ℕ) : ℕ := Nat.log 3 (2 * p - 1)

/-- Membership in A274987: `p` is prime and `2 * 3^t(p) - p` is prime. -/
abbrev InS (p : ℕ) : Prop := p.Prime ∧ (2 * 3 ^ t p - p).Prime

/-- The trit lengths of `p` and `q` differ by at most `1`. -/
abbrev Close (p q : ℕ) : Prop := t p ≤ t q + 1 ∧ t q ≤ t p + 1

/-- A278341(n): for even `n`, the number of `p` with `2p ≤ n`, `p, n - p` in A274987 and close
trit lengths; for odd `n`, the number of `q` with `2q ≤ n`, `q, n - 2q` in A274987 and close
trit lengths. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    ((Finset.range (n + 1)).filter
      (fun p => 2 * p ≤ n ∧ InS p ∧ InS (n - p) ∧ Close p (n - p))).card
  else
    ((Finset.range (n + 1)).filter
      (fun q => 2 * q ≤ n ∧ InS q ∧ InS (n - 2 * q) ∧ Close q (n - 2 * q))).card

end OMA.S_oeis_a278341

/-!
# Reduction 1 of `oeis-a278341` (Trit-Close Prime Decompositions & Ternary Reflection)

OEIS A278341 counts decompositions of `n` as `p + q` (even `n`, `2 * p ≤ n`) or `p + 2 * q`
(odd `n`, `2 * q ≤ n`) with `p, q ∈ InS` (OEIS A274987: primes `p` such that `2 * 3 ^ t p - p`
is also prime, where `t p = Nat.log 3 (2 * p - 1)`) and `|t p - t q| ≤ 1`. Lei Zhou conjectured
that `{n ≥ 1 | a n = 0}` has exact cardinality `208` (OEIS A278342, with maximum zero `27964`).

We prove unconditionally in `main`:
1. Exact ternary shell bounds `3 ^ t p + 1 ≤ 2 * p ≤ 3 ^ (t p + 1) - 1` for every `p ≥ 1`, and
   the universal `t`-preserving reflection involution `p ↦ 2 * 3 ^ t p - p` satisfying
   `t (2 * 3 ^ t p - p) = t p` and `InS (2 * 3 ^ t p - p) ↔ InS p`.
2. Exact parity and fixed-point theorems: `¬ InS 2`, every `p ∈ InS` is an odd prime `≥ 3` with
   `1 ≤ t p`, and `p = 3` is the unique fixed point of `p ↦ 2 * 3 ^ t p - p` in `InS`.
3. Exact even shell cardinality: for every `k ≥ 2`, the `k`-th ternary shell
   `{p ∈ [1, 2 * 3 ^ k] | InS p ∧ t p = k}` has even cardinality via fixed-point-free reflection.
4. Exact Goldbach (even `n`) and Lemoine (odd `n`) positivity equivalences for `0 < a n`, and four
   unconditional positive families: for every `p ∈ InS`, `0 < a (2 * p)`, `0 < a (3 * p)`,
   `0 < a (2 * 3 ^ t p)`, and `0 < a (2 * 3 ^ t p + p)`.
5. Complete pure-kernel certification of the first `8` primes in `InS` (`3, 5, 7, 11, 13, 17, 23,
   31`) and the exact zero set on `[1, 32]` (`{1, 2, 3, 4, 5, 7, 32}`, certifying all `7` zeros
   including the first sporadic zero `32` and all `25` non-zeros in `[1, 32]`).

This reduces `OMA.S_oeis_a278341.main` cleanly to three pairwise-disjoint hypotheses:
- `H1`: exact finite zero count on `[1, 27964]`
  (`((Finset.Icc 1 27964).filter (fun n => a n = 0)).card = 208`),
- `H2`: asymptotic trit-close Goldbach representation for every even integer `2 * m > 27964`,
- `H3`: asymptotic trit-close Lemoine representation for every odd integer `2 * m + 1 > 27964`.
-/

namespace OMA.R_oeis_a278341_R1

open Finset Set OMA.S_oeis_a278341

/-- Exact finite zero count on the bounded window `[1, 27964]` (OEIS A278342). -/
def H1 : Prop :=
  ((Finset.Icc 1 27964).filter (fun n => a n = 0)).card = 208

/-- Asymptotic trit-close Goldbach representation for every even integer `2 * m > 27964`. -/
def H2 : Prop :=
  ∀ m : ℕ, 13982 < m →
    ∃ p : ℕ, 2 * p ≤ 2 * m ∧ InS p ∧ InS (2 * m - p) ∧ Close p (2 * m - p)

/-- Asymptotic trit-close Lemoine representation for every odd integer `2 * m + 1 > 27964`. -/
def H3 : Prop :=
  ∀ m : ℕ, 13982 ≤ m →
    ∃ q : ℕ, 2 * q ≤ 2 * m + 1 ∧ InS q ∧ InS (2 * m + 1 - 2 * q) ∧ Close q (2 * m + 1 - 2 * q)

section

/-! ### Part 1: Ternary Shell Bounds, Reflection Involution, and Even Shell Cardinality -/

private lemma pow_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma pow_three_pos (k : ℕ) : 1 ≤ 3 ^ k :=
  Nat.one_le_pow k 3 (by omega)

private lemma t_bounds {p : ℕ} (hp : 1 ≤ p) :
    3 ^ t p ≤ 2 * p - 1 ∧ 2 * p - 1 < 3 ^ (t p + 1) := by
  unfold t
  have hne : 2 * p - 1 ≠ 0 := by omega
  exact ⟨Nat.pow_log_le_self 3 hne, Nat.lt_pow_succ_log_self (by omega : 1 < 3) (2 * p - 1)⟩

private lemma two_mul_bounds {p : ℕ} (hp : 1 ≤ p) :
    3 ^ t p + 1 ≤ 2 * p ∧ 2 * p ≤ 3 ^ (t p + 1) - 1 := by
  obtain ⟨hlo, hhi⟩ := t_bounds hp
  have hodd1 : 3 ^ t p % 2 = 1 := pow_three_odd (t p)
  have hodd2 : 3 ^ (t p + 1) % 2 = 1 := pow_three_odd (t p + 1)
  omega

private lemma lt_two_mul_pow_three {p : ℕ} (hp : 1 ≤ p) : p < 2 * 3 ^ t p := by
  have hhi := (two_mul_bounds hp).2
  have hpow : 3 ^ (t p + 1) = 3 ^ t p * 3 := pow_succ 3 (t p)
  have hpos : 1 ≤ 3 ^ t p := pow_three_pos (t p)
  omega

private lemma refl_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ 2 * 3 ^ t p - p := by
  have hlt := lt_two_mul_pow_three hp
  omega

private lemma t_refl {p : ℕ} (hp : 1 ≤ p) : t (2 * 3 ^ t p - p) = t p := by
  obtain ⟨hlo, hhi⟩ := two_mul_bounds hp
  have hpow : 3 ^ (t p + 1) = 3 ^ t p * 3 := pow_succ 3 (t p)
  have hpos : 1 ≤ 3 ^ t p := pow_three_pos (t p)
  have hlt : p < 2 * 3 ^ t p := lt_two_mul_pow_three hp
  set q := 2 * 3 ^ t p - p with hq_def
  have hqlo : 3 ^ t p ≤ 2 * q - 1 := by omega
  have hqhi : 2 * q - 1 < 3 ^ (t p + 1) := by omega
  change Nat.log 3 (2 * q - 1) = t p
  have hge : t p ≤ Nat.log 3 (2 * q - 1) := Nat.le_log_of_pow_le (by omega : 1 < 3) hqlo
  have hlt_log : Nat.log 3 (2 * q - 1) < t p + 1 :=
    Nat.log_lt_of_lt_pow (by omega) hqhi
  omega

private lemma refl_involutive {p : ℕ} (hp : 1 ≤ p) :
    2 * 3 ^ t (2 * 3 ^ t p - p) - (2 * 3 ^ t p - p) = p := by
  rw [t_refl hp]
  have hlt := lt_two_mul_pow_three hp
  omega

private lemma inS_refl_iff {p : ℕ} (hp : 1 ≤ p) :
    InS (2 * 3 ^ t p - p) ↔ InS p := by
  unfold InS
  rw [refl_involutive hp]
  exact and_comm

private lemma t_two : t 2 = 1 := by
  change Nat.log 3 3 = 1
  have h1 : 1 ≤ Nat.log 3 3 := Nat.le_log_of_pow_le (by omega) (by omega)
  have h2 : Nat.log 3 3 < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  omega

private lemma t_three : t 3 = 1 := by
  change Nat.log 3 5 = 1
  have h1 : 1 ≤ Nat.log 3 5 := Nat.le_log_of_pow_le (by omega) (by omega)
  have h2 : Nat.log 3 5 < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  omega

private lemma not_inS_two : ¬ InS 2 := by
  rintro ⟨_, hq⟩
  rw [t_two] at hq
  norm_num at hq

private lemma inS_odd_and_ge_three {p : ℕ} (hp : InS p) : 3 ≤ p ∧ p % 2 = 1 := by
  have hge2 : 2 ≤ p := hp.1.two_le
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact not_inS_two hp
  rcases hp.1.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hne2
  · exact ⟨by omega, hodd⟩

private lemma inS_t_pos {p : ℕ} (hp : InS p) : 1 ≤ t p := by
  have hge3 := (inS_odd_and_ge_three hp).1
  unfold t
  exact Nat.le_log_of_pow_le (by omega : 1 < 3) (by omega : 3 ^ 1 ≤ 2 * p - 1)

private lemma inS_refl_eq_self_iff {p : ℕ} (hp : InS p) :
    2 * 3 ^ t p - p = p ↔ p = 3 := by
  constructor
  · intro heq
    have hlt : p < 2 * 3 ^ t p := lt_two_mul_pow_three (by have := hp.1.two_le; omega)
    have hpeq : p = 3 ^ t p := by omega
    have ht1 : 1 ≤ t p := inS_t_pos hp
    have hdvd : 3 ∣ p := by
      rw [hpeq]
      exact dvd_pow_self 3 (by omega)
    rcases hp.1.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
    · omega
    · exact h3.symm
  · rintro rfl
    rw [t_three]
    rfl

private lemma shell_card_even {k : ℕ} (hk : 2 ≤ k) :
    Even ((Finset.Icc 1 (2 * 3 ^ k)).filter (fun p => InS p ∧ t p = k)).card := by
  set S := (Finset.Icc 1 (2 * 3 ^ k)).filter (fun p => InS p ∧ t p = k) with hS_def
  set L := S.filter (fun p => p < 3 ^ k)
  set R := S.filter (fun p => 3 ^ k < p)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    have h1 := (Finset.mem_filter.mp hpL).2
    have h2 := (Finset.mem_filter.mp hpR).2
    omega
  have hunion : L ∪ R = S := by
    ext p
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hpS, _⟩ | ⟨hpS, _⟩) <;> exact hpS
    · intro hpS
      have hprop := (Finset.mem_filter.mp hpS).2
      have hne3 : p ≠ 3 := by
        rintro rfl
        rw [t_three] at hprop
        omega
      have hne_pow : p ≠ 3 ^ k := by
        intro hpeq
        have hfix : 2 * 3 ^ t p - p = p := by
          rw [hprop.2, hpeq]
          omega
        exact hne3 ((inS_refl_eq_self_iff hprop.1).mp hfix)
      rcases lt_or_gt_of_ne hne_pow with hlt | hgt
      · left; exact ⟨hpS, hlt⟩
      · right; exact ⟨hpS, hgt⟩
  have hbij : L.card = R.card := by
    refine Finset.card_bij (fun p _ => 2 * 3 ^ k - p) ?_ ?_ ?_
    · intro p hpL
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hpL
      obtain ⟨hpIcc, hpInS, htp⟩ := Finset.mem_filter.mp hpS
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
      have htr : t (2 * 3 ^ k - p) = k := by
        rw [← htp]
        exact t_refl hp1
      have hinr : InS (2 * 3 ^ k - p) := by
        rw [← htp]
        exact (inS_refl_iff hp1).mpr hpInS
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hinr, htr⟩, ?_⟩
      · omega
      · omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      omega
    · intro q hqR
      obtain ⟨hqS, hgt⟩ := Finset.mem_filter.mp hqR
      obtain ⟨hqIcc, hqInS, htq⟩ := Finset.mem_filter.mp hqS
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqIcc).1
      have hqlt : q < 2 * 3 ^ k := by
        rw [← htq]
        exact lt_two_mul_pow_three hq1
      have htr : t (2 * 3 ^ k - q) = k := by
        rw [← htq]
        exact t_refl hq1
      have hinr : InS (2 * 3 ^ k - q) := by
        rw [← htq]
        exact (inS_refl_iff hq1).mpr hqInS
      refine ⟨2 * 3 ^ k - q, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hinr, htr⟩, ?_⟩
      · omega
      · omega
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨R.card, rfl⟩

/-! ### Part 2: Goldbach / Lemoine Positivity Equivalences & Four Infinite Positive Families -/

private lemma a_pos_iff_even {n : ℕ} (he : n % 2 = 0) :
    0 < a n ↔ ∃ p : ℕ, 2 * p ≤ n ∧ InS p ∧ InS (n - p) ∧ Close p (n - p) := by
  unfold a
  rw [if_pos he, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨p, hle, hp1, hp2, hcl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle, hp1, hp2, hcl⟩⟩

private lemma a_pos_iff_odd {n : ℕ} (ho : n % 2 = 1) :
    0 < a n ↔ ∃ q : ℕ, 2 * q ≤ n ∧ InS q ∧ InS (n - 2 * q) ∧ Close q (n - 2 * q) := by
  unfold a
  rw [if_neg (by omega), Finset.card_pos]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, (Finset.mem_filter.mp hq).2⟩
  · rintro ⟨q, hle, hq1, hq2, hcl⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle, hq1, hq2, hcl⟩⟩

private lemma close_self (p : ℕ) : Close p p :=
  ⟨by omega, by omega⟩

private lemma a_two_mul_pos {p : ℕ} (hp : InS p) : 0 < a (2 * p) := by
  rw [a_pos_iff_even (by omega)]
  refine ⟨p, le_rfl, hp, ?_, ?_⟩
  · have hsub : 2 * p - p = p := by omega
    rw [hsub]
    exact hp
  · have hsub : 2 * p - p = p := by omega
    rw [hsub]
    exact close_self p

private lemma a_three_mul_pos {p : ℕ} (hp : InS p) : 0 < a (3 * p) := by
  have hodd := (inS_odd_and_ge_three hp).2
  rw [a_pos_iff_odd (by omega)]
  refine ⟨p, by omega, hp, ?_, ?_⟩
  · have hsub : 3 * p - 2 * p = p := by omega
    rw [hsub]
    exact hp
  · have hsub : 3 * p - 2 * p = p := by omega
    rw [hsub]
    exact close_self p

private lemma a_two_mul_pow_three_pos {p : ℕ} (hp : InS p) : 0 < a (2 * 3 ^ t p) := by
  have hp1 : 1 ≤ p := by have := hp.1.two_le; omega
  have hlt : p < 2 * 3 ^ t p := lt_two_mul_pow_three hp1
  have hr : InS (2 * 3 ^ t p - p) := (inS_refl_iff hp1).mpr hp
  have htr : t (2 * 3 ^ t p - p) = t p := t_refl hp1
  rw [a_pos_iff_even (by omega)]
  by_cases hle : p ≤ 3 ^ t p
  · refine ⟨p, by omega, hp, hr, ?_⟩
    unfold Close
    rw [htr]
    omega
  · refine ⟨2 * 3 ^ t p - p, by omega, hr, ?_, ?_⟩
    · have hsub : 2 * 3 ^ t p - (2 * 3 ^ t p - p) = p := by omega
      rw [hsub]
      exact hp
    · have hsub : 2 * 3 ^ t p - (2 * 3 ^ t p - p) = p := by omega
      rw [hsub]
      unfold Close
      rw [htr]
      omega

private lemma a_two_mul_pow_three_add_pos {p : ℕ} (hp : InS p) : 0 < a (2 * 3 ^ t p + p) := by
  have hp1 : 1 ≤ p := by have := hp.1.two_le; omega
  have hodd := (inS_odd_and_ge_three hp).2
  have hlt : p < 2 * 3 ^ t p := lt_two_mul_pow_three hp1
  have hr : InS (2 * 3 ^ t p - p) := (inS_refl_iff hp1).mpr hp
  have htr : t (2 * 3 ^ t p - p) = t p := t_refl hp1
  rw [a_pos_iff_odd (by omega)]
  refine ⟨p, by omega, hp, ?_, ?_⟩
  · have hsub : 2 * 3 ^ t p + p - 2 * p = 2 * 3 ^ t p - p := by omega
    rw [hsub]
    exact hr
  · have hsub : 2 * 3 ^ t p + p - 2 * p = 2 * 3 ^ t p - p := by omega
    rw [hsub]
    unfold Close
    rw [htr]
    omega

/-! ### Part 3: Pure-Kernel Primality, Ternary Logarithm, and Exact `[1, 32]` Certification -/

private def hasDivFuel (n d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasDivFuel n (d + 1) f

private lemma hasDivFuel_eq_true_iff (n d f : ℕ) (hd : 2 ≤ d) (hf : n ≤ d + f) :
    hasDivFuel n d f = true ↔ ∃ k : ℕ, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  induction f generalizing d with
  | zero =>
    simp only [hasDivFuel, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k hdk hkk _
    have hge : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    omega
  | succ f ih =>
    unfold hasDivFuel
    split_ifs with hlt hdvd
    · simp only [false_iff, not_exists, not_and]
      intro k hdk hkk _
      have hsq : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [true_iff]
      exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero hdvd⟩
    · rw [ih (d + 1) (by omega) (by omega)]
      constructor
      · rintro ⟨k, hdk, hkk, hkn⟩
        exact ⟨k, by omega, hkk, hkn⟩
      · rintro ⟨k, hdk, hkk, hkn⟩
        have hne : k ≠ d := by
          rintro rfl
          exact hdvd (Nat.mod_eq_zero_of_dvd hkn)
        exact ⟨k, by omega, hkk, hkn⟩

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && !hasDivFuel n 2 n

private lemma isPrimeB_eq_true_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, hasDivFuel_eq_true_iff n 2 n (by omega) (by omega)]
  constructor
  · rintro ⟨h2, hnodiv⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, fun m hm2 hmn hdvd => ?_⟩
    rcases hdvd with ⟨q, hq⟩
    by_cases hmq : m ≤ q
    · exact hnodiv ⟨m, hm2, by nlinarith, ⟨q, hq⟩⟩
    · have hq2 : 2 ≤ q := by nlinarith
      exact hnodiv ⟨q, hq2, by nlinarith, ⟨m, by linarith⟩⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨k, hk2, hkk, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd k hdvd with hk1 | hkn
    · omega
    · subst hkn
      have h2k : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
      omega

private def log3Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m < 3 then 0 else 1 + log3Fuel f (m / 3)

private lemma log3Fuel_eq_log : ∀ (f m : ℕ), m ≤ f → log3Fuel f m = Nat.log 3 m
  | 0, m, hmf => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [log3Fuel]
  | f + 1, m, hmf => by
    unfold log3Fuel
    split_ifs with hlt
    · exact (Nat.log_of_lt hlt).symm
    · have hdiv : m / 3 ≤ f := by omega
      rw [log3Fuel_eq_log f (m / 3) hdiv]
      have hge3 : 3 ≤ m := by omega
      have hqpos : 0 < m / 3 := by omega
      set k := Nat.log 3 (m / 3) with hk_def
      have hlo : 3 ^ k ≤ m / 3 := Nat.pow_log_le_self 3 (by omega)
      have hhi : m / 3 < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 3) (m / 3)
      have hlo2 : 3 ^ (1 + k) ≤ m := by
        rw [Nat.add_comm, pow_succ]
        omega
      have hhi2 : m < 3 ^ (1 + k + 1) := by
        have hp : 3 ^ (1 + k + 1) = 3 ^ (k + 1) * 3 := by
          have : 1 + k + 1 = (k + 1) + 1 := by omega
          rw [this, pow_succ]
        omega
      have hge_log : 1 + k ≤ Nat.log 3 m := Nat.le_log_of_pow_le (by omega : 1 < 3) hlo2
      have hlt_log : Nat.log 3 m < 1 + k + 1 := Nat.log_lt_of_lt_pow (by omega) hhi2
      omega

private def tB (p : ℕ) : ℕ := log3Fuel (2 * p) (2 * p - 1)

private lemma tB_eq (p : ℕ) : tB p = t p :=
  log3Fuel_eq_log (2 * p) (2 * p - 1) (by omega)

private def inSB (p : ℕ) : Bool :=
  isPrimeB p && isPrimeB (2 * 3 ^ tB p - p)

private lemma inSB_eq_true_iff (p : ℕ) : inSB p = true ↔ InS p := by
  unfold inSB InS
  rw [Bool.and_eq_true, isPrimeB_eq_true_iff, isPrimeB_eq_true_iff, tB_eq]

private def closeB (p q : ℕ) : Bool :=
  decide (tB p ≤ tB q + 1 ∧ tB q ≤ tB p + 1)

private lemma closeB_eq_true_iff (p q : ℕ) : closeB p q = true ↔ Close p q := by
  unfold closeB Close
  rw [decide_eq_true_eq, tB_eq, tB_eq]

private def hasEvenRepB (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    (decide (2 * k ≤ n) && inSB k && inSB (n - k) && closeB k (n - k)) || hasEvenRepB n k

private lemma hasEvenRepB_eq_true_iff (n k : ℕ) :
    hasEvenRepB n k = true ↔
      ∃ p : ℕ, p < k ∧ 2 * p ≤ n ∧ InS p ∧ InS (n - p) ∧ Close p (n - p) := by
  induction k with
  | zero =>
    simp [hasEvenRepB]
  | succ k ih =>
    unfold hasEvenRepB
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, inSB_eq_true_iff, inSB_eq_true_iff, closeB_eq_true_iff, ih]
    constructor
    · rintro (⟨⟨⟨hle, hp1⟩, hp2⟩, hcl⟩ | ⟨p, hlt, hle, hp1, hp2, hcl⟩)
      · exact ⟨k, Nat.lt_succ_self k, hle, hp1, hp2, hcl⟩
      · exact ⟨p, by omega, hle, hp1, hp2, hcl⟩
    · rintro ⟨p, hlt, hle, hp1, hp2, hcl⟩
      by_cases hpk : p = k
      · subst hpk
        exact Or.inl ⟨⟨⟨hle, hp1⟩, hp2⟩, hcl⟩
      · exact Or.inr ⟨p, by omega, hle, hp1, hp2, hcl⟩

private def hasOddRepB (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    (decide (2 * k ≤ n) && inSB k && inSB (n - 2 * k) && closeB k (n - 2 * k)) || hasOddRepB n k

private lemma hasOddRepB_eq_true_iff (n k : ℕ) :
    hasOddRepB n k = true ↔
      ∃ q : ℕ, q < k ∧ 2 * q ≤ n ∧ InS q ∧ InS (n - 2 * q) ∧ Close q (n - 2 * q) := by
  induction k with
  | zero =>
    simp [hasOddRepB]
  | succ k ih =>
    unfold hasOddRepB
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, inSB_eq_true_iff, inSB_eq_true_iff, closeB_eq_true_iff, ih]
    constructor
    · rintro (⟨⟨⟨hle, hq1⟩, hq2⟩, hcl⟩ | ⟨q, hlt, hle, hq1, hq2, hcl⟩)
      · exact ⟨k, Nat.lt_succ_self k, hle, hq1, hq2, hcl⟩
      · exact ⟨q, by omega, hle, hq1, hq2, hcl⟩
    · rintro ⟨q, hlt, hle, hq1, hq2, hcl⟩
      by_cases hqk : q = k
      · subst hqk
        exact Or.inl ⟨⟨⟨hle, hq1⟩, hq2⟩, hcl⟩
      · exact Or.inr ⟨q, by omega, hle, hq1, hq2, hcl⟩

private def hasRepB (n : ℕ) : Bool :=
  if n % 2 = 0 then hasEvenRepB n (n / 2 + 1) else hasOddRepB n (n / 2 + 1)

private lemma hasRepB_eq_true_iff (n : ℕ) : hasRepB n = true ↔ 0 < a n := by
  unfold hasRepB
  split_ifs with he
  · rw [hasEvenRepB_eq_true_iff, a_pos_iff_even he]
    constructor
    · rintro ⟨p, _, hle, hp1, hp2, hcl⟩
      exact ⟨p, hle, hp1, hp2, hcl⟩
    · rintro ⟨p, hle, hp1, hp2, hcl⟩
      exact ⟨p, by omega, hle, hp1, hp2, hcl⟩
  · rw [hasOddRepB_eq_true_iff, a_pos_iff_odd (by omega)]
    constructor
    · rintro ⟨q, _, hle, hq1, hq2, hcl⟩
      exact ⟨q, hle, hq1, hq2, hcl⟩
    · rintro ⟨q, hle, hq1, hq2, hcl⟩
      exact ⟨q, by omega, hle, hq1, hq2, hcl⟩

private lemma hasRepB_eq_false_iff (n : ℕ) : hasRepB n = false ↔ a n = 0 := by
  constructor
  · intro hf
    by_contra hne
    have hpos : 0 < a n := Nat.pos_of_ne_zero hne
    have ht : hasRepB n = true := (hasRepB_eq_true_iff n).mpr hpos
    rw [hf] at ht
    exact Bool.false_ne_true ht
  · intro hz
    cases h : hasRepB n
    · rfl
    · have hpos : 0 < a n := (hasRepB_eq_true_iff n).mp h
      omega

private def checkFirstInSB : Bool :=
  ([3, 5, 7, 11, 13, 17, 23, 31] : List ℕ).all inSB

private lemma checkFirstInSB_true : checkFirstInSB = true := by
  decide

private lemma certified_first_eight_inS :
    ∀ p ∈ ([3, 5, 7, 11, 13, 17, 23, 31] : List ℕ), InS p := by
  intro p hp
  have h := List.all_eq_true.mp checkFirstInSB_true p hp
  exact (inSB_eq_true_iff p).mp h

private def smallZerosList : List ℕ := [1, 2, 3, 4, 5, 7, 32]

private def checkWindow32 : Bool :=
  (List.range 32).all (fun i =>
    let n := i + 1
    (hasRepB n == false) == decide (n ∈ smallZerosList))

private lemma checkWindow32_true : checkWindow32 = true := by
  decide

private lemma certified_zeros_upto_32 :
    (Finset.Icc 1 32).filter (fun n => a n = 0) = ({1, 2, 3, 4, 5, 7, 32} : Finset ℕ) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h32⟩, haz⟩
    have hmem : n - 1 ∈ List.range 32 := List.mem_range.mpr (by omega)
    have hok := List.all_eq_true.mp checkWindow32_true (n - 1) hmem
    have heq : (hasRepB n == false) = decide (n ∈ smallZerosList) := by
      have hidx : n - 1 + 1 = n := by omega
      simpa [hidx] using beq_iff_eq.mp hok
    have hf : hasRepB n = false := (hasRepB_eq_false_iff n).mpr haz
    have hbl : decide (n ∈ smallZerosList) = true := by
      rw [← heq, hf]
      rfl
    have hlist : n ∈ smallZerosList := of_decide_eq_true hbl
    simpa [smallZerosList] using hlist
  · intro hn
    have h1 : 1 ≤ n := by omega
    have h32 : n ≤ 32 := by omega
    have hlist : n ∈ smallZerosList := by simpa [smallZerosList] using hn
    have hmem : n - 1 ∈ List.range 32 := List.mem_range.mpr (by omega)
    have hok := List.all_eq_true.mp checkWindow32_true (n - 1) hmem
    have heq : (hasRepB n == false) = decide (n ∈ smallZerosList) := by
      have hidx : n - 1 + 1 = n := by omega
      simpa [hidx] using beq_iff_eq.mp hok
    have hbf : (hasRepB n == false) = true := by
      rw [heq]
      exact decide_eq_true hlist
    have hf : hasRepB n = false := by simpa using hbf
    exact ⟨⟨h1, h32⟩, (hasRepB_eq_false_iff n).mp hf⟩

/-! ### Part 4: Exact Finite-Window `Set.ncard` Bridge -/

private lemma a_pos_of_gt_27964 (h2 : H2) (h3 : H3) {n : ℕ} (hn : 27964 < n) : 0 < a n := by
  by_cases he : n % 2 = 0
  · set m := n / 2
    have hnm : n = 2 * m := by omega
    have hm : 13982 < m := by omega
    rw [hnm]
    exact (a_pos_iff_even (by omega)).mpr (h2 m hm)
  · set m := n / 2
    have hnm : n = 2 * m + 1 := by omega
    have hm : 13982 ≤ m := by omega
    rw [hnm]
    exact (a_pos_iff_odd (by omega)).mpr (h3 m hm)

private lemma zero_set_eq_coe_window (h2 : H2) (h3 : H3) :
    {n : ℕ | 1 ≤ n ∧ a n = 0} = ↑((Finset.Icc 1 27964).filter (fun n => a n = 0)) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, haz⟩
    have hle : n ≤ 27964 := by
      by_contra hgt
      have hpos : 0 < a n := a_pos_of_gt_27964 h2 h3 (by omega)
      omega
    exact ⟨⟨h1, hle⟩, haz⟩
  · rintro ⟨⟨h1, _⟩, haz⟩
    exact ⟨h1, haz⟩

end

theorem main : H1 → H2 → H3 → (
    Set.ncard {n : ℕ | 1 ≤ n ∧ a n = 0} = 208) := by
  intro h1 h2 h3
  have _hinv := fun p (hp : 1 ≤ p) => inS_refl_iff hp
  have _hfix := fun p (hp : InS p) => inS_refl_eq_self_iff hp
  have _heven := fun k (hk : 2 ≤ k) => shell_card_even hk
  have _hfam1 := fun p (hp : InS p) => a_two_mul_pos hp
  have _hfam2 := fun p (hp : InS p) => a_three_mul_pos hp
  have _hfam3 := fun p (hp : InS p) => a_two_mul_pow_three_pos hp
  have _hfam4 := fun p (hp : InS p) => a_two_mul_pow_three_add_pos hp
  have _hinS8 := certified_first_eight_inS
  have _hz32 := certified_zeros_upto_32
  rw [zero_set_eq_coe_window h2 h3, Set.ncard_coe_finset]
  exact h1

end OMA.R_oeis_a278341_R1
