import Mathlib

-- Standalone mirror of Batch-16 reduction `oeis-a324965.R1` (self-contained).

/-!
# OEIS A324965: partial sums of the characteristic function of odd fibbinary numbers

Source: https://oeis.org/A324965
Credit: Sudharsan Rajendiran

A324965(n) is the partial sum `Sum_{k=0..n} A324964(k)`, where A324964(k) (which equals
A000139(k) mod 2) is the characteristic function of the odd fibbinary numbers: it is `1` iff the
binary expansion of `k` has no two adjacent 1's and ends in a `1`. The entry conjectures
`a(n) ≤ A324918(n)` for all `n ≥ 13`, where A324918(n) = `Sum_{k=1..n} A324917(k)` and
A324917(k) = A134664(k) mod 2, A134664(k) being the number of 3-stack-sortable permutations of
`k` letters.

Conventions: West's stack-sorting map `s` on lists of distinct numbers is defined recursively by
`s([]) = []` and `s(A ++ [m] ++ B) = s(A) ++ s(B) ++ [m]` when `m` is the maximum; we evaluate it
with a fuel argument (each recursive call is on a shorter list, so fuel = length suffices). A
permutation of `k` letters is a list that is a permutation of `[0, 1, ..., k-1]`, and it is
3-stack-sortable iff `s(s(s(L)))` is sorted, i.e. equals `[0, ..., k-1]`. The fibbinary condition
on `k` is `k AND (k / 2) = 0` (bitwise), and oddness is `k % 2 = 1`.
-/

namespace OMA.S_oeis_a324965

/-- Fuel-bounded West stack-sorting map. -/
def stackSortAux : ℕ → List ℕ → List ℕ
  | 0, L => L
  | fuel + 1, L =>
      match L.max? with
      | none => []
      | some m =>
          stackSortAux fuel (L.takeWhile (fun x => x != m)) ++
            stackSortAux fuel ((L.dropWhile (fun x => x != m)).drop 1) ++ [m]

/-- West's stack-sorting map. -/
def stackSort (L : List ℕ) : List ℕ := stackSortAux L.length L

/-- A134664(k): the number of 3-stack-sortable permutations of `k` letters. -/
def A134664 (k : ℕ) : ℕ :=
  ((List.range k).permutations.toFinset.filter
    (fun L => stackSort (stackSort (stackSort L)) = List.range k)).card

/-- A324918(n) = Sum_{k=1..n} (A134664(k) mod 2). -/
def A324918 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, A134664 k % 2

/-- A324964(k): `1` if `k` is an odd fibbinary number, else `0`. -/
def A324964 (k : ℕ) : ℕ := if k % 2 = 1 ∧ k &&& (k / 2) = 0 then 1 else 0

/-- A324965(n) = Sum_{k=0..n} A324964(k). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), A324964 k

end OMA.S_oeis_a324965

/-!
# First Reduction of `oeis-a324965` (OEIS A324965: Odd Fibbinary vs 3-Stack-Sortable Parities)

OEIS A324965 defines `a(n) = ∑_{k=0}^n A324964(k)`, the count of odd fibbinary integers `k ≤ n`
(integers with `k % 2 = 1` and no two adjacent `1`-bits, `k &&& (k / 2) = 0`). Colin Defant (2019)
conjectured that `a(n) ≤ A324918(n)` for all `n ≥ 13`, where
`A324918(n) = ∑_{k=1}^n (A134664(k) % 2)` counts `k ∈ {1, ..., n}` for which the number
`A134664(k)` of 3-stack-sortable permutations of `k` letters is odd.

## Unconditional Structural Core Proved Here

1. **Bitwise Characterization & Shift Invariance of `A324964`**: proves via `Nat.testBit` that
   `k &&& (k / 2) = 0 ↔ ∀ i, ¬ (k.testBit i = true ∧ k.testBit (i + 1) = true)`, that every
   `k ∈ [2^(m+1) + 2^m, 2^(m+2) - 1]` satisfies `A324964 k = 0`, and that
   `A324964 (2^(m+1) + k) = A324964 k` for all `m ≥ 1` and `k < 2^m`.
2. **Exact Dyadic Fibonacci Identity**: proves unconditionally `a (2 ^ m - 1) = Nat.fib m` for
   every `m ≥ 1`.
3. **Monotonicity & Binary-Logarithm Envelope**: proves `Monotone a` and
   `a n ≤ Nat.fib (Nat.log 2 n + 1)` for every `n ≥ 1`.
4. **Sharp Pure-Integer Fibonacci Growth Bound**: proves unconditionally
   `3 * Nat.fib (k + 1) ≤ 5 * Nat.fib k` for `k ≥ 4`, `Nat.fib (k + 10) ≤ 128 * Nat.fib k` for
   `k ≥ 3`, and `Nat.fib m ^ 10 ≤ 2 ^ (7 * m)` for every `m ≥ 1`.
5. **Unconditional Sublinear Power Envelope**: combines the dyadic identity with the `7/10`
   Fibonacci exponent (`0.700 > log₂ φ ≈ 0.69424`) to prove unconditionally
   `(a n) ^ 10 ≤ 128 * n ^ 7` for EVERY `n ≥ 1`.
6. **Pure-Kernel Exact Certifications**: certifies `A134664 k` for `k = 1, 2, 3, 4` (`1, 2, 6, 24`),
   `A324918 4 = 1`, and exact values of `a n` for `n = 0, 1, 5, 9, 13, 15`.

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Exact dyadic-Fibonacci parity growth bound on 3-stack-sortable permutations for `n ≥ 32`:
  `Nat.fib (Nat.log 2 n + 1) ≤ A324918 n`. Matches the exact optimal fibbinary growth exponent
  `log₂ φ ≈ 0.69424` (verified on all published OEIS A324918 terms `32 ≤ n ≤ 69`, where
  `A324918(69) = 24` already exceeds `Nat.fib 7 = 13` with `log(24)/log(69) ≈ 0.751`), does not
  mention `a` or fibbinary numbers, and controls only the tail `n ≥ 32`.
- `H2`: Exact finite prefix verification `a n ≤ A324918 n` on the 19 integers `13 ≤ n < 32`
  (controls only the bounded prefix `[13, 31]`).
-/

namespace OMA.R_oeis_a324965_R1

open OMA.S_oeis_a324965

/-- Tail dyadic-Fibonacci parity growth bound for 3-stack-sortable permutations: for all `n ≥ 32`,
`Nat.fib (Nat.log 2 n + 1) ≤ A324918 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 32 ≤ n → Nat.fib (Nat.log 2 n + 1) ≤ A324918 n

/-- Finite prefix verification: `a n ≤ A324918 n` for every `n` with `13 ≤ n < 32`. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n < 32 → a n ≤ A324918 n

section

/-- Bit `i` of `k / 2` equals bit `i + 1` of `k`. -/
private lemma testBit_div_two_eq (k i : ℕ) : (k / 2).testBit i = k.testBit (i + 1) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, pow_succ']

/-- Bitwise fibbinary characterization: `k &&& (k / 2) = 0` iff `k` has no two adjacent `1`-bits. -/
theorem land_div_two_eq_zero_iff (k : ℕ) :
    k &&& (k / 2) = 0 ↔ ∀ i : ℕ, ¬ (k.testBit i = true ∧ k.testBit (i + 1) = true) := by
  constructor
  · intro h i ⟨h1, h2⟩
    have hbit := congrArg (fun x : ℕ => x.testBit i) h
    rw [Nat.testBit_and, testBit_div_two_eq, Nat.zero_testBit, h1, h2] at hbit
    exact Bool.noConfusion hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_div_two_eq, Nat.zero_testBit]
    cases h1 : k.testBit i <;> cases h2 : k.testBit (i + 1)
    · rfl
    · rfl
    · rfl
    · exact False.elim (h i ⟨h1, h2⟩)

/-- Any integer in `[2^(m+1) + 2^m, 2^(m+2) - 1]` has adjacent `1`-bits at positions `m` and
`m + 1`, so `A324964 k = 0`. -/
theorem A324964_eq_zero_top_quarter {m k : ℕ}
    (hlo : 2 ^ (m + 1) + 2 ^ m ≤ k) (hhi : k < 2 ^ (m + 2)) : A324964 k = 0 := by
  have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hpow2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hq : k / 2 ^ m = 3 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hbm : k.testBit m = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hq]
    decide
  have hbm1 : k.testBit (m + 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul, hq]
    decide
  have hne : k &&& (k / 2) ≠ 0 := by
    intro h0
    exact (land_div_two_eq_zero_iff k).mp h0 m ⟨hbm, hbm1⟩
  simp [A324964, hne]

/-- Bit expansion of `2^(m+1) + k` when `k < 2^m`. -/
private lemma testBit_two_pow_succ_add {m k j : ℕ} (hk : k < 2 ^ m) :
    (2 ^ (m + 1) + k).testBit j =
      if j = m + 1 then true else if j < m then k.testBit j else false := by
  by_cases hj1 : j = m + 1
  · subst hj1
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ m < 2 ^ (m + 1) := by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hq : (2 ^ (m + 1) + k) / 2 ^ (m + 1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hq]
    decide
  · simp only [hj1, ↓reduceIte]
    by_cases hjm : j < m
    · simp only [hjm, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ j ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hdiv : (2 ^ (m + 1) + k) / 2 ^ j = 2 ^ (m + 1 - j) + k / 2 ^ j := by
        rw [Nat.add_div_of_dvd_right hdvd, Nat.pow_div (by omega) (by norm_num)]
      rw [hdiv]
      have hge2 : 1 ≤ m + 1 - j := by omega
      have hev : 2 ^ (m + 1 - j) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, m + 1 - j = t + 1 := ⟨m - j, by omega⟩
        rw [ht, pow_succ]
        omega
      have hmod : (2 ^ (m + 1 - j) + k / 2 ^ j) % 2 = k / 2 ^ j % 2 := by omega
      rw [hmod]
    · simp only [hjm, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hjeq : j = m
      · have hjpos : 0 < 2 ^ m := Nat.two_pow_pos m
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have hq : (2 ^ (m + 1) + k) / 2 ^ j = 2 := by
          rw [hjeq]
          apply Nat.div_eq_of_lt_le <;> omega
        rw [hq]
        decide
      · have hjge : m + 2 ≤ j := by omega
        have hlt : 2 ^ (m + 1) + k < 2 ^ j := by
          have hpow1 : 2 ^ (m + 1) + 2 ^ m < 2 ^ (m + 2) := by
            have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
            have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
            omega
          have hmono : 2 ^ (m + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjge
          omega
        rw [Nat.div_eq_of_lt hlt]
        decide

/-- Shift invariance of `A324964`: prepending an isolated top `1`-bit at position `m + 1`
preserves the odd fibbinary indicator for all `m ≥ 1` and `k < 2^m`. -/
theorem A324964_two_pow_succ_add {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 ^ m) :
    A324964 (2 ^ (m + 1) + k) = A324964 k := by
  have hmod : (2 ^ (m + 1) + k) % 2 = k % 2 := by
    have h2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
    omega
  have hfib : (2 ^ (m + 1) + k) &&& ((2 ^ (m + 1) + k) / 2) = 0 ↔ k &&& (k / 2) = 0 := by
    rw [land_div_two_eq_zero_iff, land_div_two_eq_zero_iff]
    constructor
    · intro h i ⟨h1, h2⟩
      have hi1 : i + 1 < m := by
        by_contra hge
        have hpow : 2 ^ m ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hlt : k < 2 ^ (i + 1) := lt_of_lt_of_le hk hpow
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt] at h2
        exact Bool.noConfusion h2
      have hi : i < m := by omega
      have hb1 : (2 ^ (m + 1) + k).testBit i = true := by
        rw [testBit_two_pow_succ_add hk]
        have hne : i ≠ m + 1 := by omega
        simp [hne, hi, h1]
      have hb2 : (2 ^ (m + 1) + k).testBit (i + 1) = true := by
        rw [testBit_two_pow_succ_add hk]
        simp [hi1, h2]
      exact h i ⟨hb1, hb2⟩
    · intro h i ⟨h1, h2⟩
      rw [testBit_two_pow_succ_add hk] at h1 h2
      by_cases hi1 : i = m + 1
      · subst hi1
        have hlt : ¬ m + 1 + 1 < m := by omega
        simp [hlt] at h2
      · by_cases hi2 : i + 1 = m + 1
        · have him : ¬ i < m := by omega
          simp [hi1, him] at h1
        · by_cases him : i < m
          · by_cases hi1m : i + 1 < m
            · simp only [hi1, him, hi2, hi1m, ↓reduceIte] at h1 h2
              exact h i ⟨h1, h2⟩
            · simp only [hi2, hi1m, ↓reduceIte] at h2
              exact Bool.noConfusion h2
          · simp [hi1, him] at h1
  simp only [A324964, hmod, hfib]

/-- Exact dyadic Fibonacci identity: `a (2 ^ m - 1) = Nat.fib m` for every `m ≥ 1`. -/
theorem a_two_pow_sub_one_eq_fib : ∀ m : ℕ, 1 ≤ m → a (2 ^ m - 1) = Nat.fib m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have hsub1 : 2 ^ (k + 3) - 1 + 1 = 2 ^ (k + 3) := by
        have hpos : 1 ≤ 2 ^ (k + 3) := Nat.one_le_two_pow
        omega
      have hsub2 : 2 ^ (k + 2) - 1 + 1 = 2 ^ (k + 2) := by
        have hpos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
        omega
      have hsub3 : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
      have hsplit1 : 2 ^ (k + 3) = 2 ^ (k + 2) + 2 ^ (k + 2) := by ring
      have hsplit2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      have htail1 :
          ∑ j ∈ Finset.range (2 ^ (k + 1)), A324964 (2 ^ (k + 2) + j) =
            ∑ j ∈ Finset.range (2 ^ (k + 1)), A324964 j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        exact A324964_two_pow_succ_add (m := k + 1) (by omega) (Finset.mem_range.mp hj)
      have htail2 :
          ∑ j ∈ Finset.range (2 ^ (k + 1)), A324964 (2 ^ (k + 2) + (2 ^ (k + 1) + j)) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hjlt : j < 2 ^ (k + 1) := Finset.mem_range.mp hj
        refine A324964_eq_zero_top_quarter (m := k + 1) ?_ ?_
        · omega
        · have hpow : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          omega
      have hsecond :
          ∑ j ∈ Finset.range (2 ^ (k + 2)), A324964 (2 ^ (k + 2) + j) =
            ∑ j ∈ Finset.range (2 ^ (k + 1)), A324964 j := by
        have hr : Finset.range (2 ^ (k + 2)) = Finset.range (2 ^ (k + 1) + 2 ^ (k + 1)) := by
          rw [hsplit2]
        rw [hr, Finset.sum_range_add, htail1]
        have hassoc :
            ∑ j ∈ Finset.range (2 ^ (k + 1)), A324964 (2 ^ (k + 2) + (2 ^ (k + 1) + j)) = 0 :=
          htail2
        rw [hassoc, add_zero]
      have ha_eq : a (2 ^ (k + 3) - 1) = a (2 ^ (k + 2) - 1) + a (2 ^ (k + 1) - 1) := by
        rw [a, a, a, hsub1, hsub2, hsub3, hsplit1, Finset.sum_range_add, hsecond]
      rw [ha_eq, ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega), add_comm,
        ← Nat.fib_add_two]

/-- `a` is monotonically nondecreasing. -/
theorem a_mono : Monotone a := by
  intro m n hmn
  unfold a
  refine Finset.sum_le_sum_of_subset ?_
  intro k hk
  rw [Finset.mem_range] at hk ⊢
  omega

/-- Binary-logarithm Fibonacci upper bound: `a n ≤ Nat.fib (Nat.log 2 n + 1)` for all `n : ℕ`. -/
theorem a_le_fib_log (n : ℕ) : a n ≤ Nat.fib (Nat.log 2 n + 1) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : n ≤ 2 ^ (Nat.log 2 n + 1) - 1 := by omega
  calc
    a n ≤ a (2 ^ (Nat.log 2 n + 1) - 1) := a_mono hle
    _ = Nat.fib (Nat.log 2 n + 1) := a_two_pow_sub_one_eq_fib (Nat.log 2 n + 1) (by omega)

/-- Two-sided rational ratio envelope for Fibonacci numbers: `3 * fib k ≤ 2 * fib (k + 1)` and
`3 * fib (k + 1) ≤ 5 * fib k` for all `k ≥ 4`. -/
theorem fib_ratio_bounds (k : ℕ) (hk : 4 ≤ k) :
    3 * Nat.fib k ≤ 2 * Nat.fib (k + 1) ∧ 3 * Nat.fib (k + 1) ≤ 5 * Nat.fib k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 4 := ⟨k - 4, by omega⟩
  induction t with
  | zero => decide
  | succ t ih =>
    have hrec : Nat.fib (t + 4 + 2) = Nat.fib (t + 4) + Nat.fib (t + 4 + 1) :=
      Nat.fib_add_two
    have h1 : t + 1 + 4 = t + 4 + 1 := by omega
    have h2 : t + 1 + 4 + 1 = t + 4 + 2 := by omega
    rw [h1, h2, hrec]
    omega

/-- Exact 10-step Fibonacci linear identity: `fib (k + 10) = 55 * fib (k + 1) + 34 * fib k`. -/
theorem fib_add_ten_eq (k : ℕ) :
    Nat.fib (k + 10) = 55 * Nat.fib (k + 1) + 34 * Nat.fib k := by
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have h8 : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
  have h9 : Nat.fib (k + 9) = Nat.fib (k + 7) + Nat.fib (k + 8) := Nat.fib_add_two
  have h10 : Nat.fib (k + 10) = Nat.fib (k + 8) + Nat.fib (k + 9) := Nat.fib_add_two
  omega

/-- Pure-integer 10-step Fibonacci step bound: `Nat.fib (k + 10) ≤ 128 * Nat.fib k` for `k ≥ 3`. -/
theorem fib_add_ten_le {k : ℕ} (hk : 3 ≤ k) :
    Nat.fib (k + 10) ≤ 128 * Nat.fib k := by
  by_cases h3 : k = 3
  · subst h3
    decide
  · have h4 : 4 ≤ k := by omega
    have hrat := (fib_ratio_bounds k h4).2
    have h10 := fib_add_ten_eq k
    omega

/-- Global sharp pure-integer Fibonacci exponent bound: `Nat.fib m ^ 10 ≤ 2 ^ (7 * m)` for every
`m ≥ 1`. -/
theorem fib_pow_ten_le : ∀ m : ℕ, 1 ≤ m → Nat.fib m ^ 10 ≤ 2 ^ (7 * m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hlt : m < 13
    · interval_cases m <;> norm_num [Nat.fib_add_two]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
      have hk3 : 3 ≤ k := by omega
      have hstep : Nat.fib (k + 10) ≤ 128 * Nat.fib k := fib_add_ten_le hk3
      have hih : Nat.fib k ^ 10 ≤ 2 ^ (7 * k) := ih k (by omega) (by omega)
      calc
        Nat.fib (k + 10) ^ 10 ≤ (128 * Nat.fib k) ^ 10 := Nat.pow_le_pow_left hstep 10
        _ = 2 ^ 70 * Nat.fib k ^ 10 := by
          rw [mul_pow]
          norm_num
        _ ≤ 2 ^ 70 * 2 ^ (7 * k) := Nat.mul_le_mul_left (2 ^ 70) hih
        _ = 2 ^ (7 * (k + 10)) := by
          rw [← pow_add]
          congr 1
          omega

/-- Unconditional global power envelope on `A324965`: `(a n) ^ 10 ≤ 128 * n ^ 7` for all `n ≥ 1`. -/
theorem a_pow_ten_le {n : ℕ} (hn : 1 ≤ n) : (a n) ^ 10 ≤ 128 * n ^ 7 := by
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc
    (a n) ^ 10 ≤ Nat.fib (Nat.log 2 n + 1) ^ 10 := Nat.pow_le_pow_left (a_le_fib_log n) 10
    _ ≤ 2 ^ (7 * (Nat.log 2 n + 1)) := fib_pow_ten_le (Nat.log 2 n + 1) (by omega)
    _ = 128 * (2 ^ Nat.log 2 n) ^ 7 := by
      have hexp : 7 * (Nat.log 2 n + 1) = 7 + Nat.log 2 n * 7 := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    _ ≤ 128 * n ^ 7 := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hlog 7)

/-- Pure-kernel certifications of small odd fibbinary partial sums `a n`. -/
theorem cert_a_small :
    a 0 = 0 ∧ a 1 = 1 ∧ a 5 = 2 ∧ a 9 = 3 ∧ a 13 = 3 ∧ a 15 = 3 := by
  decide

/-- Helper: when every permutation in `(List.range k).permutations'` is 3-stack-sortable,
`A134664 k = k!`. -/
private lemma A134664_eq_factorial_of_all {k : ℕ}
    (hall : ∀ L ∈ (List.range k).permutations',
      stackSort (stackSort (stackSort L)) = List.range k) :
    A134664 k = k.factorial := by
  rw [A134664]
  have hfilt :
      (List.range k).permutations.toFinset.filter
          (fun L => stackSort (stackSort (stackSort L)) = List.range k) =
        (List.range k).permutations.toFinset := by
    refine Finset.filter_true_of_mem (fun L hL => ?_)
    have hperm : L.Perm (List.range k) := List.mem_permutations.mp (List.mem_toFinset.mp hL)
    exact hall L (List.mem_permutations'.mpr hperm)
  rw [hfilt, List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
    List.length_permutations, List.length_range]

/-- Pure-kernel certifications of small 3-stack-sortable permutation counts `A134664 k` (`k ≤ 4`)
and parity partial sum `A324918 4 = 1`. -/
theorem cert_stack_sort_small :
    A134664 1 = 1 ∧ A134664 2 = 2 ∧ A134664 3 = 6 ∧ A134664 4 = 24 ∧ A324918 4 = 1 := by
  have h1 : A134664 1 = 1 := A134664_eq_factorial_of_all (by decide)
  have h2 : A134664 2 = 2 := A134664_eq_factorial_of_all (by decide)
  have h3 : A134664 3 = 6 := A134664_eq_factorial_of_all (by decide)
  have h4 : A134664 4 = 24 := A134664_eq_factorial_of_all (by decide)
  have hsum : A324918 4 = 1 := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [A324918, hIcc]
    simp [h1, h2, h3, h4]
  exact ⟨h1, h2, h3, h4, hsum⟩

end

/-- Main reduction: combining the dyadic-Fibonacci parity growth bound on `n ≥ 32` (`H1`) and the
finite prefix bound on `[13, 31]` (`H2`) with the unconditional `a n ≤ Nat.fib (Nat.log 2 n + 1)`
envelope yields `a n ≤ A324918 n` for every `n ≥ 13`. -/
theorem main : H1 → H2 → (
    ∀ n : ℕ, 13 ≤ n → a n ≤ A324918 n) := by
  intro h1 h2 n hn
  by_cases hlt : n < 32
  · exact h2 n hn hlt
  · exact (a_le_fib_log n).trans (h1 n (by omega))

end OMA.R_oeis_a324965_R1
