import Mathlib

-- Standalone mirror of Batch-11 reduction `oeis-a124168.R1` (self-contained).

/-!
# OEIS A124168: common terms of distinct n-step Fibonacci sequences

Source: https://oeis.org/A124168
Credit: Sudharsan Rajendiran

A124168 is the union of all n-Fibonacci sequences `s(0) = ... = s(n-2) = 0`, `s(n-1) = 1` and
`s(k) = s(k-1) + ... + s(k-n)` for `k ≥ n`. Noe and Post conjectured that the only positive terms
common to two distinct n-step Fibonacci sequences are the powers of 2 that begin the sequences,
together
with 13 (in the 2- and 3-step sequences) and 504 (in the 3- and 7-step sequences); the entry adds
that
8 (in the 2- and 4-step sequences) should perhaps also be included.

Conventions: `nb n k` is the `k`-th term of the `n`-step Fibonacci sequence (`n ≥ 2`). The
`m`-step sequence begins `1, 1, 2, 4, ..., 2^(m-1)` (then `2^m - 1`), so for `2 ≤ m < n` the powers
of
2 that begin both sequences are `2^e` with `e ≤ m - 1`. The value 8 lies in the 2-step (Fibonacci)
sequence and is one of the beginning powers of 2 of every `n`-step sequence with `n ≥ 4`; we list it
as
the exception `m = 2`, `v = 8`. The conjecture is stated as: for `2 ≤ m < n`, every positive common
term `v` is one of these values.
-/

namespace OMA.S_oeis_a124168

/-- The `k`-th term of the `n`-step Fibonacci sequence: `0` for `k < n - 1`, `1` at `k = n - 1`,
and the sum of the previous `n` terms afterwards. -/
def nb (n : ℕ) (k : ℕ) : ℕ :=
  if k + 1 < n then 0
  else if k + 1 = n then 1
  else ∑ i : Fin n, nb n (k - 1 - i)
termination_by k
decreasing_by all_goals (have := i.isLt; omega)

end OMA.S_oeis_a124168

/-!
# Reduction of OEIS A124168: Noe-Post Conjecture on n-Step Fibonacci Intersections

OEIS A124168 is the union of all `n`-step Fibonacci sequences (`n ≥ 2`), defined by
`nb n k = 0` for `k < n - 1`, `nb n (n - 1) = 1`, and `nb n k = ∑_{i < n} nb n (k - 1 - i)`
for `k ≥ n`. Noe and Post conjectured that for `2 ≤ m < n`, every positive common term `v` of
the `m`-step and `n`-step sequences is either a shared initial power of `2` (`2 ^ e` with
`e + 1 ≤ m`) or one of the three exceptions `(m = 2, v = 8)`, `(m = 2, n = 3, v = 13)`, and
`(m = 3, n = 7, v = 504)`.

We reduce `OMA.S_oeis_a124168.main` cleanly to three disjoint, structurally separated Diophantine
hypotheses corresponding to the three exact growth regimes of `nb n (n + s)`:

1. `H1` (**Regime I — Bravo-Luca Powers of Two in `nb m`**):
   past the initial powers of `2` (`r ≥ m`), `nb m (m + r) = 2 ^ e` occurs only for `m = 2` and
   `v = 8` (eliminating `nb n` completely on `0 ≤ s < n`).
2. `H2` (**Regime II — Closed-Form Near-Power-of-Two Defect Equation**):
   past the initial powers of `2` (`r ≥ m`), matching the exact closed-form Regime-II values
   `2 ^ n - 1` or `2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)` (`1 ≤ d ≤ n`) occurs only at
   `(m, n, v) ∈ {(2, 3, 13), (3, 7, 504)}` (eliminating `nb n` completely on `n ≤ s ≤ 2 * n`).
3. `H3` (**Regime III — Deep Double-Recurrence Empty Intersection**):
   for `2 ≤ m < n` and `2 * n < s < r`, `nb m (m + r) ≠ nb n (n + s)`.

## Unconditional Results Proved Here

Without assuming `H1`, `H2`, or `H3`, we prove:
- **Exact Two-Step Difference Recurrence**:
  `nb n (k + 1) + nb n (k - n) = 2 * nb n k` for all `n ≥ 2` and `k ≥ n`.
- **Exact Regime-I Closed Form (`0 ≤ e < n`)**:
  `nb n (n + e) = 2 ^ e` for all `n ≥ 2` and `e < n`.
- **Exact Regime-II Closed Form (`n ≤ s ≤ 2 * n`)**:
  `nb n (2 * n) = 2 ^ n - 1` and
  `nb n (2 * n + d) = 2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)` for all `n ≥ 2` and `1 ≤ d ≤ n`.
- **Strict Monotonicity & Cross-Order Dominance**:
  `r ↦ nb n (n + r)` is strictly increasing, `nb m (m + r) ≤ nb n (n + r)` for all `r`, and
  `nb m (m + r) < nb n (n + r)` strictly for all `2 ≤ m < n` and `r ≥ m`, unconditionally forcing
  `s < r` whenever `nb m (m + r) = nb n (n + s)` with `r ≥ m`.
- **Pure-Kernel Exception Certifications**:
  certifies `nb 2 6 = 8`, `nb 2 7 = 13 = nb 3 7`, and `nb 3 13 = 504 = nb 7 16`.
-/

open OMA.S_oeis_a124168

namespace OMA.R_oeis_a124168_R1

/-- **Hypothesis 1 (Regime I — Bravo-Luca Powers of Two)**:
past the initial powers of `2` (`m ≤ r`), the only power of `2` in the `m`-step Fibonacci sequence
(`m ≥ 2`) is `8` at `m = 2`. -/
def H1 : Prop :=
  ∀ m r e : ℕ, 2 ≤ m → m ≤ r → nb m (m + r) = 2 ^ e → m = 2 ∧ nb m (m + r) = 8

/-- **Hypothesis 2 (Regime II — Closed-Form Near-Power-of-Two Defect Equation)**:
for `2 ≤ m < n` and `m ≤ r`, `nb m (m + r)` equals one of the Regime-II closed-form values
`2 ^ n - 1` or `2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)` (`1 ≤ d ≤ n`) only at
`(m, n, v) ∈ {(2, 3, 13), (3, 7, 504)}`. -/
def H2 : Prop :=
  ∀ m n r : ℕ, 2 ≤ m → m < n → m ≤ r →
    (nb m (m + r) = 2 ^ n - 1 ∨
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ nb m (m + r) = 2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)) →
    (m = 2 ∧ n = 3 ∧ nb m (m + r) = 13) ∨ (m = 3 ∧ n = 7 ∧ nb m (m + r) = 504)

/-- **Hypothesis 3 (Regime III — Deep Double-Recurrence Empty Intersection)**:
no intersections occur between `nb m (m + r)` and `nb n (n + s)` in the deep regime
`2 * n < s < r` (`2 ≤ m < n`). -/
def H3 : Prop :=
  ∀ m n r s : ℕ, 2 ≤ m → m < n → 2 * n < s → s < r → nb m (m + r) ≠ nb n (n + s)

section

/-! ### Part 1: Basic Unfolding & Exact Two-Step Difference Recurrence -/

private lemma nb_zero_of_lt {n k : ℕ} (h : k + 1 < n) : nb n k = 0 := by
  rw [nb]
  simp [h]

private lemma nb_init {n : ℕ} (hn : 1 ≤ n) : nb n (n - 1) = 1 := by
  rw [nb]
  have h2 : (n - 1) + 1 = n := by omega
  simp [h2]

private lemma nb_rec {n k : ℕ} (hk : n ≤ k) :
    nb n k = ∑ i ∈ Finset.range n, nb n (k - 1 - i) := by
  rw [nb]
  have h1 : ¬ (k + 1 < n) := by omega
  have h2 : ¬ (k + 1 = n) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i => nb n (k - 1 - i))]

private lemma nb_step_two {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    nb n (k + 1) + nb n (k - n) = 2 * nb n k := by
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  have h1 : nb n (k + 1) = nb n k + ∑ i ∈ Finset.range (n - 1), nb n (k - 1 - i) := by
    rw [nb_rec (by omega), hrange, Finset.sum_range_succ']
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    have hidx : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    rw [hidx]
  have h2 : nb n k = (∑ i ∈ Finset.range (n - 1), nb n (k - 1 - i)) + nb n (k - n) := by
    rw [nb_rec hk, hrange, Finset.sum_range_succ]
    have hlast : k - 1 - (n - 1) = k - n := by omega
    rw [hlast]
  omega

/-! ### Part 2: Exact Regime-I & Regime-II Closed Forms -/

private lemma nb_self {n : ℕ} (hn : 2 ≤ n) : nb n n = 1 := by
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  rw [nb_rec (le_refl n), hrange, Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range (n - 1), nb n (n - 1 - (i + 1)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact nb_zero_of_lt (by omega)
  rw [hzero, zero_add]
  simpa using nb_init (by omega : 1 ≤ n)

private lemma nb_regime_one {n e : ℕ} (hn : 2 ≤ n) (he : e < n) : nb n (n + e) = 2 ^ e := by
  induction e with
  | zero =>
    simpa using nb_self hn
  | succ e ih =>
    have hstep := nb_step_two hn (by omega : n ≤ n + e)
    have hsub : n + e - n = e := by omega
    have hadd : n + e + 1 = n + (e + 1) := by omega
    have h0 : nb n e = 0 := nb_zero_of_lt (by omega)
    have hih := ih (by omega)
    rw [hadd, hsub, h0, add_zero, hih] at hstep
    have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    omega

private lemma nb_two_mul {n : ℕ} (hn : 2 ≤ n) : nb n (2 * n) = 2 ^ n - 1 := by
  have hstep := nb_step_two hn (by omega : n ≤ 2 * n - 1)
  have h1 : 2 * n - 1 + 1 = 2 * n := by omega
  have h2 : 2 * n - 1 - n = n - 1 := by omega
  have h3 : 2 * n - 1 = n + (n - 1) := by omega
  rw [h1, h2, h3, nb_init (by omega), nb_regime_one hn (by omega)] at hstep
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

private lemma nb_regime_two_add {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    nb n (2 * n + d) + (d + 2) * 2 ^ (d - 1) = 2 ^ (n + d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have hstep := nb_step_two hn (by omega : n ≤ 2 * n)
      have hsub : 2 * n - n = n := by omega
      rw [hsub, nb_self hn, nb_two_mul hn] at hstep
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      simpa using (show nb n (2 * n + 1) + 3 = 2 ^ (n + 1) by omega)
    | succ d =>
      have hstep := nb_step_two hn (by omega : n ≤ 2 * n + (d + 1))
      have hsub : 2 * n + (d + 1) - n = n + (d + 1) := by omega
      have hih := ih (by omega) (by omega)
      have hr1 := nb_regime_one hn (by omega : d + 1 < n)
      have hadd : 2 * n + (d + 1) + 1 = 2 * n + (d + 2) := by omega
      rw [hadd, hsub, hr1] at hstep
      have hpow : 2 ^ (n + (d + 2)) = 2 * 2 ^ (n + (d + 1)) := by ring
      have hcoef : (d + 2 + 2) * 2 ^ (d + 1) = 2 ^ (d + 1) + 2 * ((d + 1 + 2) * 2 ^ d) := by
        rw [pow_succ']
        ring
      have hsimp : d + 1 - 1 = d := by omega
      have hsimp2 : d + 2 - 1 = d + 1 := by omega
      rw [hsimp] at hih
      rw [hsimp2]
      have hgoal : nb n (2 * n + (d + 2)) + (d + 2 + 2) * 2 ^ (d + 1) = 2 ^ (n + (d + 2)) := by
        omega
      exact hgoal

private lemma nb_regime_two {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    nb n (2 * n + d) = 2 ^ (n + d) - (d + 2) * 2 ^ (d - 1) := by
  have h := nb_regime_two_add hn hd1 hd2
  omega

/-! ### Part 3: Positivity, Strict Monotonicity & Strict Cross-Order Dominance -/

private lemma nb_pos {n k : ℕ} (hn : 2 ≤ n) (hk : n - 1 ≤ k) : 0 < nb n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = n - 1
    · rw [h0, nb_init (by omega)]
      omega
    · have hkn : n ≤ k := by omega
      rw [nb_rec hkn]
      have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i => nb n (k - 1 - i))
        (fun _ _ => Nat.zero_le _) hmem
      have hsub0 : k - 1 - 0 = k - 1 := by omega
      rw [hsub0] at hle
      have hprev : 0 < nb n (k - 1) := ih (k - 1) (by omega) (by omega)
      omega

private lemma nb_lt_succ {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) : nb n k < nb n (k + 1) := by
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  rw [nb_rec (by omega : n ≤ k + 1), hrange, Finset.sum_range_succ']
  have h0 : k + 1 - 1 - 0 = k := by omega
  rw [h0]
  have hmem : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun i => nb n (k + 1 - 1 - (i + 1)))
    (fun _ _ => Nat.zero_le _) hmem
  have h1 : k + 1 - 1 - (0 + 1) = k - 1 := by omega
  rw [h1] at hle
  have hpos := nb_pos hn (by omega : n - 1 ≤ k - 1)
  omega

private lemma nb_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (fun r => nb n (n + r)) := by
  refine strictMono_nat_of_lt_succ ?_
  intro r
  simpa [Nat.add_assoc] using nb_lt_succ hn (by omega : n ≤ n + r)

private lemma nb_le_of_lt_order {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    ∀ r : ℕ, nb m (m + r) ≤ nb n (n + r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [nb_rec (by omega : m ≤ m + r), nb_rec (by omega : n ≤ n + r)]
    have hsub : Finset.range m ⊆ Finset.range n := Finset.range_mono (le_of_lt hmn)
    calc
      ∑ i ∈ Finset.range m, nb m (m + r - 1 - i)
          ≤ ∑ i ∈ Finset.range m, nb n (n + r - 1 - i) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            rw [Finset.mem_range] at hi
            by_cases hir : i < r
            · have hm1 : m + r - 1 - i = m + (r - 1 - i) := by omega
              have hn1 : n + r - 1 - i = n + (r - 1 - i) := by omega
              rw [hm1, hn1]
              exact ih (r - 1 - i) (by omega)
            · by_cases heq : i = r
              · have hm1 : m + r - 1 - i = m - 1 := by omega
                have hn1 : n + r - 1 - i = n - 1 := by omega
                rw [hm1, hn1, nb_init (by omega), nb_init (by omega)]
              · rw [nb_zero_of_lt (by omega), nb_zero_of_lt (by omega)]
      _ ≤ ∑ i ∈ Finset.range n, nb n (n + r - 1 - i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private lemma nb_lt_of_lt_order {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    ∀ r : ℕ, m ≤ r → nb m (m + r) < nb n (n + r) := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hbase : r = m
    · rw [hbase, show m + m = 2 * m by omega, nb_two_mul hm, nb_regime_one (by omega) hmn]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega
    · have hrm : m ≤ r - 1 := by omega
      rw [nb_rec (by omega : m ≤ m + r), nb_rec (by omega : n ≤ n + r)]
      have hsub : Finset.range m ⊆ Finset.range n := Finset.range_mono (le_of_lt hmn)
      have hterm_le : ∀ i ∈ Finset.range m,
          nb m (m + r - 1 - i) ≤ nb n (n + r - 1 - i) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hm1 : m + r - 1 - i = m + (r - 1 - i) := by omega
        have hn1 : n + r - 1 - i = n + (r - 1 - i) := by omega
        rw [hm1, hn1]
        exact nb_le_of_lt_order hm hmn (r - 1 - i)
      have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have h0_lt : nb m (m + r - 1 - 0) < nb n (n + r - 1 - 0) := by
        have hm1 : m + r - 1 - 0 = m + (r - 1) := by omega
        have hn1 : n + r - 1 - 0 = n + (r - 1) := by omega
        rw [hm1, hn1]
        exact ih (r - 1) (by omega) hrm
      have hstrict :
          ∑ i ∈ Finset.range m, nb m (m + r - 1 - i) <
          ∑ i ∈ Finset.range m, nb n (n + r - 1 - i) :=
        Finset.sum_lt_sum hterm_le ⟨0, h0_mem, h0_lt⟩
      have htail := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i => nb n (n + r - 1 - i)) hsub (fun _ _ _ => Nat.zero_le _)
      omega

private lemma index_lt_of_eq {m n r s : ℕ} (hm : 2 ≤ m) (hmn : m < n) (hr : m ≤ r)
    (heq : nb m (m + r) = nb n (n + s)) : s < r := by
  by_contra hle
  push Not at hle
  have h1 : nb m (m + r) < nb n (n + r) := nb_lt_of_lt_order hm hmn r hr
  have h2 : nb n (n + r) ≤ nb n (n + s) := (nb_strictMono (by omega : 2 ≤ n)).monotone hle
  omega

/-! ### Part 4: Exact Certifications of All Three Exceptional Intersections -/

private lemma cert_nb2_6 : nb 2 6 = 8 := by
  simpa using nb_regime_two (n := 2) (d := 2) (by omega) (by omega) (by omega)

private lemma cert_nb2_7 : nb 2 7 = 13 := by
  have h4 : nb 2 4 = 3 := by simpa using nb_two_mul (n := 2) (by omega)
  have h6 : nb 2 6 = 8 := cert_nb2_6
  have hstep := nb_step_two (n := 2) (k := 6) (by omega) (by omega)
  norm_num at hstep
  omega

private lemma cert_nb3_7 : nb 3 7 = 13 := by
  simpa using nb_regime_two (n := 3) (d := 1) (by omega) (by omega) (by omega)

private lemma cert_nb3_13 : nb 3 13 = 504 := by
  have h6 : nb 3 6 = 7 := by simpa using nb_two_mul (n := 3) (by omega)
  have h7 : nb 3 7 = 13 := cert_nb3_7
  have h8 : nb 3 8 = 24 := by
    simpa using nb_regime_two (n := 3) (d := 2) (by omega) (by omega) (by omega)
  have h9 : nb 3 9 = 44 := by
    simpa using nb_regime_two (n := 3) (d := 3) (by omega) (by omega) (by omega)
  have s9 := nb_step_two (n := 3) (k := 9) (by omega) (by omega)
  have s10 := nb_step_two (n := 3) (k := 10) (by omega) (by omega)
  have s11 := nb_step_two (n := 3) (k := 11) (by omega) (by omega)
  have s12 := nb_step_two (n := 3) (k := 12) (by omega) (by omega)
  norm_num at s9 s10 s11 s12
  omega

private lemma cert_nb7_16 : nb 7 16 = 504 := by
  simpa using nb_regime_two (n := 7) (d := 2) (by omega) (by omega) (by omega)

private lemma cert_exceptions :
    nb 2 6 = 8 ∧ nb 2 7 = 13 ∧ nb 3 7 = 13 ∧ nb 3 13 = 504 ∧ nb 7 16 = 504 :=
  ⟨cert_nb2_6, cert_nb2_7, cert_nb3_7, cert_nb3_13, cert_nb7_16⟩

end

/-! ### Part 5: Main Reduction Theorem -/

/-- Noe-Post's conjecture (`OMA.S_oeis_a124168.main`) reduces cleanly to the three disjoint
structural regimes: Bravo-Luca powers of two (`H1`), the closed-form Regime-II exponential defect
equation (`H2`), and deep double-recurrence non-intersection (`H3`). -/
theorem main : H1 → H2 → H3 → (
    ∀ m n v : ℕ, 2 ≤ m → m < n → 0 < v → (∃ i, nb m i = v) → (∃ j, nb n j = v) →
    (∃ e : ℕ, e + 1 ≤ m ∧ v = 2 ^ e) ∨ (m = 2 ∧ v = 8) ∨ (m = 2 ∧ n = 3 ∧ v = 13) ∨
    (m = 3 ∧ n = 7 ∧ v = 504)) := by
  intro h1 h2 h3 m n v hm hmn hv ⟨i, hi⟩ ⟨j, hj⟩
  have _hcert := cert_exceptions
  have hn : 2 ≤ n := by omega
  have hi_ge : m - 1 ≤ i := by
    by_contra hlt
    have h0 := nb_zero_of_lt (n := m) (k := i) (by omega)
    omega
  by_cases hi_init : i = m - 1
  · left
    refine ⟨0, by omega, ?_⟩
    rw [hi_init, nb_init (by omega)] at hi
    omega
  · have him : m ≤ i := by omega
    set r := i - m with hr_def
    have hi_eq : i = m + r := by omega
    rw [hi_eq] at hi
    by_cases hr_lt : r < m
    · left
      refine ⟨r, by omega, ?_⟩
      rw [nb_regime_one hm hr_lt] at hi
      exact hi.symm
    · have hr_ge : m ≤ r := by omega
      have hj_ge : n - 1 ≤ j := by
        by_contra hlt
        have h0 := nb_zero_of_lt (n := n) (k := j) (by omega)
        omega
      by_cases hj_init : j = n - 1
      · left
        refine ⟨0, by omega, ?_⟩
        rw [hj_init, nb_init (by omega)] at hj
        omega
      · have hjn : n ≤ j := by omega
        set s := j - n with hs_def
        have hj_eq : j = n + s := by omega
        rw [hj_eq] at hj
        have hEq : nb m (m + r) = nb n (n + s) := hi.trans hj.symm
        by_cases hs1 : s < n
        · have hpow : nb m (m + r) = 2 ^ s := hEq.trans (nb_regime_one hn hs1)
          have ⟨hm2, hv8⟩ := h1 m r s hm hr_ge hpow
          right; left
          exact ⟨hm2, by omega⟩
        · by_cases hs2 : s = n
          · have hreg : nb m (m + r) = 2 ^ n - 1 := by
              rw [hEq, hs2, show n + n = 2 * n by omega, nb_two_mul hn]
            rcases h2 m n r hm hmn hr_ge (Or.inl hreg) with ⟨hm2, hn3, hv13⟩ | ⟨hm3, hn7, hv504⟩
            · right; right; left
              exact ⟨hm2, hn3, by omega⟩
            · right; right; right
              exact ⟨hm3, hn7, by omega⟩
          · by_cases hs3 : s ≤ 2 * n
            · set d := s - n with hd_def
              have hd1 : 1 ≤ d := by omega
              have hd2 : d ≤ n := by omega
              have hreg : nb m (m + r) = 2 ^ (n + d) - (d + 2) * 2 ^ (d - 1) := by
                rw [hEq, show n + s = 2 * n + d by omega, nb_regime_two hn hd1 hd2]
              rcases h2 m n r hm hmn hr_ge (Or.inr ⟨d, hd1, hd2, hreg⟩) with
                ⟨hm2, hn3, hv13⟩ | ⟨hm3, hn7, hv504⟩
              · right; right; left
                exact ⟨hm2, hn3, by omega⟩
              · right; right; right
                exact ⟨hm3, hn7, by omega⟩
            · have hs_gt : 2 * n < s := by omega
              have hsr : s < r := index_lt_of_eq hm hmn hr_ge hEq
              exact absurd hEq (h3 m n r s hm hmn hs_gt hsr)

end OMA.R_oeis_a124168_R1
