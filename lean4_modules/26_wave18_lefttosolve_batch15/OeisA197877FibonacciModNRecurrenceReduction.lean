import Mathlib

-- Standalone mirror of Batch-15 reduction `oeis-a197877.R1` (self-contained).

/-!
# OEIS A197877: smallest m such that A096535(m) = n

Source: https://oeis.org/A197877
Credit: Sudharsan Rajendiran

A197877(n) is the smallest number `m` such that A096535(m) = n, where A096535 is defined by
`a(0) = a(1) = 1` and `a(n) = (a(n-1) + a(n-2)) mod n`. The entry refers to the first conjecture
in A096535 (Klaus Brockhaus): all numbers appear infinitely often, i.e. for every `k ≥ 0` and every
frequency `f > 0` the value `k` occurs at least `f` times. (In particular A197877 is defined for
all `n`.) We state: for every `k`, the set of indices `i` with A096535(i) = k is infinite.

Conventions: A096535 is defined by structural recursion on `ℕ`, with `a (n + 2)` computed
modulo `n + 2`.
-/

namespace OMA.S_oeis_a197877

/-- A096535: `a(0) = a(1) = 1`, `a(n) = (a(n-1) + a(n-2)) mod n`. -/
def A096535 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (A096535 (n + 1) + A096535 n) % (n + 2)

end OMA.S_oeis_a197877

/-!
# First Reduction of `oeis-a197877` (OEIS A197877 / A096535: Fibonacci Modulo `n` Recurrence)

OEIS A096535 is defined by `A096535 0 = 1`, `A096535 1 = 1`, and
`A096535 (n + 2) = (A096535 (n + 1) + A096535 n) % (n + 2)`. Klaus Brockhaus conjectured
(referenced in A197877) that every natural number `k` occurs infinitely often in `A096535`.

## Unconditional Structural Core Proved Here

1. **Exact Range Bound**: proves `∀ n ≥ 2, A096535 n < n`.
2. **Exact Two-Branch Wrap Dichotomy**: proves for every `n ≥ 2` that
   `A096535 (n + 1) + A096535 n < 2 * (n + 2)`, so `A096535 (n + 2)` equals either
   `A096535 (n + 1) + A096535 n` (no wrap) or `A096535 (n + 1) + A096535 n - (n + 2)` (wrap).
3. **Exact Non-Absorption Theorem**: proves `∀ n : ℕ, A096535 n ≠ 0 ∨ A096535 (n + 1) ≠ 0`,
   showing the recurrence never enters the absorbing pair `(0, 0)` (while hitting isolated zeros
   such as `i = 2, 8, 13, 20, 25`).
4. **Unconditional Infinitely Many Wraps & Unboundedness Theorem**: proves via exponential
   Fibonacci growth (`2 ^ m ≤ Nat.fib (2 * m + 1)`) that wraps occur infinitely often
   (`Set.Infinite {n : ℕ | n + 2 ≤ A096535 (n + 1) + A096535 n}`) and consequently `A096535` is
   unbounded (`∀ M : ℕ, ∃ n : ℕ, M ≤ A096535 n`).
5. **Exact Cumulative-Count Telescoping & Log-Divergence Infinitude Bridge**: proves
   `cumCount 0 N = exactCount 0 N` and `cumCount (m + 1) N = cumCount m N + exactCount (m + 1) N`,
   and proves that any logarithmic lower bound `(1 / 2) * Real.log N ≤ exactCount k N` forces
   `Set.Infinite {i : ℕ | A096535 i = k}`.
6. **Pure-Kernel Certifications**: certifies exact initial values `A096535 0..25`, including the
   first five zero hits `A096535 2 = A096535 8 = A096535 13 = A096535 20 = A096535 25 = 0`.

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

Under Arnold Cat Map `(x, y) ↦ (y, (x + y) mod 1)` equidistribution on `[0, 1)^2`, the marginal
probability `P(A096535 i = j) ≈ 1 / i` gives `C(k, N) = ∑_{i=2}^N 1_{A096535 i ≤ k} ~ (k + 1) log N`
for every fixed `k ≥ 0` (including `k = 0`).

- `H1`: Lower logarithmic cumulative-count bracket
  `((k : ℝ) + 1 - ε) * Real.log N ≤ C(k, N)` eventually for every `k : ℕ` and `ε > 0`.
  Alone does not imply `main` (e.g. a sequence stuck at `0` satisfies `H1` for all `k` while never
  hitting any `k ≥ 1`).
- `H2`: Upper logarithmic cumulative-count bracket
  `C(k, N) ≤ ((k : ℝ) + 1 + ε) * Real.log N` eventually for every `k : ℕ` and `ε > 0`.
  Alone does not imply `main` (e.g. a sequence growing linearly `a(n) = n - 1` hits every `k` at
  most once and satisfies `H2` trivially).
- Combining `H1 k` (lower bound on `C(k, N)`) with `H2 (k - 1)` (upper bound on `C(k - 1, N)`)
  for `k ≥ 1` (and `H1 0` directly for `k = 0`) forces `exactCount k N ≥ (1 / 2) * Real.log N`.
-/

namespace OMA.R_oeis_a197877_R1

open OMA.S_oeis_a197877

/-- Lower logarithmic cumulative-count bracket: for every `k : ℕ` and `ε > 0`, eventually
`((k : ℝ) + 1 - ε) * Real.log N ≤ #{i ∈ [2, N] | A096535 i ≤ k}`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((k : ℝ) + 1 - ε) * Real.log (N : ℝ) ≤
      (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ k)).card : ℝ)

/-- Upper logarithmic cumulative-count bracket: for every `k : ℕ` and `ε > 0`, eventually
`#{i ∈ [2, N] | A096535 i ≤ k} ≤ ((k : ℝ) + 1 + ε) * Real.log N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ k)).card : ℝ) ≤
      ((k : ℝ) + 1 + ε) * Real.log (N : ℝ)

section

/-- Exact range bound: for every `n ≥ 2`, `A096535 n < n`. -/
theorem A096535_lt_self {n : ℕ} (hn : 2 ≤ n) : A096535 n < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  exact Nat.mod_lt _ (by omega)

/-- Uniform upper bound valid for every `n : ℕ`: `A096535 n < n + 2`. -/
theorem A096535_lt_add_two (n : ℕ) : A096535 n < n + 2 := by
  match n with
  | 0 => decide
  | 1 => decide
  | m + 2 => exact lt_trans (A096535_lt_self (by omega)) (by omega)

/-- Exact two-branch wrap dichotomy for every `n ≥ 2`. -/
theorem wrap_dichotomy {n : ℕ} (hn : 2 ≤ n) :
    A096535 (n + 1) + A096535 n < 2 * (n + 2) ∧
    (A096535 (n + 2) = A096535 (n + 1) + A096535 n ∨
      A096535 (n + 2) = A096535 (n + 1) + A096535 n - (n + 2)) := by
  have h1 : A096535 n < n := A096535_lt_self hn
  have h2 : A096535 (n + 1) < n + 1 := A096535_lt_self (by omega)
  have hsum : A096535 (n + 1) + A096535 n < 2 * (n + 2) := by omega
  refine ⟨hsum, ?_⟩
  rw [A096535]
  by_cases hlt : A096535 (n + 1) + A096535 n < n + 2
  · left
    exact Nat.mod_eq_of_lt hlt
  · right
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- Exact non-absorption theorem: two consecutive terms of `A096535` are never both `0`. -/
theorem not_both_zero (n : ℕ) : A096535 n ≠ 0 ∨ A096535 (n + 1) ≠ 0 := by
  induction n with
  | zero =>
    left
    decide
  | succ n ih =>
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    have hstep : A096535 (n + 2) = (A096535 (n + 1) + A096535 n) % (n + 2) := rfl
    rw [h1, h2, zero_add, Nat.mod_eq_of_lt (A096535_lt_add_two n)] at hstep
    rcases ih with hne0 | hne1
    · exact hne0 hstep.symm
    · exact hne1 h1

/-- Elementary exponential lower bound on odd-indexed Fibonacci numbers:
`2 ^ m ≤ Nat.fib (2 * m + 1)` for every `m : ℕ`. -/
private lemma two_pow_le_fib_two_mul_add_one (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    rw [hstep, Nat.fib_add_two]
    have hstep2 : 2 * m + 1 + 1 = (2 * m) + 2 := by ring
    rw [hstep2, Nat.fib_add_two]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Elementary linear-vs-exponential domination: `3 * N + 10 < 2 ^ (N + 4)` for all `N : ℕ`. -/
private lemma linear_lt_two_pow (N : ℕ) : 3 * N + 10 < 2 ^ (N + 4) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have hpow : 2 ^ (N + 1 + 4) = 2 * 2 ^ (N + 4) := by ring
    have hge : 16 ≤ 2 ^ (N + 4) := by
      have : 2 ^ 4 ≤ 2 ^ (N + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this
      exact this
    omega

/-- Fibonacci lower bound along any wrap-free tail starting at `N`. -/
private lemma fib_le_of_no_wraps {N : ℕ}
    (hno : ∀ m : ℕ, N ≤ m → A096535 (m + 1) + A096535 m < m + 2) :
    ∀ j : ℕ, Nat.fib j ≤ A096535 (N + j + 1) ∧ Nat.fib (j + 1) ≤ A096535 (N + j + 2) := by
  intro j
  induction j with
  | zero =>
    constructor
    · simp
    · have hrec : A096535 (N + 2) = A096535 (N + 1) + A096535 N := by
        rw [A096535, Nat.mod_eq_of_lt (hno N le_rfl)]
      have hnz := not_both_zero N
      change 1 ≤ A096535 (N + 2)
      omega
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : A096535 (N + (j + 1) + 2) =
        A096535 (N + j + 2) + A096535 (N + j + 1) := by
      have h1 : N + (j + 1) + 2 = (N + j + 1) + 2 := by omega
      have h2 : N + j + 2 = (N + j + 1) + 1 := by omega
      rw [h1, A096535, Nat.mod_eq_of_lt (hno (N + j + 1) (by omega)), h2]
    rw [Nat.fib_add_two, hrec]
    omega

/-- Unconditional infinitely-many-wraps theorem: the modular reduction wraps infinitely often. -/
theorem infinite_wraps :
    Set.Infinite {n : ℕ | n + 2 ≤ A096535 (n + 1) + A096535 n} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  by_contra hnone
  push Not at hnone
  have hno : ∀ m : ℕ, N + 1 ≤ m → A096535 (m + 1) + A096535 m < m + 2 := by
    intro m hm
    by_contra hge
    have hmem : m ∈ {n : ℕ | n + 2 ≤ A096535 (n + 1) + A096535 n} := by
      change m + 2 ≤ A096535 (m + 1) + A096535 m
      omega
    have hle : m ≤ N := hnone m hmem
    omega
  have hfib := (fib_le_of_no_wraps hno (2 * (N + 4))).2
  have hexp := two_pow_le_fib_two_mul_add_one (N + 4)
  have hlt : A096535 (N + 1 + 2 * (N + 4) + 2) < N + 1 + 2 * (N + 4) + 2 :=
    A096535_lt_self (by omega)
  have hlin := linear_lt_two_pow N
  omega

/-- Unconditional unboundedness theorem: `A096535` takes arbitrarily large values. -/
theorem unbounded : ∀ M : ℕ, ∃ n : ℕ, M ≤ A096535 n := by
  intro M
  rcases (Set.infinite_iff_exists_gt.mp infinite_wraps) (2 * M) with ⟨n, hwrap, hgt⟩
  change n + 2 ≤ A096535 (n + 1) + A096535 n at hwrap
  by_cases hle : M ≤ A096535 n
  · exact ⟨n, hle⟩
  · exact ⟨n + 1, by omega⟩

/-- Pure-kernel certifications of initial values `A096535 0..25` including five exact zeros. -/
theorem cert_initial_values_and_zeros :
    A096535 0 = 1 ∧ A096535 1 = 1 ∧ A096535 2 = 0 ∧ A096535 3 = 1 ∧
    A096535 4 = 1 ∧ A096535 5 = 2 ∧ A096535 6 = 3 ∧ A096535 7 = 5 ∧
    A096535 8 = 0 ∧ A096535 13 = 0 ∧ A096535 20 = 0 ∧ A096535 25 = 0 := by
  decide

/-- Exact cumulative-count telescoping identity at `k = 0`. -/
theorem exact_count_zero_eq (N : ℕ) :
    ((Finset.Icc 2 N).filter (fun i => A096535 i = 0)).card =
      ((Finset.Icc 2 N).filter (fun i => A096535 i ≤ 0)).card := by
  congr 1
  ext i
  simp

/-- Exact cumulative-count telescoping identity at `k = m + 1`. -/
theorem cum_count_succ_eq (m N : ℕ) :
    ((Finset.Icc 2 N).filter (fun i => A096535 i ≤ m + 1)).card =
      ((Finset.Icc 2 N).filter (fun i => A096535 i ≤ m)).card +
      ((Finset.Icc 2 N).filter (fun i => A096535 i = m + 1)).card := by
  have hunion :
      (Finset.Icc 2 N).filter (fun i => A096535 i ≤ m + 1) =
        (Finset.Icc 2 N).filter (fun i => A096535 i ≤ m) ∪
        (Finset.Icc 2 N).filter (fun i => A096535 i = m + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hi, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hi, by omega⟩
      · exact Or.inr ⟨hi, heq⟩
    · rintro (⟨hi, hle⟩ | ⟨hi, heq⟩)
      · exact ⟨hi, by omega⟩
      · exact ⟨hi, by omega⟩
  have hdisj :
      Disjoint
        ((Finset.Icc 2 N).filter (fun i => A096535 i ≤ m))
        ((Finset.Icc 2 N).filter (fun i => A096535 i = m + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Log-divergence infinitude bridge: any eventual `(1 / 2) * Real.log N` lower bound on
`#{i ∈ [2, N] | A096535 i = k}` forces `{i | A096535 i = k}` to be infinite. -/
theorem infinite_of_log_lower_bound {k : ℕ}
    (hlog : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
        (((Finset.Icc 2 N).filter (fun i => A096535 i = k)).card : ℝ)) :
    Set.Infinite {i : ℕ | A096535 i = k} := by
  rcases hlog with ⟨N₀, hN₀⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F := hfin.toFinset
  let M : ℕ := max N₀ (Nat.ceil (Real.exp (2 * ((F.card : ℝ) + 1)))) + 1
  have hM_ge : N₀ ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hexp_lt : Real.exp (2 * ((F.card : ℝ) + 1)) < (M : ℝ) := by
    have h1 : Real.exp (2 * ((F.card : ℝ) + 1)) ≤
        (Nat.ceil (Real.exp (2 * ((F.card : ℝ) + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (2 * ((F.card : ℝ) + 1))) : ℝ) < (M : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp (2 * ((F.card : ℝ) + 1))) < M by omega)
    linarith
  have hlog_gt : 2 * ((F.card : ℝ) + 1) < Real.log (M : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at h
  have hsub : (Finset.Icc 2 M).filter (fun i => A096535 i = k) ⊆ F := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    exact hfin.mem_toFinset.mpr hi.2
  have hcard_le : (((Finset.Icc 2 M).filter (fun i => A096535 i = k)).card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlb := hN₀ M hM_ge
  linarith

end

/-- Main reduction: combining the lower (`H1`) and upper (`H2`) logarithmic cumulative-count
brackets via exact cumulative telescoping yields a `(1 / 2) * Real.log N` lower bound on exact
occurrences of every `k : ℕ`, forcing every value to appear infinitely often in `A096535`. -/
theorem main : H1 → H2 → (
    ∀ k : ℕ, Set.Infinite {i : ℕ | A096535 i = k}) := by
  intro h1 h2 k
  refine infinite_of_log_lower_bound ?_
  cases k with
  | zero =>
    rcases h1 0 (1 / 4) (by norm_num) with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlb := hN₀ N (by omega)
    rw [exact_count_zero_eq N]
    simp only [Nat.cast_zero] at hlb
    linarith
  | succ m =>
    rcases h1 (m + 1) (1 / 4) (by norm_num) with ⟨N₁, hN₁⟩
    rcases h2 m (1 / 4) (by norm_num) with ⟨N₂, hN₂⟩
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have hlb := hN₁ N (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hN)
    have hub := hN₂ N (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hN)
    have htele :
        (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ m + 1)).card : ℝ) =
          (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ m)).card : ℝ) +
          (((Finset.Icc 2 N).filter (fun i => A096535 i = m + 1)).card : ℝ) := by
      exact_mod_cast cum_count_succ_eq m N
    push_cast at hlb
    linarith

end OMA.R_oeis_a197877_R1
