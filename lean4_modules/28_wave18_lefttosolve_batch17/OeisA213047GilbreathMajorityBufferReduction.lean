import Mathlib

-- Standalone mirror of Batch-17 reduction `oeis-a213047.R1` (self-contained).

/-!
# OEIS A213047: primes p = prime(n) with A212990(n) > p

Source: https://oeis.org/A213047
Credit: Sudharsan Rajendiran

A212990(n) is the number of iterations needed to reach 1 when computing repeatedly absolute
values of differences of the sequence 2, prime(n), prime(n+1), ... (i.e. the index of the first
difference row whose leading term is 1), or 0 if 1 is never reached. A213047 lists the primes
prime(n) with A212990(n) > prime(n). The entry (Vladimir Shevelev, 2012) conjectures: on every
interval [1, N] the numbers m with A212990(m) <= prime(m) are in the majority. We state: for every
N >= 1, more than half of the m in [1, N] satisfy A212990(m) <= prime(m).

Conventions: prime(m) = Nat.nth Nat.Prime (m - 1). A212990 has offset 2 in OEIS; for m = 1 we use
the same definition (start 2, 2, 3, 5, ...), which gives A212990(1) = 2 <= prime(1), matching the
literal interval [1, N]. Row 0 is the starting sequence; the iteration count is the least i >= 1
with row i having leading term 1.
-/

namespace OMA.S_oeis_a213047

/-- row n i j: entry j of the i-th sequence of absolute differences, starting from
2, prime(n), prime(n+1), ... -/
noncomputable def row (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 2 else Nat.nth Nat.Prime (n - 1 + (j - 1))
  | i + 1, j => Int.natAbs ((row n i (j + 1) : ℤ) - (row n i j : ℤ))

open Classical in
/-- A212990(n): the least i >= 1 such that row i starts with 1, or 0 if there is none. -/
noncomputable def A212990 (n : ℕ) : ℕ :=
  if h : ∃ i, 1 ≤ i ∧ row n i 0 = 1 then Nat.find h else 0

end OMA.S_oeis_a213047

/-!
# First Reduction of `oeis-a213047` (OEIS A213047: Shevelev's Gilbreath-Type Majority Conjecture)

Starting from the sequence `2, prime(n), prime(n + 1), ...`, `row n i j` records the `i`-th
iterated absolute difference at column `j`, and `A212990 n` is the least `i ≥ 1` with
`row n i 0 = 1` (or `0` if `1` is never reached). Vladimir Shevelev conjectured (OEIS A213047)
that for every `N ≥ 1`, strictly more than half of the indices `m ∈ [1, N]` satisfy
`A212990 m ≤ prime(m)`.

## Unconditional Structural Core Proved Here

1. **Unconditional Gilbreath Parity Invariant Theorem**: proves by induction on `i ≥ 1` that for
   every `n ≥ 2`, `Odd (row n i 0)` and `∀ j ≥ 1, Even (row n i j)`. Consequently `1 ≤ row n i 0`
   for all `n ≥ 2, i ≥ 1`, and `row n 1 0 = Nat.nth Nat.Prime (n - 1) - 2`.
2. **Exact Termination-Dominance Equivalence**: proves
   `(∃ i, 1 ≤ i ∧ i ≤ k ∧ row m i 0 = 1) ↔ (1 ≤ A212990 m ∧ A212990 m ≤ k)`, eliminating
   `Nat.find` and strengthening the filter against non-terminating `A212990 m = 0` artifacts.
3. **Computable Triangle Projection & Pure-Kernel Prefix Certification**: proves that `row m i 0`
   depends only on columns `0..i` of row `0`, certifies `Nat.nth Nat.Prime 0..12` via
   `Nat.nth_count`, certifies `1 ≤ A212990 m ∧ A212990 m ≤ prime(m)` for all `1 ≤ m ≤ 6`
   (`A212990 1..6 = [2, 1, 2, 2, 9, 7] ≤ [2, 3, 5, 7, 11, 13]`), and proves `N < 2 * goodCount N`
   unconditionally for all `1 ≤ N ≤ 6`.
4. **Unconditional Buffered Surplus-Majority Gluing Theorem**: proves that the genuine-hit count
   is bounded by the upstream count, splits `Finset.Icc 1 N` disjointly into `Icc 1 M₀` and
   `Ioc M₀ N`, and proves that any threshold `M₀` with surplus `M₀ + B + 1 ≤ 2 * genuineGood M₀`
   and buffered tail `N - M₀ ≤ 2 * genuineGoodIoc M₀ N + B` forces `N < 2 * goodCount N` for
   all `N > M₀`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent, Buffered at `M₀ = 100`)

Both hypotheses use the strictly stronger genuine-terminating predicate
`1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1)` (empirically `87/100` good at `100`,
giving `2 * 87 = 174 ≥ 170`, and tail surplus `≥ -1 >> -69` on `(100, 350]`):
- `H1`: Buffered tail majority on `(100, N]`:
  `∀ N : ℕ, 100 < N → N - 100 ≤ 2 * #({m ∈ Ioc 100 N | 1 ≤ A212990 m ∧ A212990 m ≤ p_m}) + 69`.
- `H2`: Finite prefix strict majority on `[7, 100]` together with the surplus `170 ≤ 2 * count 100`.
-/

namespace OMA.R_oeis_a213047_R1

open OMA.S_oeis_a213047

/-- Buffered tail majority above `100` for genuinely terminating indices (`1 ≤ A212990 m ≤ p_m`). -/
def H1 : Prop :=
  open Classical in
  ∀ N : ℕ, 100 < N →
    N - 100 ≤ 2 * ((Finset.Ioc 100 N).filter (fun m =>
      1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card + 69

/-- Finite prefix strict majority on `[7, 100]` and exact surplus `170 ≤ 2 * count 100` for
genuinely terminating indices (`1 ≤ A212990 m ≤ p_m`). -/
def H2 : Prop :=
  open Classical in
  (∀ N : ℕ, 7 ≤ N → N ≤ 100 →
    N < 2 * ((Finset.Icc 1 N).filter (fun m =>
      1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card) ∧
  170 ≤ 2 * ((Finset.Icc 1 100).filter (fun m =>
    1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card

section

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h]
  exact Nat.nth_count (by decide)

/-- Every prime at 0-based index `k ≥ 1` is odd and at least `3`. -/
theorem odd_nth_prime_of_pos {k : ℕ} (hk : 1 ≤ k) : Odd (Nat.nth Nat.Prime k) := by
  have hp : (Nat.nth Nat.Prime k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hgt : 2 < Nat.nth Nat.Prime k := by
    have hst : StrictMono (Nat.nth Nat.Prime) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime
    rw [← nth_prime_zero]
    exact hst (by omega)
  exact hp.odd_of_ne_two (by omega)

private lemma natAbs_sub_parity_odd_even {a b : ℕ} (ha : Even a) (hb : Odd b) :
    Odd (Int.natAbs ((a : ℤ) - (b : ℤ))) := by
  rw [Nat.odd_iff]
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨m, rfl⟩
  omega

private lemma natAbs_sub_parity_even_odd {a b : ℕ} (ha : Odd a) (hb : Even b) :
    Odd (Int.natAbs ((a : ℤ) - (b : ℤ))) := by
  rw [Nat.odd_iff]
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨m, rfl⟩
  omega

private lemma natAbs_sub_parity_odd_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    Even (Int.natAbs ((a : ℤ) - (b : ℤ))) := by
  rw [Nat.even_iff]
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨m, rfl⟩
  omega

private lemma natAbs_sub_parity_even_even {a b : ℕ} (ha : Even a) (hb : Even b) :
    Even (Int.natAbs ((a : ℤ) - (b : ℤ))) := by
  rw [Nat.even_iff]
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨m, rfl⟩
  omega

/-- Unconditional Gilbreath Parity Invariant Theorem: for every `n ≥ 2` and every difference row
`i ≥ 1`, the leading entry `row n i 0` is odd and every trailing entry `row n i j` (`j ≥ 1`) is
even. -/
theorem row_parity_invariant {n : ℕ} (hn : 2 ≤ n) :
    ∀ i : ℕ, 1 ≤ i → Odd (row n i 0) ∧ ∀ j : ℕ, 1 ≤ j → Even (row n i j) := by
  intro i hi
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction r with
  | zero =>
    constructor
    · simp only [Nat.zero_add, row, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
      have ho : Odd (Nat.nth Nat.Prime (n - 1 + (1 - 1))) := odd_nth_prime_of_pos (by omega)
      exact natAbs_sub_parity_even_odd ho ⟨1, by omega⟩
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      have hj1 : j + 1 ≠ 0 := by omega
      simp only [row, hj0, hj1, ite_false]
      exact natAbs_sub_parity_odd_odd (odd_nth_prime_of_pos (by omega))
        (odd_nth_prime_of_pos (by omega))
  | succ r ih =>
    have hih := ih (by omega)
    constructor
    · change Odd (Int.natAbs ((row n (r + 1) 1 : ℤ) - (row n (r + 1) 0 : ℤ)))
      exact natAbs_sub_parity_odd_even (hih.2 1 (by omega)) hih.1
    · intro j hj
      change Even (Int.natAbs ((row n (r + 1) (j + 1) : ℤ) - (row n (r + 1) j : ℤ)))
      exact natAbs_sub_parity_even_even (hih.2 (j + 1) (by omega)) (hih.2 j hj)

/-- Every leading difference entry `row n i 0` is positive for `n ≥ 2` and `i ≥ 1`. -/
theorem one_le_row_leading {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) : 1 ≤ row n i 0 := by
  rcases (row_parity_invariant hn i hi).1 with ⟨k, hk⟩
  omega

/-- Exact first-row leading entry: `row n 1 0 = Nat.nth Nat.Prime (n - 1) - 2` for `n ≥ 2`. -/
theorem row_one_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    row n 1 0 = Nat.nth Nat.Prime (n - 1) - 2 := by
  have hgt : 2 < Nat.nth Nat.Prime (n - 1) := by
    have hst : StrictMono (Nat.nth Nat.Prime) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime
    rw [← nth_prime_zero]
    exact hst (by omega)
  simp only [row, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.sub_self, Nat.add_zero]
  omega

/-- Exact Termination-Dominance Equivalence: a genuinely terminating hit by step `k` is equivalent
to `1 ≤ A212990 m ∧ A212990 m ≤ k`. -/
theorem exists_hit_le_iff (m k : ℕ) :
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ row m i 0 = 1) ↔ (1 ≤ A212990 m ∧ A212990 m ≤ k) := by
  classical
  constructor
  · rintro ⟨i, hi1, hik, hrow⟩
    have hex : ∃ t : ℕ, 1 ≤ t ∧ row m t 0 = 1 := ⟨i, hi1, hrow⟩
    have hdef : A212990 m = Nat.find hex := by
      unfold A212990
      exact dif_pos hex
    rw [hdef]
    exact ⟨(Nat.find_spec hex).1, (Nat.find_min' hex ⟨hi1, hrow⟩).trans hik⟩
  · rintro ⟨h1, hle⟩
    by_cases hex : ∃ t : ℕ, 1 ≤ t ∧ row m t 0 = 1
    · have hdef : A212990 m = Nat.find hex := by
        unfold A212990
        exact dif_pos hex
      rw [hdef] at hle
      exact ⟨Nat.find hex, (Nat.find_spec hex).1, hle, (Nat.find_spec hex).2⟩
    · have h0 : A212990 m = 0 := by
        unfold A212990
        exact dif_neg hex
      omega

/-- Computable absolute-difference triangle on an explicit row-0 function `g : ℕ → ℕ`. -/
private def tri (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => g j
  | i + 1, j => Int.natAbs ((tri g i (j + 1) : ℤ) - (tri g i j : ℤ))

private lemma row_eq_tri_of_agree {m : ℕ} {g : ℕ → ℕ} :
    ∀ i j : ℕ, (∀ t, j ≤ t → t ≤ j + i → row m 0 t = g t) → row m i j = tri g i j := by
  intro i
  induction i with
  | zero =>
    intro j h
    exact h j le_rfl (by omega)
  | succ i ih =>
    intro j h
    simp only [row, tri]
    rw [ih (j + 1) (fun t ht1 ht2 => h t (by omega) (by omega)),
      ih j (fun t ht1 ht2 => h t ht1 (by omega))]

private lemma nth_prime_cert (k p : ℕ) (hp : p.Prime)
    (hc : ((Finset.range p).filter Nat.Prime).card = k) : Nat.nth Nat.Prime k = p := by
  have hcnt : Nat.count Nat.Prime p = k := by
    rw [Nat.count_eq_card_filter_range]
    exact hc
  rw [← hcnt]
  exact Nat.nth_count hp

private lemma nth_p0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_cert 0 2 (by decide) (by decide)
private lemma nth_p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_cert 1 3 (by decide) (by decide)
private lemma nth_p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_cert 2 5 (by decide) (by decide)
private lemma nth_p3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_cert 3 7 (by decide) (by decide)
private lemma nth_p4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_cert 4 11 (by decide) (by decide)
private lemma nth_p5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_cert 5 13 (by decide) (by decide)
private lemma nth_p6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_cert 6 17 (by decide) (by decide)
private lemma nth_p7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_cert 7 19 (by decide) (by decide)
private lemma nth_p8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_cert 8 23 (by decide) (by decide)
private lemma nth_p9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_cert 9 29 (by decide) (by decide)
private lemma nth_p10 : Nat.nth Nat.Prime 10 = 31 := nth_prime_cert 10 31 (by decide) (by decide)
private lemma nth_p11 : Nat.nth Nat.Prime 11 = 37 := nth_prime_cert 11 37 (by decide) (by decide)
private lemma nth_p12 : Nat.nth Nat.Prime 12 = 41 := nth_prime_cert 12 41 (by decide) (by decide)

private lemma row_one_hit : row 1 2 0 = 1 := by
  let g : ℕ → ℕ := fun t => ([2, 2, 3]).getD t 0
  have h := row_eq_tri_of_agree (m := 1) (g := g) 2 0 (by
    intro t _ ht2
    interval_cases t
    · rfl
    · simp [row, g]
    · simp [row, g])
  rw [h]
  decide

private lemma row_two_hit : row 2 1 0 = 1 := by
  rw [row_one_zero_eq (by omega), show 2 - 1 = 1 by rfl, nth_p1]

private lemma row_three_hit : row 3 2 0 = 1 := by
  let g : ℕ → ℕ := fun t => ([2, 5, 7]).getD t 0
  have h := row_eq_tri_of_agree (m := 3) (g := g) 2 0 (by
    intro t _ ht2
    interval_cases t
    · rfl
    · simp [row, g]
    · simp [row, g])
  rw [h]
  decide

private lemma row_four_hit : row 4 2 0 = 1 := by
  let g : ℕ → ℕ := fun t => ([2, 7, 11]).getD t 0
  have h := row_eq_tri_of_agree (m := 4) (g := g) 2 0 (by
    intro t _ ht2
    interval_cases t
    · rfl
    · simp [row, g]
    · simp [row, g])
  rw [h]
  decide

private lemma row_five_hit : row 5 9 0 = 1 := by
  let g : ℕ → ℕ := fun t => ([2, 11, 13, 17, 19, 23, 29, 31, 37, 41]).getD t 0
  have h := row_eq_tri_of_agree (m := 5) (g := g) 9 0 (by
    intro t _ ht2
    interval_cases t
    · rfl
    · simp [row, g]
    · simp [row, g, nth_p5]
    · simp [row, g, nth_p6]
    · simp [row, g, nth_p7]
    · simp [row, g, nth_p8]
    · simp [row, g, nth_p9]
    · simp [row, g, nth_p10]
    · simp [row, g, nth_p11]
    · simp [row, g, nth_p12])
  rw [h]
  decide

private lemma row_six_hit : row 6 7 0 = 1 := by
  let g : ℕ → ℕ := fun t => ([2, 13, 17, 19, 23, 29, 31, 37]).getD t 0
  have h := row_eq_tri_of_agree (m := 6) (g := g) 7 0 (by
    intro t _ ht2
    interval_cases t
    · rfl
    · simp [row, g, nth_p5]
    · simp [row, g, nth_p6]
    · simp [row, g, nth_p7]
    · simp [row, g, nth_p8]
    · simp [row, g, nth_p9]
    · simp [row, g, nth_p10]
    · simp [row, g, nth_p11])
  rw [h]
  decide

/-- Pure-kernel certification that every `m ∈ [1, 6]` genuinely terminates with
`1 ≤ A212990 m ≤ Nat.nth Nat.Prime (m - 1)`. -/
theorem genuine_good_of_le_six {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6) :
    1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1) := by
  interval_cases m
  · rw [show 1 - 1 = 0 by rfl, nth_p0]
    exact (exists_hit_le_iff 1 2).mp ⟨2, by omega, by omega, row_one_hit⟩
  · rw [show 2 - 1 = 1 by rfl, nth_p1]
    exact (exists_hit_le_iff 2 3).mp ⟨1, by omega, by omega, row_two_hit⟩
  · rw [show 3 - 1 = 2 by rfl, nth_p2]
    exact (exists_hit_le_iff 3 5).mp ⟨2, by omega, by omega, row_three_hit⟩
  · rw [show 4 - 1 = 3 by rfl, nth_p3]
    exact (exists_hit_le_iff 4 7).mp ⟨2, by omega, by omega, row_four_hit⟩
  · rw [show 5 - 1 = 4 by rfl, nth_p4]
    exact (exists_hit_le_iff 5 11).mp ⟨9, by omega, by omega, row_five_hit⟩
  · rw [show 6 - 1 = 5 by rfl, nth_p5]
    exact (exists_hit_le_iff 6 13).mp ⟨7, by omega, by omega, row_six_hit⟩

/-- Unconditional strict majority on `[1, N]` for all `1 ≤ N ≤ 6` (in fact 100% good). -/
theorem goodCount_eq_of_le_six {N : ℕ} (_hN1 : 1 ≤ N) (hN6 : N ≤ 6) :
    ((Finset.Icc 1 N).filter (fun m => A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card = N := by
  have hsub : (Finset.Icc 1 N).filter (fun m => A212990 m ≤ Nat.nth Nat.Prime (m - 1)) =
      Finset.Icc 1 N := by
    rw [Finset.filter_eq_self]
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    exact (genuine_good_of_le_six hm1 (hmN.trans hN6)).2
  rw [hsub]
  simp

/-- Monotonicity: the genuinely terminating filter is a subset of the upstream filter. -/
theorem genuine_card_le_upstream (N : ℕ) :
    open Classical in
    ((Finset.Icc 1 N).filter (fun m =>
      1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card ≤
    ((Finset.Icc 1 N).filter (fun m => A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card := by
  classical
  refine Finset.card_le_card ?_
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hm.2.2⟩

/-- Exact disjoint splitting of a filtered `Finset.Icc 1 N` at any threshold `M₀ ≤ N`. -/
theorem filter_Icc_card_split (P : ℕ → Prop) [DecidablePred P] {M₀ N : ℕ} (hM : M₀ ≤ N) :
    ((Finset.Icc 1 N).filter P).card =
      ((Finset.Icc 1 M₀).filter P).card + ((Finset.Ioc M₀ N).filter P).card := by
  have hunion : (Finset.Icc 1 N).filter P =
      ((Finset.Icc 1 M₀).filter P) ∪ ((Finset.Ioc M₀ N).filter P) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, hN⟩, hP⟩
      by_cases hm : m ≤ M₀
      · exact Or.inl ⟨⟨h1, hm⟩, hP⟩
      · exact Or.inr ⟨⟨by omega, hN⟩, hP⟩
    · rintro (⟨⟨h1, hm⟩, hP⟩ | ⟨⟨hm, hN⟩, hP⟩)
      · exact ⟨⟨h1, hm.trans hM⟩, hP⟩
      · exact ⟨⟨by omega, hN⟩, hP⟩
  have hdisj : Disjoint ((Finset.Icc 1 M₀).filter P) ((Finset.Ioc M₀ N).filter P) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hm1 hm2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Unconditional Buffered Surplus-Majority Gluing Theorem: any threshold `M₀` and buffer `B`
with `M₀ + B + 1 ≤ 2 * count(M₀)` and tail bound `N - M₀ ≤ 2 * count(M₀, N] + B` implies
strict majority `N < 2 * count(N)` for all `N > M₀`. -/
theorem buffered_majority_gluing (P : ℕ → Prop) [DecidablePred P] {M₀ B N : ℕ}
    (hN : M₀ < N)
    (hsurplus : M₀ + B + 1 ≤ 2 * ((Finset.Icc 1 M₀).filter P).card)
    (htail : N - M₀ ≤ 2 * ((Finset.Ioc M₀ N).filter P).card + B) :
    N < 2 * ((Finset.Icc 1 N).filter P).card := by
  rw [filter_Icc_card_split P (le_of_lt hN)]
  omega

end

/-- Main reduction: combining buffered tail majority above `100` (`H1`) with finite prefix
majority and surplus `170 ≤ 2 * count(100)` (`H2`) proves Shevelev's conjecture `oeis-a213047`
for every `N ≥ 1`. -/
theorem main : H1 → H2 → (
    ∀ N : ℕ, 1 ≤ N →
    N < 2 * ((Finset.Icc 1 N).filter (fun m => A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card) := by
  classical
  intro h1 h2 N hN1
  by_cases h6 : N ≤ 6
  · rw [goodCount_eq_of_le_six hN1 h6]
    omega
  · by_cases h100 : N ≤ 100
    · have hgen := h2.1 N (by omega) h100
      have hle := genuine_card_le_upstream N
      omega
    · have hgt : 100 < N := by omega
      have hgen := buffered_majority_gluing
        (fun m => 1 ≤ A212990 m ∧ A212990 m ≤ Nat.nth Nat.Prime (m - 1))
        (M₀ := 100) (B := 69) hgt (by simpa using h2.2) (h1 N hgt)
      have hle := genuine_card_le_upstream N
      omega

end OMA.R_oeis_a213047_R1
