import Mathlib

-- Standalone mirror of Batch-16 reduction `oeis-a264789.R1` (self-contained).

/-!
# OEIS A264789: the sqrt(3)*x+1 problem

Source: https://oeis.org/A264789
Credit: Sudharsan Rajendiran

A264789(n) is the number of steps needed to reach 1 or to enter the cycle in the sqrt(3)*x+1
problem: start with a number x; if x is even, divide it by 2, otherwise multiply it by sqrt(3),
add 1, and take the integer part. For n > 0 a trajectory either reaches 1, becomes periodic, or
diverges; the OEIS entry conjectures that a divergent trajectory cannot occur.
We state this conjecture: for every n ≥ 1, the trajectory of n is eventually periodic.

Conventions: `T x = if Even x then x / 2 else ⌊√3 * x + 1⌋₊`; eventually periodic means
`∃ i j, i < j ∧ T^[i] n = T^[j] n` (for a trajectory in ℕ this is the same as being bounded).
-/

namespace OMA.S_oeis_a264789

/-- One step of the sqrt(3)*x+1 problem. -/
noncomputable def T (x : ℕ) : ℕ := if Even x then x / 2 else ⌊Real.sqrt 3 * x + 1⌋₊

end OMA.S_oeis_a264789

/-!
# First Reduction of `oeis-a264789` (OEIS A264789: The `√3 * x + 1` Collatz-Type Map)

OEIS A264789 considers the arithmetic dynamical map `T : ℕ → ℕ` defined by `T x = x / 2` for even
`x` and `T x = ⌊Real.sqrt 3 * x + 1⌋₊` for odd `x`. The conjecture asserts that no positive integer
has a divergent trajectory, i.e. for every `n ≥ 1` there exist `i < j` with `T^[i] n = T^[j] n`.

## Unconditional Structural Core Proved Here

1. **Exact Integer Square-Root Formula**: proves unconditionally for every odd `x : ℕ` that
   `T x = Nat.sqrt (3 * x ^ 2) + 1`, eliminating `Real.sqrt` and `Nat.floor` completely.
2. **Positivity Invariance & Sharp Quadratic Odd-Step Bound**: proves `1 ≤ T^[k] n` for all `n ≥ 1`
   and `k : ℕ`, and proves unconditionally for every odd `x ≥ 1000` that
   `250 * (T x) ^ 2 ≤ 751 * x ^ 2` (using `4 * Nat.sqrt (3 * x ^ 2) ≤ 7 * x`).
3. **Pure-Integer Trajectory Lyapunov Contraction Product**: letting
   `evenCount k n = ((Finset.range k).filter (fun j => Even (T^[j] n))).card`, proves by induction
   on `k` that whenever every iterate `T^[j] n` (`j < k`) is at least `1000`,
   `4 ^ E * 250 ^ (k - E) * (T^[k] n) ^ 2 ≤ 751 ^ (k - E) * n ^ 2` for `E = evenCount k n`.
4. **Sharp `39 / 88` Strict-Descent Theorem**: using the certified exact integer inequality
   `751 ^ 49 < 4 ^ 39 * 250 ^ 49` (ratio `≈ 1.183`, critical even-fraction `39 / 88 ≈ 0.44318`,
   strictly below the `4 / 9 ≈ 0.44444` ratio of all known non-trivial cycles and the `1 / 2`
   heuristic parity frequency), proves unconditionally that if `1000 ≤ n`, `1 ≤ k`,
   `∀ j < k, 1000 ≤ T^[j] n`, and `39 * k ≤ 88 * evenCount k n`, then `T^[k] n < n`.
5. **Pigeonhole Equivalence & Strong-Induction Orbit Shifting**: proves that any bounded orbit is
   eventually periodic and that eventual periodicity transfers backwards along any orbit step.
6. **Pure-Kernel Certification of All Four Known Cycles & `[1, 4]`**: certifies in the pure Lean
   kernel the period-2 cycles `T^[2] 1 = 1` and `T^[2] 3 = 3`, the period-9 cycle `T^[9] 37 = 37`,
   the period-18 cycle `T^[18] 19 = 19`, and unconditional eventual periodicity for all `1 ≤ n ≤ 4`.

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Asymptotic `39 / 88` even-step frequency stopping-time property on `n ≥ 1000`:
  `∀ n ≥ 1000, ∃ k ≥ 1, 39 * k ≤ 88 * evenCount k n` (pure parity-frequency bound strictly below
  the `4 / 9` cycle ratio and `1 / 2` heuristic drift; does not assert periodicity or boundedness).
- `H2`: Exact finite prefix eventual periodicity on `[5, 999]`:
  `∀ n, 5 ≤ n → n < 1000 → ∃ i j, i < j ∧ T^[i] n = T^[j] n` (controls only the bounded interval
  `[5, 999]`, disjoint from `n ≥ 1000`).
-/

namespace OMA.R_oeis_a264789_R1

open OMA.S_oeis_a264789

/-- Asymptotic `39 / 88` even-step stopping-time frequency on `n ≥ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧
      39 * k ≤ 88 * ((Finset.range k).filter (fun j => Even (T^[j] n))).card

/-- Finite-prefix eventual periodicity for all `5 ≤ n < 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n < 1000 → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n

section

/-- Count of even iterates among `T^[0] n, ..., T^[k - 1] n`. -/
private noncomputable def evenCount (k n : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => Even (T^[j] n))).card

/-- Exact integer square-root formula for odd steps: `T x = Nat.sqrt (3 * x ^ 2) + 1`. -/
theorem T_odd_eq_sqrt_add_one {x : ℕ} (hodd : ¬ Even x) :
    T x = Nat.sqrt (3 * x ^ 2) + 1 := by
  rw [T, if_neg hodd]
  let m := Nat.sqrt (3 * x ^ 2)
  have hlo_nat : m * m ≤ 3 * x ^ 2 := Nat.sqrt_le (3 * x ^ 2)
  have hhi_nat : 3 * x ^ 2 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (3 * x ^ 2)
  have hlo_r : (m : ℝ) ^ 2 ≤ (Real.sqrt 3 * (x : ℝ)) ^ 2 := by
    have hsq : (Real.sqrt 3 * (x : ℝ)) ^ 2 = 3 * (x : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq, sq]
    exact_mod_cast hlo_nat
  have hhi_r : (Real.sqrt 3 * (x : ℝ)) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
    have hsq : (Real.sqrt 3 * (x : ℝ)) ^ 2 = 3 * (x : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    have hcast : (3 * (x : ℝ) ^ 2) < (((m + 1) * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hhi_nat
    push_cast at hcast
    nlinarith
  have hnn : 0 ≤ Real.sqrt 3 * (x : ℝ) := by positivity
  have hm_le : (m : ℝ) ≤ Real.sqrt 3 * (x : ℝ) := by nlinarith
  have hm_lt : Real.sqrt 3 * (x : ℝ) < (m : ℝ) + 1 := by nlinarith
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · push_cast; linarith
  · push_cast; linarith

/-- Helper for kernel evaluation of even `T` steps. -/
private lemma T_even_eval {x y : ℕ} (he : Even x) (h : x / 2 = y) : T x = y := by
  rw [T, if_pos he, h]

/-- Helper for kernel evaluation of odd `T` steps via integer square-root brackets. -/
private lemma T_odd_eval {x m : ℕ} (ho : ¬ Even x)
    (h1 : m * m ≤ 3 * x ^ 2) (h2 : 3 * x ^ 2 < (m + 1) * (m + 1)) : T x = m + 1 := by
  rw [T_odd_eq_sqrt_add_one ho]
  have hsq : Nat.sqrt (3 * x ^ 2) = m := (Nat.eq_sqrt.mpr ⟨h1, h2⟩).symm
  rw [hsq]

/-- `T` preserves positivity: `1 ≤ x → 1 ≤ T x`. -/
theorem T_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ T x := by
  by_cases he : Even x
  · rw [T, if_pos he]
    rcases he with ⟨k, rfl⟩
    omega
  · rw [T_odd_eq_sqrt_add_one he]
    omega

/-- All iterates of a positive integer remain positive. -/
theorem T_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

/-- Sharp quadratic odd-step bound for `x ≥ 1000`: `250 * (T x) ^ 2 ≤ 751 * x ^ 2`. -/
theorem T_odd_sq_bound {x : ℕ} (hx : 1000 ≤ x) (hodd : ¬ Even x) :
    250 * (T x) ^ 2 ≤ 751 * x ^ 2 := by
  rw [T_odd_eq_sqrt_add_one hodd]
  let m := Nat.sqrt (3 * x ^ 2)
  have hm2 : m * m ≤ 3 * x ^ 2 := Nat.sqrt_le (3 * x ^ 2)
  have h4m : 4 * m ≤ 7 * x := by
    by_contra hgt
    have h1 : 7 * x + 1 ≤ 4 * m := by omega
    have h2 : (7 * x + 1) * (7 * x + 1) ≤ (4 * m) * (4 * m) := Nat.mul_le_mul h1 h1
    have h3 : (4 * m) * (4 * m) = 16 * (m * m) := by ring
    have h4 : 16 * (m * m) ≤ 48 * x ^ 2 := by nlinarith
    nlinarith
  have hlin : 500 * m + 250 ≤ x ^ 2 := by nlinarith
  have hexp : 250 * (m + 1) ^ 2 = 250 * (m * m) + 500 * m + 250 := by ring
  nlinarith

/-- Even-step square identity: `4 * (T x) ^ 2 = x ^ 2` whenever `Even x`. -/
theorem T_even_sq_eq {x : ℕ} (he : Even x) : 4 * (T x) ^ 2 = x ^ 2 := by
  rw [T, if_pos he]
  rcases he with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  ring

/-- `evenCount k n ≤ k` for all `k, n`. -/
private lemma evenCount_le (k n : ℕ) : evenCount k n ≤ k :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- One-step recurrence for `evenCount`. -/
private lemma evenCount_succ (k n : ℕ) :
    evenCount (k + 1) n = evenCount k n + if Even (T^[k] n) then 1 else 0 := by
  dsimp [evenCount]
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases he : Even (T^[k] n)
  · simp only [he, ↓reduceIte]
    have hnot : k ∉ (Finset.range k).filter (fun j => Even (T^[j] n)) := by
      simp [Finset.mem_filter]
    rw [Finset.card_insert_of_notMem hnot]
  · simp [he]

/-- Pure-integer trajectory Lyapunov contraction product: whenever `T^[j] n ≥ 1000` for all
`j < k`, we have `4 ^ E * 250 ^ (k - E) * (T^[k] n) ^ 2 ≤ 751 ^ (k - E) * n ^ 2` where
`E = evenCount k n`. -/
theorem iter_sq_weighted_bound (n : ℕ) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → 1000 ≤ T^[j] n) →
      4 ^ evenCount k n * 250 ^ (k - evenCount k n) * (T^[k] n) ^ 2 ≤
        751 ^ (k - evenCount k n) * n ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [evenCount]
  | succ k ih =>
    intro hge
    have ih' := ih (fun j hj => hge j (Nat.lt_succ_of_lt hj))
    have hk_ge : 1000 ≤ T^[k] n := hge k (Nat.lt_succ_self k)
    have he_le : evenCount k n ≤ k := evenCount_le k n
    rw [Function.iterate_succ_apply', evenCount_succ]
    by_cases he : Even (T^[k] n)
    · simp only [he, ↓reduceIte]
      have hsub : k + 1 - (evenCount k n + 1) = k - evenCount k n := by omega
      rw [hsub, pow_succ]
      have hsq : 4 * (T (T^[k] n)) ^ 2 = (T^[k] n) ^ 2 := T_even_sq_eq he
      calc
        4 ^ evenCount k n * 4 * 250 ^ (k - evenCount k n) * (T (T^[k] n)) ^ 2
          = 4 ^ evenCount k n * 250 ^ (k - evenCount k n) * (4 * (T (T^[k] n)) ^ 2) := by ring
        _ = 4 ^ evenCount k n * 250 ^ (k - evenCount k n) * (T^[k] n) ^ 2 := by rw [hsq]
        _ ≤ 751 ^ (k - evenCount k n) * n ^ 2 := ih'
    · simp only [he, ↓reduceIte, add_zero]
      have hsub : k + 1 - evenCount k n = (k - evenCount k n) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      have hsq : 250 * (T (T^[k] n)) ^ 2 ≤ 751 * (T^[k] n) ^ 2 := T_odd_sq_bound hk_ge he
      calc
        4 ^ evenCount k n * (250 ^ (k - evenCount k n) * 250) * (T (T^[k] n)) ^ 2
          = 4 ^ evenCount k n * 250 ^ (k - evenCount k n) * (250 * (T (T^[k] n)) ^ 2) := by ring
        _ ≤ 4 ^ evenCount k n * 250 ^ (k - evenCount k n) * (751 * (T^[k] n) ^ 2) :=
          Nat.mul_le_mul_left _ hsq
        _ = 751 * (4 ^ evenCount k n * 250 ^ (k - evenCount k n) * (T^[k] n) ^ 2) := by ring
        _ ≤ 751 * (751 ^ (k - evenCount k n) * n ^ 2) := Nat.mul_le_mul_left 751 ih'
        _ = 751 ^ (k - evenCount k n) * 751 * n ^ 2 := by ring

/-- Certified integer weight dominance at `39 / 88`: if `1 ≤ E + O` and `39 * O ≤ 49 * E`, then
`751 ^ O < 4 ^ E * 250 ^ O`. -/
theorem weight_dominance_39_88 {E O : ℕ} (hpos : 1 ≤ E + O) (hrat : 39 * O ≤ 49 * E) :
    751 ^ O < 4 ^ E * 250 ^ O := by
  by_cases hO : O = 0
  · subst hO
    have hE : 1 ≤ E := by omega
    have h4 : 4 ^ 1 ≤ 4 ^ E := Nat.pow_le_pow_right (by norm_num) hE
    simp only [pow_zero, mul_one]
    omega
  · have hOpos : 0 < O := Nat.pos_of_ne_zero hO
    have hbase : 751 ^ 49 < 4 ^ 39 * 250 ^ 49 := by norm_num
    have hpow_lt : (751 ^ 49) ^ O < (4 ^ 39 * 250 ^ 49) ^ O :=
      Nat.pow_lt_pow_left hbase hO
    have h4_le : 4 ^ (39 * O) ≤ 4 ^ (49 * E) := Nat.pow_le_pow_right (by norm_num) hrat
    have h49_lt : (751 ^ O) ^ 49 < (4 ^ E * 250 ^ O) ^ 49 := by
      calc
        (751 ^ O) ^ 49 = (751 ^ 49) ^ O := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (4 ^ 39 * 250 ^ 49) ^ O := hpow_lt
        _ = 4 ^ (39 * O) * 250 ^ (49 * O) := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ 4 ^ (49 * E) * 250 ^ (49 * O) := Nat.mul_le_mul_right _ h4_le
        _ = (4 ^ E * 250 ^ O) ^ 49 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm E 49, mul_comm O 49]
    by_contra hge
    have hle : 4 ^ E * 250 ^ O ≤ 751 ^ O := by omega
    have hpow_le : (4 ^ E * 250 ^ O) ^ 49 ≤ (751 ^ O) ^ 49 := Nat.pow_le_pow_left hle 49
    omega

/-- Unconditional `39 / 88` strict-descent theorem: if `1000 ≤ n`, `1 ≤ k`, every iterate
`T^[j] n` (`j < k`) stays `≥ 1000`, and `39 * k ≤ 88 * evenCount k n`, then `T^[k] n < n`. -/
theorem strict_descent_of_ratio {n k : ℕ} (hn : 1000 ≤ n) (hk : 1 ≤ k)
    (hge : ∀ j : ℕ, j < k → 1000 ≤ T^[j] n)
    (hrat : 39 * k ≤ 88 * evenCount k n) : T^[k] n < n := by
  have he_le : evenCount k n ≤ k := evenCount_le k n
  have hbound := iter_sq_weighted_bound n k hge
  have hdom : 751 ^ (k - evenCount k n) < 4 ^ evenCount k n * 250 ^ (k - evenCount k n) :=
    weight_dominance_39_88 (by omega) (by omega)
  have htk_pos : 1 ≤ T^[k] n := T_iter_pos (by omega) k
  have htk_sq_pos : 0 < (T^[k] n) ^ 2 := by nlinarith
  have hstrict :
      751 ^ (k - evenCount k n) * (T^[k] n) ^ 2 < 751 ^ (k - evenCount k n) * n ^ 2 := by
    calc
      751 ^ (k - evenCount k n) * (T^[k] n) ^ 2
        < (4 ^ evenCount k n * 250 ^ (k - evenCount k n)) * (T^[k] n) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hdom htk_sq_pos
      _ ≤ 751 ^ (k - evenCount k n) * n ^ 2 := hbound
  have hsq_lt : (T^[k] n) ^ 2 < n ^ 2 := Nat.lt_of_mul_lt_mul_left hstrict
  by_contra hnge
  have hle : n ≤ T^[k] n := by omega
  have hsq_le : n ^ 2 ≤ (T^[k] n) ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- Pigeonhole theorem: any bounded orbit in `ℕ` is eventually periodic. -/
theorem eventually_periodic_of_bdd (f : ℕ → ℕ) (n : ℕ)
    (hbdd : ∃ B : ℕ, ∀ k : ℕ, f^[k] n ≤ B) :
    ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n := by
  obtain ⟨B, hB⟩ := hbdd
  have hmaps : Set.MapsTo (fun k : ℕ => f^[k] n)
      (Finset.range (B + 2) : Set ℕ) (Finset.range (B + 1) : Set ℕ) := by
    intro k _
    simp only [Finset.mem_coe, Finset.mem_range]
    have := hB k
    omega
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
  obtain ⟨a, _, b, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, hlt, heq⟩
  · exact ⟨b, a, hgt, heq.symm⟩

/-- Orbit shift: if `T^[r] n` is eventually periodic, then so is `n`. -/
theorem eventually_periodic_of_iterate {n r : ℕ}
    (hp : ∃ i j : ℕ, i < j ∧ T^[i] (T^[r] n) = T^[j] (T^[r] n)) :
    ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨i, j, hij, heq⟩ := hp
  refine ⟨i + r, j + r, by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  exact heq

/-- Pure-kernel certification of the two period-2 cycles (`{1, 2}` and `{3, 6}`) and
unconditional eventual periodicity for every `1 ≤ n ≤ 4`. -/
theorem cert_small_cycles_and_prefix :
    T^[2] 1 = 1 ∧ T^[2] 3 = 3 ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  have hT1 : T 1 = 2 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have hT2 : T 2 = 1 := T_even_eval (by decide) (by norm_num)
  have hT3 : T 3 = 6 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have hT4 : T 4 = 2 := T_even_eval (by decide) (by norm_num)
  have hT6 : T 6 = 3 := T_even_eval (by decide) (by norm_num)
  have hc1 : T^[2] 1 = 1 := by simp [Function.iterate_succ_apply', hT1, hT2]
  have hc3 : T^[2] 3 = 3 := by simp [Function.iterate_succ_apply', hT3, hT6]
  refine ⟨hc1, hc3, ?_⟩
  intro n hn1 hn4
  interval_cases n
  · exact ⟨0, 2, by decide, by simpa using hc1.symm⟩
  · exact ⟨0, 2, by decide, by simp [Function.iterate_succ_apply', hT2, hT1]⟩
  · exact ⟨0, 2, by decide, by simpa using hc3.symm⟩
  · exact ⟨1, 3, by decide, by simp [Function.iterate_succ_apply', hT4, hT2, hT1]⟩

/-- Pure-kernel certification of the nontrivial period-9 cycle starting at `37` (`4` even steps,
`5` odd steps). -/
theorem cert_cycle_37 : T^[9] 37 = 37 := by
  have s1 : T 37 = 65 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s2 : T 65 = 113 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s3 : T 113 = 196 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s4 : T 196 = 98 := T_even_eval (by decide) (by norm_num)
  have s5 : T 98 = 49 := T_even_eval (by decide) (by norm_num)
  have s6 : T 49 = 85 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s7 : T 85 = 148 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s8 : T 148 = 74 := T_even_eval (by decide) (by norm_num)
  have s9 : T 74 = 37 := T_even_eval (by decide) (by norm_num)
  simp [Function.iterate_succ_apply, s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- Pure-kernel certification of the nontrivial period-18 cycle starting at `19` (`8` even steps,
`10` odd steps). -/
theorem cert_cycle_19 : T^[18] 19 = 19 := by
  have s1 : T 19 = 33 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s2 : T 33 = 58 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s3 : T 58 = 29 := T_even_eval (by decide) (by norm_num)
  have s4 : T 29 = 51 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s5 : T 51 = 89 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s6 : T 89 = 155 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s7 : T 155 = 269 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s8 : T 269 = 466 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s9 : T 466 = 233 := T_even_eval (by decide) (by norm_num)
  have s10 : T 233 = 404 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s11 : T 404 = 202 := T_even_eval (by decide) (by norm_num)
  have s12 : T 202 = 101 := T_even_eval (by decide) (by norm_num)
  have s13 : T 101 = 175 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s14 : T 175 = 304 := T_odd_eval (by decide) (by norm_num) (by norm_num)
  have s15 : T 304 = 152 := T_even_eval (by decide) (by norm_num)
  have s16 : T 152 = 76 := T_even_eval (by decide) (by norm_num)
  have s17 : T 76 = 38 := T_even_eval (by decide) (by norm_num)
  have s18 : T 38 = 19 := T_even_eval (by decide) (by norm_num)
  simp [Function.iterate_succ_apply, s1, s2, s3, s4, s5, s6, s7, s8, s9,
    s10, s11, s12, s13, s14, s15, s16, s17, s18]

end

/-- Main reduction: combining the `39 / 88` even-step stopping-time frequency on `n ≥ 1000` (`H1`)
with finite-prefix eventual periodicity on `[5, 999]` (`H2`) proves eventual periodicity of every
trajectory `n ≥ 1` by strong induction. -/
theorem main : H1 → H2 → (
    ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n) := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hle4 : n ≤ 4
    · exact cert_small_cycles_and_prefix.2.2 n hn hle4
    · by_cases hlt1000 : n < 1000
      · exact h2 n (by omega) hlt1000
      · have hn1000 : 1000 ≤ n := by omega
        obtain ⟨k, hk1, hrat⟩ := h1 n hn1000
        by_cases hdrop : ∃ j : ℕ, j < k ∧ T^[j] n < 1000
        · obtain ⟨j, _, hjlt⟩ := hdrop
          have hmpos : 1 ≤ T^[j] n := T_iter_pos hn j
          exact eventually_periodic_of_iterate (ih (T^[j] n) (by omega) hmpos)
        · have hall : ∀ j : ℕ, j < k → 1000 ≤ T^[j] n := by
            intro j hj
            by_contra hlt
            exact hdrop ⟨j, hj, by omega⟩
          have hdesc : T^[k] n < n := strict_descent_of_ratio hn1000 hk1 hall hrat
          have hmpos : 1 ≤ T^[k] n := T_iter_pos hn k
          exact eventually_periodic_of_iterate (ih (T^[k] n) hdesc hmpos)

end OMA.R_oeis_a264789_R1
