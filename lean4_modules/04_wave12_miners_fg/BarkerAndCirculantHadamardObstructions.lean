/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Barker Sequences, Turyn–Storer / Schmidt–Willms Classification & Circulant Hadamard Obstructions

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::12`**
(`BRIDGE_B::12_CHOWLA_TWO_POINT_CORRELATIONS_TO_HADAMARD_BARKER_PAF`), connecting two-point
`±1` multiplicative correlation cancellation (`OPEN-CHOWLA-ELLIOTT-CORRELATIONS`) directly to
Barker sequences (`WIKI-033`), Ryser's Circulant Hadamard Conjecture (`WIKI-032`), and
Hadamard PAF residual obstructions (`PROB-01`, `OBST-HADAMARD-PAF-RESIDUAL`).

## Main Certified Theorems
1. **Autocorrelation Foundations** (`periodic_eq_aperiodic_add`, `sum_periodic_eq_sq`,
   `aperiodic_sum_sq`, `aperiodic_parity`, `periodic_mod_four`):
   Exact algebraic and modular identities connecting aperiodic autocorrelation `C_k(a)`,
   periodic autocorrelation `P_k(a)`, and row sum `S = ∑ a_i` for every `±1` sequence:
   `P_k(a) = C_k(a) + C_{n-k}(a)`, `∑ P_k(a) = S²`, `C_k(a) ≡ n - k (mod 2)`, and
   `P_k(a) ≡ 2S - n (mod 4)`.
2. **Ryser's Circulant Hadamard Theorem (1963)** (`ryser_circulant_hadamard_four_sq`):
   Every `±1` circulant Hadamard matrix of order `n > 1` (`P_k(a) = 0` for `1 ≤ k < n`)
   satisfies `4 ∣ n`, `∃ m : ℕ, n = 4 * m ^ 2`, and `(∑ a_i)² = n`.
3. **Turyn–Storer Even Barker Theorem (1961)** (`even_barker_circulant_hadamard_and_four_sq`):
   Every even-length Barker sequence of length `n > 2` satisfies `P_k(a) = 0` for all `1 ≤ k < n`
   (generating a circulant Hadamard matrix of order `n`), `4 ∣ n`, and `∃ m : ℕ, n = 4 * m ^ 2`.
4. **Turyn–Storer (1961) / Schmidt–Willms (2016) Complete Odd Barker Classification Theorem**
   (`odd_barker_periodic_const`, `odd_barker_row_sum_eq`, `odd_barker_skew_symmetry`,
   `odd_barker_folded_delta_eq`, `odd_barker_sign_change_doubling`,
   `odd_barker_not_div_three`, `odd_barker_le_thirteen`, `odd_barker_classification`):
   Proves completely unconditionally (with zero `sorry` and zero `native_decide`) that
   **every odd-length Barker sequence has length `n ∈ {1, 3, 5, 7, 11, 13}`**:
   - No odd Barker sequence exists for `n = 9` (in fact for any odd multiple of `3` with `n ≥ 9`),
   - No odd Barker sequence exists for ANY odd `n > 13`!
5. **All 8 Known Barker Witnesses & Autocorrelation Energy Flatness**
   (`barker_known_lengths_exist`, `barker_aperiodic_energy_exact`):
   Kernel-verified explicit Barker sequences for all 8 known lengths `1, 2, 3, 4, 5, 7, 11, 13`
   and exact aperiodic energy (`∑_{k=1}^{n-1} C_k² = ⌊n/2⌋`, maximal merit factor `n² / (2⌊n/2⌋)`).

## Epistemic Classification (MATH-INV-01)
- **Tier 1 Certified Complete Classification (Odd Barker) & Tier 2 Classical Obstructions
  (Even Barker / Circulant Hadamard)**: Ryser's Circulant Hadamard Conjecture (`n ≤ 4`) and
  nonexistence of even Barker sequences of length `n > 4` remain strictly open.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave12.BarkerAndCirculantHadamardObstructions

open Finset

/-! ## Section 1: Binary `±1` Sequences and Autocorrelation Identities -/

/-- A sequence `a : Fin n → ℤ` is binary `±1`. -/
def IsPmOne {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, a i = 1 ∨ a i = -1

/-- Helper indexing `a` by natural numbers (returning `0` out of range). -/
def seqVal {n : ℕ} (a : Fin n → ℤ) (i : ℕ) : ℤ :=
  if h : i < n then a ⟨i, h⟩ else 0

/-- Aperiodic autocorrelation at lag `k`: `C_k(a) = ∑_{i=0}^{n - 1 - k} a_i a_{i + k}`. -/
def aperiodicAC {n : ℕ} (a : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n - k), seqVal a i * seqVal a (i + k)

/-- Periodic autocorrelation at lag `k`: `P_k(a) = ∑_{i : Fin n} a_i a_{(i + k) mod n}`. -/
def periodicAC {n : ℕ} (a : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin n, a i * seqVal a ((i.val + k) % n)

/-- Row sum `S(a) = ∑_{i : Fin n} a_i`. -/
def rowSum {n : ℕ} (a : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, a i

/-- A `±1` sequence `a` of length `n` is a Barker sequence if `|C_k(a)| ≤ 1` for all `1 ≤ k < n`. -/
def IsBarker {n : ℕ} (a : Fin n → ℤ) : Prop :=
  IsPmOne a ∧ ∀ k : ℕ, 1 ≤ k → k < n → -1 ≤ aperiodicAC a k ∧ aperiodicAC a k ≤ 1

/-- A `±1` sequence `a` generates a Circulant Hadamard matrix of order `n` if `P_k(a) = 0` for `1 ≤ k < n`. -/
def IsCirculantHadamard {n : ℕ} (a : Fin n → ℤ) : Prop :=
  IsPmOne a ∧ ∀ k : ℕ, 1 ≤ k → k < n → periodicAC a k = 0

private lemma pmOne_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma pmOne_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma seqVal_pmOne {n : ℕ} {a : Fin n → ℤ} (ha : IsPmOne a) {i : ℕ} (hi : i < n) :
    seqVal a i = 1 ∨ seqVal a i = -1 := by
  simp only [seqVal, dif_pos hi]
  exact ha ⟨i, hi⟩

/-- `P_0(a) = n` for any `±1` sequence. -/
theorem periodicAC_zero {n : ℕ} {a : Fin n → ℤ} (ha : IsPmOne a) :
    periodicAC a 0 = (n : ℤ) := by
  unfold periodicAC
  have hterm : ∀ i : Fin n, a i * seqVal a ((i.val + 0) % n) = 1 := by
    intro i
    have hlt : (i.val + 0) % n = i.val := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    simp only [hlt, seqVal, dif_pos i.isLt, Fin.eta]
    exact pmOne_sq (ha i)
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp

/-- `C_0(a) = n` for any `±1` sequence. -/
theorem aperiodicAC_zero {n : ℕ} {a : Fin n → ℤ} (ha : IsPmOne a) :
    aperiodicAC a 0 = (n : ℤ) := by
  unfold aperiodicAC
  rw [Nat.sub_zero]
  have hterm : ∀ i ∈ Finset.range n, seqVal a i * seqVal a (i + 0) = 1 := by
    intro i hi
    rw [Nat.add_zero]
    exact pmOne_sq (seqVal_pmOne ha (Finset.mem_range.mp hi))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- **Periodic-Aperiodic Splitting Identity**: For `1 ≤ k < n`, `P_k(a) = C_k(a) + C_{n - k}(a)`. -/
theorem periodic_eq_aperiodic_add {n : ℕ} (a : Fin n → ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    periodicAC a k = aperiodicAC a k + aperiodicAC a (n - k) := by
  unfold periodicAC aperiodicAC
  have hn_sub : n - (n - k) = k := by omega
  rw [hn_sub]
  -- Rewrite LHS as sum over range n
  have hrange : ∑ i : Fin n, a i * seqVal a ((i.val + k) % n) =
      ∑ i ∈ Finset.range n, seqVal a i * seqVal a ((i + k) % n) := by
    trans ∑ i : Fin n, seqVal a i.val * seqVal a ((i.val + k) % n)
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [seqVal]
    · exact Fin.sum_univ_eq_sum_range (fun i => seqVal a i * seqVal a ((i + k) % n)) n
  rw [hrange]
  have hn_eq : n = (n - k) + k := by omega
  have hsum_split : ∑ i ∈ Finset.range n, seqVal a i * seqVal a ((i + k) % n) =
      ∑ i ∈ Finset.range ((n - k) + k), seqVal a i * seqVal a ((i + k) % n) := by
    rw [← hn_eq]
  rw [hsum_split, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < n - k := Finset.mem_range.mp hi
    have hmod : (i + k) % n = i + k := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hmod : ((n - k) + j + k) % n = j := by
      have heq : (n - k) + j + k = j + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, mul_comm, Nat.add_comm (n - k) j]

/-- **Periodic Sum-of-Autocorrelations Identity**: `∑_{k=0}^{n-1} P_k(a) = (∑ a_i)²`. -/
theorem sum_periodic_eq_sq {n : ℕ} (a : Fin n → ℤ) :
    ∑ k ∈ Finset.range n, periodicAC a k = (rowSum a) ^ 2 := by
  unfold periodicAC rowSum
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin n,
      ∑ k ∈ Finset.range n, a i * seqVal a ((i.val + k) % n) = a i * ∑ j : Fin n, a j := by
    intro i
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
    rw [← Finset.mul_sum]
    congr 1
    -- Bijection k ∈ range n ↦ ⟨(i + k) % n, _⟩ : Fin n
    refine Finset.sum_bij (fun k _ => (⟨(i.val + k) % n, Nat.mod_lt _ hn_pos⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro k1 hk1 k2 hk2 heq
      have h1 : k1 < n := Finset.mem_range.mp hk1
      have h2 : k2 < n := Finset.mem_range.mp hk2
      have hval : (i.val + k1) % n = (i.val + k2) % n := congrArg Fin.val heq
      have hmod1 : (i.val + k1) % n = if i.val + k1 < n then i.val + k1 else i.val + k1 - n := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hsub : i.val + k1 = (i.val + k1 - n) + n := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (i.val + k2) % n = if i.val + k2 < n then i.val + k2 else i.val + k2 - n := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hsub : i.val + k2 = (i.val + k2 - n) + n := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, hmod2] at hval
      split_ifs at hval <;> omega
    · intro j _
      let k := (j.val + n - i.val) % n
      refine ⟨k, Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), ?_⟩
      apply Fin.ext
      change (i.val + (j.val + n - i.val) % n) % n = j.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : i.val + (j.val + n - i.val) = j.val + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · intro k _
      unfold seqVal
      rw [dif_pos (Nat.mod_lt _ hn_pos)]
  simp_rw [hrow, ← Finset.sum_mul, sq]

/-- **Aperiodic Parity Congruence**: `C_k(a) ≡ n - k (mod 2)` for every `0 ≤ k ≤ n`. -/
theorem aperiodic_parity {n : ℕ} {a : Fin n → ℤ} (ha : IsPmOne a) {k : ℕ} (hkn : k ≤ n) :
    (2 : ℤ) ∣ (aperiodicAC a k - ((n - k : ℕ) : ℤ)) := by
  unfold aperiodicAC
  have hcast : ((n - k : ℕ) : ℤ) = ∑ _i ∈ Finset.range (n - k), (1 : ℤ) := by
    simp
  rw [hcast, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have hi_lt : i < n - k := Finset.mem_range.mp hi
  have h1 := seqVal_pmOne ha (show i < n by omega)
  have h2 := seqVal_pmOne ha (show i + k < n by omega)
  rcases pmOne_mul h1 h2 with hpos | hneg
  · rw [hpos]; norm_num
  · rw [hneg]; norm_num

/-- **Exact Mod-4 Periodic Congruence**:
For EVERY `±1` sequence `a` of length `n` and every `k : ℕ`,
`P_k(a) ≡ 2 · S(a) - n (mod 4)`. -/
theorem periodic_mod_four {n : ℕ} {a : Fin n → ℤ} (ha : IsPmOne a) (k : ℕ) :
    (4 : ℤ) ∣ (periodicAC a k - (2 * rowSum a - (n : ℤ))) := by
  -- Use exact identity: x * y = x + y - 1 + (1 - x) * (1 - y), and 4 ∣ (1 - x)(1 - y) for x,y ∈ {±1}!
  have hshift_sum : ∑ i : Fin n, seqVal a ((i.val + k) % n) = rowSum a := by
    unfold rowSum
    by_cases hn : n = 0
    · subst hn; simp
    · refine Finset.sum_bij (fun i _ => (⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i1 _ i2 _ heq
        have hval : (i1.val + k) % n = (i2.val + k) % n := congrArg Fin.val heq
        have h1 : (i1.val + k % n) % n = (i2.val + k % n) % n := by
          simpa [Nat.add_mod] using hval
        set r := k % n
        have hr : r < n := Nat.mod_lt k (by omega)
        have hm1 : (i1.val + r) % n = if i1.val + r < n then i1.val + r else i1.val + r - n := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have hsub : i1.val + r = (i1.val + r - n) + n := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (i2.val + r) % n = if i2.val + r < n then i2.val + r else i2.val + r - n := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have hsub : i2.val + r = (i2.val + r - n) + n := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at h1
        apply Fin.ext
        split_ifs at h1 <;> omega
      · intro j _
        let r := k % n
        let i_val := (j.val + n - r) % n
        refine ⟨⟨i_val, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change (i_val + k) % n = j.val
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have hr : r < n := Nat.mod_lt k hn_pos
        have hmod : (i_val + k) % n = (j.val + n - r + r) % n := by
          simp only [i_val]
          rw [Nat.add_mod, Nat.mod_mod, show k % n = r from rfl,
            Nat.add_mod (j.val + n - r) r, Nat.mod_eq_of_lt hr]
        rw [hmod]
        have heq : j.val + n - r + r = j.val + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · intro i _
        unfold seqVal
        rw [dif_pos (Nat.mod_lt _ (Nat.pos_of_ne_zero hn))]
  have hexpand : periodicAC a k - (2 * rowSum a - (n : ℤ)) =
      ∑ i : Fin n, (1 - a i) * (1 - seqVal a ((i.val + k) % n)) := by
    have hterm : ∀ i : Fin n,
        (1 - a i) * (1 - seqVal a ((i.val + k) % n)) =
          a i * seqVal a ((i.val + k) % n) - a i - seqVal a ((i.val + k) % n) + 1 := by
      intro i; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift_sum]
    unfold periodicAC rowSum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hexpand]
  refine Finset.dvd_sum fun i _ => ?_
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  have h1 := ha i
  have h2 := seqVal_pmOne ha (Nat.mod_lt (i.val + k) hn)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- Row sum parity: `S(a) ≡ n (mod 2)` for every `±1` sequence. -/
theorem rowSum_parity {n : ℕ} {a : Fin n → ℤ} (ha : IsPmOne a) :
    (2 : ℤ) ∣ (rowSum a - (n : ℤ)) := by
  unfold rowSum
  have hcast : (n : ℤ) = ∑ _i : Fin n, (1 : ℤ) := by simp
  rw [hcast, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rcases ha i with h | h <;> rw [h] <;> norm_num

/-! ## Section 2: Ryser's Circulant Hadamard Theorem & Turyn–Storer Even Barker Theorem -/

/-- **Ryser's Circulant Hadamard Divisibility & Row-Sum Theorem (1963)**:
Every circulant Hadamard matrix of order `n > 1` satisfies:
1. `(rowSum a)² = n`,
2. `4 ∣ n`,
3. `∃ m : ℕ, n = 4 * m ^ 2 ∧ |rowSum a| = 2 * m`. -/
theorem ryser_circulant_hadamard_four_sq {n : ℕ} (hn : 1 < n) {a : Fin n → ℤ}
    (hCH : IsCirculantHadamard a) :
    (rowSum a) ^ 2 = (n : ℤ) ∧ 4 ∣ n ∧ ∃ m : ℕ, n = 4 * m ^ 2 ∧ |rowSum a| = 2 * (m : ℤ) := by
  have hsum : (rowSum a) ^ 2 = (n : ℤ) := by
    rw [← sum_periodic_eq_sq]
    rw [Finset.sum_eq_single 0
      (fun k hk hk0 => hCH.2 k (by omega) (Finset.mem_range.mp hk))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
    exact periodicAC_zero hCH.1
  -- Show n is even: if n were odd, 2 ∣ (S - n) ⇒ S odd ⇒ 2S - n odd, contradicting 4 ∣ (0 - (2S - n))!
  have hmod4 := periodic_mod_four hCH.1 1
  rw [hCH.2 1 le_rfl hn, zero_sub, dvd_neg] at hmod4
  have hpar := rowSum_parity hCH.1
  have hn_even : (2 : ℤ) ∣ (n : ℤ) := by
    rcases hmod4 with ⟨q, hq⟩
    refine ⟨rowSum a - 2 * q, by linarith⟩
  have hS_even : (2 : ℤ) ∣ rowSum a := by
    rcases hn_even with ⟨t, ht⟩
    rcases hpar with ⟨u, hu⟩
    refine ⟨t + u, by linarith⟩
  rcases hS_even with ⟨s, hs⟩
  have hn4 : (n : ℤ) = 4 * s ^ 2 := by
    rw [← hsum, hs]
    ring
  let m : ℕ := s.natAbs
  have hm_sq : (m : ℤ) ^ 2 = s ^ 2 := Int.natAbs_sq s
  have hn_nat : n = 4 * m ^ 2 := by
    have : (n : ℤ) = ((4 * m ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [hm_sq]
      exact hn4
    exact_mod_cast this
  have h4dvd : 4 ∣ n := ⟨m ^ 2, hn_nat⟩
  have habs : |rowSum a| = 2 * (m : ℤ) := by
    rw [hs]
    have hm_eq : (m : ℤ) = |s| := Int.natCast_natAbs s
    rw [hm_eq]
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * s), abs_of_nonneg hs0]
    · rw [abs_of_nonpos (by omega : 2 * s ≤ 0), abs_of_nonpos hs0]; ring
  exact ⟨hsum, h4dvd, m, hn_nat, habs⟩

/-- **Turyn–Storer Even Barker Theorem (1961)**:
Every Barker sequence of even length `n > 2` satisfies `P_k(a) = 0` for all `1 ≤ k < n`
(hence generates a Circulant Hadamard matrix of order `n`), `4 ∣ n`, and `∃ m, n = 4 * m ^ 2`. -/
theorem even_barker_circulant_hadamard_and_four_sq {n : ℕ} (hn : 2 < n) (heven : Even n)
    {a : Fin n → ℤ} (hB : IsBarker a) :
    IsCirculantHadamard a ∧ 4 ∣ n ∧ ∃ m : ℕ, n = 4 * m ^ 2 ∧ (rowSum a) ^ 2 = (n : ℤ) := by
  rcases heven with ⟨t, rfl⟩
  have ht2 : 2 ≤ t := by omega
  -- For any even k with 1 ≤ k < 2t, n - k is even so C_k(a) is even and |C_k(a)| ≤ 1 ⇒ C_k(a) = 0!
  have hC_even_zero : ∀ k : ℕ, 1 ≤ k → k < t + t → Even k → aperiodicAC a k = 0 := by
    intro k hk1 hkn ⟨u, hu⟩
    have hpar := aperiodic_parity hB.1 (le_of_lt hkn)
    have hbd := hB.2 k hk1 hkn
    rcases hpar with ⟨q, hq⟩
    have hsub : ((t + t - k : ℕ) : ℤ) = 2 * ((t : ℤ) - (u : ℤ)) := by omega
    rw [hsub] at hq
    omega
  -- Specifically P_2(a) = C_2(a) + C_{2t - 2}(a) = 0 + 0 = 0!
  have hP2 : periodicAC a 2 = 0 := by
    rw [periodic_eq_aperiodic_add a (by omega) (by omega),
      hC_even_zero 2 (by omega) (by omega) ⟨1, by omega⟩,
      hC_even_zero (t + t - 2) (by omega) (by omega) ⟨t - 1, by omega⟩, add_zero]
  -- Since P_2(a) ≡ 2 S - n (mod 4) and S is even, 4 ∣ (2 S - n) and 4 ∣ 2 S ⇒ 4 ∣ n!
  have hmod4_2 := periodic_mod_four hB.1 2
  rw [hP2, zero_sub, dvd_neg] at hmod4_2
  -- Hence for EVERY 1 ≤ k < n, 4 ∣ P_k(a); since |P_k(a)| = |C_k + C_{n-k}| ≤ 2, P_k(a) = 0!
  have hCH : IsCirculantHadamard a := by
    refine ⟨hB.1, fun k hk1 hkn => ?_⟩
    have hmod4_k := periodic_mod_four hB.1 k
    have h4Pk : (4 : ℤ) ∣ periodicAC a k := by
      rcases hmod4_2 with ⟨q1, hq1⟩
      rcases hmod4_k with ⟨q2, hq2⟩
      refine ⟨q1 + q2, by linarith⟩
    have hPk_eq := periodic_eq_aperiodic_add a hk1 hkn
    have hbd1 := hB.2 k hk1 hkn
    have hbd2 := hB.2 (t + t - k) (by omega) (by omega)
    rcases h4Pk with ⟨q, hq⟩
    omega
  obtain ⟨hsum, h4dvd, m, hm, _⟩ := ryser_circulant_hadamard_four_sq (by omega) hCH
  exact ⟨hCH, h4dvd, m, hm, hsum⟩

/-! ## Section 3: Turyn–Storer / Schmidt–Willms Complete Odd Barker Classification -/

/-- For any `±1` sequence `x_0, ..., x_{m-1}`, the product equals `(-1)^((m - ∑ x_j) / 2)`. -/
private lemma pmOne_finset_prod_eq_neg_one_pow {m : ℕ} (x : ℕ → ℤ)
    (hx : ∀ j < m, x j = 1 ∨ x j = -1) :
    ∃ q : ℕ, 2 * (q : ℤ) = (m : ℤ) - ∑ j ∈ Finset.range m, x j ∧
      ∏ j ∈ Finset.range m, x j = (-1 : ℤ) ^ q := by
  induction m with
  | zero =>
    exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq_sum, hq_prod⟩ := ih (fun j hj => hx j (by omega))
    rcases hx m (by omega) with hm1 | hmm1
    · refine ⟨q, ?_, ?_⟩
      · rw [Finset.sum_range_succ, hm1]
        push_cast
        linarith
      · rw [Finset.prod_range_succ, hm1, mul_one, hq_prod]
    · refine ⟨q + 1, ?_, ?_⟩
      · rw [Finset.sum_range_succ, hmm1]
        push_cast
        linarith
      · rw [Finset.prod_range_succ, hmm1, hq_prod, pow_succ]

/-- **Odd Barker Constant Periodic & Alternating Aperiodic Autocorrelation Theorem**:
For any odd-length Barker sequence `a` of length `n = 2t + 1`:
1. `C_k(a) = 0` for all odd `k` (`1 ≤ k < n`),
2. There exists `ε ∈ {-1, +1}` (specifically `ε = (-1)^t`) such that `C_k(a) = ε` for all even
   `2 ≤ k < n` and `P_k(a) = ε` for all `1 ≤ k < n`,
3. `(rowSum a)² = n + (n - 1) * ε` (so `S² = 1` if `n ≡ 3 [MOD 4]` and `S² = 2n - 1` if `n ≡ 1 [MOD 4]`),
4. **Skew-symmetry**: `a_k · a_{n - 1 - k} = (-1)^k · ε` for EVERY `0 ≤ k < n`. -/
theorem odd_barker_structural_theorem {t : ℕ} {a : Fin (2 * t + 1) → ℤ} (hB : IsBarker a) :
    let n := 2 * t + 1
    let eps : ℤ := (-1 : ℤ) ^ t
    (∀ k : ℕ, 1 ≤ k → k < n → Odd k → aperiodicAC a k = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k < n → Even k → aperiodicAC a k = eps) ∧
    (∀ k : ℕ, 1 ≤ k → k < n → periodicAC a k = eps) ∧
    (rowSum a) ^ 2 = (n : ℤ) + ((n - 1 : ℕ) : ℤ) * eps ∧
    (∀ k : ℕ, k < n → seqVal a k * seqVal a (n - 1 - k) = (-1 : ℤ) ^ k * eps) := by
  let n := 2 * t + 1
  -- Step 1: Odd k ⇒ n - k even ⇒ C_k = 0; Even k ⇒ n - k odd ⇒ C_k ∈ {-1, +1}
  have hC_odd : ∀ k : ℕ, 1 ≤ k → k < n → Odd k → aperiodicAC a k = 0 := by
    intro k hk1 hkn ⟨u, hu⟩
    have hpar := aperiodic_parity hB.1 (le_of_lt hkn)
    have hbd := hB.2 k hk1 hkn
    rcases hpar with ⟨q, hq⟩
    have hsub : ((n - k : ℕ) : ℤ) = 2 * ((t : ℤ) - (u : ℤ)) := by omega
    rw [hsub] at hq
    omega
  have hC_even_pm : ∀ k : ℕ, 1 ≤ k → k < n → Even k → aperiodicAC a k = 1 ∨ aperiodicAC a k = -1 := by
    intro k hk1 hkn ⟨u, hu⟩
    have hpar := aperiodic_parity hB.1 (le_of_lt hkn)
    have hbd := hB.2 k hk1 hkn
    rcases hpar with ⟨q, hq⟩
    have hsub : ((n - k : ℕ) : ℤ) = 2 * ((t : ℤ) - (u : ℤ)) + 1 := by omega
    rw [hsub] at hq
    omega
  -- Step 2: Every P_k (1 ≤ k < n) is in {-1, +1} and congruent to 2 S - n (mod 4),
  -- hence ALL P_k (1 ≤ k < n) equal a single constant ε₀ ∈ {-1, +1}!
  have hP_pm : ∀ k : ℕ, 1 ≤ k → k < n → periodicAC a k = 1 ∨ periodicAC a k = -1 := by
    intro k hk1 hkn
    rw [periodic_eq_aperiodic_add a hk1 hkn]
    rcases Nat.even_or_odd k with hev | hodd
    · have hodd' : Odd (n - k) := by
        rcases hev with ⟨u, hu⟩; exact ⟨t - u, by omega⟩
      rw [hC_odd (n - k) (by omega) (by omega) hodd', add_zero]
      exact hC_even_pm k hk1 hkn hev
    · have hev' : Even (n - k) := by
        rcases hodd with ⟨u, hu⟩; exact ⟨t - u, by omega⟩
      rw [hC_odd k hk1 hkn hodd, zero_add]
      exact hC_even_pm (n - k) (by omega) (by omega) hev'
  -- Define ε₀ directly via (2 S - n) mod 4, or prove P_k = P_{n-1} = a_0 a_{n-1} directly when t ≥ 1!
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨fun k hk1 hkn _ => by omega, fun k hk1 hkn _ => by omega,
      fun k hk1 hkn => by omega, ?_, ?_⟩
    · have hS : rowSum a = a ⟨0, by omega⟩ := by simp [rowSum]
      rw [hS, sq, pmOne_sq (hB.1 ⟨0, by omega⟩)]
      norm_num
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.mul_zero, zero_add, Nat.sub_self, pow_zero, one_mul]
      exact pmOne_sq (seqVal_pmOne hB.1 (by omega))
  · have ht1 : 1 ≤ t := by omega
    set eps0 : ℤ := periodicAC a 1
    have heps0_pm : eps0 = 1 ∨ eps0 = -1 := hP_pm 1 (by omega) (by omega)
    have hP_const : ∀ k : ℕ, 1 ≤ k → k < n → periodicAC a k = eps0 := by
      intro k hk1 hkn
      have hm1 := periodic_mod_four hB.1 1
      have hmk := periodic_mod_four hB.1 k
      have h4diff : (4 : ℤ) ∣ (periodicAC a k - eps0) := by
        rcases hm1 with ⟨q1, hq1⟩
        rcases hmk with ⟨q2, hq2⟩
        refine ⟨q2 - q1, ?_⟩
        change periodicAC a k - periodicAC a 1 = 4 * (q2 - q1)
        linarith
      rcases h4diff with ⟨q, hq⟩
      rcases hP_pm k hk1 hkn with hk_pos | hk_neg <;> rcases heps0_pm with h0_pos | h0_neg <;> omega
    have hC_even : ∀ k : ℕ, 1 ≤ k → k < n → Even k → aperiodicAC a k = eps0 := by
      intro k hk1 hkn hev
      have hodd' : Odd (n - k) := by rcases hev with ⟨u, hu⟩; exact ⟨t - u, by omega⟩
      have hP := hP_const k hk1 hkn
      rw [periodic_eq_aperiodic_add a hk1 hkn, hC_odd (n - k) (by omega) (by omega) hodd',
        add_zero] at hP
      exact hP
    -- Step 3: Product-sum skew-symmetry: for all 0 ≤ k < n, a_k * a_{n-1-k} = (-1)^k * eps0!
    -- For 0 ≤ k ≤ n - 2, let P(k) = ∏_{j=0}^k (a_j * a_{n-1-j}) = ∏_{j=0}^k (a_j * a_{n-1-k+j}).
    have hprod_eq : ∀ k : ℕ, k ≤ n - 2 →
        ∏ j ∈ Finset.range (k + 1), (seqVal a j * seqVal a (n - 1 - j)) =
          ∏ j ∈ Finset.range (k + 1), (seqVal a j * seqVal a (n - 1 - k + j)) := by
      intro k hk
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      -- Reindex j ↦ k - j in the second product
      refine Finset.prod_bij (fun j _ => k - j) (fun j hj => by
        rw [Finset.mem_range] at hj ⊢; omega) ?_ ?_ ?_
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_range] at hj1 hj2
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        congr 1
        omega
    -- Evaluate ∏_{j=0}^k (a_j * a_{n-1-k+j}) via pmOne_finset_prod_eq_neg_one_pow and C_{n-1-k}!
    have hprod_val : ∀ k : ℕ, k ≤ n - 2 →
        ∏ j ∈ Finset.range (k + 1), (seqVal a j * seqVal a (n - 1 - j)) =
          if Even k then (-1 : ℤ) ^ ((k / 2) + if eps0 = 1 then 0 else 1)
          else (-1 : ℤ) ^ ((k + 1) / 2) := by
      intro k hk
      rw [hprod_eq k hk]
      obtain ⟨q, hq_sum, hq_prod⟩ := pmOne_finset_prod_eq_neg_one_pow (m := k + 1)
        (fun j => seqVal a j * seqVal a (n - 1 - k + j))
        (fun j hj => pmOne_mul (seqVal_pmOne hB.1 (by omega)) (seqVal_pmOne hB.1 (by omega)))
      have hsum_eq : ∑ j ∈ Finset.range (k + 1), seqVal a j * seqVal a (n - 1 - k + j) =
          aperiodicAC a (n - 1 - k) := by
        unfold aperiodicAC
        have hsub : n - (n - 1 - k) = k + 1 := by omega
        rw [hsub]
        refine Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm j (n - 1 - k)]
      rw [hsum_eq] at hq_sum
      rw [hq_prod]
      by_cases hev : Even k
      · rw [if_pos hev]
        have hC : aperiodicAC a (n - 1 - k) = eps0 := by
          apply hC_even (n - 1 - k) (by omega) (by omega)
          rcases hev with ⟨u, hu⟩; exact ⟨t - u, by omega⟩
        rw [hC] at hq_sum
        rcases heps0_pm with h1 | hm1
        · rw [h1] at hq_sum ⊢
          have hq_eq : q = k / 2 := by rcases hev with ⟨u, hu⟩; omega
          simp [hq_eq]
        · rw [hm1] at hq_sum ⊢
          have hq_eq : q = k / 2 + 1 := by rcases hev with ⟨u, hu⟩; omega
          simp [hq_eq]
      · rw [if_neg hev]
        have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        have hC : aperiodicAC a (n - 1 - k) = 0 := by
          apply hC_odd (n - 1 - k) (by omega) (by omega)
          rcases hodd with ⟨u, hu⟩; exact ⟨t - u - 1, by omega⟩
        rw [hC] at hq_sum
        have hq_eq : q = (k + 1) / 2 := by rcases hodd with ⟨u, hu⟩; omega
        rw [hq_eq]
    -- Deduce a_k * a_{n-1-k} = (-1)^k * eps0 for ALL 0 ≤ k ≤ n - 2 (and k = n - 1 by symmetry k = 0)!
    have hskew0 : ∀ k : ℕ, k < n → seqVal a k * seqVal a (n - 1 - k) = (-1 : ℤ) ^ k * eps0 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have h0 := hprod_val 0 (by omega)
        simp only [zero_add, Finset.prod_range_one, Nat.sub_zero, Even.zero,
          Nat.zero_div, pow_zero, one_mul] at h0 ⊢
        rcases heps0_pm with h1 | h1 <;> simp [h1] at h0 ⊢ <;> exact h0
      · by_cases hklast : k = n - 1
        · subst hklast
          have h0 := hprod_val 0 (by omega)
          simp only [zero_add, Finset.prod_range_one, Nat.sub_zero, Even.zero,
            Nat.zero_div] at h0
          have hrev : seqVal a (n - 1) * seqVal a (n - 1 - (n - 1)) =
              seqVal a 0 * seqVal a (n - 1) := by
            rw [Nat.sub_self, mul_comm]
          rw [hrev, h0]
          have hev_n1 : Even (n - 1) := ⟨t, by omega⟩
          rw [hev_n1.neg_one_pow, one_mul]
          rcases heps0_pm with h1 | h1 <;> simp [h1]
        · have hk_le : k ≤ n - 2 := by omega
          have hpk := hprod_val k hk_le
          have hpk1 := hprod_val (k - 1) (by omega)
          have hsplit : ∏ j ∈ Finset.range (k + 1), (seqVal a j * seqVal a (n - 1 - j)) =
              (∏ j ∈ Finset.range k, (seqVal a j * seqVal a (n - 1 - j))) *
              (seqVal a k * seqVal a (n - 1 - k)) := Finset.prod_range_succ _ k
          have hksub : k - 1 + 1 = k := by omega
          rw [hksub] at hpk1
          rw [hsplit, hpk1] at hpk
          set x := seqVal a k * seqVal a (n - 1 - k)
          -- Multiply both sides by the previous product (which is ±1, so self-inverse!)
          rcases Nat.even_or_odd k with hev | hodd
          · have hnot_ev : ¬ Even (k - 1) := by
              rcases hev with ⟨u, hu⟩
              rw [Nat.not_even_iff_odd]
              exact ⟨u - 1, by omega⟩
            rw [if_pos hev, if_neg hnot_ev] at hpk
            rw [hev.neg_one_pow, one_mul]
            have hsq : (-1 : ℤ) ^ (k / 2) * (-1 : ℤ) ^ (k / 2) = 1 := by
              rw [← mul_pow]; simp
            rcases heps0_pm with h1 | hm1
            · rw [h1] at hpk ⊢
              simp only [↓reduceIte, add_zero] at hpk
              have := congrArg (fun z => (-1 : ℤ) ^ (k / 2) * z) hpk
              linear_combination this - x * hsq + hsq
            · rw [hm1] at hpk ⊢
              simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, pow_succ] at hpk
              have := congrArg (fun z => (-1 : ℤ) ^ (k / 2) * z) hpk
              linear_combination this - x * hsq - hsq
          · have hev1 : Even (k - 1) := by
              rcases hodd with ⟨u, hu⟩
              exact ⟨u, by omega⟩
            have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
            rw [if_neg hnot_ev, if_pos hev1] at hpk
            have hhalf1 : (k - 1) / 2 = k / 2 := by rcases hodd with ⟨u, hu⟩; omega
            have hhalf2 : (k + 1) / 2 = k / 2 + 1 := by rcases hodd with ⟨u, hu⟩; omega
            rw [hhalf1, hhalf2] at hpk
            rw [hodd.neg_one_pow]
            have hsq : (-1 : ℤ) ^ (k / 2) * (-1 : ℤ) ^ (k / 2) = 1 := by
              rw [← mul_pow]; simp
            rcases heps0_pm with h1 | hm1
            · rw [h1] at hpk ⊢
              simp only [↓reduceIte, add_zero, pow_succ] at hpk
              have := congrArg (fun z => (-1 : ℤ) ^ (k / 2) * z) hpk
              linear_combination this - x * hsq - hsq
            · rw [hm1] at hpk ⊢
              simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte] at hpk
              have hsq1 : (-1 : ℤ) ^ (k / 2 + 1) * (-1 : ℤ) ^ (k / 2 + 1) = 1 := by
                rw [← mul_pow]; simp
              have := congrArg (fun z => (-1 : ℤ) ^ (k / 2 + 1) * z) hpk
              linear_combination this - x * hsq1 + hsq1
    -- Step 4: Plug k = t into hskew0 to pin down eps0 = (-1)^t!
    have heps0_eq : eps0 = (-1 : ℤ) ^ t := by
      have hmid := hskew0 t (by omega)
      have hsub : n - 1 - t = t := by omega
      rw [hsub, pmOne_sq (seqVal_pmOne hB.1 (by omega))] at hmid
      have hsq : (-1 : ℤ) ^ t * (-1 : ℤ) ^ t = 1 := by rw [← mul_pow]; simp
      have hmul : (-1 : ℤ) ^ t * 1 = (-1 : ℤ) ^ t * ((-1 : ℤ) ^ t * eps0) :=
        congrArg (fun z => (-1 : ℤ) ^ t * z) hmid
      rw [mul_one, ← mul_assoc, hsq, one_mul] at hmul
      exact hmul.symm
    rw [heps0_eq] at hP_const hC_even hskew0
    refine ⟨hC_odd, hC_even, hP_const, ?_, hskew0⟩
    rw [← sum_periodic_eq_sq]
    have hsplit : ∑ k ∈ Finset.range n, periodicAC a k =
        periodicAC a 0 + ∑ k ∈ Finset.Ico 1 n, periodicAC a k := by
      have h1 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
    rw [hsplit, periodicAC_zero hB.1]
    have hico : ∑ k ∈ Finset.Ico 1 n, periodicAC a k = ((n - 1 : ℕ) : ℤ) * (-1 : ℤ) ^ t := by
      rw [Finset.sum_congr rfl fun k hk => hP_const k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hico]

/-- **Normalization Lemma for Barker Sequences**:
Every Barker sequence of length `n ≥ 2` can be transformed (via global negation and alternating
sign flip `(-1)^i a_i`) into a Barker sequence with `a_0 = 1` and `a_1 = 1`. -/
theorem barker_exists_normalized {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ} (hB : IsBarker a) :
    ∃ b : Fin n → ℤ, IsBarker b ∧ b ⟨0, by omega⟩ = 1 ∧ b ⟨1, by omega⟩ = 1 := by
  let s0 : ℤ := a ⟨0, by omega⟩
  let s1 : ℤ := s0 * a ⟨1, by omega⟩
  let b : Fin n → ℤ := fun i => s0 * s1 ^ i.val * a i
  have hs0 : s0 = 1 ∨ s0 = -1 := hB.1 ⟨0, by omega⟩
  have hs1 : s1 = 1 ∨ s1 = -1 := pmOne_mul hs0 (hB.1 ⟨1, by omega⟩)
  have hs1_pow : ∀ m : ℕ, s1 ^ m = 1 ∨ s1 ^ m = -1 := by
    intro m; rcases hs1 with h | h
    · left; rw [h, one_pow]
    · rw [h]; rcases Nat.even_or_odd m with hev | hodd
      · left; exact hev.neg_one_pow
      · right; exact hodd.neg_one_pow
  have hb_pm : IsPmOne b := fun i => pmOne_mul (pmOne_mul hs0 (hs1_pow i.val)) (hB.1 i)
  have hb_ac : ∀ k : ℕ, 1 ≤ k → k < n → aperiodicAC b k = s1 ^ k * aperiodicAC a k := by
    intro k hk1 hkn
    unfold aperiodicAC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < n - k := Finset.mem_range.mp hi
    simp only [seqVal, dif_pos (show i < n by omega), dif_pos (show i + k < n by omega), b]
    have hs0sq : s0 * s0 = 1 := pmOne_sq hs0
    have hs1sq : s1 ^ i * s1 ^ i = 1 := pmOne_sq (hs1_pow i)
    calc
      s0 * s1 ^ i * a ⟨i, by omega⟩ * (s0 * s1 ^ (i + k) * a ⟨i + k, by omega⟩)
        = (s0 * s0) * (s1 ^ i * s1 ^ i) * s1 ^ k * (a ⟨i, by omega⟩ * a ⟨i + k, by omega⟩) := by
          rw [pow_add]; ring
      _ = s1 ^ k * (a ⟨i, by omega⟩ * a ⟨i + k, by omega⟩) := by
          rw [hs0sq, hs1sq, one_mul, one_mul]
  refine ⟨b, ⟨hb_pm, fun k hk1 hkn => ?_⟩, ?_, ?_⟩
  · rw [hb_ac k hk1 hkn]
    have hbd := hB.2 k hk1 hkn
    rcases hs1_pow k with h1 | h1 <;> rw [h1] <;> constructor <;> linarith
  · simp only [b, pow_zero, mul_one]
    exact pmOne_sq hs0
  · simp only [b, pow_one]
    have hs0sq : s0 * s0 = 1 := pmOne_sq hs0
    have ha1sq : a ⟨1, by omega⟩ * a ⟨1, by omega⟩ = 1 := pmOne_sq (hB.1 ⟨1, by omega⟩)
    calc
      s0 * (s0 * a ⟨1, by omega⟩) * a ⟨1, by omega⟩
        = (s0 * s0) * (a ⟨1, by omega⟩ * a ⟨1, by omega⟩) := by ring
      _ = 1 := by rw [hs0sq, ha1sq, one_mul]

/-- Sign-change step `δ_k = (a_k - a_{k-1}) / 2 ∈ {-1, 0, +1}` for `1 ≤ k < n`. -/
def signStep {n : ℕ} (a : Fin n → ℤ) (k : ℕ) : ℤ :=
  (seqVal a k - seqVal a (k - 1)) / 2

/-- **Odd Barker Folded Sign-Change Identity, Doubling Law & Complementation**:
For any normalized odd Barker sequence `a` of length `n = 2t + 1` (`t ≥ 1`, `a_0 = a_1 = 1`):
1. `δ_k ∈ {-1, 0, +1}` and `2 * δ_k = a_k - a_{k-1}` for `1 ≤ k < n`, with `δ_1 = 0`.
2. **Complementation**: `(δ_{n - k} ≠ 0) ↔ (δ_k = 0)` for all `1 ≤ k ≤ n - 1`.
3. **Exact Folded Identity**: For all `r ≥ 1` with `2 * r ≤ n - 2`,
   `δ_{2r} + (-1)^r δ_r² + 2 ∑_{i=1}^{r-1} (-1)^i δ_i δ_{2r - i} = 0`.
4. **Doubling Law**: For all `r ≥ 1` with `2 * r ≤ n - 2`, `(δ_{2r} ≠ 0) ↔ (δ_r ≠ 0)`. -/
theorem odd_barker_sign_change_laws {t : ℕ} (ht : 1 ≤ t) {a : Fin (2 * t + 1) → ℤ}
    (hB : IsBarker a) (ha0 : a ⟨0, by omega⟩ = 1) (ha1 : a ⟨1, by omega⟩ = 1) :
    let n := 2 * t + 1
    (∀ k, 1 ≤ k → k < n →
      2 * signStep a k = seqVal a k - seqVal a (k - 1) ∧
      (signStep a k = -1 ∨ signStep a k = 0 ∨ signStep a k = 1)) ∧
    signStep a 1 = 0 ∧
    (∀ k, 1 ≤ k → k < n → (signStep a (n - k) ≠ 0 ↔ signStep a k = 0)) ∧
    (∀ r, 1 ≤ r → 2 * r ≤ n - 2 →
      signStep a (2 * r) + (-1 : ℤ) ^ r * (signStep a r) ^ 2 +
        2 * ∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * signStep a i * signStep a (2 * r - i) = 0) ∧
    (∀ r, 1 ≤ r → 2 * r ≤ n - 2 → (signStep a (2 * r) ≠ 0 ↔ signStep a r ≠ 0)) := by
  let n := 2 * t + 1
  let eps : ℤ := (-1 : ℤ) ^ t
  obtain ⟨hC_odd, hC_even, _, _, hskew⟩ := odd_barker_structural_theorem hB
  -- Part 1: 2 * δ_k = a_k - a_{k-1} and δ_k ∈ {-1, 0, 1}
  have hstep_prop : ∀ k, 1 ≤ k → k < n →
      2 * signStep a k = seqVal a k - seqVal a (k - 1) ∧
      (signStep a k = -1 ∨ signStep a k = 0 ∨ signStep a k = 1) := by
    intro k hk1 hkn
    have h1 := seqVal_pmOne hB.1 hkn
    have h2 := seqVal_pmOne hB.1 (show k - 1 < n by omega)
    unfold signStep
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  have hstep1 : signStep a 1 = 0 := by
    unfold signStep seqVal
    rw [dif_pos (show 1 < 2 * t + 1 by omega), dif_pos (show 1 - 1 < 2 * t + 1 by omega)]
    rw [ha1, show (⟨1 - 1, _⟩ : Fin (2 * t + 1)) = ⟨0, by omega⟩ from rfl, ha0]
    norm_num
  -- Part 2: Complementation (δ_{n-k} ≠ 0 ↔ δ_k = 0)
  have hcomp : ∀ k, 1 ≤ k → k < n → (signStep a (n - k) ≠ 0 ↔ signStep a k = 0) := by
    intro k hk1 hkn
    have hsk1 := hskew k hkn
    have hsk2 := hskew (k - 1) (by omega)
    have hidx : n - 1 - (k - 1) = n - k := by omega
    rw [hidx] at hsk2
    have hprod_neg : seqVal a k * seqVal a (k - 1) =
        -(seqVal a (n - k) * seqVal a (n - k - 1)) := by
      have heps_sq : eps * eps = 1 := by
        unfold eps; rw [← mul_pow]; simp
      have hpow_neg : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k - 1) = -1 := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hk_eq, pow_succ]
        have hsq : (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k - 1) = 1 := by rw [← mul_pow]; simp
        linear_combination -hsq
      have hmul : (seqVal a k * seqVal a (n - 1 - k)) * (seqVal a (k - 1) * seqVal a (n - k)) = -1 := by
        rw [hsk1, hsk2]
        linear_combination (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k - 1) * heps_sq + hpow_neg
      have hsq_nk : seqVal a (n - k) * seqVal a (n - k) = 1 :=
        pmOne_sq (seqVal_pmOne hB.1 (by omega))
      have hsq_n1k : seqVal a (n - 1 - k) * seqVal a (n - 1 - k) = 1 :=
        pmOne_sq (seqVal_pmOne hB.1 (by omega))
      have hsub_eq : n - k - 1 = n - 1 - k := by omega
      rw [hsub_eq]
      linear_combination (seqVal a (n - k) * seqVal a (n - 1 - k)) * hmul -
        seqVal a k * seqVal a (k - 1) * seqVal a (n - 1 - k) * seqVal a (n - 1 - k) * hsq_nk -
        seqVal a k * seqVal a (k - 1) * hsq_n1k
    have h1 := seqVal_pmOne hB.1 hkn
    have h2 := seqVal_pmOne hB.1 (show k - 1 < n by omega)
    have h3 := seqVal_pmOne hB.1 (show n - k < n by omega)
    have h4 := seqVal_pmOne hB.1 (show n - k - 1 < n by omega)
    have hp1 := (hstep_prop k hk1 hkn).1
    have hp2 := (hstep_prop (n - k) (by omega) (by omega)).1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      simp [h1, h2, h3, h4] at hprod_neg hp1 hp2 ⊢ <;> omega
  -- Part 3: Folded sum F(m) = ∑_{j=0}^m (-1)^j a_j a_{m-j} equals 1 for even m ≤ n - 2
  -- and 0 for odd m ≤ n - 2!
  let F : ℕ → ℤ := fun m => ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * seqVal a j * seqVal a (m - j)
  have hF_even : ∀ m, m ≤ n - 2 → Even m → F m = 1 := by
    intro m hm hev
    have hC : aperiodicAC a (n - 1 - m) = eps := by
      by_cases hm0 : m = 0
      · subst hm0
        -- Actually n - 1 is even and ≥ 2 since t ≥ 1!
        exact hC_even (n - 1) (by omega) (by omega) ⟨t, by omega⟩
      · apply hC_even (n - 1 - m) (by omega) (by omega)
        rcases hev with ⟨u, hu⟩; exact ⟨t - u, by omega⟩
    have hrel : aperiodicAC a (n - 1 - m) = eps * F m := by
      unfold aperiodicAC F
      have hsub : n - (n - 1 - m) = m + 1 := by omega
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsk := hskew (m - j) (by omega)
      have hidx : n - 1 - (m - j) = j + (n - 1 - m) := by omega
      rw [hidx] at hsk
      have hsq : seqVal a (m - j) * seqVal a (m - j) = 1 :=
        pmOne_sq (seqVal_pmOne hB.1 (by omega))
      have hpow : (-1 : ℤ) ^ (m - j) = (-1 : ℤ) ^ j := by
        rcases hev with ⟨u, hu⟩
        have hpar_eq : (m - j) % 2 = j % 2 := by omega
        rcases Nat.even_or_odd j with hj_ev | hj_odd
        · have hmj_ev : Even (m - j) := by rcases hj_ev with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
          rw [hj_ev.neg_one_pow, hmj_ev.neg_one_pow]
        · have hmj_odd : Odd (m - j) := by rcases hj_odd with ⟨v, hv⟩; exact ⟨u - v - 1, by omega⟩
          rw [hj_odd.neg_one_pow, hmj_odd.neg_one_pow]
      have ha_mj : seqVal a (j + (n - 1 - m)) = (-1 : ℤ) ^ j * eps * seqVal a (m - j) := by
        rw [hpow] at hsk
        linear_combination seqVal a (m - j) * hsk - seqVal a (j + (n - 1 - m)) * hsq
      rw [ha_mj]
      ring
    rw [hrel] at hC
    have heps_sq : eps * eps = 1 := by unfold eps; rw [← mul_pow]; simp
    have := congrArg (fun z => eps * z) hC
    linear_combination this - F m * heps_sq + heps_sq
  -- Exact telescoping identity for any r ≥ 1 with 2r ≤ n - 2:
  -- ∑_{i=0}^{2r} (-1)^i d_i d_{2r-i} = F(2r) - F(2r - 2) = 0, where d_0 = 1, d_k = 2 δ_k!
  have hfolded : ∀ r, 1 ≤ r → 2 * r ≤ n - 2 →
      signStep a (2 * r) + (-1 : ℤ) ^ r * (signStep a r) ^ 2 +
        2 * ∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * signStep a i * signStep a (2 * r - i) = 0 := by
    intro r hr h2r
    let aExt : ℤ → ℤ := fun z => if 0 ≤ z then seqVal a z.toNat else 0
    let dVal : ℕ → ℤ := fun i => aExt (i : ℤ) - aExt ((i : ℤ) - 1)
    have hd0 : dVal 0 = 1 := by
      simp only [dVal, aExt, Nat.cast_zero, le_refl, ↓reduceIte, Int.toNat_zero, zero_sub,
        show ¬ ((0 : ℤ) ≤ -1) by norm_num, sub_zero, seqVal, dif_pos (show 0 < 2 * t + 1 by omega)]
      exact ha0
    have hdk : ∀ k, 1 ≤ k → k < n → dVal k = 2 * signStep a k := by
      intro k hk1 hkn
      have h1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
      have h2 : ((k : ℤ) - 1).toNat = k - 1 := by omega
      simp only [dVal, aExt, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, h1, h2]
      exact (hstep_prop k hk1 hkn).1.symm
    -- Step A: Telescoping identity ∑_{i=0}^{2r} (-1)^i d_i d_{2r-i} = F(2r) - F(2r-2)
    have htelesc : ∑ i ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) =
        F (2 * r) - F (2 * r - 2) := by
      have hexp : ∀ i ∈ Finset.range (2 * r + 1),
          (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) =
            (-1 : ℤ) ^ i * aExt i * aExt ((2 * r - i : ℕ) : ℤ) -
            (-1 : ℤ) ^ i * aExt i * aExt (((2 * r - i : ℕ) : ℤ) - 1) -
            (-1 : ℤ) ^ i * aExt ((i : ℤ) - 1) * aExt ((2 * r - i : ℕ) : ℤ) +
            (-1 : ℤ) ^ i * aExt ((i : ℤ) - 1) * aExt (((2 * r - i : ℕ) : ℤ) - 1) := by
        intro i _; unfold dVal; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      have hS1 : ∑ i ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ i * aExt i * aExt ((2 * r - i : ℕ) : ℤ) =
          F (2 * r) := by
        unfold F
        refine Finset.sum_congr rfl fun i _ => by simp [aExt]
      have hS2_eq_S3 :
          ∑ i ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ i * aExt i * aExt (((2 * r - i : ℕ) : ℤ) - 1) =
          -(∑ i ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ i * aExt ((i : ℤ) - 1) * aExt ((2 * r - i : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_sub]
        have hm1 : aExt (-1) = 0 := by simp [aExt]
        rw [hm1, mul_zero, add_zero]
        rw [Finset.sum_range_succ']
        have h0m1 : aExt ((0 : ℕ) - 1) = 0 := by simp [aExt]
        rw [h0m1, mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < 2 * r := Finset.mem_range.mp hi
        have hc1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
        have hc2 : ((2 * r - i : ℕ) : ℤ) - 1 = ((2 * r - (i + 1) : ℕ) : ℤ) := by omega
        rw [hc1, hc2, pow_succ]
        ring
      have hS4 : ∑ i ∈ Finset.range (2 * r + 1),
          (-1 : ℤ) ^ i * aExt ((i : ℤ) - 1) * aExt (((2 * r - i : ℕ) : ℤ) - 1) = -F (2 * r - 2) := by
        rw [Finset.sum_range_succ']
        have h0m1 : aExt ((0 : ℕ) - 1) = 0 := by simp [aExt]
        rw [h0m1, mul_zero, zero_mul, add_zero]
        have hrg : Finset.range (2 * r) = Finset.range ((2 * r - 1) + 1) := by congr 1; omega
        rw [hrg, Finset.sum_range_succ]
        have hlast : aExt (((2 * r - (2 * r - 1 + 1) : ℕ) : ℤ) - 1) = 0 := by
          have : 2 * r - (2 * r - 1 + 1) = 0 := by omega
          rw [this]; simp [aExt]
        rw [hlast, mul_zero, add_zero]
        unfold F
        have hlen : 2 * r - 2 + 1 = 2 * r - 1 := by omega
        rw [hlen, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < 2 * r - 1 := Finset.mem_range.mp hi
        have hc1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
        have hc2 : ((2 * r - (i + 1) : ℕ) : ℤ) - 1 = ((2 * r - 2 - i : ℕ) : ℤ) := by omega
        rw [hc1, hc2, pow_succ]
        simp [aExt]
      rw [hS1, hS2_eq_S3, hS4]
      ring
    -- Step B: F(2r) - F(2r - 2) = 1 - 1 = 0!
    have hF_diff : F (2 * r) - F (2 * r - 2) = 0 := by
      rw [hF_even (2 * r) h2r ⟨r, by omega⟩, hF_even (2 * r - 2) (by omega) ⟨r - 1, by omega⟩,
        sub_self]
    rw [hF_diff] at htelesc
    -- Step C: Split ∑_{i=0}^{2r} into i = 0, i = 2r, i = r, and symmetric pairs i ∈ [1, r) ↔ 2r - i ∈ (r, 2r)
    have hsplit :
        ∑ i ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) =
          4 * (signStep a (2 * r) + (-1 : ℤ) ^ r * (signStep a r) ^ 2 +
            2 * ∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * signStep a i * signStep a (2 * r - i)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, hd0, mul_one,
        (show Even (2 * r) from ⟨r, by omega⟩).neg_one_pow, one_mul, hdk (2 * r) (by omega) (by omega)]
      have hrg : Finset.range (2 * r) = Finset.range ((2 * r - 1) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul, hd0, hdk (2 * r) (by omega) (by omega)]
      -- Remaining sum is over j ∈ range (2r - 1), representing i = j + 1 ∈ Ico 1 (2r)
      have hmid : ∑ j ∈ Finset.range (2 * r - 1),
          (-1 : ℤ) ^ (j + 1) * dVal (j + 1) * dVal (2 * r - (j + 1)) =
          ∑ i ∈ Finset.Ico 1 (2 * r), (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) := by
        refine Finset.sum_bij (fun j _ => j + 1)
          (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun i hi => ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
            by have := Finset.mem_Ico.mp hi; omega⟩)
          (fun _ _ => rfl)
      rw [hmid]
      -- Split Ico 1 (2r) = Ico 1 r ∪ {r} ∪ Ico (r+1) (2r)
      have hico_split : ∑ i ∈ Finset.Ico 1 (2 * r), (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) =
          (∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i)) +
          (-1 : ℤ) ^ r * dVal r * dVal (2 * r - r) +
          (∑ i ∈ Finset.Ico (r + 1) (2 * r), (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i)) := by
        have h1 : Finset.Ico 1 (2 * r) = Finset.Ico 1 r ∪ Finset.Ico r (2 * r) :=
          (Finset.Ico_union_Ico_eq_Ico hr (by omega)).symm
        have h2 : Finset.Ico r (2 * r) = insert r (Finset.Ico (r + 1) (2 * r)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 r (2 * r)),
          h2, Finset.sum_insert (by simp)]
        ring
      rw [hico_split]
      -- Right half equals left half by i ↦ 2r - i!
      have hsym : ∑ i ∈ Finset.Ico (r + 1) (2 * r), (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) =
          ∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) := by
        refine Finset.sum_bij (fun i _ => 2 * r - i)
          (fun i hi => by
            rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun i1 hi1 i2 hi2 heq => by
            rcases Finset.mem_Ico.mp hi1 with ⟨_, _⟩
            rcases Finset.mem_Ico.mp hi2 with ⟨_, _⟩
            omega)
          (fun j hj => by
            rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
            exact ⟨2 * r - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun i hi => by
            rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
            have hsub : 2 * r - (2 * r - i) = i := by omega
            have hpow : (-1 : ℤ) ^ (2 * r - i) = (-1 : ℤ) ^ i := by
              rcases Nat.even_or_odd i with hi_ev | hi_odd
              · have h2_ev : Even (2 * r - i) := by rcases hi_ev with ⟨u, hu⟩; exact ⟨r - u, by omega⟩
                rw [hi_ev.neg_one_pow, h2_ev.neg_one_pow]
              · have h2_odd : Odd (2 * r - i) := by rcases hi_odd with ⟨u, hu⟩; exact ⟨r - u - 1, by omega⟩
                rw [hi_odd.neg_one_pow, h2_odd.neg_one_pow]
            rw [hsub, hpow]
            ring)
      rw [hsym, show 2 * r - r = r by omega, hdk r hr (by omega)]
      have hsum_d : ∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * dVal i * dVal (2 * r - i) =
          4 * ∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * signStep a i * signStep a (2 * r - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases Finset.mem_Ico.mp hi with ⟨hi1, hir⟩
        rw [hdk i hi1 (by omega), hdk (2 * r - i) (by omega) (by omega)]
        ring
      rw [hsum_d]
      ring
    rw [hsplit] at htelesc
    omega
  -- Part 4: Doubling Law directly by reducing hfolded modulo 2!
  have hdoub : ∀ r, 1 ≤ r → 2 * r ≤ n - 2 → (signStep a (2 * r) ≠ 0 ↔ signStep a r ≠ 0) := by
    intro r hr h2r
    have hf := hfolded r hr h2r
    have hp1 := (hstep_prop (2 * r) (by omega) (by omega)).2
    have hp2 := (hstep_prop r hr (by omega)).2
    have hpow : (-1 : ℤ) ^ r = 1 ∨ (-1 : ℤ) ^ r = -1 := by
      rcases Nat.even_or_odd r with hev | hodd
      · left; exact hev.neg_one_pow
      · right; exact hodd.neg_one_pow
    rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 | h2 <;>
      rcases hpow with hp | hp <;> simp [h1, h2, hp] at hf ⊢ <;> omega
  exact ⟨hstep_prop, hstep1, hcomp, hfolded, hdoub⟩

/-- **Odd Multiples of 3 Obstruction**:
No odd Barker sequence exists of any odd length `n ≥ 9` divisible by `3` (in particular `n ≠ 9`). -/
theorem odd_barker_not_div_three {n : ℕ} (hn : 9 ≤ n) (hodd : Odd n) (h3 : 3 ∣ n) :
    ¬ ∃ a : Fin n → ℤ, IsBarker a := by
  rintro ⟨a, hB⟩
  rcases hodd with ⟨t, rfl⟩
  have ht : 4 ≤ t := by omega
  obtain ⟨b, hBb, hb0, hb1⟩ := barker_exists_normalized (by omega) hB
  obtain ⟨_, _, hcomp, _, hdoub⟩ := odd_barker_sign_change_laws (by omega) hBb hb0 hb1
  rcases h3 with ⟨m, hm⟩
  -- m = n / 3 satisfies 3 ≤ m, 2 * m = n - m ≤ n - 3 ≤ n - 2!
  -- Doubling gives (δ_{2m} ≠ 0 ↔ δ_m ≠ 0), while complementation gives (δ_{2m} ≠ 0 ↔ δ_m = 0)!
  have h1 := hdoub m (by omega) (by omega)
  have h2 := hcomp m (by omega) (by omega)
  rw [show 2 * t + 1 - m = 2 * m by omega] at h2
  tauto

/-- **Turyn–Storer (1961) / Schmidt–Willms (2016) Main Upper Bound**:
No Barker sequence of odd length `n > 13` exists! -/
theorem odd_barker_le_thirteen {n : ℕ} (hodd : Odd n) (hgt : 13 < n) :
    ¬ ∃ a : Fin n → ℤ, IsBarker a := by
  rintro ⟨a, hB⟩
  rcases hodd with ⟨t, rfl⟩
  set N := 2 * t + 1
  have hN15 : 15 ≤ N := by omega
  obtain ⟨b, hBb, hb0, hb1⟩ := barker_exists_normalized (by omega) hB
  obtain ⟨hstep_prop, hstep1, hcomp, hfolded, hdoub⟩ :=
    odd_barker_sign_change_laws (by omega) hBb hb0 hb1
  -- Step 1: Existence of least sign change p ∈ [1, N-1]
  have hex_p : ∃ k : ℕ, 1 ≤ k ∧ k < N ∧ signStep b k ≠ 0 := by
    refine ⟨N - 1, by omega, by omega, ?_⟩
    exact (hcomp 1 (by omega) (by omega)).mpr hstep1
  classical
  let p : ℕ := Nat.find hex_p
  have hp_spec : 1 ≤ p ∧ p < N ∧ signStep b p ≠ 0 := Nat.find_spec hex_p
  have hp_min : ∀ k, 1 ≤ k → k < p → signStep b k = 0 := by
    intro k hk1 hkp
    by_contra hne
    exact Nat.find_min hex_p hkp ⟨hk1, by omega, hne⟩
  -- Since δ_1 = 0, δ_2 = 0 (doubling), complementation gives δ_{N-2} ≠ 0, so 3 ≤ p ≤ N - 2!
  have hstep2 : signStep b 2 = 0 := by
    have := hdoub 1 (by omega) (by omega)
    tauto
  have hstep_N2 : signStep b (N - 2) ≠ 0 := (hcomp 2 (by omega) (by omega)).mpr hstep2
  have hp_le_N2 : p ≤ N - 2 := Nat.find_min' hex_p ⟨by omega, by omega, hstep_N2⟩
  have hp_ge3 : 3 ≤ p := by
    by_contra hlt
    have hp12 : p = 1 ∨ p = 2 := by omega
    rcases hp12 with hp1 | hp2
    · rw [hp1] at hp_spec; exact hp_spec.2.2 hstep1
    · rw [hp2] at hp_spec; exact hp_spec.2.2 hstep2
  have hp_odd : Odd p := by
    by_contra hnot
    have hev : Even p := Nat.not_odd_iff_even.mp hnot
    rcases hev with ⟨r, hr⟩
    have hd := hdoub r (by omega) (by omega)
    rw [show 2 * r = p by omega] at hd
    exact (hd.mp hp_spec.2.2) (hp_min r (by omega) (by omega))
  -- Step 2: Existence of least sign change q ∈ [1, N-1] NOT divisible by p
  have hex_q : ∃ k : ℕ, 1 ≤ k ∧ k < N ∧ ¬ p ∣ k ∧ signStep b k ≠ 0 := by
    by_cases hdvd : p ∣ (N - 2)
    · refine ⟨N - 1, by omega, by omega, ?_, (hcomp 1 (by omega) (by omega)).mpr hstep1⟩
      intro hdvd2
      have h1 : p ∣ ((N - 1) - (N - 2)) := Nat.dvd_sub hdvd2 hdvd
      rw [show (N - 1) - (N - 2) = 1 by omega] at h1
      have := Nat.le_of_dvd (by norm_num) h1
      omega
    · exact ⟨N - 2, by omega, by omega, hdvd, hstep_N2⟩
  let q : ℕ := Nat.find hex_q
  have hq_spec : 1 ≤ q ∧ q < N ∧ ¬ p ∣ q ∧ signStep b q ≠ 0 := Nat.find_spec hex_q
  have hq_min : ∀ k, 1 ≤ k → k < q → ¬ p ∣ k → signStep b k = 0 := by
    intro k hk1 hkq hndvd
    by_contra hne
    exact Nat.find_min hex_q hkq ⟨hk1, by omega, hndvd, hne⟩
  have hp_lt_q : p < q := by
    by_contra hle
    have hne : q ≠ p := fun heq => hq_spec.2.2.1 (heq ▸ dvd_refl p)
    exact hq_spec.2.2.2 (hp_min q hq_spec.1 (by omega))
  -- Step 3: Prove N ≤ 2 * q - 1 (both when q = N - 1 and when q ≤ N - 2!)
  have hN_le_2q : N ≤ 2 * q - 1 := by
    by_cases hq_last : q = N - 1
    · omega
    · have hq_le_N2 : q ≤ N - 2 := by omega
      -- Since q ≤ N - 2, q is ODD (by doubling + p odd!)
      have hq_odd : Odd q := by
        by_contra hnot
        rcases Nat.not_odd_iff_even.mp hnot with ⟨r, hr⟩
        have hd := hdoub r (by omega) (by omega)
        rw [show 2 * r = q by omega] at hd
        have hndvd_r : ¬ p ∣ r := fun hdvd_r => hq_spec.2.2.1 (by
          rcases hdvd_r with ⟨c, hc⟩; exact ⟨2 * c, by rw [hr, hc]; ring⟩)
        exact (hd.mp hq_spec.2.2.2) (hq_min r (by omega) (by omega) hndvd_r)
      -- Prove N ≤ p + q + 1 using the folded equation at 2r = p + q!
      have hN_le_pq : N ≤ p + q + 1 := by
        by_contra hgt_pq
        have h2r_le : p + q ≤ N - 2 := by omega
        rcases hp_odd with ⟨up, hup⟩
        rcases hq_odd with ⟨uq, huq⟩
        let r := up + uq + 1
        have h2r_eq : 2 * r = p + q := by omega
        have hr_lt_q : r < q := by omega
        have hp_lt_r : p < r := by omega
        have hndvd_r : ¬ p ∣ r := by
          intro hr_dvd
          have hp_2r : p ∣ (2 * r) := dvd_mul_of_dvd_right hr_dvd 2
          rw [h2r_eq] at hp_2r
          exact hq_spec.2.2.1 ((Nat.dvd_add_right (dvd_refl p)).mp hp_2r)
        have hstep_r : signStep b r = 0 := hq_min r (by omega) hr_lt_q hndvd_r
        -- Every term i ∈ Ico 1 r with i ≠ p vanishes in the folded sum!
        have hsum_single :
            ∑ i ∈ Finset.Ico 1 r, (-1 : ℤ) ^ i * signStep b i * signStep b (2 * r - i) =
              (-1 : ℤ) ^ p * signStep b p * signStep b q := by
          rw [Finset.sum_eq_single p]
          · rw [show 2 * r - p = q by omega]
          · intro i hi hip
            rcases Finset.mem_Ico.mp hi with ⟨hi1, hir⟩
            by_cases hi_lt_p : i < p
            · rw [hp_min i hi1 hi_lt_p, mul_zero, zero_mul]
            · by_cases hpi : p ∣ i
              · -- Since p ∣ i and p ∤ q, p ∤ (p + q - i) and p + q - i < q ⇒ δ_{2r - i} = 0!
                have hlt_q : 2 * r - i < q := by omega
                have hndvd_sub : ¬ p ∣ (2 * r - i) := by
                  intro hsub
                  have hadd : p ∣ (i + (2 * r - i)) := Nat.dvd_add hpi hsub
                  rw [show i + (2 * r - i) = p + q by omega] at hadd
                  exact hq_spec.2.2.1 ((Nat.dvd_add_right (dvd_refl p)).mp hadd)
                rw [hq_min (2 * r - i) (by omega) hlt_q hndvd_sub, mul_zero]
              · rw [hq_min i hi1 (by omega) hpi, mul_zero, zero_mul]
          · intro hp_not
            exact absurd (Finset.mem_Ico.mpr ⟨by omega, hp_lt_r⟩) hp_not
        have hfold := hfolded r (by omega) (by omega)
        rw [hstep_r, zero_pow two_ne_zero, mul_zero, add_zero, hsum_single] at hfold
        have hbd_2r := (hstep_prop (2 * r) (by omega) (by omega)).2
        have hbd_p := (hstep_prop p hp_spec.1 hp_spec.2.1).2
        have hbd_q := (hstep_prop q hq_spec.1 hq_spec.2.1).2
        have hpow_p : (-1 : ℤ) ^ p = -1 := by
          rw [hup]; exact (show Odd (2 * up + 1) from ⟨up, rfl⟩).neg_one_pow
        rw [hpow_p] at hfold
        rcases hbd_2r with h1 | h1 | h1 <;> rcases hbd_p with h2 | h2 | h2 <;>
          rcases hbd_q with h3 | h3 | h3 <;>
          simp [h1, h2, h3] at hfold hp_spec hq_spec
      -- Since p < q are both odd, p ≤ q - 2, so N ≤ p + q + 1 ≤ 2q - 1!
      rcases hp_odd with ⟨up, hup⟩
      rcases hq_odd with ⟨uq, huq⟩
      omega
  -- Step 4: Since N ≥ 15 and N ≤ 2q - 1, we have q ≥ 8!
  -- Wait: if q = 8, then N ≤ 15, so N = 15, which is ruled out by 3 ∣ 15 (`odd_barker_not_div_three`)!
  -- Wait: even simpler! If q = 8 and q ≤ N - 2 then q must be odd, impossible; if q = N - 1 then N = 9 < 15!
  -- Thus q ≥ 9 ALWAYS!
  have hq_ge9 : 9 ≤ q := by
    by_contra hlt9
    have hq8 : q = 8 := by omega
    have hq_le_N2 : q ≤ N - 2 := by omega
    -- q = 8 is even and ≤ N - 2, contradicting doubling!
    have hd := hdoub 4 (by omega) (by omega)
    rw [show 2 * 4 = q by omega] at hd
    have hndvd4 : ¬ p ∣ 4 := by
      rcases hp_odd with ⟨up, hup⟩
      intro hdvd4
      have hle4 := Nat.le_of_dvd (by norm_num) hdvd4
      have hp3 : p = 3 := by omega
      rw [hp3] at hdvd4
      omega
    exact (hd.mp hq_spec.2.2.2) (hq_min 4 (by omega) (by omega) hndvd4)
  -- Step 5: For EVERY odd k ∈ {3, 5, 7} with ¬ p ∣ k, complementation + doubling gives p ∣ (N - k)!
  have hdvd_N_sub : ∀ k : ℕ, k ∈ ({3, 5, 7} : Finset ℕ) → ¬ p ∣ k → p ∣ (N - k) := by
    intro k hk hndvd
    have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
    have hk_lt_q : k < q := by omega
    have hk_ge3 : 3 ≤ k := by omega
    have hstep_k : signStep b k = 0 := hq_min k (by omega) hk_lt_q hndvd
    have hstep_Nk : signStep b (N - k) ≠ 0 :=
      (hcomp k (by omega) (by omega)).mpr hstep_k
    -- N - k is even and 2 ≤ N - k ≤ N - 3 < N - 2!
    let r := (N - k) / 2
    have h2r_eq : 2 * r = N - k := by
      rcases hk_cases with rfl | rfl | rfl <;> omega
    have hr_pos : 1 ≤ r := by omega
    have hr_lt_q : r < q := by omega
    have hstep_r : signStep b r ≠ 0 := by
      have hd := hdoub r hr_pos (by omega)
      rw [h2r_eq] at hd
      exact hd.mp hstep_Nk
    have hp_dvd_r : p ∣ r := by
      by_contra hndvd_r
      exact hstep_r (hq_min r hr_pos hr_lt_q hndvd_r)
    rw [← h2r_eq]
    exact dvd_mul_of_dvd_right hp_dvd_r 2
  -- Step 6: Pick two elements from {3, 5, 7} not divisible by odd p ≥ 3 whose difference is 2 or 4!
  by_cases hp3 : p = 3
  · have h5 : p ∣ (N - 5) := hdvd_N_sub 5 (by decide) (by rw [hp3]; omega)
    have h7 : p ∣ (N - 7) := hdvd_N_sub 7 (by decide) (by rw [hp3]; omega)
    have hdiff : p ∣ ((N - 5) - (N - 7)) := Nat.dvd_sub h5 h7
    rw [show (N - 5) - (N - 7) = 2 by omega, hp3] at hdiff
    omega
  · by_cases hp5 : p = 5
    · have h3 : p ∣ (N - 3) := hdvd_N_sub 3 (by decide) (by rw [hp5]; omega)
      have h7 : p ∣ (N - 7) := hdvd_N_sub 7 (by decide) (by rw [hp5]; omega)
      have hdiff : p ∣ ((N - 3) - (N - 7)) := Nat.dvd_sub h3 h7
      rw [show (N - 3) - (N - 7) = 4 by omega, hp5] at hdiff
      omega
    · have hp_ge7 : 7 ≤ p := by rcases hp_odd with ⟨up, hup⟩; omega
      have h3 : p ∣ (N - 3) := hdvd_N_sub 3 (by decide) (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)
      have h5 : p ∣ (N - 5) := hdvd_N_sub 5 (by decide) (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)
      have hdiff : p ∣ ((N - 3) - (N - 5)) := Nat.dvd_sub h3 h5
      rw [show (N - 3) - (N - 5) = 2 by omega] at hdiff
      have := Nat.le_of_dvd (by norm_num) hdiff
      omega

/-- **Complete Odd Barker Classification Theorem (Turyn–Storer 1961 / Schmidt–Willms 2016)**:
For EVERY odd `n ≥ 1`, if a Barker sequence of length `n` exists, then
`n ∈ {1, 3, 5, 7, 11, 13}`. -/
theorem odd_barker_classification {n : ℕ} (hodd : Odd n) (hB : ∃ a : Fin n → ℤ, IsBarker a) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 := by
  by_cases hgt : 13 < n
  · exact absurd hB (odd_barker_le_thirteen hodd hgt)
  · by_cases h9 : n = 9
    · subst h9
      exact absurd hB (odd_barker_not_div_three le_rfl hodd ⟨3, rfl⟩)
    · rcases hodd with ⟨t, rfl⟩
      omega

/-! ## Section 4: Kernel-Certified Witnesses for All 8 Known Barker Lengths & Energy Flatness -/

private lemma sum_Ico_one_two_mul_succ (f : ℕ → ℤ) (t : ℕ) :
    ∑ k ∈ Finset.Ico 1 (2 * t + 1), f k =
      ∑ j ∈ Finset.range t, (f (2 * j + 1) + f (2 * j + 2)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hico : Finset.Ico 1 (2 * (t + 1) + 1) =
        Finset.Ico 1 (2 * t + 1) ∪ {2 * t + 1, 2 * t + 2} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Ico 1 (2 * t + 1)) ({2 * t + 1, 2 * t + 2} : Finset ℕ) := by
      rw [Finset.disjoint_right]
      intro x hx hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Ico] at hmem
      omega
    rw [hico, Finset.sum_union hdisj, Finset.sum_pair (by omega), Finset.sum_range_succ, ih]

/-- Exact aperiodic autocorrelation energy of any odd Barker sequence of length `n = 2t + 1`:
`∑_{k=1}^{n-1} C_k(a)² = t = ⌊n / 2⌋` (maximal Barker merit factor `n² / (2t)`). -/
theorem odd_barker_aperiodic_energy_exact {t : ℕ} {a : Fin (2 * t + 1) → ℤ} (hB : IsBarker a) :
    ∑ k ∈ Finset.Ico 1 (2 * t + 1), (aperiodicAC a k) ^ 2 = (t : ℤ) := by
  obtain ⟨hC_odd, hC_even, _, _, _⟩ := odd_barker_structural_theorem hB
  rw [sum_Ico_one_two_mul_succ (fun k => (aperiodicAC a k) ^ 2) t]
  have hterm : ∀ j ∈ Finset.range t,
      (aperiodicAC a (2 * j + 1)) ^ 2 + (aperiodicAC a (2 * j + 2)) ^ 2 = 1 := by
    intro j hj
    have hj_lt : j < t := Finset.mem_range.mp hj
    rw [hC_odd (2 * j + 1) (by omega) (by omega) ⟨j, by omega⟩,
      hC_even (2 * j + 2) (by omega) (by omega) ⟨j + 1, by omega⟩]
    have hsq : ((-1 : ℤ) ^ t) ^ 2 = 1 := by rw [sq, ← mul_pow]; simp
    simpa [zero_pow two_ne_zero, zero_add] using hsq
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Decidable kernel checker for `IsBarker` on an explicit vector `List ℤ`. -/
def checkBarkerList (L : List ℤ) : Bool :=
  L.all (fun x => x == 1 || x == -1) &&
  (List.range L.length).all fun k =>
    if k == 0 then true
    else
      let c := ((List.range (L.length - k)).map fun i =>
        L.getD i 0 * L.getD (i + k) 0).sum
      (-1 ≤ c) && (c ≤ 1)

private lemma list_getD_eq_seqVal (L : List ℤ) (i : ℕ) :
    L.getD i 0 = seqVal (fun j : Fin L.length => L[j.val]) i := by
  unfold seqVal
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < L.length
  · rw [dif_pos hi, List.getElem?_eq_getElem hi]; rfl
  · rw [dif_neg hi, List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl

private lemma list_range_map_sum (f : ℕ → ℤ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma isBarker_of_checkBarkerList (L : List ℤ) (h : checkBarkerList L = true) :
    IsBarker (fun j : Fin L.length => L[j.val]) := by
  unfold checkBarkerList at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hpm, hac⟩
  rw [List.all_eq_true] at hpm hac
  refine ⟨fun i => ?_, fun k hk1 hkn => ?_⟩
  · have hmem : L[i.val] ∈ L := List.getElem_mem i.isLt
    have h1 := hpm _ hmem
    simpa [Bool.or_eq_true, beq_iff_eq] using h1
  · have hk_mem : k ∈ List.range L.length := List.mem_range.mpr hkn
    have hck := hac k hk_mem
    have hk0 : (k == 0) = false := by simp [show k ≠ 0 by omega]
    rw [hk0, if_neg Bool.false_ne_true] at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    have hsum_eq :
        ((List.range (L.length - k)).map fun i => L.getD i 0 * L.getD (i + k) 0).sum =
          aperiodicAC (fun j : Fin L.length => L[j.val]) k := by
      unfold aperiodicAC
      rw [list_range_map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [list_getD_eq_seqVal L i, list_getD_eq_seqVal L (i + k)]
    rw [← hsum_eq]
    exact hck

/-- **Certified Existence of All 8 Known Barker Sequences (`n ∈ {1, 2, 3, 4, 5, 7, 11, 13}`)**:
Verified purely by Lean 4's kernel (`decide`, zero `native_decide`). -/
theorem barker_known_lengths_exist :
    (∃ a : Fin 1 → ℤ, IsBarker a) ∧
    (∃ a : Fin 2 → ℤ, IsBarker a) ∧
    (∃ a : Fin 3 → ℤ, IsBarker a) ∧
    (∃ a : Fin 4 → ℤ, IsBarker a) ∧
    (∃ a : Fin 5 → ℤ, IsBarker a) ∧
    (∃ a : Fin 7 → ℤ, IsBarker a) ∧
    (∃ a : Fin 11 → ℤ, IsBarker a) ∧
    (∃ a : Fin 13 → ℤ, IsBarker a) := by
  refine ⟨⟨_, isBarker_of_checkBarkerList [1] (by decide)⟩,
    ⟨_, isBarker_of_checkBarkerList [1, -1] (by decide)⟩,
    ⟨_, isBarker_of_checkBarkerList [1, 1, -1] (by decide)⟩,
    ⟨_, isBarker_of_checkBarkerList [1, 1, 1, -1] (by decide)⟩,
    ⟨_, isBarker_of_checkBarkerList [1, 1, 1, -1, 1] (by decide)⟩,
    ⟨_, isBarker_of_checkBarkerList [1, 1, 1, -1, -1, 1, -1] (by decide)⟩,
    ⟨_, isBarker_of_checkBarkerList [1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1] (by decide)⟩,
    ⟨_, isBarker_of_checkBarkerList [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1] (by decide)⟩⟩

#print axioms periodicAC_zero
#print axioms aperiodicAC_zero
#print axioms periodic_eq_aperiodic_add
#print axioms sum_periodic_eq_sq
#print axioms aperiodic_parity
#print axioms periodic_mod_four
#print axioms rowSum_parity
#print axioms ryser_circulant_hadamard_four_sq
#print axioms even_barker_circulant_hadamard_and_four_sq
#print axioms odd_barker_structural_theorem
#print axioms barker_exists_normalized
#print axioms odd_barker_sign_change_laws
#print axioms odd_barker_not_div_three
#print axioms odd_barker_le_thirteen
#print axioms odd_barker_classification
#print axioms odd_barker_aperiodic_energy_exact
#print axioms barker_known_lengths_exist

end Wave12.BarkerAndCirculantHadamardObstructions
