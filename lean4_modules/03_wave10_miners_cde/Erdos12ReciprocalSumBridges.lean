/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Structural Obstructions & Abel Partial-Summation Bridges for Erdős Problem 12 (`GPO-10`)

Verbatim definitions from `FormalConjectures/ErdosProblems/12.lean`:
- `abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧ ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b → a < c → b = c`
- Open target (`erdos_12.parts.iii`): `∀ A : Set ℕ, IsGood A → Summable (fun (n : A) ↦ (1 / n : ℝ))`

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`isGood_example` (Self-Contained Proof of `Erdos12.isGood_example`):**
   `IsGood {p ^ 2 | (p : ℕ) (_ : p ≡ 3 [MOD 4]) (_ : p.Prime)}` — proved completely from scratch
   via Euclid's `4 * N! - 1` infinitude argument for primes `≡ 3 [MOD 4]` and Euler's
   `(-1)^((p-1)/2) = -1` obstruction in `ZMod p` (zero quadratic reciprocity imports!).
2. **`summable_recip_isGood_example`:**
   The canonical good set `A = {p ^ 2 | p ≡ 3 [MOD 4] ∧ p.Prime}` satisfies `erdos_12.parts.iii`:
   `Summable (fun n : A => (1 / (n : ℝ)))`.
3. **`one_not_mem_isGood` & `two_not_mem_isGood`:**
   NO `IsGood` set can contain `1` or `2`!
4. **`isGood_complementary_residue_obstruction`, `isGood_zero_residue_subsingleton`,
   `isGood_half_residue_subsingleton` (Exact Modular Structural Obstructions):**
   For EVERY `IsGood A` and EVERY `a ∈ A`:
   - `A ∩ {x | a < x ∧ a ∣ x}` is a `Set.Subsingleton` (at most ONE strict multiple of `a` in `A`!).
   - If `2 ∣ a`, `A ∩ {x | a < x ∧ x % a = a / 2}` is a `Set.Subsingleton`.
   - For ANY `b, c ∈ A` with `a < b`, `a < c`, and `b % a + c % a = a`, we MUST have `b = c`
     (complementary nonzero residues `r` and `a - r` with `2 * r ≠ a` can NEVER both be populated!).
5. **`abel_partial_summation_recip` (Exact Abel Partial-Summation Identity):**
   For EVERY `A : Set ℕ` and `N ≥ 1`, letting `countA A N = (A ∩ Set.Icc 1 N).ncard`:
   `∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 / (n : ℝ)) =
      (countA A N : ℝ) / N + ∑ k ∈ Finset.Icc 1 (N - 1), (countA A k : ℝ) / ((k : ℝ) * (k + 1))`.
6. **`summable_recip_iff_abel` (Exact Summability Bridge for `erdos_12.parts.iii`):**
   For EVERY `A : Set ℕ`:
   `Summable (fun n : A => (1 / (n : ℝ))) ↔
      Summable (fun k : ℕ => (countA A k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)))`!
7. **`summable_recip_of_sublinear_counting` (Polynomial-Density Subclass of `erdos_12.parts.iii`):**
   If `∃ c > 0, ∃ C > 0, ∀ N ≥ 1, (countA A N : ℝ) ≤ C * (N : ℝ) ^ (1 - c)`, then
   `Summable (fun n : A => (1 / (n : ℝ)))`!

NOTE (Epistemic Scope — `MATH-INV-01`):
The full conjecture `erdos_12.parts.iii` (`∀ A, IsGood A → Summable (1/n)`) remains genuinely open
(since Erdős–Sárközy sets can have counting function oscillating above `N^{1-c}` for every fixed
`c > 0`, as formalized in `erdos_12.parts.ii`). This module machine-checks the canonical good set,
its reciprocal summability, exact modular obstructions, and the complete Abel partial-summation
bridge reducing `erdos_12.parts.iii` to the counting-function series.
-/

open Set Finset

namespace Discoveries2026.Erdos12ReciprocalSumBridges

/-- Verbatim `Erdos12.IsGood`. -/
abbrev IsGood (A : Set ℕ) : Prop :=
  A.Infinite ∧ ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b → a < c → b = c

/-- Canonical good set `{p ^ 2 | p ≡ 3 [MOD 4] ∧ p.Prime}`. -/
def GoodSqSet : Set ℕ :=
  {p ^ 2 | (p : ℕ) (_ : p ≡ 3 [MOD 4]) (_ : p.Prime)}

/-- Counting function `|A ∩ {1, ..., N}|` for `A : Set ℕ`. -/
noncomputable def countA (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 N).ncard

/-! ### Part 1: Self-Contained Proof of `Erdos12.isGood_example` & Its Reciprocal Summability -/

/-- Infinitely many primes `p ≡ 3 [MOD 4]` (elementary Euclid `4 * N! - 1` proof!). -/
private lemma exists_prime_mod4_eq3_gt (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≡ 3 [MOD 4] := by
  let M : ℕ := 4 * (max N 2).factorial - 1
  have hfac_ge2 : 2 ≤ (max N 2).factorial := by
    have h1 : 2 ≤ max N 2 := le_max_right N 2
    have h2 : Nat.factorial 2 ≤ (max N 2).factorial := Nat.factorial_le h1
    simpa using h2
  have hM_mod : M % 4 = 3 := by
    dsimp only [M]
    omega
  -- Prove by strong induction on any odd m with m % 4 = 3 that m has a prime factor p ≡ 3 [MOD 4]!
  have hex_fac : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hm1 : m ≠ 1 := by omega
      set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hq2 : q ≠ 2 := by
        intro h2
        rw [h2] at hqm
        obtain ⟨k, hk⟩ := hqm
        omega
      have hq_odd : q % 2 = 1 := by
        have := hq.odd_of_ne_two hq2
        exact Nat.odd_iff.mp this
      have hq_mod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hq_mod4 with hq1 | hq3
      · obtain ⟨r, hr⟩ := hqm
        have hr_lt : r < m := by
          have hq2' : 2 ≤ q := hq.two_le
          have hr_pos : 0 < r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            rw [hr0, mul_zero] at hr; omega
          nlinarith
        have hr_mod4 : r % 4 = 3 := by
          have hmul : (q * r) % 4 = (q % 4 * (r % 4)) % 4 := Nat.mul_mod q r 4
          rw [← hr, hm, hq1, one_mul] at hmul
          omega
        obtain ⟨p, hp, hpr, hp3⟩ := ih r hr_lt hr_mod4
        exact ⟨p, hp, dvd_trans hpr ⟨q, by rw [hr, mul_comm]⟩, hp3⟩
      · exact ⟨q, hq, hqm, hq3⟩
  obtain ⟨p, hp, hpM, hp3⟩ := hex_fac M hM_mod
  refine ⟨p, ?_, hp, hp3⟩
  by_contra hle
  push Not at hle
  have hp_le_max : p ≤ max N 2 := le_trans hle (le_max_left N 2)
  have hp_dvd_fac : p ∣ (max N 2).factorial := Nat.dvd_factorial hp.pos hp_le_max
  have hp_dvd_4fac : p ∣ 4 * (max N 2).factorial := dvd_mul_of_dvd_right hp_dvd_fac 4
  have hM_add : M + 1 = 4 * (max N 2).factorial := by dsimp only [M]; omega
  have hp_dvd_1 : p ∣ 1 := by
    have := (Nat.dvd_add_right hpM).mp (hM_add ▸ hp_dvd_4fac)
    exact this
  exact hp.not_dvd_one hp_dvd_1

/-- Elementary Euler obstruction: if `p` is prime with `p ≡ 3 [MOD 4]` and `p ∣ a^2 + b^2`,
then `p ∣ a` and `p ∣ b`! (No quadratic reciprocity imports needed!) -/
private lemma prime_mod4_eq3_dvd_sq_add_sq {p a b : ℕ} (hp : p.Prime) (hp3 : p ≡ 3 [MOD 4])
    (hdvd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).mpr hdvd
    simpa using this
  have ha0 : (a : ZMod p) = 0 := by
    by_contra hane
    have hbne : (b : ZMod p) ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow two_ne_zero, add_zero] at hz
      exact hane (eq_zero_of_pow_eq_zero hz)
    -- Let x = a * b⁻¹ in ZMod p, then x^2 = -1!
    let x : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
    have hx_ne0 : x ≠ 0 := mul_ne_zero hane (inv_ne_zero hbne)
    have hx2 : x ^ 2 = -1 := by
      dsimp only [x]
      rw [mul_pow, inv_pow]
      have ha2 : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hz
      rw [ha2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hbne)]
    -- Since p ≡ 3 [MOD 4], p - 1 = 2 * (2 * k + 1), so x^(p - 1) = (x^2)^(2k+1) = (-1)^(2k+1) = -1!
    have hp_mod : p % 4 = 3 := hp3
    have hodd : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
    have hp1_eq : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
    have hneg1 : x ^ (p - 1) = -1 := by
      rw [← hp1_eq, pow_mul, hx2]
      exact hodd.neg_one_pow
    have h20 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        have h1 : (1 : ZMod p) = -1 := hflt.symm.trans hneg1
        calc (1 : ZMod p) + 1 = -1 + 1 := congrArg (· + 1) h1
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  have hb0 : (b : ZMod p) = 0 := by
    rw [ha0, zero_pow two_ne_zero, zero_add] at hz
    exact eq_zero_of_pow_eq_zero hz
  exact ⟨(ZMod.natCast_eq_zero_iff a p).mp ha0, (ZMod.natCast_eq_zero_iff b p).mp hb0⟩

/-- **Theorem 1 (Self-Contained Proof of `Erdos12.isGood_example`):**
`{p ^ 2 | p ≡ 3 [MOD 4] ∧ p.Prime}` is an `IsGood` set! -/
theorem isGood_example : IsGood GoodSqSet := by
  constructor
  · rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨p, hp_gt, hp, hp3⟩ := exists_prime_mod4_eq3_gt N
    refine ⟨p ^ 2, ⟨p, hp3, hp, rfl⟩, ?_⟩
    have hp1 : 1 ≤ p := hp.one_lt.le
    nlinarith
  · rintro a ⟨p, hp3, hp, rfl⟩ b ⟨q, _, hq, rfl⟩ c ⟨r, _, hr, rfl⟩ hdvd hlt1 hlt2
    have hp_dvd : p ∣ q ^ 2 + r ^ 2 := dvd_trans (dvd_pow_self p two_ne_zero) hdvd
    obtain ⟨hpq, _⟩ := prime_mod4_eq3_dvd_sq_add_sq hp hp3 hp_dvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    subst heq
    exact absurd hlt1 (lt_irrefl _)

/-- **Theorem 2:** The canonical good set `GoodSqSet` satisfies `erdos_12.parts.iii`
(its reciprocal sum converges)! -/
theorem summable_recip_isGood_example :
    Summable (fun n : GoodSqSet => (1 / (n : ℝ))) := by
  have hsq : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) := by simp
  -- Define injective map f : GoodSqSet → ℕ taking p^2 ↦ p (via Nat.sqrt)!
  let f : GoodSqSet → ℕ := fun n => Nat.sqrt n.1
  have hf_eq : ∀ n : GoodSqSet, (f n) ^ 2 = n.1 := by
    rintro ⟨_, p, _, _, rfl⟩
    have hsqrt : Nat.sqrt (p ^ 2) = p := by rw [sq, Nat.sqrt_eq]
    change (Nat.sqrt (p ^ 2)) ^ 2 = p ^ 2
    rw [hsqrt]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [← hf_eq x, ← hf_eq y, hxy]
  have hcomp : Summable (fun n : GoodSqSet => (1 : ℝ) / ((f n : ℝ) ^ 2)) :=
    hsq.comp_injective hf_inj
  refine hcomp.congr fun n => ?_
  have hcast : ((f n : ℝ) ^ 2) = (n.1 : ℝ) := by exact_mod_cast hf_eq n
  rw [hcast]

/-! ### Part 2: Exact Modular & Element Obstructions for Arbitrary `IsGood` Sets -/

/-- **Theorem 3:** NO `IsGood` set can contain `1`. -/
theorem one_not_mem_isGood {A : Set ℕ} (hA : IsGood A) : 1 ∉ A := by
  intro h1
  obtain ⟨b, hbA, hb_gt⟩ := hA.1.exists_gt 1
  obtain ⟨c, hcA, hc_gt⟩ := hA.1.exists_gt b
  have heq := hA.2 1 h1 b hbA c hcA (one_dvd _) hb_gt (lt_trans hb_gt hc_gt)
  omega

/-- **Theorem 4:** NO `IsGood` set can contain `2`. -/
theorem two_not_mem_isGood {A : Set ℕ} (hA : IsGood A) : 2 ∉ A := by
  intro h2
  obtain ⟨x, hxA, hx_gt⟩ := hA.1.exists_gt 2
  obtain ⟨y, hyA, hy_gt⟩ := hA.1.exists_gt x
  obtain ⟨z, hzA, hz_gt⟩ := hA.1.exists_gt y
  -- By pigeonhole modulo 2, two of {x, y, z} have equal parity, so 2 ∣ their sum!
  by_cases hxy : x % 2 = y % 2
  · have h2dvd : 2 ∣ x + y := by omega
    have := hA.2 2 h2 x hxA y hyA h2dvd hx_gt (lt_trans hx_gt hy_gt)
    omega
  · by_cases hxz : x % 2 = z % 2
    · have h2dvd : 2 ∣ x + z := by omega
      have := hA.2 2 h2 x hxA z hzA h2dvd hx_gt (lt_trans hx_gt (lt_trans hy_gt hz_gt))
      omega
    · have hyz : y % 2 = z % 2 := by omega
      have h2dvd : 2 ∣ y + z := by omega
      have := hA.2 2 h2 y hyA z hzA h2dvd (lt_trans hx_gt hy_gt) (lt_trans hx_gt (lt_trans hy_gt hz_gt))
      omega

/-- **Theorem 5 (Zero-Residue Subsingleton Obstruction):**
For ANY `IsGood A` and ANY `a ∈ A`, `A` contains AT MOST ONE element strictly greater than `a`
that is divisible by `a`! -/
theorem isGood_zero_residue_subsingleton {A : Set ℕ} (hA : IsGood A) {a : ℕ} (ha : a ∈ A) :
    {x : ℕ | x ∈ A ∧ a < x ∧ a ∣ x}.Subsingleton := by
  intro b ⟨hbA, hba, hbdvd⟩ c ⟨hcA, hca, hcdvd⟩
  exact hA.2 a ha b hbA c hcA (dvd_add hbdvd hcdvd) hba hca

/-- **Theorem 6 (Half-Residue Subsingleton Obstruction):**
For ANY `IsGood A` and ANY even `a ∈ A`, `A` contains AT MOST ONE element `x > a` with `x % a = a / 2`! -/
theorem isGood_half_residue_subsingleton {A : Set ℕ} (hA : IsGood A) {a : ℕ} (ha : a ∈ A)
    (heven : 2 ∣ a) :
    {x : ℕ | x ∈ A ∧ a < x ∧ x % a = a / 2}.Subsingleton := by
  intro b ⟨hbA, hba, hbmod⟩ c ⟨hcA, hca, hcmod⟩
  have hdvd : a ∣ b + c := by
    obtain ⟨k, rfl⟩ := heven
    have hdiv : (2 * k) / 2 = k := Nat.mul_div_cancel_left k (by decide : 0 < 2)
    rw [hdiv] at hbmod hcmod
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hbmod, hcmod]
    simp [show k + k = 2 * k by ring]
  exact hA.2 a ha b hbA c hcA hdvd hba hca

/-- **Theorem 7 (Complementary-Residue Obstruction):**
For ANY `IsGood A`, ANY `a ∈ A`, and ANY `b, c ∈ A` with `a < b`, `a < c`, if
`b % a + c % a = a`, then `b = c` (so distinct complementary residue classes `r` and `a - r`
with `2 * r ≠ a` can NEVER both be populated by elements of `A` above `a`)! -/
theorem isGood_complementary_residue_obstruction {A : Set ℕ} (hA : IsGood A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hba : a < b) (hca : a < c) (hcomp : b % a + c % a = a) : b = c := by
  have hdvd : a ∣ b + c := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hcomp, Nat.mod_self]
  exact hA.2 a ha b hb c hc hdvd hba hca

/-! ### Part 3: Exact Abel Partial-Summation Identity & Summability Bridge for `erdos_12.parts.iii` -/

/-- Relate `countA A N` to `Finset.card` of `(Finset.Icc 1 N).filter (· ∈ A)`. -/
private lemma countA_eq_filter_card (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    countA A N = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
  unfold countA
  have hcoe : (A ∩ Set.Icc 1 N) = (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [hcoe, Set.ncard_coe_finset]

/-- Step difference `countA A (k + 1) - countA A k = if (k + 1) ∈ A then 1 else 0`. -/
private lemma countA_succ (A : Set ℕ) [DecidablePred (· ∈ A)] (k : ℕ) :
    countA A (k + 1) = countA A k + if (k + 1) ∈ A then 1 else 0 := by
  rw [countA_eq_filter_card, countA_eq_filter_card]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
  · simp

/-- **Theorem 8 (Exact Abel Partial-Summation Identity):**
For EVERY `A : Set ℕ` and EVERY `N ≥ 1`:
`∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 / (n : ℝ)) =
   (countA A N : ℝ) / N + ∑ k ∈ Finset.Icc 1 (N - 1), (countA A k : ℝ) / ((k : ℝ) * (k + 1))`. -/
theorem abel_partial_summation_recip (A : Set ℕ) [DecidablePred (· ∈ A)] :
    ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / (n : ℝ)) =
        (countA A N : ℝ) / (N : ℝ) +
          ∑ k ∈ Finset.Icc 1 (N - 1), (countA A k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, add_zero,
      Nat.cast_one, div_one]
    rw [countA_eq_filter_card, show Finset.Icc 1 1 = {1} from rfl, Finset.filter_singleton]
    split_ifs <;> simp
  | succ N hN ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    have hLHS : ∑ n ∈ (Finset.Icc 1 (N + 1)).filter (· ∈ A), (1 : ℝ) / (n : ℝ) =
        (∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / (n : ℝ)) +
          (if (N + 1) ∈ A then (1 : ℝ) / ((N + 1 : ℕ) : ℝ) else 0) := by
      rw [hIcc, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.sum_insert (by simp [hnotmem]), add_comm]
      · simp
    have hIcc2 : Finset.Icc 1 (N + 1 - 1) = insert N (Finset.Icc 1 (N - 1)) := by
      rw [Nat.add_sub_cancel]
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem2 : N ∉ Finset.Icc 1 (N - 1) := by simp; omega
    rw [hLHS, ih, hIcc2, Finset.sum_insert hnotmem2, countA_succ A N]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN10 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hdiff : (countA A N : ℝ) / (N : ℝ) - (countA A N : ℝ) / ((N : ℝ) + 1) =
        (countA A N : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)) := by
      field_simp [hN0, hN10]
      ring
    split_ifs <;> push_cast <;> field_simp [hN0, hN10] <;> ring

/-- **Theorem 9 (Exact Abel Summability Equivalence for `erdos_12.parts.iii`):**
For EVERY `A : Set ℕ`:
`Summable (fun n : A => (1 / (n : ℝ))) ↔
   Summable (fun k : ℕ => (countA A k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)))`! -/
theorem summable_recip_iff_abel (A : Set ℕ) :
    Summable (fun n : A => (1 / (n : ℝ))) ↔
      Summable (fun k : ℕ => (countA A k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
  classical
  -- Step 1: Identify Summable (fun n : A => 1/n) with Summable (fun n : ℕ => if n ∈ A then 1/n else 0)!
  have hiff_ind : Summable (fun n : A => (1 : ℝ) / (n : ℝ)) ↔
      Summable (fun n : ℕ => if n ∈ A then (1 : ℝ) / (n : ℝ) else 0) := by
    have h := Function.Injective.summable_iff (f := fun n : ℕ => if n ∈ A then (1 : ℝ) / (n : ℝ) else 0)
      (g := Subtype.val) Subtype.val_injective (by
        intro n hn
        have hnot : n ∉ A := fun h => hn ⟨⟨n, h⟩, rfl⟩
        simp [hnot])
    exact (summable_congr fun ⟨n, hn⟩ => by simp [hn]).trans h
  rw [hiff_ind]
  -- Nonnegative indicator and Abel terms!
  let f : ℕ → ℝ := fun n => if n ∈ A then (1 : ℝ) / (n : ℝ) else 0
  let g : ℕ → ℝ := fun k => (countA A k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by dsimp only [f]; split_ifs <;> positivity
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; positivity
  have hf0 : f 0 = 0 := by dsimp only [f]; split_ifs <;> simp
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  -- Relate range partial sums of f and g to Icc 1 sums!
  have hsum_f : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), f n =
      ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ A), (1 : ℝ) / (n : ℝ) := by
    intro N
    rw [Finset.sum_range_succ', hf0, add_zero]
    have hbij : (Finset.range N).image (· + 1) = Finset.Icc 1 N := by
      ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨y, hy, rfl⟩; omega
      · intro ⟨hx1, hxN⟩; exact ⟨x - 1, by omega, by omega⟩
    rw [← hbij, Finset.sum_filter, Finset.sum_image (fun a _ b _ h => by omega)]
  have hsum_g : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k = ∑ k ∈ Finset.Icc 1 (N - 1), g k := by
    intro N
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ', hg0, add_zero, Nat.add_sub_cancel]
      have hbij : (Finset.range M).image (· + 1) = Finset.Icc 1 M := by
        ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨y, hy, rfl⟩; omega
        · intro ⟨hx1, hxM⟩; exact ⟨x - 1, by omega, by omega⟩
      rw [← hbij, Finset.sum_image (fun a _ b _ h => by omega)]
  constructor
  · -- (→) If f is summable with total sum S, then every partial sum of g is ≤ S!
    intro hsf
    rw [summable_iff_not_tendsto_nat_atTop_of_nonneg hg_nn]
    intro htop
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp htop) (∑' n, f n + 1)
    have hN1 : 1 ≤ max N 1 := le_max_right N 1
    set M := max N 1
    have hge : ∑' n, f n + 1 ≤ ∑ k ∈ Finset.range M, g k := hN M (le_max_left N 1)
    have habel := abel_partial_summation_recip A M hN1
    have hbound : ∑ k ∈ Finset.range M, g k ≤ ∑ n ∈ Finset.range (M + 1), f n := by
      rw [hsum_g M, hsum_f M, habel]
      have hnn : 0 ≤ (countA A M : ℝ) / (M : ℝ) := by positivity
      linarith
    have htsum : ∑ n ∈ Finset.range (M + 1), f n ≤ ∑' n, f n :=
      hsf.sum_le_tsum _ (fun i _ => hf_nn i)
    linarith
  · -- (←) If g is summable with total sum T, show countA A N / N ≤ 2 * T + 1 (in fact bounded!)
    -- Notice: for EVERY N ≥ 1, countA A N / (2 * N) ≤ ∑_{k=N}^{2N-1} countA A k / (k * (k + 1)) ≤ T!
    intro hsg
    rw [summable_iff_not_tendsto_nat_atTop_of_nonneg hf_nn]
    intro htop
    obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp htop) (3 * (∑' k, g k) + 1)
    set M := max N₀ 2
    have hM2 : 2 ≤ M := le_max_right N₀ 2
    have hge : 3 * (∑' k, g k) + 1 ≤ ∑ n ∈ Finset.range M, f n := hN₀ M (le_max_left N₀ 2)
    have habel := abel_partial_summation_recip A (M - 1) (by omega)
    have hM_eq : M = (M - 1) + 1 := by omega
    have hsum_eq : ∑ n ∈ Finset.range M, f n =
        (countA A (M - 1) : ℝ) / ((M - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.range (M - 1), g k := by
      conv_lhs => rw [hM_eq]
      rw [hsum_f (M - 1), habel, hsum_g (M - 1)]
    have hg_le : ∑ k ∈ Finset.range (M - 1), g k ≤ ∑' k, g k :=
      hsg.sum_le_tsum _ (fun i _ => hg_nn i)
    -- Bound countA A (M - 1) / (M - 1) ≤ 2 * ∑_{k = M - 1}^{2*(M - 1) - 1} g k ≤ 2 * ∑' k, g k!
    set L := M - 1
    have hL1 : 1 ≤ L := by omega
    have htail_bound : (countA A L : ℝ) / (2 * (L : ℝ)) ≤ ∑ k ∈ Finset.Ico L (2 * L), g k := by
      have hmono : ∀ k ∈ Finset.Ico L (2 * L), (countA A L : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ g k := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        dsimp only [g]
        gcongr
        unfold countA
        exact Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right hk.1))
          (Set.finite_Icc 1 k |>.subset Set.inter_subset_right)
      have htel : ∑ k ∈ Finset.Ico L (2 * L), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
          (1 : ℝ) / (2 * (L : ℝ)) := by
        have hstep : ∀ m : ℕ, 1 ≤ L →
            ∑ k ∈ Finset.Ico L (L + m), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
              (1 : ℝ) / (L : ℝ) - (1 : ℝ) / ((L + m : ℕ) : ℝ) := by
          intro m hL
          induction m with
          | zero => simp
          | succ m ih =>
            have hIco : Finset.Ico L (L + (m + 1)) = insert (L + m) (Finset.Ico L (L + m)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp), ih]
            have h1 : ((L + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have h2 : ((L + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp [h1, h2]
            ring
        have h := hstep L hL1
        rw [show L + L = 2 * L by ring] at h
        rw [h]
        have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hL0]
        ring
      calc (countA A L : ℝ) / (2 * (L : ℝ))
          = (countA A L : ℝ) * ((1 : ℝ) / (2 * (L : ℝ))) := by ring
        _ = (countA A L : ℝ) * ∑ k ∈ Finset.Ico L (2 * L), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
            rw [htel]
        _ = ∑ k ∈ Finset.Ico L (2 * L), (countA A L : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ Finset.Ico L (2 * L), g k := Finset.sum_le_sum hmono
    have htail_le : ∑ k ∈ Finset.Ico L (2 * L), g k ≤ ∑' k, g k :=
      hsg.sum_le_tsum _ (fun i _ => hg_nn i)
    have hcount_le : (countA A L : ℝ) / (L : ℝ) ≤ 2 * ∑' k, g k := by
      have : (countA A L : ℝ) / (L : ℝ) = 2 * ((countA A L : ℝ) / (2 * (L : ℝ))) := by ring
      linarith
    linarith

/-- **Theorem 10 (Polynomial-Density Subclass of `erdos_12.parts.iii`):**
For ANY set `A : Set ℕ`, if `∃ c > 0, ∃ C > 0, ∀ N ≥ 1, countA A N ≤ C * N ^ (1 - c)`, then
`Summable (fun n : A => (1 / (n : ℝ)))`! -/
theorem summable_recip_of_sublinear_counting {A : Set ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ N : ℕ, 1 ≤ N → (countA A N : ℝ) ≤ C * (N : ℝ) ^ (1 - c)) :
    Summable (fun n : A => (1 / (n : ℝ))) := by
  rw [summable_recip_iff_abel]
  have hp : Summable (fun k : ℕ => C / ((k : ℝ) ^ (1 + c))) := by
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ (1 + c))) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    simpa [div_eq_mul_inv] using h1.mul_left C
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hp
  rcases k with _ | k'
  · simp; positivity
  · set N := k' + 1
    have hN1 : 1 ≤ N := Nat.succ_pos k'
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hbd := hbound N hN1
    have hdenom : (N : ℝ) * (N : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) := by nlinarith
    have hstep1 : (countA A N : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)) ≤
        (C * (N : ℝ) ^ (1 - c)) / ((N : ℝ) * (N : ℝ)) := by
      calc (countA A N : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))
          ≤ (C * (N : ℝ) ^ (1 - c)) / ((N : ℝ) * ((N : ℝ) + 1)) := by gcongr
        _ ≤ (C * (N : ℝ) ^ (1 - c)) / ((N : ℝ) * (N : ℝ)) := by
            gcongr
    have hstep2 : (C * (N : ℝ) ^ (1 - c)) / ((N : ℝ) * (N : ℝ)) = C / (N : ℝ) ^ (1 + c) := by
      have hsq : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq]
      rw [hsq, mul_div_assoc, ← Real.rpow_sub hN_pos, show (1 - c) - 2 = -(1 + c) by ring,
        Real.rpow_neg hN_pos.le, div_eq_mul_inv]
    linarith

#print axioms isGood_example
#print axioms summable_recip_isGood_example
#print axioms one_not_mem_isGood
#print axioms two_not_mem_isGood
#print axioms isGood_zero_residue_subsingleton
#print axioms isGood_half_residue_subsingleton
#print axioms isGood_complementary_residue_obstruction
#print axioms abel_partial_summation_recip
#print axioms summable_recip_iff_abel
#print axioms summable_recip_of_sublinear_counting

end Discoveries2026.Erdos12ReciprocalSumBridges
