/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Certified Implication Hierarchy Across Prime-Gap Conjectures (`GPO-13`)

Bridges FOUR distinct Formal Conjectures files verbatim:
- `FormalConjectures/OEIS/53000.lean`: `oeisA53000 n ≤ 1 + n.totient` (`n > 0`)
- `FormalConjectures/Wikipedia/LegendreConjecture.lean`:
  `legendre_conjecture`, `legendre_conjecture.large_n`, and `bounded_gap_legendre`
- `FormalConjectures/Wikipedia/Andrica.lean`:
  `andrica_conjecture` and `andrica_conjecture.large_n`
- `FormalConjectures/Wikipedia/CramerConjecture.lean`:
  `cramer_conjecture` and `cramer_conjecture.variants.strict_bound`

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`andrica_iff_primeGap_lt`:**
   Exact algebraic equivalence `√p_{n+1} - √p_n < 1 ↔ (primeGap n : ℝ) < 2 * √p_n + 1`.
2. **`oeisA53000_implies_legendre`:**
   Ordowski's OEIS A053000 conjecture (`a(n) ≤ 1 + φ(n)`) implies Legendre's conjecture (`∀ n ≥ 1`).
3. **`andrica_implies_legendre`:**
   Andrica's conjecture (`∀ n, √p_{n+1} - √p_n < 1`) implies Legendre's conjecture (`∀ n ≥ 1`).
4. **`andrica_large_n_implies_legendre_large_n`:**
   Asymptotic Andrica (`∀ᶠ n, √p_{n+1} - √p_n < 1`) implies asymptotic Legendre (`∀ᶠ n`).
5. **`bounded_gap_implies_andrica_large_n` & `bounded_gap_legendre`:**
   Self-contained proof of `LegendreConjecture.bounded_gap_legendre` (if `∃ c > 0` with
   `p_{n+1} - p_n < p_n^{1/2 - c}` eventually, then BOTH asymptotic Andrica AND asymptotic
   Legendre hold!).
6. **`cramer_implies_bounded_gap`:**
   Cramér's conjecture (`g_n = O((log p_n)^2)`) implies the `c = 1/4` sub-square-root bound
   `∀ᶠ n, (primeGap n : ℝ) < (p_n : ℝ) ^ (1 / 2 - 1 / 4)`.
7. **`cramer_implies_andrica_large_n` & `cramer_implies_legendre_large_n`:**
   Cramér's conjecture implies asymptotic Andrica AND asymptotic Legendre.
8. **`cramer_strict_implies_cramer` & `cramer_strict_implies_legendre_large_n`:**
   The strong numerical Cramér inequality (`g_n / (log p_n)^2 < 1` for `n ≥ 4`) implies
   Cramér's `O((log p_n)^2)` conjecture, asymptotic Andrica, and asymptotic Legendre.

NOTE (Epistemic Scope — `MATH-INV-01`):
All four base conjectures (`OeisA53000`, `Legendre`, `Andrica`, `Cramér`) remain genuinely open;
this module certifies the exact machine-checked implication network connecting them AND provides a
complete self-contained proof of `LegendreConjecture.bounded_gap_legendre`.
-/

open Filter Asymptotics

namespace Discoveries2026.PrimeGapConjectureHierarchy

/-- Verbatim `primeGap n = p_{n+1} - p_n`. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- Verbatim `OeisA53000.a n = (smallest prime > n^2) - n^2`. -/
noncomputable def oeisA53000 (n : ℕ) : ℕ :=
  sInf {p | Nat.Prime p ∧ n ^ 2 < p} - n ^ 2

/-- Verbatim `CramerConjecture.cramerRatio`. -/
noncomputable def cramerRatio (n : ℕ) : ℝ :=
  (primeGap n : ℝ) / (Real.log (Nat.nth Nat.Prime n)) ^ 2

/-- Verbatim `OeisA53000.conjecture`. -/
def OeisA53000Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → oeisA53000 n ≤ 1 + n.totient

/-- Verbatim `LegendreConjecture.legendre_conjecture`. -/
def LegendreConjectureProp : Prop :=
  ∀ n ≥ 1, ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

/-- Verbatim `LegendreConjecture.legendre_conjecture.large_n`. -/
def LegendreLargeNProp : Prop :=
  ∀ᶠ n in atTop, ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

/-- Verbatim `Andrica.andrica_conjecture`. -/
def AndricaConjectureProp : Prop :=
  ∀ n : ℕ, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1

/-- Verbatim `Andrica.andrica_conjecture.large_n`. -/
def AndricaLargeNProp : Prop :=
  ∀ᶠ n in atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1

/-- Verbatim `CramerConjecture.cramer_conjecture`. -/
def CramerConjectureProp : Prop :=
  (fun n : ℕ => (primeGap n : ℝ)) =O[atTop]
    (fun n : ℕ => (Real.log (Nat.nth Nat.Prime n)) ^ 2)

/-- Verbatim `CramerConjecture.cramer_conjecture.variants.strict_bound`. -/
def CramerStrictBoundProp : Prop :=
  ∀ n : ℕ, 4 ≤ n → cramerRatio n < 1

/-! ### Part 1: Fundamental Prime Sequence Helpers -/

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_prime (n : ℕ) : (Nat.nth Nat.Prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

private lemma nth_prime_ge_add_two (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n := by
  induction n with
  | zero =>
    have := (nth_prime_prime 0).two_le
    omega
  | succ n ih =>
    have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      nth_prime_strictMono (Nat.lt_succ_self n)
    omega

private lemma nth_prime_tendsto_atTop : Tendsto (Nat.nth Nat.Prime) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun n hn => le_trans hn (le_trans (Nat.le_add_right n 2) (nth_prime_ge_add_two n))⟩

private lemma nth_prime_zero_eq_two : Nat.nth Nat.Prime 0 = 2 := by
  have h0 : 2 ≤ Nat.nth Nat.Prime 0 := (nth_prime_prime 0).two_le
  have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
    have hmem : Nat.nth Nat.Prime (Nat.count Nat.Prime 2) = 2 :=
      Nat.nth_count Nat.prime_two
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    rw [hc] at hmem
    exact hmem.le
  omega

/-- Exact algebraic equivalence of Andrica's inequality and `primeGap n < 2 * √p_n + 1`. -/
theorem andrica_iff_primeGap_lt (n : ℕ) :
    Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 ↔
      (primeGap n : ℝ) < 2 * Real.sqrt (n.nth Nat.Prime) + 1 := by
  have hle : n.nth Nat.Prime ≤ (n + 1).nth Nat.Prime :=
    (nth_prime_strictMono (Nat.lt_succ_self n)).le
  have hgap : (primeGap n : ℝ) = ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := by
    unfold primeGap
    rw [Nat.cast_sub hle]
  have hnn1 : (0 : ℝ) ≤ ((n + 1).nth Nat.Prime : ℝ) := Nat.cast_nonneg _
  have hnn0 : (0 : ℝ) ≤ (n.nth Nat.Prime : ℝ) := Nat.cast_nonneg _
  have hsq1 : Real.sqrt ((n + 1).nth Nat.Prime) ^ 2 = ((n + 1).nth Nat.Prime : ℝ) :=
    Real.sq_sqrt hnn1
  have hsq0 : Real.sqrt (n.nth Nat.Prime) ^ 2 = (n.nth Nat.Prime : ℝ) :=
    Real.sq_sqrt hnn0
  have hsqrt_nn : 0 ≤ Real.sqrt (n.nth Nat.Prime) := Real.sqrt_nonneg _
  rw [hgap]
  constructor
  · intro h
    have hlt : Real.sqrt ((n + 1).nth Nat.Prime) < Real.sqrt (n.nth Nat.Prime) + 1 := by linarith
    have hsq : Real.sqrt ((n + 1).nth Nat.Prime) ^ 2 < (Real.sqrt (n.nth Nat.Prime) + 1) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rw [hsq1] at hsq
    nlinarith [hsq0]
  · intro h
    have hsq : Real.sqrt ((n + 1).nth Nat.Prime) ^ 2 < (Real.sqrt (n.nth Nat.Prime) + 1) ^ 2 := by
      rw [hsq1]
      nlinarith [hsq0]
    have hlt : Real.sqrt ((n + 1).nth Nat.Prime) < Real.sqrt (n.nth Nat.Prime) + 1 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by linarith : 0 ≤ Real.sqrt (n.nth Nat.Prime) + 1) hge 2
      linarith
    linarith

/-! ### Part 2: `OeisA53000 → Legendre` and `Andrica → Legendre` -/

/-- **Theorem 1:** Ordowski's OEIS A053000 conjecture implies Legendre's conjecture! -/
theorem oeisA53000_implies_legendre (hO : OeisA53000Conjecture) :
    LegendreConjectureProp := by
  intro n hn
  let S : Set ℕ := {p | Nat.Prime p ∧ n ^ 2 < p}
  have hne : S.Nonempty := by
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n ^ 2 + 1)
    exact ⟨p, hp, by omega⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hbd : oeisA53000 n ≤ 1 + n.totient := hO n (by omega)
  have htot : n.totient ≤ n := Nat.totient_le n
  change sInf S - n ^ 2 ≤ 1 + n.totient at hbd
  refine ⟨sInf S, ⟨hmem.2, ?_⟩, hmem.1⟩
  have hle : sInf S ≤ n ^ 2 + (1 + n.totient) := by omega
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

/-- Key lifting lemma: if `√p_{k+1} - √p_k < 1` for all `k ≥ K₀`, then EVERY `n ≥ max 2 (p_{K₀} + 1)`
has a prime strictly between `n ^ 2` and `(n + 1) ^ 2`! -/
private lemma exists_prime_between_sq_of_andrica_from {K₀ : ℕ}
    (hA : ∀ k ≥ K₀, Real.sqrt ((k + 1).nth Nat.Prime) - Real.sqrt (k.nth Nat.Prime) < 1)
    {n : ℕ} (_hn2 : 2 ≤ n) (hnK : Nat.nth Nat.Prime K₀ ≤ n ^ 2) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  -- Consider the nonempty finite set of indices k ≤ n^2 with p_k ≤ n^2!
  let F : Finset ℕ := (Finset.range (n ^ 2 + 1)).filter (fun k => Nat.nth Nat.Prime k ≤ n ^ 2)
  have hK0_mem : K₀ ∈ F := by
    rw [Finset.mem_filter, Finset.mem_range]
    have hK0_le : K₀ + 2 ≤ Nat.nth Nat.Prime K₀ := nth_prime_ge_add_two K₀
    exact ⟨by omega, hnK⟩
  have hFne : F.Nonempty := ⟨K₀, hK0_mem⟩
  set k := F.max' hFne
  have hk_mem : k ∈ F := Finset.max'_mem F hFne
  have hk_ge : K₀ ≤ k := Finset.le_max' F K₀ hK0_mem
  have hpk_le : Nat.nth Nat.Prime k ≤ n ^ 2 := (Finset.mem_filter.mp hk_mem).2
  have hpk1_gt : n ^ 2 < Nat.nth Nat.Prime (k + 1) := by
    by_contra hle
    push Not at hle
    have hk1_mem : k + 1 ∈ F := by
      rw [Finset.mem_filter, Finset.mem_range]
      have := nth_prime_ge_add_two (k + 1)
      exact ⟨by omega, hle⟩
    have := Finset.le_max' F (k + 1) hk1_mem
    omega
  -- By Andrica at index k ≥ K₀: √p_{k+1} < √p_k + 1 ≤ n + 1 ⇒ p_{k+1} < (n + 1)^2!
  have hand : Real.sqrt ((k + 1).nth Nat.Prime) - Real.sqrt (k.nth Nat.Prime) < 1 := hA k hk_ge
  have hsqrt_le : Real.sqrt (k.nth Nat.Prime) ≤ (n : ℝ) := by
    have h1 : (k.nth Nat.Prime : ℝ) ≤ ((n : ℝ) ^ 2) := by exact_mod_cast hpk_le
    calc Real.sqrt (k.nth Nat.Prime) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  have hsqrt_lt : Real.sqrt ((k + 1).nth Nat.Prime) < (n : ℝ) + 1 := by linarith
  have hpk1_ltR : ((k + 1).nth Nat.Prime : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    push_cast
    exact hsq
  have hpk1_lt : (k + 1).nth Nat.Prime < (n + 1) ^ 2 := by exact_mod_cast hpk1_ltR
  exact ⟨(k + 1).nth Nat.Prime, ⟨hpk1_gt, hpk1_lt⟩, nth_prime_prime (k + 1)⟩

/-- **Theorem 2:** Andrica's conjecture implies Legendre's conjecture (for ALL `n ≥ 1`)! -/
theorem andrica_implies_legendre (hA : AndricaConjectureProp) :
    LegendreConjectureProp := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨2, ⟨by decide, by decide⟩, Nat.prime_two⟩
  · have hn2 : 2 ≤ n := by omega
    have h0 : Nat.nth Nat.Prime 0 ≤ n ^ 2 := by
      rw [nth_prime_zero_eq_two]
      nlinarith
    exact exists_prime_between_sq_of_andrica_from (fun k _ => hA k) hn2 h0

/-- **Theorem 3:** Asymptotic Andrica implies asymptotic Legendre! -/
theorem andrica_large_n_implies_legendre_large_n (hA : AndricaLargeNProp) :
    LegendreLargeNProp := by
  rw [AndricaLargeNProp, eventually_atTop] at hA
  obtain ⟨K₀, hK₀⟩ := hA
  rw [LegendreLargeNProp, eventually_atTop]
  refine ⟨max 2 (Nat.nth Nat.Prime K₀), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hge : Nat.nth Nat.Prime K₀ ≤ n := le_trans (le_max_right _ _) hn
  have hnK : Nat.nth Nat.Prime K₀ ≤ n ^ 2 := le_trans hge (Nat.le_self_pow two_ne_zero n)
  exact exists_prime_between_sq_of_andrica_from hK₀ hn2 hnK

/-! ### Part 3: Self-Contained Proof of `LegendreConjecture.bounded_gap_legendre` & Cramér Hierarchy -/

/-- **Theorem 4:** Any sub-square-root prime-gap bound `p_{n+1} - p_n < p_n^{1/2 - c}` (`c > 0`)
implies asymptotic Andrica! -/
theorem bounded_gap_implies_andrica_large_n
    (H : ∃ c > 0, ∀ᶠ n in atTop, ((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℝ) <
      (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)) :
    AndricaLargeNProp := by
  obtain ⟨c, hc, hev⟩ := H
  refine hev.mono fun n hn => ?_
  rw [andrica_iff_primeGap_lt]
  have hle : n.nth Nat.Prime ≤ (n + 1).nth Nat.Prime :=
    (nth_prime_strictMono (Nat.lt_succ_self n)).le
  have hgap : (primeGap n : ℝ) = ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := by
    unfold primeGap; rw [Nat.cast_sub hle]
  have hp1 : (1 : ℝ) ≤ (n.nth Nat.Prime : ℝ) := by
    exact_mod_cast (nth_prime_prime n).one_lt.le
  have hrpow : (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c) ≤ (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  rw [← Real.sqrt_eq_rpow] at hrpow
  have hsqrt_nn : 0 ≤ Real.sqrt (n.nth Nat.Prime) := Real.sqrt_nonneg _
  linarith

/-- **Theorem 5 (Verbatim `LegendreConjecture.bounded_gap_legendre`):**
If `∃ c > 0` such that `(n + 1).nth Nat.Prime - n.nth Nat.Prime < (n.nth Nat.Prime) ^ (1/2 - c)`
for all large `n`, then Legendre's conjecture holds for all sufficiently large `n`! -/
theorem bounded_gap_legendre
    (H : ∃ c > 0, ∀ᶠ n in atTop, ((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℝ) <
      (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)) :
    LegendreLargeNProp :=
  andrica_large_n_implies_legendre_large_n (bounded_gap_implies_andrica_large_n H)

/-- Elementary logarithmic bound: for ANY `x ≥ 1`, `Real.log x < 16 * x ^ (1 / 16 : ℝ)`. -/
private lemma log_lt_sixteen_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x < 16 * x ^ (1 / (16 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hy_pos : 0 < x ^ (1 / (16 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hlog_pow : Real.log x = 16 * Real.log (x ^ (1 / (16 : ℝ))) := by
    rw [Real.log_rpow hx0]; ring
  have hlog_lt : Real.log (x ^ (1 / (16 : ℝ))) < x ^ (1 / (16 : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hy_pos
    linarith
  linarith

/-- **Theorem 6:** Cramér's conjecture (`g_n = O((log p_n)^2)`) implies the sub-square-root
prime-gap bound with `c = 1/4` (`p_{n+1} - p_n < p_n^{1/4}` eventually)! -/
theorem cramer_implies_bounded_gap (hC : CramerConjectureProp) :
    ∃ c > 0, ∀ᶠ n in atTop, ((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℝ) <
      (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  rw [CramerConjectureProp, Asymptotics.isBigO_iff] at hC
  obtain ⟨C, hCev⟩ := hC
  -- Choose M large enough that p_n ≥ M ⇒ 256 * (|C| + 1) < p_n^(1/8)!
  let K : ℝ := max C 0 + 1
  have hK_pos : 0 < K := by positivity
  -- Choose N₀ via tendsto so that p_n ≥ (256 * K + 1)^8 for all n ≥ N₀!
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp nth_prime_tendsto_atTop) (Nat.ceil ((256 * K + 1) ^ 8) + 1)
  rw [eventually_atTop] at hCev ⊢
  obtain ⟨N₂, hN₂⟩ := hCev
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hbound := hN₂ n hn2
  have hle : n.nth Nat.Prime ≤ (n + 1).nth Nat.Prime :=
    (nth_prime_strictMono (Nat.lt_succ_self n)).le
  have hgap : (primeGap n : ℝ) = ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := by
    unfold primeGap; rw [Nat.cast_sub hle]
  have hgap_nn : 0 ≤ (primeGap n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg (sq_nonneg _)] at hbound
  set x : ℝ := (n.nth Nat.Prime : ℝ)
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast (nth_prime_prime n).one_lt.le
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x < 16 * x ^ (1 / (16 : ℝ)) := log_lt_sixteen_rpow hx1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_sq : (Real.log x) ^ 2 < 256 * x ^ (1 / (8 : ℝ)) := by
    have h1 := pow_lt_pow_left₀ hlog hlog_nn two_ne_zero
    have h2 : (16 * x ^ (1 / (16 : ℝ))) ^ 2 = 256 * x ^ (1 / (8 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / (16 : ℝ))) 2, ← Real.rpow_mul hx0.le]
      norm_num
    linarith
  have hC_le_K : C ≤ K := by dsimp only [K]; linarith [le_max_left C 0]
  have hgap_le : (primeGap n : ℝ) < 256 * K * x ^ (1 / (8 : ℝ)) := by
    have h1 : C * (Real.log x) ^ 2 ≤ K * (Real.log x) ^ 2 :=
      mul_le_mul_of_nonneg_right hC_le_K (sq_nonneg _)
    have h2 : K * (Real.log x) ^ 2 < K * (256 * x ^ (1 / (8 : ℝ))) :=
      mul_lt_mul_of_pos_left hlog_sq hK_pos
    linarith
  -- Show 256 * K < x ^ (1/8) from x ≥ (256 * K + 1)^8!
  have hx_big : (256 * K + 1) ^ 8 ≤ x := by
    have hNat := hN₁ n hn1
    have hR : ((Nat.ceil ((256 * K + 1) ^ 8) + 1 : ℕ) : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hNat
    have hceil : (256 * K + 1) ^ 8 ≤ (Nat.ceil ((256 * K + 1) ^ 8) : ℝ) := Nat.le_ceil _
    push_cast at hR
    linarith
  have h256K_lt : 256 * K < x ^ (1 / (8 : ℝ)) := by
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (256 * K + 1) ^ 8) hx_big (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (256 * K + 1) 8, ← Real.rpow_mul (by positivity : 0 ≤ 256 * K + 1)] at hpow
    norm_num at hpow
    linarith
  have hprod : 256 * K * x ^ (1 / (8 : ℝ)) < x ^ (1 / (8 : ℝ)) * x ^ (1 / (8 : ℝ)) :=
    mul_lt_mul_of_pos_right h256K_lt (Real.rpow_pos_of_pos hx0 _)
  have hrpow_add : x ^ (1 / (8 : ℝ)) * x ^ (1 / (8 : ℝ)) = x ^ (1 / (2 : ℝ) - 1 / (4 : ℝ)) := by
    rw [← Real.rpow_add hx0]
    norm_num
  rw [← hgap]
  linarith

/-- **Theorem 7:** Cramér's conjecture implies asymptotic Andrica! -/
theorem cramer_implies_andrica_large_n (hC : CramerConjectureProp) :
    AndricaLargeNProp :=
  bounded_gap_implies_andrica_large_n (cramer_implies_bounded_gap hC)

/-- **Theorem 8:** Cramér's conjecture implies asymptotic Legendre! -/
theorem cramer_implies_legendre_large_n (hC : CramerConjectureProp) :
    LegendreLargeNProp :=
  andrica_large_n_implies_legendre_large_n (cramer_implies_andrica_large_n hC)

/-- **Theorem 9:** Strong numerical Cramér bound (`g_n < (log p_n)^2` for `n ≥ 4`) implies
Cramér's conjecture `O((log p_n)^2)`, asymptotic Andrica, and asymptotic Legendre! -/
theorem cramer_strict_implies_cramer (hS : CramerStrictBoundProp) :
    CramerConjectureProp := by
  rw [CramerConjectureProp, Asymptotics.isBigO_iff]
  refine ⟨1, eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
  have hlt := hS n hn
  unfold cramerRatio at hlt
  have hp2 : (2 : ℝ) ≤ (n.nth Nat.Prime : ℝ) := by exact_mod_cast (nth_prime_prime n).two_le
  have hlog_pos : 0 < Real.log (n.nth Nat.Prime : ℝ) := Real.log_pos (by linarith)
  have hsq_pos : 0 < (Real.log (n.nth Nat.Prime : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hgap_lt : (primeGap n : ℝ) < (Real.log (n.nth Nat.Prime : ℝ)) ^ 2 :=
    (div_lt_one hsq_pos).mp hlt
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
  exact hgap_lt.le

theorem cramer_strict_implies_legendre_large_n (hS : CramerStrictBoundProp) :
    LegendreLargeNProp :=
  cramer_implies_legendre_large_n (cramer_strict_implies_cramer hS)

#print axioms andrica_iff_primeGap_lt
#print axioms oeisA53000_implies_legendre
#print axioms andrica_implies_legendre
#print axioms andrica_large_n_implies_legendre_large_n
#print axioms bounded_gap_implies_andrica_large_n
#print axioms bounded_gap_legendre
#print axioms cramer_implies_bounded_gap
#print axioms cramer_implies_andrica_large_n
#print axioms cramer_implies_legendre_large_n
#print axioms cramer_strict_implies_cramer
#print axioms cramer_strict_implies_legendre_large_n

end Discoveries2026.PrimeGapConjectureHierarchy
