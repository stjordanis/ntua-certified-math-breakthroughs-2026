/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #129: Brocard–Ramanujan $n!+1=m^2$ Modular & Wilson-Prime Obstructions

Live Memgraph Black-Hole Math Graph Provenance (read-only query):
- **Bridge ID:** `INVIS-BRIDGE-PPR-34` (`ppr_score = 0.0004294031`,
  `two_hop_propagation_score = 0.012991453`, `combined_rank_score = 0.000125961171`)
- **Cross-Prover Chain:** Lean 4 / Mathlib (`three_le_fermatNumber`) + HOL Light
  (`MILLER_RABIN_IMP_FERMAT_PSEUDOPRIME_EXPLICIT`) → `MSC-11` (`Fermat's Little Theorem`)
  → `PROB-22` (Brocard–Ramanujan Equation $n! + 1 = m^2$).

## Main Machine-Checked Theorems
1. **`brown_numbers_are_brocard_solutions`:**
   Exact verification of all three known Brown number pairs: $(4, 5)$, $(5, 11)$, and $(7, 71)$.
2. **`brocard_no_solution_le_twelve_except_brown`:**
   Exhaustive elementary proof (zero `native_decide`) that among all $n \le 12$, the ONLY
   solutions to $n! + 1 = m^2$ are $(4, 5)$, $(5, 11)$, and $(7, 71)$.
3. **`brocard_coprime_factorial` & `brocard_prime_factor_gt`:**
   Every Brocard solution satisfies $\gcd(m, n!) = 1$, hence every prime factor $p \mid m$
   satisfies $p > n$; for $n \ge 2$, $m$ is odd and $\gcd(m - 1, m + 1) = 2$.
4. **`brocard_fermat_little_congruence` & `brocard_odd_prime_pow_whole_split`:**
   Fermat's Little Theorem bridge: for every prime $p \le n$, $m^{p-1} \equiv 1 \pmod p$ and
   $m^2 \equiv 1 \pmod p$; moreover, for EVERY odd prime $p$ and EVERY $e \in \mathbb{N}$ with
   $p^e \mid n!$, the ENTIRE prime power divides one factor: $p^e \mid (m - 1)$ or
   $p^e \mid (m + 1)$.
5. **`brocard_pred_prime_implies_wilson_prime` (Wilson-Prime Obstruction):**
   If $p$ is prime and $(p - 1)! + 1 = m^2$, then $p^2 \mid (p - 1)! + 1$ — i.e., $p$ MUST be
   a **Wilson prime**! Certified corollaries eliminate $n = 6, 10, 16, 18$ directly via non-Wilson
   primes $7, 11, 17, 19$.
6. **`brocard_two_adic_whole_split` & `brocard_coprime_consecutive_factorization`:**
   For $n \ge 4$, $2^{v_2(n!) - 1}$ divides either $m - 1$ or $m + 1$ wholly, and
   $\frac{m - 1}{2}, \frac{m + 1}{2}$ are consecutive coprime integers whose product equals
   $n! / 4$.
7. **`brocard_mod_quadratic_residue_obstruction`:**
   For every $q \ge 1$, any solution forces $(n! + 1 : \operatorname{ZMod} q)$ to be a square.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Unconditional Modular, Wilson-Prime, and $p$-adic Splitting Obstructions + Exhaustive
  Classification for $n \le 12$):**
  Brocard's problem (whether $(4,5), (5,11), (7,71)$ are the only solutions in $\mathbb{N}$)
  remains strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.Ppr34_BrocardRamanujanModularObstructions

open Nat

/-! ## Section 1: Exact Definition & Exhaustive Classification for `n ≤ 12` -/

/-- The Brocard–Ramanujan Diophantine equation: `n! + 1 = m^2`. -/
def IsBrocardSolution (n m : ℕ) : Prop :=
  n ! + 1 = m ^ 2

/-- All three known Brown number pairs `(4, 5)`, `(5, 11)`, `(7, 71)` satisfy `n! + 1 = m^2`. -/
theorem brown_numbers_are_brocard_solutions :
    IsBrocardSolution 4 5 ∧ IsBrocardSolution 5 11 ∧ IsBrocardSolution 7 71 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [IsBrocardSolution, Nat.factorial]

/-- Elementary non-square barrier: any integer strictly between consecutive squares `k^2` and
`(k + 1)^2` cannot be a perfect square. -/
lemma not_sq_of_between {k x m : ℕ} (h1 : k ^ 2 < x) (h2 : x < (k + 1) ^ 2) : x ≠ m ^ 2 := by
  intro heq
  rcases le_or_gt m k with hle | hgt
  · have : m ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : k + 1 ≤ m := hgt
    have : (k + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left this 2
    omega

/-- Exact square root recovery in `ℕ`. -/
lemma eq_of_sq_eq_sq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

/-- Exhaustive classification for all `n ≤ 12` (zero `native_decide`):
the ONLY solutions to `n! + 1 = m^2` with `n ≤ 12` are the three Brown pairs `(4,5)`, `(5,11)`,
and `(7,71)`. -/
theorem brocard_no_solution_le_twelve_except_brown {n m : ℕ} (hn : n ≤ 12)
    (hsol : IsBrocardSolution n m) :
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  unfold IsBrocardSolution at hsol
  interval_cases n
  · exfalso; exact not_sq_of_between (k := 1) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · exfalso; exact not_sq_of_between (k := 1) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · exfalso; exact not_sq_of_between (k := 1) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · exfalso; exact not_sq_of_between (k := 2) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · left; refine ⟨rfl, ?_⟩
    have h25 : m ^ 2 = 5 ^ 2 := by simpa [Nat.factorial] using hsol.symm
    exact eq_of_sq_eq_sq h25
  · right; left; refine ⟨rfl, ?_⟩
    have h121 : m ^ 2 = 11 ^ 2 := by simpa [Nat.factorial] using hsol.symm
    exact eq_of_sq_eq_sq h121
  · exfalso; exact not_sq_of_between (k := 26) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · right; right; refine ⟨rfl, ?_⟩
    have h5041 : m ^ 2 = 71 ^ 2 := by simpa [Nat.factorial] using hsol.symm
    exact eq_of_sq_eq_sq h5041
  · exfalso; exact not_sq_of_between (k := 200) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · exfalso; exact not_sq_of_between (k := 602) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · exfalso; exact not_sq_of_between (k := 1904) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · exfalso; exact not_sq_of_between (k := 6317) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol
  · exfalso; exact not_sq_of_between (k := 21886) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) hsol

/-! ## Section 2: Coprimality, Prime-Factor Lower Bound, Parity, and Difference-of-Squares Split -/

/-- Every Brocard solution satisfies `Nat.Coprime m (n !)`. -/
theorem brocard_coprime_factorial {n m : ℕ} (hsol : IsBrocardSolution n m) :
    Nat.Coprime m (n !) := by
  have hcop_sq : Nat.Coprime (m ^ 2) (n !) := by
    rw [← hsol]
    rw [Nat.add_comm, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) m (n !)).mp hcop_sq

/-- Every prime divisor `p` of `m` in `n! + 1 = m^2` satisfies `n < p`. -/
theorem brocard_prime_factor_gt {n m p : ℕ} (hsol : IsBrocardSolution n m)
    (hp : p.Prime) (hpm : p ∣ m) : n < p := by
  by_contra hle
  push Not at hle
  have hpfac : p ∣ n ! := (Nat.Prime.dvd_factorial hp).mpr hle
  have hcop := brocard_coprime_factorial hsol
  have hdvd1 : p ∣ 1 := by
    have := Nat.dvd_gcd hpm hpfac
    rwa [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one hdvd1

/-- For `n ≥ 2`, `m` is odd (`m % 2 = 1`) and `m ≥ 2`. -/
lemma brocard_m_odd_and_ge_two {n m : ℕ} (hn : 2 ≤ n) (hsol : IsBrocardSolution n m) :
    m % 2 = 1 ∧ 2 ≤ m := by
  have h2fac : 2 ∣ n ! := (Nat.Prime.dvd_factorial Nat.prime_two).mpr hn
  have hmod : (m ^ 2) % 2 = 1 := by
    rw [← hsol, Nat.add_mod]
    have : n ! % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2fac
    rw [this]
  have hm_odd : m % 2 = 1 := by
    rw [sq, Nat.mul_mod] at hmod
    have h2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h2 with h | h
    · rw [h] at hmod; norm_num at hmod
    · exact h
  have hm_ge : 2 ≤ m := by
    have hfac_ge : 2 ≤ n ! := by
      calc 2 = 2 ! := by decide
      _ ≤ n ! := Nat.factorial_le hn
    have heq : n ! + 1 = m ^ 2 := hsol
    nlinarith
  exact ⟨hm_odd, hm_ge⟩

/-- Exact difference-of-squares factorization: `(m - 1) * (m + 1) = n !`. -/
lemma brocard_diff_sq_eq_factorial {n m : ℕ} (hn : 2 ≤ n) (hsol : IsBrocardSolution n m) :
    (m - 1) * (m + 1) = n ! := by
  have hm2 : 2 ≤ m := (brocard_m_odd_and_ge_two hn hsol).2
  have h1 : (m - 1) * (m + 1) + 1 = m ^ 2 := by
    cases m with
    | zero => omega
    | succ k => simp; ring
  unfold IsBrocardSolution at hsol
  omega

/-- Exact GCD identity: for any Brocard solution with `n ≥ 2`, `Nat.gcd (m - 1) (m + 1) = 2`. -/
theorem brocard_gcd_pred_succ_eq_two {n m : ℕ} (hn : 2 ≤ n) (hsol : IsBrocardSolution n m) :
    Nat.gcd (m - 1) (m + 1) = 2 := by
  have ⟨hm_odd, hm_ge⟩ := brocard_m_odd_and_ge_two hn hsol
  have h2_left : 2 ∣ m - 1 := by omega
  have h2_right : 2 ∣ m + 1 := by omega
  have h2_gcd : 2 ∣ Nat.gcd (m - 1) (m + 1) := Nat.dvd_gcd h2_left h2_right
  have hgcd_dvd_2 : Nat.gcd (m - 1) (m + 1) ∣ 2 := by
    have hdiff : (m + 1) - (m - 1) = 2 := by omega
    rw [← hdiff]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  exact Nat.dvd_antisymm hgcd_dvd_2 h2_gcd

/-! ## Section 3: Fermat's Little Theorem Bridge & Whole Odd-Prime-Power Splitting -/

/-- **Fermat's Little Theorem Bridge (`INVIS-BRIDGE-PPR-34`):**
For every prime `p ≤ n` and every Brocard solution `n! + 1 = m^2`:
1. `m ^ (p - 1) ≡ 1 [MOD p]` (Fermat's Little Theorem via `p ∤ m`).
2. `m ^ 2 ≡ 1 [MOD p]` and `p ∣ (m - 1) ∨ p ∣ (m + 1)`. -/
theorem brocard_fermat_little_congruence {n m p : ℕ} (hsol : IsBrocardSolution n m)
    (hp : p.Prime) (hpn : p ≤ n) :
    m ^ (p - 1) ≡ 1 [MOD p] ∧ m ^ 2 ≡ 1 [MOD p] ∧ (p ∣ m - 1 ∨ p ∣ m + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnotdvd : ¬ p ∣ m := fun h => by
    have := brocard_prime_factor_gt hsol hp h
    omega
  have hm_ne_zero : (m : ZMod p) ≠ 0 := by
    intro h0
    exact hnotdvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
  have hflt_zmod : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm_ne_zero
  have hflt : m ^ (p - 1) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_pow] using hflt_zmod
  have hpfac : p ∣ n ! := (Nat.Prime.dvd_factorial hp).mpr hpn
  have hsq_mod : m ^ 2 ≡ 1 [MOD p] := by
    rw [← hsol]
    have h0 : n ! ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpfac
    simpa using h0.add_right 1
  have hn2 : 2 ≤ n := le_trans hp.two_le hpn
  have hprod : p ∣ (m - 1) * (m + 1) := by
    rw [brocard_diff_sq_eq_factorial hn2 hsol]
    exact hpfac
  exact ⟨hflt, hsq_mod, hp.dvd_mul.mp hprod⟩

/-- **Whole Odd-Prime-Power Splitting Theorem:**
For every odd prime `p` (`p ≠ 2`) and every exponent `e : ℕ`, if `p ^ e ∣ n !` and
`n! + 1 = m^2` (`n ≥ 2`), then the ENTIRE prime power divides either `m - 1` or `m + 1`:
`p ^ e ∣ m - 1 ∨ p ^ e ∣ m + 1`. -/
theorem brocard_odd_prime_pow_whole_split {n m p e : ℕ} (hn : 2 ≤ n)
    (hsol : IsBrocardSolution n m) (hp : p.Prime) (hp_odd : p ≠ 2) (hdvd : p ^ e ∣ n !) :
    p ^ e ∣ m - 1 ∨ p ^ e ∣ m + 1 := by
  rw [← brocard_diff_sq_eq_factorial hn hsol] at hdvd
  by_cases hleft : p ∣ m - 1
  · left
    -- `p` cannot also divide `m + 1`, because `gcd(m - 1, m + 1) = 2` and `p ≠ 2`!
    have hnotright : ¬ p ∣ m + 1 := by
      intro hright
      have hgcd : p ∣ Nat.gcd (m - 1) (m + 1) := Nat.dvd_gcd hleft hright
      rw [brocard_gcd_pred_succ_eq_two hn hsol] at hgcd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hgcd
      exact hp_odd this
    have hcop : Nat.Coprime (p ^ e) (m + 1) :=
      (hp.coprime_iff_not_dvd.mpr hnotright).pow_left e
    exact hcop.dvd_of_dvd_mul_right hdvd
  · right
    have hcop : Nat.Coprime (p ^ e) (m - 1) :=
      (hp.coprime_iff_not_dvd.mpr hleft).pow_left e
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Exact 2-adic Whole Splitting Theorem:**
For `n ≥ 4` and `n! + 1 = m^2`, since `m - 1` and `m + 1` are consecutive even integers, one is
`≡ 2 (mod 4)` (valuation `1`) and the other absorbs `2 ^ (v_2(n!) - 1)`:
`2 ^ (n !.factorization 2 - 1) ∣ m - 1 ∨ 2 ^ (n !.factorization 2 - 1) ∣ m + 1`. -/
theorem brocard_two_adic_whole_split {n m : ℕ} (hn : 4 ≤ n) (hsol : IsBrocardSolution n m) :
    2 ^ ((n !).factorization 2 - 1) ∣ m - 1 ∨ 2 ^ ((n !).factorization 2 - 1) ∣ m + 1 := by
  have hn2 : 2 ≤ n := by omega
  have ⟨hm_odd, hm_ge⟩ := brocard_m_odd_and_ge_two hn2 hsol
  have hprod := brocard_diff_sq_eq_factorial hn2 hsol
  have hfac_ne : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hm1_ne : m - 1 ≠ 0 := by omega
  have hm2_ne : m + 1 ≠ 0 := by omega
  have hv_add : (n !).factorization 2 = (m - 1).factorization 2 + (m + 1).factorization 2 := by
    rw [← hprod, Nat.factorization_mul hm1_ne hm2_ne, Finsupp.add_apply]
  -- Exactly one of `m - 1, m + 1` is not divisible by `4`, so its 2-adic valuation is `1`.
  have h4_not_both : ¬ (4 ∣ m - 1 ∧ 4 ∣ m + 1) := by
    rintro ⟨h1, h2⟩
    have : 4 ∣ (m + 1) - (m - 1) := Nat.dvd_sub h2 h1
    have hdiff : (m + 1) - (m - 1) = 2 := by omega
    rw [hdiff] at this
    omega
  have h2_left : 2 ∣ m - 1 := by omega
  have h2_right : 2 ∣ m + 1 := by omega
  by_cases h4l : 4 ∣ m - 1
  · left
    have h4r : ¬ 4 ∣ m + 1 := fun h => h4_not_both ⟨h4l, h⟩
    have hv_r : (m + 1).factorization 2 ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (m + 1).factorization 2 := by omega
      have h2pow : 2 ^ 2 ∣ m + 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 hge2) (Nat.ordProj_dvd (m + 1) 2)
      exact h4r (by simpa using h2pow)
    have hle : (n !).factorization 2 - 1 ≤ (m - 1).factorization 2 := by omega
    exact dvd_trans (Nat.pow_dvd_pow 2 hle) (Nat.ordProj_dvd (m - 1) 2)
  · right
    have hv_l : (m - 1).factorization 2 ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (m - 1).factorization 2 := by omega
      have h2pow : 2 ^ 2 ∣ m - 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 hge2) (Nat.ordProj_dvd (m - 1) 2)
      exact h4l (by simpa using h2pow)
    have hle : (n !).factorization 2 - 1 ≤ (m + 1).factorization 2 := by omega
    exact dvd_trans (Nat.pow_dvd_pow 2 hle) (Nat.ordProj_dvd (m + 1) 2)

/-- Exact coprime consecutive-integer factorization for `n ≥ 4`:
`a = (m - 1) / 2` and `b = (m + 1) / 2` satisfy `b = a + 1`, `Nat.Coprime a b`, and
`4 * (a * b) = n !`. -/
theorem brocard_coprime_consecutive_factorization {n m : ℕ} (hn : 4 ≤ n)
    (hsol : IsBrocardSolution n m) :
    let a := (m - 1) / 2
    let b := (m + 1) / 2
    b = a + 1 ∧ Nat.Coprime a b ∧ 4 * (a * b) = n ! := by
  intro a b
  have hn2 : 2 ≤ n := by omega
  have ⟨hm_odd, hm_ge⟩ := brocard_m_odd_and_ge_two hn2 hsol
  have hb_eq : b = a + 1 := by omega
  have hcop : Nat.Coprime a b := by
    rw [hb_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  have hprod : 4 * (a * b) = n ! := by
    have h2a : 2 * a = m - 1 := by omega
    have h2b : 2 * b = m + 1 := by omega
    have hdiff := brocard_diff_sq_eq_factorial hn2 hsol
    nlinarith
  exact ⟨hb_eq, hcop, hprod⟩

/-! ## Section 4: The Wilson-Prime Obstruction Theorem -/

/-- A prime `p` is a **Wilson prime** if `p ^ 2 ∣ (p - 1)! + 1`. -/
def IsWilsonPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ^ 2 ∣ (p - 1)! + 1

/-- **Wilson-Prime Obstruction Theorem:**
If `p` is prime and `(p - 1)! + 1 = m^2`, then `p` MUST be a Wilson prime (`p ^ 2 ∣ (p - 1)! + 1`)!
Consequently, every non-Wilson prime `p` immediately rules out `n = p - 1` from Brocard's
equation without factoring `(p - 1)! + 1`. -/
theorem brocard_pred_prime_implies_wilson_prime {p m : ℕ} (hp : p.Prime)
    (hsol : IsBrocardSolution (p - 1) m) :
    IsWilsonPrime p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, ?_⟩
  have hwilson : (((p - 1)! : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hz : (((p - 1)! + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hwilson]
    ring
  have hpdvd : p ∣ (p - 1)! + 1 := (ZMod.natCast_eq_zero_iff ((p - 1)! + 1) p).mp hz
  rw [hsol] at hpdvd ⊢
  have hpm : p ∣ m := hp.dvd_of_dvd_pow hpdvd
  exact pow_dvd_pow_of_dvd hpm 2

/-- Instant Wilson-prime elimination of `n = 6, 10, 16, 18` (`p = 7, 11, 17, 19` are non-Wilson
primes). -/
theorem brocard_no_solution_non_wilson_primes :
    (∀ m, ¬ IsBrocardSolution 6 m) ∧
    (∀ m, ¬ IsBrocardSolution 10 m) ∧
    (∀ m, ¬ IsBrocardSolution 16 m) ∧
    (∀ m, ¬ IsBrocardSolution 18 m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hsol
    have hw := (brocard_pred_prime_implies_wilson_prime (p := 7) (by decide) hsol).2
    norm_num [Nat.factorial] at hw
  · intro m hsol
    have hw := (brocard_pred_prime_implies_wilson_prime (p := 11) (by decide) hsol).2
    norm_num [Nat.factorial] at hw
  · intro m hsol
    have hw := (brocard_pred_prime_implies_wilson_prime (p := 17) (by decide) hsol).2
    norm_num [Nat.factorial] at hw
  · intro m hsol
    have hw := (brocard_pred_prime_implies_wilson_prime (p := 19) (by decide) hsol).2
    norm_num [Nat.factorial] at hw

/-- Universal quadratic-residue obstruction modulo any modulus `q`:
any Brocard solution forces `(n! + 1 : ZMod q)` to be a square. -/
theorem brocard_mod_quadratic_residue_obstruction {n m : ℕ} (q : ℕ)
    (hsol : IsBrocardSolution n m) :
    IsSquare (((n ! + 1 : ℕ) : ZMod q)) := by
  refine ⟨(m : ZMod q), ?_⟩
  rw [hsol, Nat.cast_pow, sq]

/-! ## Section 5: Kernel Axiom Audit -/

#print axioms brown_numbers_are_brocard_solutions
#print axioms brocard_no_solution_le_twelve_except_brown
#print axioms brocard_coprime_factorial
#print axioms brocard_prime_factor_gt
#print axioms brocard_gcd_pred_succ_eq_two
#print axioms brocard_fermat_little_congruence
#print axioms brocard_odd_prime_pow_whole_split
#print axioms brocard_two_adic_whole_split
#print axioms brocard_coprime_consecutive_factorization
#print axioms brocard_pred_prime_implies_wilson_prime
#print axioms brocard_no_solution_non_wilson_primes
#print axioms brocard_mod_quadratic_residue_obstruction

end Wave18.Ppr34_BrocardRamanujanModularObstructions
