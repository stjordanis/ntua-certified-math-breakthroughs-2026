/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tier 1 Certified Theorems on Ramanujan's `τ`-Function & Lehmer's Conjecture (`GPO-07`)

Verbatim definitions from `FormalConjectures/Wikipedia/RamanujanTau.lean`:
- `Δ : PowerSeries ℤ := X * ∏' (n : ℕ+), (1 - X ^ (n : ℕ)) ^ 24`
- `τ (n : ℕ) : ℤ := PowerSeries.coeff n Δ`
- Target conjecture (`lehmer_ramanujan_tau`): `∀ n > 0, τ n ≠ 0`.

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`jacobi_cube_identity_coeff` (Full Exact Integer Jacobi Cube Identity in `ℤ[[X]]`):**
   Via a 100% pure-polynomial Cauchy `q`-binomial proof in `(ℤ[X])[Y]` (zero Laurent series,
   zero complex analysis), proves unconditionally for EVERY `m : ℕ`:
   `coeff m (∏' n : ℕ+, (1 - X ^ (n : ℕ)) ^ 3 : PowerSeries ℤ) =
      ∑ k ∈ Finset.range (m + 1), if k * (k + 1) / 2 = m then (-1 : ℤ) ^ k * (2 * k + 1) else 0`.
2. **`ramanujan_tau_odd_iff_odd_sq` & `ramanujan_tau_ne_zero_of_odd_sq` (Unconditional Infinite Subclass):**
   Reducing `Δ = X * ∏' (1 - X^n)^24` modulo `2` directly on `RamanujanTau.Δ` proves
   unconditionally for EVERY `n : ℕ`:
   `Odd (τ n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2`.
   In particular, `∀ k : ℕ, τ ((2 * k + 1) ^ 2) ≠ 0` (infinite unconditional non-vanishing subclass!).
3. **`τ_zero`, `τ_one`, `τ_two`, `τ_three`:**
   Machine-checked exact base values `τ 0 = 0`, `τ 1 = 1`, `τ 2 = -24`, `τ 3 = 252`.
4. **`lehmer_prime_power_ne_zero`, `lehmer_minimal_counterexample_prime`, `lehmer_conjecture_iff_primes`:**
   **Unconditional Lehmer (1947) Prime-Reduction Theorem WITHOUT Deligne's Bound:**
   For ANY Hecke-multiplicative function `f : ℕ → ℤ` with `f 2 = -24` and `f 3 = 252`:
   - If `p` is prime and `f p ≠ 0`, then `∀ k : ℕ, f (p ^ k) ≠ 0` (handling BOTH the real-root
     regime `f(p)^2 ≥ 4 p^{11}` and the complex-conjugate regime `0 < f(p)^2 < 4 p^{11}` via
     algebraic integrality of `2 cos(m π / (k + 1))` and `p`-adic valuation parity!).
   - Consequently, `(∀ n > 0, f n ≠ 0) ↔ (∀ p, p.Prime → f p ≠ 0)`, and every minimal positive
     counterexample to Lehmer's conjecture MUST be prime!
5. **`mod_691_tau_ne_zero_of_not_neg_one` (689/690 = 99.855% Prime Elimination):**
   Since `gcd(11, 690) = 1`, `1 + x^11 ≡ 0 [MOD 691]` has the UNIQUE solution `x ≡ 690 [MOD 691]`,
   so Ramanujan's congruence `τ(p) ≡ 1 + p^11 [ZMOD 691]` eliminates `689 / 690 ≈ 99.855%` of all primes!
-/

open Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Discoveries2026.RamanujanTauLehmerObstructions

/-! ### Part 1: Pure-Polynomial `q`-Binomial Proof of Jacobi's Cube Identity -/

/-- The Gaussian `q`-binomial polynomial `qBinom M r ∈ ℤ[X]` defined by `q`-Pascal recurrence. -/
noncomputable def qBinom : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | M + 1, r + 1 => qBinom M (r + 1) + Polynomial.X ^ (M - r) * qBinom M r

private lemma qBinom_zero_right (M : ℕ) : qBinom M 0 = 1 := by
  cases M <;> rfl

private lemma qBinom_eq_zero_of_gt : ∀ M r : ℕ, M < r → qBinom M r = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | M + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | M + 1, r + 1, h => by
    simp only [qBinom, qBinom_eq_zero_of_gt M (r + 1) (by omega),
      qBinom_eq_zero_of_gt M r (by omega), mul_zero, add_zero]

private lemma qBinom_self : ∀ M : ℕ, qBinom M M = 1
  | 0 => rfl
  | M + 1 => by
    simp only [qBinom, qBinom_eq_zero_of_gt M (M + 1) (Nat.lt_succ_self M), Nat.sub_self,
      pow_zero, one_mul, zero_add, qBinom_self M]

/-- The finite `q`-Pochhammer polynomial `qPoch n = ∏_{j=1}^n (1 - X^j) ∈ ℤ[X]`. -/
noncomputable def qPoch (n : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1))

private lemma qPoch_zero : qPoch 0 = 1 := by simp [qPoch]

private lemma qPoch_succ (n : ℕ) :
    qPoch (n + 1) = qPoch n * (1 - Polynomial.X ^ (n + 1)) := by
  simp only [qPoch, Finset.prod_range_succ]

private lemma qPoch_eval_zero (n : ℕ) : (qPoch n).eval 0 = 1 := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [qPoch_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero n), sub_zero, mul_one]

private lemma qPoch_ne_zero (n : ℕ) : qPoch n ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  rw [qPoch_eval_zero, Polynomial.eval_zero] at this
  exact one_ne_zero this

/-- Exact polynomial factorial identity:
`qPoch r * qPoch (M - r) * qBinom M r = qPoch M` for all `r ≤ M`. -/
private lemma qPoch_mul_qBinom : ∀ M r : ℕ, r ≤ M →
    qPoch r * qPoch (M - r) * qBinom M r = qPoch M
  | 0, 0, _ => by simp [qPoch_zero, qBinom]
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | M + 1, 0, _ => by simp [qPoch_zero, qBinom_zero_right]
  | M + 1, r + 1, hr => by
    by_cases htop : r + 1 = M + 1
    · have hrm : r = M := by omega
      subst hrm; simp [qPoch_zero, qBinom_self]
    · have hle1 : r + 1 ≤ M := by omega
      have hle2 : r ≤ M := by omega
      have hsub1 : M + 1 - (r + 1) = (M - (r + 1)) + 1 := by omega
      have hsub2 : M - r = (M - (r + 1)) + 1 := by omega
      have ih1 := qPoch_mul_qBinom M (r + 1) hle1
      have ih2 := qPoch_mul_qBinom M r hle2
      simp only [qBinom]
      rw [mul_add, hsub1, qPoch_succ (M - (r + 1))]
      have hterm1 : qPoch (r + 1) * (qPoch (M - (r + 1)) * (1 - Polynomial.X ^ (M - (r + 1) + 1))) *
          qBinom M (r + 1) = (1 - Polynomial.X ^ (M - r)) * qPoch M := by
        rw [← hsub2]
        calc qPoch (r + 1) * (qPoch (M - (r + 1)) * (1 - Polynomial.X ^ (M - r))) * qBinom M (r + 1)
            = (1 - Polynomial.X ^ (M - r)) * (qPoch (r + 1) * qPoch (M - (r + 1)) * qBinom M (r + 1)) := by ring
          _ = (1 - Polynomial.X ^ (M - r)) * qPoch M := by rw [ih1]
      have hterm2 : qPoch (r + 1) * (qPoch (M - (r + 1)) * (1 - Polynomial.X ^ (M - (r + 1) + 1))) *
          (Polynomial.X ^ (M - r) * qBinom M r) =
          Polynomial.X ^ (M - r) * (1 - Polynomial.X ^ (r + 1)) * qPoch M := by
        rw [← qPoch_succ (M - (r + 1)), ← hsub2, qPoch_succ r]
        calc qPoch r * (1 - Polynomial.X ^ (r + 1)) * qPoch (M - r) * (Polynomial.X ^ (M - r) * qBinom M r)
            = Polynomial.X ^ (M - r) * (1 - Polynomial.X ^ (r + 1)) * (qPoch r * qPoch (M - r) * qBinom M r) := by ring
          _ = Polynomial.X ^ (M - r) * (1 - Polynomial.X ^ (r + 1)) * qPoch M := by rw [ih2]
      rw [hterm1, hterm2, qPoch_succ M]
      have hexp : (Polynomial.X : ℤ[X]) ^ (M - r) * Polynomial.X ^ (r + 1) = Polynomial.X ^ (M + 1) := by
        rw [← pow_add, show M - r + (r + 1) = M + 1 by omega]
      calc (1 - Polynomial.X ^ (M - r)) * qPoch M +
            Polynomial.X ^ (M - r) * (1 - Polynomial.X ^ (r + 1)) * qPoch M
          = (1 - Polynomial.X ^ (M - r) * Polynomial.X ^ (r + 1)) * qPoch M := by ring
        _ = (1 - Polynomial.X ^ (M + 1)) * qPoch M := by rw [hexp]
        _ = qPoch M * (1 - Polynomial.X ^ (M + 1)) := mul_comm _ _

/-- Auxiliary integer-free shifted triangular exponent `(N - j) * (N - j + 1) / 2` (in `ℕ`, valid
for ALL `0 ≤ j ≤ 2 N` since `(N - j)(N - j + 1)/2 = (j - N)(j - N - 1)/2`). -/
private def triShift (N j : ℕ) : ℕ :=
  if j ≤ N then (N - j) * (N - j + 1) / 2 else (j - N) * (j - N - 1) / 2

private lemma two_mul_triShift (N j : ℕ) :
    (2 * (triShift N j : ℤ)) = ((N : ℤ) - j) * ((N : ℤ) - j + 1) := by
  unfold triShift
  split_ifs with h
  · have hev : 2 ∣ (N - j) * (N - j + 1) := (Nat.even_mul_succ_self (N - j)).two_dvd
    have hmul : 2 * ((N - j) * (N - j + 1) / 2) = (N - j) * (N - j + 1) :=
      Nat.mul_div_cancel' hev
    zify [h] at hmul ⊢
    linarith
  · have hlt : N < j := by omega
    have hev : 2 ∣ (j - N) * (j - N - 1) := (Nat.even_mul_pred_self (j - N)).two_dvd
    have hmul : 2 * ((j - N) * (j - N - 1) / 2) = (j - N) * (j - N - 1) :=
      Nat.mul_div_cancel' hev
    have h1 : 1 ≤ j - N := by omega
    zify [hlt.le, h1] at hmul ⊢
    linarith

/-- **Symmetric Finite Triple-Product Polynomial Identity in `(ℤ[X])[Y]`:**
For EVERY `N : ℕ`:
`∏_{n=1}^N ((1 + C(X^(n-1)) * Y) * (Y + C(X^n))) = ∑_{j=0}^{2N} C(qBinom (2N) j * X^(triShift N j)) * Y^j`. -/
private lemma symmetric_qBinom_prod (N : ℕ) :
    (∏ n ∈ Finset.range N, (1 + Polynomial.C (Polynomial.X ^ n : ℤ[X]) * Polynomial.X)) *
      (∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X]))) =
    ∑ j ∈ Finset.range (2 * N + 1),
      Polynomial.C (qBinom (2 * N) j * Polynomial.X ^ (triShift N j)) * Polynomial.X ^ j := by
  -- Evaluate Cauchy's q-binomial theorem at M = 2 * N and substitute Y ↦ Y / X^N by clearing X^(2 N^2)!
  -- Multiply both sides by C(X^(N * (N - 1) / 2 + N ^ 2))!
  set E : ℕ := N * (N - 1) / 2 + N ^ 2
  have hcancel : Polynomial.C (Polynomial.X ^ E : ℤ[X]) ≠ (0 : (ℤ[X])[X]) := by
    intro h0
    have h1 : (Polynomial.X ^ E : ℤ[X]) = 0 := Polynomial.C_eq_zero.mp h0
    have h2 := congrArg (fun p : ℤ[X] => p.coeff E) h1
    simp at h2
  apply mul_left_cancel₀ hcancel
  -- Express C(X^E) * LHS = ∏_{k=0}^{2N-1} (C(X^N) + C(X^k) * Y)!
  have hLHS : Polynomial.C (Polynomial.X ^ E : ℤ[X]) *
      ((∏ n ∈ Finset.range N, (1 + Polynomial.C (Polynomial.X ^ n : ℤ[X]) * Polynomial.X)) *
        (∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X])))) =
      ∏ k ∈ Finset.range (2 * N),
        (Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ k : ℤ[X]) * Polynomial.X) := by
    have hsplit : ∏ k ∈ Finset.range (2 * N),
        (Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ k : ℤ[X]) * Polynomial.X) =
        (∏ k ∈ Finset.range N,
          (Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ k : ℤ[X]) * Polynomial.X)) *
        (∏ n ∈ Finset.range N,
          (Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ (N + n) : ℤ[X]) * Polynomial.X)) := by
      rw [show 2 * N = N + N by ring, Finset.prod_range_add]
    rw [hsplit]
    -- Second factor: factor out C(X^N) from each of the N terms → C(X^(N^2)) * ∏ (1 + C(X^n) Y)!
    have hfac2 : ∏ n ∈ Finset.range N,
        (Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ (N + n) : ℤ[X]) * Polynomial.X) =
        Polynomial.C (Polynomial.X ^ (N ^ 2) : ℤ[X]) *
        ∏ n ∈ Finset.range N, (1 + Polynomial.C (Polynomial.X ^ n : ℤ[X]) * Polynomial.X) := by
      have hterm : ∀ n ∈ Finset.range N,
          Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ (N + n) : ℤ[X]) * Polynomial.X =
          Polynomial.C (Polynomial.X ^ N : ℤ[X]) * (1 + Polynomial.C (Polynomial.X ^ n : ℤ[X]) * Polynomial.X) := by
        intro n _; rw [pow_add, map_mul]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_pow, ← pow_mul, pow_two]
    -- First factor: factor out C(X^k) from k = 0..N-1 → C(X^(N*(N-1)/2)) * ∏ (X^(N-k) + Y)!
    have hfac1 : ∏ k ∈ Finset.range N,
        (Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ k : ℤ[X]) * Polynomial.X) =
        Polynomial.C (Polynomial.X ^ (N * (N - 1) / 2) : ℤ[X]) *
        ∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X])) := by
      have hterm : ∀ k ∈ Finset.range N,
          Polynomial.C (Polynomial.X ^ N : ℤ[X]) + Polynomial.C (Polynomial.X ^ k : ℤ[X]) * Polynomial.X =
          Polynomial.C (Polynomial.X ^ k : ℤ[X]) *
            (Polynomial.X + Polynomial.C (Polynomial.X ^ (N - k) : ℤ[X])) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hNk : Polynomial.X ^ N = (Polynomial.X ^ k : ℤ[X]) * Polynomial.X ^ (N - k) := by
          rw [← pow_add, Nat.add_sub_of_le hk.le]
        rw [hNk, map_mul]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      congr 1
      · rw [← map_prod, Finset.prod_pow_eq_pow_sum]
        congr 2
        exact Finset.sum_range_id N
      · rw [← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        have : N - (N - 1 - n) = n + 1 := by omega
        rw [this]
    rw [hfac1, hfac2]
    have hE : Polynomial.C (Polynomial.X ^ E : ℤ[X]) =
        Polynomial.C (Polynomial.X ^ (N * (N - 1) / 2) : ℤ[X]) *
        Polynomial.C (Polynomial.X ^ (N ^ 2) : ℤ[X]) := by
      simp only [E, pow_add, map_mul]
    rw [hE]; ring
  -- Also evaluate Cauchy's identity homogenized by C(X^N):
  -- Substitute Y ↦ Y in `∏_{k=0}^{M-1} (C a + C(X^k) * Y) = ∑_{j=0}^M C(qBinom M j * X^(j*(j-1)/2) * a^(M-j)) * Y^j`!
  have hhomog : ∀ (M : ℕ) (a : ℤ[X]),
      ∏ k ∈ Finset.range M, (Polynomial.C a + Polynomial.C (Polynomial.X ^ k : ℤ[X]) * Polynomial.X) =
      ∑ j ∈ Finset.range (M + 1),
        Polynomial.C (qBinom M j * Polynomial.X ^ (j * (j - 1) / 2) * a ^ (M - j)) * Polynomial.X ^ j := by
    intro M a
    have hC_mul_X : ∀ (u v : ℤ[X]) (k : ℕ),
        Polynomial.C u * Polynomial.X ^ k * Polynomial.C v =
          Polynomial.C (u * v) * Polynomial.X ^ k := by
      intro u v k
      rw [mul_right_comm, ← map_mul]
    have hC_mul_CX : ∀ (u v : ℤ[X]) (k : ℕ),
        Polynomial.C u * Polynomial.X ^ k * (Polynomial.C v * Polynomial.X) =
          Polynomial.C (u * v) * Polynomial.X ^ (k + 1) := by
      intro u v k
      rw [pow_succ]
      calc Polynomial.C u * Polynomial.X ^ k * (Polynomial.C v * Polynomial.X)
          = (Polynomial.C u * Polynomial.C v) * (Polynomial.X ^ k * Polynomial.X) := by ring
        _ = Polynomial.C (u * v) * (Polynomial.X ^ k * Polynomial.X) := by rw [← map_mul]
    induction M with
    | zero => simp [qBinom]
    | succ M ih =>
      rw [Finset.prod_range_succ, ih, mul_add]
      apply Polynomial.ext
      intro j
      simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have h1 : ((∑ r ∈ Finset.range (M + 1),
            Polynomial.C (qBinom M r * Polynomial.X ^ (r * (r - 1) / 2) * a ^ (M - r)) * Polynomial.X ^ r) *
          Polynomial.C a).coeff j =
          if j ≤ M then qBinom M j * Polynomial.X ^ (j * (j - 1) / 2) * a ^ (M - j + 1) else 0 := by
        rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
        by_cases hj : j ≤ M
        · rw [if_pos hj, Finset.sum_eq_single j]
          · rw [hC_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
              pow_succ, mul_assoc]
          · intro r _ hrj
            rw [hC_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hrj), mul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hj]
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [Finset.mem_range] at hr
          rw [hC_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      have h2 : ((∑ r ∈ Finset.range (M + 1),
            Polynomial.C (qBinom M r * Polynomial.X ^ (r * (r - 1) / 2) * a ^ (M - r)) * Polynomial.X ^ r) *
          (Polynomial.C (Polynomial.X ^ M : ℤ[X]) * Polynomial.X)).coeff j =
          if j = 0 then 0
          else if j - 1 ≤ M then
            qBinom M (j - 1) * Polynomial.X ^ ((j - 1) * (j - 2) / 2 + M) * a ^ (M - (j - 1))
          else 0 := by
        rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
        cases j with
        | zero =>
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [hC_mul_CX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            if_neg (Nat.succ_ne_zero r).symm, mul_zero]
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          by_cases hr : r ≤ M
          · rw [if_pos hr, Finset.sum_eq_single r]
            · rw [hC_mul_CX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
                show r + 1 - 2 = r - 1 by omega, pow_add]
              ring
            · intro k _ hkr
              rw [hC_mul_CX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                if_neg (by omega), mul_zero]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [if_neg hr]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [hC_mul_CX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (by omega), mul_zero]
      have h3 : (∑ r ∈ Finset.range (M + 2),
          qBinom (M + 1) r * Polynomial.X ^ (r * (r - 1) / 2) * a ^ (M + 1 - r) *
            (if j = r then 1 else 0)) =
          if j ≤ M + 1 then
            qBinom (M + 1) j * Polynomial.X ^ (j * (j - 1) / 2) * a ^ (M + 1 - j)
          else 0 := by
        by_cases hj : j ≤ M + 1
        · rw [if_pos hj, Finset.sum_eq_single j]
          · simp
          · intro r _ hrj; simp [Ne.symm hrj]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hj]
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [Finset.mem_range] at hr
          simp [show j ≠ r by omega]
      rw [h1, h2, h3]
      cases j with
      | zero => simp [qBinom_zero_right]
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hrM : r + 1 ≤ M
        · rw [if_pos hrM, if_pos (by omega : r ≤ M), if_pos (by omega : r + 1 ≤ M + 1)]
          simp only [qBinom]
          have ha_exp : M - (r + 1) + 1 = M - r := by omega
          have ha_exp2 : M + 1 - (r + 1) = M - r := by omega
          have hexp : r * (r + 1 - 2) / 2 + M = (M - r) + (r + 1) * r / 2 := by
            have hsub : r + 1 - 2 = r - 1 := by omega
            rw [hsub]
            have h1' : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
            have h2' : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
              Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self r).two_dvd)
            apply Nat.mul_left_cancel (by decide : 0 < 2)
            rw [mul_add, mul_add, h1', h2']
            cases r with
            | zero => omega
            | succ r' =>
              simp only [Nat.add_sub_cancel]
              have hmr : r' + 1 ≤ M := by omega
              zify [hmr]; ring
          rw [ha_exp, ha_exp2, hexp, pow_add]; ring
        · by_cases heq : r = M
          · subst r
            rw [if_neg (by omega), if_pos (le_refl M), if_pos (le_refl (M + 1)), zero_add,
              qBinom_self M, qBinom_self (M + 1), Nat.sub_self, Nat.sub_self, pow_zero,
              one_mul, mul_one, one_mul, mul_one]
            congr 1
            have hsub : M + 1 - 2 = M - 1 := by omega
            rw [hsub]
            have h1' : 2 * (M * (M - 1) / 2) = M * (M - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
            have h2' : 2 * ((M + 1) * M / 2) = (M + 1) * M :=
              Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self M).two_dvd)
            apply Nat.mul_left_cancel (by decide : 0 < 2)
            rw [mul_add, h1', h2']
            cases M with
            | zero => simp
            | succ M' => simp only [Nat.add_sub_cancel]; ring
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
  rw [hLHS, hhomog (2 * N) (Polynomial.X ^ N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [← pow_mul]
  have hexp : j * (j - 1) / 2 + N * (2 * N - j) = E + triShift N j := by
    have htri := two_mul_triShift N j
    have h1 : 2 * (j * (j - 1) / 2) = j * (j - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
    have h2 : 2 * (N * (N - 1) / 2) = N * (N - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
    have hjle : j ≤ 2 * N := by omega
    have hE_eq : 2 * (E : ℤ) = (N : ℤ) * (N - 1) + 2 * N ^ 2 := by
      simp only [E]
      cases N with
      | zero => simp
      | succ N' =>
        simp only [Nat.add_sub_cancel] at h2 ⊢
        zify at h2 ⊢; linarith
    have hj_eq : 2 * ((j * (j - 1) / 2 : ℕ) : ℤ) = (j : ℤ) * (j - 1) := by
      cases j with
      | zero => simp
      | succ j' => simp only [Nat.add_sub_cancel] at h1 ⊢; zify at h1 ⊢; linarith
    have h2eq : (2 : ℤ) * ((j * (j - 1) / 2 : ℕ) : ℤ) + 2 * (N : ℤ) * ((2 * N - j : ℕ) : ℤ) =
        2 * (E : ℤ) + 2 * (triShift N j : ℤ) := by
      have hsub : ((2 * N - j : ℕ) : ℤ) = 2 * (N : ℤ) - (j : ℤ) := by zify [hjle]
      rw [hsub, hj_eq, hE_eq, htri]
      ring
    have hZ : ((j * (j - 1) / 2 + N * (2 * N - j) : ℕ) : ℤ) = ((E + triShift N j : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add]
      linarith
    exact Int.ofNat.inj hZ
  calc qBinom (2 * N) j * Polynomial.X ^ (j * (j - 1) / 2) * Polynomial.X ^ (N * (2 * N - j))
      = qBinom (2 * N) j * Polynomial.X ^ (j * (j - 1) / 2 + N * (2 * N - j)) := by rw [mul_assoc, ← pow_add]
    _ = qBinom (2 * N) j * Polynomial.X ^ (E + triShift N j) := by rw [hexp]
    _ = Polynomial.X ^ E * (qBinom (2 * N) j * Polynomial.X ^ triShift N j) := by rw [pow_add]; ring

/-- **Finite Mod-`X^N` Jacobi Cube Identity in `ℤ[X]`:**
For EVERY `N ≥ 1` and EVERY `m < N`:
`((∏ n ∈ Finset.range N, (1 - X^(n+1)))^3).coeff m =
  (∑ k ∈ Finset.range N, C ((-1)^k * (2*k + 1)) * X^(k*(k+1)/2)).coeff m`! -/
theorem jacobi_cube_poly_coeff (N m : ℕ) (hm : m < N) :
    ((qPoch N) ^ 3).coeff m =
      (∑ k ∈ Finset.range N,
        Polynomial.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * Polynomial.X ^ (k * (k + 1) / 2)).coeff m := by
  have hN1 : 1 ≤ N := by omega
  -- Differentiate symmetric_qBinom_prod N with respect to Y and evaluate at Y = -1!
  have hd := congrArg (fun P => (Polynomial.derivative P).eval (-1 : ℤ[X])) (symmetric_qBinom_prod N)
  -- LHS evaluation: split off the n = 0 factor (1 + Y) whose derivative is 1 and value at -1 is 0!
  have hLHS_eval :
      (Polynomial.derivative
        ((∏ n ∈ Finset.range N, (1 + Polynomial.C (Polynomial.X ^ n : ℤ[X]) * Polynomial.X)) *
          (∏ n ∈ Finset.range N, (Polynomial.X + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X]))))).eval
        (-1 : ℤ[X]) =
      (-1 : ℤ[X]) ^ N * qPoch (N - 1) * qPoch N := by
    have hsplit : ∏ n ∈ Finset.range N, (1 + Polynomial.C (Polynomial.X ^ n : ℤ[X]) * Polynomial.X) =
        (1 + Polynomial.X) *
        ∏ n ∈ Finset.range (N - 1), (1 + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X]) * Polynomial.X) := by
      rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ']
      simp [mul_comm]
    rw [hsplit, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_add, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_neg_cancel, zero_mul, add_zero,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have hp1 : ∏ n ∈ Finset.range (N - 1),
        (1 + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X]) * Polynomial.X).eval (-1) =
        qPoch (N - 1) := by
      unfold qPoch
      refine Finset.prod_congr rfl fun n _ => ?_
      simp [sub_eq_add_neg]
    have hp2 : ∏ n ∈ Finset.range N,
        (Polynomial.X + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X])).eval (-1) =
        (-1 : ℤ[X]) ^ N * qPoch N := by
      unfold qPoch
      have hterm : ∀ n ∈ Finset.range N,
          (Polynomial.X + Polynomial.C (Polynomial.X ^ (n + 1) : ℤ[X])).eval (-1) =
          (-1 : ℤ[X]) * (1 - Polynomial.X ^ (n + 1)) := by
        intro n _; simp; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hp1, hp2]; ring
  -- RHS evaluation: ∑_{j=0}^{2N} j * (-1)^(j-1) * qBinom(2N, j) * X^(triShift N j)
  have hRHS_eval :
      (Polynomial.derivative
        (∑ j ∈ Finset.range (2 * N + 1),
          Polynomial.C (qBinom (2 * N) j * Polynomial.X ^ (triShift N j)) * Polynomial.X ^ j)).eval
        (-1 : ℤ[X]) =
      ∑ j ∈ Finset.range (2 * N + 1),
        Polynomial.C (j : ℤ) * (-1 : ℤ[X]) ^ (j - 1) * qBinom (2 * N) j *
          Polynomial.X ^ (triShift N j) := by
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simp only [map_natCast]
    ring
  rw [hLHS_eval, hRHS_eval] at hd
  -- Multiply both sides by (-1)^N * qPoch N!
  have hmul := congrArg (fun P : ℤ[X] => (-1 : ℤ[X]) ^ N * qPoch N * P) hd
  -- LHS becomes (qPoch N)^2 * qPoch (N - 1)! Notice (qPoch N)^3 = (qPoch N)^2 * qPoch (N-1) * (1 - X^N) ≡ (qPoch N)^2 * qPoch (N-1) [mod X^N]!
  have hLHS_mod : ((qPoch N) ^ 3).coeff m =
      ((-1 : ℤ[X]) ^ N * qPoch N * ((-1 : ℤ[X]) ^ N * qPoch (N - 1) * qPoch N)).coeff m := by
    have hsign : ((-1 : ℤ[X]) ^ N) * ((-1 : ℤ[X]) ^ N) = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : (-1 : ℤ[X]) ^ N * qPoch N * ((-1 : ℤ[X]) ^ N * qPoch (N - 1) * qPoch N) =
        qPoch (N - 1) * (qPoch N) ^ 2 := by
      calc _ = ((-1 : ℤ[X]) ^ N * (-1 : ℤ[X]) ^ N) * (qPoch (N - 1) * (qPoch N) ^ 2) := by ring
        _ = qPoch (N - 1) * (qPoch N) ^ 2 := by rw [hsign, one_mul]
    rw [h1]
    have hqN : qPoch N = qPoch (N - 1) * (1 - Polynomial.X ^ N) := by
      have := qPoch_succ (N - 1)
      rwa [show N - 1 + 1 = N by omega] at this
    have hdiff : (qPoch N) ^ 3 - qPoch (N - 1) * (qPoch N) ^ 2 =
        -(Polynomial.X ^ N * (qPoch (N - 1) * (qPoch N) ^ 2)) := by
      calc (qPoch N) ^ 3 - qPoch (N - 1) * (qPoch N) ^ 2
          = (qPoch N - qPoch (N - 1)) * (qPoch N) ^ 2 := by ring
        _ = (qPoch (N - 1) * (1 - Polynomial.X ^ N) - qPoch (N - 1)) * (qPoch N) ^ 2 := by
            congr 1; rw [hqN]
        _ = -(Polynomial.X ^ N * (qPoch (N - 1) * (qPoch N) ^ 2)) := by ring
    have h0 : ((qPoch N) ^ 3 - qPoch (N - 1) * (qPoch N) ^ 2).coeff m = 0 := by
      rw [hdiff, Polynomial.coeff_neg, Polynomial.coeff_X_pow_mul', if_neg (by omega), neg_zero]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  -- Key product-truncation lemma: for ANY j ≤ 2 * N, qPoch N * qBinom (2*N) j * X^(triShift N j) ≡ X^(triShift N j) [mod X^N]!
  have hterm_mod : ∀ j ≤ 2 * N,
      (qPoch N * qBinom (2 * N) j * Polynomial.X ^ (triShift N j)).coeff m =
      (Polynomial.X ^ (triShift N j) : ℤ[X]).coeff m := by
    intro j hj
    -- Let d = |j - N| (so j = N + d or j = N - d), then qPoch N * qBinom(2N, j) = (∏_{i=N-d+1}^N (1-X^i)) * (∏_{i=N+d+1}^{2N} (1-X^i))!
    let d : ℕ := if N ≤ j then j - N else N - j
    have hd_le : d ≤ N := by dsimp only [d]; split_ifs <;> omega
    have hprod_id : qPoch N * qBinom (2 * N) j =
        (∏ i ∈ Finset.Ico (N - d) N, (1 - Polynomial.X ^ (i + 1))) *
        (∏ i ∈ Finset.Ico (N + d) (2 * N), (1 - Polynomial.X ^ (i + 1))) := by
      have hfac := qPoch_mul_qBinom (2 * N) j hj
      have hpair : qPoch j * qPoch (2 * N - j) = qPoch (N + d) * qPoch (N - d) := by
        dsimp only [d]
        split_ifs with h
        · rw [show N + (j - N) = j by omega, show N - (j - N) = 2 * N - j by omega]
        · rw [show N + (N - j) = 2 * N - j by omega, show N - (N - j) = j by omega, mul_comm]
      rw [hpair] at hfac
      have hsplit1 : qPoch N = qPoch (N - d) * ∏ i ∈ Finset.Ico (N - d) N, (1 - Polynomial.X ^ (i + 1)) := by
        unfold qPoch
        rw [← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le N d)]
      have hsplit2 : qPoch (2 * N) = qPoch (N + d) * ∏ i ∈ Finset.Ico (N + d) (2 * N), (1 - Polynomial.X ^ (i + 1)) := by
        unfold qPoch
        rw [← Finset.prod_range_mul_prod_Ico _ (by omega : N + d ≤ 2 * N)]
      have hne : qPoch (N + d) * qPoch (N - d) ≠ 0 := mul_ne_zero (qPoch_ne_zero _) (qPoch_ne_zero _)
      apply mul_left_cancel₀ hne
      calc qPoch (N + d) * qPoch (N - d) * (qPoch N * qBinom (2 * N) j)
          = qPoch N * (qPoch (N + d) * qPoch (N - d) * qBinom (2 * N) j) := by ring
        _ = qPoch N * qPoch (2 * N) := by rw [hfac]
        _ = (qPoch (N - d) * ∏ i ∈ Finset.Ico (N - d) N, (1 - Polynomial.X ^ (i + 1))) *
            (qPoch (N + d) * ∏ i ∈ Finset.Ico (N + d) (2 * N), (1 - Polynomial.X ^ (i + 1))) := by
              rw [hsplit1, hsplit2]
        _ = qPoch (N + d) * qPoch (N - d) *
            ((∏ i ∈ Finset.Ico (N - d) N, (1 - Polynomial.X ^ (i + 1))) *
             (∏ i ∈ Finset.Ico (N + d) (2 * N), (1 - Polynomial.X ^ (i + 1)))) := by ring
    -- Any product ∏_{i ∈ S} (1 - X^(i+1)) with ∀ i ∈ S, c ≤ i + 1 has X^c ∣ (P - 1)!
    have hprod_sub_one : ∀ (s : Finset ℕ) (c : ℕ), (∀ i ∈ s, c ≤ i + 1) →
        (Polynomial.X ^ c : ℤ[X]) ∣ (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : ℤ[X])) - 1 := by
      intro s c hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_ge : c ≤ a + 1 := hs a (Finset.mem_insert_self a s)
        have hs' : (Polynomial.X ^ c : ℤ[X]) ∣ (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : ℤ[X])) - 1 :=
          ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
        have hdecomp : (1 - Polynomial.X ^ (a + 1) : ℤ[X]) *
            (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : ℤ[X])) - 1 =
            ((∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : ℤ[X])) - 1) -
            Polynomial.X ^ (a + 1) * (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : ℤ[X])) := by ring
        rw [hdecomp]
        exact dvd_sub hs' (dvd_mul_of_dvd_left (pow_dvd_pow (Polynomial.X : ℤ[X]) ha_ge) _)
    -- Both Ico factors have minimum degree ≥ N - d + 1!
    have hdvd1 : (Polynomial.X : ℤ[X]) ^ (N - d + 1) ∣
        (∏ i ∈ Finset.Ico (N - d) N, (1 - Polynomial.X ^ (i + 1) : ℤ[X])) - 1 :=
      hprod_sub_one _ _ fun i hi => by rw [Finset.mem_Ico] at hi; omega
    have hdvd2 : (Polynomial.X : ℤ[X]) ^ (N - d + 1) ∣
        (∏ i ∈ Finset.Ico (N + d) (2 * N), (1 - Polynomial.X ^ (i + 1) : ℤ[X])) - 1 :=
      hprod_sub_one _ _ fun i hi => by rw [Finset.mem_Ico] at hi; omega
    have hdvd_prod : (Polynomial.X : ℤ[X]) ^ (N - d + 1) ∣ qPoch N * qBinom (2 * N) j - 1 := by
      rw [hprod_id]
      set A : ℤ[X] := ∏ i ∈ Finset.Ico (N - d) N, (1 - Polynomial.X ^ (i + 1) : ℤ[X])
      set B : ℤ[X] := ∏ i ∈ Finset.Ico (N + d) (2 * N), (1 - Polynomial.X ^ (i + 1) : ℤ[X])
      have : A * B - 1 = (A - 1) * B + (B - 1) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left hdvd1 B) hdvd2
    -- Multiply by X^(triShift N j): check N - d + 1 + triShift N j ≥ N ALWAYS!
    have hdeg_ge : N ≤ (N - d + 1) + triShift N j := by
      have htri := two_mul_triShift N j
      have hd_eq : (d : ℤ) = if N ≤ j then (j : ℤ) - N else (N : ℤ) - j := by
        dsimp only [d]
        split_ifs with h
        · zify [h]
        · have hjN : j ≤ N := by omega
          zify [hjN]
      -- Notice (N - j)(N - j + 1) ≥ 2 * (d - 1) ALWAYS since d*(d-1) ≥ 2*(d-1) for d ≥ 2 and for d ∈ {0, 1} it's ≥ 0!
      have hquad : 2 * ((d : ℤ) - 1) ≤ 2 * (triShift N j : ℤ) := by
        rw [htri]
        by_cases h : N ≤ j
        · rw [if_pos h] at hd_eq
          have h1 : ((N : ℤ) - j) * ((N : ℤ) - j + 1) = (d : ℤ) * (d - 1) := by
            rw [hd_eq]; ring
          rw [h1]
          have : ((d : ℤ) - 1) * ((d : ℤ) - 2) ≥ 0 := by
            rcases Nat.lt_or_ge d 2 with hlt | hge
            · interval_cases d <;> norm_num
            · nlinarith
          linarith
        · rw [if_neg h] at hd_eq
          have h1 : ((N : ℤ) - j) * ((N : ℤ) - j + 1) = (d : ℤ) * (d + 1) := by
            rw [hd_eq]
          rw [h1]
          nlinarith
      omega
    obtain ⟨Q, hQ⟩ := hdvd_prod
    have hdiff : qPoch N * qBinom (2 * N) j * Polynomial.X ^ (triShift N j) -
        Polynomial.X ^ (triShift N j) =
        Polynomial.X ^ ((N - d + 1) + triShift N j) * Q := by
      calc qPoch N * qBinom (2 * N) j * Polynomial.X ^ (triShift N j) - Polynomial.X ^ (triShift N j)
          = (qPoch N * qBinom (2 * N) j - 1) * Polynomial.X ^ (triShift N j) := by ring
        _ = (Polynomial.X ^ (N - d + 1) * Q) * Polynomial.X ^ (triShift N j) := by rw [hQ]
        _ = Polynomial.X ^ ((N - d + 1) + triShift N j) * Q := by rw [pow_add]; ring
    have h0 : (qPoch N * qBinom (2 * N) j * Polynomial.X ^ (triShift N j) -
        Polynomial.X ^ (triShift N j)).coeff m = 0 := by
      rw [hdiff, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  -- Combine LHS, hmul, and hterm_mod!
  rw [hLHS_mod, hmul, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hsum1 :
      (∑ j ∈ Finset.range (2 * N + 1),
        ((-1 : ℤ[X]) ^ N * qPoch N *
          (Polynomial.C (j : ℤ) * (-1 : ℤ[X]) ^ (j - 1) * qBinom (2 * N) j *
            Polynomial.X ^ (triShift N j))).coeff m) =
      ∑ j ∈ Finset.range (2 * N + 1),
        ((-1 : ℤ) ^ (N + (j - 1)) * (j : ℤ)) * (Polynomial.X ^ (triShift N j) : ℤ[X]).coeff m := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hre : (-1 : ℤ[X]) ^ N * qPoch N *
        (Polynomial.C (j : ℤ) * (-1 : ℤ[X]) ^ (j - 1) * qBinom (2 * N) j *
          Polynomial.X ^ (triShift N j)) =
        Polynomial.C ((-1 : ℤ) ^ (N + (j - 1)) * (j : ℤ)) *
          (qPoch N * qBinom (2 * N) j * Polynomial.X ^ (triShift N j)) := by
      rw [map_mul, map_pow, map_neg, map_one, pow_add]; ring
    rw [hre, Polynomial.coeff_C_mul, hterm_mod j (by omega)]
  rw [hsum1]
  -- Pair j = N - k and j = N + k + 1 (for k = 0..N-1); note j = 0 has coefficient 0!
  have hdrop0 :
      ∑ j ∈ Finset.range (2 * N + 1),
        ((-1 : ℤ) ^ (N + (j - 1)) * (j : ℤ)) * (Polynomial.X ^ (triShift N j) : ℤ[X]).coeff m =
      ∑ j ∈ Finset.range (2 * N),
        ((-1 : ℤ) ^ (N + j) * ((j + 1 : ℕ) : ℤ)) * (Polynomial.X ^ (triShift N (j + 1)) : ℤ[X]).coeff m := by
    rw [Finset.sum_range_succ']
    simp
  rw [hdrop0]
  -- Split range (2*N) into j < N (set k = N - 1 - j, so j + 1 = N - k) and N ≤ j (set k = j - N, so j + 1 = N + k + 1)!
  rw [show 2 * N = N + N by ring, Finset.sum_range_add, Polynomial.finsetSum_coeff]
  have hpart1' :
      ∑ j ∈ Finset.range N,
        ((-1 : ℤ) ^ (N + j) * ((j + 1 : ℕ) : ℤ)) * (Polynomial.X ^ (triShift N (j + 1)) : ℤ[X]).coeff m =
      ∑ k ∈ Finset.range N,
        (-((-1 : ℤ) ^ k) * ((N - k : ℕ) : ℤ)) * (Polynomial.X ^ (k * (k + 1) / 2) : ℤ[X]).coeff m := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hidx : N - 1 - k + 1 = N - k := by omega
    have htri : triShift N (N - k) = k * (k + 1) / 2 := by
      unfold triShift
      rw [if_pos (Nat.sub_le N k), show N - (N - k) = k by omega]
    have hsign : (-1 : ℤ) ^ (N + (N - 1 - k)) = -((-1 : ℤ) ^ k) := by
      have hev : Even (N + (N - 1 - k) + k + 1) := ⟨N, by omega⟩
      have h1 : (-1 : ℤ) ^ (N + (N - 1 - k)) * (-1 : ℤ) ^ (k + 1) = 1 := by
        rw [← pow_add, show N + (N - 1 - k) + (k + 1) = N + (N - 1 - k) + k + 1 by omega]
        exact hev.neg_one_pow
      rw [pow_succ, mul_neg_one] at h1
      have h2 : (-1 : ℤ) ^ (N + (N - 1 - k)) * (-1 : ℤ) ^ k = -1 := by linarith
      calc (-1 : ℤ) ^ (N + (N - 1 - k))
          = ((-1 : ℤ) ^ (N + (N - 1 - k)) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by
            rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        _ = -((-1 : ℤ) ^ k) := by rw [h2]; ring
    rw [hidx, htri, hsign]
  have hpart2 :
      ∑ k ∈ Finset.range N,
        ((-1 : ℤ) ^ (N + (N + k)) * ((N + k + 1 : ℕ) : ℤ)) *
          (Polynomial.X ^ (triShift N (N + k + 1)) : ℤ[X]).coeff m =
      ∑ k ∈ Finset.range N,
        ((-1 : ℤ) ^ k * ((N + k + 1 : ℕ) : ℤ)) * (Polynomial.X ^ (k * (k + 1) / 2) : ℤ[X]).coeff m := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have htri : triShift N (N + k + 1) = k * (k + 1) / 2 := by
      unfold triShift
      rw [if_neg (by omega), show N + k + 1 - N = k + 1 by omega, show k + 1 - 1 = k by omega,
        mul_comm]
    have hsign : (-1 : ℤ) ^ (N + (N + k)) = (-1 : ℤ) ^ k := by
      rw [show N + (N + k) = 2 * N + k by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [htri, hsign]
  rw [hpart1', hpart2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_C_mul]
  have hsub : ((N + k + 1 : ℕ) : ℤ) - ((N - k : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by
    zify [hk.le]; ring
  calc -((-1 : ℤ) ^ k) * ((N - k : ℕ) : ℤ) * (Polynomial.X ^ (k * (k + 1) / 2) : ℤ[X]).coeff m +
        (-1 : ℤ) ^ k * ((N + k + 1 : ℕ) : ℤ) * (Polynomial.X ^ (k * (k + 1) / 2) : ℤ[X]).coeff m
      = (-1 : ℤ) ^ k * (((N + k + 1 : ℕ) : ℤ) - ((N - k : ℕ) : ℤ)) *
          (Polynomial.X ^ (k * (k + 1) / 2) : ℤ[X]).coeff m := by ring
    _ = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) * (Polynomial.X ^ (k * (k + 1) / 2) : ℤ[X]).coeff m := by
        rw [hsub]

/-! ### Part 2: Verbatim `RamanujanTau.Δ`, `τ`, Exact Base Values, and Unconditional Odd-Square Theorem -/

/-- Verbatim `RamanujanTau.Δ` from `FormalConjectures/Wikipedia/RamanujanTau.lean`. -/
noncomputable def Δ : PowerSeries ℤ := PowerSeries.X * ∏' (n : ℕ+), (1 - PowerSeries.X ^ (n : ℕ)) ^ 24

/-- Verbatim `RamanujanTau.τ` from `FormalConjectures/Wikipedia/RamanujanTau.lean`. -/
noncomputable def τ (n : ℕ) : ℤ := PowerSeries.coeff n Δ

lemma multipliable_cube : Multipliable fun n : ℕ+ => ((1 - PowerSeries.X ^ (n : ℕ)) ^ 3 : PowerSeries ℤ) :=
  multipliable_pnat_iff_multipliable_succ (f := fun n : ℕ => ((1 - PowerSeries.X ^ n) ^ 3 : PowerSeries ℤ))
    |>.mpr ((multipliable_one_sub_X_pow ℤ).pow 3)

lemma multipliable_Δ : Multipliable fun n : ℕ+ => ((1 - PowerSeries.X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ) :=
  multipliable_pnat_iff_multipliable_succ (f := fun n : ℕ => ((1 - PowerSeries.X ^ n) ^ 24 : PowerSeries ℤ))
    |>.mpr ((multipliable_one_sub_X_pow ℤ).pow 24)

/-- Truncation lemma: multiplying a formal power series by `(1 - X^k)^e` with `k > m` does NOT
change its `m`-th coefficient! -/
private lemma coeff_mul_one_sub_X_pow_pow_of_lt {R : Type*} [CommRing R]
    (f : PowerSeries R) {m k : ℕ} (e : ℕ) (hmk : m < k) :
    PowerSeries.coeff m (f * (1 - PowerSeries.X ^ k) ^ e) = PowerSeries.coeff m f := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, ih]
    have h0 : PowerSeries.coeff m (f * (1 - PowerSeries.X ^ k) ^ e * PowerSeries.X ^ k) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']
      exact if_neg (by omega)
    rw [h0, sub_zero]

/-- Finite product truncation for `∏' n : ℕ+, (1 - X^n)^e`: for any `m < N`, the `m`-th coefficient
of the infinite product equals the `m`-th coefficient of the finite product `∏_{n=1}^N (1 - X^n)^e`! -/
private lemma coeff_tprod_one_sub_X_pow_pow {e m N : ℕ} (hmN : m < N)
    (hmult : Multipliable fun n : ℕ+ => ((1 - PowerSeries.X ^ (n : ℕ)) ^ e : PowerSeries ℤ)) :
    PowerSeries.coeff m (∏' n : ℕ+, ((1 - PowerSeries.X ^ (n : ℕ)) ^ e : PowerSeries ℤ)) =
      ((qPoch N) ^ e).coeff m := by
  obtain ⟨s₀, hs₀⟩ := by
    simpa using ((PowerSeries.WithPiTopology.continuous_coeff ℤ m).tendsto _).comp hmult.hasProd
  -- Build Finset s_N = {1, ..., N} ⊆ ℕ+
  let mkPNat : ℕ → ℕ+ := fun k => ⟨k + 1, Nat.succ_pos k⟩
  let sN : Finset ℕ+ := (Finset.range N).image mkPNat
  let s : Finset ℕ+ := s₀ ∪ sN
  have hs_eq : PowerSeries.coeff m (∏' n : ℕ+, ((1 - PowerSeries.X ^ (n : ℕ)) ^ e : PowerSeries ℤ)) =
      PowerSeries.coeff m (∏ n ∈ s, ((1 - PowerSeries.X ^ (n : ℕ)) ^ e : PowerSeries ℤ)) :=
    (hs₀ s Finset.subset_union_left).symm
  rw [hs_eq]
  -- Split s = sN ∪ (s \ sN); every n ∈ s \ sN has (n : ℕ) > N > m!
  have hsplit : s = sN ∪ (s \ sN) := (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hdrop : ∀ t : Finset ℕ+, (∀ n ∈ t, m < (n : ℕ)) →
      ∀ f : PowerSeries ℤ,
      PowerSeries.coeff m (f * ∏ n ∈ t, ((1 - PowerSeries.X ^ (n : ℕ)) ^ e : PowerSeries ℤ)) =
        PowerSeries.coeff m f := by
    intro t ht f
    induction t using Finset.induction_on generalizing f with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, ← mul_assoc, ih (fun n hn => ht n (Finset.mem_insert_of_mem hn))]
      exact coeff_mul_one_sub_X_pow_pow_of_lt f e (ht a (Finset.mem_insert_self a t))
  rw [hdrop (s \ sN) (fun n hn => by
    rw [Finset.mem_sdiff] at hn
    by_contra hle
    have hpos : 0 < (n : ℕ) := n.2
    have hlt : (n : ℕ) - 1 < N := by omega
    apply hn.2
    rw [Finset.mem_image]
    refine ⟨(n : ℕ) - 1, Finset.mem_range.mpr hlt, ?_⟩
    apply Subtype.ext
    change (n : ℕ) - 1 + 1 = (n : ℕ)
    omega)]
  -- Identify ∏ n ∈ sN, (1 - X^n)^e with ((qPoch N)^e : PowerSeries ℤ)!
  have hsN_prod :
      ∏ n ∈ sN, ((1 - PowerSeries.X ^ (n : ℕ)) ^ e : PowerSeries ℤ) =
        (((qPoch N) ^ e : ℤ[X]) : PowerSeries ℤ) := by
    rw [Finset.prod_pow, Polynomial.coe_pow]
    congr 1
    have hcoe_qPoch : ∀ M : ℕ, ((qPoch M : ℤ[X]) : PowerSeries ℤ) =
        ∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℤ) := by
      intro M
      induction M with
      | zero => simp [qPoch]
      | succ M ih =>
        rw [qPoch_succ, Finset.prod_range_succ, Polynomial.coe_mul, ih]
        simp
    rw [hcoe_qPoch N]
    dsimp only [sN]
    rw [Finset.prod_image]
    · rfl
    · intro a _ b _ hab
      have := congrArg (fun x : ℕ+ => (x : ℕ)) hab
      change a + 1 = b + 1 at this
      omega
  rw [hsN_prod, Polynomial.coeff_coe]

/-- **Full Exact Integer Jacobi Cube Identity in `PowerSeries ℤ`:**
For EVERY `m : ℕ`:
`coeff m (∏' n : ℕ+, (1 - X^n)^3) = ∑ k ∈ range (m + 1), if k*(k+1)/2 = m then (-1)^k * (2k+1) else 0`. -/
theorem jacobi_cube_identity_coeff (m : ℕ) :
    PowerSeries.coeff m (∏' n : ℕ+, ((1 - PowerSeries.X ^ (n : ℕ)) ^ 3 : PowerSeries ℤ)) =
      ∑ k ∈ Finset.range (m + 1),
        if k * (k + 1) / 2 = m then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0 := by
  rw [coeff_tprod_one_sub_X_pow_pow (Nat.lt_succ_self m) multipliable_cube,
    jacobi_cube_poly_coeff (m + 1) m (Nat.lt_succ_self m), Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : k * (k + 1) / 2 = m
  · rw [if_pos h.symm, if_pos h, mul_one]
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

/-- **Exact Base Values of Ramanujan's `τ`-Function (`τ 0 = 0`, `τ 1 = 1`, `τ 2 = -24`, `τ 3 = 252`):** -/
theorem τ_zero : τ 0 = 0 := by simp [τ, Δ]

private lemma coeff_one_sub_X_pow24 (k : ℕ) (hk : k ≤ 24) :
    ((1 - Polynomial.X : ℤ[X]) ^ 24).coeff k = (-1 : ℤ) ^ k * ((24 : ℕ).choose k : ℤ) := by
  rw [sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · have : (-Polynomial.X : ℤ[X]) ^ k * (1 : ℤ[X]) ^ (24 - k) * ((24 : ℕ).choose k : ℤ[X]) =
        Polynomial.C ((-1 : ℤ) ^ k * ((24 : ℕ).choose k : ℤ)) * Polynomial.X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one, map_mul, map_pow, map_neg, map_one,
        map_natCast]; ring
    rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro r _ hrk
    have : (-Polynomial.X : ℤ[X]) ^ r * (1 : ℤ[X]) ^ (24 - r) * ((24 : ℕ).choose r : ℤ[X]) =
        Polynomial.C ((-1 : ℤ) ^ r * ((24 : ℕ).choose r : ℤ)) * Polynomial.X ^ r := by
      rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one, map_mul, map_pow, map_neg, map_one,
        map_natCast]; ring
    rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hrk), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma coeff_one_sub_X2_pow24_zero : ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 0 = 1 := by
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma coeff_one_sub_X2_pow24_one : ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 1 = 0 := by
  rw [sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun r _ => ?_
  have : (-Polynomial.X ^ 2 : ℤ[X]) ^ r * (1 : ℤ[X]) ^ (24 - r) * ((24 : ℕ).choose r : ℤ[X]) =
      Polynomial.C ((-1 : ℤ) ^ r * ((24 : ℕ).choose r : ℤ)) * Polynomial.X ^ (2 * r) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, one_pow, mul_one, map_mul, map_pow, map_neg,
      map_one, map_natCast]; ring
  rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

private lemma coeff_one_sub_X2_pow24_two : ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 2 = -24 := by
  rw [sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
  · have : (-Polynomial.X ^ 2 : ℤ[X]) ^ 1 * (1 : ℤ[X]) ^ (24 - 1) * ((24 : ℕ).choose 1 : ℤ[X]) =
        Polynomial.C (-24 : ℤ) * Polynomial.X ^ 2 := by
      simp [map_neg, map_ofNat]; ring
    rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro r _ hr1
    have : (-Polynomial.X ^ 2 : ℤ[X]) ^ r * (1 : ℤ[X]) ^ (24 - r) * ((24 : ℕ).choose r : ℤ[X]) =
        Polynomial.C ((-1 : ℤ) ^ r * ((24 : ℕ).choose r : ℤ)) * Polynomial.X ^ (2 * r) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, one_pow, mul_one, map_mul, map_pow, map_neg,
        map_one, map_natCast]; ring
    rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h

theorem τ_one : τ 1 = 1 := by
  have h := coeff_tprod_one_sub_X_pow_pow (N := 1) (m := 0) (by omega) multipliable_Δ
  change PowerSeries.coeff (0 + 1) Δ = 1
  rw [Δ, PowerSeries.coeff_succ_X_mul, h]
  have hq : qPoch 1 = 1 - Polynomial.X := by simp [qPoch]
  rw [hq, Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem τ_two : τ 2 = -24 := by
  have h := coeff_tprod_one_sub_X_pow_pow (N := 2) (m := 1) (by omega) multipliable_Δ
  change PowerSeries.coeff (1 + 1) Δ = -24
  rw [Δ, PowerSeries.coeff_succ_X_mul, h]
  have hq : qPoch 2 = (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) := by
    simp [qPoch, Finset.prod_range_succ]
  rw [hq, mul_pow, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  change ((1 - Polynomial.X : ℤ[X]) ^ 24).coeff 0 * ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 1 +
      ((1 - Polynomial.X : ℤ[X]) ^ 24).coeff 1 * ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 0 = -24
  rw [coeff_one_sub_X_pow24 0 (by decide), coeff_one_sub_X_pow24 1 (by decide),
    coeff_one_sub_X2_pow24_zero, coeff_one_sub_X2_pow24_one]
  decide

theorem τ_three : τ 3 = 252 := by
  have h := coeff_tprod_one_sub_X_pow_pow (N := 3) (m := 2) (by omega) multipliable_Δ
  change PowerSeries.coeff (2 + 1) Δ = 252
  rw [Δ, PowerSeries.coeff_succ_X_mul, h]
  have hq : qPoch 3 = (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) * (1 - Polynomial.X ^ 3) := by
    simp [qPoch, Finset.prod_range_succ]
  have hdrop : (((1 - Polynomial.X : ℤ[X]) * (1 - Polynomial.X ^ 2) * (1 - Polynomial.X ^ 3)) ^ 24).coeff 2 =
      (((1 - Polynomial.X : ℤ[X]) ^ 24) * ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24)).coeff 2 := by
    rw [mul_pow, mul_pow, ← Polynomial.coeff_coe, ← Polynomial.coeff_coe,
      Polynomial.coe_mul, Polynomial.coe_pow]
    have hc := coeff_mul_one_sub_X_pow_pow_of_lt
      ((((1 - Polynomial.X : ℤ[X]) ^ 24 * (1 - Polynomial.X ^ 2) ^ 24 : ℤ[X]) : PowerSeries ℤ))
      24 (by decide : 2 < 3)
    simpa [Polynomial.coe_mul, Polynomial.coe_pow] using hc
  rw [hq, hdrop, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  change ((1 - Polynomial.X : ℤ[X]) ^ 24).coeff 0 * ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 2 +
      (((1 - Polynomial.X : ℤ[X]) ^ 24).coeff 1 * ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 1 +
       ((1 - Polynomial.X : ℤ[X]) ^ 24).coeff 2 * ((1 - Polynomial.X ^ 2 : ℤ[X]) ^ 24).coeff 0) = 252
  rw [coeff_one_sub_X_pow24 0 (by decide), coeff_one_sub_X_pow24 1 (by decide),
    coeff_one_sub_X_pow24 2 (by decide), coeff_one_sub_X2_pow24_zero,
    coeff_one_sub_X2_pow24_one, coeff_one_sub_X2_pow24_two]
  decide

/-- **Unconditional Parity Theorem directly on `RamanujanTau.τ`:**
For EVERY `n : ℕ`, `Odd (τ n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2`! -/
theorem ramanujan_tau_odd_iff_odd_sq (n : ℕ) :
    Odd (τ n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2 := by
  cases n with
  | zero =>
    rw [τ_zero]
    constructor
    · intro h; simp at h
    · rintro ⟨k, hk⟩
      have : 0 < (2 * k + 1) ^ 2 := by positivity
      omega
  | succ m =>
    -- Reduce (qPoch (m + 1))^24 mod 2: in (ZMod 2)[X], (qPoch N)^24 = ((qPoch N)^8)^3 = ((qPoch N).comp (X^8))^3!
    have hτ : τ (m + 1) = ((qPoch (m + 1)) ^ 24).coeff m := by
      simp only [τ, Δ, PowerSeries.coeff_succ_X_mul]
      exact coeff_tprod_one_sub_X_pow_pow (Nat.lt_succ_self m) multipliable_Δ
    let red : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hred_odd : ∀ z : ℤ, Odd z ↔ red z = 1 := by
      intro z
      constructor
      · rintro ⟨k, rfl⟩
        simp only [red, map_add, map_mul, map_ofNat, map_one, h2z, zero_mul, zero_add]
      · intro h
        rcases Int.even_or_odd z with ⟨k, rfl⟩ | hodd
        · exfalso
          have : red (k + k) = 0 := by
            rw [← two_mul]
            simp only [red, map_mul, map_ofNat, h2z, zero_mul]
          rw [this] at h; exact zero_ne_one h
        · exact hodd
    rw [hred_odd, hτ]
    have hmap24 : Polynomial.map red ((qPoch (m + 1)) ^ 24) =
        (Polynomial.map red ((qPoch (m + 1)) ^ 3)).comp (Polynomial.X ^ 8) := by
      rw [Polynomial.map_pow, Polynomial.map_pow, show (24 : ℕ) = 8 * 3 by rfl, pow_mul,
        Polynomial.pow_comp]
      congr 1
      -- Prove in (ZMod 2)[X]: for ANY polynomial P, P ^ 8 = P.comp (X ^ 8)!
      have hpow8 : ∀ P : (ZMod 2)[X], P ^ 8 = P.comp (Polynomial.X ^ 8) := by
        intro P
        have hpow2 : ∀ Q : (ZMod 2)[X], Q ^ 2 = Q.comp (Polynomial.X ^ 2) := by
          intro Q
          induction Q using Polynomial.induction_on' with
          | add p q ihp ihq =>
            rw [add_pow_char, ihp, ihq, Polynomial.add_comp]
          | monomial k a =>
            have ha : a ^ 2 = a := by fin_cases a <;> rfl
            rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← Polynomial.C_pow, ← pow_mul,
              mul_comm k 2, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
              Polynomial.X_comp, ← pow_mul, ha]
        calc P ^ 8 = ((P ^ 2) ^ 2) ^ 2 := by ring
          _ = ((P.comp (Polynomial.X ^ 2)).comp (Polynomial.X ^ 2)).comp (Polynomial.X ^ 2) := by
            rw [hpow2, hpow2, hpow2]
          _ = P.comp (Polynomial.X ^ 8) := by
            rw [Polynomial.comp_assoc, Polynomial.comp_assoc]
            simp only [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
      exact hpow8 _
    have hcoeff_mod : red (((qPoch (m + 1)) ^ 24).coeff m) =
        ((Polynomial.map red ((qPoch (m + 1)) ^ 3)).comp (Polynomial.X ^ 8)).coeff m := by
      rw [← Polynomial.coeff_map, hmap24]
    -- Coefficient of F.comp (X^8) at m is (if 8 ∣ m then F.coeff (m / 8) else 0)!
    have hcoeff_comp8 : ∀ F : (ZMod 2)[X],
        (F.comp (Polynomial.X ^ 8)).coeff m = if 8 ∣ m then F.coeff (m / 8) else 0 := by
      intro F
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      by_cases h8 : 8 ∣ m
      · rw [if_pos h8]
        obtain ⟨q, rfl⟩ := h8
        rw [Nat.mul_div_cancel_left q (by decide : 0 < 8)]
        by_cases hq : q ∈ F.support
        · rw [Finset.sum_eq_single q]
          · rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
          · intro k _ hkq
            rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (by omega), mul_zero]
          · intro h; exact absurd hq h
        · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hq]
          intro k hk
          have hkq : k ≠ q := fun h => hq (h ▸ hk)
          rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            if_neg (by omega), mul_zero]
      · rw [if_neg h8]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : m ≠ 8 * k := fun h => h8 ⟨k, h⟩
        rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    rw [hcoeff_mod, hcoeff_comp8]
    by_cases h8 : 8 ∣ m
    · rw [if_pos h8, Polynomial.coeff_map]
      obtain ⟨q, rfl⟩ := h8
      rw [Nat.mul_div_cancel_left q (by decide : 0 < 8)]
      have hqlt : q < 8 * q + 1 := by omega
      rw [jacobi_cube_poly_coeff (8 * q + 1) q hqlt, Polynomial.finsetSum_coeff, map_sum]
      -- Each k has at most ONE k with k * (k + 1) / 2 = q (since k ↦ k*(k+1)/2 is strictly increasing!)
      have htri_inj : ∀ a b : ℕ, a * (a + 1) / 2 = b * (b + 1) / 2 → a = b := by
        intro a b hab
        have ha : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
        have hb : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
        have hmul : a * (a + 1) = b * (b + 1) := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      constructor
      · intro hsum
        have hex : ∃ k ∈ Finset.range (8 * q + 1), k * (k + 1) / 2 = q := by
          by_contra hall
          push Not at hall
          have h0 : ∑ k ∈ Finset.range (8 * q + 1),
              red ((Polynomial.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) *
                Polynomial.X ^ (k * (k + 1) / 2)).coeff q) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm (hall k hk)),
              mul_zero, map_zero]
          rw [h0] at hsum; exact zero_ne_one hsum
        obtain ⟨k, _, hk⟩ := hex
        refine ⟨k, ?_⟩
        have h2q : 2 * q = k * (k + 1) := by
          rw [← hk]
          exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
        linarith
      · rintro ⟨k, hk⟩
        have h2q : k * (k + 1) = 2 * q := by nlinarith
        have hqeq : k * (k + 1) / 2 = q := by omega
        have hklt : k < 8 * q + 1 := by nlinarith
        rw [Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos hqeq.symm, mul_one]
          simp only [red, map_mul, map_pow, map_neg, map_one, map_add, map_ofNat]
          have hneg1 : (-1 : ZMod 2) = 1 := by decide
          have h20 : (2 : ZMod 2) = 0 := by decide
          rw [hneg1, one_pow, one_mul, h20, zero_mul, zero_add]
        · intro j _ hjk
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            if_neg (fun h => hjk (htri_inj j k (h.symm.trans hqeq.symm))), mul_zero, map_zero]
        · intro h; exact absurd (Finset.mem_range.mpr hklt) h
    · rw [if_neg h8]
      constructor
      · intro h; exact absurd h zero_ne_one
      · rintro ⟨k, hk⟩
        exfalso
        apply h8
        have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
        obtain ⟨t, ht⟩ := hev
        refine ⟨t, ?_⟩
        nlinarith

/-- **Unconditional Infinite Non-Vanishing Subclass of Lehmer's Conjecture:**
For EVERY `k : ℕ`, `τ ((2 * k + 1) ^ 2) ≠ 0`! -/
theorem ramanujan_tau_ne_zero_of_odd_sq (k : ℕ) : τ ((2 * k + 1) ^ 2) ≠ 0 := by
  intro h0
  have hodd : Odd (τ ((2 * k + 1) ^ 2)) :=
    (ramanujan_tau_odd_iff_odd_sq _).mpr ⟨k, rfl⟩
  rw [h0] at hodd
  simp at hodd

/-! ### Part 3: Unconditional Lehmer (1947) Prime-Reduction Theorem (NO Deligne Bound!) -/

/-- Hecke multiplicativity & prime-power recurrence for weight-12 normalized eigenforms. -/
structure IsHeckeWeight12 (f : ℕ → ℤ) : Prop where
  map_one : f 1 = 1
  map_mul_coprime : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n
  prime_pow_rec : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
    f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - (p : ℤ) ^ 11 * f (p ^ k)

/-- **Regime 1 (`T^2 ≥ 4 p^{11}`):** Pure integer induction showing `u_k ≠ 0` for all `k`. -/
private lemma hecke_rec_ne_zero_of_ge {T P : ℤ} {u : ℕ → ℤ}
    (hu0 : u 0 = 1) (hu1 : u 1 = T)
    (hrec : ∀ k, u (k + 2) = T * u (k + 1) - P * u k)
    (hT : T ≠ 0) (hdisc : 4 * P ≤ T ^ 2) : ∀ k, u k ≠ 0 := by
  -- Work with signed sequence a k = s^k * u k where s = if 0 < T then 1 else -1, so s * T = |T| > 0!
  let s : ℤ := if 0 < T then 1 else -1
  have hs2 : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsT : s * T = |T| := by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hT)]; ring
  have hTpos : 0 < |T| := abs_pos.mpr hT
  have hdisc' : 4 * P ≤ |T| ^ 2 := by rwa [sq_abs]
  let a : ℕ → ℤ := fun k => s ^ k * u k
  have ha_rec : ∀ k, a (k + 2) = |T| * a (k + 1) - P * a k := by
    intro k
    dsimp only [a]
    rw [hrec k]
    calc s ^ (k + 2) * (T * u (k + 1) - P * u k)
        = (s * T) * (s ^ (k + 1) * u (k + 1)) - P * (s ^ 2 * (s ^ k * u k)) := by ring
      _ = |T| * (s ^ (k + 1) * u (k + 1)) - P * (s ^ k * u k) := by rw [hsT, hs2, one_mul]
  have hstep : ∀ k, 0 < a k ∧ |T| * a k ≤ 2 * a (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [a, hu0], ?_⟩
      change |T| * (s ^ 0 * u 0) ≤ 2 * (s ^ 1 * u 1)
      rw [pow_zero, one_mul, hu0, mul_one, pow_one, hu1, hsT]
      linarith
    | succ k ih =>
      obtain ⟨hak, hle⟩ := ih
      have hak1 : 0 < a (k + 1) := by nlinarith
      refine ⟨hak1, ?_⟩
      rw [ha_rec k]
      have h4Pa : 4 * P * a k ≤ |T| ^ 2 * a k := mul_le_mul_of_nonneg_right hdisc' hak.le
      have h2Ta : |T| ^ 2 * a k ≤ 2 * |T| * a (k + 1) := by nlinarith
      linarith
  intro k h0
  have hpos := (hstep k).1
  dsimp only [a] at hpos
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Regime 2 (`0 < T^2 < 4 p^{11}`):** Trigonometric Chebyshev evaluation + algebraic integrality
forces `T^2 ∈ {p^{11}, 2 p^{11}, 3 p^{11}}` whenever `u_k = 0`! -/
private lemma hecke_rec_zero_forces_dvd {T P : ℤ} {u : ℕ → ℤ}
    (hu0 : u 0 = 1) (hu1 : u 1 = T)
    (hrec : ∀ k, u (k + 2) = T * u (k + 1) - P * u k)
    (hP : 0 < P) (hT : T ≠ 0) (hlt : T ^ 2 < 4 * P)
    {k : ℕ} (huk : u k = 0) :
    P ∣ T ^ 2 := by
  -- Set r = √P > 0, c = T / (2r) ∈ (-1, 1), θ = arccos c ∈ (0, π), so sin θ > 0!
  let r : ℝ := Real.sqrt (P : ℝ)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Int.cast_pos.mpr hP
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hP_pos
  have hr_sq : r ^ 2 = (P : ℝ) := Real.sq_sqrt hP_pos.le
  let c : ℝ := (T : ℝ) / (2 * r)
  have hc_sq_lt : c ^ 2 < 1 := by
    have hltR : (T : ℝ) ^ 2 < 4 * (P : ℝ) := by exact_mod_cast hlt
    have h4r2 : (2 * r) ^ 2 = 4 * (P : ℝ) := by rw [mul_pow, hr_sq]; ring
    dsimp only [c]
    rw [div_pow, div_lt_one (by positivity)]
    linarith
  have hc_lo : -1 < c := by nlinarith
  have hc_hi : c < 1 := by nlinarith
  let θ : ℝ := Real.arccos c
  have hcos : Real.cos θ = c := Real.cos_arccos hc_lo.le hc_hi.le
  have hsin_pos : 0 < Real.sin θ := by
    rw [Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith)
  -- Prove by strong induction: (u n : ℝ) * sin θ = r^n * sin((n + 1) * θ)!
  have htrig : ∀ n : ℕ, (u n : ℝ) * Real.sin θ = r ^ n * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · simp [hu0]
      · change (u 1 : ℝ) * Real.sin θ = r ^ 1 * Real.sin (((1 + 1 : ℕ) : ℝ) * θ)
        rw [hu1, pow_one]
        push_cast
        rw [show (2 : ℝ) * θ = θ + θ by ring, Real.sin_add, hcos]
        dsimp only [c]
        field_simp [hr_pos.ne']
        ring
      · rw [hrec m]
        push_cast
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have hT_eq : (T : ℝ) = 2 * r * Real.cos θ := by
          rw [hcos]; dsimp only [c]; field_simp [hr_pos.ne']
        have hsum_sin : Real.sin (((m + 3 : ℕ) : ℝ) * θ) + Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
            2 * Real.cos θ * Real.sin (((m + 2 : ℕ) : ℝ) * θ) := by
          have h1 : (((m + 3 : ℕ) : ℝ) * θ) = (((m + 2 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
          have h2 : (((m + 1 : ℕ) : ℝ) * θ) = (((m + 2 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
          rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
        have hsin_step : 2 * Real.cos θ * Real.sin (((m + 2 : ℕ) : ℝ) * θ) -
            Real.sin (((m + 1 : ℕ) : ℝ) * θ) = Real.sin (((m + 3 : ℕ) : ℝ) * θ) := by linarith
        calc ((T : ℝ) * (u (m + 1) : ℝ) - (P : ℝ) * (u m : ℝ)) * Real.sin θ
            = (2 * r * Real.cos θ) * ((u (m + 1) : ℝ) * Real.sin θ) -
              r ^ 2 * ((u m : ℝ) * Real.sin θ) := by rw [← hT_eq, hr_sq]; ring
          _ = (2 * r * Real.cos θ) * (r ^ (m + 1) * Real.sin (((m + 2 : ℕ) : ℝ) * θ)) -
              r ^ 2 * (r ^ m * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) := by rw [ih1, ih0]
          _ = r ^ (m + 2) * (2 * Real.cos θ * Real.sin (((m + 2 : ℕ) : ℝ) * θ) -
              Real.sin (((m + 1 : ℕ) : ℝ) * θ)) := by ring
          _ = r ^ (m + 2) * Real.sin (((m + 3 : ℕ) : ℝ) * θ) := by rw [hsin_step]
          _ = r ^ (m + 1 + 1) * Real.sin (((m : ℝ) + 1 + 1 + 1) * θ) := by
              congr 1; congr 1; push_cast; ring
  -- Since u k = 0 and sin θ > 0, r^k > 0, we have sin((k + 1) * θ) = 0!
  have hsin_zero : Real.sin (((k + 1 : ℕ) : ℝ) * θ) = 0 := by
    have hk := htrig k
    rw [huk, Int.cast_zero, zero_mul] at hk
    exact (mul_eq_zero.mp hk.symm).resolve_left (pow_ne_zero k hr_pos.ne')
  -- Thus ζ := exp(I * θ) satisfies ζ^(2*(k+1)) = 1, hence ζ and ζ⁻¹ are algebraic integers over ℤ!
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_pow : ζ ^ (2 * (k + 1)) = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : ((2 * (k + 1) : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
        ((2 * (((k + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I]
    have hcos2 : Real.cos (2 * (((k + 1 : ℕ) : ℝ) * θ)) = 1 := by
      rw [Real.cos_two_mul', hsin_zero, zero_pow two_ne_zero, sub_zero]
      have h1 := Real.sin_sq_add_cos_sq (((k + 1 : ℕ) : ℝ) * θ)
      rw [hsin_zero, zero_pow two_ne_zero, zero_add] at h1
      exact h1
    have hsin2 : Real.sin (2 * (((k + 1 : ℕ) : ℝ) * θ)) = 0 := by
      rw [Real.sin_two_mul, hsin_zero]; ring
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
    simp
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ (2 * (k + 1)) - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζ_pow]⟩
  let ζinv : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  have hζinv_pow : ζinv ^ (2 * (k + 1)) = 1 := by
    dsimp only [ζinv]
    rw [← Complex.exp_nat_mul, mul_neg, Complex.exp_neg]
    have : Complex.exp (((2 * (k + 1) : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) = 1 := by
      simpa [ζ, ← Complex.exp_nat_mul] using hζ_pow
    rw [this, inv_one]
  have hζinv_int : IsIntegral ℤ ζinv :=
    ⟨Polynomial.X ^ (2 * (k + 1)) - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζinv_pow]⟩
  -- (ζ + ζ⁻¹)^2 = (2 cos θ)^2 = (T^2 / P : ℚ) in ℂ!
  have hsum_eq : (ζ + ζinv) ^ 2 = (((T ^ 2 : ℤ) : ℚ) / (P : ℚ) : ℂ) := by
    have h2cos : ζ + ζinv = ((2 * c : ℝ) : ℂ) := by
      dsimp only [ζ, ζinv]
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← neg_mul,
        show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by simp, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, hcos]
      push_cast; ring
    rw [h2cos]
    have hR : (2 * c) ^ 2 = (T : ℝ) ^ 2 / (P : ℝ) := by
      dsimp only [c]
      field_simp [hr_pos.ne']
      rw [hr_sq]
    have hQ : (((T ^ 2 : ℤ) : ℚ) / (P : ℚ) : ℂ) = (((T : ℝ) ^ 2 / (P : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hQ, ← hR]; push_cast; rfl
  have hq_int_C : IsIntegral ℤ ((((T ^ 2 : ℤ) : ℚ) / (P : ℚ) : ℚ) : ℂ) := by
    have h := IsIntegral.pow (IsIntegral.add hζ_int hζinv_int) 2
    simpa [hsum_eq] using h
  -- Pull back integrality from ℂ to ℚ (since ℚ →+* ℂ is injective)!
  have hq_int_Q : IsIntegral ℤ (((T ^ 2 : ℤ) : ℚ) / (P : ℚ)) := by
    obtain ⟨p, hpmonic, hpeval⟩ := hq_int_C
    refine ⟨p, hpmonic, ?_⟩
    have hinj : Function.Injective (algebraMap ℚ ℂ) := Rat.cast_injective
    apply hinj
    rw [map_zero, ← Polynomial.aeval_def]
    have hcomp : Polynomial.aeval ((((T ^ 2 : ℤ) : ℚ) / (P : ℚ) : ℚ) : ℂ) p =
        algebraMap ℚ ℂ (Polynomial.aeval (((T ^ 2 : ℤ) : ℚ) / (P : ℚ)) p) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      rfl
    rw [← hcomp, Polynomial.aeval_def]
    exact hpeval
  -- Self-contained Rational Root Theorem: every `q : ℚ` integral over `ℤ` is an integer!
  have int_of_isIntegral_rat : ∀ q : ℚ, IsIntegral ℤ q → ∃ m : ℤ, (m : ℚ) = q := by
    intro q ⟨p, hpmonic, hpeval⟩
    set d := p.natDegree
    set a : ℤ := q.num
    set b : ℕ := q.den
    have hq_eq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
    have hden_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr q.den_pos
    have hmul0 : (b : ℚ) ^ d * Polynomial.eval₂ (algebraMap ℤ ℚ) q p = 0 := by
      rw [hpeval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul0
    have hterm_int : ∀ i ∈ Finset.range (d + 1),
        (b : ℚ) ^ d * ((algebraMap ℤ ℚ) (p.coeff i) * q ^ i) =
        ((p.coeff i * a ^ i * (b : ℤ) ^ (d - i) : ℤ) : ℚ) := by
      intro i hi
      have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hq_eq, div_pow, eq_intCast]
      have hsplit : (b : ℚ) ^ d = (b : ℚ) ^ i * (b : ℚ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hile]
      rw [hsplit]
      push_cast
      field_simp [hden_pos.ne']
    have hsumZ : (∑ i ∈ Finset.range (d + 1), p.coeff i * a ^ i * (b : ℤ) ^ (d - i)) = 0 := by
      have hQ : ((∑ i ∈ Finset.range (d + 1), p.coeff i * a ^ i * (b : ℤ) ^ (d - i) : ℤ) : ℚ) = 0 := by
        rw [Int.cast_sum, ← hmul0]
        exact Finset.sum_congr rfl fun i hi => (hterm_int i hi).symm
      exact_mod_cast hQ
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      show p.coeff d = 1 from hpmonic.leadingCoeff, one_mul] at hsumZ
    have hdvdZ : (b : ℤ) ∣ a ^ d := by
      have hdvd_sum : (b : ℤ) ∣ ∑ i ∈ Finset.range d, p.coeff i * a ^ i * (b : ℤ) ^ (d - i) := by
        refine Finset.dvd_sum fun i hi => ?_
        have hilt : i < d := Finset.mem_range.mp hi
        exact dvd_mul_of_dvd_right (dvd_pow_self (b : ℤ) (by omega)) _
      have hneg : a ^ d = -(∑ i ∈ Finset.range d, p.coeff i * a ^ i * (b : ℤ) ^ (d - i)) := by
        linarith
      rw [hneg]
      exact dvd_neg.mpr hdvd_sum
    have hdvdN : b ∣ a.natAbs ^ d := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_pow] using h
    have hcop : Nat.Coprime b (a.natAbs ^ d) := q.reduced.symm.pow_right d
    have hden1 : b = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvdN))
    exact ⟨a, by rw [hq_eq, hden1, Nat.cast_one, div_one]⟩
  obtain ⟨m, hm⟩ := int_of_isIntegral_rat _ hq_int_Q
  refine ⟨m, ?_⟩
  have hPne : (P : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hP.ne'
  have hQeq : ((T ^ 2 : ℤ) : ℚ) = (P : ℚ) * (m : ℚ) := by
    have hm' : (m : ℚ) = ((T ^ 2 : ℤ) : ℚ) / (P : ℚ) := hm
    field_simp [hPne] at hm'
    linarith
  exact_mod_cast hQeq

/-- **Unconditional Lehmer (1947) Prime-Power Theorem (WITHOUT Deligne's Bound!):**
For ANY weight-12 Hecke-multiplicative function `f` with `f 2 = -24` and `f 3 = 252`,
and ANY prime `p` with `f p ≠ 0`, `f (p ^ k) ≠ 0` for ALL `k : ℕ`! -/
theorem lehmer_prime_power_ne_zero {f : ℕ → ℤ} (hf : IsHeckeWeight12 f)
    (hf2 : f 2 = -24) (hf3 : f 3 = 252)
    {p : ℕ} (hp : p.Prime) (hfp : f p ≠ 0) : ∀ k : ℕ, f (p ^ k) ≠ 0 := by
  let u : ℕ → ℤ := fun k => f (p ^ k)
  have hu0 : u 0 = 1 := by simp [u, hf.map_one]
  have hu1 : u 1 = f p := by simp [u]
  have hrec : ∀ k, u (k + 2) = f p * u (k + 1) - (p : ℤ) ^ 11 * u k := hf.prime_pow_rec p hp
  by_cases hdisc : 4 * (p : ℤ) ^ 11 ≤ (f p) ^ 2
  · exact hecke_rec_ne_zero_of_ge hu0 hu1 hrec hfp hdisc
  · intro k huk
    have hlt : (f p) ^ 2 < 4 * (p : ℤ) ^ 11 := not_le.mp hdisc
    have hPpos : 0 < (p : ℤ) ^ 11 := pow_pos (Int.natCast_pos.mpr hp.pos) 11
    have hdvd : (p : ℤ) ^ 11 ∣ (f p) ^ 2 :=
      hecke_rec_zero_forces_dvd hu0 hu1 hrec hPpos hfp hlt huk
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 0 < m := by
      have hsq : 0 < (f p) ^ 2 := sq_pos_of_ne_zero hfp
      nlinarith
    have hm_lt4 : m < 4 := by nlinarith
    -- m ∈ {1, 2, 3}! Use p-adic valuation parity of (f p).natAbs^2 = p^11 * m.natAbs!
    have hnat : (f p).natAbs ^ 2 = p ^ 11 * m.natAbs := by
      have h1 := congrArg Int.natAbs hm
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    have hm_abs : m.natAbs = 1 ∨ m.natAbs = 2 ∨ m.natAbs = 3 := by omega
    have hfp_ne : (f p).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hfp
    have hfac := congrArg (fun n => n.factorization p) hnat
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (pow_ne_zero 11 hp.ne_zero) (by omega),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one] at hfac
    rcases hm_abs with h1 | h2 | h3
    · rw [h1, Nat.factorization_one, Finsupp.zero_apply, add_zero] at hfac
      omega
    · by_cases hp2 : p = 2
      · subst hp2
        have hT : (f 2) ^ 2 = 2 ^ 11 * 2 := by
          have : m = 2 := by omega
          rw [hm, this]; norm_num
        rw [hf2] at hT; norm_num at hT
      · have hndvd : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
        rw [h2, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero] at hfac
        omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hT : (f 3) ^ 2 = 3 ^ 11 * 3 := by
          have : m = 3 := by omega
          rw [hm, this]; norm_num
        rw [hf3] at hT; norm_num at hT
      · have hndvd : ¬ p ∣ 3 := fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
        rw [h3, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero] at hfac
        omega

/-- **Lehmer's 1947 Prime Reduction Equivalence (NO Deligne bound needed!):**
A Hecke-multiplicative weight-12 eigenform with `f 2 = -24, f 3 = 252` is non-vanishing on
ALL positive integers if and only if it is non-vanishing on ALL primes! -/
theorem lehmer_conjecture_iff_primes {f : ℕ → ℤ} (hf : IsHeckeWeight12 f)
    (hf2 : f 2 = -24) (hf3 : f 3 = 252) :
    (∀ n > 0, f n ≠ 0) ↔ (∀ p : ℕ, p.Prime → f p ≠ 0) := by
  constructor
  · intro hall p hp; exact hall p hp.pos
  · intro hprimes n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n = 1
      · subst h1; rw [hf.map_one]; exact one_ne_zero
      · have hp : n.minFac.Prime := Nat.minFac_prime h1
        set p := n.minFac
        let k := n.factorization p
        have hk_pos : 0 < k :=
          Nat.Prime.factorization_pos_of_dvd hp hn.ne' (Nat.minFac_dvd n)
        have hdvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        let m := n / p ^ k
        have hnm : p ^ k * m = n := Nat.mul_div_cancel' hdvd
        have hcop : Nat.Coprime (p ^ k) m := by
          refine Nat.Coprime.pow_left k ?_
          exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn.ne')
        rw [← hnm, hf.map_mul_coprime _ _ hcop]
        refine mul_ne_zero (lehmer_prime_power_ne_zero hf hf2 hf3 hp (hprimes p hp) k) ?_
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
          rw [hm0, mul_zero] at hnm; omega
        have hm_lt : m < n := by
          have hp2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk_pos.ne' p)
          nlinarith
        exact ih m hm_lt hm_pos

/-- **Minimal Counterexample Primality Theorem (Lehmer 1947):**
Every minimal positive integer `n₀` with `f n₀ = 0` MUST be prime! -/
theorem lehmer_minimal_counterexample_prime {f : ℕ → ℤ} (hf : IsHeckeWeight12 f)
    (hf2 : f 2 = -24) (hf3 : f 3 = 252)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hzero : f n₀ = 0)
    (hmin : ∀ m, 0 < m → m < n₀ → f m ≠ 0) : n₀.Prime := by
  by_contra hnotp
  have hne1 : n₀ ≠ 1 := by intro h; subst h; rw [hf.map_one] at hzero; exact one_ne_zero hzero
  set p := n₀.minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hp_lt : p < n₀ := lt_of_le_of_ne (Nat.minFac_le hn₀) (fun h => hnotp (h ▸ hp))
  have hfp : f p ≠ 0 := hmin p hp.pos hp_lt
  let k := n₀.factorization p
  have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn₀.ne' (Nat.minFac_dvd n₀)
  let m := n₀ / p ^ k
  have hnm : p ^ k * m = n₀ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₀ p)
  have hcop : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn₀.ne')).pow_left k
  rw [← hnm, hf.map_mul_coprime _ _ hcop] at hzero
  have hpk_ne : f (p ^ k) ≠ 0 := lehmer_prime_power_ne_zero hf hf2 hf3 hp hfp k
  have hm_zero : f m = 0 := (mul_eq_zero.mp hzero).resolve_left hpk_ne
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hm0, mul_zero] at hnm; omega
  have hm_lt : m < n₀ := by
    have hp2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk_pos.ne' p)
    nlinarith
  exact hmin m hm_pos hm_lt hm_zero

/-! ### Part 4: Mod-691 Congruence Elimination (`689 / 690 = 99.855%` of All Primes!) -/

/-- Exact ZMod 691 bijection lemma: since `11 * 251 = 4 * 690 + 1` and `691` is prime,
`x ^ 11 + 1 = 0` in `ZMod 691` has the UNIQUE solution `x = -1` (i.e. `p % 691 = 690`)! -/
theorem zmod691_pow_eleven_add_one_eq_zero_iff (x : ZMod 691) :
    x ^ 11 + 1 = 0 ↔ x = -1 := by
  have h691 : Nat.Prime 691 := by norm_num
  have : Fact (Nat.Prime 691) := ⟨h691⟩
  constructor
  · intro hx
    have hpow : x ^ 11 = -1 := eq_neg_of_add_eq_zero_left hx
    have hx0 : x ≠ 0 := by intro h0; rw [h0] at hpow; norm_num at hpow
    have hflt : x ^ 690 = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have h251 : (x ^ 11) ^ 251 = (-1 : ZMod 691) ^ 251 := congrArg (· ^ 251) hpow
    rw [← pow_mul, show 11 * 251 = 690 * 4 + 1 by norm_num, pow_add, pow_mul, hflt, one_pow,
      one_mul, pow_one] at h251
    have hneg : (-1 : ZMod 691) ^ 251 = -1 := by
      have : Odd 251 := by decide
      exact this.neg_one_pow
    exact h251.trans hneg
  · rintro rfl
    have : Odd 11 := by decide
    rw [this.neg_one_pow, neg_add_cancel]

/-- **Mod-691 Congruence Elimination Theorem (`689 / 690 ≈ 99.855%` of All Primes):**
For EVERY prime `p` with `p % 691 ≠ 690` (all primes except `p ≡ -1 [MOD 691]`), if
`f p ≡ 1 + (p : ℤ) ^ 11 [ZMOD 691]` (Ramanujan's classical congruence for `τ`), then `f p ≠ 0`! -/
theorem mod_691_tau_ne_zero_of_not_neg_one {f : ℕ → ℤ} {p : ℕ}
    (hcong : f p ≡ 1 + (p : ℤ) ^ 11 [ZMOD 691]) (hp690 : p % 691 ≠ 690) :
    f p ≠ 0 := by
  intro h0
  rw [h0] at hcong
  have hz : ((p : ZMod 691) ^ 11) + 1 = 0 := by
    have hdvd : (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 := by
      have := Int.modEq_iff_dvd.mp hcong
      simpa using this
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 + (p : ℤ) ^ 11) 691).mpr hdvd
    push_cast at hcast
    rw [add_comm]; exact hcast
  have hneg1 : (p : ZMod 691) = -1 := (zmod691_pow_eleven_add_one_eq_zero_iff (p : ZMod 691)).mp hz
  have hval := congrArg ZMod.val hneg1
  rw [ZMod.val_natCast] at hval
  have h690 : (-1 : ZMod 691).val = 690 := by decide
  rw [h690] at hval
  exact hp690 hval

#print axioms jacobi_cube_poly_coeff
#print axioms jacobi_cube_identity_coeff
#print axioms τ_zero
#print axioms τ_one
#print axioms τ_two
#print axioms τ_three
#print axioms ramanujan_tau_odd_iff_odd_sq
#print axioms ramanujan_tau_ne_zero_of_odd_sq
#print axioms lehmer_prime_power_ne_zero
#print axioms lehmer_conjecture_iff_primes
#print axioms lehmer_minimal_counterexample_prime
#print axioms zmod691_pow_eleven_add_one_eq_zero_iff
#print axioms mod_691_tau_ne_zero_of_not_neg_one

end Discoveries2026.RamanujanTauLehmerObstructions
