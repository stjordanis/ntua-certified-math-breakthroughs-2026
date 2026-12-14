/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Machine-Checked Proof Closing the Full Singleton Case (`S = {p}`) of
# `OeisA79727.conjecture4` (Peter Bala, 2024) via Clausen's Polynomial Identity
# and a Purely Algebraic Characteristic-$p$ CM($-7$) Endomorphism

Verbatim definitions from `FormalConjectures/OEIS/79727.lean`:
- `a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3`
- `IsA3625 (p : ℕ) : Prop := p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)`
- `conjecture4` (`@[category research open]`):
  For every finite set `S` of primes from `A003625`,
  `(∏ p ∈ S, p) ^ 2 ∣ a (((∏ p ∈ S, p) - 1) / 2)`.

## Proved Theorems (100% Self-Contained in Lean 4.33.1, Zero Elliptic Curves)

1. **`clausen_poly_identity`:** Exact polynomial identity in `ℚ[X]` for every `n : ℕ`:
   $$(P_n(X))^2 = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\binom{2k}{k}\left(\frac{X^2 - 1}{4}\right)^k$$
   where $P_n(X) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\left(\frac{X-1}{2}\right)^k$.
2. **`a_half_modEq_clausen`:** Term-by-term congruence modulo `p ^ 2` for every odd prime `p`:
   $$a\left(\frac{p-1}{2}\right) \equiv \sum_{k=0}^{(p-1)/2} (-16)^k \binom{(p-1)/2}{k}\binom{(p-1)/2+k}{k}\binom{2k}{k} \pmod{p^2}.$$
3. **`coeff_pred_comp_mul_deriv`:** Universal characteristic-`p` substitution lemma: for any
   commutative ring `R` of characteristic `p` (`p.Prime`), `F, S ∈ R[X]` with `S(0) = 0` and
   `S'(0) = γ`,
   $$(F(S) \cdot S').\mathrm{coeff}(p - 1) = \gamma^p \cdot F.\mathrm{coeff}(p - 1).$$
4. **`cm7_hasse_zero` & `isogeny_transfer_zero`:** Purely polynomial mod-`X^p` proof over
   `ℤ[α]/(α² - α + 2) ⊗ 𝔽_p` (where `w = 2α - 1` satisfies `w² = -7`) using the explicit
   degree-2 CM(`-7`) endomorphism of `g(s) = 1 + 21 s² + 112 s⁴` and the degree-2 isogeny to
   `g₂(s) = 1 - 6 w s² + s⁴`, proving `P_{(p-1)/2}(3w) = 0` modulo `p` whenever `p ≡ 3, 5, 6 [MOD 7]`.
5. **`conjecture4_singleton` & `conjecture4_singleton_finset`:**
   **Unconditional Tier 1 proof** closing the full singleton case `S = {p}` of `OeisA79727.conjecture4`:
   for EVERY prime `p ∈ A003625`,
   $$p^2 \;\Big|\; a\left(\frac{p - 1}{2}\right).$$

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.OeisA79727Conjecture4Singleton

open Nat Finset Polynomial

/-- Verbatim sequence from `FormalConjectures/OEIS/79727.lean`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3

/-- Predicate for OEIS A003625: primes congruent to `3, 5, 6` mod `7`. -/
def IsA3625 (p : ℕ) : Prop :=
  p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

/-! ### Part 1: Clausen's Polynomial Identity in `Polynomial ℚ` -/

/-- Shifted Legendre polynomial `L_n(T) = ∑_{k=0}^n C(n,k) C(n+k,k) T^k = P_n(2T + 1)`. -/
noncomputable def shiftedLegendre (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((Nat.choose n k * Nat.choose (n + k) k : ℕ) : ℚ) * X ^ k

/-- The $n$-th Legendre polynomial `P_n(X) = L_n((X - 1) / 2)` in `ℚ[X]`. -/
noncomputable def legendrePoly (n : ℕ) : ℚ[X] :=
  (shiftedLegendre n).comp ((C (1 / 2 : ℚ)) * (X - 1))

/-- The Clausen hypergeometric polynomial `Q_n(U) = ∑_{k=0}^n C(n,k) C(n+k,k) C(2k,k) U^k`. -/
noncomputable def clausenPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((Nat.choose n k * Nat.choose (n + k) k * Nat.choose (2 * k) k : ℕ) : ℚ) * X ^ k

/-- Absorption identity `(j + 1) * C(m + 1, j + 1) = (m + 1) * C(m, j)`. -/
private lemma mul_choose_succ (m j : ℕ) :
    (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j' => simp [Nat.choose_eq_zero_of_lt (show 1 < j' + 1 + 1 by omega)]
  | succ m ih =>
    cases j with
    | zero => simp [Nat.choose_one_right]
    | succ j' =>
      have h1 := ih (j' + 1)
      have h2 := ih j'
      have h3 : (m + 1).choose (j' + 1) = m.choose j' + m.choose (j' + 1) :=
        Nat.choose_succ_succ m j'
      calc (j' + 1 + 1) * (m + 1 + 1).choose (j' + 1 + 1)
          = (j' + 1 + 1) * ((m + 1).choose (j' + 1) + (m + 1).choose (j' + 1 + 1)) := by
            rw [Nat.choose_succ_succ (m + 1) (j' + 1)]
        _ = (j' + 1) * (m + 1).choose (j' + 1) + (m + 1).choose (j' + 1) +
            (j' + 1 + 1) * (m + 1).choose (j' + 1 + 1) := by ring
        _ = (m + 1) * m.choose j' + (m.choose j' + m.choose (j' + 1)) +
            (m + 1) * m.choose (j' + 1) := by rw [h2, h3, h1]
        _ = (m + 1 + 1) * (m.choose j' + m.choose (j' + 1)) := by ring
        _ = (m + 1 + 1) * (m + 1).choose (j' + 1) := by rw [← h3]

/-- Adjacent binomial identity `(k + 1) * C(m, k + 1) = (m - k) * C(m, k)`. -/
private lemma succ_mul_choose_eq (m k : ℕ) :
    (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
  by_cases hkm : k < m
  · have hm : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    have h1 := mul_choose_succ (m - 1) k
    rw [← hm] at h1
    -- Also (m - k) * C(m, k) = m * C(m - 1, k) via choose_mul_succ_eq!
    have h2 : (m - k) * m.choose k = m * (m - 1).choose k := by
      have h := Nat.choose_mul_succ_eq (m - 1) k
      rw [← hm] at h
      linarith
    linarith
  · have h0 : m - k = 0 := by omega
    rw [h0, zero_mul, Nat.choose_eq_zero_of_lt (by omega : m < k + 1), mul_zero]

private lemma shiftedLegendre_coeff_rec (n k : ℕ) :
    ((k + 1 : ℚ) ^ 2) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
      ((n : ℚ) - k) * ((n : ℚ) + k + 1) * ((n.choose k * (n + k).choose k : ℕ) : ℚ) := by
  by_cases hkn : k < n
  · have h1 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := succ_mul_choose_eq n k
    have h2 : (k + 1) * (n + k + 1).choose (k + 1) = (n + k + 1) * (n + k).choose k :=
      mul_choose_succ (n + k) k
    have hnat : (k + 1) ^ 2 * (n.choose (k + 1) * (n + k + 1).choose (k + 1)) =
        (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) := by
      calc (k + 1) ^ 2 * (n.choose (k + 1) * (n + k + 1).choose (k + 1))
          = ((k + 1) * n.choose (k + 1)) * ((k + 1) * (n + k + 1).choose (k + 1)) := by ring
        _ = ((n - k) * n.choose k) * ((n + k + 1) * (n + k).choose k) := by rw [h1, h2]
        _ = (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) := by ring
    have hq := congrArg (Nat.cast : ℕ → ℚ) hnat
    push_cast [Nat.cast_sub (le_of_lt hkn)] at hq
    simpa [add_assoc] using hq
  · by_cases heq : k = n
    · subst heq; simp
    · have hgt : n < k := by omega
      simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]

private lemma centralBinom_rec (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (k + 1) * (2 * k + 2).choose (k + 1) = (2 * k + 2) * (2 * k + 1).choose k :=
    mul_choose_succ (2 * k + 1) k
  have h2 : (k + 1) * (2 * k + 1).choose (k + 1) = (2 * k + 1) * (2 * k).choose k :=
    mul_choose_succ (2 * k) k
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using h.symm
  have h3 : (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by
    have : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [this]
    calc (k + 1) * ((k + 1) * (2 * k + 2).choose (k + 1))
        = (k + 1) * ((2 * k + 2) * (2 * k + 1).choose k) := by rw [h1]
      _ = (2 * k + 2) * ((k + 1) * (2 * k + 1).choose (k + 1)) := by rw [hsym]; ring
      _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) := by rw [h2]
      _ = (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3

private lemma clausenPoly_coeff (n j : ℕ) :
    (clausenPoly n).coeff j = ((n.choose j * (n + j).choose j * (2 * j).choose j : ℕ) : ℚ) := by
  unfold clausenPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd hj h
  · rw [Finset.mem_range, not_lt] at hj
    rw [Finset.sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]
    · intro b hb
      rw [Finset.mem_range] at hb
      simp [show j ≠ b by omega]

private lemma clausenPoly_coeff_rec (n k : ℕ) :
    ((k + 1 : ℚ) ^ 3) * (clausenPoly n).coeff (k + 1) =
      2 * ((n : ℚ) - k) * ((n : ℚ) + k + 1) * (2 * (k : ℚ) + 1) * (clausenPoly n).coeff k := by
  rw [clausenPoly_coeff n (k + 1), clausenPoly_coeff n k]
  have h1 := shiftedLegendre_coeff_rec n k
  have h2 : ((k + 1 : ℚ)) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) =
      2 * (2 * (k : ℚ) + 1) * (((2 * k).choose k : ℕ) : ℚ) := by
    have hnat := centralBinom_rec k
    have hq := congrArg (Nat.cast : ℕ → ℚ) hnat
    push_cast at hq; linarith
  push_cast at h1 ⊢
  calc ((k : ℚ) + 1) ^ 3 * ((n.choose (k + 1) : ℚ) * ((n + (k + 1)).choose (k + 1) : ℚ) *
        ((2 * (k + 1)).choose (k + 1) : ℚ))
      = (((k : ℚ) + 1) ^ 2 * ((n.choose (k + 1) : ℚ) * ((n + (k + 1)).choose (k + 1) : ℚ))) *
        (((k : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ)) := by ring
    _ = (((n : ℚ) - k) * ((n : ℚ) + k + 1) * ((n.choose k : ℚ) * ((n + k).choose k : ℚ))) *
        (2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ)) := by rw [h1, h2]
    _ = 2 * ((n : ℚ) - k) * ((n : ℚ) + k + 1) * (2 * (k : ℚ) + 1) *
        ((n.choose k : ℚ) * ((n + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by ring

private lemma shiftedLegendre_coeff (n j : ℕ) :
    (shiftedLegendre n).coeff j = ((n.choose j * (n + j).choose j : ℕ) : ℚ) := by
  unfold shiftedLegendre
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd hj h
  · rw [Finset.mem_range, not_lt] at hj
    rw [Finset.sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]
    · intro b hb
      rw [Finset.mem_range] at hb
      simp [show j ≠ b by omega]

private lemma shiftedLegendre_ode (n : ℕ) :
    (X ^ 2 + X) * derivative (derivative (shiftedLegendre n)) +
      (2 * X + 1) * derivative (shiftedLegendre n) -
      C ((n : ℚ) * (n + 1)) * shiftedLegendre n = 0 := by
  ext k
  rw [show (X ^ 2 + X) * derivative (derivative (shiftedLegendre n)) =
      X ^ 2 * derivative (derivative (shiftedLegendre n)) +
      X * derivative (derivative (shiftedLegendre n)) by ring]
  rw [show (2 * X + 1) * derivative (shiftedLegendre n) =
      C (2 : ℚ) * (X * derivative (shiftedLegendre n)) + derivative (shiftedLegendre n) by
      simp [C_ofNat]; ring]
  simp only [coeff_sub, coeff_add, coeff_zero, coeff_C_mul, coeff_derivative]
  rcases k with _ | _ | m'
  · simp [shiftedLegendre_coeff]
  · simp [coeff_X_pow_mul', coeff_X_mul, coeff_derivative, shiftedLegendre_coeff]
    have h1 := shiftedLegendre_coeff_rec n 1
    simp only [Nat.choose_one_right, Nat.cast_mul] at h1
    push_cast at h1 ⊢
    linarith
  · rw [coeff_X_pow_mul', if_pos (by omega : 2 ≤ m' + 2), show m' + 2 - 2 = m' by omega,
      coeff_X_mul, coeff_X_mul]
    simp only [coeff_derivative, shiftedLegendre_coeff]
    have hrec := shiftedLegendre_coeff_rec n (m' + 2)
    push_cast at hrec ⊢
    have : ((m' : ℚ) + 2 + 1) ^ 2 *
        ((n.choose (m' + 2 + 1) : ℚ) * ((n + (m' + 2 + 1)).choose (m' + 2 + 1) : ℚ)) =
        ((n : ℚ) - ((m' : ℚ) + 2)) * ((n : ℚ) + ((m' : ℚ) + 2) + 1) *
        ((n.choose (m' + 2) : ℚ) * ((n + (m' + 2)).choose (m' + 2) : ℚ)) := by
      simpa [add_assoc] using hrec
    linarith

private lemma derivative_comp_linear {R : Type*} [CommRing R] (f : R[X]) (a b : R) :
    derivative (f.comp (C a * X + C b)) = C a * (derivative f).comp (C a * X + C b) := by
  rw [derivative_comp, derivative_add, derivative_C_mul, derivative_X, derivative_C]
  ring

/-- `legendrePoly n` satisfies Legendre's 2nd-order ODE. -/
theorem legendrePoly_ode (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (legendrePoly n)) -
      2 * X * derivative (legendrePoly n) +
      C ((n : ℚ) * (n + 1)) * legendrePoly n = 0 := by
  set lin : ℚ[X] := C (1 / 2 : ℚ) * X + C (-1 / 2 : ℚ)
  have hlin : C (1 / 2 : ℚ) * (X - 1) = lin := by
    have hc : -C (1 / 2 : ℚ) = C (-1 / 2 : ℚ) := by rw [← map_neg]; norm_num
    simp only [lin]; rw [← hc]; ring
  have hP : legendrePoly n = (shiftedLegendre n).comp lin := by
    rw [legendrePoly, hlin]
  have hP1 : derivative (legendrePoly n) =
      C (1 / 2 : ℚ) * (derivative (shiftedLegendre n)).comp lin := by
    rw [hP, derivative_comp_linear]
  have hP2 : derivative (derivative (legendrePoly n)) =
      C (1 / 4 : ℚ) * (derivative (derivative (shiftedLegendre n))).comp lin := by
    rw [hP1, derivative_C_mul, derivative_comp_linear, ← mul_assoc, ← C_mul]
    congr 1; congr 1; norm_num
  have hcomp := congrArg (fun p => p.comp lin) (shiftedLegendre_ode n)
  simp only [Polynomial.zero_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
    Polynomial.ofNat_comp] at hcomp
  have hc_m4_h : C (-4 : ℚ) * C (1 / 2 : ℚ) = C (-2 : ℚ) := by rw [← C_mul]; norm_num
  have hc_m4_mh : C (-4 : ℚ) * C (-1 / 2 : ℚ) = C (2 : ℚ) := by rw [← C_mul]; norm_num
  have hc_h_h : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← C_mul]; norm_num
  have hc_mh_mh : C (-1 / 2 : ℚ) * C (-1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← C_mul]; norm_num
  have hc_h_mh : C (1 / 2 : ℚ) * C (-1 / 2 : ℚ) = C (-1 / 4 : ℚ) := by rw [← C_mul]; norm_num
  have hc_m4_q : C (-4 : ℚ) * C (1 / 4 : ℚ) = -1 := by rw [← C_mul]; norm_num
  have hc_m4_mq : C (-4 : ℚ) * C (-1 / 4 : ℚ) = 1 := by rw [← C_mul]; norm_num
  have hc_2_h : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← C_mul]; norm_num
  have hc_2_mh : C (2 : ℚ) * C (-1 / 2 : ℚ) = -1 := by rw [← C_mul]; norm_num
  have h1 : 1 - X ^ 2 = C (-4 : ℚ) * (lin ^ 2 + lin) := by
    simp only [lin]
    calc 1 - X ^ 2
        = (-1 : ℚ[X]) * X ^ 2 + 1 := by ring
      _ = (C (-4 : ℚ) * C (1 / 4 : ℚ)) * X ^ 2 +
          (C (-4 : ℚ) * C (1 / 4 : ℚ) + C (-4 : ℚ) * C (-1 / 2 : ℚ)) +
          (2 * (C (-4 : ℚ) * C (-1 / 4 : ℚ)) + C (-4 : ℚ) * C (1 / 2 : ℚ)) * X := by
          rw [hc_m4_q, hc_m4_mh, hc_m4_mq, hc_m4_h]; simp [map_ofNat]; ring
      _ = (C (-4 : ℚ) * (C (1 / 2 : ℚ) * C (1 / 2 : ℚ))) * X ^ 2 +
          (C (-4 : ℚ) * (C (-1 / 2 : ℚ) * C (-1 / 2 : ℚ)) + C (-4 : ℚ) * C (-1 / 2 : ℚ)) +
          (2 * (C (-4 : ℚ) * (C (1 / 2 : ℚ) * C (-1 / 2 : ℚ))) + C (-4 : ℚ) * C (1 / 2 : ℚ)) * X := by
          rw [hc_h_h, hc_mh_mh, hc_h_mh]
      _ = C (-4 : ℚ) * ((C (1 / 2 : ℚ) * X + C (-1 / 2 : ℚ)) ^ 2 +
            (C (1 / 2 : ℚ) * X + C (-1 / 2 : ℚ))) := by ring
  have h2 : (2 : ℚ[X]) * X = C (2 : ℚ) * (2 * lin + 1) := by
    simp only [lin]
    have hc2 : (2 : ℚ[X]) = C (2 : ℚ) := (map_ofNat C 2).symm
    have h2h : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by rw [hc2, hc_2_h]
    have h2mh : (2 : ℚ[X]) * C (-1 / 2 : ℚ) = -1 := by rw [hc2, hc_2_mh]
    calc (2 : ℚ[X]) * X
        = C (2 : ℚ) * (1 * X + (-1 + 1)) := by rw [← hc2]; ring
      _ = C (2 : ℚ) * ((2 * C (1 / 2 : ℚ)) * X + (2 * C (-1 / 2 : ℚ) + 1)) := by rw [h2h, h2mh]
      _ = C (2 : ℚ) * (2 * (C (1 / 2 : ℚ) * X + C (-1 / 2 : ℚ)) + 1) := by ring
  rw [hP2, hP1, hP, h1, h2]
  have h2eq : (↑(2 : ℕ) : ℚ[X]) = 2 := by simp
  rw [h2eq] at hcomp
  have hmul : C (-4 : ℚ) * (lin ^ 2 + lin) *
        (C (1 / 4 : ℚ) * (derivative (derivative (shiftedLegendre n))).comp lin) -
      C (2 : ℚ) * (2 * lin + 1) * (C (1 / 2 : ℚ) * (derivative (shiftedLegendre n)).comp lin) +
      C ((n : ℚ) * (n + 1)) * (shiftedLegendre n).comp lin =
      -((lin ^ 2 + lin) * (derivative (derivative (shiftedLegendre n))).comp lin +
        (2 * lin + 1) * (derivative (shiftedLegendre n)).comp lin -
        C ((n : ℚ) * (n + 1)) * (shiftedLegendre n).comp lin) := by
    calc _ = (C (-4 : ℚ) * C (1 / 4 : ℚ)) *
              ((lin ^ 2 + lin) * (derivative (derivative (shiftedLegendre n))).comp lin) -
             (C (2 : ℚ) * C (1 / 2 : ℚ)) *
              ((2 * lin + 1) * (derivative (shiftedLegendre n)).comp lin) +
             C ((n : ℚ) * (n + 1)) * (shiftedLegendre n).comp lin := by ring
      _ = _ := by rw [hc_m4_q, hc_2_h]; ring
  rw [hmul, hcomp, neg_zero]

private lemma shiftedLegendre_ode_unique (n : ℕ) (f : ℚ[X])
    (hode : (X ^ 2 + X) * derivative (derivative f) +
      (2 * X + 1) * derivative f - C ((n : ℚ) * (n + 1)) * f = 0) :
    f = C (f.coeff 0) * shiftedLegendre n := by
  have hrec : ∀ k : ℕ, ((k + 1 : ℚ) ^ 2) * f.coeff (k + 1) =
      ((n : ℚ) - k) * ((n : ℚ) + k + 1) * f.coeff k := by
    intro k
    have hk := congrArg (fun p => p.coeff k) hode
    rw [show (X ^ 2 + X) * derivative (derivative f) =
        X ^ 2 * derivative (derivative f) + X * derivative (derivative f) by ring,
      show (2 * X + 1) * derivative f =
        C (2 : ℚ) * (X * derivative f) + derivative f by simp [C_ofNat]; ring] at hk
    simp only [coeff_sub, coeff_add, coeff_zero, coeff_C_mul, coeff_derivative] at hk
    rcases k with _ | _ | m'
    · simp at hk; push_cast at hk ⊢; linarith
    · simp [coeff_X_pow_mul', coeff_X_mul, coeff_derivative] at hk; push_cast at hk ⊢; linarith
    · rw [coeff_X_pow_mul', if_pos (by omega : 2 ≤ m' + 2), show m' + 2 - 2 = m' by omega,
        coeff_X_mul, coeff_X_mul] at hk
      simp only [coeff_derivative] at hk
      push_cast at hk ⊢
      linarith
  ext k
  rw [coeff_C_mul, shiftedLegendre_coeff]
  induction k with
  | zero => simp
  | succ k ih =>
    have hfk := hrec k
    have hsk := shiftedLegendre_coeff_rec n k
    have hpos : ((k + 1 : ℚ) ^ 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    calc ((k + 1 : ℚ) ^ 2) * f.coeff (k + 1)
        = ((n : ℚ) - k) * ((n : ℚ) + k + 1) * f.coeff k := hfk
      _ = ((n : ℚ) - k) * ((n : ℚ) + k + 1) *
          (f.coeff 0 * ((n.choose k * (n + k).choose k : ℕ) : ℚ)) := by rw [ih]
      _ = f.coeff 0 * (((n : ℚ) - k) * ((n : ℚ) + k + 1) *
          ((n.choose k * (n + k).choose k : ℕ) : ℚ)) := by ring
      _ = f.coeff 0 * (((k + 1 : ℚ) ^ 2) *
          ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ)) := by rw [← hsk]
      _ = ((k + 1 : ℚ) ^ 2) * (f.coeff 0 *
          ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ)) := by ring

private lemma shiftedLegendre_coeff_top (n : ℕ) :
    (shiftedLegendre n).coeff n = ((2 * n).choose n : ℚ) := by
  rw [shiftedLegendre_coeff, Nat.choose_self, one_mul, two_mul]

/-- Parity of Legendre polynomials: `P_n(-X) = (-1)^n * P_n(X)`. -/
theorem legendrePoly_comp_neg_X (n : ℕ) :
    (legendrePoly n).comp (-X) = C ((-1 : ℚ) ^ n) * legendrePoly n := by
  set Q : ℚ[X] := (legendrePoly n).comp (-X)
  have hQ1 : derivative Q = -(derivative (legendrePoly n)).comp (-X) := by
    have h : (-X : ℚ[X]) = C (-1 : ℚ) * X + C 0 := by simp
    change derivative ((legendrePoly n).comp (-X)) = _
    rw [h, derivative_comp_linear, ← h]; simp
  have hQ2 : derivative (derivative Q) = (derivative (derivative (legendrePoly n))).comp (-X) := by
    have h : (-X : ℚ[X]) = C (-1 : ℚ) * X + C 0 := by simp
    rw [hQ1, derivative_neg]
    have h' : derivative ((derivative (legendrePoly n)).comp (-X)) =
        -(derivative (derivative (legendrePoly n))).comp (-X) := by
      rw [h, derivative_comp_linear, ← h]; simp
    rw [h', neg_neg]
  have hQode : (1 - X ^ 2) * derivative (derivative Q) - 2 * X * derivative Q +
      C ((n : ℚ) * (n + 1)) * Q = 0 := by
    have hcomp := congrArg (fun p => p.comp (-X)) (legendrePoly_ode n)
    simp only [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
      Polynomial.ofNat_comp, neg_sq] at hcomp
    have h2eq : (↑(2 : ℕ) : ℚ[X]) = 2 := by simp
    rw [h2eq] at hcomp
    rw [hQ2, hQ1]
    calc (1 - X ^ 2) * (derivative (derivative (legendrePoly n))).comp (-X) -
          2 * X * -(derivative (legendrePoly n)).comp (-X) +
          C ((n : ℚ) * (n + 1)) * Q
        = (1 - X ^ 2) * (derivative (derivative (legendrePoly n))).comp (-X) -
          2 * (-X) * (derivative (legendrePoly n)).comp (-X) +
          C ((n : ℚ) * (n + 1)) * (legendrePoly n).comp (-X) := by ring
      _ = 0 := hcomp
  set f : ℚ[X] := Q.comp (C (2 : ℚ) * X + C 1)
  have hf1 : derivative f = C (2 : ℚ) * (derivative Q).comp (C (2 : ℚ) * X + C 1) :=
    derivative_comp_linear Q 2 1
  have hf2 : derivative (derivative f) =
      C (4 : ℚ) * (derivative (derivative Q)).comp (C (2 : ℚ) * X + C 1) := by
    rw [hf1, derivative_C_mul, derivative_comp_linear, ← mul_assoc, ← C_mul]; norm_num
  have hfode : (X ^ 2 + X) * derivative (derivative f) + (2 * X + 1) * derivative f -
      C ((n : ℚ) * (n + 1)) * f = 0 := by
    have hcomp := congrArg (fun p => p.comp (C (2 : ℚ) * X + C 1)) hQode
    simp only [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
      Polynomial.ofNat_comp] at hcomp
    have h2eq : (↑(2 : ℕ) : ℚ[X]) = 2 := by simp
    rw [h2eq] at hcomp
    have hc1 : 1 - (C (2 : ℚ) * X + C 1) ^ 2 = C (-4 : ℚ) * (X ^ 2 + X) := by
      simp only [map_ofNat, map_one, map_neg]; ring
    have hc2 : (2 : ℚ[X]) * (C (2 : ℚ) * X + C 1) = C (2 : ℚ) * (2 * X + 1) := by
      simp only [map_ofNat, map_one]
    rw [hc1, hc2] at hcomp
    rw [hf2, hf1]
    have hneg4 : C (-4 : ℚ) = -C (4 : ℚ) := by simp
    have hmul : (X ^ 2 + X) * (C (4 : ℚ) * (derivative (derivative Q)).comp (C (2 : ℚ) * X + C 1)) +
        (2 * X + 1) * (C (2 : ℚ) * (derivative Q).comp (C (2 : ℚ) * X + C 1)) -
        C ((n : ℚ) * (n + 1)) * f =
        -(C (-4 : ℚ) * (X ^ 2 + X) * (derivative (derivative Q)).comp (C (2 : ℚ) * X + C 1) -
          C (2 : ℚ) * (2 * X + 1) * (derivative Q).comp (C (2 : ℚ) * X + C 1) +
          C ((n : ℚ) * (n + 1)) * Q.comp (C (2 : ℚ) * X + C 1)) := by
      rw [hneg4]; ring
    rw [hmul, hcomp, neg_zero]
  have huniq := shiftedLegendre_ode_unique n f hfode
  have hc_2_h : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← C_mul]; norm_num
  have hinv2 : (C (2 : ℚ) * X + C 1).comp (C (1 / 2 : ℚ) * (X - 1)) = X := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    calc C (2 : ℚ) * (C (1 / 2 : ℚ) * (X - 1)) + C 1
        = (C (2 : ℚ) * C (1 / 2 : ℚ)) * (X - 1) + 1 := by simp [mul_assoc]
      _ = X := by rw [hc_2_h]; ring
  have hf_eq : f = (shiftedLegendre n).comp (-X - 1) := by
    simp only [f, Q, legendrePoly, Polynomial.comp_assoc]
    congr 1
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.neg_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp]
    calc C (1 / 2 : ℚ) * (-(C (2 : ℚ) * X + C 1) - 1)
        = -(C (1 / 2 : ℚ) * C (2 : ℚ)) * X - (C (1 / 2 : ℚ) * C (2 : ℚ)) := by
          have h12 : C (1 : ℚ) + 1 = C (2 : ℚ) := by simp [map_ofNat]; norm_num
          calc C (1 / 2 : ℚ) * (-(C (2 : ℚ) * X + C 1) - 1)
              = -(C (1 / 2 : ℚ) * C (2 : ℚ)) * X - C (1 / 2 : ℚ) * (C 1 + 1) := by ring
            _ = _ := by rw [h12]
      _ = -X - 1 := by rw [mul_comm (C (1 / 2 : ℚ)) (C (2 : ℚ)), hc_2_h]; ring
  have hfn : f.coeff n = ((-1 : ℚ) ^ n) * ((2 * n).choose n : ℚ) := by
    rw [hf_eq, shiftedLegendre, Polynomial.sum_comp, finsetSum_coeff, Finset.sum_eq_single n]
    · simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        coeff_C_mul]
      have hpow : ((-X - 1 : ℚ[X]) ^ n).coeff n = (-1 : ℚ) ^ n := by
        have h1 : (-X - 1 : ℚ[X]) = C (-1 : ℚ) * (X + C 1) := by simp; ring
        rw [h1, mul_pow, ← C_pow, coeff_C_mul]
        have hmon : (X + C (1 : ℚ)).Monic := Polynomial.monic_X_add_C 1
        have hdeg : ((X + C (1 : ℚ)) ^ n).natDegree = n := by
          rw [hmon.natDegree_pow, natDegree_X_add_C, mul_one]
        have hlc : ((X + C (1 : ℚ)) ^ n).coeff n = 1 := by
          have hm := (hmon.pow n).coeff_natDegree
          rwa [hdeg] at hm
        rw [hlc, mul_one]
      rw [hpow, Nat.choose_self, one_mul, two_mul]; ring
    · intro k hk hkne
      rw [Finset.mem_range] at hk
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        coeff_C_mul]
      have hdeg : ((-X - 1 : ℚ[X]) ^ k).natDegree ≤ k := by
        calc ((-X - 1 : ℚ[X]) ^ k).natDegree
            ≤ k * (-X - 1 : ℚ[X]).natDegree := natDegree_pow_le
          _ ≤ k * 1 := Nat.mul_le_mul_left k (by
              have : (-X - 1 : ℚ[X]) = C (-1 : ℚ) * X + C (-1 : ℚ) := by simp; ring
              rw [this]; exact natDegree_linear_le)
          _ = k := mul_one k
      rw [coeff_eq_zero_of_natDegree_lt (by omega : ((-X - 1 : ℚ[X]) ^ k).natDegree < n), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  have hc0 : f.coeff 0 = (-1 : ℚ) ^ n := by
    have hn := congrArg (fun p => p.coeff n) huniq
    rw [coeff_C_mul, shiftedLegendre_coeff_top n, hfn] at hn
    have hpos : ((2 * n).choose n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact mul_right_cancel₀ hpos hn.symm
  have hQeq : Q = f.comp (C (1 / 2 : ℚ) * (X - 1)) := by
    rw [show f = Q.comp (C (2 : ℚ) * X + C 1) from rfl, Polynomial.comp_assoc, hinv2,
      Polynomial.comp_X]
  change Q = C ((-1 : ℚ) ^ n) * legendrePoly n
  rw [hQeq, huniq, hc0, Polynomial.mul_comp, Polynomial.C_comp, legendrePoly]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (P : R[X]) (m : ℕ) :
    (P.comp (-X)).coeff m = (-1 : R) ^ m * P.coeff m := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul, coeff_X_pow_self, mul_one, mul_comm]
    · intro k _ hkm
      rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hkm), mul_zero]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hm, mul_zero]
    · intro k hk
      have hkm : k ≠ m := fun h => hm (h ▸ hk)
      rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hkm), mul_zero]

private lemma exists_comp_sq_of_even (P : ℚ[X]) (heven : P.comp (-X) = P) :
    ∃ F : ℚ[X], P = F.comp (X ^ 2) := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * k)) * X ^ k, ?_⟩
  ext m
  rw [Polynomial.sum_comp, finsetSum_coeff]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← pow_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring]
    by_cases hk : k ∈ Finset.range (P.natDegree / 2 + 1)
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [show 2 * k ≠ 2 * j by omega]
      · intro h; exact absurd hk h
    · rw [Finset.mem_range, not_lt] at hk
      rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        simp [show 2 * k ≠ 2 * j by omega]
  · rw [Finset.sum_eq_zero]
    · have hodd : P.coeff (2 * k + 1) = -P.coeff (2 * k + 1) := by
        have hm := congrArg (fun p => p.coeff (2 * k + 1)) heven
        rw [coeff_comp_neg_X, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
          neg_one_mul] at hm
        exact hm.symm
      linarith
    · intro j _
      simp [show 2 * k + 1 ≠ 2 * j by omega]

private noncomputable def eulerOp (F : ℚ[X]) : ℚ[X] := X * derivative F

private lemma eulerOp_coeff (F : ℚ[X]) (k : ℕ) :
    (eulerOp F).coeff k = (k : ℚ) * F.coeff k := by
  unfold eulerOp
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast; ring

private noncomputable def clausenODE (n : ℕ) (F : ℚ[X]) : ℚ[X] :=
  let t1 := eulerOp F
  let t2 := eulerOp t1
  let t3 := eulerOp t2
  t3 - C (2 : ℚ) * X *
    (C ((n : ℚ) * (n + 1)) * F + C (2 * (n : ℚ) * (n + 1) - 1) * t1 -
      C (3 : ℚ) * t2 - C (2 : ℚ) * t3)

private lemma clausenODE_unique (n : ℕ) (F : ℚ[X])
    (hode : clausenODE n F = 0) (h0 : F.coeff 0 = 1) :
    F = clausenPoly n := by
  have hrec : ∀ k : ℕ, ((k + 1 : ℚ) ^ 3) * F.coeff (k + 1) =
      2 * ((n : ℚ) - k) * ((n : ℚ) + k + 1) * (2 * (k : ℚ) + 1) * F.coeff k := by
    intro k
    have hk := congrArg (fun p => p.coeff (k + 1)) hode
    simp only [clausenODE, coeff_sub, coeff_zero, mul_assoc, coeff_C_mul, coeff_X_mul,
      coeff_add, eulerOp_coeff] at hk
    push_cast at hk ⊢
    linarith
  ext k
  induction k with
  | zero =>
    rw [h0, clausenPoly_coeff]
    simp
  | succ k ih =>
    have hFk := hrec k
    have hQk := clausenPoly_coeff_rec n k
    have hpos : ((k + 1 : ℚ) ^ 3) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    rw [hFk, hQk, ih]

/-- Abstract ring identity linking Legendre's 2nd-order ODE to Clausen's 3rd-order ODE
(runs instantaneously on 6 ring variables). -/
private lemma clausen_ring_identity {R : Type*} [CommRing R] (x y y1 y2 y3 lam : R) :
    (x ^ 2 - 1) * (x * ((2 * x) * ((x ^ 2 + 1) * y * y1 + x * (x ^ 2 - 1) * (y1 ^ 2 + y * y2)) +
      (x ^ 2 - 1) * ((2 * x) * y * y1 + (x ^ 2 + 1) * (y1 ^ 2 + y * y2) +
        (3 * x ^ 2 - 1) * (y1 ^ 2 + y * y2) + x * (x ^ 2 - 1) * (3 * y1 * y2 + y * y3))) -
      3 * ((x ^ 2 - 1) * ((x ^ 2 + 1) * y * y1 + x * (x ^ 2 - 1) * (y1 ^ 2 + y * y2)))) -
    2 * (x ^ 2 - 1) * (lam * x ^ 3 * y ^ 2 + (2 * lam - 1) * x ^ 2 * ((x ^ 2 - 1) * y * y1)) +
    3 * (x ^ 2 - 1) * ((x ^ 2 - 1) * ((x ^ 2 + 1) * y * y1 + x * (x ^ 2 - 1) * (y1 ^ 2 + y * y2))) =
    -(x ^ 2 - 1) * x ^ 2 * (
      (x ^ 2 - 1) * y * ((1 - x ^ 2) * y3 - 4 * x * y2 + (lam - 2) * y1) +
      (2 * x * y + 3 * (x ^ 2 - 1) * y1) * ((1 - x ^ 2) * y2 - 2 * x * y1 + lam * y)) := by
  ring

/-- **Clausen's Polynomial Identity in `ℚ[X]`**:
For every `n : ℕ`, `(P_n(X))^2 = ∑_{k=0}^n C(n,k) C(n+k,k) C(2k,k) ((X^2 - 1)/4)^k`. -/
theorem clausen_poly_identity (n : ℕ) :
    (legendrePoly n) ^ 2 = (clausenPoly n).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) := by
  have heven : ((legendrePoly n) ^ 2).comp (-X) = (legendrePoly n) ^ 2 := by
    rw [Polynomial.pow_comp, legendrePoly_comp_neg_X, mul_pow, ← C_pow, ← pow_mul,
      mul_comm n 2, pow_mul, neg_one_sq, one_pow, map_one, one_mul]
  obtain ⟨G, hG⟩ := exists_comp_sq_of_even ((legendrePoly n) ^ 2) heven
  set F : ℚ[X] := G.comp (C (4 : ℚ) * X + C 1)
  set uPoly : ℚ[X] := C (1 / 4 : ℚ) * (X ^ 2 - 1)
  have hc4q : C (4 : ℚ) * C (1 / 4 : ℚ) = 1 := by rw [← C_mul]; norm_num
  have hu_cancel : (C (4 : ℚ) * X + C 1).comp uPoly = X ^ 2 := by
    simp only [uPoly, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    calc C (4 : ℚ) * (C (1 / 4 : ℚ) * (X ^ 2 - 1)) + C 1
        = (C (4 : ℚ) * C (1 / 4 : ℚ)) * (X ^ 2 - 1) + 1 := by simp [mul_assoc]
      _ = X ^ 2 := by rw [hc4q]; ring
  have hF_comp : F.comp uPoly = (legendrePoly n) ^ 2 := by
    rw [show F = G.comp (C (4 : ℚ) * X + C 1) from rfl, Polynomial.comp_assoc, hu_cancel, ← hG]
  have hF0 : F.coeff 0 = 1 := by
    have hev1 := congrArg (fun p => p.eval 1) hF_comp
    rw [eval_comp] at hev1
    have hu1 : uPoly.eval 1 = 0 := by simp [uPoly]
    rw [hu1, ← coeff_zero_eq_eval_zero] at hev1
    have hP1 : (legendrePoly n).eval 1 = 1 := by
      rw [legendrePoly, eval_comp]
      have : (C (1 / 2 : ℚ) * (X - 1)).eval 1 = 0 := by simp
      rw [this, ← coeff_zero_eq_eval_zero, shiftedLegendre_coeff]
      simp
    rw [hev1, eval_pow, hP1, one_pow]
  have heuler_chain : ∀ H : ℚ[X],
      C (2 : ℚ) * X * ((eulerOp H).comp uPoly) = (X ^ 2 - 1) * derivative (H.comp uPoly) := by
    intro H
    have hdu : derivative uPoly = C (1 / 2 : ℚ) * X := by
      simp only [uPoly, derivative_C_mul, derivative_sub, derivative_pow, derivative_X,
        derivative_one, mul_one, sub_zero, Nat.cast_ofNat]
      rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, ← mul_assoc, ← C_mul]
      congr 1; congr 1; norm_num
    rw [derivative_comp, hdu]
    simp only [eulerOp, Polynomial.mul_comp, Polynomial.X_comp, uPoly]
    have hc1 : C (2 : ℚ) * C (1 / 4 : ℚ) = C (1 / 2 : ℚ) := by rw [← C_mul]; norm_num
    calc C (2 : ℚ) * X * (C (1 / 4 : ℚ) * (X ^ 2 - 1) * (derivative H).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)))
        = (C (2 : ℚ) * C (1 / 4 : ℚ)) *
          (X * (X ^ 2 - 1) * (derivative H).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1))) := by ring
      _ = C (1 / 2 : ℚ) *
          (X * (X ^ 2 - 1) * (derivative H).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1))) := by rw [hc1]
      _ = (X ^ 2 - 1) *
          ((derivative H).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) * (C (1 / 2 : ℚ) * X)) := by ring
      _ = (X ^ 2 - 1) *
          (C (1 / 2 : ℚ) * X * (derivative H).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1))) := by ring
  set y := legendrePoly n
  set y1 := derivative y
  set y2 := derivative y1
  set y3 := derivative y2
  have hy1 : derivative y = y1 := rfl
  have hy2 : derivative y1 = y2 := rfl
  have hy3 : derivative y2 = y3 := rfl
  set T1 := (eulerOp F).comp uPoly
  set T2 := (eulerOp (eulerOp F)).comp uPoly
  set T3 := (eulerOp (eulerOp (eulerOp F))).comp uPoly
  set lam : ℚ[X] := C ((n : ℚ) * (n + 1))
  have hL : (1 - X ^ 2) * y2 - 2 * X * y1 + lam * y = 0 := legendrePoly_ode n
  have hdL : (1 - X ^ 2) * y3 - 4 * X * y2 + (lam - 2) * y1 = 0 := by
    have h := congrArg derivative hL
    have hd1 : derivative ((1 - X ^ 2) * y2) = -(2 * X) * y2 + (1 - X ^ 2) * y3 := by
      rw [derivative_mul, derivative_sub, derivative_one, derivative_pow, derivative_X, hy3]
      simp only [Nat.cast_ofNat, map_ofNat, mul_one, zero_sub]; ring
    have hd2 : derivative (2 * X * y1) = 2 * y1 + 2 * X * y2 := by
      rw [derivative_mul, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X, hy2]
      ring
    have hd3 : derivative (lam * y) = lam * y1 := by
      rw [show lam = C ((n : ℚ) * (n + 1)) from rfl, derivative_C_mul, hy1]
    rw [derivative_add, derivative_sub, derivative_zero, hd1, hd2, hd3] at h
    calc (1 - X ^ 2) * y3 - 4 * X * y2 + (lam - 2) * y1
        = -(2 * X) * y2 + (1 - X ^ 2) * y3 - (2 * y1 + 2 * X * y2) + lam * y1 := by ring
      _ = 0 := h
  have hXT1 : X * T1 = (X ^ 2 - 1) * y * y1 := by
    have h1 := heuler_chain F
    rw [hF_comp, derivative_pow, hy1] at h1
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h1
    have h2 : C (2 : ℚ) * (X * T1) = C (2 : ℚ) * ((X ^ 2 - 1) * y * y1) := by
      calc C (2 : ℚ) * (X * T1) = C (2 : ℚ) * X * T1 := by ring
        _ = (X ^ 2 - 1) * (C (2 : ℚ) * y * y1) := h1
        _ = C (2 : ℚ) * ((X ^ 2 - 1) * y * y1) := by ring
    exact mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)) h2
  have hX3T2 : C (2 : ℚ) * X ^ 3 * T2 =
      (X ^ 2 - 1) * (X * derivative (X * T1) - X * T1) := by
    have h2 := heuler_chain (eulerOp F)
    have hdiff : derivative (X * T1) = T1 + X * derivative T1 := by
      rw [derivative_mul, derivative_X, one_mul]
    calc C (2 : ℚ) * X ^ 3 * T2
        = X ^ 2 * (C (2 : ℚ) * X * T2) := by ring
      _ = X ^ 2 * ((X ^ 2 - 1) * derivative T1) := by rw [h2]
      _ = (X ^ 2 - 1) * (X * (T1 + X * derivative T1) - X * T1) := by ring
      _ = (X ^ 2 - 1) * (X * derivative (X * T1) - X * T1) := by rw [← hdiff]
  have hX3T2_val : C (2 : ℚ) * X ^ 3 * T2 =
      (X ^ 2 - 1) * ((X ^ 2 + 1) * y * y1 + X * (X ^ 2 - 1) * (y1 ^ 2 + y * y2)) := by
    rw [hX3T2, hXT1]
    have hd : derivative ((X ^ 2 - 1) * y * y1) =
        2 * X * y * y1 + (X ^ 2 - 1) * y1 ^ 2 + (X ^ 2 - 1) * y * y2 := by
      rw [derivative_mul, derivative_mul, derivative_sub, derivative_pow, derivative_X,
        derivative_one, hy1, hy2]
      simp only [Nat.cast_ofNat, map_ofNat, mul_one, sub_zero]; ring
    rw [hd]; ring
  have hX5T3 : C (4 : ℚ) * X ^ 5 * T3 =
      (X ^ 2 - 1) * (X * derivative (C (2 : ℚ) * X ^ 3 * T2) - 3 * (C (2 : ℚ) * X ^ 3 * T2)) := by
    have h3 := heuler_chain (eulerOp (eulerOp F))
    have hdiff : derivative (C (2 : ℚ) * X ^ 3 * T2) =
        C (6 : ℚ) * X ^ 2 * T2 + C (2 : ℚ) * X ^ 3 * derivative T2 := by
      rw [derivative_mul, derivative_C_mul, derivative_pow, derivative_X, mul_one]
      have hc : C (2 : ℚ) * (C ((3 : ℕ) : ℚ) * X ^ (3 - 1)) = C (6 : ℚ) * X ^ 2 := by
        simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl]
        rw [← mul_assoc, ← C_mul]
        congr 1; congr 1; norm_num
      rw [hc]
    have hc22 : C (2 : ℚ) * C (2 : ℚ) = C (4 : ℚ) := by rw [← C_mul]; norm_num
    have hc32 : (3 : ℚ[X]) * C (2 : ℚ) = C (6 : ℚ) := by
      rw [← map_ofNat C 3, ← C_mul]; norm_num
    calc C (4 : ℚ) * X ^ 5 * T3
        = (C (2 : ℚ) * C (2 : ℚ)) * X ^ 5 * T3 := by rw [hc22]
      _ = C (2 : ℚ) * X ^ 4 * (C (2 : ℚ) * X * T3) := by ring
      _ = C (2 : ℚ) * X ^ 4 * ((X ^ 2 - 1) * derivative T2) := by rw [h3]
      _ = (X ^ 2 - 1) * (X * (C (6 : ℚ) * X ^ 2 * T2 + C (2 : ℚ) * X ^ 3 * derivative T2) -
            (3 * C (2 : ℚ)) * X ^ 3 * T2) := by rw [hc32]; ring
      _ = (X ^ 2 - 1) * (X * derivative (C (2 : ℚ) * X ^ 3 * T2) -
            3 * (C (2 : ℚ) * X ^ 3 * T2)) := by rw [← hdiff]; ring
  have hX5T3_val : C (4 : ℚ) * X ^ 5 * T3 =
      (X ^ 2 - 1) * (X * ((2 * X) * ((X ^ 2 + 1) * y * y1 + X * (X ^ 2 - 1) * (y1 ^ 2 + y * y2)) +
        (X ^ 2 - 1) * ((2 * X) * y * y1 + (X ^ 2 + 1) * (y1 ^ 2 + y * y2) +
          (3 * X ^ 2 - 1) * (y1 ^ 2 + y * y2) + X * (X ^ 2 - 1) * (3 * y1 * y2 + y * y3))) -
        3 * ((X ^ 2 - 1) * ((X ^ 2 + 1) * y * y1 + X * (X ^ 2 - 1) * (y1 ^ 2 + y * y2)))) := by
    rw [hX5T3, hX3T2_val]
    have hd_a : derivative ((X ^ 2 + 1) * y * y1) =
        2 * X * y * y1 + (X ^ 2 + 1) * (y1 ^ 2 + y * y2) := by
      rw [derivative_mul, derivative_mul, derivative_add, derivative_pow, derivative_X,
        derivative_one, hy1, hy2]
      simp only [Nat.cast_ofNat, map_ofNat, mul_one, add_zero]; ring
    have hd_b : derivative (X * (X ^ 2 - 1) * (y1 ^ 2 + y * y2)) =
        (3 * X ^ 2 - 1) * (y1 ^ 2 + y * y2) + X * (X ^ 2 - 1) * (3 * y1 * y2 + y * y3) := by
      rw [derivative_mul, derivative_mul, derivative_X, derivative_sub, derivative_pow,
        derivative_X, derivative_one, derivative_add, derivative_pow, derivative_mul,
        hy1, hy2, hy3]
      simp only [Nat.cast_ofNat, map_ofNat, mul_one, one_mul, sub_zero]; ring
    have hd_c : derivative (X ^ 2 - 1 : ℚ[X]) = 2 * X := by
      rw [derivative_sub, derivative_pow, derivative_X, derivative_one]
      simp only [Nat.cast_ofNat, map_ofNat, mul_one, sub_zero]; ring
    rw [derivative_mul, hd_c, derivative_add, hd_a, hd_b]; ring
  have hODE_comp_zero : C (4 : ℚ) * X ^ 3 * ((clausenODE n F).comp uPoly) = 0 := by
    have hexpand : C (4 : ℚ) * X ^ 3 * ((clausenODE n F).comp uPoly) =
        C (4 : ℚ) * X ^ 5 * T3 -
        2 * (X ^ 2 - 1) * (lam * X ^ 3 * y ^ 2 + (2 * lam - 1) * X ^ 2 * (X * T1)) +
        3 * (X ^ 2 - 1) * (C (2 : ℚ) * X ^ 3 * T2) := by
      simp only [clausenODE, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      change C (4 : ℚ) * X ^ 3 * (T3 - C (2 : ℚ) * uPoly *
        (lam * F.comp uPoly + C (2 * (n : ℚ) * (n + 1) - 1) * T1 -
          C (3 : ℚ) * T2 - C (2 : ℚ) * T3)) = _
      rw [hF_comp]
      simp only [uPoly]
      have hC21 : C (2 * (n : ℚ) * (n + 1) - 1) = 2 * lam - 1 := by
        simp only [lam, map_sub, map_mul, map_ofNat, map_one]; ring
      have h1 : C (4 : ℚ) * C (2 : ℚ) * C (1 / 4 : ℚ) = 2 := by
        rw [← C_mul, ← C_mul, show (4 : ℚ) * 2 * (1 / 4) = 2 by norm_num, map_ofNat]
      have hC2 : C (2 : ℚ) = 2 := map_ofNat C 2
      have hC3 : C (3 : ℚ) = 3 := map_ofNat C 3
      have hC4 : C (4 : ℚ) = 4 := map_ofNat C 4
      rw [hC21]
      calc C (4 : ℚ) * X ^ 3 * (T3 - C (2 : ℚ) * (C (1 / 4 : ℚ) * (X ^ 2 - 1)) *
            (lam * y ^ 2 + (2 * lam - 1) * T1 - C (3 : ℚ) * T2 - C (2 : ℚ) * T3))
          = C (4 : ℚ) * X ^ 3 * T3 -
            (C (4 : ℚ) * C (2 : ℚ) * C (1 / 4 : ℚ)) * X ^ 3 * (X ^ 2 - 1) *
              (lam * y ^ 2 + (2 * lam - 1) * T1 - C (3 : ℚ) * T2 - C (2 : ℚ) * T3) := by ring
        _ = C (4 : ℚ) * X ^ 3 * T3 -
            2 * X ^ 3 * (X ^ 2 - 1) *
              (lam * y ^ 2 + (2 * lam - 1) * T1 - 3 * T2 - 2 * T3) := by rw [h1, hC3, hC2]
        _ = C (4 : ℚ) * X ^ 5 * T3 -
            2 * (X ^ 2 - 1) * (lam * X ^ 3 * y ^ 2 + (2 * lam - 1) * X ^ 2 * (X * T1)) +
            3 * (X ^ 2 - 1) * (C (2 : ℚ) * X ^ 3 * T2) := by rw [hC4, hC2]; ring
    rw [hexpand, hX5T3_val, hXT1, hX3T2_val, clausen_ring_identity X y y1 y2 y3 lam, hL, hdL]
    simp
  have hzero_comp : (clausenODE n F).comp uPoly = 0 := by
    have h4x3 : (C (4 : ℚ) * X ^ 3) ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff 3) h0
      simp at this
    exact (mul_eq_zero.mp hODE_comp_zero).resolve_left h4x3
  have hode_F : clausenODE n F = 0 := by
    by_contra hne
    have hdeg_u : 0 < uPoly.natDegree := by
      have : uPoly.coeff 2 = 1 / 4 := by
        simp [uPoly, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one]
      have h2 : 2 ≤ uPoly.natDegree := le_natDegree_of_ne_zero (by rw [this]; norm_num)
      omega
    have hpos_deg : (clausenODE n F).comp uPoly ≠ 0 := by
      intro h0
      have hlc := leadingCoeff_comp (p := clausenODE n F) (q := uPoly) (by omega)
      rw [h0, leadingCoeff_zero] at hlc
      have hlc_p : (clausenODE n F).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
      have hlc_u : uPoly.leadingCoeff ≠ 0 :=
        leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg_u)
      exact mul_ne_zero hlc_p (pow_ne_zero _ hlc_u) hlc.symm
    exact hpos_deg hzero_comp
  rw [← hF_comp, clausenODE_unique n F hode_F hF0]

/-! ### Part 2: Term-by-Term Congruence `a((p - 1)/2) ≡ Q_{(p-1)/2}(-16) [MOD p^2]` -/

private lemma four_pow_mul_fac_sq_mul_choose_prod (n k : ℕ) (hk : k ≤ n) :
    (4 : ℤ) ^ k * ((k.factorial : ℤ) ^ 2) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) =
      ∏ j ∈ Finset.range k, (((2 * n + 1 : ℤ) ^ 2) - ((2 * j + 1 : ℤ) ^ 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    rw [Finset.prod_range_succ, ← ih hkle]
    have h1 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := succ_mul_choose_eq n k
    have h2 : (k + 1) * (n + k + 1).choose (k + 1) = (n + k + 1) * (n + k).choose k :=
      mul_choose_succ (n + k) k
    have h1z : ((k + 1 : ℤ)) * (n.choose (k + 1) : ℤ) = ((n : ℤ) - k) * (n.choose k : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) h1
      push_cast [Nat.cast_sub hkle] at h
      exact h
    have h2z : ((k + 1 : ℤ)) * ((n + (k + 1)).choose (k + 1) : ℤ) =
        ((n : ℤ) + k + 1) * ((n + k).choose k : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) h2
      push_cast at h
      simpa [add_assoc] using h
    have hfac : ((k + 1).factorial : ℤ) = (k + 1 : ℤ) * (k.factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ]
    calc (4 : ℤ) ^ k * 4 * (((k + 1 : ℤ) * k.factorial) ^ 2) *
          (n.choose (k + 1) : ℤ) * ((n + (k + 1)).choose (k + 1) : ℤ)
        = (4 : ℤ) ^ k * (k.factorial : ℤ) ^ 2 * 4 *
          (((k + 1 : ℤ) * (n.choose (k + 1) : ℤ)) *
           ((k + 1 : ℤ) * ((n + (k + 1)).choose (k + 1) : ℤ))) := by ring
      _ = (4 : ℤ) ^ k * (k.factorial : ℤ) ^ 2 * 4 *
          ((((n : ℤ) - k) * (n.choose k : ℤ)) * (((n : ℤ) + k + 1) * ((n + k).choose k : ℤ))) := by
          rw [h1z, h2z]
      _ = (4 : ℤ) ^ k * (k.factorial : ℤ) ^ 2 * (n.choose k : ℤ) * ((n + k).choose k : ℤ) *
          ((2 * (n : ℤ) + 1) ^ 2 - (2 * (k : ℤ) + 1) ^ 2) := by ring

private lemma four_pow_mul_odd_prod_sq (k : ℕ) :
    (4 : ℤ) ^ k * (∏ j ∈ Finset.range k, ((2 * j + 1 : ℤ) ^ 2)) =
      ((k.factorial : ℤ) ^ 2) * ((2 * k).choose k : ℤ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hrec : ((k + 1 : ℤ)) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
        2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) (centralBinom_rec k)
      push_cast at h; exact h
    have hfac : ((k + 1).factorial : ℤ) = (k + 1 : ℤ) * (k.factorial : ℤ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    calc (4 : ℤ) ^ k * 4 * ((∏ j ∈ Finset.range k, (2 * (j : ℤ) + 1) ^ 2) * (2 * (k : ℤ) + 1) ^ 2)
        = ((4 : ℤ) ^ k * ∏ j ∈ Finset.range k, (2 * (j : ℤ) + 1) ^ 2) *
          (2 * (2 * (k : ℤ) + 1)) ^ 2 := by ring
      _ = ((k.factorial : ℤ) ^ 2 * ((2 * k).choose k : ℤ) ^ 2) *
          (2 * (2 * (k : ℤ) + 1)) ^ 2 := by rw [ih]
      _ = (k.factorial : ℤ) ^ 2 * (2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ)) ^ 2 := by ring
      _ = (k.factorial : ℤ) ^ 2 * (((k + 1 : ℤ) * ((2 * (k + 1)).choose (k + 1) : ℤ)) ^ 2) := by
          rw [← hrec]
      _ = (((k + 1).factorial : ℤ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℤ) ^ 2 := by
          rw [hfac]; ring

/-- The integer Clausen sum `C_n = ∑_{k=0}^n (-16)^k C(n, k) C(n + k, k) C(2k, k)`. -/
def clausenSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * ((2 * k).choose k : ℤ)

/-- **Term-by-term congruence modulo `p^2`**:
For every odd prime `p`, `a((p - 1)/2) ≡ clausenSum ((p - 1)/2) [ZMOD p^2]`. -/
theorem a_half_modEq_clausen {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (a ((p - 1) / 2) : ℤ) ≡ clausenSum ((p - 1) / 2) [ZMOD (p : ℤ) ^ 2] := by
  set n := (p - 1) / 2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2n1 : (2 * n + 1 : ℤ) = (p : ℤ) := by omega
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((2 * k).choose k : ℤ) ^ 3) ≡
        (-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * ((2 * k).choose k : ℤ)
        [ZMOD (p : ℤ) ^ 2] := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkle : k ≤ n := by omega
    have hprod := four_pow_mul_fac_sq_mul_choose_prod n k hkle
    rw [h2n1] at hprod
    have hmod_prod : (∏ j ∈ Finset.range k, ((p : ℤ) ^ 2 - (2 * (j : ℤ) + 1) ^ 2)) ≡
        (-1 : ℤ) ^ k * (∏ j ∈ Finset.range k, ((2 * (j : ℤ) + 1) ^ 2)) [ZMOD (p : ℤ) ^ 2] := by
      clear hprod hk hkle
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ (-1 : ℤ) j]
        have hj : ((p : ℤ) ^ 2 - (2 * (j : ℤ) + 1) ^ 2) ≡ -((2 * (j : ℤ) + 1) ^ 2)
            [ZMOD (p : ℤ) ^ 2] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-1, by ring⟩
        have hmul := ih.mul hj
        have hrhs : (-1 : ℤ) ^ j * (∏ x ∈ Finset.range j, (2 * (x : ℤ) + 1) ^ 2) *
            -((2 * (j : ℤ) + 1) ^ 2) =
            (-1 : ℤ) ^ j * (-1) * ((∏ x ∈ Finset.range j, (2 * (x : ℤ) + 1) ^ 2) *
              (2 * (j : ℤ) + 1) ^ 2) := by ring
        rw [hrhs] at hmul
        exact hmul
    have hmul4 : ((k.factorial : ℤ) ^ 2) *
        ((-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) ≡
        ((k.factorial : ℤ) ^ 2) * (((2 * k).choose k : ℤ) ^ 2) [ZMOD (p : ℤ) ^ 2] := by
      have h1 : ((k.factorial : ℤ) ^ 2) *
          ((-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) =
          (-4 : ℤ) ^ k * ((4 : ℤ) ^ k * ((k.factorial : ℤ) ^ 2) *
            (n.choose k : ℤ) * ((n + k).choose k : ℤ)) := by
        have h16 : (-16 : ℤ) ^ k = (-4 : ℤ) ^ k * (4 : ℤ) ^ k := by
          rw [← mul_pow]; norm_num
        rw [h16]; ring
      have h2 : (-4 : ℤ) ^ k * ((-1 : ℤ) ^ k * (∏ j ∈ Finset.range k, ((2 * (j : ℤ) + 1) ^ 2))) =
          ((k.factorial : ℤ) ^ 2) * (((2 * k).choose k : ℤ) ^ 2) := by
        rw [← four_pow_mul_odd_prod_sq k]
        have h4 : (-4 : ℤ) ^ k * (-1 : ℤ) ^ k = (4 : ℤ) ^ k := by
          rw [← mul_pow]; norm_num
        calc (-4 : ℤ) ^ k * ((-1 : ℤ) ^ k * (∏ j ∈ Finset.range k, ((2 * (j : ℤ) + 1) ^ 2)))
            = ((-4 : ℤ) ^ k * (-1 : ℤ) ^ k) * (∏ j ∈ Finset.range k, ((2 * (j : ℤ) + 1) ^ 2)) := by ring
          _ = _ := by rw [h4]
      rw [h1, hprod, ← h2]
      exact Int.ModEq.mul_left ((-4 : ℤ) ^ k) hmod_prod
    have hcop_nat : Nat.Coprime (p ^ 2) (k.factorial ^ 2) := by
      have hndvd : ¬ p ∣ k.factorial := by
        rw [Nat.Prime.dvd_factorial hp]; omega
      exact ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left 2).pow_right 2
    have hdvd : ((p : ℤ) ^ 2) ∣ ((k.factorial : ℤ) ^ 2) *
        ((((2 * k).choose k : ℤ) ^ 2) -
          (-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) := by
      rw [mul_sub]
      exact Int.modEq_iff_dvd.mp hmul4
    have hcop_int : IsCoprime ((p : ℤ) ^ 2) ((k.factorial : ℤ) ^ 2) := by
      exact_mod_cast hcop_nat.isCoprime
    have hdvd' : ((p : ℤ) ^ 2) ∣ ((((2 * k).choose k : ℤ) ^ 2) -
        (-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) :=
      hcop_int.dvd_of_dvd_mul_left hdvd
    have hsq : (((2 * k).choose k : ℤ) ^ 2) ≡
        (-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ) [ZMOD (p : ℤ) ^ 2] :=
      (Int.modEq_iff_dvd.mpr hdvd').symm
    have hcube := hsq.mul_right ((2 * k).choose k : ℤ)
    simpa [pow_succ] using hcube
  unfold a clausenSum
  push_cast
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s,
      (((2 * k).choose k : ℤ) ^ 3) ≡
        (-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * ((2 * k).choose k : ℤ)
        [ZMOD (p : ℤ) ^ 2]) →
      (∑ k ∈ s, (((2 * k).choose k : ℤ) ^ 3)) ≡
      (∑ k ∈ s, (-16 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * ((2 * k).choose k : ℤ))
      [ZMOD (p : ℤ) ^ 2] := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (hs x (Finset.mem_insert_self x s)).add
        (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
  exact hsum (Finset.range (n + 1)) hterm

/-! ### Part 3: Quadratic Extensions `QuadA R` (`R[α]/(α² - α + 2)`) and `QuadExt R d` -/

/-- The quadratic extension `R[α]/(α² - α + 2)` for any commutative ring `R`.
Here `w = 2α - 1` satisfies `w² = -7`. -/
@[ext]
structure QuadA (R : Type*) where
  re : R
  im : R

namespace QuadA

variable {R : Type*} [CommRing R]

instance : Zero (QuadA R) := ⟨⟨0, 0⟩⟩
instance : One (QuadA R) := ⟨⟨1, 0⟩⟩
instance : Add (QuadA R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadA R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadA R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadA R) :=
  ⟨fun x y => ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : QuadA R).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadA R).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadA R).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadA R).im = 0 := rfl
@[simp] lemma add_re (x y : QuadA R) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadA R) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadA R) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadA R) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadA R) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadA R) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadA R) : (x * y).re = x.re * y.re - 2 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadA R) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

instance : CommRing (QuadA R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by
    ext
    · change ((n : ℤ) : R) = (n : R); exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    ext
    · change ((Int.negSucc n : ℤ) : R) = -((n + 1 : ℕ) : R)
      exact Int.cast_negSucc n
    · change (0 : R) = -0; simp

@[simp] lemma natCast_re (n : ℕ) : ((n : QuadA R)).re = (n : R) := rfl
@[simp] lemma natCast_im (n : ℕ) : ((n : QuadA R)).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : ((z : QuadA R)).re = (z : R) := rfl
@[simp] lemma intCast_im (z : ℤ) : ((z : QuadA R)).im = 0 := rfl

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : QuadA R).re = OfNat.ofNat n := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : QuadA R).im = 0 := rfl

/-- Canonical embedding `R →+* QuadA R`. -/
def of (R : Type*) [CommRing R] : R →+* QuadA R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma of_re (r : R) : (of R r).re = r := rfl
@[simp] lemma of_im (r : R) : (of R r).im = 0 := rfl

/-- Functorial ring homomorphism `QuadA R →+* QuadA S` induced by `f : R →+* S`. -/
def map {S : Type*} [CommRing S] (f : R →+* S) : QuadA R →+* QuadA S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [map_sub, map_add, map_mul, map_ofNat]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [map_add]

instance instCharP (p : ℕ) [CharP R p] : CharP (QuadA R) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : ((n : QuadA R).re) = 0 := congrArg QuadA.re h
      rw [natCast_re] at hre
      exact (CharP.cast_eq_zero_iff R p n).mp hre
    · intro h
      ext
      · rw [natCast_re]; exact (CharP.cast_eq_zero_iff R p n).mpr h
      · rw [natCast_im]; rfl

/-- The generator `α` with `α² = α - 2`. -/
def alpha : QuadA R := ⟨0, 1⟩

/-- The element `w = 2α - 1` with `w² = -7`. -/
def w : QuadA R := ⟨-1, 2⟩

lemma alpha_sq : (alpha : QuadA R) ^ 2 = alpha - 2 := by
  ext <;> simp [alpha, pow_two]

lemma w_eq : (w : QuadA R) = 2 * alpha - 1 := by
  ext <;> simp [w, alpha]

lemma w_sq : (w : QuadA R) ^ 2 = -7 := by
  ext <;> simp [w, pow_two] <;> ring

end QuadA

/-- Simple square-root extension `R[c]/(c² - d)` for any commutative ring `R` and `d : R`. -/
@[ext]
structure QuadExt (R : Type*) (d : R) where
  re : R
  im : R

namespace QuadExt

variable {R : Type*} [CommRing R] {d : R}

instance : Zero (QuadExt R d) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt R d) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt R d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExt R d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExt R d) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadExt R d) :=
  ⟨fun x y => ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : QuadExt R d).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadExt R d).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadExt R d).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadExt R d).im = 0 := rfl
@[simp] lemma add_re (x y : QuadExt R d) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadExt R d) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadExt R d) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadExt R d) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadExt R d) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadExt R d) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadExt R d) : (x * y).re = x.re * y.re + d * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadExt R d) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing (QuadExt R d) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by
    ext
    · change ((n : ℤ) : R) = (n : R); exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    ext
    · change ((Int.negSucc n : ℤ) : R) = -((n + 1 : ℕ) : R)
      exact Int.cast_negSucc n
    · change (0 : R) = -0; simp

@[simp] lemma natCast_re (n : ℕ) : ((n : QuadExt R d)).re = (n : R) := rfl
@[simp] lemma natCast_im (n : ℕ) : ((n : QuadExt R d)).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : ((z : QuadExt R d)).re = (z : R) := rfl
@[simp] lemma intCast_im (z : ℤ) : ((z : QuadExt R d)).im = 0 := rfl
@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : QuadExt R d).re = OfNat.ofNat n := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : QuadExt R d).im = 0 := rfl

def of (R : Type*) [CommRing R] (d : R) : R →+* QuadExt R d where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma of_re (r : R) : (of R d r).re = r := rfl
@[simp] lemma of_im (r : R) : (of R d r).im = 0 := rfl

instance instCharP (p : ℕ) [CharP R p] : CharP (QuadExt R d) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : ((n : QuadExt R d).re) = 0 := congrArg QuadExt.re h
      rw [natCast_re] at hre
      exact (CharP.cast_eq_zero_iff R p n).mp hre
    · intro h
      ext
      · rw [natCast_re]; exact (CharP.cast_eq_zero_iff R p n).mpr h
      · rw [natCast_im]; rfl

/-- The adjoined square root `gen` with `gen² = of R d d`. -/
def gen : QuadExt R d := ⟨0, 1⟩

lemma gen_sq : (gen : QuadExt R d) ^ 2 = of R d d := by
  ext <;> simp [gen, of, pow_two]

end QuadExt

/-! ### Part 4: Universal Characteristic-`p` Polynomial Substitution Lemma & Mod-`X^m` Toolkit -/

private lemma X_pow_dvd_iff_coeff_eq_zero {R : Type*} [CommRing R] (m : ℕ) (P : R[X]) :
    X ^ m ∣ P ↔ ∀ k < m, P.coeff k = 0 :=
  Polynomial.X_pow_dvd_iff

private lemma X_pow_dvd_derivative {R : Type*} [CommRing R] {m : ℕ} {P Q : R[X]}
    (h : X ^ (m + 1) ∣ P - Q) : X ^ m ∣ derivative P - derivative Q := by
  rw [X_pow_dvd_iff_coeff_eq_zero] at h ⊢
  intro k hk
  rw [coeff_sub, coeff_derivative, coeff_derivative]
  have h1 := h (k + 1) (by omega)
  rw [coeff_sub, sub_eq_zero] at h1
  rw [h1, sub_self]

private lemma X_pow_dvd_of_mul_unit_const {R : Type*} [CommRing R] {m : ℕ} {D U : R[X]}
    (hu : IsUnit (U.coeff 0)) (h : X ^ m ∣ D * U) : X ^ m ∣ D := by
  rw [X_pow_dvd_iff_coeff_eq_zero] at h ⊢
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h0 := h k hk
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D.coeff i * U.coeff j),
      Finset.sum_range_succ] at h0
    have hrest : ∑ i ∈ Finset.range k, D.coeff i * U.coeff (k - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ih i hi (lt_trans hi hk), zero_mul]
    rw [hrest, zero_add, Nat.sub_self] at h0
    exact (hu.mul_left_eq_zero).mp h0

private lemma X_pow_dvd_cancel_X_pow {R : Type*} [CommRing R] {a m : ℕ} {D : R[X]}
    (h : X ^ (a + m) ∣ X ^ a * D) : X ^ m ∣ D := by
  rw [X_pow_dvd_iff_coeff_eq_zero] at h ⊢
  intro k hk
  have h1 := h (a + k) (by omega)
  rw [coeff_X_pow_mul'] at h1
  simpa [show a ≤ a + k by omega] using h1

private lemma pow_prime_sub_one_dvd_X_pow_two_mul {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] (hp : Nat.Prime p) {P : R[X]} (h0 : P.coeff 0 = 1) (h1 : P.coeff 1 = 0) :
    X ^ (2 * p) ∣ P ^ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : X ^ 2 ∣ P - 1 := by
    rw [X_pow_dvd_iff_coeff_eq_zero]
    intro k hk
    rcases k with _ | _ | k
    · simp [h0]
    · simp [coeff_one, h1]
    · omega
  obtain ⟨Q, hQ⟩ := hdvd
  have hP : P = 1 + X ^ 2 * Q := eq_add_of_sub_eq' hQ
  rw [hP, add_pow_char, one_pow, mul_pow, ← pow_mul]
  refine ⟨Q ^ p, ?_⟩
  ring

private lemma pow_prime_sub_const_dvd_X_pow {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] (hp : Nat.Prime p) {P : R[X]} (c : R) (h0 : P.coeff 0 = c) :
    X ^ p ∣ P ^ p - C (c ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : X ^ 1 ∣ P - C c := by
    rw [X_pow_dvd_iff_coeff_eq_zero]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [h0]
  obtain ⟨Q, hQ⟩ := hdvd
  have hP : P = C c + X * Q := by
    rw [pow_one] at hQ
    exact eq_add_of_sub_eq' hQ
  rw [hP, add_pow_char, ← C_pow, mul_pow]
  refine ⟨Q ^ p, ?_⟩
  ring

/-- **Universal Characteristic-`p` Polynomial Substitution Lemma**:
In any commutative ring `R` of prime characteristic `p`, if `S ∈ R[X]` satisfies `S(0) = 0` and
`S'(0) = γ`, then `(F.comp S * derivative S).coeff (p - 1) = γ ^ p * F.coeff (p - 1)`. -/
theorem coeff_pred_comp_mul_deriv {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] (hp : Nat.Prime p) (F S : R[X]) {γ : R}
    (hS0 : S.coeff 0 = 0) (hS1 : S.coeff 1 = γ) :
    (F.comp S * derivative S).coeff (p - 1) = γ ^ p * F.coeff (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hXdvd : X ∣ S := by
    rw [Polynomial.X_dvd_iff]; exact hS0
  obtain ⟨Q, hQ⟩ := hXdvd
  have hQ0 : Q.coeff 0 = γ := by
    have h1 := congrArg (fun f => f.coeff 1) hQ
    rw [coeff_X_mul] at h1
    rw [← h1, hS1]
  set N := max p (F.natDegree + 1)
  have hF_eq : F = ∑ k ∈ Finset.range N, C (F.coeff k) * X ^ k := by
    ext j
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j < N
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb; rw [Finset.mem_range] at hb; simp [show j ≠ b by omega]
  have hp2 : 2 ≤ p := hp.two_le
  have hterm : ∀ k : ℕ, (S ^ k * derivative S).coeff (p - 1) =
      if k = p - 1 then γ ^ p else 0 := by
    intro k
    by_cases hlt : k < p - 1
    · rw [if_neg (by omega)]
      have hd : derivative (S ^ (k + 1)) = C ((k + 1 : ℕ) : R) * (S ^ k * derivative S) := by
        rw [derivative_pow]
        simp only [Nat.add_sub_cancel]
        ring
      have h0 : (derivative (S ^ (k + 1))).coeff (p - 1) = 0 := by
        rw [coeff_derivative, show p - 1 + 1 = p by omega]
        have hpR : ((p - 1 : ℕ) : R) + 1 = (p : R) := by
          rw [← Nat.cast_succ, show (p - 1).succ = p by omega]
        rw [hpR, CharP.cast_eq_zero R p, mul_zero]
      rw [hd, coeff_C_mul] at h0
      have hcop : Nat.Coprime (k + 1) p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega))).symm
      have hbez : ∃ u v : ℤ, (k + 1 : ℤ) * u + (p : ℤ) * v = 1 :=
        ⟨Nat.gcdA (k + 1) p, Nat.gcdB (k + 1) p, by
          have := Nat.gcd_eq_gcd_ab (k + 1) p
          rw [hcop.gcd_eq_one] at this
          push_cast at this
          linarith⟩
      obtain ⟨u, v, huv⟩ := hbez
      have huR : ((k + 1 : ℕ) : R) * (u : R) = 1 := by
        have hcast := congrArg (Int.cast : ℤ → R) huv
        push_cast at hcast
        rw [CharP.cast_eq_zero R p, zero_mul, add_zero] at hcast
        simpa using hcast
      calc (S ^ k * derivative S).coeff (p - 1)
          = (u : R) * (((k + 1 : ℕ) : R) * (S ^ k * derivative S).coeff (p - 1)) := by
            rw [← mul_assoc, mul_comm (u : R), huR, one_mul]
        _ = (u : R) * 0 := by rw [h0]
        _ = 0 := mul_zero _
    · by_cases heq : k = p - 1
      · subst heq
        rw [if_pos rfl, hQ, mul_pow]
        have hderiv : derivative (X * Q) = Q + X * derivative Q := by
          rw [derivative_mul, derivative_X, one_mul]
        rw [hderiv, mul_add, coeff_add]
        have h1 : (X ^ (p - 1) * Q ^ (p - 1) * Q).coeff (p - 1) = γ ^ p := by
          rw [mul_assoc, ← pow_succ, show p - 1 + 1 = p by omega, coeff_X_pow_mul']
          simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
          rw [← coeff_zero_eq_eval_zero, hQ0]
        have h2 : (X ^ (p - 1) * Q ^ (p - 1) * (X * derivative Q)).coeff (p - 1) = 0 := by
          have hp1 : (X : R[X]) ^ p = X ^ (p - 1) * X := by
            rw [← pow_succ, show p - 1 + 1 = p by omega]
          have : X ^ (p - 1) * Q ^ (p - 1) * (X * derivative Q) =
              X ^ p * (Q ^ (p - 1) * derivative Q) := by
            rw [hp1]; ring
          rw [this, coeff_X_pow_mul']
          simp [show ¬ (p ≤ p - 1) by omega]
        rw [h1, h2, add_zero]
      · rw [if_neg heq, hQ, mul_pow]
        have hgt : p - 1 < k := by omega
        rw [mul_assoc, coeff_X_pow_mul']
        simp [show ¬ (k ≤ p - 1) by omega]
  conv_lhs => rw [hF_eq]
  rw [Polynomial.sum_comp, Finset.sum_mul, finsetSum_coeff]
  have hmem : p - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (p - 1)]
  · simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [mul_assoc, coeff_C_mul, hterm, if_pos rfl, mul_comm]
  · intro k _ hkne
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [mul_assoc, coeff_C_mul, hterm, if_neg hkne, mul_zero]
  · intro h; exact absurd hmem h

/-! ### Part 5: Mod-`p` Legendre Identity & Pure-Polynomial CM(`-7`) + 2-Isogeny Vanishing -/

private lemma choose_pred_zmod {p : ℕ} (hp : Nat.Prime p) :
    ∀ k, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hpas : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      conv_lhs => rw [hp1]
      exact Nat.choose_succ_succ (p - 1) j
    have hdvd : p ∣ p.choose (j + 1) := Nat.Prime.dvd_choose_self hp (by omega) (by omega)
    have hzero : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hpas, Nat.cast_add, ih (by omega)] at hzero
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right hzero

/-- Exact binomial congruence mod `p`: for `n = (p - 1)/2` and `0 ≤ k ≤ n`,
`(-1)^n * 4^k * C(2(n - k), n - k) = C(n + k, k)` in `ZMod p`. -/
private lemma four_pow_centralBinom_zmod {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    ∀ k ≤ (p - 1) / 2,
      ((-1 : ZMod p) ^ ((p - 1) / 2)) * (4 : ZMod p) ^ k *
        (((2 * ((p - 1) / 2 - k)).choose ((p - 1) / 2 - k) : ℕ) : ZMod p) =
        ((((p - 1) / 2 + k).choose k : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set n := (p - 1) / 2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2n : 2 * n = p - 1 := by omega
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, mul_one, Nat.sub_zero, add_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [h2n, choose_pred_zmod hp n (by omega), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  | succ k ih =>
    intro hk
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    have hprev := ih hkle
    set m := n - (k + 1)
    have hm1 : n - k = m + 1 := by omega
    have hrec_lhs : ((m : ZMod p) + 1) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ZMod p) =
        (2 : ZMod p) * (2 * (m : ZMod p) + 1) * (((2 * m).choose m : ℕ) : ZMod p) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) (centralBinom_rec m)
      push_cast at h; exact h
    have hrec_rhs : ((k : ZMod p) + 1) * ((((n + (k + 1)).choose (k + 1)) : ℕ) : ZMod p) =
        ((n : ZMod p) + k + 1) * ((((n + k).choose k) : ℕ) : ZMod p) := by
      have h := mul_choose_succ (n + k) k
      have hc := congrArg (Nat.cast : ℕ → ZMod p) h
      push_cast at hc; simpa [add_assoc] using hc
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have h2m2 : (2 : ZMod p) * ((m : ZMod p) + 1) = -(2 * ((n : ZMod p) + k + 1)) := by
      have hnat : 2 * (m + 1) + 2 * (n + k + 1) = 2 * p := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hnat
      push_cast at hc; rw [hp0, mul_zero] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have h2m1 : (2 * (m : ZMod p) + 1) = -(2 * ((k : ZMod p) + 1)) := by
      have hnat : (2 * m + 1) + 2 * (k + 1) = p := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hnat
      push_cast at hc; rw [hp0] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have h2k1_ne : (2 : ZMod p) * ((k : ZMod p) + 1) ≠ 0 := by
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0; exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      have hk1ne : ((k : ZMod p) + 1) ≠ 0 := by
        intro h0
        have h0' : ((k + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h0
        exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)) ((ZMod.natCast_eq_zero_iff _ p).mp h0')
      exact mul_ne_zero h2ne hk1ne
    apply mul_left_cancel₀ h2k1_ne
    rw [mul_assoc (2 : ZMod p) ((k : ZMod p) + 1) ((((n + (k + 1)).choose (k + 1)) : ℕ) : ZMod p),
      hrec_rhs, ← hprev, hm1]
    calc (2 : ZMod p) * ((k : ZMod p) + 1) *
          ((-1 : ZMod p) ^ n * (4 : ZMod p) ^ (k + 1) * (((2 * m).choose m : ℕ) : ZMod p))
        = (-1 : ZMod p) ^ n * (4 : ZMod p) ^ k * (2 : ZMod p) *
          ((2 : ZMod p) * (2 * ((k : ZMod p) + 1)) * (((2 * m).choose m : ℕ) : ZMod p)) := by
          rw [pow_succ]; ring
      _ = (-1 : ZMod p) ^ n * (4 : ZMod p) ^ k * (2 : ZMod p) *
          (-((2 : ZMod p) * (2 * (m : ZMod p) + 1) * (((2 * m).choose m : ℕ) : ZMod p))) := by
          rw [h2m1]; ring
      _ = (-1 : ZMod p) ^ n * (4 : ZMod p) ^ k *
          (-((2 : ZMod p) * ((m : ZMod p) + 1)) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ZMod p)) := by
          rw [← hrec_lhs]; ring
      _ = (-1 : ZMod p) ^ n * (4 : ZMod p) ^ k *
          ((2 * ((n : ZMod p) + k + 1)) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ZMod p)) := by
          rw [h2m2, neg_neg]
      _ = (2 : ZMod p) * (((n : ZMod p) + k + 1) *
          ((-1 : ZMod p) ^ n * (4 : ZMod p) ^ k * (((2 * (m + 1)).choose (m + 1) : ℕ) : ZMod p))) := by
          ring

/-- Scaled integer Legendre evaluation:
`scaledLegendreEval n x = ∑_{k=0}^n C(n, k) C(n + k, k) 2^(n - k) (x - 1)^k`. -/
def scaledLegendreEval {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k * (n + k).choose k : ℕ) : R) * (2 : R) ^ (n - k) * (x - 1) ^ k

private lemma scaledLegendreEval_eq_coeff_zmod {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (x : QuadA (ZMod p)) :
    scaledLegendreEval ((p - 1) / 2) x =
      (2 : QuadA (ZMod p)) ^ ((p - 1) / 2) *
        ((1 - C (2 * x) * X + X ^ 2) ^ ((p - 1) / 2)).coeff ((p - 1) / 2) := by
  set n := (p - 1) / 2
  have hpoly : (1 - C (2 * x) * X + X ^ 2 : (QuadA (ZMod p))[X]) =
      C (-2 * (x - 1)) * X + (1 - X) ^ 2 := by
    have h1 : C (2 * x) = (2 : (QuadA (ZMod p))[X]) * C x := by simp [map_mul, map_ofNat]
    have h2 : C (-2 * (x - 1)) = -(2 : (QuadA (ZMod p))[X]) * (C x - 1) := by
      simp [map_mul, map_neg, map_sub, map_ofNat, map_one]
    rw [h1, h2]; ring
  rw [hpoly, add_pow, finsetSum_coeff, Finset.mul_sum]
  unfold scaledLegendreEval
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkle : k ≤ n := by omega
  have hcoeff : ((C (-2 * (x - 1)) * X) ^ k * ((1 - X : (QuadA (ZMod p))[X]) ^ 2) ^ (n - k) *
      (n.choose k : (QuadA (ZMod p))[X])).coeff n =
      (-2 * (x - 1)) ^ k *
        ((-1 : QuadA (ZMod p)) ^ (n - k) * (((2 * (n - k)).choose (n - k) : ℕ) : QuadA (ZMod p))) *
        (n.choose k : QuadA (ZMod p)) := by
    rw [mul_pow, ← C_pow, ← pow_mul,
      show (n.choose k : (QuadA (ZMod p))[X]) = C (n.choose k : QuadA (ZMod p)) by simp]
    have hrearr : C ((-2 * (x - 1)) ^ k) * X ^ k * (1 - X) ^ (2 * (n - k)) *
          C (n.choose k : QuadA (ZMod p)) =
        C ((-2 * (x - 1)) ^ k * (n.choose k : QuadA (ZMod p))) *
          (X ^ k * (1 - X) ^ (2 * (n - k))) := by
      rw [map_mul]; ring
    rw [hrearr, coeff_C_mul, coeff_X_pow_mul']
    simp only [hkle, ↓reduceIte]
    have h1sub : ∀ M r : ℕ, ((1 - X : (QuadA (ZMod p))[X]) ^ M).coeff r =
        (-1 : QuadA (ZMod p)) ^ r * (M.choose r : QuadA (ZMod p)) := by
      intro M r
      have h1 : (1 - X : (QuadA (ZMod p))[X]) = (-X) + 1 := by ring
      rw [h1, add_pow, finsetSum_coeff]
      by_cases hr : r ≤ M
      · rw [Finset.sum_eq_single r]
        · rw [one_pow, mul_one, show (-X : (QuadA (ZMod p))[X]) = C (-1 : QuadA (ZMod p)) * X by simp,
            mul_pow, ← C_pow,
            show (M.choose r : (QuadA (ZMod p))[X]) = C (M.choose r : QuadA (ZMod p)) by simp]
          have : C ((-1 : QuadA (ZMod p)) ^ r) * X ^ r * C (M.choose r : QuadA (ZMod p)) =
              C ((-1 : QuadA (ZMod p)) ^ r * (M.choose r : QuadA (ZMod p))) * X ^ r := by
            rw [map_mul]; ring
          rw [this, coeff_C_mul, coeff_X_pow_self, mul_one]
        · intro b _ hbr
          rw [one_pow, mul_one, show (-X : (QuadA (ZMod p))[X]) = C (-1 : QuadA (ZMod p)) * X by simp,
            mul_pow, ← C_pow,
            show (M.choose b : (QuadA (ZMod p))[X]) = C (M.choose b : QuadA (ZMod p)) by simp]
          have : C ((-1 : QuadA (ZMod p)) ^ b) * X ^ b * C (M.choose b : QuadA (ZMod p)) =
              C ((-1 : QuadA (ZMod p)) ^ b * (M.choose b : QuadA (ZMod p))) * X ^ b := by
            rw [map_mul]; ring
          rw [this, coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hbr), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [Finset.sum_eq_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · intro b hb
          rw [Finset.mem_range] at hb
          rw [one_pow, mul_one, show (-X : (QuadA (ZMod p))[X]) = C (-1 : QuadA (ZMod p)) * X by simp,
            mul_pow, ← C_pow,
            show (M.choose b : (QuadA (ZMod p))[X]) = C (M.choose b : QuadA (ZMod p)) by simp]
          have : C ((-1 : QuadA (ZMod p)) ^ b) * X ^ b * C (M.choose b : QuadA (ZMod p)) =
              C ((-1 : QuadA (ZMod p)) ^ b * (M.choose b : QuadA (ZMod p))) * X ^ b := by
            rw [map_mul]; ring
          rw [this, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    rw [h1sub (2 * (n - k)) (n - k)]
    ring
  rw [hcoeff]
  have hbin := congrArg (QuadA.of (ZMod p)) (four_pow_centralBinom_zmod hp hp2 k hkle)
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast] at hbin
  have h2n : (2 : QuadA (ZMod p)) ^ n = (2 : QuadA (ZMod p)) ^ (n - k) * (2 : QuadA (ZMod p)) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkle]
  have hneg : (-1 : QuadA (ZMod p)) ^ k * (-1 : QuadA (ZMod p)) ^ (n - k) = (-1 : QuadA (ZMod p)) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkle]
  have h24 : (2 : QuadA (ZMod p)) ^ k * (-2 * (x - 1)) ^ k =
      (-1 : QuadA (ZMod p)) ^ k * (4 : QuadA (ZMod p)) ^ k * (x - 1) ^ k := by
    have : (-2 * (x - 1) : QuadA (ZMod p)) = (-1) * 2 * (x - 1) := by ring
    rw [this, mul_pow, mul_pow]
    have h4 : (2 : QuadA (ZMod p)) ^ k * (2 : QuadA (ZMod p)) ^ k = (4 : QuadA (ZMod p)) ^ k := by
      rw [← mul_pow]; norm_num
    calc (2 : QuadA (ZMod p)) ^ k * ((-1 : QuadA (ZMod p)) ^ k * (2 : QuadA (ZMod p)) ^ k * (x - 1) ^ k)
        = (-1 : QuadA (ZMod p)) ^ k * ((2 : QuadA (ZMod p)) ^ k * (2 : QuadA (ZMod p)) ^ k) *
          (x - 1) ^ k := by ring
      _ = _ := by rw [h4]
  push_cast
  calc ((n.choose k : QuadA (ZMod p)) * ((n + k).choose k : QuadA (ZMod p))) *
        (2 : QuadA (ZMod p)) ^ (n - k) * (x - 1) ^ k
      = (n.choose k : QuadA (ZMod p)) * (2 : QuadA (ZMod p)) ^ (n - k) * (x - 1) ^ k *
        ((n + k).choose k : QuadA (ZMod p)) := by ring
    _ = (n.choose k : QuadA (ZMod p)) * (2 : QuadA (ZMod p)) ^ (n - k) * (x - 1) ^ k *
        ((-1 : QuadA (ZMod p)) ^ n * (4 : QuadA (ZMod p)) ^ k *
          ((2 * (n - k)).choose (n - k) : QuadA (ZMod p))) := by rw [← hbin]
    _ = (2 : QuadA (ZMod p)) ^ (n - k) *
        (((-1 : QuadA (ZMod p)) ^ k * (4 : QuadA (ZMod p)) ^ k * (x - 1) ^ k) *
          (-1 : QuadA (ZMod p)) ^ (n - k) * ((2 * (n - k)).choose (n - k) : QuadA (ZMod p)) *
          (n.choose k : QuadA (ZMod p))) := by rw [← hneg]; ring
    _ = (2 : QuadA (ZMod p)) ^ (n - k) * ((2 : QuadA (ZMod p)) ^ k * (-2 * (x - 1)) ^ k *
        ((-1 : QuadA (ZMod p)) ^ (n - k) * ((2 * (n - k)).choose (n - k) : QuadA (ZMod p))) *
        (n.choose k : QuadA (ZMod p))) := by rw [← h24]; ring
    _ = (2 : QuadA (ZMod p)) ^ n * ((-2 * (x - 1)) ^ k *
        ((-1 : QuadA (ZMod p)) ^ (n - k) * ((2 * (n - k)).choose (n - k) : QuadA (ZMod p))) *
        (n.choose k : QuadA (ZMod p))) := by rw [h2n]; ring

private lemma coeff_two_mul_comp_X_sq {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) :
    (F.comp (X ^ 2)).coeff (2 * n) = F.coeff n := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  by_cases hn : n ∈ F.support
  · rw [Finset.sum_eq_single n]
    · simp only [← pow_mul, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro k _ hkn
      simp only [← pow_mul, coeff_C_mul, coeff_X_pow, show 2 * n ≠ 2 * k by omega, ↓reduceIte,
        mul_zero]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.notMem_support_iff.mp hn).symm
    · intro k hk
      have hkn : k ≠ n := fun h => hn (h ▸ hk)
      simp only [← pow_mul, coeff_C_mul, coeff_X_pow, show 2 * n ≠ 2 * k by omega, ↓reduceIte,
        mul_zero]

private lemma zmod7_one_ne_neg_one : (1 : ZMod 7) ≠ -1 := by decide
private lemma zmod7_3_cube : (3 : ZMod 7) ^ 3 = -1 := by decide
private lemma zmod7_5_cube : (5 : ZMod 7) ^ 3 = -1 := by decide
private lemma zmod7_6_cube : (6 : ZMod 7) ^ 3 = -1 := by decide

private lemma neg_seven_euler_eq_neg_one {p : ℕ} (hp : IsA3625 p) (hp5 : 5 ≤ p) :
    (-7 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hp7 : p ≠ 7 := by rcases hp.2 with h | h | h <;> omega
  have hp2 : p ≠ 2 := by omega
  have hleg : legendreSym p (-7 : ℤ) = -1 := by
    have hmul : legendreSym p (-7 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (7 : ℤ) := by
      rw [show (-7 : ℤ) = (-1) * 7 by norm_num, legendreSym.mul]
    rw [hmul, legendreSym.at_neg_one hp2]
    have h7prime : Nat.Prime 7 := by decide
    have : Fact (Nat.Prime 7) := ⟨h7prime⟩
    have hqr := legendreSym.quadratic_reciprocity (by decide : (7 : ℕ) ≠ 2) hp2 hp7.symm
    have h7eq : legendreSym 7 (p : ℤ) = -1 := by
      have hleg_mod : legendreSym 7 (p : ℤ) = legendreSym 7 ((p % 7 : ℕ) : ℤ) := by
        rw [legendreSym.mod 7 (p : ℤ)]
        rfl
      rw [hleg_mod]
      have hval : ∀ a : ℤ, ((a : ZMod 7) ^ 3 = -1) → legendreSym 7 a = -1 := by
        intro a ha
        have he := legendreSym.eq_pow 7 a
        have h72 : 7 / 2 = 3 := rfl
        rw [h72, ha] at he
        have ha0 : (a : ZMod 7) ≠ 0 := by
          intro h0; rw [h0] at ha; norm_num at ha
        rcases legendreSym.eq_one_or_neg_one 7 ha0 with h1 | hm1
        · rw [h1] at he
          exfalso
          exact zmod7_one_ne_neg_one (by simpa using he)
        · exact hm1
      rcases hp.2 with h | h | h
      · rw [h]; exact hval 3 (by rw [Int.cast_ofNat]; exact zmod7_3_cube)
      · rw [h]; exact hval 5 (by rw [Int.cast_ofNat]; exact zmod7_5_cube)
      · rw [h]; exact hval 6 (by rw [Int.cast_ofNat]; exact zmod7_6_cube)
    have hp7_eq : legendreSym p (7 : ℤ) = -((-1 : ℤ) ^ (7 / 2 * (p / 2))) := by
      rw [Nat.cast_ofNat, h7eq] at hqr
      linarith
    rw [hp7_eq]
    have hsign : (ZMod.χ₄ (p : ℤ)) * (-1 : ℤ) ^ (7 / 2 * (p / 2)) = 1 := by
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp2)
      have hoddZ : (p : ℤ) % 2 = 1 := by omega
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h4 | h4
      · have hev : Even (p / 2) := ⟨p / 4, by omega⟩
        have hχ : ZMod.χ₄ (p : ℤ) = 1 := by
          rw [ZMod.χ₄_int_eq_if_mod_four]
          have : (p : ℤ) % 4 = 1 := by omega
          simp [this, hoddZ]
        rw [hχ, one_mul]
        exact (hev.mul_left (7 / 2)).neg_one_pow
      · have hodd2 : Odd (p / 2) := ⟨p / 4, by omega⟩
        have hχ : ZMod.χ₄ (p : ℤ) = -1 := by
          rw [ZMod.χ₄_int_eq_if_mod_four]
          have : (p : ℤ) % 4 = 3 := by omega
          simp [this, hoddZ]
        rw [hχ]
        have hodd3 : Odd (7 / 2 * (p / 2)) := (by decide : Odd (7 / 2)).mul hodd2
        rw [hodd3.neg_one_pow]
        norm_num
    calc (ZMod.χ₄ (p : ℤ)) * -((-1 : ℤ) ^ (7 / 2 * (p / 2)))
        = -((ZMod.χ₄ (p : ℤ)) * (-1 : ℤ) ^ (7 / 2 * (p / 2))) := by ring
      _ = -1 := by rw [hsign]
  have heuler := legendreSym.eq_pow p (-7 : ℤ)
  rw [hleg] at heuler
  have hdiv : p / 2 = (p - 1) / 2 := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp2)
    omega
  rw [← hdiv]
  simpa using heuler.symm

/-- Abstract ring identity for the degree-2 CM(`-7`) endomorphism (instantaneous on 2 ring variables). -/
private lemma cm7_ring_identity {R : Type*} [CommRing R] (a z : R) (ha : a ^ 2 = a - 2) :
    (1 + 21 * z + 112 * z ^ 2) * (1 + (22 - 2 * a) * z + 112 * z ^ 2) ^ 2 =
    (1 + (11 - a) * z) * (1 + (32 - 8 * a) * z + (224 - 112 * a) * z ^ 2) *
      ((1 + (32 - 8 * a) * z + (224 - 112 * a) * z ^ 2) ^ 2 +
       21 * a ^ 2 * z * (1 + (11 - a) * z) * (1 + (32 - 8 * a) * z + (224 - 112 * a) * z ^ 2) +
       112 * a ^ 4 * z ^ 2 * (1 + (11 - a) * z) ^ 2) := by
  have ha4 : a ^ 4 = -3 * a + 2 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = (a - 2) ^ 2 := by rw [ha]
      _ = a ^ 2 - 4 * a + 4 := by ring
      _ = (a - 2) - 4 * a + 4 := by rw [ha]
      _ = -3 * a + 2 := by ring
  rw [ha4, ha]
  have hF1 : (1 + (11 - a) * z) * (1 + (32 - 8 * a) * z + (224 - 112 * a) * z ^ 2) =
      1 + (43 - 9 * a) * z + (560 - 224 * a) * z ^ 2 + (2240 - 1344 * a) * z ^ 3 := by
    calc _ = 1 + (43 - 9 * a) * z + (576 - 232 * a + 8 * a ^ 2) * z ^ 2 +
          (2464 - 1456 * a + 112 * a ^ 2) * z ^ 3 := by ring
      _ = _ := by rw [ha]; ring
  have hsq1 : (1 + (32 - 8 * a) * z + (224 - 112 * a) * z ^ 2) ^ 2 =
      1 + (64 - 16 * a) * z + (1344 - 672 * a) * z ^ 2 +
      (10752 - 8960 * a) * z ^ 3 + (25088 - 37632 * a) * z ^ 4 := by
    calc _ = 1 + (64 - 16 * a) * z + (1472 - 736 * a + 64 * a ^ 2) * z ^ 2 +
          (14336 - 10752 * a + 1792 * a ^ 2) * z ^ 3 +
          (50176 - 50176 * a + 12544 * a ^ 2) * z ^ 4 := by ring
      _ = _ := by rw [ha]; ring
  have hsq2 : (1 + (11 - a) * z) ^ 2 =
      1 + (22 - 2 * a) * z + (119 - 21 * a) * z ^ 2 := by
    calc _ = 1 + (22 - 2 * a) * z + (121 - 22 * a + a ^ 2) * z ^ 2 := by ring
      _ = _ := by rw [ha]; ring
  have hF2 : (1 + (32 - 8 * a) * z + (224 - 112 * a) * z ^ 2) ^ 2 +
      21 * (a - 2) * z * (1 + (11 - a) * z) * (1 + (32 - 8 * a) * z + (224 - 112 * a) * z ^ 2) +
      112 * (-3 * a + 2) * z ^ 2 * (1 + (11 - a) * z) ^ 2 =
      1 + (22 + 5 * a) * z + (140 + 84 * a) * z ^ 2 + (224 + 336 * a) * z ^ 3 := by
    rw [hsq1, hsq2, mul_assoc (21 * (a - 2) * z), hF1]
    calc 1 + (64 - 16 * a) * z + (1344 - 672 * a) * z ^ 2 +
          (10752 - 8960 * a) * z ^ 3 + (25088 - 37632 * a) * z ^ 4 +
          21 * (a - 2) * z * (1 + (43 - 9 * a) * z + (560 - 224 * a) * z ^ 2 +
            (2240 - 1344 * a) * z ^ 3) +
          112 * (-3 * a + 2) * z ^ 2 * (1 + (22 - 2 * a) * z + (119 - 21 * a) * z ^ 2)
        = 1 + (22 + 5 * a) * z + (-238 + 273 * a - 189 * a ^ 2) * z ^ 2 +
          (-7840 + 4368 * a - 4032 * a ^ 2) * z ^ 3 +
          (-42336 + 21168 * a - 21168 * a ^ 2) * z ^ 4 := by ring
      _ = _ := by rw [ha]; ring
  rw [hF1, hF2]
  calc (1 + 21 * z + 112 * z ^ 2) * (1 + (22 - 2 * a) * z + 112 * z ^ 2) ^ 2
      = 1 + (65 - 4 * a) * z + (1744 - 172 * a + 4 * a ^ 2) * z ^ 2 +
        (24724 - 2744 * a + 84 * a ^ 2) * z ^ 3 +
        (195328 - 19264 * a + 448 * a ^ 2) * z ^ 4 +
        (815360 - 50176 * a) * z ^ 5 + 1404928 * z ^ 6 := by ring
    _ = 1 + (65 - 4 * a) * z + (1736 - 168 * a) * z ^ 2 +
        (24556 - 2660 * a) * z ^ 3 + (194432 - 18816 * a) * z ^ 4 +
        (815360 - 50176 * a) * z ^ 5 + 1404928 * z ^ 6 := by rw [ha]; ring
    _ = 1 + (65 - 4 * a) * z + (1646 - 123 * a - 45 * a ^ 2) * z ^ 2 +
        (20804 - 784 * a - 1876 * a ^ 2) * z ^ 3 +
        (137312 + 9744 * a - 28560 * a ^ 2) * z ^ 4 +
        (439040 + 137984 * a - 188160 * a ^ 2) * z ^ 5 +
        (501760 + 451584 * a - 451584 * a ^ 2) * z ^ 6 := by rw [ha]; ring
    _ = (1 + (43 - 9 * a) * z + (560 - 224 * a) * z ^ 2 + (2240 - 1344 * a) * z ^ 3) *
        (1 + (22 + 5 * a) * z + (140 + 84 * a) * z ^ 2 + (224 + 336 * a) * z ^ 3) := by ring

set_option maxHeartbeats 800000 in
/-- **CM(`-7`) Degree-2 Endomorphism Vanishing Theorem** (purely polynomial mod `X^p`!):
For prime `p ≥ 5` with `p % 7 ∈ {3, 5, 6}` and `n = (p - 1)/2`,
`((1 + 21 X² + 112 X⁴)^n).coeff (p - 1) = 0` in `QuadA (ZMod p)`. -/
theorem cm7_hasse_zero {p : ℕ} (hp : IsA3625 p) (hp5 : 5 ≤ p) :
    ((1 + C (21 : QuadA (ZMod p)) * X ^ 2 + C (112 : QuadA (ZMod p)) * X ^ 4) ^ ((p - 1) / 2)).coeff
      (p - 1) = 0 := by
  have : Fact p.Prime := ⟨hp.1⟩
  set R := QuadA (ZMod p)
  set n := (p - 1) / 2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.1.odd_of_ne_two (by omega))
  have h2n : 2 * n = p - 1 := by omega
  have h2n1 : 2 * n + 1 = p := by omega
  set α : R := QuadA.alpha
  set w : R := QuadA.w
  have hp7 : p ≠ 7 := by rcases hp.2 with h | h | h <;> omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0; exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h0
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h | h <;> omega
  have hα_unit : IsUnit α := by
    refine isUnit_iff_exists_inv.mpr ⟨QuadA.of (ZMod p) ((2 : ZMod p)⁻¹) * (1 - α), ?_⟩
    have h2inv : (2 : R) * QuadA.of (ZMod p) ((2 : ZMod p)⁻¹) = 1 := by
      rw [← map_ofNat (QuadA.of (ZMod p)) 2, ← map_mul, mul_inv_cancel₀ h2ne, map_one]
    have hsq : α * (1 - α) = 2 := by
      have := QuadA.alpha_sq (R := ZMod p)
      change α ^ 2 = α - 2 at this
      calc α * (1 - α) = α - α ^ 2 := by ring
        _ = α - (α - 2) := by rw [this]
        _ = 2 := by ring
    calc α * (QuadA.of (ZMod p) (2 : ZMod p)⁻¹ * (1 - α))
        = (α * (1 - α)) * QuadA.of (ZMod p) (2 : ZMod p)⁻¹ := by ring
      _ = 2 * QuadA.of (ZMod p) (2 : ZMod p)⁻¹ := by rw [hsq]
      _ = 1 := h2inv
  have hw_unit : IsUnit w := by
    refine isUnit_iff_exists_inv.mpr ⟨QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) * w, ?_⟩
    have h7inv : (-7 : R) * QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) = 1 := by
      rw [← map_ofNat (QuadA.of (ZMod p)) 7, ← map_neg, ← map_mul, neg_mul_neg,
        mul_inv_cancel₀ h7ne, map_one]
    have hwsq : w ^ 2 = -7 := QuadA.w_sq
    calc w * (QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) * w)
        = w ^ 2 * QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) := by ring
      _ = (-7 : R) * QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) := by rw [hwsq]
      _ = 1 := h7inv
  have hαp_sub : α ^ p - α = -w := by
    have hw_p : w ^ p = -w := by
      have hwsq : w ^ 2 = QuadA.of (ZMod p) (-7) := by
        rw [QuadA.w_sq, map_neg, map_ofNat]
      calc w ^ p = w * (w ^ 2) ^ n := by rw [← pow_mul, ← _root_.pow_succ', h2n1]
        _ = w * (QuadA.of (ZMod p) (-7)) ^ n := by rw [hwsq]
        _ = w * QuadA.of (ZMod p) ((-7 : ZMod p) ^ n) := by rw [← map_pow]
        _ = w * QuadA.of (ZMod p) (-1) := by rw [neg_seven_euler_eq_neg_one hp hp5]
        _ = -w := by rw [map_neg, map_one, mul_neg_one]
    have h2α : (2 : R) * α = w + 1 := by
      have := QuadA.w_eq (R := ZMod p)
      change w = 2 * α - 1 at this
      calc (2 : R) * α = (2 * α - 1) + 1 := by ring
        _ = w + 1 := by rw [← this]
    have h2p : (2 : R) ^ p = 2 := by
      rw [← map_ofNat (QuadA.of (ZMod p)) 2, ← map_pow, ZMod.pow_card]
    have h2mul : (2 : R) * (α ^ p - α) = (2 : R) * (-w) := by
      have hpow : ((2 : R) * α) ^ p = (w + 1) ^ p := congrArg (· ^ p) h2α
      rw [mul_pow, h2p, add_pow_char, one_pow, hw_p] at hpow
      calc (2 : R) * (α ^ p - α) = 2 * α ^ p - 2 * α := by ring
        _ = (-w + 1) - (w + 1) := by rw [hpow, h2α]
        _ = 2 * (-w) := by ring
    have h2unit : IsUnit (2 : R) := by
      refine isUnit_iff_exists_inv.mpr ⟨QuadA.of (ZMod p) (2 : ZMod p)⁻¹, ?_⟩
      rw [← map_ofNat (QuadA.of (ZMod p)) 2, ← map_mul, mul_inv_cancel₀ h2ne, map_one]
    exact h2unit.mul_left_cancel h2mul
  set g : R[X] := 1 + C 21 * X ^ 2 + C 112 * X ^ 4
  set Pnum : R[X] := 1 + C (11 - α) * X ^ 2
  set Pden : R[X] := 1 + C (32 - 8 * α) * X ^ 2 + C (224 - 112 * α) * X ^ 4
  set W : R[X] := 1 + C (22 - 2 * α) * X ^ 2 + C 112 * X ^ 4
  set S : R[X] := C α * X * Pnum ^ (n + 1) * Pden ^ n
  have hPnum0 : Pnum.coeff 0 = 1 := by
    simp only [Pnum, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]; norm_num
  have hPnum1 : Pnum.coeff 1 = 0 := by
    simp only [Pnum, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]; norm_num
  have hPden0 : Pden.coeff 0 = 1 := by
    simp only [Pden, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]; norm_num
  have hPden1 : Pden.coeff 1 = 0 := by
    simp only [Pden, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]; norm_num
  have hS0 : S.coeff 0 = 0 := by
    simp only [S, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
  have hS1 : S.coeff 1 = α := by
    simp only [S, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero, eval_mul, eval_pow]
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hPnum0, hPden0]; simp
  have hPnum_p : X ^ (2 * p) ∣ Pnum ^ p - 1 :=
    pow_prime_sub_one_dvd_X_pow_two_mul hp.1 hPnum0 hPnum1
  have hPden_p : X ^ (2 * p) ∣ Pden ^ p - 1 :=
    pow_prime_sub_one_dvd_X_pow_two_mul hp.1 hPden0 hPden1
  have hS_sq : X ^ (2 * p) ∣ Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum := by
    have hEq : Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum =
        C (α ^ 2) * X ^ 2 * Pnum * (Pnum ^ p * (Pden ^ p - 1) + (Pnum ^ p - 1)) := by
      have h1 : Pden * S ^ 2 = C (α ^ 2) * X ^ 2 * Pnum * Pnum ^ p * Pden ^ p := by
        simp only [S]
        have he1 : 2 * (n + 1) = p + 1 := by omega
        calc Pden * (C α * X * Pnum ^ (n + 1) * Pden ^ n) ^ 2
            = C (α ^ 2) * X ^ 2 * Pnum ^ (2 * (n + 1)) * Pden ^ (2 * n + 1) := by
              rw [map_pow]; ring
          _ = C (α ^ 2) * X ^ 2 * Pnum ^ (p + 1) * Pden ^ p := by rw [he1, h2n1]
          _ = C (α ^ 2) * X ^ 2 * Pnum * Pnum ^ p * Pden ^ p := by rw [pow_succ]; ring
      rw [h1]; ring
    rw [hEq]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hPden_p _) hPnum_p) _
  have hSS' : X ^ (2 * p - 1) ∣ Pden ^ 2 * S * derivative S - C (α ^ 2) * X * W := by
    have hd := X_pow_dvd_derivative (show X ^ ((2 * p - 1) + 1) ∣
      Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum by rwa [show 2 * p - 1 + 1 = 2 * p by omega])
    have hd_lhs : derivative (Pden * S ^ 2) =
        derivative Pden * S ^ 2 + C (2 : R) * Pden * S * derivative S := by
      rw [derivative_mul, derivative_pow]
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]; ring
    have hd_rhs : derivative (C (α ^ 2) * X ^ 2 * Pnum) =
        C (2 : R) * C (α ^ 2) * X * (Pnum + C (11 - α) * X ^ 2) := by
      rw [mul_assoc, derivative_C_mul]
      simp only [Pnum, derivative_mul, derivative_add, derivative_one, derivative_C,
        derivative_pow, derivative_X, mul_one, zero_add, zero_mul, Nat.cast_ofNat,
        show (2 : ℕ) - 1 = 1 by rfl, pow_one, map_ofNat]
      ring
    have hS_sq' : X ^ (2 * p - 1) ∣ Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum :=
      dvd_trans (pow_dvd_pow X (by omega : 2 * p - 1 ≤ 2 * p)) hS_sq
    have h2W : Pden * (derivative (C (α ^ 2) * X ^ 2 * Pnum)) -
        derivative Pden * (C (α ^ 2) * X ^ 2 * Pnum) = C (2 : R) * C (α ^ 2) * X * W := by
      rw [hd_rhs]
      have hdPden : derivative Pden =
          C (2 * (32 - 8 * α)) * X + C (4 * (224 - 112 * α)) * X ^ 3 := by
        simp only [Pden, derivative_add, derivative_one, derivative_C_mul, derivative_pow,
          derivative_X, mul_one, zero_add, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl,
          show (4 : ℕ) - 1 = 3 by rfl, pow_one, map_mul, map_ofNat]
        ring
      rw [hdPden]
      set aX : R[X] := C α
      have ha2 : aX ^ 2 = aX - 2 := by rw [← map_pow, QuadA.alpha_sq, map_sub, map_ofNat]
      have hPnum_a : Pnum = 1 + (11 - aX) * X ^ 2 := by
        simp only [Pnum, aX, map_sub, C_ofNat]
      have hPden_a : Pden = 1 + (32 - 8 * aX) * X ^ 2 + (224 - 112 * aX) * X ^ 4 := by
        simp only [Pden, aX, map_sub, map_mul, C_ofNat]
      have hW_a : W = 1 + (22 - 2 * aX) * X ^ 2 + 112 * X ^ 4 := by
        simp only [W, aX, map_sub, map_mul, C_ofNat]
      have hC1 : C (11 - α) = 11 - aX := by simp only [aX, map_sub, C_ofNat]
      have hC2 : C (2 * (32 - 8 * α)) = 2 * (32 - 8 * aX) := by
        simp only [aX, map_sub, map_mul, C_ofNat]
      have hC3 : C (4 * (224 - 112 * α)) = 4 * (224 - 112 * aX) := by
        simp only [aX, map_sub, map_mul, C_ofNat]
      have hC4 : C (2 : R) = 2 := map_ofNat C 2
      rw [hPden_a, hPnum_a, hW_a, hC1, hC2, hC3, hC4]
      calc (1 + (32 - 8 * aX) * X ^ 2 + (224 - 112 * aX) * X ^ 4) *
            (2 * C (α ^ 2) * X * (1 + (11 - aX) * X ^ 2 + (11 - aX) * X ^ 2)) -
            (2 * (32 - 8 * aX) * X + 4 * (224 - 112 * aX) * X ^ 3) *
            (C (α ^ 2) * X ^ 2 * (1 + (11 - aX) * X ^ 2))
          = 2 * C (α ^ 2) * X *
            (1 + (22 - 2 * aX) * X ^ 2 + (128 - 8 * aX + 8 * aX ^ 2) * X ^ 4) := by ring
        _ = 2 * C (α ^ 2) * X * (1 + (22 - 2 * aX) * X ^ 2 + 112 * X ^ 4) := by
            rw [ha2]; ring
    have h2mul : X ^ (2 * p - 1) ∣
        C (2 : R) * (Pden ^ 2 * S * derivative S - C (α ^ 2) * X * W) := by
      have hcomb : C (2 : R) * (Pden ^ 2 * S * derivative S - C (α ^ 2) * X * W) =
          Pden * (derivative (Pden * S ^ 2) - derivative (C (α ^ 2) * X ^ 2 * Pnum)) -
          derivative Pden * (Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum) := by
        rw [hd_lhs]
        calc C (2 : R) * (Pden ^ 2 * S * derivative S - C (α ^ 2) * X * W)
            = C (2 : R) * Pden ^ 2 * S * derivative S - (C (2 : R) * C (α ^ 2) * X * W) := by ring
          _ = C (2 : R) * Pden ^ 2 * S * derivative S -
              (Pden * derivative (C (α ^ 2) * X ^ 2 * Pnum) -
               derivative Pden * (C (α ^ 2) * X ^ 2 * Pnum)) := by rw [← h2W]
          _ = _ := by ring
      rw [hcomb]
      exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hS_sq' _)
    have h2unit : IsUnit ((C (2 : R)).coeff 0) := by
      simp only [coeff_C_zero]
      refine isUnit_iff_exists_inv.mpr ⟨QuadA.of (ZMod p) (2 : ZMod p)⁻¹, ?_⟩
      rw [← map_ofNat (QuadA.of (ZMod p)) 2, ← map_mul, mul_inv_cancel₀ h2ne, map_one]
    exact X_pow_dvd_of_mul_unit_const h2unit (by rw [mul_comm _ (C (2 : R))]; exact h2mul)
  have hS'_sq : X ^ (2 * p - 3) ∣ Pnum * Pden ^ 3 * (derivative S) ^ 2 - C (α ^ 2) * W ^ 2 := by
    have hsq : X ^ (2 * p - 1) ∣
        (Pden ^ 2 * S * derivative S) ^ 2 - (C (α ^ 2) * X * W) ^ 2 := by
      have : (Pden ^ 2 * S * derivative S) ^ 2 - (C (α ^ 2) * X * W) ^ 2 =
          (Pden ^ 2 * S * derivative S - C (α ^ 2) * X * W) *
          (Pden ^ 2 * S * derivative S + C (α ^ 2) * X * W) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hSS' _
    have hS_sq' : X ^ (2 * p - 1) ∣ Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum :=
      dvd_trans (pow_dvd_pow X (by omega : 2 * p - 1 ≤ 2 * p)) hS_sq
    have hcomb : C (α ^ 2) * X ^ 2 * (Pnum * Pden ^ 3 * (derivative S) ^ 2 - C (α ^ 2) * W ^ 2) =
        ((Pden ^ 2 * S * derivative S) ^ 2 - (C (α ^ 2) * X * W) ^ 2) -
        Pden ^ 3 * (derivative S) ^ 2 * (Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum) := by ring
    have hdvd_full : X ^ (2 + (2 * p - 3)) ∣
        X ^ 2 * (C (α ^ 2) * (Pnum * Pden ^ 3 * (derivative S) ^ 2 - C (α ^ 2) * W ^ 2)) := by
      rw [show 2 + (2 * p - 3) = 2 * p - 1 by omega]
      have hre : X ^ 2 * (C (α ^ 2) * (Pnum * Pden ^ 3 * (derivative S) ^ 2 - C (α ^ 2) * W ^ 2)) =
          C (α ^ 2) * X ^ 2 * (Pnum * Pden ^ 3 * (derivative S) ^ 2 - C (α ^ 2) * W ^ 2) := by ring
      rw [hre, hcomb]
      exact dvd_sub hsq (dvd_mul_of_dvd_right hS_sq' _)
    have hdvd_noX := X_pow_dvd_cancel_X_pow hdvd_full
    have hα2_unit : IsUnit ((C (α ^ 2)).coeff 0) := by
      simp only [coeff_C_zero]; exact hα_unit.pow 2
    exact X_pow_dvd_of_mul_unit_const hα2_unit (by rw [mul_comm _ (C (α ^ 2))]; exact hdvd_noX)
  have hgS_num : X ^ (2 * p) ∣
      Pden ^ 2 * g.comp S -
      (Pden ^ 2 + C (21 * α ^ 2) * X ^ 2 * Pnum * Pden + C (112 * α ^ 4) * X ^ 4 * Pnum ^ 2) := by
    have hcomp : g.comp S = 1 + C 21 * S ^ 2 + C 112 * S ^ 4 := by
      simp only [g, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    rw [hcomp]
    have hexp : Pden ^ 2 * (1 + C 21 * S ^ 2 + C 112 * S ^ 4) -
        (Pden ^ 2 + C (21 * α ^ 2) * X ^ 2 * Pnum * Pden + C (112 * α ^ 4) * X ^ 4 * Pnum ^ 2) =
        C 21 * Pden * (Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum) +
        C 112 * (Pden * S ^ 2 + C (α ^ 2) * X ^ 2 * Pnum) *
          (Pden * S ^ 2 - C (α ^ 2) * X ^ 2 * Pnum) := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [hexp]
    exact dvd_add (dvd_mul_of_dvd_right hS_sq _) (dvd_mul_of_dvd_right hS_sq _)
  have hpoly_id : g * W ^ 2 =
      Pnum * Pden * (Pden ^ 2 + C (21 * α ^ 2) * X ^ 2 * Pnum * Pden +
        C (112 * α ^ 4) * X ^ 4 * Pnum ^ 2) := by
    set aX : R[X] := C α
    have ha2 : aX ^ 2 = aX - 2 := by rw [← map_pow, QuadA.alpha_sq, map_sub, map_ofNat]
    have hPnum_a : Pnum = 1 + (11 - aX) * X ^ 2 := by
      simp only [Pnum, aX, map_sub, C_ofNat]
    have hPden_a : Pden = 1 + (32 - 8 * aX) * X ^ 2 + (224 - 112 * aX) * (X ^ 2) ^ 2 := by
      simp only [Pden, aX, map_sub, map_mul, C_ofNat]; ring
    have hW_a : W = 1 + (22 - 2 * aX) * X ^ 2 + 112 * (X ^ 2) ^ 2 := by
      simp only [W, aX, map_sub, map_mul, C_ofNat]; ring
    have hg_a : g = 1 + 21 * X ^ 2 + 112 * (X ^ 2) ^ 2 := by
      simp only [g, C_ofNat]; ring
    have h21a2 : C (21 * α ^ 2) = 21 * aX ^ 2 := by simp only [aX, map_mul, map_pow, C_ofNat]
    have h112a4 : C (112 * α ^ 4) = 112 * aX ^ 4 := by simp only [aX, map_mul, map_pow, C_ofNat]
    have hX4 : (X : R[X]) ^ 4 = (X ^ 2) ^ 2 := by ring
    rw [hg_a, hW_a, hPnum_a, hPden_a, h21a2, h112a4, hX4]
    exact cm7_ring_identity aX (X ^ 2) ha2
  have hgS_eq : X ^ p ∣ g * (derivative S) ^ 2 - C (α ^ 2) * g.comp S := by
    have h1 : X ^ p ∣ Pnum * Pden ^ 3 * (g * (derivative S) ^ 2 - C (α ^ 2) * g.comp S) := by
      have hre : Pnum * Pden ^ 3 * (g * (derivative S) ^ 2 - C (α ^ 2) * g.comp S) =
          g * (Pnum * Pden ^ 3 * (derivative S) ^ 2 - C (α ^ 2) * W ^ 2) -
          C (α ^ 2) * Pnum * Pden *
            (Pden ^ 2 * g.comp S - (Pden ^ 2 + C (21 * α ^ 2) * X ^ 2 * Pnum * Pden +
              C (112 * α ^ 4) * X ^ 4 * Pnum ^ 2)) := by
        calc Pnum * Pden ^ 3 * (g * (derivative S) ^ 2 - C (α ^ 2) * g.comp S)
            = g * (Pnum * Pden ^ 3 * (derivative S) ^ 2 - C (α ^ 2) * W ^ 2) -
              C (α ^ 2) * Pnum * Pden *
                (Pden ^ 2 * g.comp S - (Pden ^ 2 + C (21 * α ^ 2) * X ^ 2 * Pnum * Pden +
                  C (112 * α ^ 4) * X ^ 4 * Pnum ^ 2)) +
              C (α ^ 2) * (g * W ^ 2 -
                Pnum * Pden * (Pden ^ 2 + C (21 * α ^ 2) * X ^ 2 * Pnum * Pden +
                  C (112 * α ^ 4) * X ^ 4 * Pnum ^ 2)) := by ring
          _ = _ := by rw [hpoly_id, sub_self, mul_zero, add_zero]
      rw [hre]
      exact dvd_sub
        (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega : p ≤ 2 * p - 3)) hS'_sq) _)
        (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega : p ≤ 2 * p)) hgS_num) _)
    have hu : IsUnit ((Pnum * Pden ^ 3).coeff 0) := by
      simp only [coeff_zero_eq_eval_zero, eval_mul, eval_pow]
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hPnum0, hPden0, one_pow, mul_one]
      exact isUnit_one
    exact X_pow_dvd_of_mul_unit_const hu (by rw [mul_comm]; exact h1)
  have hcomp_deriv : X ^ p ∣ g.comp S ^ n * derivative S - C α * g ^ n := by
    have hpow : X ^ p ∣ (g * (derivative S) ^ 2) ^ n - (C (α ^ 2) * g.comp S) ^ n :=
      dvd_trans hgS_eq (sub_dvd_pow_sub_pow _ _ n)
    have hdS0 : (derivative S).coeff 0 = α := by
      rw [coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one, hS1]
    have hdS_p : X ^ p ∣ (derivative S) ^ p - C (α ^ p) :=
      pow_prime_sub_const_dvd_X_pow hp.1 α hdS0
    have hmul : X ^ p ∣ C (α ^ (p - 1)) * (g.comp S ^ n * derivative S - C α * g ^ n) := by
      have hre : C (α ^ (p - 1)) * (g.comp S ^ n * derivative S - C α * g ^ n) =
          -(derivative S * ((g * (derivative S) ^ 2) ^ n - (C (α ^ 2) * g.comp S) ^ n)) +
          g ^ n * ((derivative S) ^ p - C (α ^ p)) := by
        have h1 : derivative S * (g * (derivative S) ^ 2) ^ n = g ^ n * (derivative S) ^ p := by
          rw [mul_pow, ← pow_mul, h2n]
          calc derivative S * (g ^ n * (derivative S) ^ (p - 1))
              = g ^ n * ((derivative S) ^ (p - 1) * derivative S) := by ring
            _ = g ^ n * (derivative S) ^ p := by rw [← pow_succ, show p - 1 + 1 = p by omega]
        have h2 : (C (α ^ 2) * g.comp S) ^ n = C (α ^ (p - 1)) * g.comp S ^ n := by
          rw [mul_pow, ← map_pow, ← pow_mul, h2n]
        have h3 : C (α ^ (p - 1)) * C α = C (α ^ p) := by
          rw [← map_mul, ← pow_succ, show p - 1 + 1 = p by omega]
        rw [mul_sub (derivative S), h1, h2]
        calc C (α ^ (p - 1)) * (g.comp S ^ n * derivative S - C α * g ^ n)
            = C (α ^ (p - 1)) * g.comp S ^ n * derivative S - (C (α ^ (p - 1)) * C α) * g ^ n := by ring
          _ = C (α ^ (p - 1)) * g.comp S ^ n * derivative S - C (α ^ p) * g ^ n := by rw [h3]
          _ = _ := by ring
      rw [hre]
      exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hpow _)) (dvd_mul_of_dvd_right hdS_p _)
    have hu : IsUnit ((C (α ^ (p - 1))).coeff 0) := by
      simp only [coeff_C_zero]; exact hα_unit.pow (p - 1)
    exact X_pow_dvd_of_mul_unit_const hu (by rw [mul_comm]; exact hmul)
  have hcoeff_eq : (g.comp S ^ n * derivative S).coeff (p - 1) = (C α * g ^ n).coeff (p - 1) := by
    rw [X_pow_dvd_iff_coeff_eq_zero] at hcomp_deriv
    have h0 := hcomp_deriv (p - 1) (by omega)
    rw [coeff_sub, sub_eq_zero] at h0
    exact h0
  rw [← Polynomial.pow_comp, coeff_pred_comp_mul_deriv hp.1 (g ^ n) S hS0 hS1, coeff_C_mul] at hcoeff_eq
  have hdiff : (α ^ p - α) * (g ^ n).coeff (p - 1) = 0 := by
    rw [sub_mul, hcoeff_eq, sub_self]
  rw [hαp_sub] at hdiff
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hw_unit.neg
  calc (g ^ n).coeff (p - 1)
      = u * ((-w) * (g ^ n).coeff (p - 1)) := by rw [← mul_assoc, mul_comm u, hu, one_mul]
    _ = u * 0 := by rw [hdiff]
    _ = 0 := mul_zero _

set_option maxHeartbeats 800000 in
/-- **2-Isogeny Transfer Theorem** (purely polynomial mod `X^p`!):
From `cm7_hasse_zero`, proves `((1 - 6 w X² + X⁴)^n).coeff (p - 1) = 0` in `QuadA (ZMod p)`. -/
theorem isogeny_transfer_zero {p : ℕ} (hp : IsA3625 p) (hp5 : 5 ≤ p) :
    ((1 - C (6 * (QuadA.w : QuadA (ZMod p))) * X ^ 2 + X ^ 4) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  have : Fact p.Prime := ⟨hp.1⟩
  set R := QuadA (ZMod p)
  set w : R := QuadA.w
  set R2 := QuadExt R (-w)
  set emb : R →+* R2 := QuadExt.of R (-w)
  set c : R2 := QuadExt.gen
  set n := (p - 1) / 2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.1.odd_of_ne_two (by omega))
  have h2n : 2 * n = p - 1 := by omega
  have h2n1 : 2 * n + 1 = p := by omega
  have hp7 : p ≠ 7 := by rcases hp.2 with h | h | h <;> omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0; exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h0
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h | h <;> omega
  have hc_sq : c ^ 2 = emb (-w) := QuadExt.gen_sq
  have hw_unit : IsUnit w := by
    refine isUnit_iff_exists_inv.mpr ⟨QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) * w, ?_⟩
    have h7inv : (-7 : R) * QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) = 1 := by
      rw [← map_ofNat (QuadA.of (ZMod p)) 7, ← map_neg, ← map_mul, neg_mul_neg,
        mul_inv_cancel₀ h7ne, map_one]
    calc w * (QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) * w)
        = w ^ 2 * QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) := by ring
      _ = (-7 : R) * QuadA.of (ZMod p) (-(7 : ZMod p)⁻¹) := by rw [QuadA.w_sq]
      _ = 1 := h7inv
  have hc_unit : IsUnit c := by
    have hsq : IsUnit (c ^ 2) := by rw [hc_sq]; exact hw_unit.neg.map emb
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hsq
    exact isUnit_iff_exists_inv.mpr ⟨c * u, by rw [← mul_assoc, ← pow_two, hu]⟩
  set g : R2[X] := 1 + C 21 * X ^ 2 + C 112 * X ^ 4
  set g2 : R2[X] := 1 - C (6 * emb w) * X ^ 2 + X ^ 4
  set T : R2[X] := C c * X * g ^ n
  have hg0 : g.coeff 0 = 1 := by
    simp only [g, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]; norm_num
  have hg1 : g.coeff 1 = 0 := by
    simp only [g, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]; norm_num
  have hT0 : T.coeff 0 = 0 := by
    simp only [T, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
  have hT1 : T.coeff 1 = c := by
    simp only [T, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [← coeff_zero_eq_eval_zero, hg0, one_pow, mul_one]
  have hg_p : X ^ (2 * p) ∣ g ^ p - 1 :=
    pow_prime_sub_one_dvd_X_pow_two_mul hp.1 hg0 hg1
  have hT_sq : X ^ (2 * p) ∣ g * T ^ 2 - C (c ^ 2) * X ^ 2 := by
    have h1 : g * T ^ 2 - C (c ^ 2) * X ^ 2 = C (c ^ 2) * X ^ 2 * (g ^ p - 1) := by
      have : g * T ^ 2 = C (c ^ 2) * X ^ 2 * g ^ p := by
        simp only [T]
        calc g * (C c * X * g ^ n) ^ 2
            = C (c ^ 2) * X ^ 2 * g ^ (2 * n + 1) := by rw [map_pow]; ring
          _ = C (c ^ 2) * X ^ 2 * g ^ p := by rw [h2n1]
      rw [this]; ring
    rw [h1]
    exact dvd_mul_of_dvd_right hg_p _
  set U : R2[X] := 1 - C 112 * X ^ 4
  have hTT' : X ^ (2 * p - 1) ∣ g ^ 2 * T * derivative T - C (c ^ 2) * X * U := by
    have hd := X_pow_dvd_derivative (show X ^ ((2 * p - 1) + 1) ∣
      g * T ^ 2 - C (c ^ 2) * X ^ 2 by rwa [show 2 * p - 1 + 1 = 2 * p by omega])
    have hd_lhs : derivative (g * T ^ 2) =
        derivative g * T ^ 2 + C (2 : R2) * g * T * derivative T := by
      rw [derivative_mul, derivative_pow]
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]; ring
    have hd_rhs : derivative (C (c ^ 2) * X ^ 2) = C (2 : R2) * C (c ^ 2) * X := by
      simp only [derivative_C_mul, derivative_pow, derivative_X, mul_one, Nat.cast_ofNat,
        show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      ring
    have hT_sq' : X ^ (2 * p - 1) ∣ g * T ^ 2 - C (c ^ 2) * X ^ 2 :=
      dvd_trans (pow_dvd_pow X (by omega : 2 * p - 1 ≤ 2 * p)) hT_sq
    have h2U : g * derivative (C (c ^ 2) * X ^ 2) - derivative g * (C (c ^ 2) * X ^ 2) =
        C (2 : R2) * C (c ^ 2) * X * U := by
      rw [hd_rhs]
      have hdg : derivative g = C 42 * X + C 448 * X ^ 3 := by
        simp only [g, derivative_add, derivative_one, derivative_C_mul, derivative_pow,
          derivative_X, mul_one, zero_add, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl,
          show (4 : ℕ) - 1 = 3 by rfl, pow_one]
        simp only [map_ofNat]; ring
      rw [hdg]
      simp only [g, U, map_ofNat]
      ring
    have h2mul : X ^ (2 * p - 1) ∣ C (2 : R2) * (g ^ 2 * T * derivative T - C (c ^ 2) * X * U) := by
      have hcomb : C (2 : R2) * (g ^ 2 * T * derivative T - C (c ^ 2) * X * U) =
          g * (derivative (g * T ^ 2) - derivative (C (c ^ 2) * X ^ 2)) -
          derivative g * (g * T ^ 2 - C (c ^ 2) * X ^ 2) := by
        rw [hd_lhs]
        calc C (2 : R2) * (g ^ 2 * T * derivative T - C (c ^ 2) * X * U)
            = C (2 : R2) * g ^ 2 * T * derivative T - (C (2 : R2) * C (c ^ 2) * X * U) := by ring
          _ = C (2 : R2) * g ^ 2 * T * derivative T -
              (g * derivative (C (c ^ 2) * X ^ 2) - derivative g * (C (c ^ 2) * X ^ 2)) := by
              rw [← h2U]
          _ = _ := by ring
      rw [hcomb]
      exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hT_sq' _)
    have h2unit : IsUnit ((C (2 : R2)).coeff 0) := by
      simp only [coeff_C_zero]
      refine isUnit_iff_exists_inv.mpr ⟨emb (QuadA.of (ZMod p) (2 : ZMod p)⁻¹), ?_⟩
      rw [← map_ofNat emb 2, ← map_ofNat (QuadA.of (ZMod p)) 2, ← map_mul, ← map_mul,
        mul_inv_cancel₀ h2ne, map_one, map_one]
    exact X_pow_dvd_of_mul_unit_const h2unit (by rw [mul_comm _ (C (2 : R2))]; exact h2mul)
  have hT'_sq : X ^ (2 * p - 3) ∣ g ^ 3 * (derivative T) ^ 2 - C (c ^ 2) * U ^ 2 := by
    have hsq : X ^ (2 * p - 1) ∣ (g ^ 2 * T * derivative T) ^ 2 - (C (c ^ 2) * X * U) ^ 2 := by
      have : (g ^ 2 * T * derivative T) ^ 2 - (C (c ^ 2) * X * U) ^ 2 =
          (g ^ 2 * T * derivative T - C (c ^ 2) * X * U) *
          (g ^ 2 * T * derivative T + C (c ^ 2) * X * U) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hTT' _
    have hT_sq' : X ^ (2 * p - 1) ∣ g * T ^ 2 - C (c ^ 2) * X ^ 2 :=
      dvd_trans (pow_dvd_pow X (by omega : 2 * p - 1 ≤ 2 * p)) hT_sq
    have hcomb : C (c ^ 2) * X ^ 2 * (g ^ 3 * (derivative T) ^ 2 - C (c ^ 2) * U ^ 2) =
        ((g ^ 2 * T * derivative T) ^ 2 - (C (c ^ 2) * X * U) ^ 2) -
        g ^ 3 * (derivative T) ^ 2 * (g * T ^ 2 - C (c ^ 2) * X ^ 2) := by ring
    have hdvd_full : X ^ (2 + (2 * p - 3)) ∣
        X ^ 2 * (C (c ^ 2) * (g ^ 3 * (derivative T) ^ 2 - C (c ^ 2) * U ^ 2)) := by
      rw [show 2 + (2 * p - 3) = 2 * p - 1 by omega]
      have hre : X ^ 2 * (C (c ^ 2) * (g ^ 3 * (derivative T) ^ 2 - C (c ^ 2) * U ^ 2)) =
          C (c ^ 2) * X ^ 2 * (g ^ 3 * (derivative T) ^ 2 - C (c ^ 2) * U ^ 2) := by ring
      rw [hre, hcomb]
      exact dvd_sub hsq (dvd_mul_of_dvd_right hT_sq' _)
    have hdvd_noX := X_pow_dvd_cancel_X_pow hdvd_full
    have hc2_unit : IsUnit ((C (c ^ 2)).coeff 0) := by
      simp only [coeff_C_zero]; exact hc_unit.pow 2
    exact X_pow_dvd_of_mul_unit_const hc2_unit (by rw [mul_comm _ (C (c ^ 2))]; exact hdvd_noX)
  have hg2T : X ^ (2 * p) ∣ g ^ 2 * g2.comp T - U ^ 2 := by
    have hcomp : g2.comp T = 1 - C (6 * emb w) * T ^ 2 + T ^ 4 := by
      simp only [g2, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    rw [hcomp]
    have hwc2 : (6 * emb w) * c ^ 2 = 42 := by
      rw [hc_sq, map_neg]
      have hw2 : emb w * emb w = -7 := by
        rw [← map_mul, ← pow_two, QuadA.w_sq, map_neg, map_ofNat]
      calc 6 * emb w * -emb w = -6 * (emb w * emb w) := by ring
        _ = -6 * (-7) := by rw [hw2]
        _ = 42 := by norm_num
    have hc4 : c ^ 4 = -7 := by
      calc c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ = (emb (-w)) ^ 2 := by rw [hc_sq]
        _ = emb (w ^ 2) := by rw [← map_pow, neg_sq]
        _ = -7 := by rw [QuadA.w_sq, map_neg, map_ofNat]
    have hU2_id : U ^ 2 = g ^ 2 - C 42 * X ^ 2 * g - C 7 * X ^ 4 := by
      simp only [U, g, map_ofNat]; ring
    have hexp : g ^ 2 * (1 - C (6 * emb w) * T ^ 2 + T ^ 4) - U ^ 2 =
        -C (6 * emb w) * g * (g * T ^ 2 - C (c ^ 2) * X ^ 2) +
        (g * T ^ 2 + C (c ^ 2) * X ^ 2) * (g * T ^ 2 - C (c ^ 2) * X ^ 2) := by
      rw [hU2_id]
      have hC42 : C (6 * emb w) * C (c ^ 2) = C (42 : R2) := by rw [← C_mul, hwc2]
      have hC7 : C (c ^ 2) ^ 2 = -C (7 : R2) := by
        rw [← C_pow, show (c ^ 2) ^ 2 = c ^ 4 by ring, hc4, map_neg, map_ofNat]
      calc g ^ 2 * (1 - C (6 * emb w) * T ^ 2 + T ^ 4) - (g ^ 2 - C 42 * X ^ 2 * g - C 7 * X ^ 4)
          = -C (6 * emb w) * g * (g * T ^ 2) + C 42 * X ^ 2 * g + (g * T ^ 2) ^ 2 + C 7 * X ^ 4 := by ring
        _ = -C (6 * emb w) * g * (g * T ^ 2) + (C (6 * emb w) * C (c ^ 2)) * X ^ 2 * g +
            (g * T ^ 2) ^ 2 - (C (c ^ 2) ^ 2) * X ^ 4 := by rw [hC42, hC7]; ring
        _ = _ := by ring
    rw [hexp]
    exact dvd_add (dvd_mul_of_dvd_right hT_sq _) (dvd_mul_of_dvd_right hT_sq _)
  have hg2_eq : X ^ p ∣ g * (derivative T) ^ 2 - C (c ^ 2) * g2.comp T := by
    have h1 : X ^ p ∣ g ^ 2 * (g * (derivative T) ^ 2 - C (c ^ 2) * g2.comp T) := by
      have hre : g ^ 2 * (g * (derivative T) ^ 2 - C (c ^ 2) * g2.comp T) =
          (g ^ 3 * (derivative T) ^ 2 - C (c ^ 2) * U ^ 2) -
          C (c ^ 2) * (g ^ 2 * g2.comp T - U ^ 2) := by ring
      rw [hre]
      exact dvd_sub
        (dvd_trans (pow_dvd_pow X (by omega : p ≤ 2 * p - 3)) hT'_sq)
        (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega : p ≤ 2 * p)) hg2T) _)
    have hu : IsUnit ((g ^ 2).coeff 0) := by
      simp only [coeff_zero_eq_eval_zero, eval_pow]
      rw [← coeff_zero_eq_eval_zero, hg0, one_pow]
      exact isUnit_one
    exact X_pow_dvd_of_mul_unit_const hu (by rw [mul_comm]; exact h1)
  have hcomp_deriv : X ^ p ∣ g2.comp T ^ n * derivative T - C c * g ^ n := by
    have hpow : X ^ p ∣ (g * (derivative T) ^ 2) ^ n - (C (c ^ 2) * g2.comp T) ^ n :=
      dvd_trans hg2_eq (sub_dvd_pow_sub_pow _ _ n)
    have hdT0 : (derivative T).coeff 0 = c := by
      rw [coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one, hT1]
    have hdT_p : X ^ p ∣ (derivative T) ^ p - C (c ^ p) :=
      pow_prime_sub_const_dvd_X_pow hp.1 c hdT0
    have hmul : X ^ p ∣ C (c ^ (p - 1)) * (g2.comp T ^ n * derivative T - C c * g ^ n) := by
      have hre : C (c ^ (p - 1)) * (g2.comp T ^ n * derivative T - C c * g ^ n) =
          -(derivative T * ((g * (derivative T) ^ 2) ^ n - (C (c ^ 2) * g2.comp T) ^ n)) +
          g ^ n * ((derivative T) ^ p - C (c ^ p)) := by
        have h1 : derivative T * (g * (derivative T) ^ 2) ^ n = g ^ n * (derivative T) ^ p := by
          rw [mul_pow, ← pow_mul, h2n]
          calc derivative T * (g ^ n * (derivative T) ^ (p - 1))
              = g ^ n * ((derivative T) ^ (p - 1) * derivative T) := by ring
            _ = g ^ n * (derivative T) ^ p := by rw [← pow_succ, show p - 1 + 1 = p by omega]
        have h2 : (C (c ^ 2) * g2.comp T) ^ n = C (c ^ (p - 1)) * g2.comp T ^ n := by
          rw [mul_pow, ← map_pow, ← pow_mul, h2n]
        have h3 : C (c ^ (p - 1)) * C c = C (c ^ p) := by
          rw [← map_mul, ← pow_succ, show p - 1 + 1 = p by omega]
        rw [mul_sub (derivative T), h1, h2]
        calc C (c ^ (p - 1)) * (g2.comp T ^ n * derivative T - C c * g ^ n)
            = C (c ^ (p - 1)) * g2.comp T ^ n * derivative T - (C (c ^ (p - 1)) * C c) * g ^ n := by ring
          _ = C (c ^ (p - 1)) * g2.comp T ^ n * derivative T - C (c ^ p) * g ^ n := by rw [h3]
          _ = _ := by ring
      rw [hre]
      exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hpow _)) (dvd_mul_of_dvd_right hdT_p _)
    have hu : IsUnit ((C (c ^ (p - 1))).coeff 0) := by
      simp only [coeff_C_zero]; exact hc_unit.pow (p - 1)
    exact X_pow_dvd_of_mul_unit_const hu (by rw [mul_comm]; exact hmul)
  have hcoeff_eq : (g2.comp T ^ n * derivative T).coeff (p - 1) = (C c * g ^ n).coeff (p - 1) := by
    rw [X_pow_dvd_iff_coeff_eq_zero] at hcomp_deriv
    have h0 := hcomp_deriv (p - 1) (by omega)
    rw [coeff_sub, sub_eq_zero] at h0
    exact h0
  rw [← Polynomial.pow_comp, coeff_pred_comp_mul_deriv hp.1 (g2 ^ n) T hT0 hT1, coeff_C_mul] at hcoeff_eq
  have hg_zero : (g ^ n).coeff (p - 1) = 0 := by
    have hmap : g = Polynomial.map emb (1 + C (21 : R) * X ^ 2 + C (112 : R) * X ^ 4) := by
      simp only [g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_one]
      rw [map_ofNat emb 21, map_ofNat emb 112]
    rw [hmap, ← Polynomial.map_pow, Polynomial.coeff_map, cm7_hasse_zero hp hp5, map_zero]
  rw [hg_zero, mul_zero] at hcoeff_eq
  have hg2_zero : (g2 ^ n).coeff (p - 1) = 0 := by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hc_unit.pow p)
    calc (g2 ^ n).coeff (p - 1)
        = u * (c ^ p * (g2 ^ n).coeff (p - 1)) := by rw [← mul_assoc, mul_comm u, hu, one_mul]
      _ = u * 0 := by rw [hcoeff_eq]
      _ = 0 := mul_zero _
  have hmap2 : g2 = Polynomial.map emb (1 - C (6 * w) * X ^ 2 + X ^ 4) := by
    simp only [g2, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]
    rw [map_mul emb 6 w, map_ofNat emb 6]
  rw [hmap2, ← Polynomial.map_pow, Polynomial.coeff_map] at hg2_zero
  exact congrArg QuadExt.re hg2_zero

/-! ### Part 6: Main Tier 1 Theorem Closing `OeisA79727.conjecture4` for Every Singleton `S = {p}` -/

/-- **Main Tier 1 Theorem (`GPO-06`, Singleton Case `S = {p}` of `OeisA79727.conjecture4`):**
For EVERY prime `p ∈ A003625` (i.e. `p.Prime` and `p ≡ 3, 5, 6 [MOD 7]`),
`p ^ 2 ∣ a ((p - 1) / 2)`. -/
theorem conjecture4_singleton (p : ℕ) (hp : IsA3625 p) :
    p ^ 2 ∣ a ((p - 1) / 2) := by
  by_cases hp3 : p = 3
  · subst hp3; decide
  have hp5 : 5 ≤ p := by
    have h2 := hp.1.two_le
    rcases hp.2 with h | h | h <;> omega
  set n := (p - 1) / 2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.1.odd_of_ne_two (by omega))
  have h2n : 2 * n = p - 1 := by omega
  have hclausen_Z :
      (scaledLegendreEval n (3 * (QuadA.w : QuadA ℤ))) ^ 2 =
        QuadA.of ℤ ((4 : ℤ) ^ n * clausenSum n) := by
    set inj : QuadA ℤ →+* QuadA ℚ := QuadA.map (Int.castRingHom ℚ)
    have hinj : Function.Injective inj := by
      intro x y hxy
      have hre : ((x.re : ℚ)) = (y.re : ℚ) := congrArg QuadA.re hxy
      have him : ((x.im : ℚ)) = (y.im : ℚ) := congrArg QuadA.im hxy
      ext
      · exact Int.cast_injective hre
      · exact Int.cast_injective him
    apply hinj
    set ev : ℚ[X] →+* QuadA ℚ :=
      Polynomial.eval₂RingHom (QuadA.of ℚ) (3 * (QuadA.w : QuadA ℚ))
    have hcl := congrArg ev (clausen_poly_identity n)
    simp only [map_pow] at hcl
    have hLHS_ev : inj (scaledLegendreEval n (3 * (QuadA.w : QuadA ℤ))) =
        (2 : QuadA ℚ) ^ n * ev (legendrePoly n) := by
      have hleg : ev (legendrePoly n) =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k * (n + k).choose k : ℕ) : QuadA ℚ) *
              (QuadA.of ℚ (1 / 2 : ℚ) * (3 * QuadA.w - 1)) ^ k := by
        simp only [legendrePoly, shiftedLegendre, Polynomial.sum_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        simp only [map_sum, map_mul, map_pow, ev, Polynomial.coe_eval₂RingHom, eval₂_C,
          eval₂_sub, eval₂_X, eval₂_one, map_natCast]
      rw [hleg, Finset.mul_sum]
      unfold scaledLegendreEval
      simp only [map_sum, map_mul, map_pow, map_sub, map_one, map_natCast, map_ofNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkle : k ≤ n := by omega
      have hw_map : inj (QuadA.w : QuadA ℤ) = (QuadA.w : QuadA ℚ) := by
        ext <;> simp [inj, QuadA.map, QuadA.w]
      rw [hw_map]
      have h2k : (2 : QuadA ℚ) ^ n * (QuadA.of ℚ (1 / 2 : ℚ)) ^ k = (2 : QuadA ℚ) ^ (n - k) := by
        have h2half : (2 : QuadA ℚ) * QuadA.of ℚ (1 / 2 : ℚ) = 1 := by
          rw [← map_ofNat (QuadA.of ℚ) 2, ← map_mul]; norm_num
        calc (2 : QuadA ℚ) ^ n * (QuadA.of ℚ (1 / 2 : ℚ)) ^ k
            = (2 : QuadA ℚ) ^ (n - k) * ((2 : QuadA ℚ) ^ k * (QuadA.of ℚ (1 / 2 : ℚ)) ^ k) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkle]
          _ = (2 : QuadA ℚ) ^ (n - k) * ((2 : QuadA ℚ) * QuadA.of ℚ (1 / 2 : ℚ)) ^ k := by
              rw [mul_pow]
          _ = (2 : QuadA ℚ) ^ (n - k) := by rw [h2half, one_pow, mul_one]
      rw [mul_pow]
      calc ((n.choose k * (n + k).choose k : ℕ) : QuadA ℚ) * (2 : QuadA ℚ) ^ (n - k) *
            (3 * (QuadA.w : QuadA ℚ) - 1) ^ k
          = ((n.choose k * (n + k).choose k : ℕ) : QuadA ℚ) *
            ((2 : QuadA ℚ) ^ n * (QuadA.of ℚ (1 / 2 : ℚ)) ^ k) *
            (3 * (QuadA.w : QuadA ℚ) - 1) ^ k := by rw [h2k]
        _ = _ := by ring
    have hRHS_ev : ev ((clausenPoly n).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1))) =
        QuadA.of ℚ (clausenSum n : ℚ) := by
      have hu : ev (C (1 / 4 : ℚ) * (X ^ 2 - 1)) = QuadA.of ℚ (-16 : ℚ) := by
        simp only [ev, Polynomial.coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_sub, eval₂_pow,
          eval₂_X, eval₂_one]
        have hwsq : (3 * (QuadA.w : QuadA ℚ)) ^ 2 - 1 = QuadA.of ℚ (-64 : ℚ) := by
          rw [mul_pow, QuadA.w_sq]
          ext <;> simp [QuadA.of] <;> norm_num
        rw [hwsq, ← map_mul]; norm_num
      simp only [clausenPoly, Polynomial.sum_comp, map_sum, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, hu]
      unfold clausenSum
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,
        Int.cast_natCast, map_sum, map_mul, map_pow, map_neg, map_ofNat]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : ev (C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ)) =
          QuadA.of ℚ ((n.choose k : ℚ) * ((n + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by
        simp [ev, Nat.cast_mul]
      rw [hc, map_mul, map_mul]
      ring
    rw [map_pow, hLHS_ev, mul_pow, hcl, hRHS_ev]
    have h4 : ((2 : QuadA ℚ) ^ n) ^ 2 = QuadA.of ℚ ((4 : ℚ) ^ n) := by
      rw [← pow_mul, mul_comm n 2, pow_mul, ← map_ofNat (QuadA.of ℚ) 2, ← map_pow, ← map_pow]
      norm_num
    rw [h4, ← map_mul]
    ext
    · change (4 : ℚ) ^ n * (clausenSum n : ℚ) = ((4 ^ n * clausenSum n : ℤ) : ℚ)
      push_cast; rfl
    · change (0 : ℚ) = ((0 : ℤ) : ℚ)
      simp
  set red : QuadA ℤ →+* QuadA (ZMod p) := QuadA.map (Int.castRingHom (ZMod p))
  have hred_zero : red (scaledLegendreEval n (3 * (QuadA.w : QuadA ℤ))) = 0 := by
    have hmap : red (scaledLegendreEval n (3 * (QuadA.w : QuadA ℤ))) =
        scaledLegendreEval n (3 * (QuadA.w : QuadA (ZMod p))) := by
      unfold scaledLegendreEval
      simp only [map_sum, map_mul, map_pow, map_sub, map_one, map_natCast, map_ofNat]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hw : red (QuadA.w : QuadA ℤ) = (QuadA.w : QuadA (ZMod p)) := by
        ext <;> simp [red, QuadA.map, QuadA.w]
      rw [hw]
    rw [hmap, scaledLegendreEval_eq_coeff_zmod hp.1 (by omega)]
    have hcoeff_eq :
        ((1 - C (2 * (3 * (QuadA.w : QuadA (ZMod p)))) * X + X ^ 2) ^ n).coeff n =
        ((1 - C (6 * (QuadA.w : QuadA (ZMod p))) * X ^ 2 + X ^ 4) ^ n).coeff (p - 1) := by
      rw [← h2n, ← coeff_two_mul_comp_X_sq]
      congr 1
      rw [Polynomial.pow_comp]
      congr 1
      simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, ← pow_mul]
      have h6 : (2 : QuadA (ZMod p)) * (3 * QuadA.w) = 6 * QuadA.w := by ring
      rw [h6]
    rw [hcoeff_eq, isogeny_transfer_zero hp hp5, mul_zero]
  set z : QuadA ℤ := scaledLegendreEval n (3 * (QuadA.w : QuadA ℤ))
  have hpre : (p : ℤ) ∣ z.re :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp (congrArg QuadA.re hred_zero)
  have hpim : (p : ℤ) ∣ z.im :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp (congrArg QuadA.im hred_zero)
  obtain ⟨u, hu⟩ := hpre
  obtain ⟨v, hv⟩ := hpim
  have hp2_dvd_prod : (p : ℤ) ^ 2 ∣ (4 : ℤ) ^ n * clausenSum n := by
    have hre_sq : (z ^ 2).re = (4 : ℤ) ^ n * clausenSum n := congrArg QuadA.re hclausen_Z
    rw [← hre_sq, pow_two z, QuadA.mul_re, hu, hv]
    refine ⟨u * u - 2 * v * v, by ring⟩
  have hcop4 : IsCoprime ((p : ℤ) ^ 2) ((4 : ℤ) ^ n) := by
    have hnat : Nat.Coprime (p ^ 2) (4 ^ n) := by
      have hp2_cop : Nat.Coprime p 4 :=
        hp.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      exact (hp2_cop.pow_left 2).pow_right n
    exact_mod_cast hnat.isCoprime
  have hp2_dvd_clausen : (p : ℤ) ^ 2 ∣ clausenSum n :=
    hcop4.dvd_of_dvd_mul_left hp2_dvd_prod
  have hmod := a_half_modEq_clausen hp.1 (by omega)
  have hp2_dvd_a : (p : ℤ) ^ 2 ∣ (a n : ℤ) := by
    have hdiff : (p : ℤ) ^ 2 ∣ clausenSum n - (a n : ℤ) := Int.modEq_iff_dvd.mp hmod
    have := dvd_sub hp2_dvd_clausen hdiff
    simpa using this
  exact_mod_cast hp2_dvd_a

/-- Exact Finset form matching `FormalConjectures/OEIS/79727.lean :: conjecture4` at `S = {p}`
(valid for BOTH the intended `((∏ q ∈ S, q) - 1) / 2` and the literal parsed `(∏ q ∈ S, (q - 1)) / 2`). -/
theorem conjecture4_singleton_finset (p : ℕ) (hp : IsA3625 p) :
    ((∏ q ∈ ({p} : Finset ℕ), q) ^ 2 ∣ a (((∏ q ∈ ({p} : Finset ℕ), q) - 1) / 2)) ∧
    ((∏ q ∈ ({p} : Finset ℕ), q) ^ 2 ∣ a ((∏ q ∈ ({p} : Finset ℕ), (q - 1)) / 2)) := by
  simp only [Finset.prod_singleton]
  exact ⟨conjecture4_singleton p hp, conjecture4_singleton p hp⟩

#print axioms clausen_poly_identity
#print axioms a_half_modEq_clausen
#print axioms coeff_pred_comp_mul_deriv
#print axioms cm7_hasse_zero
#print axioms isogeny_transfer_zero
#print axioms conjecture4_singleton
#print axioms conjecture4_singleton_finset

end Discoveries2026.OeisA79727Conjecture4Singleton
