/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Machine-Checked Proof of the Prime Direction of `OeisA108866.conjecture`

Verbatim open conjecture from
`FormalConjectures/OEIS/108866.lean` (`@[category research open, AMS 11]`):

```lean
noncomputable def ratExpression (n : ℕ) : ℚ :=
  if n > 0 then
    (-2 : ℚ) / (n : ℚ) + ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)
  else
    0

theorem conjecture {n : ℕ} (hn : n > 3) :
    (ratExpression n).num ≡ 0 [ZMOD (n^2 : ℤ)] ↔ n.Prime
```

## Proof of the Unconditional Prime Direction (`p.Prime → p > 3 → (ratExpression p).num ≡ 0 [ZMOD p^2]`)

1. **Exact Rational Identity (`ratExpression_eq_harmonic_add_binom_sum`):**
   For every `n ≥ 1` (by pure algebraic induction on `n`, zero calculus):
   $$-\frac{2}{n} + \sum_{k=1}^{n} \frac{2^k}{k} = \sum_{k=1}^{n-1} \frac{1}{k} + \sum_{k=1}^{n-1} \frac{1}{k}\binom{n}{k}.$$
2. **Self-Contained Wolstenholme's Theorem mod $p^2$ (`harmonic_sum_zmod_sq_eq_zero`):**
   For every prime `p > 3`, pairing `k` with `p - k` in `ZMod (p^2)` gives
   `2 * ∑_{k=1}^{p-1} k⁻¹ = -p * ∑_{k=1}^{p-1} (k⁻¹)^2`.
   Scaling `∑_{k=1}^{p-1} (k⁻¹)^2` by `2^2 = 4` in `ZMod p` permutes `(ZMod p)ˣ`, yielding
   `3 * ∑ = 0` in `ZMod p`; since `p > 3`, `3` is invertible mod `p`, forcing `∑ ≡ 0 (mod p)`
   and hence `∑_{k=1}^{p-1} k⁻¹ = 0` in `ZMod (p^2)`.
3. **Alternating Inverse-Square Cancellation (`binom_div_sum_zmod_sq_eq_zero`):**
   Using `k * C(p, k) = p * C(p - 1, k - 1)` and `C(p - 1, k - 1) ≡ (-1)^(k - 1) (mod p)`,
   `∑_{k=1}^{p-1} k⁻¹ * C(p, k) = p * ∑_{k=1}^{p-1} (-1)^(k - 1) * (k⁻¹)^2` in `ZMod (p^2)`.
   Pairing `k` with `p - k` flips the sign while preserving `(p - k)^2 ≡ k^2 (mod p)`, so
   `2 * ∑ ≡ 0 (mod p)`, forcing the sum to vanish in `ZMod (p^2)`.
4. **Denominator Coprimality & Numerator Divisibility (`prime_implies_ratExpression_num_modEq_zero`):**
   Clearing denominators by `D = (p - 1)!` (coprime to `p`) transfers vanishing in `ZMod (p^2)`
   directly to `(ratExpression p).num ≡ 0 [ZMOD (p^2 : ℤ)]`.

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.OeisA108866PrimeDivisibility

open Finset

/-- Verbatim definition `ratExpression` from `FormalConjectures/OEIS/108866.lean`. -/
noncomputable def ratExpression (n : ℕ) : ℚ :=
  if n > 0 then
    (-2 : ℚ) / (n : ℚ) + ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)
  else
    0

/-- Elementary absorption identity `(j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j`. -/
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
      calc
        (j' + 1 + 1) * (m + 1 + 1).choose (j' + 1 + 1)
          = (j' + 1 + 1) * ((m + 1).choose (j' + 1) + (m + 1).choose (j' + 1 + 1)) := by
            rw [Nat.choose_succ_succ (m + 1) (j' + 1)]
        _ = (j' + 1) * (m + 1).choose (j' + 1) + (m + 1).choose (j' + 1) +
            (j' + 1 + 1) * (m + 1).choose (j' + 1 + 1) := by ring
        _ = (m + 1) * m.choose j' + (m.choose j' + m.choose (j' + 1)) +
            (m + 1) * m.choose (j' + 1) := by rw [h2, h3, h1]
        _ = (m + 1 + 1) * (m.choose j' + m.choose (j' + 1)) := by ring
        _ = (m + 1 + 1) * (m + 1).choose (j' + 1) := by rw [← h3]

/-- Auxiliary sum of `(n.choose k : ℚ)` for `k ∈ Ico 1 n` equals `2^n - 2`. -/
private lemma sum_Ico_choose_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℚ) = (2 : ℚ) ^ n - 2 := by
  have hfull : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) = (2 : ℚ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hsplit : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) =
      (n.choose 0 : ℚ) + (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℚ)) + (n.choose n : ℚ) := by
    rw [Finset.sum_range_succ]
    have hIco : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
  rw [Nat.choose_zero_right, Nat.choose_self] at hsplit
  push_cast at hsplit
  linarith

/-- Step 1: Exact rational identity for ALL `n ≥ 1`:
`-2 / n + ∑_{k=1}^n 2^k / k = ∑_{k=1}^{n-1} (1 + C(n, k)) / k`. -/
theorem ratExpression_eq_harmonic_add_binom_sum (n : ℕ) (hn : 1 ≤ n) :
    ratExpression n =
      ∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (k : ℚ) +
      ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℚ) / (k : ℚ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [ratExpression]
  | succ m hm ih =>
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
    have hL : ratExpression (m + 1) - ratExpression m =
        ((2 : ℚ) ^ (m + 1) - 2) / (m + 1 : ℚ) + 2 / (m : ℚ) := by
      simp only [ratExpression, show m + 1 > 0 by omega, show m > 0 by omega, ite_true]
      rw [Finset.sum_range_succ]
      push_cast
      ring
    have hR1 : (∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℚ) / (k : ℚ)) -
        (∑ k ∈ Finset.Ico 1 m, (1 : ℚ) / (k : ℚ)) = 1 / (m : ℚ) := by
      rw [Finset.sum_Ico_succ_top hm]
      ring
    have hR2 : (∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1).choose k : ℚ) / (k : ℚ)) -
        (∑ k ∈ Finset.Ico 1 m, (m.choose k : ℚ) / (k : ℚ)) =
        ((m + 1 : ℚ) / (m : ℚ)) +
        ∑ k ∈ Finset.Ico 1 m, (m.choose (k - 1) : ℚ) / (k : ℚ) := by
      rw [Finset.sum_Ico_succ_top hm]
      have htop : ((m + 1).choose m : ℚ) = (m + 1 : ℚ) := by
        exact_mod_cast Nat.choose_succ_self_right m
      rw [htop]
      have hdiff : (∑ k ∈ Finset.Ico 1 m, ((m + 1).choose k : ℚ) / (k : ℚ)) -
          (∑ k ∈ Finset.Ico 1 m, (m.choose k : ℚ) / (k : ℚ)) =
          ∑ k ∈ Finset.Ico 1 m, (m.choose (k - 1) : ℚ) / (k : ℚ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        have hpas : ((m + 1).choose (j + 1) : ℚ) = (m.choose j : ℚ) + (m.choose (j + 1) : ℚ) := by
          exact_mod_cast Nat.choose_succ_succ m j
        simp only [Nat.add_sub_cancel]
        rw [hpas]
        ring
      linarith
    have hR3 : ∑ k ∈ Finset.Ico 1 m, (m.choose (k - 1) : ℚ) / (k : ℚ) =
        ((2 : ℚ) ^ (m + 1) - 2) / (m + 1 : ℚ) - 1 := by
      have hmul : (m + 1 : ℚ) * ∑ k ∈ Finset.Ico 1 m, (m.choose (k - 1) : ℚ) / (k : ℚ) =
          ∑ k ∈ Finset.Ico 1 m, ((m + 1).choose k : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        simp only [Nat.add_sub_cancel]
        have hj_ne : ((j : ℚ) + 1) ≠ 0 := by positivity
        have habsQ : ((j : ℚ) + 1) * ((m + 1).choose (j + 1) : ℚ) =
            ((m : ℚ) + 1) * (m.choose j : ℚ) := by
          exact_mod_cast mul_choose_succ m j
        push_cast
        field_simp [hj_ne]
        linarith
      have hsum_top : ∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1).choose k : ℚ) =
          (2 : ℚ) ^ (m + 1) - 2 := sum_Ico_choose_eq (m + 1) (by omega)
      rw [Finset.sum_Ico_succ_top hm] at hsum_top
      have htop : ((m + 1).choose m : ℚ) = (m + 1 : ℚ) := by
        exact_mod_cast Nat.choose_succ_self_right m
      rw [htop] at hsum_top
      have hsum_m : ∑ k ∈ Finset.Ico 1 m, ((m + 1).choose k : ℚ) =
          (2 : ℚ) ^ (m + 1) - 2 - (m + 1 : ℚ) := by linarith
      rw [hsum_m] at hmul
      have hm1_ne : (m + 1 : ℚ) ≠ 0 := ne_of_gt hm1_pos
      field_simp [hm1_ne]
      linarith
    have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
    have hstep : 1 / (m : ℚ) + ((m + 1 : ℚ) / (m : ℚ)) +
        (((2 : ℚ) ^ (m + 1) - 2) / (m + 1 : ℚ) - 1) =
        ((2 : ℚ) ^ (m + 1) - 2) / (m + 1 : ℚ) + 2 / (m : ℚ) := by
      field_simp [hm_ne]
      ring
    linarith

/-- Helper: in `ZMod p` for prime `p`, `((p - 1).choose k : ZMod p) = (-1)^k` for `k < p`. -/
private lemma choose_pred_zmod {p : ℕ} (hp : p.Prime) :
    ∀ k, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hpas : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      conv_lhs => rw [hp1]
      exact Nat.choose_succ_succ (p - 1) j
    have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by omega)
    have hzero : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hpas, Nat.cast_add, ih (by omega)] at hzero
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right hzero

/-- Helper: for prime `p > 3`, `∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = 0`. -/
private lemma sum_inv_sq_zmod_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hS : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 =
      ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    have hrange : (∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ 2) =
        ∑ x : ZMod p, (x⁻¹) ^ 2 := by
      refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have hval := congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval
      · intro x _
        exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
      · intro _ _; rfl
    rw [← hrange]
    have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp
  rw [hS]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have := Nat.le_of_dvd (by decide) hd
    omega
  set S : ZMod p := ∑ x : ZMod p, (x⁻¹) ^ 2
  have hscale : (4 : ZMod p) * S = S := by
    have h4 : (4 : ZMod p) * S = ∑ x : ZMod p, (((2 : ZMod p)⁻¹ * x)⁻¹) ^ 2 := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_inv, inv_inv, mul_pow]
      ring
    rw [h4]
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (2 : ZMod p)⁻¹ (inv_ne_zero h2ne)
    exact Fintype.sum_equiv e _ (fun y => (y⁻¹) ^ 2) (fun _ => rfl)
  have h3S : (3 : ZMod p) * S = 0 := by
    have : ((4 : ZMod p) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hscale, sub_self]
    simpa [show (4 : ZMod p) - 1 = 3 by norm_num] using this
  exact (mul_eq_zero.mp h3S).resolve_left h3ne

/-- Helper: for odd prime `p`, `∑ k ∈ Ico 1 p, (-1)^(k - 1) * ((k : ZMod p)⁻¹)^2 = 0`. -/
private lemma sum_alt_inv_sq_zmod_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∑ k ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  set S : ZMod p := ∑ k ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ 2
  have hrev : S = -S := by
    have hbij : S = ∑ k ∈ Finset.Ico 1 p,
        (-1 : ZMod p) ^ ((p - k) - 1) * (((p - k : ℕ) : ZMod p)⁻¹) ^ 2 := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro y hy; rw [Finset.mem_Ico] at hy
        exact ⟨p - y, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        rw [Nat.sub_sub_self (by omega)]
    conv_lhs => rw [hbij]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hsq : (((p - k : ℕ) : ZMod p)⁻¹) ^ 2 = ((k : ZMod p)⁻¹) ^ 2 := by
      rw [hcast, inv_neg, neg_sq]
    have hsign : (-1 : ZMod p) ^ ((p - k) - 1) = -((-1 : ZMod p) ^ (k - 1)) := by
      have hpar : ((p - k) - 1) + (k - 1) = p - 2 := by omega
      have h1 : (-1 : ZMod p) ^ (((p - k) - 1) + (k - 1)) = -1 := by
        rw [hpar]
        exact Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
      rw [pow_add] at h1
      have hmul : ((-1 : ZMod p) ^ (k - 1)) * ((-1 : ZMod p) ^ (k - 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ZMod p) ^ ((p - k) - 1)
          = (-1 : ZMod p) ^ ((p - k) - 1) * 1 := (mul_one _).symm
        _ = (-1 : ZMod p) ^ ((p - k) - 1) * (((-1 : ZMod p) ^ (k - 1)) * ((-1 : ZMod p) ^ (k - 1))) := by
            rw [hmul]
        _ = ((-1 : ZMod p) ^ ((p - k) - 1) * (-1 : ZMod p) ^ (k - 1)) * (-1 : ZMod p) ^ (k - 1) := by
            ring
        _ = (-1) * (-1 : ZMod p) ^ (k - 1) := by rw [h1]
        _ = -((-1 : ZMod p) ^ (k - 1)) := by ring
    rw [hsq, hsign, neg_mul]
  have h2S : (2 : ZMod p) * S = 0 := by
    have : S + S = 0 := by
      conv_lhs => rhs; rw [hrev]
      exact add_neg_cancel S
    simpa [two_mul] using this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    omega
  exact (mul_eq_zero.mp h2S).resolve_left h2ne

/-- Helper: for `1 ≤ k < p` with `p` prime, `(k : ZMod (p^2))` is a unit, so `k * k⁻¹ = 1`. -/
private lemma natCast_mul_inv_zmod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 := by
  have hcop : Nat.Coprime k (p ^ 2) :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm.pow_right 2
  have hu : IsUnit (k : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime k (p ^ 2)).mpr hcop
  exact ZMod.mul_inv_of_unit _ hu

/-- Helper: `p * ((p - k : ℕ) : ZMod (p^2))⁻¹ = -p * (k : ZMod (p^2))⁻¹` for `1 ≤ k < p`. -/
private lemma p_mul_inv_sub_zmod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
      -(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by
  have hmul1 : ((p - k : ℕ) : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
    natCast_mul_inv_zmod_sq hp (by omega) (by omega)
  have hmul2 : (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 :=
    natCast_mul_inv_zmod_sq hp hk1 hkp
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq]; exact_mod_cast ZMod.natCast_self (p ^ 2)
  have hsub : (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2)) =
      -(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
    rw [Nat.cast_sub (by omega), mul_sub, hp2, zero_sub]
    ring
  calc
    (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹
      = (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ *
          ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) := by rw [hmul2, mul_one]
    _ = ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) *
          ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹ := by ring
    _ = -((p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))) *
          ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ * (k : ZMod (p ^ 2))⁻¹ := by
          rw [hsub]; ring
    _ = -(p : ZMod (p ^ 2)) * (((p - k : ℕ) : ZMod (p ^ 2)) *
          ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) * (k : ZMod (p ^ 2))⁻¹ := by ring
    _ = -(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by rw [hmul1, mul_one]

/-- Helper: canonical cast from `ZMod (p^2)` to `ZMod p` preserves inverses of units `1 ≤ k < p`. -/
private lemma castHom_inv_zmod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((k : ZMod (p ^ 2))⁻¹) =
      (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  set f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hkne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff k p).mp h0
    exact Nat.not_dvd_of_pos_of_lt hk1 hkp hd
  have h1 : f ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) = 1 := by
    rw [natCast_mul_inv_zmod_sq hp hk1 hkp, map_one]
  rw [map_mul, map_natCast] at h1
  exact mul_left_cancel₀ hkne (h1.trans (mul_inv_cancel₀ hkne).symm)

/-- Lift a `ZMod (p^2)` element whose image in `ZMod p` vanishes: `p * x = 0`. -/
private lemma p_mul_eq_zero_of_castHom_eq_zero {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hval : ((x.val : ℕ) : ZMod p) = 0 := by
    have h1 := hx
    rw [← ZMod.natCast_zmod_val x, map_natCast] at h1
    exact h1
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  obtain ⟨c, hc⟩ := hdvd
  rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul, ← mul_assoc, ← sq]
  have hp2 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
  push_cast at hp2 ⊢
  rw [hp2, zero_mul]

/-- Step 2: Wolstenholme's theorem mod `p^2`:
for every prime `p > 3`, `∑ k ∈ Ico 1 p, (k : ZMod (p^2))⁻¹ = 0`. -/
theorem harmonic_sum_zmod_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹ = 0 := by
  set H : ZMod (p ^ 2) := ∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹
  have hrev : H = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro y hy; rw [Finset.mem_Ico] at hy
      exact ⟨p - y, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk
      rw [Nat.sub_sub_self (by omega)]
  have h2H : (2 : ZMod (p ^ 2)) * H =
      -(p : ZMod (p ^ 2)) * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 2 := by
    have hadd : (2 : ZMod (p ^ 2)) * H = H + H := two_mul H
    rw [hadd]
    conv_lhs => rhs; rw [hrev]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hmul1 := natCast_mul_inv_zmod_sq hp hk.1 hk.2
    have hmul2 := natCast_mul_inv_zmod_sq hp (by omega : 1 ≤ p - k) (by omega : p - k < p)
    have hsum_eq : (k : ZMod (p ^ 2)) + ((p - k : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    have hpair : (k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
        (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by
      calc
        (k : ZMod (p ^ 2))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 2))⁻¹
          = (k : ZMod (p ^ 2))⁻¹ * (((p - k : ℕ) : ZMod (p ^ 2)) *
              ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) +
            ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) *
              ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by rw [hmul1, hmul2, mul_one, one_mul]
        _ = ((k : ZMod (p ^ 2)) + ((p - k : ℕ) : ZMod (p ^ 2))) *
              (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by ring
        _ = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ *
              ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ := by rw [hsum_eq]
    rw [hpair]
    calc
      (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹
        = ((p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) * (k : ZMod (p ^ 2))⁻¹ := by ring
      _ = (-(p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) * (k : ZMod (p ^ 2))⁻¹ := by
          rw [p_mul_inv_sub_zmod_sq hp hk.1 hk.2]
      _ = -(p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) ^ 2 := by ring
  have hcast_zero : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hcongr : ∑ k ∈ Finset.Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (((k : ZMod (p ^ 2))⁻¹) ^ 2) =
        ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [map_pow, castHom_inv_zmod_sq hp hk.1 hk.2]
    rw [hcongr]
    exact sum_inv_sq_zmod_eq_zero hp hp3
  have h2H_zero : (2 : ZMod (p ^ 2)) * H = 0 := by
    rw [h2H, neg_mul, p_mul_eq_zero_of_castHom_eq_zero hp _ hcast_zero, neg_zero]
  have h2unit : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := by
    simpa using natCast_mul_inv_zmod_sq (k := 2) hp (by omega) (by omega)
  calc
    H = ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) * H := by rw [h2unit, one_mul]
    _ = (2 : ZMod (p ^ 2))⁻¹ * ((2 : ZMod (p ^ 2)) * H) := by ring
    _ = 0 := by rw [h2H_zero, mul_zero]

/-- Step 3: Binomial inverse sum vanishes mod `p^2`:
for every odd prime `p`, `∑ k ∈ Ico 1 p, (p.choose k : ZMod (p^2)) * (k : ZMod (p^2))⁻¹ = 0`. -/
theorem binom_div_sum_zmod_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∑ k ∈ Finset.Ico 1 p, (p.choose k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 0 := by
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      (p.choose k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ =
      (p : ZMod (p ^ 2)) * (((p - 1).choose (k - 1) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) ^ 2) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
    simp only [Nat.add_sub_cancel]
    have habs : ((j + 1) * p.choose (j + 1) : ℕ) = p * (p - 1).choose j := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      conv_lhs => rw [hp1]
      conv_rhs => rw [hp1]
      exact mul_choose_succ (p - 1) j
    have habsZ : ((j + 1 : ℕ) : ZMod (p ^ 2)) * (p.choose (j + 1) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((p - 1).choose j : ZMod (p ^ 2)) := by
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) habs
      simpa [Nat.cast_mul] using h
    have hmul := natCast_mul_inv_zmod_sq hp (by omega : 1 ≤ j + 1) hk.2
    calc
      (p.choose (j + 1) : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹
        = (((j + 1 : ℕ) : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) *
            ((p.choose (j + 1) : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) := by
          rw [hmul, one_mul]
      _ = (((j + 1 : ℕ) : ZMod (p ^ 2)) * (p.choose (j + 1) : ZMod (p ^ 2))) *
            (((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by ring
      _ = (p : ZMod (p ^ 2)) * (((p - 1).choose j : ZMod (p ^ 2)) *
            (((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) := by rw [habsZ]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  apply p_mul_eq_zero_of_castHom_eq_zero hp
  rw [map_sum]
  have hcongr : ∑ k ∈ Finset.Ico 1 p,
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        (((p - 1).choose (k - 1) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) ^ 2) =
      ∑ k ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [map_mul, map_natCast, map_pow, castHom_inv_zmod_sq hp hk.1 hk.2,
      choose_pred_zmod hp (k - 1) (by omega)]
  rw [hcongr]
  exact sum_alt_inv_sq_zmod_eq_zero hp hp2

/-- **Tier 1 Certified Proof of the Prime Direction (`←`) of `OeisA108866.conjecture`:**
For every prime `p > 3`, `(ratExpression p).num ≡ 0 [ZMOD (p ^ 2 : ℤ)]`. -/
theorem prime_implies_ratExpression_num_modEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (ratExpression p).num ≡ 0 [ZMOD (p ^ 2 : ℤ)] := by
  set D : ℕ := (p - 1).factorial
  have hD_cop : Nat.Coprime D p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr fun hd => by
      have hle : p ≤ p - 1 := hp.dvd_factorial.mp hd
      omega
  set M : ℕ := ∑ k ∈ Finset.Ico 1 p, (D / k) * (1 + p.choose k)
  have hD_mul_eq : (D : ℚ) * ratExpression p = (M : ℚ) := by
    rw [ratExpression_eq_harmonic_add_binom_sum p hp.one_le, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    simp only [M, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk_dvd : k ∣ D := Nat.dvd_factorial hk.1 (by omega)
    have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hdiv_mul : ((D / k : ℕ) : ℚ) * (k : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hk_dvd
    field_simp [hk_ne]
    linarith
  have hM_zmod : (M : ZMod (p ^ 2)) = 0 := by
    have hM_eq : (M : ZMod (p ^ 2)) = (D : ZMod (p ^ 2)) *
        ((∑ k ∈ Finset.Ico 1 p, (k : ZMod (p ^ 2))⁻¹) +
         (∑ k ∈ Finset.Ico 1 p, (p.choose k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      simp only [M, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hk_dvd : k ∣ D := Nat.dvd_factorial hk.1 (by omega)
      have hmul := natCast_mul_inv_zmod_sq hp hk.1 hk.2
      have hdivZ : ((D / k : ℕ) : ZMod (p ^ 2)) = (D : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by
        have h1 : ((D / k : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) = (D : ZMod (p ^ 2)) := by
          have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (Nat.div_mul_cancel hk_dvd)
          simpa [Nat.cast_mul] using hc
        calc
          ((D / k : ℕ) : ZMod (p ^ 2))
            = ((D / k : ℕ) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) := by
              rw [hmul, mul_one]
          _ = (((D / k : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) * (k : ZMod (p ^ 2))⁻¹ := by
              ring
          _ = (D : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by rw [h1]
      rw [hdivZ]
      ring
    rw [hM_eq, harmonic_sum_zmod_sq_eq_zero hp hp3, binom_div_sum_zmod_sq_eq_zero hp (by omega),
      add_zero, mul_zero]
  have hp2_dvd_M : p ^ 2 ∣ M := (ZMod.natCast_eq_zero_iff M (p ^ 2)).mp hM_zmod
  set r := ratExpression p
  have hr_eq : (D : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) = (M : ℚ) := by
    simpa [Rat.num_div_den] using hD_mul_eq
  have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hintQ : (D : ℚ) * (r.num : ℚ) = (M : ℚ) * (r.den : ℚ) := by
    field_simp [hden_ne] at hr_eq
    linarith
  have hintZ : (D : ℤ) * r.num = (M : ℤ) * (r.den : ℤ) := by exact_mod_cast hintQ
  have habs_eq : D * r.num.natAbs = M * r.den := by
    have h := congrArg Int.natAbs hintZ
    simpa [Int.natAbs_mul] using h
  have hp2_dvd_prod : p ^ 2 ∣ D * r.num.natAbs := by
    rw [habs_eq]
    exact dvd_mul_of_dvd_left hp2_dvd_M r.den
  have hcop_nat : Nat.Coprime (p ^ 2) D := (hD_cop.pow_right 2).symm
  have hp2_dvd_natAbs : p ^ 2 ∣ r.num.natAbs := hcop_nat.dvd_of_dvd_mul_left hp2_dvd_prod
  have hp2_dvd_num : (p ^ 2 : ℤ) ∣ r.num := by
    have : ((p ^ 2 : ℕ) : ℤ) ∣ r.num := Int.natCast_dvd.mpr hp2_dvd_natAbs
    simpa using this
  rw [Int.modEq_zero_iff_dvd]
  exact hp2_dvd_num

#print axioms ratExpression_eq_harmonic_add_binom_sum
#print axioms harmonic_sum_zmod_sq_eq_zero
#print axioms binom_div_sum_zmod_sq_eq_zero
#print axioms prime_implies_ratExpression_num_modEq_zero

end Discoveries2026.OeisA108866PrimeDivisibility
