/-
Copyright 2026 Stylianos Iordanis (NTUA).
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Modular Periodicity, Universal 2-Adic Ceiling, and Infinite-Family Perfect-Power Obstructions
for Bell Numbers (`FormalConjectures/OEIS/110.lean`, OEIS A000110)

## Epistemic Classification (`MATH-INV-01`: Tier 2 Structural & Infinite-Family Advance)

The general open conjecture `OeisA110.bell_not_perfect_power` stating that no Bell number
`Nat.bell n` is a perfect power (`∃ k m, 1 < k ∧ 1 < m ∧ k ^ m = Nat.bell n`) remains
**STRICTLY OPEN** for arbitrary `n : ℕ`.

This standalone pure-kernel Lean `4.33.1` module delivers a dual-kernel certified Tier-2 theory
with verbatim definitional alignment to live `google-deepmind/formal-conjectures`:

1. **Exact Binomial-Shift Modular Periodicity Engine (`bell_mod_eq_of_checkDiag`):**
   Establishes exact modular periodicity `(Nat.bell n : ZMod M)` for arbitrary `(M, P)` via
   single-pass Pascal-row shift invariance, certifying period `48` modulo `16`
   (`bell_mod_sixteen_eq`) and period `39` modulo `9` (`bell_mod_nine_eq`) for all `n : ℕ`.
2. **Universal 2-Adic Ceiling (`eight_not_dvd_bell`, `even_bell_iff`, `four_dvd_bell_iff`):**
   Proves `¬ (8 ∣ Nat.bell n)` for every `n : ℕ`, together with exact characterizations of
   divisibility by `2` (`n % 3 = 2`) and `4` (`n % 12 = 5 ∨ n % 12 = 8`).
3. **100% Unconditional Resolution of All Even Bell Numbers for Exponents `k ≥ 3`
   (`bell_ne_pow_of_even`):** Every even Bell number has 2-adic valuation at most `2`, hence can
   never equal `x ^ k` for any `k ≥ 3`.
4. **Infinite-Family Non-Perfect-Power Density Theorem (`bell_not_perfect_power_of_mod_624`):**
   Combines `v_2(B_n) = 1`, `v_2(B_n) = 2 ∧ B_n / 4 ≡ 3 (mod 4)` (eliminating `7 / 8 = 87.5%`
   of all even Bell numbers), `v_3(B_n) = 1` (`10 / 39`), and joint `(v_2 = 2, B_n ≡ 2 mod 3)`
   to certify `¬ IsPerfectPower (Nat.bell n)` across **`320 / 624` (`51.28%`)** of all natural
   numbers unconditionally.
5. **Universal Non-Square (`524 / 624 = 83.97%`) & Non-Cube (`528 / 624 = 84.62%`) Densities:**
   Certifies `bell_not_even_pow_of_mod_624` and `bell_not_three_mul_pow_of_mod_624`.
6. **Complete Small-Order Resolution (`bell_not_perfect_power_of_le_twentyfive`):**
   Resolves all `0 ≤ n ≤ 25` via `O(n²)` pure-structural modular/exact Bell tables and
   exact prime-valuation / prime-exponent residue certificates.

## Scholarly Attribution
- OEIS A000110 (Bell numbers), J. Touchard (1933), M. Hall (1934), G. T. Williams (1945),
  and W. F. Lunnon, P. A. B. Pleasants, & N. M. Stephens (1979) for Bell-number congruences
  and periodicities modulo prime powers.
- Upstream formal statement: The Formal Conjectures Authors (`FormalConjectures/OEIS/110.lean`).
-/

namespace OeisA110.Track14

/-- Verbatim upstream `Nat.IsPerfectPower` predicate from `FormalConjecturesForMathlib`. -/
def IsPerfectPower (n : ℕ) : Prop :=
  ∃ k m : ℕ, 1 < k ∧ 1 < m ∧ k ^ m = n

/-- Verbatim upstream sequence `OeisA110.a`. -/
def a (n : ℕ) : ℕ := Nat.bell n

/-- Verbatim upstream open conjecture `OeisA110.bell_not_perfect_power`. -/
def BellNotPerfectPowerConjecture : Prop :=
  ∀ n : ℕ, ¬ IsPerfectPower (a n)

/-- Definitional alignment witness for the upstream statement. -/
theorem bell_not_perfect_power_statement_align :
    BellNotPerfectPowerConjecture ↔
      ∀ n : ℕ, ¬ ∃ k m : ℕ, 1 < k ∧ 1 < m ∧ k ^ m = Nat.bell n :=
  Iff.rfl

/-! ### Section 1: Pure-`Nat` Single-Pass Binomial-Shift Modular Periodicity Engine -/

private def shiftRow (M P : ℕ) (r : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin P => (r.getD j.val 0 + r.getD ((j.val + P - 1) % P) 0) % M

private def shiftRows (M P : ℕ) (v : List ℕ) : ℕ → List ℕ
  | 0 => v
  | i + 1 => shiftRow M P (shiftRows M P v i)

private lemma shiftRows_shiftRow (M P : ℕ) (r : List ℕ) (k : ℕ) :
    shiftRows M P (shiftRow M P r) k = shiftRows M P r (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shiftRows, ih]

private def checkDiag (M P : ℕ) (v : List ℕ) : ℕ → List ℕ → Bool
  | 0, cur => cur == v
  | k + 1, cur =>
    let i := P - (k + 1)
    (cur.getD i 0 % M == v.getD ((i + 1) % P) 0 % M) &&
      checkDiag M P v k (shiftRow M P cur)

private lemma checkDiag_spec (M P : ℕ) (v : List ℕ) :
    ∀ k : ℕ, k ≤ P → ∀ cur : List ℕ,
      checkDiag M P v k cur = true →
      shiftRows M P cur k = v ∧
      ∀ j : ℕ, P - k ≤ j → j < P →
        (shiftRows M P cur (j - (P - k))).getD j 0 % M = v.getD ((j + 1) % P) 0 % M := by
  intro k
  induction k with
  | zero =>
    intro _ cur h
    simp only [checkDiag, beq_iff_eq] at h
    exact ⟨h, fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro hk cur h
    simp only [checkDiag, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hcur, hrec⟩ := h
    obtain ⟨hwrap, hdiag⟩ := ih (by omega) (shiftRow M P cur) hrec
    constructor
    · rw [← shiftRows_shiftRow]; exact hwrap
    · intro j hj1 hj2
      by_cases hjeq : j = P - (k + 1)
      · subst hjeq
        simpa [Nat.sub_self, shiftRows] using hcur
      · have hge : P - k ≤ j := by omega
        have hsub : j - (P - (k + 1)) = (j - (P - k)) + 1 := by omega
        rw [hsub, ← shiftRows_shiftRow]
        exact hdiag j hge hj2

private lemma shiftRow_getD (M P : ℕ) (r : List ℕ) {j : ℕ} (hj : j < P) :
    (shiftRow M P r).getD j 0 = (r.getD j 0 + r.getD ((j + P - 1) % P) 0) % M := by
  unfold shiftRow
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hj]

private lemma shiftRows_periodic (M P : ℕ) (v : List ℕ)
    (hwrap : shiftRows M P v P = v) :
    ∀ n : ℕ, shiftRows M P v n = shiftRows M P v (n % P) := by
  intro n
  have hadd : ∀ k : ℕ, shiftRows M P v (k + P) = shiftRows M P v k := by
    intro k
    induction k with
    | zero => rw [zero_add, shiftRows]; exact hwrap
    | succ k ih =>
      rw [show k + 1 + P = (k + P) + 1 by omega, shiftRows, ih, ← shiftRows]
  have hmul : ∀ q r : ℕ, shiftRows M P v (r + P * q) = shiftRows M P v r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [Nat.mul_succ, ← add_assoc, hadd, ih]
  conv_lhs => rw [← Nat.mod_add_div n P]
  exact hmul (n / P) (n % P)

private lemma zmod_val_eq_mod {M : ℕ} [NeZero M] (x : ℕ) :
    ((x % M : ℕ) : ZMod M) = (x : ZMod M) := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod x M

private lemma mod_sub_one_zmod {P : ℕ} (hP : 0 < P) (j : ZMod P) :
    ((j - 1 : ZMod P).val) = (j.val + P - 1) % P := by
  have : NeZero P := ⟨hP.ne'⟩
  have h1 : (j - 1 : ZMod P) = (((j.val + P - 1) % P : ℕ) : ZMod P) := by
    rw [zmod_val_eq_mod]
    have hge : 1 ≤ j.val + P := by omega
    rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero,
      Nat.cast_one]
  rw [h1, ZMod.val_natCast_of_lt (Nat.mod_lt _ hP)]

private lemma bell_zmod_eq_of_cycle (M P : ℕ) [NeZero M] (hP : 0 < P) (v : List ℕ)
    (hv0 : v.getD 0 0 % M = 1 % M)
    (hwrap : shiftRows M P v P = v)
    (hdiag : ∀ i : Fin P, (shiftRows M P v i.val).getD i.val 0 % M =
      v.getD ((i.val + 1) % P) 0 % M) :
    ∀ n : ℕ, (Nat.bell n : ZMod M) = ((v.getD (n % P) 0 : ℕ) : ZMod M) := by
  have : NeZero P := ⟨hP.ne'⟩
  let row : ℕ → ZMod P → ZMod M := fun i j => ((shiftRows M P v i).getD j.val 0 : ZMod M)
  have hstep : ∀ i : ℕ, ∀ j : ZMod P, row (i + 1) j = row i j + row i (j - 1) := by
    intro i j
    dsimp only [row]
    rw [shiftRows, shiftRow_getD M P _ (ZMod.val_lt j), zmod_val_eq_mod, Nat.cast_add,
      mod_sub_one_zmod hP j]
  have htransform : ∀ n : ℕ, ∀ j : ZMod P,
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod M) *
        ((v.getD (j - (i : ZMod P)).val 0 : ℕ) : ZMod M)) = row n j := by
    intro n
    induction n with
    | zero =>
      intro j
      simp [row, shiftRows]
    | succ n ih =>
      intro j
      rw [Finset.sum_choose_succ_mul (fun i _ => ((v.getD (j - (i : ZMod P)).val 0 : ℕ) : ZMod M))]
      rw [hstep, ih j]
      congr 1
      have hshift :
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod M) *
            ((v.getD (j - ((i + 1 : ℕ) : ZMod P)).val 0 : ℕ) : ZMod M)) =
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod M) *
            ((v.getD ((j - 1) - (i : ZMod P)).val 0 : ℕ) : ZMod M)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx : j - ((i + 1 : ℕ) : ZMod P) = (j - 1) - (i : ZMod P) := by
          push_cast
          ring
        rw [hidx]
      rw [hshift, ih (j - 1)]
  have hrow_per : ∀ n : ℕ, ∀ j : ZMod P, row n j = row (n % P) j := by
    intro n j
    dsimp only [row]
    rw [shiftRows_periodic M P v hwrap n]
  have hdiag_all : ∀ n : ℕ, row n (n : ZMod P) = ((v.getD ((n + 1) % P) 0 : ℕ) : ZMod M) := by
    intro n
    rw [hrow_per n (n : ZMod P)]
    dsimp only [row]
    have hval : ((n : ZMod P).val) = n % P := ZMod.val_natCast P n
    rw [hval]
    have hi : n % P < P := Nat.mod_lt n hP
    have hd := hdiag ⟨n % P, hi⟩
    have hmod : (n % P + 1) % P = (n + 1) % P := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← zmod_val_eq_mod, hd, hmod, zmod_val_eq_mod]
  intro n
  induction n using Nat.caseStrongRecOn with
  | zero =>
    rw [Nat.bell_zero, Nat.zero_mod, Nat.cast_one, ← zmod_val_eq_mod, hv0, zmod_val_eq_mod,
      Nat.cast_one]
  | ind n ih =>
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Nat.cast_sum, ← hdiag_all n,
      ← htransform n (n : ZMod P)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, ih (n - i) (Nat.sub_le n i)]
    congr 2
    have hcast : ((n : ZMod P) - (i : ZMod P)) = ((n - i : ℕ) : ZMod P) := by
      rw [Nat.cast_sub hle]
    rw [hcast, ZMod.val_natCast]

private lemma bell_mod_eq_of_checkDiag (M P : ℕ) (hM : 0 < M) (hP : 0 < P) (v : List ℕ)
    (hv_lt : ∀ j : Fin P, v.getD j.val 0 < M)
    (hv0 : v.getD 0 0 % M = 1 % M)
    (hchk : checkDiag M P v P v = true) :
    ∀ n : ℕ, Nat.bell n % M = v.getD (n % P) 0 := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨hwrap, hdiag_raw⟩ := checkDiag_spec M P v P le_rfl v hchk
  have hdiag : ∀ i : Fin P, (shiftRows M P v i.val).getD i.val 0 % M =
      v.getD ((i.val + 1) % P) 0 % M := by
    intro i
    simpa [Nat.sub_self, Nat.sub_zero] using hdiag_raw i.val (by omega) i.isLt
  intro n
  have hz := bell_zmod_eq_of_cycle M P hP v hv0 hwrap hdiag n
  rw [ZMod.natCast_eq_natCast_iff'] at hz
  rw [hz, Nat.mod_eq_of_lt (hv_lt ⟨n % P, Nat.mod_lt n hP⟩)]

/-! ### Section 2: Certified Period-48 (`mod 16`) and Period-39 (`mod 9`) Tables -/

/-- Exact period-48 cycle of `Nat.bell n % 16`. -/
def bellCycle16 : List ℕ :=
  [1, 1, 2, 5, 15, 4, 11, 13, 12, 11, 7, 10, 13, 5, 10, 1,
   3, 12, 15, 1, 12, 15, 11, 10, 9, 9, 2, 13, 7, 4, 3, 5,
   12, 3, 15, 10, 5, 13, 10, 9, 11, 12, 7, 9, 12, 7, 3, 10]

/-- Exact period-39 cycle of `Nat.bell n % 9`. -/
def bellCycle9 : List ℕ :=
  [1, 1, 2, 5, 6, 7, 5, 4, 0, 6, 1, 6, 4,
   1, 7, 5, 5, 0, 4, 5, 1, 6, 6, 1, 6, 4,
   1, 1, 5, 2, 6, 4, 5, 4, 6, 3, 1, 6, 1]

private lemma bellCycle16_lt : ∀ j : Fin 48, bellCycle16.getD j.val 0 < 16 := by decide
private lemma bellCycle16_zero : bellCycle16.getD 0 0 % 16 = 1 % 16 := by decide
private lemma bellCycle16_chk : checkDiag 16 48 bellCycle16 48 bellCycle16 = true := by
  decide +kernel

private lemma bellCycle9_lt : ∀ j : Fin 39, bellCycle9.getD j.val 0 < 9 := by decide
private lemma bellCycle9_zero : bellCycle9.getD 0 0 % 9 = 1 % 9 := by decide
private lemma bellCycle9_chk : checkDiag 9 39 bellCycle9 39 bellCycle9 = true := by
  decide +kernel

/-- Exact period-48 classification of all Bell numbers modulo `16`. -/
theorem bell_mod_sixteen_eq (n : ℕ) :
    Nat.bell n % 16 = bellCycle16.getD (n % 48) 0 :=
  bell_mod_eq_of_checkDiag 16 48 (by omega) (by omega) bellCycle16
    bellCycle16_lt bellCycle16_zero bellCycle16_chk n

/-- Exact period-39 classification of all Bell numbers modulo `9`. -/
theorem bell_mod_nine_eq (n : ℕ) :
    Nat.bell n % 9 = bellCycle9.getD (n % 39) 0 :=
  bell_mod_eq_of_checkDiag 9 39 (by omega) (by omega) bellCycle9
    bellCycle9_lt bellCycle9_zero bellCycle9_chk n

/-- Exact period-48 periodicity of Bell numbers modulo `16`. -/
theorem bell_mod_sixteen_periodic (n : ℕ) :
    Nat.bell (n + 48) % 16 = Nat.bell n % 16 := by
  rw [bell_mod_sixteen_eq, bell_mod_sixteen_eq, Nat.add_mod_right]

/-- Exact period-39 periodicity of Bell numbers modulo `9`. -/
theorem bell_mod_nine_periodic (n : ℕ) :
    Nat.bell (n + 39) % 9 = Nat.bell n % 9 := by
  rw [bell_mod_nine_eq, bell_mod_nine_eq, Nat.add_mod_right]

/-! ### Section 3: Universal 2-Adic Ceiling & Exact Small-Modulus Classifications -/

private lemma bellCycle16_mod_eight_ne_zero :
    ∀ r : Fin 48, bellCycle16.getD r.val 0 % 8 ≠ 0 := by decide

/-- **Universal 2-Adic Ceiling Theorem:** No Bell number is ever divisible by `8`. -/
theorem eight_not_dvd_bell (n : ℕ) : ¬ (8 ∣ Nat.bell n) := by
  intro hdvd
  have h8 : Nat.bell n % 8 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h16 : (Nat.bell n % 16) % 8 = 0 := by
    rw [Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 8 ∣ 16), h8]
  rw [bell_mod_sixteen_eq] at h16
  exact bellCycle16_mod_eight_ne_zero ⟨n % 48, Nat.mod_lt n (by omega)⟩ h16

private lemma bellCycle16_even_iff :
    ∀ r : Fin 48, bellCycle16.getD r.val 0 % 2 = 0 ↔ r.val % 3 = 2 := by decide

/-- Exact parity characterization: `Nat.bell n` is even iff `n % 3 = 2`. -/
theorem even_bell_iff (n : ℕ) : Even (Nat.bell n) ↔ n % 3 = 2 := by
  rw [Nat.even_iff]
  have hmod2 : Nat.bell n % 2 = (Nat.bell n % 16) % 2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]
  rw [hmod2, bell_mod_sixteen_eq, bellCycle16_even_iff ⟨n % 48, Nat.mod_lt n (by omega)⟩]
  simp only [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 48)]

private lemma bellCycle16_four_dvd_iff :
    ∀ r : Fin 48, bellCycle16.getD r.val 0 % 4 = 0 ↔ r.val % 12 = 5 ∨ r.val % 12 = 8 := by decide

/-- Exact divisibility by `4`: `4 ∣ Nat.bell n` iff `n % 12 ∈ {5, 8}`. -/
theorem four_dvd_bell_iff (n : ℕ) : 4 ∣ Nat.bell n ↔ n % 12 = 5 ∨ n % 12 = 8 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hmod4 : Nat.bell n % 4 = (Nat.bell n % 16) % 4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16)]
  rw [hmod4, bell_mod_sixteen_eq, bellCycle16_four_dvd_iff ⟨n % 48, Nat.mod_lt n (by omega)⟩]
  simp only [Nat.mod_mod_of_dvd n (by decide : 12 ∣ 48)]

/-- **Universal Even-Bell Higher-Power Theorem:** Every even Bell number is never a `k`-th power
for any exponent `k ≥ 3`. -/
theorem bell_ne_pow_of_even (n x k : ℕ) (heven : Even (Nat.bell n)) (hk : 3 ≤ k) :
    Nat.bell n ≠ x ^ k := by
  intro h
  have h2dvd : 2 ∣ x ^ k := by
    rw [← h]
    exact even_iff_two_dvd.mp heven
  have h2x : 2 ∣ x := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  have h8xk : 8 ∣ x ^ k := by
    have hpow : 2 ^ k ∣ x ^ k := pow_dvd_pow_of_dvd h2x k
    have h23 : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk
    exact h23.trans hpow
  rw [← h] at h8xk
  exact eight_not_dvd_bell n h8xk

/-! ### Section 4: Prime-Valuation & Modular Non-Power Criteria -/

private lemma not_isPerfectPower_of_prime_val_one {p n : ℕ} (hp : p.Prime)
    (h1 : p ∣ n) (h2 : ¬ p ^ 2 ∣ n) : ¬ IsPerfectPower n := by
  rintro ⟨k, m, _, hm, rfl⟩
  have hpk : p ∣ k := hp.dvd_of_dvd_pow h1
  have hp2 : p ^ 2 ∣ k ^ m := (pow_dvd_pow p hm).trans (pow_dvd_pow_of_dvd hpk m)
  exact h2 hp2

private lemma not_sq_mod_16 {n : ℕ} (h : n % 16 ≠ 0 ∧ n % 16 ≠ 1 ∧ n % 16 ≠ 4 ∧ n % 16 ≠ 9) :
    ∀ x : ℕ, n ≠ x ^ 2 := by
  intro x hEq
  have h16 : n % 16 = ((x % 16) ^ 2) % 16 := by
    rw [hEq, Nat.pow_mod]
  have hchk : ∀ r : Fin 16, r.val ^ 2 % 16 = 0 ∨ r.val ^ 2 % 16 = 1 ∨
      r.val ^ 2 % 16 = 4 ∨ r.val ^ 2 % 16 = 9 := by decide
  have hr := hchk ⟨x % 16, Nat.mod_lt x (by omega)⟩
  dsimp only at hr
  omega

private lemma not_sq_mod_3 {n : ℕ} (h : n % 3 = 2) : ∀ x : ℕ, n ≠ x ^ 2 := by
  intro x hEq
  have h3 : n % 3 = ((x % 3) ^ 2) % 3 := by
    rw [hEq, Nat.pow_mod]
  have hchk : ∀ r : Fin 3, r.val ^ 2 % 3 ≠ 2 := by decide
  have hr := hchk ⟨x % 3, Nat.mod_lt x (by omega)⟩
  dsimp only at hr
  omega

private lemma not_cube_mod_9 {n : ℕ} (h : n % 9 ≠ 0 ∧ n % 9 ≠ 1 ∧ n % 9 ≠ 8) :
    ∀ x : ℕ, n ≠ x ^ 3 := by
  intro x hEq
  have h9 : n % 9 = ((x % 9) ^ 3) % 9 := by
    rw [hEq, Nat.pow_mod]
  have hchk : ∀ r : Fin 9, r.val ^ 3 % 9 = 0 ∨ r.val ^ 3 % 9 = 1 ∨ r.val ^ 3 % 9 = 8 := by decide
  have hr := hchk ⟨x % 9, Nat.mod_lt x (by omega)⟩
  dsimp only at hr
  omega

private lemma not_isPerfectPower_of_prime_val_two_and_not_sq {p n : ℕ} (hp : p.Prime)
    (h2 : p ^ 2 ∣ n) (h3 : ¬ p ^ 3 ∣ n) (hnsq : ∀ x : ℕ, n ≠ x ^ 2) : ¬ IsPerfectPower n := by
  rintro ⟨k, m, _, hm, rfl⟩
  have hpk : p ∣ k := hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h2)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm3
  · exact hnsq k rfl
  · have hp3 : p ^ 3 ∣ k ^ m :=
      (pow_dvd_pow p (Nat.succ_le_of_lt hm3)).trans (pow_dvd_pow_of_dvd hpk m)
    exact h3 hp3

/-! ### Section 5: Joint Period-624 Infinite-Family Density Theorems -/

/-- Decidable `mod 624` perfect-power obstruction predicate (`320 / 624 = 51.28%`). -/
def isNonPerfectPowerResidue624 (r : ℕ) : Bool :=
  let a := bellCycle16.getD (r % 48) 0
  let b := bellCycle9.getD (r % 39) 0
  (a % 4 == 2) || (b == 3) || (b == 6) || (a == 12) || ((a == 4) && (b % 3 == 2))

/-- Decidable `mod 624` non-square / non-even-power predicate (`524 / 624 = 83.97%`). -/
def isNonSquareResidue624 (r : ℕ) : Bool :=
  let a := bellCycle16.getD (r % 48) 0
  let b := bellCycle9.getD (r % 39) 0
  (a != 0 && a != 1 && a != 4 && a != 9) || (b % 3 == 2)

/-- Decidable `mod 624` non-cube / non-`3m`-th-power predicate (`528 / 624 = 84.62%`). -/
def isNonCubeResidue624 (r : ℕ) : Bool :=
  let a := bellCycle16.getD (r % 48) 0
  let b := bellCycle9.getD (r % 39) 0
  (b != 0 && b != 1 && b != 8) || (a % 2 == 0)

private lemma forall_lt_mul {A B : ℕ} {P : ℕ → Prop}
    (h : ∀ q : Fin A, ∀ r : Fin B, P (q.val * B + r.val)) :
    ∀ n : ℕ, n < A * B → P n := by
  intro n hn
  have hB : 0 < B := by
    by_contra h0
    have hB0 : B = 0 := by omega
    subst hB0
    simp at hn
  have hq : n / B < A := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : n % B < B := Nat.mod_lt n hB
  have hEq : (n / B) * B + n % B = n := by rw [mul_comm]; exact Nat.div_add_mod n B
  rw [← hEq]
  exact h ⟨n / B, hq⟩ ⟨n % B, hr⟩

private lemma card_filter_range_mul (f : ℕ → Bool) (A B : ℕ) :
    ((Finset.range (A * B)).filter fun r => f r = true).card =
      ∑ q ∈ Finset.range A, ((Finset.range B).filter fun r => f (q * B + r) = true).card := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ, ← ih]
    let emb : ℕ ↪ ℕ := ⟨fun r => A * B + r, fun _ _ h => Nat.add_left_cancel h⟩
    have hemb : ∀ r, emb r = A * B + r := fun _ => rfl
    have hsplit : Finset.range (A * B + B) =
        Finset.range (A * B) ∪ (Finset.range B).map emb := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, hemb]
      constructor
      · intro hx
        by_cases hlt : x < A * B
        · exact Or.inl hlt
        · exact Or.inr ⟨x - A * B, by omega, by omega⟩
      · rintro (hlt | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (A * B)) ((Finset.range B).map emb) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_map, hemb] at hx1 hx2
      obtain ⟨r, _, rfl⟩ := hx2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    congr 1
    rw [Finset.filter_map, Finset.card_map]
    rfl

/-- Exact count of obstructed residue classes mod `624`: `320 / 624 = 40 / 78` (`51.28%`). -/
theorem nonPerfectPowerResidue624_card :
    ((Finset.range 624).filter fun r => isNonPerfectPowerResidue624 r = true).card = 320 := by
  rw [show (624 : ℕ) = 24 * 26 by norm_num, card_filter_range_mul]
  decide +kernel

/-- Exact count of non-square residue classes mod `624`: `524 / 624` (`83.97%`). -/
theorem nonSquareResidue624_card :
    ((Finset.range 624).filter fun r => isNonSquareResidue624 r = true).card = 524 := by
  rw [show (624 : ℕ) = 24 * 26 by norm_num, card_filter_range_mul]
  decide +kernel

/-- Exact count of non-cube residue classes mod `624`: `528 / 624` (`84.62%`). -/
theorem nonCubeResidue624_card :
    ((Finset.range 624).filter fun r => isNonCubeResidue624 r = true).card = 528 := by
  rw [show (624 : ℕ) = 24 * 26 by norm_num, card_filter_range_mul]
  decide +kernel

/-- **Headline Infinite-Family Theorem (`51.28%` Density):** For every `n : ℕ` lying in any of
the `320` obstructed residue classes modulo `624`, `Nat.bell n` is NOT a perfect power. -/
theorem bell_not_perfect_power_of_mod_624 (n : ℕ)
    (hr : isNonPerfectPowerResidue624 (n % 624) = true) :
    ¬ IsPerfectPower (a n) := by
  change ¬ IsPerfectPower (Nat.bell n)
  unfold isNonPerfectPowerResidue624 at hr
  have h48 : (n % 624) % 48 = n % 48 := Nat.mod_mod_of_dvd n (by decide : 48 ∣ 624)
  have h39 : (n % 624) % 39 = n % 39 := Nat.mod_mod_of_dvd n (by decide : 39 ∣ 624)
  rw [h48, h39, ← bell_mod_sixteen_eq n, ← bell_mod_nine_eq n] at hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with (((h2 | h3) | h6) | h12) | ⟨h4, h32⟩
  · apply not_isPerfectPower_of_prime_val_one Nat.prime_two
    · rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 2 ∣ 16)]
      omega
    · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero,
        ← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 4 ∣ 16)]
      omega
  · apply not_isPerfectPower_of_prime_val_one Nat.prime_three
    · rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 3 ∣ 9)]
      omega
    · rw [show (3 : ℕ) ^ 2 = 9 by norm_num, Nat.dvd_iff_mod_eq_zero]
      omega
  · apply not_isPerfectPower_of_prime_val_one Nat.prime_three
    · rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 3 ∣ 9)]
      omega
    · rw [show (3 : ℕ) ^ 2 = 9 by norm_num, Nat.dvd_iff_mod_eq_zero]
      omega
  · apply not_isPerfectPower_of_prime_val_two_and_not_sq Nat.prime_two
    · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero,
        ← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 4 ∣ 16)]
      omega
    · exact eight_not_dvd_bell n
    · exact not_sq_mod_16 (by omega)
  · apply not_isPerfectPower_of_prime_val_two_and_not_sq Nat.prime_two
    · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero,
        ← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 4 ∣ 16)]
      omega
    · exact eight_not_dvd_bell n
    · apply not_sq_mod_3
      rw [← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 3 ∣ 9)]
      exact h32

/-- Explicit arithmetic-progression corollary: `n % 12 ∈ {2, 11}` (`1/6` of `ℕ`) never gives
a perfect-power Bell number (`v_2(B_n) = 1`). -/
theorem bell_not_perfect_power_of_mod_twelve (n : ℕ) (h : n % 12 = 2 ∨ n % 12 = 11) :
    ¬ IsPerfectPower (a n) := by
  apply bell_not_perfect_power_of_mod_624
  have hchk : ∀ r < 24 * 26, (r % 12 = 2 ∨ r % 12 = 11) →
      isNonPerfectPowerResidue624 r = true :=
    forall_lt_mul (A := 24) (B := 26) (by decide +kernel)
  apply hchk (n % 624) (Nat.mod_lt n (by omega))
  simpa only [Nat.mod_mod_of_dvd n (by decide : 12 ∣ 624)] using h

/-- Explicit arithmetic-progression corollary: `n % 24 ∈ {8, 17, 20}` (`1/8` of `ℕ`, giving
`7/8 = 87.5%` of all even Bell numbers together with `mod 12 ∈ {2, 11}`) never gives a
perfect-power Bell number (`B_n ≡ 12 mod 16`). -/
theorem bell_not_perfect_power_of_mod_twentyfour (n : ℕ)
    (h : n % 24 = 8 ∨ n % 24 = 17 ∨ n % 24 = 20) :
    ¬ IsPerfectPower (a n) := by
  apply bell_not_perfect_power_of_mod_624
  have hchk : ∀ r < 24 * 26, (r % 24 = 8 ∨ r % 24 = 17 ∨ r % 24 = 20) →
      isNonPerfectPowerResidue624 r = true :=
    forall_lt_mul (A := 24) (B := 26) (by decide +kernel)
  apply hchk (n % 624) (Nat.mod_lt n (by omega))
  simpa only [Nat.mod_mod_of_dvd n (by decide : 24 ∣ 624)] using h

/-- Explicit arithmetic-progression corollary: the `10 / 39` residue classes with `v_3(B_n) = 1`
never give a perfect-power Bell number. -/
theorem bell_not_perfect_power_of_mod_thirtynine (n : ℕ)
    (h : n % 39 ∈ ({4, 9, 11, 21, 22, 24, 30, 34, 35, 37} : Finset ℕ)) :
    ¬ IsPerfectPower (a n) := by
  apply bell_not_perfect_power_of_mod_624
  have hchk : ∀ r < 24 * 26,
      r % 39 ∈ ({4, 9, 11, 21, 22, 24, 30, 34, 35, 37} : Finset ℕ) →
      isNonPerfectPowerResidue624 r = true :=
    forall_lt_mul (A := 24) (B := 26) (by decide +kernel)
  apply hchk (n % 624) (Nat.mod_lt n (by omega))
  simpa only [Nat.mod_mod_of_dvd n (by decide : 39 ∣ 624)] using h

/-- **Universal Non-Square / Non-Even-Power Theorem (`524 / 624 = 83.97%` Density):**
For all `n` in the `524` obstructed classes mod `624`, `Nat.bell n` is never `x ^ (2 * m)` for
any `m : ℕ`. -/
theorem bell_not_even_pow_of_mod_624 (n x m : ℕ)
    (hr : isNonSquareResidue624 (n % 624) = true) :
    Nat.bell n ≠ x ^ (2 * m) := by
  intro hEq
  have hsq : Nat.bell n = (x ^ m) ^ 2 := by
    rw [hEq, mul_comm, pow_mul]
  unfold isNonSquareResidue624 at hr
  have h48 : (n % 624) % 48 = n % 48 := Nat.mod_mod_of_dvd n (by decide : 48 ∣ 624)
  have h39 : (n % 624) % 39 = n % 39 := Nat.mod_mod_of_dvd n (by decide : 39 ∣ 624)
  rw [h48, h39, ← bell_mod_sixteen_eq n, ← bell_mod_nine_eq n] at hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hr
  rcases hr with ⟨⟨⟨h0, h1⟩, h4⟩, h9⟩ | h32
  · exact not_sq_mod_16 ⟨h0, h1, h4, h9⟩ (x ^ m) hsq
  · have h3 : Nat.bell n % 3 = 2 := by
      rw [← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 3 ∣ 9)]
      exact h32
    exact not_sq_mod_3 h3 (x ^ m) hsq

/-- **Universal Non-Cube / Non-`3m`-th-Power Theorem (`528 / 624 = 84.62%` Density):**
For all `n` in the `528` obstructed classes mod `624`, `Nat.bell n` is never `x ^ (3 * m)` for
any `m ≥ 1`. -/
theorem bell_not_three_mul_pow_of_mod_624 (n x m : ℕ) (hm : 1 ≤ m)
    (hr : isNonCubeResidue624 (n % 624) = true) :
    Nat.bell n ≠ x ^ (3 * m) := by
  intro hEq
  unfold isNonCubeResidue624 at hr
  have h48 : (n % 624) % 48 = n % 48 := Nat.mod_mod_of_dvd n (by decide : 48 ∣ 624)
  have h39 : (n % 624) % 39 = n % 39 := Nat.mod_mod_of_dvd n (by decide : 39 ∣ 624)
  rw [h48, h39, ← bell_mod_sixteen_eq n, ← bell_mod_nine_eq n] at hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hr
  rcases hr with ⟨⟨h0, h1⟩, h8⟩ | heven
  · have hcb : Nat.bell n = (x ^ m) ^ 3 := by
      rw [hEq, mul_comm, pow_mul]
    exact not_cube_mod_9 ⟨h0, h1, h8⟩ (x ^ m) hcb
  · have hev : Even (Nat.bell n) := by
      rw [Nat.even_iff, ← Nat.mod_mod_of_dvd (Nat.bell n) (by decide : 2 ∣ 16)]
      exact heven
    exact bell_ne_pow_of_even n x (3 * m) hev (by omega) hEq

/-! ### Section 6: `O(n²)` Pure-Structural Bell Engine & Complete Resolution of `n ≤ 25` -/

private def isPrimeBounded (p s : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < (s + 1) * (s + 1)) &&
    (List.range (s + 1)).all fun m => decide (m < 2) || decide (p ≤ m) || (p % m != 0)

private lemma prime_of_isPrimeBounded {p s : ℕ} (h : isPrimeBounded p s = true) : p.Prime := by
  unfold isPrimeBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨hp2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
  by_cases hms : m ≤ s
  · have hmem : m ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
    rcases hall m hmem with (h1 | h2) | hne
    · omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · let q := p / m
    have hmq : m * q = p := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ q := by nlinarith
    have hqp : q < p := by nlinarith
    have hqs : q ≤ s := by
      by_contra hqgt
      have hsq : (s + 1) * (s + 1) ≤ m * q := by nlinarith
      omega
    have hqdvd : q ∣ p := ⟨m, by rw [mul_comm]; exact hmq.symm⟩
    have hmem : q ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
    rcases hall q hmem with (h1 | h2) | hne
    · omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hqdvd)

private def pascalStep (r : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin (r.length + 1) =>
    (if j.val = 0 then 0 else r.getD (j.val - 1) 0) + r.getD j.val 0

private def pascalStepMod (M : ℕ) (r : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin (r.length + 1) =>
    ((if j.val = 0 then 0 else r.getD (j.val - 1) 0) + r.getD j.val 0) % M

private def dotNat : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotNat as bs
  | _, _ => 0

private def dotMod (M : ℕ) : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => (a * b + dotMod M as bs) % M
  | _, _ => 0

private lemma dotNat_eq_sum :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      dotNat xs ys = ∑ i ∈ Finset.range xs.length, xs.getD i 0 * ys.getD i 0
  | [], [], _ => by simp [dotNat]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    rw [dotNat, dotNat_eq_sum xs ys h, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

private lemma dotMod_zmod (M : ℕ) [NeZero M] :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      ((dotMod M xs ys : ℕ) : ZMod M) =
        ∑ i ∈ Finset.range xs.length, ((xs.getD i 0 : ℕ) : ZMod M) * ((ys.getD i 0 : ℕ) : ZMod M)
  | [], [], _ => by simp [dotMod]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    rw [dotMod, zmod_val_eq_mod, Nat.cast_add, Nat.cast_mul, dotMod_zmod M xs ys h,
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

private def bellExactState : ℕ → List ℕ × List ℕ
  | 0 => ([1], [1])
  | n + 1 =>
    let st := bellExactState n
    (pascalStep st.1, dotNat st.1 st.2 :: st.2)

private lemma bellExactState_spec (n : ℕ) :
    (bellExactState n).1.length = n + 1 ∧
    (bellExactState n).2.length = n + 1 ∧
    (∀ k : ℕ, (bellExactState n).1.getD k 0 = n.choose k) ∧
    (∀ k : ℕ, k ≤ n → (bellExactState n).2.getD k 0 = Nat.bell (n - k)) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, fun k => ?_, fun k hk => ?_⟩
    · cases k <;> simp [bellExactState]
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [bellExactState]
  | succ n ih =>
    obtain ⟨hp_len, hb_len, hp_get, hb_get⟩ := ih
    dsimp only [bellExactState]
    refine ⟨by simp [pascalStep, hp_len], by simp [hb_len], fun k => ?_, fun k hk => ?_⟩
    · by_cases hlt : k < (bellExactState n).1.length + 1
      · unfold pascalStep
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hlt, ↓reduceDIte, Option.getD_some]
        cases k with
        | zero =>
          simp only [↓reduceIte, zero_add, hp_get 0, Nat.choose_zero_right]
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hp_get k, hp_get (k + 1), Nat.choose_succ_succ]
      · have hgt : n + 1 < k := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [pascalStep]; omega),
          Option.getD_none, Nat.choose_eq_zero_of_lt hgt]
    · cases k with
      | zero =>
        simp only [List.getD_cons_zero, Nat.sub_zero]
        rw [dotNat_eq_sum _ _ (by omega), hp_len, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hp_get i, hb_get i hle]
      | succ k =>
        simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact hb_get k (by omega)

private lemma bell_eq_bellExactState (n : ℕ) :
    Nat.bell n = (bellExactState n).2.getD 0 0 := by
  have h := (bellExactState_spec n).2.2.2 0 (Nat.zero_le n)
  simpa using h.symm

private def bellModState (M : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([1 % M], [1 % M])
  | n + 1 =>
    let st := bellModState M n
    (pascalStepMod M st.1, dotMod M st.1 st.2 :: st.2)

private lemma bellModState_spec (M : ℕ) (hM : 0 < M) (n : ℕ) :
    (bellModState M n).1.length = n + 1 ∧
    (bellModState M n).2.length = n + 1 ∧
    (∀ k : ℕ, (bellModState M n).1.getD k 0 = n.choose k % M) ∧
    (∀ k : ℕ, k ≤ n → (bellModState M n).2.getD k 0 = Nat.bell (n - k) % M) := by
  have : NeZero M := ⟨hM.ne'⟩
  induction n with
  | zero =>
    refine ⟨rfl, rfl, fun k => ?_, fun k hk => ?_⟩
    · cases k <;> simp [bellModState]
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [bellModState]
  | succ n ih =>
    obtain ⟨hp_len, hb_len, hp_get, hb_get⟩ := ih
    dsimp only [bellModState]
    refine ⟨by simp [pascalStepMod, hp_len], by simp [hb_len], fun k => ?_, fun k hk => ?_⟩
    · by_cases hlt : k < (bellModState M n).1.length + 1
      · unfold pascalStepMod
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hlt, ↓reduceDIte, Option.getD_some]
        cases k with
        | zero =>
          simp only [↓reduceIte, zero_add, hp_get 0, Nat.choose_zero_right, Nat.mod_mod]
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hp_get k, hp_get (k + 1), Nat.choose_succ_succ]
          rw [← Nat.add_mod]
      · have hgt : n + 1 < k := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [pascalStepMod]; omega),
          Option.getD_none, Nat.choose_eq_zero_of_lt hgt, Nat.zero_mod]
    · cases k with
      | zero =>
        simp only [List.getD_cons_zero, Nat.sub_zero]
        have hlt : dotMod M (bellModState M n).1 (bellModState M n).2 < M := by
          cases h1 : (bellModState M n).1 with
          | nil => rw [h1] at hp_len; simp at hp_len
          | cons a as =>
            cases h2 : (bellModState M n).2 with
            | nil => rw [h2] at hb_len; simp at hb_len
            | cons b bs =>
              simp only [dotMod]
              exact Nat.mod_lt _ hM
        have hz : ((dotMod M (bellModState M n).1 (bellModState M n).2 : ℕ) : ZMod M) =
            (Nat.bell (n + 1) : ZMod M) := by
          rw [dotMod_zmod M _ _ (by omega), hp_len, Nat.bell_succ, ← Nat.range_succ_eq_Iic,
            Nat.cast_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [hp_get i, hb_get i hle, zmod_val_eq_mod, zmod_val_eq_mod, Nat.cast_mul]
        rw [ZMod.natCast_eq_natCast_iff'] at hz
        rw [Nat.mod_eq_of_lt hlt] at hz
        exact hz
      | succ k =>
        simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact hb_get k (by omega)

private lemma bell_mod_eq_bellModState (M n : ℕ) (hM : 0 < M) :
    Nat.bell n % M = (bellModState M n).2.getD 0 0 := by
  have h := (bellModState_spec M hM n).2.2.2 0 (Nat.zero_le n)
  simpa using h.symm

private lemma bell_not_perfect_power_of_vp1_witness (n p : ℕ) (hp : isPrimeBounded p 16 = true)
    (h1 : (bellModState (p * p) n).2.getD 0 0 % p = 0)
    (h2 : (bellModState (p * p) n).2.getD 0 0 ≠ 0) :
    ¬ IsPerfectPower (a n) := by
  have hprime : p.Prime := prime_of_isPrimeBounded hp
  change ¬ IsPerfectPower (Nat.bell n)
  have hpp : 0 < p * p := Nat.mul_pos hprime.pos hprime.pos
  have heq := bell_mod_eq_bellModState (p * p) n hpp
  apply not_isPerfectPower_of_prime_val_one hprime
  · rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd (Nat.bell n) (dvd_mul_right p p), heq]
    exact h1
  · rw [sq, Nat.dvd_iff_mod_eq_zero, heq]
    exact h2

private def powMod (b e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 => (b * powMod b e m) % m

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    rw [powMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def isNotPowMod (v e q : ℕ) : Bool :=
  (List.range q).all fun r => powMod r e q != v % q

private lemma ne_pow_of_isNotPowMod {n e q : ℕ} (hq : 0 < q)
    (h : isNotPowMod (n % q) e q = true) : ∀ x : ℕ, n ≠ x ^ e := by
  intro x hEq
  unfold isNotPowMod at h
  rw [List.all_eq_true] at h
  have hmem : x % q ∈ List.range q := List.mem_range.mpr (Nat.mod_lt x hq)
  have hne := h (x % q) hmem
  rw [bne_iff_ne, powMod_eq, ← Nat.pow_mod, ← hEq, Nat.mod_mod] at hne
  exact hne rfl

private lemma not_isPerfectPower_of_exp_wits {n B : ℕ} (hn_lt : n < 2 ^ B)
    (hkill : ∀ e : ℕ, e < B → e.Prime → ∀ x : ℕ, n ≠ x ^ e) :
    ¬ IsPerfectPower n := by
  rintro ⟨k, m, hk, hm, hEq⟩
  have hm_lt : m < B := by
    by_contra hge
    have hBm : B ≤ m := Nat.le_of_not_lt hge
    have h1 : 2 ^ B ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hBm
    have h2 : 2 ^ m ≤ k ^ m := Nat.pow_le_pow_left (by omega) m
    omega
  obtain ⟨e, he_prime, he_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨t, rfl⟩ := he_dvd
  have he_le : e ≤ e * t := Nat.le_mul_of_pos_right e (by
    by_contra ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp at hm)
  have hne := hkill e (by omega) he_prime (k ^ t)
  apply hne
  rw [← hEq, mul_comm, pow_mul]

private lemma bell_7_eq : Nat.bell 7 = 877 := by
  rw [bell_eq_bellExactState 7]; decide

private lemma bell_13_eq : Nat.bell 13 = 27644437 := by
  rw [bell_eq_bellExactState 13]; decide

private lemma bell_0_not_pp : ¬ IsPerfectPower (a 0) := by
  rintro ⟨k, m, hk, hm, h⟩
  have : 4 ≤ k ^ m :=
    (show 4 ≤ 2 ^ 2 by norm_num).trans
      ((Nat.pow_le_pow_right (by omega) hm).trans (Nat.pow_le_pow_left (by omega) m))
  rw [a, Nat.bell_zero] at h
  omega

private lemma bell_1_not_pp : ¬ IsPerfectPower (a 1) := by
  rintro ⟨k, m, hk, hm, h⟩
  have : 4 ≤ k ^ m :=
    (show 4 ≤ 2 ^ 2 by norm_num).trans
      ((Nat.pow_le_pow_right (by omega) hm).trans (Nat.pow_le_pow_left (by omega) m))
  rw [a, Nat.bell_one] at h
  omega

private lemma bell_7_not_pp : ¬ IsPerfectPower (a 7) := by
  change ¬ IsPerfectPower (Nat.bell 7)
  rw [bell_7_eq]
  apply not_isPerfectPower_of_exp_wits (B := 10) (by norm_num)
  intro e he hpe
  interval_cases e
  all_goals first
    | (exfalso; revert hpe; decide)
    | exact ne_pow_of_isNotPowMod (q := 5) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 7) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 11) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 29) (by omega) (by decide +kernel)

private lemma bell_10_not_pp : ¬ IsPerfectPower (a 10) := by
  change ¬ IsPerfectPower (Nat.bell 10)
  have h125 : Nat.bell 10 % 125 = 100 := by
    rw [bell_mod_eq_bellModState 125 10 (by omega)]; decide
  have h16 : Nat.bell 10 % 16 = 7 := by
    rw [bell_mod_sixteen_eq 10]; decide
  apply not_isPerfectPower_of_prime_val_two_and_not_sq
    (prime_of_isPrimeBounded (p := 5) (s := 16) (by decide))
  · rw [show (5 : ℕ) ^ 2 = 25 by norm_num, Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_mod_of_dvd (Nat.bell 10) (by decide : 25 ∣ 125), h125]
  · rw [show (5 : ℕ) ^ 3 = 125 by norm_num, Nat.dvd_iff_mod_eq_zero, h125]; decide
  · exact not_sq_mod_16 (by omega)

private lemma bell_13_not_pp : ¬ IsPerfectPower (a 13) := by
  change ¬ IsPerfectPower (Nat.bell 13)
  rw [bell_13_eq]
  apply not_isPerfectPower_of_exp_wits (B := 25) (by norm_num)
  intro e he hpe
  interval_cases e
  all_goals first
    | (exfalso; revert hpe; decide)
    | exact ne_pow_of_isNotPowMod (q := 5) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 7) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 11) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 29) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 67) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 53) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 103) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 191) (by omega) (by decide +kernel)
    | exact ne_pow_of_isNotPowMod (q := 47) (by omega) (by decide +kernel)

/-- **Complete Small-Order Resolution (`0 ≤ n ≤ 25`):** Every Bell number `B_n` for `0 ≤ n ≤ 25`
(up to `B_25 = 4,638,590,332,229,999,353`) is certified NOT a perfect power inside the kernel. -/
theorem bell_not_perfect_power_of_le_twentyfive (n : ℕ) (hn : n ≤ 25) :
    ¬ IsPerfectPower (a n) := by
  interval_cases n
  · exact bell_0_not_pp
  · exact bell_1_not_pp
  · exact bell_not_perfect_power_of_mod_624 2 (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 3 5 (by decide) (by decide) (by decide)
  · exact bell_not_perfect_power_of_mod_624 4 (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 5 13 (by decide) (by decide) (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 6 7 (by decide) (by decide) (by decide)
  · exact bell_7_not_pp
  · exact bell_not_perfect_power_of_mod_624 8 (by decide)
  · exact bell_not_perfect_power_of_mod_624 9 (by decide)
  · exact bell_10_not_pp
  · exact bell_not_perfect_power_of_mod_624 11 (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 12 37 (by decide) (by decide) (by decide)
  · exact bell_13_not_pp
  · exact bell_not_perfect_power_of_mod_624 14 (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 15 5 (by decide) (by decide) (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 16 241 (by decide) (by decide +kernel) (by decide +kernel)
  · exact bell_not_perfect_power_of_mod_624 17 (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 18 7 (by decide) (by decide +kernel) (by decide +kernel)
  · exact bell_not_perfect_power_of_vp1_witness 19 271 (by decide) (by decide +kernel) (by decide +kernel)
  · exact bell_not_perfect_power_of_mod_624 20 (by decide)
  · exact bell_not_perfect_power_of_mod_624 21 (by decide)
  · exact bell_not_perfect_power_of_mod_624 22 (by decide)
  · exact bell_not_perfect_power_of_mod_624 23 (by decide)
  · exact bell_not_perfect_power_of_mod_624 24 (by decide)
  · exact bell_not_perfect_power_of_vp1_witness 25 13 (by decide) (by decide +kernel) (by decide +kernel)

end OeisA110.Track14
