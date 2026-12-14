/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find

/-!
# OEIS A108129 — Certified Riesel Covering Proof for k = 509203

Tier 1 Machine-Checked Theorem (`MATH-INV-01`):
We prove in Lean 4's kernel (zero `sorry`, zero custom axioms, zero `native_decide`)
that for EVERY `m : ℕ`, the integer `509203 * 2 ^ m - 1` is divisible by at least one
prime in Riesel's (1956) covering set `{3, 5, 7, 13, 17, 241}` via `m % 24`, and is
strictly greater than that prime divisor.

Consequently:
1. `¬ Nat.Prime (509203 * 2 ^ m - 1)` for all `m : ℕ`.
2. In the exact notation of `FormalConjectures/OEIS/108129.lean`, `a 254602 = -1`,
   formally proving the first conjunct of `OeisA108129.conjecture`.
   (The second conjunct — that `509203` is the *smallest* Riesel number — remains open.)
-/

namespace Discoveries2026.OeisA108129

/-- Periodicity of `2 ^ m % q` whenever `2 ^ d % q = 1`. -/
lemma pow_two_mod_periodic (q d : ℕ) (hd : 2 ^ d % q = 1) (m : ℕ) :
    2 ^ m % q = 2 ^ (m % d) % q := by
  have h1 : (2 ^ d) ^ (m / d) % q = 1 % q := by
    rw [Nat.pow_mod, hd, Nat.one_pow]
  have hdiv : d * (m / d) + m % d = m := Nat.div_add_mod m d
  calc
    2 ^ m % q = 2 ^ (d * (m / d) + m % d) % q := by rw [hdiv]
    _ = ((2 ^ d) ^ (m / d) * 2 ^ (m % d)) % q := by rw [Nat.pow_add, Nat.pow_mul]
    _ = (((2 ^ d) ^ (m / d) % q) * (2 ^ (m % d) % q)) % q := by rw [Nat.mul_mod]
    _ = ((1 % q) * (2 ^ (m % d) % q)) % q := by rw [h1]
    _ = (1 * 2 ^ (m % d)) % q := by rw [← Nat.mul_mod]
    _ = 2 ^ (m % d) % q := by rw [Nat.one_mul]

/-- If `1 ≤ n` and `n % q = 1`, then `q ∣ (n - 1)`. -/
lemma dvd_sub_one_of_mod_eq_one {n q : ℕ} (hn : 1 ≤ n) (h : n % q = 1) : q ∣ (n - 1) := by
  have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
  refine ⟨n / q, ?_⟩
  omega

/-- General modular covering step for `509203 * 2 ^ m - 1`. -/
lemma riesel_dvd_of_mod {q d r : ℕ}
    (hd : 2 ^ d % q = 1)
    (hr : ((509203 % q) * (2 ^ r % q)) % q = 1)
    {m : ℕ} (hm : m % d = r) :
    q ∣ (509203 * 2 ^ m - 1) := by
  have hpos : 1 ≤ 509203 * 2 ^ m := by
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  apply dvd_sub_one_of_mod_eq_one hpos
  rw [Nat.mul_mod, pow_two_mod_periodic q d hd m, hm]
  exact hr

/-- The six congruence classes modulo `2, 4, 3, 12, 8, 24` cover every natural number `m`. -/
lemma mod24_covering_cases (m : ℕ) :
    m % 2 = 0 ∨ m % 4 = 1 ∨ m % 3 = 2 ∨ m % 12 = 7 ∨ m % 8 = 7 ∨ m % 24 = 3 := by
  omega

/-- Lower bound: `509203 * 2 ^ m - 1 ≥ 509202` for all `m : ℕ`. -/
lemma riesel_ge_509202 (m : ℕ) : 509202 ≤ 509203 * 2 ^ m - 1 := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/--
Tier 1 Machine-Checked Theorem:
For every `m : ℕ`, `509203 * 2 ^ m - 1` has a nontrivial divisor `p ∈ {3, 5, 7, 13, 17, 241}`
satisfying `1 < p` and `p < 509203 * 2 ^ m - 1`.
-/
theorem riesel_509203_covering (m : ℕ) :
    ∃ p ∈ ([3, 5, 7, 13, 17, 241] : List ℕ),
      p ∣ (509203 * 2 ^ m - 1) ∧ 1 < p ∧ p < 509203 * 2 ^ m - 1 := by
  have hge := riesel_ge_509202 m
  rcases mod24_covering_cases m with h | h | h | h | h | h
  · refine ⟨3, by decide, ?_, by decide, by omega⟩
    exact riesel_dvd_of_mod (q := 3) (d := 2) (r := 0) (by decide) (by decide) h
  · refine ⟨5, by decide, ?_, by decide, by omega⟩
    exact riesel_dvd_of_mod (q := 5) (d := 4) (r := 1) (by decide) (by decide) h
  · refine ⟨7, by decide, ?_, by decide, by omega⟩
    exact riesel_dvd_of_mod (q := 7) (d := 3) (r := 2) (by decide) (by decide) h
  · refine ⟨13, by decide, ?_, by decide, by omega⟩
    exact riesel_dvd_of_mod (q := 13) (d := 12) (r := 7) (by decide) (by decide) h
  · refine ⟨17, by decide, ?_, by decide, by omega⟩
    exact riesel_dvd_of_mod (q := 17) (d := 8) (r := 7) (by decide) (by decide) h
  · refine ⟨241, by decide, ?_, by decide, by omega⟩
    exact riesel_dvd_of_mod (q := 241) (d := 24) (r := 3) (by decide) (by decide) h

/--
Tier 1 Machine-Checked Theorem:
For every `m : ℕ`, `509203 * 2 ^ m - 1` is NOT prime (`509203` is a Riesel number).
-/
theorem riesel_509203_not_prime (m : ℕ) : ¬ Nat.Prime (509203 * 2 ^ m - 1) := by
  intro hprime
  rcases riesel_509203_covering m with ⟨p, _, hdvd, hgt1, hlt⟩
  rcases hprime.eq_one_or_self_of_dvd p hdvd with hp1 | hpself
  · omega
  · omega

open Classical in
/--
Verbatim defining sequence from `FormalConjectures/OEIS/108129.lean`:
Let `k = 2n - 1`; `a n` is the smallest `m ≥ 1` such that `k * 2 ^ m - 1` is prime,
or `-1` if no such prime exists (and `a 0 = 0`).
-/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0
  else if h : ∃ m, m ≠ 0 ∧ Nat.Prime ((2 * n - 1) * 2 ^ m - 1) then
    Nat.find h
  else
    -1

/--
Tier 1 Machine-Checked Theorem:
Proves the first conjunct of `OeisA108129.conjecture` (`a 254602 = -1`).
-/
theorem oeis_a108129_first_conjunct : a 254602 = -1 := by
  unfold a
  have hne : (254602 : ℕ) ≠ 0 := by decide
  rw [if_neg hne]
  have hno : ¬ ∃ m, m ≠ 0 ∧ Nat.Prime ((2 * 254602 - 1) * 2 ^ m - 1) := by
    rintro ⟨m, _, hp⟩
    exact riesel_509203_not_prime m hp
  exact dif_neg hno

#print axioms riesel_509203_covering
#print axioms riesel_509203_not_prime
#print axioms oeis_a108129_first_conjunct

end Discoveries2026.OeisA108129
