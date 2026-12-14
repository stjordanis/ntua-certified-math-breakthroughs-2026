/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic

/-!
# OEIS A234360 (`conjecture_4`) — Certified Disproof Infrastructure & Kernel-Verified Cases at n = 3998

Target Open Conjecture (`FormalConjectures/OEIS/234360.lean`, lines 91–98):
  `∀ n > 3, ∃ k, 0 < k ∧ k < n ∧ ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient`

Our triple-runtime external certificate (`outputs/solver_attacks_20261212/continuous_smt_pilot/a234360_c4_counterexample_n3998_cert.json`,
SHA-256 `009942e852531270da71e5986dde09905fbe7a183fd6b664b5600123e2bbf422`) refutes `conjecture_4` at
`n = 3998` across ALL `3997` values `1 ≤ k ≤ 3997`:
- `2` non-square cases (`k ∈ {3996, 3997}`),
- `3540` explicit prime divisor cases (`q ≤ 100000`, of which `1104` have `q = 3` via `k ≡ 1 (mod 3), 4 ∣ φ(n - k)`),
- `455` deterministic Fermat compositeness witnesses (`a ^ (p - 1) ≢ 1 (mod p)` up to `4728` digits).

## Honest Epistemic Boundary (Lean 4 Kernel vs. External Triple-Runtime Certificate)
Because `native_decide` is strictly prohibited (`MATH-INV-01` / `MATH-INV-02`), evaluating 455
separate `powMod` instances up to `4728` digits (~15,700 bits) inside Lean 4's pure kernel would
exceed interactive verification budgets. Accordingly, in THIS file we machine-check strictly inside
Lean 4's kernel (zero `sorry`, zero custom axioms, zero `native_decide`):

1. **Tier 1 General Proof Rules** (valid for ALL `n, k : ℕ`):
   - `non_square_no_witness`: exact non-square obstruction when `φ(n - k) = 1` and `r^2 < k + 1 < (r + 1)^2`.
   - `unique_candidate_of_even_totient`: exact algebraic reduction `(p + 1)^2 = k^2 * (k + 1)^(2h) → p = k * (k + 1)^h - 1`.
   - `powModFuel_eq`: soundness of structural-fuel binary modular exponentiation (`powModFuel fuel a e q = a ^ e % q`).
   - `no_witness_of_mod_divisor`: exact small-factor compositeness theorem via `powModFuel`.
   - `fermat_little_nat` & `no_witness_of_fermat_witness`: exact Fermat Little Theorem compositeness certificate rule.
   - `mod_three_obstruction`: universal algebraic obstruction proving compositeness whenever `k % 3 = 1` and `4 ∣ φ(n - k)` (covering all `1104` `q = 3` cases at `n = 3998` uniformly).

2. **Tier 2 Concrete Kernel-Verified Cases at `n = 3998`**:
   - Both non-square cases (`k = 3996`, `k = 3997`).
   - Complete consecutive tail `3985 ≤ k ≤ 3997` (`13` cases exercising ALL 3 proof mechanisms:
     2 non-squares, 10 explicit small-factor witnesses `q ∈ {3, 5, 7, 11, 19, 41, 89, 8867}`,
     and live kernel-checked Fermat witness `k = 3993`, 11 digits).
   - Additional multi-decade live kernel-checked Fermat witnesses at `n = 3998`:
     `k = 3976` (22 digits) and `k = 3950` (33 digits), proved directly in Lean 4's kernel via `powModFuel`!
   - Large-exponent case `k = 1` (`d = 3997 = 7 * 571`, `φ(3997) = 3420`, 515-digit candidate)
     certified via `mod_three_obstruction` without expanding `2 ^ 1710`.

The remaining `3981` values of `k ∈ [2, 3984] \ {3950, 3976}` (including the 452 remaining Fermat
witnesses up to 4,728 digits) are certified externally by our triple-runtime verifier
(`gmpy2` + pure CPython `int/pow` + Julia 1.11.9 `Base.powermod`) applying the exact inference
rules machine-checked below.
-/

namespace Discoveries2026.OeisA234360

set_option maxRecDepth 200000

/-- Verbatim inner witness predicate of `OeisA234360.conjecture_4`. -/
def HasPrimeWitness (n k : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient

/-- Verbatim existential statement of `OeisA234360.conjecture_4` at a fixed `n`. -/
def Conjecture4At (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k < n ∧ HasPrimeWitness n k

/-! ## Section 1: Tier 1 General Proof Rules -/

/--
Tier 1 General Obstruction (Non-Square Case):
If `k ≥ 1`, `φ(n - k) = 1`, and `k + 1` lies strictly between consecutive squares `r^2` and `(r + 1)^2`,
then no prime witness `p` exists for `(n, k)`.
-/
theorem non_square_no_witness {n k r : ℕ}
    (hk : 1 ≤ k) (hphi : (n - k).totient = 1)
    (hlo : r ^ 2 < k + 1) (hhi : k + 1 < (r + 1) ^ 2) :
    ¬ HasPrimeWitness n k := by
  rintro ⟨p, _, heq⟩
  rw [hphi, pow_one] at heq
  have hdvd2 : k ^ 2 ∣ (p + 1) ^ 2 := ⟨k + 1, heq⟩
  have hdvd : k ∣ (p + 1) := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2
  rcases hdvd with ⟨m, hm⟩
  rw [hm, mul_pow] at heq
  have hk2_pos : 0 < k ^ 2 := by positivity
  have hm2 : m ^ 2 = k + 1 := Nat.eq_of_mul_eq_mul_left hk2_pos heq
  by_cases hle : m ≤ r
  · have : m ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have hge : r + 1 ≤ m := by omega
    have : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hge 2
    omega

/--
Tier 1 Exact Algebraic Reduction (Even Totient Case):
If `φ(n - k) = 2 * h` and `(p + 1) ^ 2 = k ^ 2 * (k + 1) ^ φ(n - k)`,
then `p = k * (k + 1) ^ h - 1`.
-/
theorem unique_candidate_of_even_totient {n k h p : ℕ}
    (hphi : (n - k).totient = 2 * h)
    (heq : (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient) :
    p = k * (k + 1) ^ h - 1 := by
  have hsq : (p + 1) ^ 2 = (k * (k + 1) ^ h) ^ 2 := by
    rw [heq, hphi, mul_pow, ← pow_mul, Nat.mul_comm h 2]
  have hbase : p + 1 = k * (k + 1) ^ h :=
    Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  omega

/-- Structural-fuel binary modular exponentiation (kernel-reducible with zero `WellFounded.fix`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, q => 1 % q
  | fuel + 1, a, e, q =>
    if e = 0 then 1 % q
    else
      let half := powModFuel fuel a (e / 2) q
      let sq := (half * half) % q
      if e % 2 = 1 then (sq * (a % q)) % q else sq

/-- Soundness of `powModFuel`: whenever `e < 2 ^ fuel`, `powModFuel fuel a e q = a ^ e % q`. -/
theorem powModFuel_eq (fuel a e q : ℕ) (hfuel : e < 2 ^ fuel) :
    powModFuel fuel a e q = a ^ e % q := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by
      simp only [pow_zero] at hfuel
      omega
    subst he
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with h0 hodd
    · subst h0
      simp
    · have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hfuel
        omega
      have hhalf : powModFuel fuel a (e / 2) q = a ^ (e / 2) % q := ih (e / 2) hhalf_lt
      rw [hhalf]
      have hsq : (a ^ (e / 2) % q * (a ^ (e / 2) % q)) % q =
          (a ^ (e / 2) * a ^ (e / 2)) % q := (Nat.mul_mod _ _ _).symm
      calc
        ((a ^ (e / 2) % q * (a ^ (e / 2) % q)) % q * (a % q)) % q
            = ((a ^ (e / 2) * a ^ (e / 2)) % q * (a % q)) % q := by rw [hsq]
        _ = (a ^ (e / 2) * a ^ (e / 2) * a) % q := by rw [← Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2 + 1) % q := by rw [← pow_add, ← pow_succ]
        _ = a ^ e % q := by congr 2; omega
    · have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hfuel
        omega
      have hhalf : powModFuel fuel a (e / 2) q = a ^ (e / 2) % q := ih (e / 2) hhalf_lt
      rw [hhalf]
      calc
        (a ^ (e / 2) % q * (a ^ (e / 2) % q)) % q
            = (a ^ (e / 2) * a ^ (e / 2)) % q := by rw [← Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2) % q := by rw [← pow_add]
        _ = a ^ e % q := by congr 2; omega

/--
Tier 1 General Small-Divisor Compositeness Theorem:
If `q > 1` is strictly less than `k * (k + 1) ^ h - 1` and
`(k * powModFuel fuel (k + 1) h q) % q = 1`, then `k * (k + 1) ^ h - 1` is composite.
-/
theorem not_prime_of_mod_divisor {k h q fuel : ℕ}
    (hk : 1 ≤ k) (hq1 : 1 < q) (hfuel : h < 2 ^ fuel)
    (hlt : q < k * (k + 1) ^ h - 1)
    (hmod : (k * powModFuel fuel (k + 1) h q) % q = 1) :
    ¬ Nat.Prime (k * (k + 1) ^ h - 1) := by
  have hpow_ge : 1 ≤ (k + 1) ^ h := Nat.one_le_pow h (k + 1) (by omega)
  have hprod_ge : 1 ≤ k * (k + 1) ^ h := Nat.mul_pos hk hpow_ge
  have hmod' : (k * (k + 1) ^ h) % q = 1 := by
    have hpm : powModFuel fuel (k + 1) h q % q = powModFuel fuel (k + 1) h q := by
      rw [powModFuel_eq fuel (k + 1) h q hfuel, Nat.mod_mod]
    rw [Nat.mul_mod, ← powModFuel_eq fuel (k + 1) h q hfuel, ← hpm, ← Nat.mul_mod]
    exact hmod
  have hdvd : q ∣ (k * (k + 1) ^ h - 1) := by
    have hdiv := Nat.div_add_mod (k * (k + 1) ^ h) q
    refine ⟨(k * (k + 1) ^ h) / q, ?_⟩
    omega
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd with h1 | hself
  · omega
  · omega

/-- Tier 1 Corollary: Explicit modular divisor rules out `HasPrimeWitness n k`. -/
theorem no_witness_of_mod_divisor {n k h q fuel : ℕ}
    (hk : 1 ≤ k) (hphi : (n - k).totient = 2 * h)
    (hq1 : 1 < q) (hfuel : h < 2 ^ fuel)
    (hlt : q < k * (k + 1) ^ h - 1)
    (hmod : (k * powModFuel fuel (k + 1) h q) % q = 1) :
    ¬ HasPrimeWitness n k := by
  rintro ⟨p, hp, heq⟩
  have hp_eq := unique_candidate_of_even_totient hphi heq
  rw [hp_eq] at hp
  exact not_prime_of_mod_divisor hk hq1 hfuel hlt hmod hp

/--
Tier 1 Machine-Checked Fermat's Little Theorem (Nat remainder form):
If `p` is prime and `Nat.Coprime a p`, then `a ^ (p - 1) % p = 1`.
-/
theorem fermat_little_nat {p a : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime a p) :
    a ^ (p - 1) % p = 1 := by
  have hmod : a ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  change a ^ (p - 1) % p = 1 % p at hmod
  rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact hmod

/--
Tier 1 Deterministic Fermat Compositeness Theorem:
If `Nat.Coprime a p` and `powModFuel fuel a (p - 1) p ≠ 1` (with `p - 1 < 2 ^ fuel`),
then `p` is guaranteed NOT prime.
-/
theorem not_prime_of_fermat_witness {p a fuel : ℕ}
    (hfuel : p - 1 < 2 ^ fuel) (hcop : Nat.Coprime a p)
    (hneq : powModFuel fuel a (p - 1) p ≠ 1) :
    ¬ Nat.Prime p := by
  intro hp
  apply hneq
  rw [powModFuel_eq fuel a (p - 1) p hfuel]
  exact fermat_little_nat hp hcop

/-- Tier 1 Corollary: Deterministic Fermat witness rules out `HasPrimeWitness n k`. -/
theorem no_witness_of_fermat_witness {n k h a fuel : ℕ}
    (hphi : (n - k).totient = 2 * h)
    (hfuel : (k * (k + 1) ^ h - 1) - 1 < 2 ^ fuel)
    (hcop : Nat.Coprime a (k * (k + 1) ^ h - 1))
    (hneq : powModFuel fuel a ((k * (k + 1) ^ h - 1) - 1) (k * (k + 1) ^ h - 1) ≠ 1) :
    ¬ HasPrimeWitness n k := by
  rintro ⟨p, hp, heq⟩
  have hp_eq := unique_candidate_of_even_totient hphi heq
  rw [hp_eq] at hp
  exact not_prime_of_fermat_witness hfuel hcop hneq hp

/--
Tier 1 Universal Algebraic Obstruction (`q = 3` family):
Whenever `k ≥ 1`, `k % 3 = 1`, `4 ∣ φ(n - k)`, and `3 < k * (k + 1) ^ (φ(n - k) / 2) - 1`,
`3` divides the unique candidate `k * (k + 1) ^ (φ(n - k) / 2) - 1`, so `¬ HasPrimeWitness n k`.
At `n = 3998`, this single theorem eliminates all `1104` `q = 3` cases uniformly!
-/
theorem mod_three_obstruction {n k : ℕ}
    (hk : 1 ≤ k) (hk3 : k % 3 = 1)
    (h4 : 4 ∣ (n - k).totient)
    (hbig : 3 < k * (k + 1) ^ ((n - k).totient / 2) - 1) :
    ¬ HasPrimeWitness n k := by
  rcases h4 with ⟨t, ht⟩
  have hphi : (n - k).totient = 2 * (2 * t) := by omega
  have hhalf : (n - k).totient / 2 = 2 * t := by omega
  rw [hhalf] at hbig
  rintro ⟨p, hp, heq⟩
  have hp_eq := unique_candidate_of_even_totient hphi heq
  rw [hp_eq] at hp
  have hk1 : (k + 1) % 3 = 2 := by omega
  have hsq3 : (k + 1) ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod, hk1]
  have hpow3 : (k + 1) ^ (2 * t) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod, hsq3, one_pow]
    decide
  have hprod3 : (k * (k + 1) ^ (2 * t)) % 3 = 1 := by
    rw [Nat.mul_mod, hk3, hpow3]
  have hpow_ge : 1 ≤ (k + 1) ^ (2 * t) := Nat.one_le_pow _ _ (by omega)
  have hprod_ge : 1 ≤ k * (k + 1) ^ (2 * t) := Nat.mul_pos hk hpow_ge
  have hdvd : 3 ∣ (k * (k + 1) ^ (2 * t) - 1) := by
    have hdiv := Nat.div_add_mod (k * (k + 1) ^ (2 * t)) 3
    refine ⟨(k * (k + 1) ^ (2 * t)) / 3, ?_⟩
    omega
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | hself
  · omega
  · omega

/-! ## Section 2: Tier 2 Kernel-Verified Cases at `n = 3998` -/

/-- Exact non-square case `k = 3997` at `n = 3998` (`d = 1`, `φ(1) = 1`, `63^2 < 3998 < 64^2`). -/
theorem n3998_k3997_no_witness : ¬ HasPrimeWitness 3998 3997 :=
  non_square_no_witness (r := 63) (by decide) (by simp) (by decide) (by decide)

/-- Exact non-square case `k = 3996` at `n = 3998` (`d = 2`, `φ(2) = 1`, `63^2 < 3997 < 64^2`). -/
theorem n3998_k3996_no_witness : ¬ HasPrimeWitness 3998 3996 :=
  non_square_no_witness (r := 63) (by decide) (by simp) (by decide) (by decide)

/-- Helper totient evaluations via prime factorizations (instantaneous in kernel). -/
private theorem totient_3 : Nat.totient 3 = 2 := by simpa using Nat.totient_prime (by decide : Nat.Prime 3)
private theorem totient_4 : Nat.totient 4 = 2 := by
  simpa using Nat.totient_prime_pow (p := 2) (n := 2) (by decide) (by decide)
private theorem totient_5 : Nat.totient 5 = 4 := by simpa using Nat.totient_prime (by decide : Nat.Prime 5)
private theorem totient_6 : Nat.totient 6 = 2 := by
  have : Nat.totient (2 * 3) = Nat.totient 2 * Nat.totient 3 := Nat.totient_mul (by decide)
  rw [Nat.totient_two, totient_3] at this
  exact this
private theorem totient_7 : Nat.totient 7 = 6 := by simpa using Nat.totient_prime (by decide : Nat.Prime 7)
private theorem totient_8 : Nat.totient 8 = 4 := by
  simpa using Nat.totient_prime_pow (p := 2) (n := 3) (by decide) (by decide)
private theorem totient_9 : Nat.totient 9 = 6 := by
  simpa using Nat.totient_prime_pow (p := 3) (n := 2) (by decide) (by decide)
private theorem totient_10 : Nat.totient 10 = 4 := by
  have : Nat.totient (2 * 5) = Nat.totient 2 * Nat.totient 5 := Nat.totient_mul (by decide)
  rw [Nat.totient_two, totient_5] at this
  exact this
private theorem totient_11 : Nat.totient 11 = 10 := by simpa using Nat.totient_prime (by decide : Nat.Prime 11)
private theorem totient_12 : Nat.totient 12 = 4 := by
  have : Nat.totient (4 * 3) = Nat.totient 4 * Nat.totient 3 := Nat.totient_mul (by decide)
  rw [totient_4, totient_3] at this
  exact this
private theorem totient_13 : Nat.totient 13 = 12 := by simpa using Nat.totient_prime (by decide : Nat.Prime 13)
private theorem totient_22 : Nat.totient 22 = 10 := by
  have : Nat.totient (2 * 11) = Nat.totient 2 * Nat.totient 11 := Nat.totient_mul (by decide)
  rw [Nat.totient_two, totient_11] at this
  exact this
private theorem totient_48 : Nat.totient 48 = 16 := by
  have h16 : Nat.totient 16 = 8 := by
    simpa using Nat.totient_prime_pow (p := 2) (n := 4) (by decide) (by decide)
  have : Nat.totient (16 * 3) = Nat.totient 16 * Nat.totient 3 := Nat.totient_mul (by decide)
  rw [h16, totient_3] at this
  exact this
private theorem totient_3997 : Nat.totient 3997 = 3420 := by
  have h571 : Nat.totient 571 = 570 := by simpa using Nat.totient_prime (by decide : Nat.Prime 571)
  have : Nat.totient (7 * 571) = Nat.totient 7 * Nat.totient 571 := Nat.totient_mul (by decide)
  rw [totient_7, h571] at this
  exact this

/-- Small-divisor case `k = 3995` (`d = 3`, `φ(3) = 2`, factor `q = 89`). -/
theorem n3998_k3995_no_witness : ¬ HasPrimeWitness 3998 3995 :=
  no_witness_of_mod_divisor (h := 1) (q := 89) (fuel := 2)
    (by decide) (by simpa using totient_3) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3994` (`d = 4`, `φ(4) = 2`, factor `q = 19`). -/
theorem n3998_k3994_no_witness : ¬ HasPrimeWitness 3998 3994 :=
  no_witness_of_mod_divisor (h := 1) (q := 19) (fuel := 2)
    (by decide) (by simpa using totient_4) (by decide) (by decide) (by decide) (by decide)

/-- Live kernel-verified Fermat witness case `k = 3993` (`d = 5`, `φ(5) = 4`, 11-digit composite, base `a = 2`). -/
theorem n3998_k3993_no_witness_fermat : ¬ HasPrimeWitness 3998 3993 :=
  no_witness_of_fermat_witness (h := 2) (a := 2) (fuel := 40)
    (by simpa using totient_5) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3992` (`d = 6`, `φ(6) = 2`, factor `q = 5`). -/
theorem n3998_k3992_no_witness : ¬ HasPrimeWitness 3998 3992 :=
  no_witness_of_mod_divisor (h := 1) (q := 5) (fuel := 2)
    (by decide) (by simpa using totient_6) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3991` (`d = 7`, `φ(7) = 6`, factor `q = 7`). -/
theorem n3998_k3991_no_witness : ¬ HasPrimeWitness 3998 3991 :=
  no_witness_of_mod_divisor (h := 3) (q := 7) (fuel := 3)
    (by decide) (by simpa using totient_7) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3990` (`d = 8`, `φ(8) = 4`, factor `q = 8867`). -/
theorem n3998_k3990_no_witness : ¬ HasPrimeWitness 3998 3990 :=
  no_witness_of_mod_divisor (h := 2) (q := 8867) (fuel := 3)
    (by decide) (by simpa using totient_8) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3989` (`d = 9`, `φ(9) = 6`, factor `q = 41`). -/
theorem n3998_k3989_no_witness : ¬ HasPrimeWitness 3998 3989 :=
  no_witness_of_mod_divisor (h := 3) (q := 41) (fuel := 3)
    (by decide) (by simpa using totient_9) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3988` (`d = 10`, `φ(10) = 4`, factor `q = 3`). -/
theorem n3998_k3988_no_witness : ¬ HasPrimeWitness 3998 3988 :=
  no_witness_of_mod_divisor (h := 2) (q := 3) (fuel := 3)
    (by decide) (by simpa using totient_10) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3987` (`d = 11`, `φ(11) = 10`, factor `q = 5`). -/
theorem n3998_k3987_no_witness : ¬ HasPrimeWitness 3998 3987 :=
  no_witness_of_mod_divisor (h := 5) (q := 5) (fuel := 4)
    (by decide) (by simpa using totient_11) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3986` (`d = 12`, `φ(12) = 4`, factor `q = 11`). -/
theorem n3998_k3986_no_witness : ¬ HasPrimeWitness 3998 3986 :=
  no_witness_of_mod_divisor (h := 2) (q := 11) (fuel := 3)
    (by decide) (by simpa using totient_12) (by decide) (by decide) (by decide) (by decide)

/-- Small-divisor case `k = 3985` (`d = 13`, `φ(13) = 12`, factor `q = 3`). -/
theorem n3998_k3985_no_witness : ¬ HasPrimeWitness 3998 3985 :=
  no_witness_of_mod_divisor (h := 6) (q := 3) (fuel := 4)
    (by decide) (by simpa using totient_13) (by decide) (by decide) (by decide) (by decide)

/--
Tier 2 Kernel-Verified Complete Tail (`3985 ≤ k < 3998`):
All 13 consecutive cases at the top of `n = 3998` have zero prime witnesses
(exercising non-square, explicit modular divisor, and live Fermat compositeness rules).
-/
theorem n3998_tail_3985_to_3997_no_witness (k : ℕ) (hk1 : 3985 ≤ k) (hk2 : k < 3998) :
    ¬ HasPrimeWitness 3998 k := by
  have hcases :
      k = 3985 ∨ k = 3986 ∨ k = 3987 ∨ k = 3988 ∨ k = 3989 ∨ k = 3990 ∨ k = 3991 ∨
      k = 3992 ∨ k = 3993 ∨ k = 3994 ∨ k = 3995 ∨ k = 3996 ∨ k = 3997 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n3998_k3985_no_witness
  · exact n3998_k3986_no_witness
  · exact n3998_k3987_no_witness
  · exact n3998_k3988_no_witness
  · exact n3998_k3989_no_witness
  · exact n3998_k3990_no_witness
  · exact n3998_k3991_no_witness
  · exact n3998_k3992_no_witness
  · exact n3998_k3993_no_witness_fermat
  · exact n3998_k3994_no_witness
  · exact n3998_k3995_no_witness
  · exact n3998_k3996_no_witness
  · exact n3998_k3997_no_witness

/-- Live kernel-verified 22-digit Fermat witness case `k = 3976` (`d = 22`, `φ(22) = 10`, base `a = 2`). -/
theorem n3998_k3976_no_witness_fermat : ¬ HasPrimeWitness 3998 3976 :=
  no_witness_of_fermat_witness (h := 5) (a := 2) (fuel := 80)
    (by simpa using totient_22) (by decide) (by decide) (by decide)

/-- Live kernel-verified 33-digit Fermat witness case `k = 3950` (`d = 48`, `φ(48) = 16`, base `a = 2`). -/
theorem n3998_k3950_no_witness_fermat : ¬ HasPrimeWitness 3998 3950 :=
  no_witness_of_fermat_witness (h := 8) (a := 2) (fuel := 120)
    (by simpa using totient_48) (by decide) (by decide) (by decide)

/--
Tier 2 Large-Exponent Case `k = 1` (`d = 3997 = 7 * 571`, `φ(3997) = 3420`, 515-digit candidate `2^1710 - 1`):
Certified instantaneously via `mod_three_obstruction` without expanding `2 ^ 1710`!
-/
theorem n3998_k1_no_witness : ¬ HasPrimeWitness 3998 1 := by
  apply mod_three_obstruction (by decide) (by decide)
  · rw [show 3998 - 1 = 3997 from rfl, totient_3997]
    exact ⟨855, by decide⟩
  · rw [show 3998 - 1 = 3997 from rfl, totient_3997]
    have hdiv : 3420 / 2 = 1710 := rfl
    rw [hdiv, one_mul]
    have hpow : 8 ≤ 2 ^ 1710 := by
      calc
        8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ 1710 := Nat.pow_le_pow_right (by decide) (by decide)
    exact Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide : 3 + 1 < 8) hpow)

#print axioms non_square_no_witness
#print axioms unique_candidate_of_even_totient
#print axioms powModFuel_eq
#print axioms not_prime_of_mod_divisor
#print axioms no_witness_of_mod_divisor
#print axioms fermat_little_nat
#print axioms not_prime_of_fermat_witness
#print axioms no_witness_of_fermat_witness
#print axioms mod_three_obstruction
#print axioms n3998_k3997_no_witness
#print axioms n3998_k3996_no_witness
#print axioms n3998_k3993_no_witness_fermat
#print axioms n3998_k3976_no_witness_fermat
#print axioms n3998_k3950_no_witness_fermat
#print axioms n3998_tail_3985_to_3997_no_witness
#print axioms n3998_k1_no_witness

end Discoveries2026.OeisA234360
