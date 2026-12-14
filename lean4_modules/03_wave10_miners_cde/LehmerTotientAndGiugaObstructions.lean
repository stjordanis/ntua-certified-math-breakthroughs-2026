/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lehmer's Totient Problem (`ω(n) ≥ 7`, and `ω(n) ≥ 80` when `3 ∣ n`) and Agoh–Giuga Weak & Strong Characterizations

Machine-checked proofs of classical structural obstructions on **Lehmer's Totient Problem**
(`FormalConjectures/Wikipedia/LehmerTotient.lean`, `WIKI-310`) and **Giuga's Prime Conjecture /
Agoh–Giuga Conjecture** (`FormalConjectures/Wikipedia/AgohGiuga.lean`, `PROB-23`, `WIKI-425`).

## Epistemic Classification (MATH-INV-01)
- **Tier 2: Certified Classical Structural Obstructions & Exact Equivalences** (including Lehmer's
  1932 Theorem `ω(n) ≥ 7`, a sharp `6`-th-power telescoping bound `3 ∣ n → ω(n) ≥ 80`, and
  Giuga's 1950 weak & strong characterizations discharging `sorry`s in `AgohGiuga.lean`).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## Main Results
### Part A: Lehmer's Totient Problem (`φ(n) ∣ n - 1`, composite `n`)
1. `lehmer_odd`, `lehmer_squarefree`, `lehmer_no_prime_dvd_pred`, `lehmer_korselt_carmichael`:
   Every composite Lehmer number is odd, squarefree, satisfies `p ∤ q - 1` for all prime divisors
   `p, q ∣ n`, and satisfies Korselt's Carmichael criterion `∀ p ∣ n, p - 1 ∣ n - 1`.
2. `lehmer_quotient_ge_two` & `lehmer_three_dvd_quotient_ge_four`:
   `k = (n - 1) / φ(n) ≥ 2`, and whenever `3 ∣ n`, `k ≡ 1 (mod 3)` hence `k ≥ 4`.
3. `lehmer_three_dvd_omega_ge_eighty`: If `3 ∣ n`, then `80 ≤ n.primeFactors.card` (via an exact
   degree-6 telescoping polynomial inequality over primes `q ≡ 5 (mod 6)`).
4. `lehmer_omega_ge_seven` (**Lehmer 1932 Theorem**): Every composite Lehmer number has at least
   `7` distinct prime factors (`7 ≤ n.primeFactors.card`).

### Part B: Agoh–Giuga Weak & Strong Giuga Characterizations
5. `isWeakGiuga_iff_prime_dvd` & `isWeakGiuga_squarefree`:
   A composite `n` is Weak Giuga iff `∀ p ∈ n.primeFactors, p ∣ (n / p - 1)` (hence squarefree).
6. `isWeakGiuga_iff_sum_primeFactors`:
   A composite `n` is Weak Giuga iff `∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n ∈ ℕ`.
7. `isStrongGiuga_iff_korselt_and_weak` (**Giuga 1950 Theorem**):
   A composite `n` is Strong Giuga iff it satisfies BOTH Korselt's Carmichael criterion
   (`Squarefree n ∧ ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1`) AND `IsWeakGiuga n`.
8. `isWeakGiuga_30`: Kernel-verified smallest Weak Giuga witness `n = 30`.
-/

set_option linter.style.longLine false

namespace Wave10.LehmerTotientAndGiugaObstructions

open Finset Nat

/-! ## Part A: Lehmer's Totient Problem -/

/-- A composite counterexample to Lehmer's totient problem: `n > 1`, composite, `φ(n) ∣ n - 1`. -/
def IsLehmerComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1

/-- Every composite Lehmer number is odd. -/
theorem lehmer_odd {n : ℕ} (hn : IsLehmerComposite n) : Odd n := by
  by_contra hnot
  have heven : Even n := Nat.not_odd_iff_even.mp hnot
  have hn_gt2 : 2 < n := by
    by_contra hle2
    have hn2 : n = 2 := by have := hn.1; omega
    exact hn.2.1 (hn2 ▸ Nat.prime_two)
  have hphi_even : Even (Nat.totient n) := Nat.totient_even hn_gt2
  have h2_dvd_phi : 2 ∣ Nat.totient n := even_iff_two_dvd.mp hphi_even
  have h2_dvd_pred : 2 ∣ n - 1 := dvd_trans h2_dvd_phi hn.2.2
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp heven
  have h1 : 1 ≤ n := by have := hn.1; omega
  have h2_dvd_1 : 2 ∣ 1 := by
    obtain ⟨a, ha⟩ := h2_dvd_n
    obtain ⟨b, hb⟩ := h2_dvd_pred
    omega
  omega

/-- Helper: a positive integer `n` not divisible by any `p * p` (`p` prime) is squarefree. -/
private lemma squarefree_of_not_prime_sq_dvd {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → ¬ p * p ∣ n) : Squarefree n := by
  intro d hd
  by_contra hnu
  have hd1 : d ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  have hp : d.minFac.Prime := Nat.minFac_prime hd1
  have hpd : d.minFac ∣ d := Nat.minFac_dvd d
  exact h d.minFac hp (dvd_trans (Nat.mul_dvd_mul hpd hpd) hd)

/-- Helper: every squarefree positive integer equals the product of its prime factors. -/
private lemma prod_primeFactors_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    n = ∏ p ∈ n.primeFactors, p := by
  have h := Nat.prod_primeFactors_pow_factorization hn0
  have hfac1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p :=
      hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)
      exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using h2)))
    omega
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := h
    _ = ∏ p ∈ n.primeFactors, p := Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp, pow_one]

/-- Every composite Lehmer number is squarefree. -/
theorem lehmer_squarefree {n : ℕ} (hn : IsLehmerComposite n) : Squarefree n := by
  refine squarefree_of_not_prime_sq_dvd fun p hp hsq => ?_
  have hne0 : n ≠ 0 := by have := hn.1; omega
  have hfac2 : 2 ≤ n.factorization p := by
    have : p ^ 2 ∣ n := by simpa [sq] using hsq
    exact (hp.pow_dvd_iff_le_factorization hne0).mp this
  have hpa_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hphi_dvd : Nat.totient (p ^ n.factorization p) ∣ Nat.totient n :=
    Nat.totient_dvd_of_dvd hpa_dvd
  rw [Nat.totient_prime_pow hp (by omega : 0 < n.factorization p)] at hphi_dvd
  have hp_dvd_pow : p ∣ p ^ (n.factorization p - 1) := dvd_pow_self p (by omega)
  have hp_dvd_phi : p ∣ Nat.totient n :=
    dvd_trans (dvd_mul_of_dvd_left hp_dvd_pow (p - 1)) hphi_dvd
  have hp_dvd_pred : p ∣ n - 1 := dvd_trans hp_dvd_phi hn.2.2
  have hp_dvd_n : p ∣ n := dvd_trans (dvd_mul_left p p) hsq
  have hp_dvd_1 : p ∣ 1 := by
    have hsub : n - (n - 1) = 1 := by have := hn.1; omega
    rw [← hsub]
    exact Nat.dvd_sub hp_dvd_n hp_dvd_pred
  exact hp.not_dvd_one hp_dvd_1

/-- No two prime divisors `p, q` of a composite Lehmer number satisfy `p ∣ q - 1`. -/
theorem lehmer_no_prime_dvd_pred {n p q : ℕ} (hn : IsLehmerComposite n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
    ¬ (p ∣ q - 1) := by
  intro hdvd
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hq_dvd_n : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq_phi : q - 1 ∣ Nat.totient n := by
    rw [← Nat.totient_prime hq_pr]
    exact Nat.totient_dvd_of_dvd hq_dvd_n
  have hp_dvd_pred : p ∣ n - 1 := dvd_trans (dvd_trans hdvd hq_phi) hn.2.2
  have hp_dvd_1 : p ∣ 1 := by
    have hsub : n - (n - 1) = 1 := by have := hn.1; omega
    rw [← hsub]
    exact Nat.dvd_sub hp_dvd_n hp_dvd_pred
  exact hp_pr.not_dvd_one hp_dvd_1

/-- Every composite Lehmer number satisfies Korselt's Carmichael criterion. -/
theorem lehmer_korselt_carmichael {n : ℕ} (hn : IsLehmerComposite n) :
    Squarefree n ∧ ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 := by
  refine ⟨lehmer_squarefree hn, fun p hp => ?_⟩
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hphi : p - 1 ∣ Nat.totient n := by
    rw [← Nat.totient_prime hp_pr]
    exact Nat.totient_dvd_of_dvd hp_dvd
  exact dvd_trans hphi hn.2.2

/-- Exact formula for `φ(n)` on a squarefree positive integer `n`:
`φ(n) = ∏ p ∈ n.primeFactors, (p - 1)`. -/
lemma totient_eq_prod_primeFactors_sub_one {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hfac1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p :=
      hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)
      exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using h2)))
    omega
  rw [Nat.totient_eq_prod_factorization hn0]
  change ∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1) * (p - 1) = _
  rw [Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [hfac1 p hp]
  simp

/-- Exact ratio `n / φ(n) = ∏_{p | n} p / (p - 1)` for squarefree `n > 0`. -/
lemma self_div_totient_eq_prod_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    (n : ℝ) / (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hn_prod : n = ∏ p ∈ n.primeFactors, p := prod_primeFactors_of_squarefree hn0 hsq
  have hphi_prod := totient_eq_prod_primeFactors_sub_one hn0 hsq
  have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    conv_lhs => rw [hn_prod]
    rw [Nat.cast_prod]
  have h2 : (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    conv_lhs => rw [hphi_prod]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [h1, h2, Finset.prod_div_distrib]

/-- For every composite Lehmer number `n`, the quotient `k = (n - 1) / φ(n)` satisfies `k ≥ 2`
and `k * φ(n) = n - 1`. -/
theorem lehmer_quotient_ge_two {n : ℕ} (hn : IsLehmerComposite n) :
    2 ≤ (n - 1) / Nat.totient n ∧ ((n - 1) / Nat.totient n) * Nat.totient n = n - 1 := by
  have hmul : ((n - 1) / Nat.totient n) * Nat.totient n = n - 1 :=
    Nat.div_mul_cancel hn.2.2
  have hphi_pos : 0 < Nat.totient n := Nat.totient_pos.mpr (by have := hn.1; omega)
  have hne_pred : Nat.totient n ≠ n - 1 := by
    intro heq
    have hpr : n.Prime := (Nat.totient_eq_iff_prime (by have := hn.1; omega)).mp heq
    exact hn.2.1 hpr
  have hle_pred : Nat.totient n ≤ n - 1 := by
    have hlt_n : Nat.totient n < n := Nat.totient_lt n hn.1
    omega
  have hlt_pred : Nat.totient n < n - 1 := lt_of_le_of_ne hle_pred hne_pred
  set k : ℕ := (n - 1) / Nat.totient n
  have hk2 : 2 ≤ k := by
    rcases hk_val : k with _ | _ | k'
    · rw [hk_val, zero_mul] at hmul; have := hn.1; omega
    · rw [hk_val] at hmul; simp at hmul; omega
    · exact Nat.le_add_left 2 k'
  exact ⟨hk2, hmul⟩

/-- **Mod-3 Congruence Obstruction**:
If `n` is a composite Lehmer number with `3 ∣ n`, then `k = (n - 1) / φ(n)` satisfies
`k % 3 = 1` and hence `4 ≤ k`! -/
theorem lehmer_three_dvd_quotient_ge_four {n : ℕ} (hn : IsLehmerComposite n) (h3 : 3 ∣ n) :
    ((n - 1) / Nat.totient n) % 3 = 1 ∧ 4 ≤ (n - 1) / Nat.totient n := by
  have hne0 : n ≠ 0 := by have := hn.1; omega
  have hsq : Squarefree n := lehmer_squarefree hn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hne0⟩
  have hphi_prod := totient_eq_prod_primeFactors_sub_one hne0 hsq
  have hsplit : Nat.totient n = 2 * ∏ q ∈ n.primeFactors.erase 3, (q - 1) := by
    rw [hphi_prod, ← Finset.mul_prod_erase n.primeFactors (fun p => p - 1) h3_mem]
  have hprod_mod3 : (∏ q ∈ n.primeFactors.erase 3, (q - 1)) % 3 = 1 := by
    have hmod_each : ∀ q ∈ n.primeFactors.erase 3, (q - 1) % 3 = 1 := by
      intro q hq
      have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
      have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hnot3 : ¬ (3 ∣ q - 1) := lehmer_no_prime_dvd_pred hn h3_mem hq_mem
      have hnot3q : ¬ (3 ∣ q) := fun hdvd =>
        hq_ne3 ((hq_pr.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by norm_num)).symm
      omega
    clear hsplit hphi_prod
    generalize n.primeFactors.erase 3 = T at hmod_each ⊢
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.mul_mod,
        hmod_each a (Finset.mem_insert_self a s),
        ih (fun q hq => hmod_each q (Finset.mem_insert_of_mem hq))]
  have hphi_mod3 : Nat.totient n % 3 = 2 := by
    rw [hsplit, Nat.mul_mod, hprod_mod3]
  obtain ⟨hk2, hmul⟩ := lehmer_quotient_ge_two hn
  have hpred_mod3 : (n - 1) % 3 = 2 := by
    obtain ⟨m, rfl⟩ := h3
    have hm : 1 ≤ m := by have := hn.1; omega
    omega
  have hk_mod3 : ((n - 1) / Nat.totient n) % 3 = 1 := by
    have h1 : (((n - 1) / Nat.totient n) * Nat.totient n) % 3 = 2 := by rw [hmul]; exact hpred_mod3
    rw [Nat.mul_mod, hphi_mod3] at h1
    omega
  exact ⟨hk_mod3, by omega⟩

/-- Antitonicity of `x ↦ x / (x - 1)` on `(1, ∞)`. -/
private lemma div_sub_one_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  have ha0 : 0 < a - 1 := by linarith
  have hb0 : 0 < b - 1 := by linarith
  rw [div_le_div_iff₀ hb0 ha0]
  nlinarith

/-- Degree-6 telescoping bound for primes `q ≡ 5 (mod 6)`:
`(∏ j ∈ range m, (6*(j+1) + 5) / (6*(j+1) + 4)) ^ 6 ≤ (6*m + 5) / 5`. -/
lemma mod6_prod_pow_six_le (m : ℕ) :
    (∏ j ∈ Finset.range m, ((6 * (j + 1) + 5 : ℝ) / (6 * (j + 1) + 4 : ℝ))) ^ 6 ≤
      (6 * m + 5 : ℝ) / 5 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hstep : (((6 * (m + 1) + 5 : ℝ) / (6 * (m + 1) + 4 : ℝ))) ^ 6 ≤
        (6 * (m + 1) + 5 : ℝ) / (6 * m + 5 : ℝ) := by
      have hden1 : (0 : ℝ) < 6 * (m + 1) + 4 := by positivity
      have hden2 : (0 : ℝ) < 6 * m + 5 := by positivity
      rw [div_pow, div_le_div_iff₀ (pow_pos hden1 6) hden2]
      set t : ℝ := 6 * (m + 1 : ℝ)
      have ht_nn : 0 ≤ t := by positivity
      have hdiff : (t + 4) ^ 6 - (t + 5) ^ 5 * (t - 1) =
          15 * t ^ 4 + 280 * t ^ 3 + 1965 * t ^ 2 + 6144 * t + 7221 := by ring
      have hpos : 0 ≤ (t + 4) ^ 6 - (t + 5) ^ 5 * (t - 1) := by rw [hdiff]; positivity
      have hmul : (t + 5) ^ 6 * (t - 1) ≤ (t + 5) * (t + 4) ^ 6 := by
        have h1 : (t + 5) * (t + 4) ^ 6 - (t + 5) ^ 6 * (t - 1) =
            (t + 5) * ((t + 4) ^ 6 - (t + 5) ^ 5 * (t - 1)) := by ring
        have h2 : 0 ≤ (t + 5) * ((t + 4) ^ 6 - (t + 5) ^ 5 * (t - 1)) :=
          mul_nonneg (by positivity) hpos
        linarith
      have heq1 : (6 * (m + 1 : ℝ) + 5) = t + 5 := by ring
      have heq2 : (6 * (m + 1 : ℝ) + 4) = t + 4 := by ring
      have heq3 : (6 * (m : ℝ) + 5) = t - 1 := by ring
      rw [heq1, heq2, heq3]
      exact hmul
    have hpos_m : (0 : ℝ) < 6 * m + 5 := by positivity
    calc (∏ j ∈ Finset.range m, ((6 * (j + 1) + 5 : ℝ) / (6 * (j + 1) + 4 : ℝ))) ^ 6 *
          ((6 * (m + 1) + 5 : ℝ) / (6 * (m + 1) + 4 : ℝ)) ^ 6
        ≤ ((6 * m + 5 : ℝ) / 5) * ((6 * (m + 1) + 5 : ℝ) / (6 * m + 5 : ℝ)) :=
          mul_le_mul ih hstep (pow_nonneg (by positivity) 6) (by positivity)
      _ = (6 * ((m + 1 : ℕ) : ℝ) + 5) / 5 := by
          field_simp [hpos_m.ne']
          push_cast; ring

/-- **Sharp `3 ∣ n` Lehmer Prime-Factor Lower Bound (`ω(n) ≥ 80`)**:
Any composite Lehmer number divisible by `3` must have at least `80` distinct prime factors! -/
theorem lehmer_three_dvd_omega_ge_eighty {n : ℕ} (hn : IsLehmerComposite n) (h3 : 3 ∣ n) :
    80 ≤ n.primeFactors.card := by
  have hne0 : n ≠ 0 := by have := hn.1; omega
  have hsq : Squarefree n := lehmer_squarefree hn
  have hodd : Odd n := lehmer_odd hn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hne0⟩
  have h4 := (lehmer_three_dvd_quotient_ge_four hn h3).2
  have hmul := (lehmer_quotient_ge_two hn).2
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by have := hn.1; omega)
  have hratio_gt4 : (4 : ℝ) < (n : ℝ) / (Nat.totient n : ℝ) := by
    rw [lt_div_iff₀ hphi_pos]
    have h4mul : 4 * Nat.totient n < n := by
      have : 4 * Nat.totient n ≤ ((n - 1) / Nat.totient n) * Nat.totient n :=
        Nat.mul_le_mul_right _ h4
      have := hn.1; omega
    exact_mod_cast h4mul
  set S := n.primeFactors.erase 3
  have hS_mod6 : ∀ q ∈ S, q % 6 = 5 := by
    intro q hq
    have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_ne2 : q ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ n := h2 ▸ Nat.dvd_of_mem_primeFactors hq_mem
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
    have hnot3 : ¬ (3 ∣ q - 1) := lehmer_no_prime_dvd_pred hn h3_mem hq_mem
    have hnot3q : ¬ (3 ∣ q) := fun hdvd =>
      hq_ne3 ((hq_pr.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by norm_num)).symm
    rw [Nat.dvd_iff_mod_eq_zero] at hnot3 hnot3q
    have hq_odd : Odd q := hq_pr.odd_of_ne_two hq_ne2
    obtain ⟨t, ht⟩ := hq_odd
    have hq1 : 1 ≤ q := hq_pr.one_lt.le
    have hmod3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod3 with h | h | h <;> omega
  have hprod_split : (n : ℝ) / (Nat.totient n : ℝ) =
      (3 / 2 : ℝ) * ∏ q ∈ S, (q : ℝ) / ((q : ℝ) - 1) := by
    rw [self_div_totient_eq_prod_of_squarefree hne0 hsq,
      ← Finset.mul_prod_erase n.primeFactors (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) h3_mem]
    change ((3 : ℝ) / ((3 : ℝ) - 1)) * ∏ q ∈ S, (q : ℝ) / ((q : ℝ) - 1) = _
    norm_num
  -- If S is empty, n / φ(n) = 3/2 < 4, impossible!
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.prod_empty, mul_one] at hprod_split
    linarith
  set r := S.card
  have hr_pos : 0 < r := Finset.card_pos.mpr hS_ne
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let e : Fin (m + 1) ↪o ℕ := S.orderEmbOfFin hm
  have he_mod6 : ∀ i : Fin (m + 1), e i % 6 = 5 := fun i =>
    hS_mod6 (e i) (Finset.orderEmbOfFin_mem S hm i)
  have he_ge : ∀ i : Fin (m + 1), 6 * i.val + 5 ≤ e i := by
    intro ⟨i, hi⟩
    dsimp only
    induction i with
    | zero => have := he_mod6 ⟨0, hi⟩; omega
    | succ j ih =>
      have hj : j < m + 1 := by omega
      have hprev := ih hj
      have hlt : e ⟨j, hj⟩ < e ⟨j + 1, hi⟩ := e.strictMono (by show j < j + 1; omega)
      have hm1 := he_mod6 ⟨j, hj⟩
      have hm2 := he_mod6 ⟨j + 1, hi⟩
      omega
  have hmap : Finset.univ.map e.toEmbedding = S := by
    ext q
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hm i
    · intro hq
      have : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S hm]; exact hq
      exact Set.mem_range.mp this
  have hprod_S : ∏ q ∈ S, (q : ℝ) / ((q : ℝ) - 1) ≤
      (5 / 4 : ℝ) * ∏ j ∈ Finset.range m, ((6 * (j + 1) + 5 : ℝ) / (6 * (j + 1) + 4 : ℝ)) := by
    rw [← hmap, Finset.prod_map]
    change ∏ i : Fin (m + 1), ((e i : ℝ) / ((e i : ℝ) - 1)) ≤ _
    rw [Fin.prod_univ_succ]
    have hfirst : (e 0 : ℝ) / ((e 0 : ℝ) - 1) ≤ 5 / 4 := by
      have h5 : (5 : ℝ) ≤ (e 0 : ℝ) := by exact_mod_cast he_ge 0
      calc (e 0 : ℝ) / ((e 0 : ℝ) - 1) ≤ (5 : ℝ) / ((5 : ℝ) - 1) := div_sub_one_antitone (by norm_num) h5
        _ = 5 / 4 := by norm_num
    have hrest : ∏ j : Fin m, ((e j.succ : ℝ) / ((e j.succ : ℝ) - 1)) ≤
        ∏ j ∈ Finset.range m, ((6 * (j + 1) + 5 : ℝ) / (6 * (j + 1) + 4 : ℝ)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => (6 * (j + 1) + 5 : ℝ) / (6 * (j + 1) + 4 : ℝ))]
      refine Finset.prod_le_prod ?_ ?_
      · intro j _
        have h5 : (5 : ℝ) ≤ (e j.succ : ℝ) := by
          have := he_ge j.succ; exact_mod_cast (by omega : 5 ≤ e j.succ)
        exact div_nonneg (by linarith) (by linarith)
      · intro j _
        have hge : (6 * ((j.val : ℝ) + 1) + 5 : ℝ) ≤ (e j.succ : ℝ) := by
          have := he_ge j.succ
          simp only [Fin.val_succ] at this
          exact_mod_cast this
        have hgt1 : (1 : ℝ) < 6 * ((j.val : ℝ) + 1) + 5 := by
          have h0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          linarith
        have hstep := div_sub_one_antitone hgt1 hge
        have hden : (6 * ((j.val : ℝ) + 1) + 5 : ℝ) - 1 = 6 * ((j.val : ℝ) + 1) + 4 := by ring
        rwa [hden] at hstep
    have hrest_nn : 0 ≤ ∏ j : Fin m, ((e j.succ : ℝ) / ((e j.succ : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun j _ => ?_
      have h5 : (5 : ℝ) ≤ (e j.succ : ℝ) := by
        have := he_ge j.succ; exact_mod_cast (by omega : 5 ≤ e j.succ)
      exact div_nonneg (by linarith) (by linarith)
    exact mul_le_mul hfirst hrest hrest_nn (by norm_num)
  have hlt_prod : (4 : ℝ) < (15 / 8 : ℝ) *
      ∏ j ∈ Finset.range m, ((6 * (j + 1) + 5 : ℝ) / (6 * (j + 1) + 4 : ℝ)) := by
    rw [hprod_split] at hratio_gt4
    linarith [mul_le_mul_of_nonneg_left hprod_S (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hpow6 : (4 : ℝ) ^ 6 < (15 / 8 : ℝ) ^ 6 * ((6 * m + 5 : ℝ) / 5) := by
    have h1 := pow_lt_pow_left₀ hlt_prod (by norm_num) (by norm_num : 6 ≠ 0)
    rw [mul_pow] at h1
    exact h1.trans_le (mul_le_mul_of_nonneg_left (mod6_prod_pow_six_le m) (by positivity))
  have hm_ge78 : 78 ≤ m := by
    by_contra hm_lt
    have hm_le77 : (m : ℝ) ≤ 77 := by exact_mod_cast (by omega : m ≤ 77)
    have hbad : (15 / 8 : ℝ) ^ 6 * ((6 * (m : ℝ) + 5) / 5) ≤ (4 : ℝ) ^ 6 := by
      have : (6 * (m : ℝ) + 5) / 5 ≤ (6 * 77 + 5) / 5 := by linarith
      have hnum : (15 / 8 : ℝ) ^ 6 * ((6 * 77 + 5) / 5) ≤ (4 : ℝ) ^ 6 := by norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 8) 6]
    linarith
  have hcard_eq : n.primeFactors.card = r + 1 := by
    have h1 := Finset.card_erase_add_one h3_mem
    change r + 1 = n.primeFactors.card at h1
    omega
  omega

/-- **Lehmer's 1932 Theorem (`ω(n) ≥ 7`)**:
Every composite Lehmer number (`φ(n) ∣ n - 1`) has at least `7` distinct prime factors! -/
theorem lehmer_omega_ge_seven {n : ℕ} (hn : IsLehmerComposite n) :
    7 ≤ n.primeFactors.card := by
  by_cases h3 : 3 ∣ n
  · exact le_trans (by omega) (lehmer_three_dvd_omega_ge_eighty hn h3)
  · -- Case 3 ∤ n: every prime divisor is ≥ 5; if ω(n) ≤ 6 then n / φ(n) ≤ (5/4)(7/6)(11/10)(13/12)(17/16)(19/18) < 2!
    by_contra hlt7
    have hne0 : n ≠ 0 := by have := hn.1; omega
    have hsq : Squarefree n := lehmer_squarefree hn
    have hodd : Odd n := lehmer_odd hn
    have h2 := (lehmer_quotient_ge_two hn).1
    have hmul := (lehmer_quotient_ge_two hn).2
    have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by have := hn.1; omega)
    have hratio_gt2 : (2 : ℝ) < (n : ℝ) / (Nat.totient n : ℝ) := by
      rw [lt_div_iff₀ hphi_pos]
      have h2mul : 2 * Nat.totient n < n := by
        have : 2 * Nat.totient n ≤ ((n - 1) / Nat.totient n) * Nat.totient n :=
          Nat.mul_le_mul_right _ h2
        have := hn.1; omega
      exact_mod_cast h2mul
    set S := n.primeFactors
    set k := S.card
    have hk_le6 : k ≤ 6 := by omega
    let e : Fin k ↪o ℕ := S.orderEmbOfFin rfl
    have he_pr : ∀ i : Fin k, (e i).Prime := fun i =>
      Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem S rfl i)
    have he_ge5 : ∀ i : Fin k, 5 ≤ e i := by
      intro i
      have hmem := Finset.orderEmbOfFin_mem S rfl i
      have hdvd : e i ∣ n := Nat.dvd_of_mem_primeFactors hmem
      have hne2 : e i ≠ 2 := by
        intro h2eq
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2eq ▸ hdvd))
      have hne3 : e i ≠ 3 := fun h3eq => h3 (h3eq ▸ hdvd)
      have h2le := (he_pr i).two_le
      have hne4 : e i ≠ 4 := fun h4eq => by
        have := he_pr i; rw [h4eq] at this; exact absurd this (by decide)
      omega
    -- Explicit lower bounds on the first 6 primes ≥ 5: [5, 7, 11, 13, 17, 19]
    let pBound : ℕ → ℕ
      | 0 => 5
      | 1 => 7
      | 2 => 11
      | 3 => 13
      | 4 => 17
      | _ => 19
    have he_ge_pBound : ∀ i : Fin k, pBound i.val ≤ e i := by
      intro ⟨i, hi⟩
      have h5 := he_ge5 ⟨i, hi⟩
      match i with
      | 0 => exact h5
      | 1 =>
        have h0 := he_ge5 ⟨0, by omega⟩
        have hlt := e.strictMono (by show (⟨0, by omega⟩ : Fin k) < ⟨1, hi⟩; simp)
        have hpr := he_pr ⟨1, hi⟩
        have hne6 : e ⟨1, hi⟩ ≠ 6 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
        change 7 ≤ e ⟨1, hi⟩; omega
      | 2 =>
        have h0 := he_ge5 ⟨0, by omega⟩
        have hlt01 := e.strictMono (by show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩; simp)
        have hlt12 := e.strictMono (by show (⟨1, by omega⟩ : Fin k) < ⟨2, hi⟩; simp)
        have hpr1 := he_pr ⟨1, by omega⟩
        have hpr2 := he_pr ⟨2, hi⟩
        have hne6 : e ⟨1, by omega⟩ ≠ 6 := fun h => by rw [h] at hpr1; exact absurd hpr1 (by decide)
        have hne8 : e ⟨2, hi⟩ ≠ 8 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne9 : e ⟨2, hi⟩ ≠ 9 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne10 : e ⟨2, hi⟩ ≠ 10 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        change 11 ≤ e ⟨2, hi⟩; omega
      | 3 =>
        have h0 := he_ge5 ⟨0, by omega⟩
        have hlt01 := e.strictMono (by show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩; simp)
        have hlt12 := e.strictMono (by show (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩; simp)
        have hlt23 := e.strictMono (by show (⟨2, by omega⟩ : Fin k) < ⟨3, hi⟩; simp)
        have hpr1 := he_pr ⟨1, by omega⟩
        have hpr2 := he_pr ⟨2, by omega⟩
        have hpr3 := he_pr ⟨3, hi⟩
        have hne6 : e ⟨1, by omega⟩ ≠ 6 := fun h => by rw [h] at hpr1; exact absurd hpr1 (by decide)
        have hne8 : e ⟨2, by omega⟩ ≠ 8 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne9 : e ⟨2, by omega⟩ ≠ 9 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne10 : e ⟨2, by omega⟩ ≠ 10 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne12 : e ⟨3, hi⟩ ≠ 12 := fun h => by rw [h] at hpr3; exact absurd hpr3 (by decide)
        change 13 ≤ e ⟨3, hi⟩; omega
      | 4 =>
        have h0 := he_ge5 ⟨0, by omega⟩
        have hlt01 := e.strictMono (by show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩; simp)
        have hlt12 := e.strictMono (by show (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩; simp)
        have hlt23 := e.strictMono (by show (⟨2, by omega⟩ : Fin k) < ⟨3, by omega⟩; simp)
        have hlt34 := e.strictMono (by show (⟨3, by omega⟩ : Fin k) < ⟨4, hi⟩; simp)
        have hpr1 := he_pr ⟨1, by omega⟩
        have hpr2 := he_pr ⟨2, by omega⟩
        have hpr3 := he_pr ⟨3, by omega⟩
        have hpr4 := he_pr ⟨4, hi⟩
        have hne6 : e ⟨1, by omega⟩ ≠ 6 := fun h => by rw [h] at hpr1; exact absurd hpr1 (by decide)
        have hne8 : e ⟨2, by omega⟩ ≠ 8 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne9 : e ⟨2, by omega⟩ ≠ 9 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne10 : e ⟨2, by omega⟩ ≠ 10 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne12 : e ⟨3, by omega⟩ ≠ 12 := fun h => by rw [h] at hpr3; exact absurd hpr3 (by decide)
        have hne14 : e ⟨4, hi⟩ ≠ 14 := fun h => by rw [h] at hpr4; exact absurd hpr4 (by decide)
        have hne15 : e ⟨4, hi⟩ ≠ 15 := fun h => by rw [h] at hpr4; exact absurd hpr4 (by decide)
        have hne16 : e ⟨4, hi⟩ ≠ 16 := fun h => by rw [h] at hpr4; exact absurd hpr4 (by decide)
        change 17 ≤ e ⟨4, hi⟩; omega
      | 5 =>
        have h0 := he_ge5 ⟨0, by omega⟩
        have hlt01 := e.strictMono (by show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩; simp)
        have hlt12 := e.strictMono (by show (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩; simp)
        have hlt23 := e.strictMono (by show (⟨2, by omega⟩ : Fin k) < ⟨3, by omega⟩; simp)
        have hlt34 := e.strictMono (by show (⟨3, by omega⟩ : Fin k) < ⟨4, by omega⟩; simp)
        have hlt45 := e.strictMono (by show (⟨4, by omega⟩ : Fin k) < ⟨5, hi⟩; simp)
        have hpr1 := he_pr ⟨1, by omega⟩
        have hpr2 := he_pr ⟨2, by omega⟩
        have hpr3 := he_pr ⟨3, by omega⟩
        have hpr4 := he_pr ⟨4, by omega⟩
        have hpr5 := he_pr ⟨5, hi⟩
        have hne6 : e ⟨1, by omega⟩ ≠ 6 := fun h => by rw [h] at hpr1; exact absurd hpr1 (by decide)
        have hne8 : e ⟨2, by omega⟩ ≠ 8 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne9 : e ⟨2, by omega⟩ ≠ 9 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne10 : e ⟨2, by omega⟩ ≠ 10 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
        have hne12 : e ⟨3, by omega⟩ ≠ 12 := fun h => by rw [h] at hpr3; exact absurd hpr3 (by decide)
        have hne14 : e ⟨4, by omega⟩ ≠ 14 := fun h => by rw [h] at hpr4; exact absurd hpr4 (by decide)
        have hne15 : e ⟨4, by omega⟩ ≠ 15 := fun h => by rw [h] at hpr4; exact absurd hpr4 (by decide)
        have hne16 : e ⟨4, by omega⟩ ≠ 16 := fun h => by rw [h] at hpr4; exact absurd hpr4 (by decide)
        have hne18 : e ⟨5, hi⟩ ≠ 18 := fun h => by rw [h] at hpr5; exact absurd hpr5 (by decide)
        change 19 ≤ e ⟨5, hi⟩; omega
      | n' + 6 => omega
    have hmap : Finset.univ.map e.toEmbedding = S := by
      ext q
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
      · intro hq
        have : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S rfl]; exact hq
        exact Set.mem_range.mp this
    have hprod_le : (n : ℝ) / (Nat.totient n : ℝ) ≤
        ∏ j ∈ Finset.range 6, ((pBound j : ℝ) / ((pBound j : ℝ) - 1)) := by
      rw [self_div_totient_eq_prod_of_squarefree hne0 hsq]
      change (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) ≤ _
      rw [← hmap, Finset.prod_map]
      change ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) ≤ _
      have h1 : ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) ≤
          ∏ j ∈ Finset.range k, ((pBound j : ℝ) / ((pBound j : ℝ) - 1)) := by
        rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => (pBound j : ℝ) / ((pBound j : ℝ) - 1))]
        refine Finset.prod_le_prod ?_ ?_
        · intro i _
          have h5 : (5 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast he_ge5 i
          exact div_nonneg (by linarith) (by linarith)
        · intro i _
          have hp5 : (5 : ℝ) ≤ (pBound i.val : ℝ) := by
            have : 5 ≤ pBound i.val := by
              match i.val with
              | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [pBound]
            exact_mod_cast this
          exact div_sub_one_antitone (by linarith) (by exact_mod_cast he_ge_pBound i)
      have hsub : Finset.range k ⊆ Finset.range 6 := Finset.range_mono hk_le6
      have h2 : ∏ j ∈ Finset.range k, ((pBound j : ℝ) / ((pBound j : ℝ) - 1)) ≤
          ∏ j ∈ Finset.range 6, ((pBound j : ℝ) / ((pBound j : ℝ) - 1)) := by
        have hsplit := Finset.prod_sdiff hsub (f := fun j : ℕ => (pBound j : ℝ) / ((pBound j : ℝ) - 1))
        rw [← hsplit]
        have hge1 : 1 ≤ ∏ j ∈ Finset.range 6 \ Finset.range k,
            ((pBound j : ℝ) / ((pBound j : ℝ) - 1)) := by
          refine Finset.one_le_prod fun j _ => ?_
          have hp5 : (5 : ℝ) ≤ (pBound j : ℝ) := by
            have : 5 ≤ pBound j := by
              match j with
              | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [pBound]
            exact_mod_cast this
          exact (le_div_iff₀ (by linarith)).mpr (by linarith)
        have hnn : 0 ≤ ∏ j ∈ Finset.range k, ((pBound j : ℝ) / ((pBound j : ℝ) - 1)) := by
          refine Finset.prod_nonneg fun j _ => ?_
          have hp5 : (5 : ℝ) ≤ (pBound j : ℝ) := by
            have : 5 ≤ pBound j := by
              match j with
              | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [pBound]
            exact_mod_cast this
          exact div_nonneg (by linarith) (by linarith)
        exact le_mul_of_one_le_left hnn hge1
      exact h1.trans h2
    have h6_lt2 : ∏ j ∈ Finset.range 6, ((pBound j : ℝ) / ((pBound j : ℝ) - 1)) < 2 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, pBound]
      norm_num
    linarith

/-! ## Part B: Agoh–Giuga Weak & Strong Characterizations -/

/-- Weak Giuga number (matching `FormalConjectures.Wikipedia.AgohGiuga.IsWeakGiuga`). -/
def IsWeakGiuga (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ Nat.totient n

/-- Strong Giuga number (matching `FormalConjectures.Wikipedia.AgohGiuga.IsStrongGiuga`). -/
def IsStrongGiuga (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1)

/-- For any prime `p ∣ n` and exponent `e ≥ 1`, summing `i^e` over `i ∈ range n` in `ZMod p`
splits into `n / p` copies of `∑ a : ZMod p, a^e`. -/
lemma sum_Ioo_pow_mod_prime {n p e : ℕ} [hp : Fact p.Prime] (hdvd : p ∣ n) (he : 1 ≤ e) :
    ((∑ i ∈ Finset.Ioo 0 n, i ^ e : ℕ) : ZMod p) =
      ((n / p : ℕ) : ZMod p) * ∑ a : ZMod p, a ^ e := by
  have hp_pos : 0 < p := hp.out.pos
  have hIoo_eq_range : ∑ i ∈ Finset.Ioo 0 n, ((i : ZMod p) ^ e) =
      ∑ i ∈ Finset.range n, ((i : ZMod p) ^ e) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsplit : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [hIoo_eq_range]
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : n / p = q := by rw [hq, Nat.mul_div_cancel_left q hp_pos]
  rw [hdiv, hq]
  clear hq hdiv hIoo_eq_range
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hblock : ∑ x ∈ Finset.range p, (((p * q + x : ℕ) : ZMod p) ^ e) =
        ∑ a : ZMod p, a ^ e := by
      have hcast : ∀ x ∈ Finset.range p, (((p * q + x : ℕ) : ZMod p) ^ e) = (x : ZMod p) ^ e := by
        intro x _
        push_cast
        simp
      rw [Finset.sum_congr rfl hcast]
      rw [← Fin.sum_univ_eq_sum_range (fun x : ℕ => (x : ZMod p) ^ e)]
      refine Finset.sum_bij (fun (x : Fin p) _ => (x.val : ZMod p)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        apply Fin.ext
        have h1 : (x₁.val : ZMod p).val = (x₂.val : ZMod p).val := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt x₁.isLt, ZMod.val_natCast_of_lt x₂.isLt] at h1
      · intro a _
        exact ⟨⟨a.val, ZMod.val_lt a⟩, Finset.mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hblock, Nat.cast_succ]
    ring

/-- Sum of `e`-th powers over `ZMod p` for `e ≥ 1`: equals `-1` if `(p - 1) ∣ e`, else `0`. -/
lemma sum_zmod_pow_eq {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) :
    ∑ a : ZMod p, a ^ e = if p - 1 ∣ e then (-1 : ZMod p) else 0 := by
  have hpr : p.Prime := hp.out
  -- Split off a = 0 (which contributes 0^e = 0 since e ≥ 1)
  have h0 : ∑ a : ZMod p, a ^ e = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e := by
    rw [← Finset.add_sum_erase Finset.univ (fun a : ZMod p => a ^ e) (Finset.mem_univ 0),
      zero_pow (by omega), zero_add]
    refine Finset.sum_bij (fun (a : ZMod p) ha =>
        Units.mk0 a (Finset.mem_erase.mp ha).1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      exact congrArg Units.val h
    · intro u _
      exact ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
    · intro _ _; rfl
  rw [h0]
  by_cases hdvd : p - 1 ∣ e
  · rw [if_pos hdvd]
    have hall1 : ∀ u : (ZMod p)ˣ, (u : ZMod p) ^ e = 1 := by
      intro u
      obtain ⟨k, rfl⟩ := hdvd
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one u.ne_zero, one_pow]
    rw [Finset.sum_congr rfl (fun u _ => hall1 u), Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime hpr, nsmul_eq_mul, mul_one,
      Nat.cast_sub hpr.one_lt.le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  · rw [if_neg hdvd]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hpr]
    have hge_ne1 : (g : ZMod p) ^ e ≠ 1 := by
      intro h1
      have hg1 : g ^ e = 1 := Units.ext (by simpa using h1)
      exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one hg1)
    set S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e
    have hmul : (g : ZMod p) ^ e * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => g * u) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h; exact mul_left_cancel h
      · intro v _; exact ⟨g⁻¹ * v, Finset.mem_univ _, by simp⟩
      · intro u _; rw [Units.val_mul, mul_pow]
    have hzero : ((g : ZMod p) ^ e - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hge_ne1)

/-- **Weak Giuga Prime-Divisibility Characterization** (resolves `AgohGiuga.lean` `sorry #1`):
For composite `n > 1`, `IsWeakGiuga n ↔ ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)`. -/
theorem isWeakGiuga_iff_prime_dvd {n : ℕ} (hn1 : 1 < n) (hcomp : ¬ n.Prime) :
    IsWeakGiuga n ↔ ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) := by
  have hne0 : n ≠ 0 := by omega
  have hphi_pos : 1 ≤ Nat.totient n := Nat.totient_pos.mpr (by omega)
  -- Helper: for any p ∈ n.primeFactors, p ∣ 1 + ∑ i^{φ(n)} ↔ p ∣ (n / p - 1)
  have hmod_p : ∀ p ∈ n.primeFactors,
      p ∣ (1 + ∑ i ∈ Finset.Ioo 0 n, i ^ Nat.totient n) ↔ p ∣ (n / p - 1) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have _ : Fact p.Prime := ⟨hpr⟩
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hphi_dvd : p - 1 ∣ Nat.totient n := by
      rw [← Nat.totient_prime hpr]; exact Nat.totient_dvd_of_dvd hdvd
    have h1_le_div : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpr.pos
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_add, Nat.cast_one, sum_Ioo_pow_mod_prime hdvd hphi_pos,
      sum_zmod_pow_eq hphi_pos, if_pos hphi_dvd, Nat.cast_sub h1_le_div, Nat.cast_one]
    constructor <;> intro h
    · linear_combination -h
    · linear_combination -h
  constructor
  · intro hW p hp
    exact (hmod_p p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hW.2.2)
  · intro hall
    refine ⟨hn1, hcomp, ?_⟩
    -- First deduce Squarefree n from ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)
    have hsq : Squarefree n := by
      refine squarefree_of_not_prime_sq_dvd fun p hpr hpp => ?_
      have hp_mem : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans (dvd_mul_left p p) hpp, hne0⟩
      have hp_dvd_div : p ∣ n / p := by
        obtain ⟨k, hk⟩ := hpp
        refine ⟨k, ?_⟩
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hpr.pos]
      have hp_dvd_sub := hall p hp_mem
      have h1_le : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)) hpr.pos
      have hp_dvd_1 : p ∣ 1 := by
        have hsub : n / p - (n / p - 1) = 1 := by omega
        rw [← hsub]; exact Nat.dvd_sub hp_dvd_div hp_dvd_sub
      exact hpr.not_dvd_one hp_dvd_1
    -- Since n is squarefree, n = ∏ p ∈ n.primeFactors, p divides M iff every p ∈ n.primeFactors divides M
    have hn_prod : n = ∏ p ∈ n.primeFactors, p := prod_primeFactors_of_squarefree hne0 hsq
    conv_lhs => rw [hn_prod]
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => (hmod_p p hp).mpr (hall p hp))

/-- Every Weak Giuga number is squarefree. -/
theorem isWeakGiuga_squarefree {n : ℕ} (hW : IsWeakGiuga n) : Squarefree n := by
  have hne0 : n ≠ 0 := by have := hW.1; omega
  have hall := (isWeakGiuga_iff_prime_dvd hW.1 hW.2.1).mp hW
  refine squarefree_of_not_prime_sq_dvd fun p hpr hpp => ?_
  have hp_mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans (dvd_mul_left p p) hpp, hne0⟩
  have hp_dvd_div : p ∣ n / p := by
    obtain ⟨k, hk⟩ := hpp
    refine ⟨k, ?_⟩
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hpr.pos]
  have hp_dvd_sub := hall p hp_mem
  have h1_le : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)) hpr.pos
  have hp_dvd_1 : p ∣ 1 := by
    have hsub : n / p - (n / p - 1) = 1 := by omega
    rw [← hsub]; exact Nat.dvd_sub hp_dvd_div hp_dvd_sub
  exact hpr.not_dvd_one hp_dvd_1

/-- **Weak Giuga Egyptian-Fraction Characterization** (resolves `AgohGiuga.lean` `sorry #2`):
For composite `n > 1`, `IsWeakGiuga n ↔ ∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m`. -/
theorem isWeakGiuga_iff_sum_primeFactors {n : ℕ} (hn1 : 1 < n) (hcomp : ¬ n.Prime) :
    IsWeakGiuga n ↔ ∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = m := by
  have hne0 : n ≠ 0 := by omega
  have hn_posQ : (0 : ℚ) < (n : ℚ) := by positivity
  -- Clear denominator n: (∑ 1/p - 1/n = m) ↔ (∑ (n / p) = m * n + 1)
  have hclear : (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = m) ↔
      n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
    have hsum_ge1 : 1 ≤ ∑ p ∈ n.primeFactors, n / p := by
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn1
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have h1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpr.pos
      exact h1.trans (Finset.single_le_sum (f := fun q => n / q) (fun _ _ => Nat.zero_le _) hp)
    have hmul_sum : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ)) =
        (((∑ p ∈ n.primeFactors, n / p) - 1 : ℕ) : ℚ) := by
      rw [mul_sub, Finset.mul_sum, mul_one_div_cancel hn_posQ.ne', Nat.cast_sub hsum_ge1,
        Nat.cast_one, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      rw [mul_one_div, div_eq_iff hp0]
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hQ : (((∑ p ∈ n.primeFactors, n / p) - 1 : ℕ) : ℚ) = ((n * m : ℕ) : ℚ) := by
        rw [← hmul_sum, hm, Nat.cast_mul]
      exact_mod_cast hQ
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply mul_left_cancel₀ hn_posQ.ne'
      rw [hmul_sum, hm, Nat.cast_mul]
  rw [hclear, isWeakGiuga_iff_prime_dvd hn1 hcomp]
  have hsum_ge1 : 1 ≤ ∑ p ∈ n.primeFactors, n / p := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn1
    have h1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos
    exact h1.trans (Finset.single_le_sum (f := fun q => n / q) (fun _ _ => Nat.zero_le _) hp)
  -- For any p ∈ n.primeFactors, every OTHER q ∈ n.primeFactors.erase p has p ∣ n / q!
  have hother_dvd : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors.erase p, p ∣ n / q := by
    intro p hp q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hcop : p.Coprime q :=
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq_mem)).mpr hqp.symm
    have hp_dvd : p ∣ q * (n / q) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq_mem)]
      exact Nat.dvd_of_mem_primeFactors hp
    exact hcop.dvd_of_dvd_mul_left hp_dvd
  have hmod_each : ∀ p ∈ n.primeFactors,
      p ∣ (∑ q ∈ n.primeFactors, n / q) - 1 ↔ p ∣ n / p - 1 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have _ : Fact p.Prime := ⟨hpr⟩
    have h1p : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hpr.pos
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hsum_ge1,
      Nat.cast_sub h1p, Nat.cast_one, Nat.cast_sum,
      ← Finset.add_sum_erase n.primeFactors (fun q => ((n / q : ℕ) : ZMod p)) hp]
    have hrest0 : ∑ q ∈ n.primeFactors.erase p, ((n / q : ℕ) : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      exact (ZMod.natCast_eq_zero_iff (n / q) p).mpr (hother_dvd p hp q hq)
    rw [hrest0, add_zero]
  constructor
  · intro hall
    have hsq : Squarefree n := isWeakGiuga_squarefree ((isWeakGiuga_iff_prime_dvd hn1 hcomp).mpr hall)
    have hn_prod : n = ∏ p ∈ n.primeFactors, p := prod_primeFactors_of_squarefree hne0 hsq
    conv_lhs => rw [hn_prod]
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => (hmod_each p hp).mpr (hall p hp))
  · intro hdvd p hp
    exact (hmod_each p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd)

/-- **Giuga's 1950 Characterization of Strong Giuga Numbers** (resolves `AgohGiuga.lean` `sorry #3`):
A composite integer `n > 1` is Strong Giuga IF AND ONLY IF it satisfies BOTH Korselt's Carmichael
criterion (`Squarefree n ∧ ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1`) AND `IsWeakGiuga n`. -/
theorem isStrongGiuga_iff_korselt_and_weak {n : ℕ} (hn1 : 1 < n) (hcomp : ¬ n.Prime) :
    IsStrongGiuga n ↔
      (Squarefree n ∧ ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1) ∧ IsWeakGiuga n := by
  have hne0 : n ≠ 0 := by omega
  have he : 1 ≤ n - 1 := by omega
  have hmod_p : ∀ p ∈ n.primeFactors,
      p ∣ (1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1)) ↔ (p - 1 ∣ n - 1 ∧ p ∣ (n / p - 1)) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have _ : Fact p.Prime := ⟨hpr⟩
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have h1p : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpr.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      sum_Ioo_pow_mod_prime hdvd he, sum_zmod_pow_eq he]
    by_cases hkors : p - 1 ∣ n - 1
    · rw [if_pos hkors]
      have hsub : ((n / p - 1 : ℕ) : ZMod p) = ((n / p : ℕ) : ZMod p) - 1 := by
        rw [Nat.cast_sub h1p, Nat.cast_one]
      constructor
      · intro h
        refine ⟨hkors, (ZMod.natCast_eq_zero_iff (n / p - 1) p).mp ?_⟩
        rw [hsub]; linear_combination -h
      · rintro ⟨_, h⟩
        have hz : ((n / p - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
        rw [hsub] at hz
        linear_combination -hz
    · rw [if_neg hkors, mul_zero, add_zero]
      constructor
      · intro h; exact absurd h one_ne_zero
      · rintro ⟨hk, _⟩; exact absurd hk hkors
  constructor
  · intro hS
    have hall : ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 ∧ p ∣ (n / p - 1) := fun p hp =>
      (hmod_p p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hS.2.2)
    have hW : IsWeakGiuga n := (isWeakGiuga_iff_prime_dvd hn1 hcomp).mpr (fun p hp => (hall p hp).2)
    exact ⟨⟨isWeakGiuga_squarefree hW, fun p hp => (hall p hp).1⟩, hW⟩
  · rintro ⟨⟨hsq, hkors⟩, hW⟩
    have hW_dvd := (isWeakGiuga_iff_prime_dvd hn1 hcomp).mp hW
    refine ⟨hn1, hcomp, ?_⟩
    have hn_prod : n = ∏ p ∈ n.primeFactors, p := prod_primeFactors_of_squarefree hne0 hsq
    conv_lhs => rw [hn_prod]
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => (hmod_p p hp).mpr ⟨hkors p hp, hW_dvd p hp⟩)

/-- **Smallest Weak Giuga Witness (`n = 30 = 2 * 3 * 5`)**:
`1/2 + 1/3 + 1/5 - 1/30 = 1 ∈ ℕ` (kernel-verified via `decide`, zero `native_decide`). -/
theorem isWeakGiuga_30 : IsWeakGiuga 30 := by
  rw [isWeakGiuga_iff_sum_primeFactors (by omega) (by decide)]
  refine ⟨1, ?_⟩
  have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have h30 : (30 : ℕ) = 2 * (3 * 5) := rfl
    rw [h30, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide),
      Nat.Prime.primeFactors (by decide)]
    decide
  rw [hpf]
  norm_num

#print axioms lehmer_odd
#print axioms lehmer_squarefree
#print axioms lehmer_no_prime_dvd_pred
#print axioms lehmer_korselt_carmichael
#print axioms lehmer_quotient_ge_two
#print axioms lehmer_three_dvd_quotient_ge_four
#print axioms lehmer_three_dvd_omega_ge_eighty
#print axioms lehmer_omega_ge_seven
#print axioms isWeakGiuga_iff_prime_dvd
#print axioms isWeakGiuga_squarefree
#print axioms isWeakGiuga_iff_sum_primeFactors
#print axioms isStrongGiuga_iff_korselt_and_weak
#print axioms isWeakGiuga_30

end Wave10.LehmerTotientAndGiugaObstructions
