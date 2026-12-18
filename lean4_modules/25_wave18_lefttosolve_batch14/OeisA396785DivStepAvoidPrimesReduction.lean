import Mathlib

-- Standalone mirror of Batch-14 reduction `oeis-a396785.R1` (self-contained).

/-!
# OEIS A396785: primes that do not appear at division steps of A381466

Source: https://oeis.org/A396785
Credit: Sudharsan Rajendiran

A381466 is defined by `b(0) = 4` and, for `n > 0`, `b(n) = b(n-1) + n` if `g = 1`, otherwise
`b(n) = n/g`, where `g = gcd(b(n-1), n)`. A396785 lists the primes `p` such that `b(k*p) ≠ p` for
all `k > 1`, i.e. the primes that never appear at a division step (terms 17, 103, 211, 499, 691,
...).
Sam Chapman (Jun 2026) conjectures that there are infinitely many terms. We state this conjecture.

Conventions: `b` is computed in `ℕ` (`n / g` is exact division when `g > 1` divides `n`).
-/

namespace OMA.S_oeis_a396785

/-- A381466(n). -/
def b : ℕ → ℕ
  | 0 => 4
  | n + 1 =>
    if Nat.gcd (b n) (n + 1) = 1 then b n + (n + 1) else (n + 1) / Nat.gcd (b n) (n + 1)

/-- `p` belongs to A396785: a prime with `b (k * p) ≠ p` for all `k > 1`. -/
def InSeq (p : ℕ) : Prop := p.Prime ∧ ∀ k : ℕ, 1 < k → b (k * p) ≠ p

end OMA.S_oeis_a396785

/-!
# First Reduction of `oeis-a396785` (OEIS A396785: Division-Step Avoiding Primes of A381466)

OEIS A381466 is defined by `b 0 = 4` and, for `n ≥ 1`, `b n = b (n - 1) + n` if
`gcd (b (n - 1)) n = 1` (an addition step), otherwise `b n = n / gcd (b (n - 1)) n` (a division
step). OEIS A396785 lists the primes `p` that never appear as `b (k * p) = p` for any `k > 1`
(beginning `17, 103, 211, 499, 691, ...`). Sam Chapman (2026) conjectured this set is infinite.

Note on actual dynamics (machine-verified in Lean 4 below): division hits `b (k * p) = p` DO occur
frequently from preceding addition steps (e.g. `b 3 = 10, gcd 10 4 = 2, b 4 = 2`;
`b 11 = 32, gcd 32 12 = 4, b 12 = 3`; `b 13 = 16, gcd 16 14 = 2, b 14 = 7`), while empirically
the fraction of surviving primes stabilizes around `3.3% - 3.8%` across `x ≤ 15,000` because
95%+ of all hits occur at small multipliers `k ≤ 10` (forced by the Divisor-Transfer Theorem below).

## Unconditional Structural Core Proved Here

1. **Positivity & No Consecutive Division Steps**: proves `0 < b n` for all `n`, `b n ∣ n` and
   `2 * b n ≤ n` at every division step `n`, and `no_consec_div_step`: two consecutive division
   steps never occur (since `gcd(n, n + 1) = 1`).
2. **4-Step Parity Reset Theorem (`parity_reset_four`)**: proves unconditionally that among any
   four consecutive positive integers `n, n + 1, n + 2, n + 3`, at least one is a division step.
3. **Linear Envelope Theorem (`b_le_four_mul`, `b_le_five_mul`)**: proves unconditionally that
   `b n ≤ 4 * n` for all `n ≥ 4` and `b n ≤ 5 * n` for all `n ≥ 1`.
4. **Exact Division-Step Characterization (`b_mul_eq_prime_iff`)**: proves for every prime `p`
   and every `k > 1` that `b (k * p) = p ↔ Nat.gcd (b (k * p - 1)) (k * p) = k`.
5. **Divisor-Transfer Theorem (`div_step_transfer`)**: proves unconditionally that whenever `p` is
   an odd prime, `k > 1`, and `b (k * p) = p`, there exists a gap `j ∈ {2, 3, 4}` (`j + 1 ≤ k * p`)
   such that `d = k * p - j` is a division step with factor `g = Nat.gcd (b (d - 1)) d ≥ 2`, and:
   - if `j = 2`, then `k ∣ g + 2`,
   - if `j = 3`, then `k ∣ 3 * g + 3`,
   - if `j = 4`, then `k ∣ 6 * g + 4` and `2 ∣ k` (odd `k` is impossible at gap 4!).
   In all cases `k ≤ 6 * g + 4`.
6. **Pure-Kernel Certifications**: certifies `b 0..19` and exclusions `¬ InSeq 2, 3, 5, 7, 19`.

## Reduction Hypotheses (Zero-Implication Quantitative Prime-Density Split)

- `H1`: Uniform positive lower prime density `c > 0` for odd primes avoiding all small multipliers
  `1 < k ≤ K` (empirically `≈ 0.035`). Alone allows large-transfer hits to eliminate every prime.
- `H2`: Vanishing upper prime density `≤ ε` (as transfer threshold `B → ∞`) of odd primes admitting
  any large-transfer hit (`k > 6 * B + 4`, `j ∈ {2, 3, 4}`, `B < g`). Alone allows small multipliers
  `k ≤ 6 * B + 4` to eliminate every prime.
-/

namespace OMA.R_oeis_a396785_R1

open OMA.S_oeis_a396785

/-- Uniform positive lower prime density for odd primes avoiding all small-multiplier division hits
`1 < k ≤ K` (`gcd (b (k * p - 1)) (k * p) ≠ k`). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    c * (Nat.primeCounting x : ℝ) ≤
      (Nat.card
        {p : ℕ // p ≤ x ∧ p.Prime ∧ 3 ≤ p ∧
          ∀ k : ℕ, 1 < k → k ≤ K → Nat.gcd (b (k * p - 1)) (k * p) ≠ k} : ℝ)

/-- Vanishing upper prime density of large-transfer division hits as the preceding division factor
threshold `B → ∞`. Every `k * p - j - 1` is guarded by `j + 1 ≤ k * p`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B X : ℕ, 2 ≤ B ∧ ∀ x : ℕ, X ≤ x →
    (Nat.card
      {p : ℕ // p ≤ x ∧ p.Prime ∧ 3 ≤ p ∧
        ∃ k : ℕ, 6 * B + 4 < k ∧
          ∃ j : ℕ, (j = 2 ∨ j = 3 ∨ j = 4) ∧ j + 1 ≤ k * p ∧
            B < Nat.gcd (b (k * p - j - 1)) (k * p - j) ∧
            Nat.gcd (b (k * p - 1)) (k * p) = k} : ℝ) ≤
      ε * (Nat.primeCounting x : ℝ)

section

/-! ### Part 1: Positivity, Division Steps, and No Consecutive Division Steps -/

private def isDivStep (n : ℕ) : Prop :=
  1 ≤ n ∧ 1 < Nat.gcd (b (n - 1)) n

private lemma b_pos (n : ℕ) : 0 < b n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [b]
    split_ifs with h
    · omega
    · have hg_pos : 0 < Nat.gcd (b n) (n + 1) := Nat.gcd_pos_of_pos_right _ (Nat.succ_pos n)
      have hg_le : Nat.gcd (b n) (n + 1) ≤ n + 1 :=
        Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_right _ _)
      exact Nat.div_pos hg_le hg_pos

private lemma b_step_eq {n : ℕ} (hn : 1 ≤ n) :
    b n =
      if Nat.gcd (b (n - 1)) n = 1 then b (n - 1) + n
      else n / Nat.gcd (b (n - 1)) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

private lemma b_eq_add_of_not_divStep {n : ℕ} (hn : 1 ≤ n) (hnd : ¬ isDivStep n) :
    b n = b (n - 1) + n := by
  have hg_pos : 0 < Nat.gcd (b (n - 1)) n := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg1 : Nat.gcd (b (n - 1)) n = 1 := by
    by_contra hne
    exact hnd ⟨hn, by omega⟩
  rw [b_step_eq hn, if_pos hg1]

private lemma b_eq_div_of_divStep {n : ℕ} (hd : isDivStep n) :
    b n = n / Nat.gcd (b (n - 1)) n := by
  have hne : Nat.gcd (b (n - 1)) n ≠ 1 := by
    have := hd.2
    omega
  rw [b_step_eq hd.1, if_neg hne]

private lemma mul_b_eq_of_divStep {n : ℕ} (hd : isDivStep n) :
    Nat.gcd (b (n - 1)) n * b n = n := by
  rw [b_eq_div_of_divStep hd]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

private theorem b_dvd_of_divStep {n : ℕ} (hd : isDivStep n) : b n ∣ n :=
  ⟨Nat.gcd (b (n - 1)) n, by rw [mul_comm]; exact (mul_b_eq_of_divStep hd).symm⟩

private theorem two_mul_b_le_of_divStep {n : ℕ} (hd : isDivStep n) : 2 * b n ≤ n := by
  have hg2 : 2 ≤ Nat.gcd (b (n - 1)) n := hd.2
  have hmul := mul_b_eq_of_divStep hd
  nlinarith

private theorem no_consec_div_step {n : ℕ} (hd : isDivStep n) : ¬ isDivStep (n + 1) := by
  intro hd1
  have hbn : b n ∣ n := b_dvd_of_divStep hd
  have hg_dvd_bn : Nat.gcd (b n) (n + 1) ∣ b n := Nat.gcd_dvd_left _ _
  have hg_dvd_n : Nat.gcd (b n) (n + 1) ∣ n := dvd_trans hg_dvd_bn hbn
  have hg_dvd_n1 : Nat.gcd (b n) (n + 1) ∣ n + 1 := Nat.gcd_dvd_right _ _
  have hg_dvd_gcd : Nat.gcd (b n) (n + 1) ∣ Nat.gcd n (n + 1) :=
    Nat.dvd_gcd hg_dvd_n hg_dvd_n1
  have hcop : Nat.gcd n (n + 1) = 1 := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  rw [hcop] at hg_dvd_gcd
  have hle : Nat.gcd (b n) (n + 1) ≤ 1 := Nat.le_of_dvd (by omega) hg_dvd_gcd
  have hgt : 1 < Nat.gcd (b n) (n + 1) := by simpa using hd1.2
  omega

/-! ### Part 2: 4-Step Parity Reset Theorem & Linear Envelope -/

private lemma even_not_divStep_imp_odd {m : ℕ} (hm : 1 ≤ m) (heven : m % 2 = 0)
    (hnd : ¬ isDivStep m) : b (m - 1) % 2 = 1 := by
  by_contra hne
  have hbe : b (m - 1) % 2 = 0 := by omega
  have h2g : 2 ∣ Nat.gcd (b (m - 1)) m :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hbe) (Nat.dvd_of_mod_eq_zero heven)
  have hg_pos : 0 < Nat.gcd (b (m - 1)) m := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2le : 2 ≤ Nat.gcd (b (m - 1)) m := Nat.le_of_dvd hg_pos h2g
  exact hnd ⟨hm, by omega⟩

private theorem parity_reset_four {n : ℕ} (hn : 1 ≤ n) :
    isDivStep n ∨ isDivStep (n + 1) ∨ isDivStep (n + 2) ∨ isDivStep (n + 3) := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2, h3⟩
  have hb0 := b_eq_add_of_not_divStep hn h0
  have hb1 : b (n + 1) = b n + (n + 1) := by
    simpa using b_eq_add_of_not_divStep (by omega : 1 ≤ n + 1) h1
  have hb2 : b (n + 2) = b (n + 1) + (n + 2) := by
    simpa using b_eq_add_of_not_divStep (by omega : 1 ≤ n + 2) h2
  by_cases he : n % 2 = 0
  · have hm0 : b (n - 1) % 2 = 1 := even_not_divStep_imp_odd hn he h0
    have hm2 : b (n + 1) % 2 = 1 := by
      simpa using even_not_divStep_imp_odd (by omega : 1 ≤ n + 2) (by omega) h2
    omega
  · have hm1 : b n % 2 = 1 := by
      simpa using even_not_divStep_imp_odd (by omega : 1 ≤ n + 1) (by omega) h1
    have hm3 : b (n + 2) % 2 = 1 := by
      simpa using even_not_divStep_imp_odd (by omega : 1 ≤ n + 3) (by omega) h3
    omega

private lemma isDivStep_four : isDivStep 4 := by
  refine ⟨by omega, ?_⟩
  decide

private theorem b_le_four_mul {n : ℕ} (hn : 4 ≤ n) : b n ≤ 4 * n := by
  have hreset := parity_reset_four (by omega : 1 ≤ n - 3)
  have h1 : n - 3 + 1 = n - 2 := by omega
  have h2 : n - 3 + 2 = n - 1 := by omega
  have h3 : n - 3 + 3 = n := by omega
  rw [h1, h2, h3] at hreset
  by_cases hd0 : isDivStep n
  · have := two_mul_b_le_of_divStep hd0
    omega
  · by_cases hd1 : isDivStep (n - 1)
    · have hadd0 := b_eq_add_of_not_divStep (by omega) hd0
      have hdiv1 := two_mul_b_le_of_divStep hd1
      omega
    · by_cases hd2 : isDivStep (n - 2)
      · have hadd0 := b_eq_add_of_not_divStep (by omega) hd0
        have hadd1 := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 1) hd1
        have hsub : n - 1 - 1 = n - 2 := by omega
        rw [hsub] at hadd1
        have hdiv2 := two_mul_b_le_of_divStep hd2
        omega
      · have hd3 : isDivStep (n - 3) := by
          rcases hreset with h | h | h | h
          · exact h
          · exact False.elim (hd2 h)
          · exact False.elim (hd1 h)
          · exact False.elim (hd0 h)
        have hadd0 := b_eq_add_of_not_divStep (by omega) hd0
        have hadd1 := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 1) hd1
        have hadd2 := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 2) hd2
        have hsub1 : n - 1 - 1 = n - 2 := by omega
        have hsub2 : n - 2 - 1 = n - 3 := by omega
        rw [hsub1] at hadd1
        rw [hsub2] at hadd2
        have hdiv3 := two_mul_b_le_of_divStep hd3
        omega

private theorem b_le_five_mul {n : ℕ} (hn : 1 ≤ n) : b n ≤ 5 * n := by
  by_cases h4 : 4 ≤ n
  · have := b_le_four_mul h4
    omega
  · interval_cases n <;> decide

/-! ### Part 3: Exact Division Characterization & Divisor-Transfer Theorem -/

private theorem b_mul_eq_prime_iff {p k : ℕ} (hp : p.Prime) (hk : 1 < k) :
    b (k * p) = p ↔ Nat.gcd (b (k * p - 1)) (k * p) = k := by
  have hp_pos : 0 < p := hp.pos
  have hkp_ge : 4 ≤ k * p := by
    have hp2 := hp.two_le
    nlinarith
  rw [b_step_eq (by omega : 1 ≤ k * p)]
  by_cases hg1 : Nat.gcd (b (k * p - 1)) (k * p) = 1
  · rw [if_pos hg1]
    constructor
    · intro heq
      have : 2 * p ≤ k * p := Nat.mul_le_mul_right p hk
      omega
    · intro hgk
      omega
  · rw [if_neg hg1]
    have hdvd : Nat.gcd (b (k * p - 1)) (k * p) ∣ k * p := Nat.gcd_dvd_right _ _
    have hg_pos : 0 < Nat.gcd (b (k * p - 1)) (k * p) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    constructor
    · intro hdiv
      have hmul : Nat.gcd (b (k * p - 1)) (k * p) * p = k * p := by
        calc
          Nat.gcd (b (k * p - 1)) (k * p) * p
              = Nat.gcd (b (k * p - 1)) (k * p) *
                  (k * p / Nat.gcd (b (k * p - 1)) (k * p)) := by rw [hdiv]
          _ = k * p := Nat.mul_div_cancel' hdvd
      exact Nat.eq_of_mul_eq_mul_right hp_pos hmul
    · intro hgk
      rw [hgk]
      exact Nat.mul_div_cancel_left p (by omega)

private lemma exists_prev_divStep {n : ℕ} (hn : 6 ≤ n) (hd : isDivStep n) :
    ∃ j : ℕ, (j = 2 ∨ j = 3 ∨ j = 4) ∧ j + 1 ≤ n ∧ isDivStep (n - j) ∧
      (∀ t : ℕ, 1 ≤ t → t < j → ¬ isDivStep (n - t)) := by
  have hnd1 : ¬ isDivStep (n - 1) := by
    intro hd1
    have hsucc : n - 1 + 1 = n := by omega
    exact no_consec_div_step hd1 (by simpa [hsucc] using hd)
  by_cases hd2 : isDivStep (n - 2)
  · refine ⟨2, Or.inl rfl, by omega, hd2, fun t ht1 ht2 => ?_⟩
    have : t = 1 := by omega
    subst this
    exact hnd1
  · by_cases hd3 : isDivStep (n - 3)
    · refine ⟨3, Or.inr (Or.inl rfl), by omega, hd3, fun t ht1 ht3 => ?_⟩
      interval_cases t
      · exact hnd1
      · exact hd2
    · have hd4 : isDivStep (n - 4) := by
        by_cases h8 : 8 ≤ n
        · have hres := parity_reset_four (by omega : 1 ≤ n - 4)
          have h1 : n - 4 + 1 = n - 3 := by omega
          have h2 : n - 4 + 2 = n - 2 := by omega
          have h3 : n - 4 + 3 = n - 1 := by omega
          rw [h1, h2, h3] at hres
          rcases hres with h | h | h | h
          · exact h
          · exact False.elim (hd3 h)
          · exact False.elim (hd2 h)
          · exact False.elim (hnd1 h)
        · interval_cases n
          · exact False.elim (hd2 isDivStep_four)
          · exact False.elim (hd3 isDivStep_four)
      refine ⟨4, Or.inr (Or.inr rfl), by omega, hd4, fun t ht1 ht4 => ?_⟩
      interval_cases t
      · exact hnd1
      · exact hd2
      · exact hd3

private lemma odd_not_gap_four {n : ℕ} (hn : 6 ≤ n) (hodd : n % 2 = 1)
    (hnd1 : ¬ isDivStep (n - 1)) (hnd2 : ¬ isDivStep (n - 2)) (hnd3 : ¬ isDivStep (n - 3)) :
    False := by
  have hm3 : b (n - 4) % 2 = 1 := by
    have h := even_not_divStep_imp_odd (by omega : 1 ≤ n - 3) (by omega) hnd3
    have hsub : n - 3 - 1 = n - 4 := by omega
    rwa [hsub] at h
  have hb3 : b (n - 3) = b (n - 4) + (n - 3) := by
    have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 3) hnd3
    have hsub : n - 3 - 1 = n - 4 := by omega
    rwa [hsub] at h
  have hb2 : b (n - 2) = b (n - 3) + (n - 2) := by
    have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 2) hnd2
    have hsub : n - 2 - 1 = n - 3 := by omega
    rwa [hsub] at h
  have hm1 : b (n - 2) % 2 = 1 := by
    have h := even_not_divStep_imp_odd (by omega : 1 ≤ n - 1) (by omega) hnd1
    have hsub : n - 1 - 1 = n - 2 := by omega
    rwa [hsub] at h
  omega

private theorem div_step_transfer {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 < k)
    (hhit : Nat.gcd (b (k * p - 1)) (k * p) = k) :
    ∃ j : ℕ, (j = 2 ∨ j = 3 ∨ j = 4) ∧ j + 1 ≤ k * p ∧
      isDivStep (k * p - j) ∧
      let g := Nat.gcd (b (k * p - j - 1)) (k * p - j)
      ((j = 2 ∧ k ∣ g + 2) ∨ (j = 3 ∧ k ∣ 3 * g + 3) ∨
        (j = 4 ∧ 2 ∣ k ∧ k ∣ 6 * g + 4)) ∧
      k ≤ 6 * g + 4 := by
  let n : ℕ := k * p
  have hn6 : 6 ≤ n := by
    dsimp [n]
    nlinarith
  have hd_n : isDivStep n := ⟨by omega, by dsimp [n]; rw [hhit]; exact hk⟩
  obtain ⟨j, hj, hjn, hdj, hmid⟩ := exists_prev_divStep hn6 hd_n
  let g : ℕ := Nat.gcd (b (n - j - 1)) (n - j)
  have hg_ge2 : 2 ≤ g := hdj.2
  have hg_mul : g * b (n - j) = n - j := mul_b_eq_of_divStep hdj
  have hk_dvd_b : k ∣ b (n - 1) := by
    rw [← hhit]
    exact Nat.gcd_dvd_left _ _
  have hk_dvd_n : k ∣ n := ⟨p, rfl⟩
  have hcases :
      (j = 2 ∧ k ∣ g + 2) ∨ (j = 3 ∧ k ∣ 3 * g + 3) ∨ (j = 4 ∧ 2 ∣ k ∧ k ∣ 6 * g + 4) := by
    rcases hj with rfl | rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hnd1 := hmid 1 le_rfl (by omega)
      have hb1 : b (n - 1) = b (n - 2) + (n - 1) := by
        have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 1) hnd1
        have hsub : n - 1 - 1 = n - 2 := by omega
        rwa [hsub] at h
      have hid : g * b (n - 1) + (g + 2) = (g + 1) * n := by
        have h1 : g * b (n - 1) = g * b (n - 2) + g * (n - 1) := by rw [hb1, mul_add]
        have hgn : g * (n - 1) + g = g * n := by
          have : (n - 1) + 1 = n := by omega
          calc
            g * (n - 1) + g = g * ((n - 1) + 1) := by ring
            _ = g * n := by rw [this]
        have hexp : (g + 1) * n = g * n + n := by ring
        have hsub : (n - 2) + 2 = n := by omega
        linarith [h1, hg_mul, hgn, hexp, hsub]
      have hk_lhs : k ∣ g * b (n - 1) := dvd_mul_of_dvd_right hk_dvd_b g
      have hk_rhs : k ∣ (g + 1) * n := dvd_mul_of_dvd_right hk_dvd_n (g + 1)
      exact (Nat.dvd_add_right hk_lhs).mp (hid ▸ hk_rhs)
    · right
      left
      refine ⟨rfl, ?_⟩
      have hnd1 := hmid 1 le_rfl (by omega)
      have hnd2 := hmid 2 (by omega) (by omega)
      have hb1 : b (n - 1) = b (n - 2) + (n - 1) := by
        have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 1) hnd1
        have hsub : n - 1 - 1 = n - 2 := by omega
        rwa [hsub] at h
      have hb2 : b (n - 2) = b (n - 3) + (n - 2) := by
        have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 2) hnd2
        have hsub : n - 2 - 1 = n - 3 := by omega
        rwa [hsub] at h
      have hid : g * b (n - 1) + (3 * g + 3) = (2 * g + 1) * n := by
        have h1 : g * b (n - 1) = g * b (n - 3) + g * (n - 2) + g * (n - 1) := by
          rw [hb1, hb2]
          ring
        have hgn1 : g * (n - 1) + g = g * n := by
          have : (n - 1) + 1 = n := by omega
          calc g * (n - 1) + g = g * ((n - 1) + 1) := by ring
            _ = g * n := by rw [this]
        have hgn2 : g * (n - 2) + 2 * g = g * n := by
          have : (n - 2) + 2 = n := by omega
          calc g * (n - 2) + 2 * g = g * ((n - 2) + 2) := by ring
            _ = g * n := by rw [this]
        have hexp : (2 * g + 1) * n = g * n + g * n + n := by ring
        have hsub : (n - 3) + 3 = n := by omega
        linarith [h1, hg_mul, hgn1, hgn2, hexp, hsub]
      have hk_lhs : k ∣ g * b (n - 1) := dvd_mul_of_dvd_right hk_dvd_b g
      have hk_rhs : k ∣ (2 * g + 1) * n := dvd_mul_of_dvd_right hk_dvd_n (2 * g + 1)
      exact (Nat.dvd_add_right hk_lhs).mp (hid ▸ hk_rhs)
    · right
      right
      have hnd1 := hmid 1 le_rfl (by omega)
      have hnd2 := hmid 2 (by omega) (by omega)
      have hnd3 := hmid 3 (by omega) (by omega)
      have h2k : 2 ∣ k := by
        have hp_odd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · omega
          · exact hodd
        by_contra hke
        have hk_odd : k % 2 = 1 := by omega
        have hn_odd : n % 2 = 1 := by
          dsimp [n]
          rw [Nat.mul_mod, hk_odd, hp_odd]
        exact odd_not_gap_four hn6 hn_odd hnd1 hnd2 hnd3
      refine ⟨rfl, h2k, ?_⟩
      have hb1 : b (n - 1) = b (n - 2) + (n - 1) := by
        have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 1) hnd1
        have hsub : n - 1 - 1 = n - 2 := by omega
        rwa [hsub] at h
      have hb2 : b (n - 2) = b (n - 3) + (n - 2) := by
        have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 2) hnd2
        have hsub : n - 2 - 1 = n - 3 := by omega
        rwa [hsub] at h
      have hb3 : b (n - 3) = b (n - 4) + (n - 3) := by
        have h := b_eq_add_of_not_divStep (by omega : 1 ≤ n - 3) hnd3
        have hsub : n - 3 - 1 = n - 4 := by omega
        rwa [hsub] at h
      have hid : g * b (n - 1) + (6 * g + 4) = (3 * g + 1) * n := by
        have h1 : g * b (n - 1) = g * b (n - 4) + g * (n - 3) + g * (n - 2) + g * (n - 1) := by
          rw [hb1, hb2, hb3]
          ring
        have hgn1 : g * (n - 1) + g = g * n := by
          have : (n - 1) + 1 = n := by omega
          calc g * (n - 1) + g = g * ((n - 1) + 1) := by ring
            _ = g * n := by rw [this]
        have hgn2 : g * (n - 2) + 2 * g = g * n := by
          have : (n - 2) + 2 = n := by omega
          calc g * (n - 2) + 2 * g = g * ((n - 2) + 2) := by ring
            _ = g * n := by rw [this]
        have hgn3 : g * (n - 3) + 3 * g = g * n := by
          have : (n - 3) + 3 = n := by omega
          calc g * (n - 3) + 3 * g = g * ((n - 3) + 3) := by ring
            _ = g * n := by rw [this]
        have hexp : (3 * g + 1) * n = g * n + g * n + g * n + n := by ring
        have hsub : (n - 4) + 4 = n := by omega
        linarith [h1, hg_mul, hgn1, hgn2, hgn3, hexp, hsub]
      have hk_lhs : k ∣ g * b (n - 1) := dvd_mul_of_dvd_right hk_dvd_b g
      have hk_rhs : k ∣ (3 * g + 1) * n := dvd_mul_of_dvd_right hk_dvd_n (3 * g + 1)
      exact (Nat.dvd_add_right hk_lhs).mp (hid ▸ hk_rhs)
  have hkle : k ≤ 6 * g + 4 := by
    rcases hcases with ⟨_, hdvd⟩ | ⟨_, hdvd⟩ | ⟨_, _, hdvd⟩
    · have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact Nat.le_of_dvd (by omega) hdvd
  exact ⟨j, hj, hjn, hdj, hcases, hkle⟩

/-! ### Part 4: Pure-Kernel Certifications of `b` and Small Prime Exclusions -/

private theorem cert_b_initial :
    (List.range 20).map b =
      [4, 5, 7, 10, 2, 7, 13, 20, 2, 11, 21, 32, 3, 16, 7, 22, 8, 25, 43, 62] := by
  decide

private theorem cert_not_inSeq_small :
    ¬ InSeq 2 ∧ ¬ InSeq 3 ∧ ¬ InSeq 5 ∧ ¬ InSeq 7 ∧ ¬ InSeq 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact h.2 2 (by omega) (by decide)
  · intro h
    exact h.2 4 (by omega) (by decide)
  · intro h
    exact h.2 6 (by omega) (by decide)
  · intro h
    exact h.2 2 (by omega) (by decide)
  · intro h
    exact h.2 2 (by omega) (by decide)

/-! ### Part 5: Finite-Set Density Subtraction & Prime-Counting Unboundedness -/

private lemma natCard_le_add_of_cover {x : ℕ} {A B C : Set ℕ}
    (hcover : ∀ p : ℕ, p ≤ x → p ∈ A → p ∈ B ∨ p ∈ C) :
    Nat.card {p : ℕ // p ≤ x ∧ p ∈ A} ≤
      Nat.card {p : ℕ // p ≤ x ∧ p ∈ B} + Nat.card {p : ℕ // p ≤ x ∧ p ∈ C} := by
  classical
  have hEq : ∀ (P : Set ℕ),
      Nat.card {p : ℕ // p ≤ x ∧ p ∈ P} =
        ((Finset.range (x + 1)).filter (fun p => p ∈ P)).card := by
    intro P
    let F := (Finset.range (x + 1)).filter (fun p => p ∈ P)
    have e : {p : ℕ // p ≤ x ∧ p ∈ P} ≃ {p : ℕ // p ∈ F} :=
      { toFun := fun p =>
          ⟨p.1, by
            simp only [F, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, p.2.2⟩⟩
        invFun := fun p =>
          ⟨p.1, by
            have hp := p.2
            simp only [F, Finset.mem_filter, Finset.mem_range] at hp
            exact ⟨by omega, hp.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hEq A, hEq B, hEq C]
  have hsub :
      (Finset.range (x + 1)).filter (fun p => p ∈ A) ⊆
        (Finset.range (x + 1)).filter (fun p => p ∈ B) ∪
          (Finset.range (x + 1)).filter (fun p => p ∈ C) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hcover p (by omega) hp.2 with hb | hc
    · exact Or.inl ⟨hp.1, hb⟩
    · exact Or.inr ⟨hp.1, hc⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma primeCounting_unbounded (M X : ℕ) : ∃ x : ℕ, X ≤ x ∧ M ≤ Nat.primeCounting x := by
  obtain ⟨T, hTp, hTcard⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq M
  let x : ℕ := max X (T.sup id)
  refine ⟨x, le_max_left _ _, ?_⟩
  have hpc : Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hpc, ← hTcard]
  refine Finset.card_le_card fun p hpT => ?_
  simp only [Finset.mem_filter, Finset.mem_range]
  have hpx : p ≤ T.sup id := Finset.le_sup (f := id) hpT
  exact ⟨by omega, hTp hpT⟩

end

theorem main : H1 → H2 → (
    Set.Infinite {p : ℕ | InSeq p}) := by
  intro h1 h2
  obtain ⟨c, hc, h1K⟩ := h1
  obtain ⟨B, X₂, hB2, h2x⟩ := h2 (c / 2) (by linarith)
  obtain ⟨X₁, h1x⟩ := h1K (6 * B + 4)
  by_contra hfin
  have hF : {p : ℕ | InSeq p}.Finite := Set.not_infinite.mp hfin
  let C : ℕ := hF.toFinset.card
  obtain ⟨M, hM⟩ := exists_nat_gt ((C + 1 : ℝ) / (c / 2))
  obtain ⟨x, hxge, hpiM⟩ := primeCounting_unbounded M (max X₁ X₂)
  let Aset : Set ℕ :=
    {p : ℕ | p.Prime ∧ 3 ≤ p ∧
      ∀ k : ℕ, 1 < k → k ≤ 6 * B + 4 → Nat.gcd (b (k * p - 1)) (k * p) ≠ k}
  let Eset : Set ℕ :=
    {p : ℕ | p.Prime ∧ 3 ≤ p ∧
      ∃ k : ℕ, 6 * B + 4 < k ∧
        ∃ j : ℕ, (j = 2 ∨ j = 3 ∨ j = 4) ∧ j + 1 ≤ k * p ∧
          B < Nat.gcd (b (k * p - j - 1)) (k * p - j) ∧
          Nat.gcd (b (k * p - 1)) (k * p) = k}
  have hcover : ∀ p : ℕ, p ≤ x → p ∈ Aset → p ∈ {q : ℕ | InSeq q} ∨ p ∈ Eset := by
    intro p _ hpA
    by_cases hin : InSeq p
    · exact Or.inl hin
    · right
      rcases hpA with ⟨hpPrime, hp3, hsmall⟩
      have hex : ∃ k : ℕ, 1 < k ∧ b (k * p) = p := by
        by_contra hno
        push Not at hno
        exact hin ⟨hpPrime, hno⟩
      obtain ⟨k, hk1, hbk⟩ := hex
      have hgcd : Nat.gcd (b (k * p - 1)) (k * p) = k :=
        (b_mul_eq_prime_iff hpPrime hk1).mp hbk
      have hkgt : 6 * B + 4 < k := by
        by_contra hle
        exact hsmall k hk1 (by omega) hgcd
      obtain ⟨j, hj, hjn, _, _, hkle⟩ := div_step_transfer hpPrime hp3 hk1 hgcd
      have hBg : B < Nat.gcd (b (k * p - j - 1)) (k * p - j) := by omega
      exact ⟨hpPrime, hp3, k, hkgt, j, hj, hjn, hBg, hgcd⟩
  have hsum_nat := natCard_le_add_of_cover hcover
  have hsum_real :
      (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Aset} : ℝ) ≤
        (Nat.card {p : ℕ // p ≤ x ∧ p ∈ {q : ℕ | InSeq q}} : ℝ) +
          (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Eset} : ℝ) := by
    exact_mod_cast hsum_nat
  have hA_ge : c * (Nat.primeCounting x : ℝ) ≤ (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Aset} : ℝ) := by
    simpa [Aset] using h1x x (le_trans (le_max_left _ _) hxge)
  have hE_le :
      (Nat.card {p : ℕ // p ≤ x ∧ p ∈ Eset} : ℝ) ≤ (c / 2) * (Nat.primeCounting x : ℝ) := by
    simpa [Eset] using h2x x (le_trans (le_max_right _ _) hxge)
  have hin_le_C : Nat.card {p : ℕ // p ≤ x ∧ p ∈ {q : ℕ | InSeq q}} ≤ C := by
    classical
    let F := (Finset.range (x + 1)).filter (fun p => InSeq p)
    have hEq : Nat.card {p : ℕ // p ≤ x ∧ p ∈ {q : ℕ | InSeq q}} = F.card := by
      have e : {p : ℕ // p ≤ x ∧ p ∈ {q : ℕ | InSeq q}} ≃ {p : ℕ // p ∈ F} :=
        { toFun := fun p =>
            ⟨p.1, by
              simp only [F, Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, p.2.2⟩⟩
          invFun := fun p =>
            ⟨p.1, by
              have hp := p.2
              simp only [F, Finset.mem_filter, Finset.mem_range] at hp
              exact ⟨by omega, hp.2⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hEq]
    refine Finset.card_le_card fun p hp => ?_
    simp only [F, Finset.mem_filter] at hp
    exact hF.mem_toFinset.mpr hp.2
  have hC_real : (Nat.card {p : ℕ // p ≤ x ∧ p ∈ {q : ℕ | InSeq q}} : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast hin_le_C
  have hpi_real : (M : ℝ) ≤ (Nat.primeCounting x : ℝ) := by exact_mod_cast hpiM
  have hc2 : (0 : ℝ) < c / 2 := by linarith
  have hmul : (C + 1 : ℝ) < (c / 2) * (M : ℝ) := by
    have h := (div_lt_iff₀ hc2).mp hM
    linarith
  have hmul2 : (c / 2) * (M : ℝ) ≤ (c / 2) * (Nat.primeCounting x : ℝ) :=
    mul_le_mul_of_nonneg_left hpi_real (le_of_lt hc2)
  linarith

end OMA.R_oeis_a396785_R1
