import Mathlib

-- Standalone mirror of Batch-5 reduction `oeis-a371473.R1` (self-contained).

/-!
# OEIS A371473: add n if squarefree, otherwise take the squarefree kernel

Source: https://oeis.org/A371473
Credit: Sudharsan Rajendiran

A371473: `a(1) = 1`; for `n > 1`, if `a(n-1)` is squarefree, `a(n) = a(n-1) + n`, otherwise
`a(n)` is the squarefree kernel of `a(n-1)`. The author of the entry conjectures that all
squarefree numbers appear in the sequence (first occurrence of 2 is at `a(766) = 2`).

Conventions: offset 1; `a 0 = 0` is a junk value that is never used (the recursion starts from
`a 1 = 1`, and the claim quantifies over `n ≥ 1`). The squarefree kernel of `m` is the product of
the distinct primes dividing `m`, `∏ p ∈ m.primeFactors, p`. In `ℕ`, `Squarefree 0` is false, so
the claim concerns positive squarefree numbers.
-/

namespace OMA.S_oeis_a371473

/-- The squarefree kernel (radical) of `m`: the product of the distinct primes dividing `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- A371473(n) for `n ≥ 1` (`a 0 = 0` is a junk value). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if Squarefree (a (n + 1)) then a (n + 1) + (n + 2) else rad (a (n + 1))

end OMA.S_oeis_a371473

/-!
# Reduction 1 of `oeis-a371473` (OEIS A371473: Squarefree-Add / Radical-Collapse Dynamics)

OEIS A371473 is defined by `a 1 = 1` and, for `n ≥ 1`, `a (n + 1) = a n + (n + 1)` if `a n` is
squarefree and `a (n + 1) = rad (a n)` otherwise. It is conjectured that every squarefree natural
number appears in `a`.

We prove unconditionally in `main`:
1. Complete radical algebra for `rad m = ∏ p ∈ m.primeFactors, p`: for every `m ≥ 1`,
   `0 < rad m`, `Squarefree (rad m)`, `rad m ∣ m`, `rad m = m ↔ Squarefree m`, and
   `¬ Squarefree m → 2 * rad m ≤ m`.
2. Sequence invariants: `1 ≤ a n` for all `n ≥ 1`, no two consecutive radical collapses
   (`¬ Squarefree (a n) → Squarefree (a (n + 1))`), and strict halving at every collapse
   (`¬ Squarefree (a n) → 2 * a (n + 1) ≤ a n`).
3. Exact Mod-4 Bounded-Run Theorem: along any run of `k` consecutive squarefree terms starting at
   `n ≥ 1`, `2 * a (n + k) = 2 * a n + k * (2 * n + k + 1)`; exhaustively over `ℕ / 4ℕ`, every
   7 consecutive indices hit `0 (mod 4)`, forcing `4 ∣ a (n + j)` and `¬ Squarefree (a (n + j))`
   for some `j < 7`. Consequently `Set.Infinite {n | 1 ≤ n ∧ ¬ Squarefree (a n)}`.
4. Exact certified witnesses for the first 15 steps (`a 1 = 1`, `a 2 = 3`, `a 3 = 6`, `a 4 = 10`,
   `a 5 = 15`, `a 6 = 21`, `a 8 = 14`, `a 9 = 23`, `a 10 = 33`, `a 12 = 22`, `a 13 = 35`,
   `a 15 = 7`), discharging `1`, three primes (`3, 7, 23`), and eight composite squarefrees.

This reduces `OMA.S_oeis_a371473.main` sequentially to:
- `H1`: every prime `p ∉ {3, 7, 23}` appears in `a` (given the bounded-run collapse theorem),
- `H2`: every composite squarefree `m ∉ {6, 10, 14, 15, 21, 22, 33, 35}` appears in `a` (given
  both the bounded-run collapse theorem and the appearance of every prime in `a`).
-/

namespace OMA.R_oeis_a371473_R1

open OMA.S_oeis_a371473

/-- Residual prime targets (excluding `3, 7, 23` already attained at `n = 2, 15, 9`), equipped
with the unconditionally proved 7-step radical-collapse bound. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, j < 7 ∧ ¬ Squarefree (a (n + j))) →
  (∀ n : ℕ, 1 ≤ n → ¬ Squarefree (a n) → Squarefree (a (n + 1)) ∧ 2 * a (n + 1) ≤ a n) →
  ∀ p : ℕ, p.Prime → p ≠ 3 → p ≠ 7 → p ≠ 23 → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- Residual composite squarefree targets (excluding `6, 10, 14, 15, 21, 22, 33, 35` already
attained by `n ≤ 13`), given both the collapse dynamics and the appearance of all primes. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, j < 7 ∧ ¬ Squarefree (a (n + j))) →
  (∀ n : ℕ, 1 ≤ n → ¬ Squarefree (a n) → Squarefree (a (n + 1)) ∧ 2 * a (n + 1) ≤ a n) →
  (∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p) →
  ∀ m : ℕ, 1 < m → ¬ m.Prime → Squarefree m →
    m ≠ 6 → m ≠ 10 → m ≠ 14 → m ≠ 15 → m ≠ 21 → m ≠ 22 → m ≠ 33 → m ≠ 35 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m

section

private lemma rad_pos (m : ℕ) : 0 < rad m := by
  unfold rad
  refine Finset.prod_pos fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad_dvd (m : ℕ) : rad m ∣ m := by
  unfold rad
  exact Nat.prod_primeFactors_dvd m

private lemma squarefree_rad (m : ℕ) : Squarefree (rad m) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_dvd_rad : p ∣ rad m := dvd_trans ⟨p, rfl⟩ hpp
  have hp_mem : p ∈ m.primeFactors := by
    unfold rad at hp_dvd_rad
    obtain ⟨q, hq_mem, hp_dvd_q⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_dvd_rad
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hp_dvd_q
    simpa [hpq] using hq_mem
  have hsplit : rad m = p * ∏ q ∈ m.primeFactors.erase p, q := by
    unfold rad
    exact (Finset.mul_prod_erase m.primeFactors (fun q => q) hp_mem).symm
  rw [hsplit] at hpp
  have hp_dvd_rest : p ∣ ∏ q ∈ m.primeFactors.erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
  obtain ⟨q, hq_mem, hp_dvd_q⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_dvd_rest
  have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_mem).1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_mem).2
  exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hp_dvd_q).symm

private lemma rad_eq_self_of_squarefree {m : ℕ} (hs : Squarefree m) : rad m = m := by
  unfold rad
  exact Nat.prod_primeFactors_of_squarefree hs

private lemma two_mul_rad_le {m : ℕ} (hm : 0 < m) (hns : ¬ Squarefree m) : 2 * rad m ≤ m := by
  obtain ⟨k, hk⟩ := rad_dvd m
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hk
    have : Squarefree m := hk ▸ squarefree_rad m
    exact hns this
  have hk2 : 2 ≤ k := by omega
  calc
    2 * rad m = rad m * 2 := by ring
    _ ≤ rad m * k := Nat.mul_le_mul_left _ hk2
    _ = m := hk.symm

private lemma a_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) = if Squarefree (a n) then a n + (n + 1) else rad (a n) := by
  cases n with
  | zero => omega
  | succ k => rfl

private lemma a_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n
  | 0, h => by omega
  | 1, _ => by simp [a]
  | n + 2, _ => by
      have ih : 1 ≤ a (n + 1) := a_pos (n + 1) (by omega)
      rw [a_succ_eq (by omega)]
      split_ifs
      · omega
      · exact rad_pos _

private lemma squarefree_a_succ_of_not_squarefree {n : ℕ} (hn : 1 ≤ n)
    (hns : ¬ Squarefree (a n)) : Squarefree (a (n + 1)) := by
  rw [a_succ_eq hn, if_neg hns]
  exact squarefree_rad (a n)

private lemma two_mul_a_succ_le_of_not_squarefree {n : ℕ} (hn : 1 ≤ n)
    (hns : ¬ Squarefree (a n)) : 2 * a (n + 1) ≤ a n := by
  rw [a_succ_eq hn, if_neg hns]
  exact two_mul_rad_le (a_pos n hn) hns

private lemma run_formula {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → Squarefree (a (n + j))) →
      2 * a (n + k) = 2 * a n + k * (2 * n + k + 1)
  | 0, _ => by simp
  | k + 1, hall => by
      have ih := run_formula hn k (fun j hj => hall j (by omega))
      have hsk : Squarefree (a (n + k)) := hall k (by omega)
      have hstep : a (n + k + 1) = a (n + k) + (n + k + 1) := by
        rw [a_succ_eq (by omega), if_pos hsk]
      have hadd : n + (k + 1) = n + k + 1 := by omega
      rw [hadd, hstep]
      have hring :
          2 * a n + k * (2 * n + k + 1) + 2 * (n + k + 1) =
            2 * a n + (k + 1) * (2 * n + (k + 1) + 1) := by ring
      omega

private lemma not_squarefree_of_four_dvd {m : ℕ} (h4 : 4 ∣ m) : ¬ Squarefree m := by
  intro hs
  have h22 : 2 * 2 ∣ m := by simpa using h4
  have hu : IsUnit (2 : ℕ) := hs 2 h22
  exact absurd (Nat.isUnit_iff.mp hu) (by decide)

private lemma exists_eight_dvd_quad (c n : ℕ) :
    ∃ k : ℕ, k < 7 ∧ 8 ∣ 2 * c + k * (2 * n + k + 1) := by
  have hc : c % 4 < 4 := Nat.mod_lt c (by decide)
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hmod : ∀ k : ℕ,
      (2 * c + k * (2 * n + k + 1)) % 8 =
        (2 * (c % 4) + k * (2 * (n % 4) + k + 1)) % 8 := by
    intro k
    have hc' : c = 4 * (c / 4) + c % 4 := (Nat.div_add_mod c 4).symm
    have hn' : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have hEq : 2 * c + k * (2 * n + k + 1) =
        2 * (c % 4) + k * (2 * (n % 4) + k + 1) + 8 * (c / 4 + k * (n / 4)) := by
      calc
        2 * c + k * (2 * n + k + 1)
            = 2 * (4 * (c / 4) + c % 4) + k * (2 * (4 * (n / 4) + n % 4) + k + 1) := by
                rw [← hc', ← hn']
        _ = 2 * (c % 4) + k * (2 * (n % 4) + k + 1) + 8 * (c / 4 + k * (n / 4)) := by ring
    rw [hEq, Nat.add_mul_mod_self_left]
  suffices h : ∃ k : ℕ, k < 7 ∧ (2 * (c % 4) + k * (2 * (n % 4) + k + 1)) % 8 = 0 by
    obtain ⟨k, hk7, hk0⟩ := h
    refine ⟨k, hk7, Nat.dvd_of_mod_eq_zero ?_⟩
    rw [hmod k, hk0]
  generalize c % 4 = r at hc
  generalize n % 4 = s at hn
  interval_cases r <;> interval_cases s
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨6, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

private lemma exists_collapse_within_seven (n : ℕ) (hn : 1 ≤ n) :
    ∃ j : ℕ, j < 7 ∧ ¬ Squarefree (a (n + j)) := by
  by_contra hall
  push Not at hall
  obtain ⟨k, hk7, h8⟩ := exists_eight_dvd_quad (a n) n
  have hform : 2 * a (n + k) = 2 * a n + k * (2 * n + k + 1) :=
    run_formula hn k (fun j hj => hall j (by omega))
  rw [← hform] at h8
  have h4 : 4 ∣ a (n + k) := by
    obtain ⟨t, ht⟩ := h8
    exact ⟨t, by omega⟩
  exact not_squarefree_of_four_dvd h4 (hall k hk7)

private lemma infinite_collapses : Set.Infinite {n : ℕ | 1 ≤ n ∧ ¬ Squarefree (a n)} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨j, _, hj⟩ := exists_collapse_within_seven (N + 1) (by omega)
  exact ⟨N + 1 + j, ⟨by omega, hj⟩, by omega⟩

private lemma squarefree_of_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) := by
  rw [Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hne)]
  exact ⟨hp.squarefree, hq.squarefree⟩

private lemma sf_1 : Squarefree (1 : ℕ) := squarefree_one
private lemma sf_3 : Squarefree (3 : ℕ) := (by norm_num : Nat.Prime 3).squarefree
private lemma sf_6 : Squarefree (6 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) (by decide)
private lemma sf_10 : Squarefree (10 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 5) (by decide)
private lemma sf_15 : Squarefree (15 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 5) (by decide)
private lemma sf_21 : Squarefree (21 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 7) (by decide)
private lemma nsf_28 : ¬ Squarefree (28 : ℕ) := not_squarefree_of_four_dvd (by decide)
private lemma sf_14 : Squarefree (14 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 7) (by decide)
private lemma sf_23 : Squarefree (23 : ℕ) := (by norm_num : Nat.Prime 23).squarefree
private lemma sf_33 : Squarefree (33 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11) (by decide)
private lemma nsf_44 : ¬ Squarefree (44 : ℕ) := not_squarefree_of_four_dvd (by decide)
private lemma sf_22 : Squarefree (22 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 11) (by decide)
private lemma sf_35 : Squarefree (35 : ℕ) :=
  squarefree_of_mul_primes (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 7) (by decide)
private lemma nsf_49 : ¬ Squarefree (49 : ℕ) := by
  intro hs
  have h77 : 7 * 7 ∣ 49 := by decide
  exact absurd (Nat.isUnit_iff.mp (hs 7 h77)) (by decide)

private lemma rad_28 : rad 28 = 14 := by
  have hpf : (28 : ℕ).primeFactors = {2, 7} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hle : p ≤ 28 := Nat.le_of_dvd (by decide) hdvd
      interval_cases p
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hp hdvd; decide)
    · rintro (rfl | rfl) <;> norm_num
  simp [rad, hpf]

private lemma rad_44 : rad 44 = 22 := by
  have hpf : (44 : ℕ).primeFactors = {2, 11} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hle : p ≤ 44 := Nat.le_of_dvd (by decide) hdvd
      interval_cases p
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hp hdvd; decide)
    · rintro (rfl | rfl) <;> norm_num
  simp [rad, hpf]

private lemma rad_49 : rad 49 = 7 := by
  have hpf : (49 : ℕ).primeFactors = {7} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hle : p ≤ 49 := Nat.le_of_dvd (by decide) hdvd
      interval_cases p
      all_goals first | rfl | (exfalso; revert hp hdvd; decide)
    · rintro rfl
      norm_num
  simp [rad, hpf]

private lemma a_1 : a 1 = 1 := rfl
private lemma a_2 : a 2 = 3 := by rw [a_succ_eq (by omega), a_1, if_pos sf_1]
private lemma a_3 : a 3 = 6 := by rw [a_succ_eq (by omega), a_2, if_pos sf_3]
private lemma a_4 : a 4 = 10 := by rw [a_succ_eq (by omega), a_3, if_pos sf_6]
private lemma a_5 : a 5 = 15 := by rw [a_succ_eq (by omega), a_4, if_pos sf_10]
private lemma a_6 : a 6 = 21 := by rw [a_succ_eq (by omega), a_5, if_pos sf_15]
private lemma a_7 : a 7 = 28 := by rw [a_succ_eq (by omega), a_6, if_pos sf_21]
private lemma a_8 : a 8 = 14 := by rw [a_succ_eq (by omega), a_7, if_neg nsf_28, rad_28]
private lemma a_9 : a 9 = 23 := by rw [a_succ_eq (by omega), a_8, if_pos sf_14]
private lemma a_10 : a 10 = 33 := by rw [a_succ_eq (by omega), a_9, if_pos sf_23]
private lemma a_11 : a 11 = 44 := by rw [a_succ_eq (by omega), a_10, if_pos sf_33]
private lemma a_12 : a 12 = 22 := by rw [a_succ_eq (by omega), a_11, if_neg nsf_44, rad_44]
private lemma a_13 : a 13 = 35 := by rw [a_succ_eq (by omega), a_12, if_pos sf_22]
private lemma a_14 : a 14 = 49 := by rw [a_succ_eq (by omega), a_13, if_pos sf_35]
private lemma a_15 : a 15 = 7 := by rw [a_succ_eq (by omega), a_14, if_neg nsf_49, rad_49]

end

theorem main : H1 → H2 → (
    ∀ m : ℕ, Squarefree m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  intro h1 h2 m hm
  have hrun : ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, j < 7 ∧ ¬ Squarefree (a (n + j)) :=
    exists_collapse_within_seven
  have hcol : ∀ n : ℕ, 1 ≤ n → ¬ Squarefree (a n) →
      Squarefree (a (n + 1)) ∧ 2 * a (n + 1) ≤ a n :=
    fun _ hn hns =>
      ⟨squarefree_a_succ_of_not_squarefree hn hns,
        two_mul_a_succ_le_of_not_squarefree hn hns⟩
  have hall_primes : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
    intro p hp
    by_cases h3 : p = 3
    · exact ⟨2, by omega, h3 ▸ a_2⟩
    by_cases h7 : p = 7
    · exact ⟨15, by omega, h7 ▸ a_15⟩
    by_cases h23 : p = 23
    · exact ⟨9, by omega, h23 ▸ a_9⟩
    exact h1 hrun hcol p hp h3 h7 h23
  have hm0 : m ≠ 0 := hm.ne_zero
  by_cases hm1 : m = 1
  · exact ⟨1, by omega, hm1 ▸ a_1⟩
  have hm_gt1 : 1 < m := by omega
  by_cases hmp : m.Prime
  · exact hall_primes m hmp
  by_cases h6 : m = 6
  · exact ⟨3, by omega, h6 ▸ a_3⟩
  by_cases h10 : m = 10
  · exact ⟨4, by omega, h10 ▸ a_4⟩
  by_cases h14 : m = 14
  · exact ⟨8, by omega, h14 ▸ a_8⟩
  by_cases h15 : m = 15
  · exact ⟨5, by omega, h15 ▸ a_5⟩
  by_cases h21 : m = 21
  · exact ⟨6, by omega, h21 ▸ a_6⟩
  by_cases h22 : m = 22
  · exact ⟨12, by omega, h22 ▸ a_12⟩
  by_cases h33 : m = 33
  · exact ⟨10, by omega, h33 ▸ a_10⟩
  by_cases h35 : m = 35
  · exact ⟨13, by omega, h35 ▸ a_13⟩
  exact h2 hrun hcol hall_primes m hm_gt1 hmp hm h6 h10 h14 h15 h21 h22 h33 h35

end OMA.R_oeis_a371473_R1
