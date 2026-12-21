import Mathlib

-- Standalone mirror of Batch-21 reduction `oeis-a216063.R1` (self-contained).

/-!
# OEIS A216063: highest power of n with no two identical digits in succession

Source: https://oeis.org/A216063
Credit: Sudharsan Rajendiran

A216063(n) (offset 2) is the (conjectured) highest exponent k such that the decimal expansion of
n^k has no two identical digits in succession; data 126, 133, 63, 32, 26, 27, 42, 33, 1, 16, ...
Charles R. Greathouse IV (Sep 17 2012) suggests, from a naive heuristic, the weaker conjecture
that this sequence is bounded.

We state that conjecture: there is a single bound B such that for every n ≥ 2 and every k, if the
decimal expansion of n^k has no two identical adjacent digits then k ≤ B. (In particular every
term is well defined, i.e. each n ≥ 2 has only finitely many such powers.)

Conventions: digits are taken from Nat.digits 10 (least significant first); having two identical
adjacent digits does not depend on the reading direction. The exponent k = 0 (n^0 = 1) is allowed,
matching the terms a(n) = 0.
-/

namespace OMA.S_oeis_a216063

/-- The decimal expansion of m has no two identical digits in succession. -/
def NoAdjEqDigits (m : ℕ) : Prop :=
  ∀ i : ℕ, i + 1 < (Nat.digits 10 m).length →
    (Nat.digits 10 m).getD i 0 ≠ (Nat.digits 10 m).getD (i + 1) 0

end OMA.S_oeis_a216063

/-!
# First Reduction of `oeis-a216063` (Greathouse Boundedness Conjecture on Digit-Avoidance Powers)

OEIS A216063(n) (offset 2) is the largest exponent `k` such that the base-10 expansion of `n ^ k`
has no two identical adjacent digits (`NoAdjEqDigits (n ^ k)`). Charles R. Greathouse IV
conjectured that `A216063` is globally bounded: there exists `B : ℕ` such that for all `n ≥ 2`
and all `k : ℕ`, `NoAdjEqDigits (n ^ k) → k ≤ B`.

## Unconditional Structural Core Proved Here

1. **Exact Combinatorics-on-Words Enumeration (`noAdjEqDigits_mul_ten_add_iff`,
   `card_noAdjEqDigits_exact_nine_pow`)**: proves unconditionally by induction on digit length
   `L ≥ 1` that the number of `L`-digit positive integers (`10 ^ (L - 1) ≤ m < 10 ^ L`) with no
   two identical adjacent decimal digits equals `9 ^ L` exactly.
2. **Exact Trailing-Digit Mod-100 Obstruction (`not_noAdjEqDigits_of_mod_100`)**: proves that
   every `m ≥ 10` with `m % 10 = (m / 10) % 10` (equivalently `11 ∣ m % 100`) fails
   `NoAdjEqDigits m`.
3. **Unconditional `10 ∣ n` Elimination (`noAdjEqDigits_pow_le_one_of_dvd_ten`)**: proves that
   for every `n ≥ 1` divisible by `10` and every `k : ℕ`, `NoAdjEqDigits (n ^ k) → k ≤ 1`
   (since `100 ∣ n ^ k` for `k ≥ 2`).
4. **Exact Power-Base Reduction (`noAdjEqDigits_pow_mul_iff`, `pow_base_bound_transfer`)**:
   proves that `NoAdjEqDigits ((b ^ a) ^ k) ↔ NoAdjEqDigits (b ^ (a * k))`, collapsing all pure
   powers of `{2, 3, 5, 6, 7}` (in particular bases `4 = 2 ^ 2`, `8 = 2 ^ 3`, `9 = 3 ^ 2`, and
   every larger prime/composite power `16, 25, 27, 32, 36, 49, ...`) unconditionally to the five
   primitive single-digit bases `{2, 3, 5, 6, 7}`.
5. **Pure-Kernel Concrete Certificates (`small_noAdjEqDigits_certificates`)**: certifies
   `NoAdjEqDigits (2 ^ 0)`, `NoAdjEqDigits (2 ^ 17)`, `¬ NoAdjEqDigits (2 ^ 18)` (`262144`),
   and `¬ NoAdjEqDigits (10 ^ 2)` (`100`).

## Reduction Hypotheses (Zero Implication, Disjoint Base Partitions, Pairwise Independent)

- `H1` (Per-Base Finiteness for the Five Primitive Single-Digit Bases `{2, 3, 5, 6, 7}`):
  for each `b ∈ ({2, 3, 5, 6, 7} : Finset ℕ)`, there exists a bound `B` (depending on `b`) such
  that `NoAdjEqDigits (b ^ k) → k ≤ B`. Covers `{2, 3, 5, 6, 7}` and all their powers
  `{4, 8, 9, 16, 25, 27, ...}` via the unconditional power-base reduction; leaves all other
  bases `n ≥ 11` unconstrained.
- `H2` (Uniform Large Non-Power Base Bound): there exists `B₂ : ℕ` such that for every base
  `n ≥ 11` with `¬ 10 ∣ n` that is not a power of any `b ∈ {2, 3, 5, 6, 7}`,
  `NoAdjEqDigits (n ^ k) → k ≤ B₂`. Motivated by the exact `(9 / 10) ^ D` word-density heuristic
  proved in `card_noAdjEqDigits_exact_nine_pow`, where `∑_{n ≥ 11} (9/10)^(k log_10 n)`
  converges rapidly for `k ≥ 22`. Completely disjoint in base coverage from `H1` (zero overlap
  even on composite powers).
-/

namespace OMA.R_oeis_a216063_R1

open OMA.S_oeis_a216063

/-- Per-base finiteness of adjacent-digit-free powers for each primitive single-digit base
`b ∈ {2, 3, 5, 6, 7}`. -/
def H1 : Prop :=
  ∀ b ∈ ({2, 3, 5, 6, 7} : Finset ℕ), ∃ B : ℕ, ∀ k : ℕ, NoAdjEqDigits (b ^ k) → k ≤ B

/-- Uniform exponent bound over all bases `n ≥ 11` not divisible by `10` and not equal to a
power `b ^ a` of any `b ∈ {2, 3, 5, 6, 7}`. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, 11 ≤ n → ¬ (10 ∣ n) →
    (∀ b ∈ ({2, 3, 5, 6, 7} : Finset ℕ), ∀ a : ℕ, n ≠ b ^ a) →
    ∀ k : ℕ, NoAdjEqDigits (n ^ k) → k ≤ B₂

section

/-- Exact trailing-digit decomposition of `NoAdjEqDigits (10 * q + r)` for `1 ≤ q` and `r < 10`. -/
theorem noAdjEqDigits_mul_ten_add_iff {q r : ℕ} (hq : 1 ≤ q) (hr : r < 10) :
    NoAdjEqDigits (10 * q + r) ↔ NoAdjEqDigits q ∧ r ≠ q % 10 := by
  have hdig : Nat.digits 10 (10 * q + r) = r :: Nat.digits 10 q := by
    rw [add_comm]
    exact Nat.digits_add 10 (by omega) r q hr (Or.inr (by omega))
  have hqdig : Nat.digits 10 q = q % 10 :: Nat.digits 10 (q / 10) :=
    Nat.digits_def' (by omega) (by omega)
  have hqlen : 1 ≤ (Nat.digits 10 q).length := by
    rw [hqdig]
    simp
  have hqget0 : (Nat.digits 10 q).getD 0 0 = q % 10 := by
    rw [hqdig]
    rfl
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      have h' := h (i + 1) (by rw [hdig]; simp; omega)
      simpa [hdig] using h'
    · have h0 := h 0 (by rw [hdig]; simp; omega)
      rw [hdig] at h0
      change r ≠ (Nat.digits 10 q).getD 0 0 at h0
      rwa [hqget0] at h0
  · rintro ⟨hqno, hne⟩ i hi
    rw [hdig] at hi ⊢
    cases i with
    | zero =>
      change r ≠ (Nat.digits 10 q).getD 0 0
      rwa [hqget0]
    | succ j =>
      simp only [List.length_cons] at hi
      simpa using hqno j (by omega)

/-- Any integer `m ≥ 10` whose last two decimal digits match (`m % 10 = (m / 10) % 10`) fails
`NoAdjEqDigits m`. -/
theorem not_noAdjEqDigits_of_mod_100 {m : ℕ} (hm : 10 ≤ m) (heq : m % 10 = (m / 10) % 10) :
    ¬ NoAdjEqDigits m := by
  have hdecomp : m = 10 * (m / 10) + m % 10 := (Nat.div_add_mod m 10).symm
  rw [hdecomp]
  intro h
  have hiff :=
    (noAdjEqDigits_mul_ten_add_iff (by omega : 1 ≤ m / 10) (Nat.mod_lt m (by omega))).mp h
  exact hiff.2 heq

/-- Unconditional elimination of all bases divisible by `10`:
`10 ∣ n → NoAdjEqDigits (n ^ k) → k ≤ 1`. -/
theorem noAdjEqDigits_pow_le_one_of_dvd_ten {n : ℕ} (hn : 1 ≤ n) (h10 : 10 ∣ n)
    {k : ℕ} (hk : NoAdjEqDigits (n ^ k)) : k ≤ 1 := by
  by_contra hgt
  have hk2 : 2 ≤ k := by omega
  rcases h10 with ⟨c, rfl⟩
  have hc : 1 ≤ c := by omega
  have h100dvd : 100 ∣ (10 * c) ^ k := by
    have hk_eq : k = 2 + (k - 2) := by omega
    rw [hk_eq, pow_add, mul_pow]
    exact ⟨c ^ 2 * (10 * c) ^ (k - 2), by ring⟩
  have hge10 : 10 ≤ (10 * c) ^ k := by
    calc
      10 ≤ 10 * c := by omega
      _ = (10 * c) ^ 1 := (pow_one _).symm
      _ ≤ (10 * c) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  rcases h100dvd with ⟨t, ht⟩
  have hmod1 : (10 * c) ^ k % 10 = 0 := by omega
  have hmod2 : ((10 * c) ^ k / 10) % 10 = 0 := by omega
  exact not_noAdjEqDigits_of_mod_100 hge10 (by omega) hk

open Classical in
/-- Exact Combinatorics-on-Words enumeration: for every digit length `L ≥ 1`, there are
precisely `9 ^ L` integers `m ∈ [10 ^ (L - 1), 10 ^ L)` with `NoAdjEqDigits m`. -/
theorem card_noAdjEqDigits_exact_nine_pow :
    ∀ L : ℕ, 1 ≤ L →
      ((Finset.Ico (10 ^ (L - 1)) (10 ^ L)).filter (fun m => NoAdjEqDigits m)).card = 9 ^ L := by
  classical
  intro L hL
  induction L with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hfil :
          (Finset.Ico (10 ^ 0) (10 ^ 1)).filter (fun m => NoAdjEqDigits m) = Finset.Ico 1 10 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Ico, pow_zero, pow_one, and_iff_left_iff_imp]
        intro hm i hi
        have hlen : (Nat.digits 10 m).length = 1 := by
          rw [Nat.digits_of_lt 10 m (by omega) (by omega)]
          rfl
        omega
      rw [hfil]
      decide
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have ih' := ih hk1
      let prev : Finset ℕ := (Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter (fun m => NoAdjEqDigits m)
      have hprev_card : prev.card = 9 ^ (k + 1) := by simpa [prev] using ih'
      let step : ℕ → Finset ℕ := fun q =>
        ((Finset.range 10).erase (q % 10)).image (fun r => 10 * q + r)
      have hset :
          (Finset.Ico (10 ^ (k + 1)) (10 ^ (k + 2))).filter (fun m => NoAdjEqDigits m) =
            prev.biUnion step := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, prev, step,
          Finset.mem_image, Finset.mem_erase, Finset.mem_range]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hno⟩
          have hq_lo : 10 ^ k ≤ m / 10 := by
            rw [pow_succ'] at hlo
            omega
          have hq_hi : m / 10 < 10 ^ (k + 1) := by
            rw [pow_succ'] at hhi
            omega
          have hq_pos : 1 ≤ m / 10 := le_trans (Nat.one_le_pow k 10 (by omega)) hq_lo
          have hr_lt : m % 10 < 10 := Nat.mod_lt m (by omega)
          have hdecomp : 10 * (m / 10) + m % 10 = m := Nat.div_add_mod m 10
          have hno' : NoAdjEqDigits (10 * (m / 10) + m % 10) := by rwa [hdecomp]
          have hiff := (noAdjEqDigits_mul_ten_add_iff hq_pos hr_lt).mp hno'
          exact ⟨m / 10, ⟨⟨hq_lo, hq_hi⟩, hiff.1⟩, m % 10, ⟨hiff.2, hr_lt⟩, hdecomp⟩
        · rintro ⟨q, ⟨⟨hq_lo, hq_hi⟩, hqno⟩, r, ⟨hne, hr_lt⟩, rfl⟩
          have hq_pos : 1 ≤ q := le_trans (Nat.one_le_pow k 10 (by omega)) hq_lo
          have hlo : 10 ^ (k + 1) ≤ 10 * q + r := by
            rw [pow_succ']
            omega
          have hhi : 10 * q + r < 10 ^ (k + 2) := by
            rw [pow_succ']
            omega
          exact ⟨⟨hlo, hhi⟩, (noAdjEqDigits_mul_ten_add_iff hq_pos hr_lt).mpr ⟨hqno, hne⟩⟩
      have hdisj : Set.PairwiseDisjoint (prev : Set ℕ) step := by
        intro q₁ _ q₂ _ hne
        change Disjoint (step q₁) (step q₂)
        rw [Finset.disjoint_left]
        intro m hm₁ hm₂
        simp only [step, Finset.mem_image, Finset.mem_erase, Finset.mem_range] at hm₁ hm₂
        rcases hm₁ with ⟨r₁, ⟨-, hr₁⟩, rfl⟩
        rcases hm₂ with ⟨r₂, ⟨-, hr₂⟩, heq⟩
        exact hne (by omega)
      have hstep_card : ∀ q ∈ prev, (step q).card = 9 := by
        intro q _
        have hinj : Function.Injective (fun r => 10 * q + r) := by
          intro r₁ r₂ h
          dsimp only at h
          omega
        rw [Finset.card_image_of_injective _ hinj]
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.mod_lt q (by omega)))]
        simp
      have hres : ((Finset.Ico (10 ^ (k + 1)) (10 ^ (k + 2))).filter
          (fun m => NoAdjEqDigits m)).card = 9 ^ (k + 2) := by
        rw [hset, Finset.card_biUnion hdisj, Finset.sum_congr rfl hstep_card]
        rw [Finset.sum_const, smul_eq_mul, hprev_card]
        ring
      simpa using hres

/-- Exact power-base equivalence: `NoAdjEqDigits ((b ^ a) ^ k) ↔ NoAdjEqDigits (b ^ (a * k))`. -/
theorem noAdjEqDigits_pow_mul_iff (b a k : ℕ) :
    NoAdjEqDigits ((b ^ a) ^ k) ↔ NoAdjEqDigits (b ^ (a * k)) := by
  rw [pow_mul]

/-- Any exponent bound `B` for a base `b` transfers unconditionally to every positive
power `b ^ a`. -/
theorem pow_base_bound_transfer {b a B : ℕ} (ha : 1 ≤ a)
    (hB : ∀ m : ℕ, NoAdjEqDigits (b ^ m) → m ≤ B) :
    ∀ k : ℕ, NoAdjEqDigits ((b ^ a) ^ k) → k ≤ B := by
  intro k hk
  have hmk : a * k ≤ B := hB (a * k) ((noAdjEqDigits_pow_mul_iff b a k).mp hk)
  calc
    k = 1 * k := (one_mul k).symm
    _ ≤ a * k := Nat.mul_le_mul_right k ha
    _ ≤ B := hmk

/-- Pure-kernel certification of concrete adjacent-digit-free and adjacent-digit-failing powers. -/
theorem small_noAdjEqDigits_certificates :
    NoAdjEqDigits (2 ^ 0) ∧ NoAdjEqDigits (2 ^ 17) ∧
      ¬ NoAdjEqDigits (2 ^ 18) ∧ ¬ NoAdjEqDigits (10 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : (Nat.digits 10 (2 ^ 0)).length = 1 := by decide
    omega
  · intro i hi
    have hdig : Nat.digits 10 (2 ^ 17) = [2, 7, 0, 1, 3, 1] := by decide
    rw [hdig] at hi ⊢
    have hi5 : i < 5 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    interval_cases i <;> decide
  · intro h
    have h0 := h 0 (by decide)
    have hdig : Nat.digits 10 (2 ^ 18) = [4, 4, 1, 2, 6, 2] := by decide
    rw [hdig] at h0
    exact h0 rfl
  · exact not_noAdjEqDigits_of_mod_100 (by decide) (by decide)

end

/-- Main reduction of `oeis-a216063` from `H1` (per-base finiteness on `{2, 3, 5, 6, 7}`) and
`H2` (uniform large non-power base bound), with `10 ∣ n` and pure powers `{4, 8, 9, ...}`
discharged unconditionally. -/
theorem main : H1 → H2 → (
    ∃ B : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, NoAdjEqDigits (n ^ k) → k ≤ B) := by
  intro h1 h2
  rcases h1 2 (by decide) with ⟨B2, hB2⟩
  rcases h1 3 (by decide) with ⟨B3, hB3⟩
  rcases h1 5 (by decide) with ⟨B5, hB5⟩
  rcases h1 6 (by decide) with ⟨B6, hB6⟩
  rcases h1 7 (by decide) with ⟨B7, hB7⟩
  rcases h2 with ⟨Blarge, hBlarge⟩
  let Bprim : ℕ := max B2 (max B3 (max B5 (max B6 B7)))
  refine ⟨max 1 (max Bprim Blarge), fun n hn k hk => ?_⟩
  by_cases h10 : 10 ∣ n
  · exact le_trans (noAdjEqDigits_pow_le_one_of_dvd_ten (by omega) h10 hk) (le_max_left _ _)
  · by_cases hpow : ∃ b ∈ ({2, 3, 5, 6, 7} : Finset ℕ), ∃ a : ℕ, n = b ^ a
    · rcases hpow with ⟨b, hb, a, rfl⟩
      have ha1 : 1 ≤ a := by
        cases a with
        | zero => simp at hn
        | succ a' => omega
      have hkb : k ≤ Bprim := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact le_trans (pow_base_bound_transfer ha1 hB2 k hk) (le_max_left _ _)
        · exact le_trans (pow_base_bound_transfer ha1 hB3 k hk)
            (le_trans (le_max_left _ _) (le_max_right _ _))
        · exact le_trans (pow_base_bound_transfer ha1 hB5 k hk)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · exact le_trans (pow_base_bound_transfer ha1 hB6 k hk)
            (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · exact le_trans (pow_base_bound_transfer ha1 hB7 k hk)
            (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact le_trans hkb (le_trans (le_max_left _ _) (le_max_right _ _))
    · push Not at hpow
      have hn11 : 11 ≤ n := by
        by_contra hlt
        have hsmall : n ≤ 10 := by omega
        interval_cases n
        · exact hpow 2 (by decide) 1 (by decide)
        · exact hpow 3 (by decide) 1 (by decide)
        · exact hpow 2 (by decide) 2 (by decide)
        · exact hpow 5 (by decide) 1 (by decide)
        · exact hpow 6 (by decide) 1 (by decide)
        · exact hpow 7 (by decide) 1 (by decide)
        · exact hpow 2 (by decide) 3 (by decide)
        · exact hpow 3 (by decide) 2 (by decide)
        · exact h10 ⟨1, rfl⟩
      exact le_trans (hBlarge n hn11 h10 hpow k hk)
        (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_oeis_a216063_R1
