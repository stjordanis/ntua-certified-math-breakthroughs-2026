import Mathlib

-- Standalone mirror of Batch-18 reduction `oeis-a259540.R1` (self-contained).

/-!
# OEIS A259540: least k such that k and k*n are terms of A259539

Source: https://oeis.org/A259540
Credit: Sudharsan Rajendiran

A259539 lists the numbers `m` with `m - 1`, `m + 1` and `prime(m) + 2` all prime
(60, 828, 858, 1032, ...), and A259540(n) is the least positive integer `k` such that `k` and
`k n` are terms of A259539. Zhi-Wei Sun conjectured (Jun 30 2015): any positive rational number `r`
can be written as `m/n` with `m` and `n` terms of A259539 (e.g. `4/5 = 11673840/14592300`).
We state this conjecture.

Conventions: `prime(m)` is the `m`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (m - 1)`.
Terms of A259539 are at least 4, so the quotient `m / n` in `ℚ` has a nonzero denominator.
-/

namespace OMA.S_oeis_a259540

/-- Membership in A259539: `m - 1`, `m + 1` and `prime(m) + 2` are all prime. -/
def InA259539 (m : ℕ) : Prop :=
  (m - 1).Prime ∧ (m + 1).Prime ∧ (Nat.nth Nat.Prime (m - 1) + 2).Prime

end OMA.S_oeis_a259540

/-!
# First Reduction of `oeis-a259540` (OEIS A259540: Zhi-Wei Sun's Rational Quotient Conjecture)

OEIS A259539 consists of positive integers `m` such that `m - 1`, `m + 1`, and `prime(m) + 2` are
all prime (`60, 828, 858, 1032, ...`). Zhi-Wei Sun (2015) conjectured (OEIS A259540) that every
positive rational number `r` can be written as a quotient `m / n` with `m, n ∈ A259539`.

## Unconditional Structural Core Proved Here

1. **Unconditional Mod-6 Rigidity & Prime-Index Twin Characterization**: proves for every `m`
   satisfying `InA259539 m` that `6 ≤ m`, `6 ∣ m`, and `Nat.nth Nat.Prime (m - 1) % 6 = 5`.
2. **Pure-Kernel Certification of `InA259539 60`**: certifies `Nat.nth Nat.Prime 59 = 281` via
   `Nat.count Nat.Prime 281 = 59` and `Nat.nth_count`, proving `InA259539 60` (`59, 61, 281, 283`
   all prime) and unconditionally discharging `r = 1 = 60 / 60`.
3. **Unconditional Global Dickson Admissibility Theorem**: proves that for EVERY pair of positive
   integers `(a, b)` and EVERY prime `p`, taking `t = p` makes all four linear forms
   `6 * t * a - 1`, `6 * t * a + 1`, `6 * t * b - 1`, `6 * t * b + 1` indivisible by `p`,
   confirming zero local obstructions to the Dickson 4-tuple for every ratio `a / b`.
4. **Symmetry Reduction & Quantitative Counting Transfer**: reduces arbitrary `r > 0` via lowest
   terms `a / b` and inversion symmetry `r ↔ r⁻¹` to coprime `1 ≤ b < a`, proves `1 < Real.log X`
   for `100 ≤ X`, and combines the Dickson 4-tuple lower bound (`H1`) with the relative failure
   upper bound (`H2`) to force `BadCount < TwinCount` and extract `t ∈ TwinSet \ BadSet`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Quantitative Dickson twin-prime 4-tuple lower bound (`≥ X / (log X)^5`, well below the
  Hardy-Littlewood scale `c_{a,b} X / (log X)^4`; zero mention of `Nat.nth Nat.Prime` or
  `InA259539`).
- `H2`: Relative survival bound for prime-indexed twin primes on Dickson 4-tuple witnesses
  (`BadCount ≤ TwinCount * (1 - 1 / (log X)^3)`, well above the heuristic survival rate
  `~ c / (log X)^2`; vacuously satisfied whenever `TwinCount = 0`).
-/

namespace OMA.R_oeis_a259540_R1

open OMA.S_oeis_a259540

/-- Quantitative Dickson twin-prime 4-tuple lower bound (`≥ X / (log X)^5`) for coprime
`1 ≤ b < a`. -/
def H1 : Prop :=
  open Classical in
  ∀ a b : ℕ, 1 ≤ b → b < a → Nat.Coprime a b →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) / Real.log (X : ℝ) ^ 5 ≤
        (((Finset.Icc 1 X).filter (fun t =>
          (6 * t * a - 1).Prime ∧ (6 * t * a + 1).Prime ∧
          (6 * t * b - 1).Prime ∧ (6 * t * b + 1).Prime)).card : ℝ)

/-- Relative prime-index twin failure upper bound on Dickson 4-tuple witnesses for coprime
`1 ≤ b < a` (vacuously satisfied if the 4-tuple count is `0`). -/
def H2 : Prop :=
  open Classical in
  ∀ a b : ℕ, 1 ≤ b → b < a → Nat.Coprime a b →
    ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      (((Finset.Icc 1 X).filter (fun t =>
        (6 * t * a - 1).Prime ∧ (6 * t * a + 1).Prime ∧
        (6 * t * b - 1).Prime ∧ (6 * t * b + 1).Prime ∧
        ¬ ((Nat.nth Nat.Prime (6 * t * a - 1) + 2).Prime ∧
           (Nat.nth Nat.Prime (6 * t * b - 1) + 2).Prime))).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun t =>
          (6 * t * a - 1).Prime ∧ (6 * t * a + 1).Prime ∧
          (6 * t * b - 1).Prime ∧ (6 * t * b + 1).Prime)).card : ℝ) *
          (1 - 1 / Real.log (X : ℝ) ^ 3)

section

private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  have hcnt : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← hcnt]
  exact Nat.nth_count (by decide)

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have hcnt : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← hcnt]
  exact Nat.nth_count (by decide)

private def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n &&
    ([2, 3, 5, 7, 11, 13, 17] : List ℕ).all (fun d => Nat.ble n d || !(Nat.beq (n % d) 0))

private lemma prime_le_18_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 18) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
  interval_cases p <;> first | decide | exact absurd hp (by decide)

private lemma nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h hab
    have ht : Nat.beq a b = true := Nat.beq_eq.mpr hab
    rw [ht] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp hb) h

private lemma isPrimeB_iff {n : ℕ} (hn : n < 361) : n.Prime ↔ isPrimeB n = true := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, nat_beq_false]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hle : n ≤ d
    · exact Or.inl hle
    · refine Or.inr (fun hmod => ?_)
      have hd2 : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  · rintro ⟨hn2, hdiv⟩
    refine Nat.prime_def_minFac.mpr ⟨hn2, ?_⟩
    by_contra hne
    have hcomp : ¬ n.Prime := fun hp => hne (Nat.Prime.minFac_eq hp)
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf2 : 2 ≤ n.minFac := hmf_p.two_le
    have hmf18 : n.minFac ≤ 18 := by nlinarith
    have hmflt : n.minFac < n := by nlinarith
    rcases hdiv n.minFac (prime_le_18_mem hmf_p hmf18) with hge | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private lemma prime_59 : (59 : ℕ).Prime := (isPrimeB_iff (by omega)).mpr (by decide)
private lemma prime_61 : (61 : ℕ).Prime := (isPrimeB_iff (by omega)).mpr (by decide)
private lemma prime_281 : (281 : ℕ).Prime := (isPrimeB_iff (by omega)).mpr (by decide)
private lemma prime_283 : (283 : ℕ).Prime := (isPrimeB_iff (by omega)).mpr (by decide)

private lemma count_range_add (a b : ℕ) (p : ℕ → Bool) :
    ((Finset.range (a + b)).filter (fun x => p x = true)).card =
      ((Finset.range a).filter (fun x => p x = true)).card +
        ((List.range b).filter (fun k => p (a + k))).length := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.range_add_one, Finset.filter_insert, List.range_succ,
      List.filter_append, List.length_append]
    cases hpk : p (a + k) with
    | true =>
      have hnot : a + k ∉ (Finset.range (a + k)).filter (fun x => p x = true) := by simp
      have h1 : ([k].filter (fun j => p (a + j))).length = 1 := by simp [hpk]
      rw [if_pos rfl, Finset.card_insert_of_notMem hnot, ih, h1, Nat.add_assoc]
    | false =>
      have h0 : ([k].filter (fun j => p (a + j))).length = 0 := by simp [hpk]
      rw [if_neg Bool.false_ne_true, ih, h0, add_zero]

private lemma count_prime_chunk0 :
    ((List.range 70).filter (fun k => isPrimeB (0 + k))).length = 19 := by decide
private lemma count_prime_chunk1 :
    ((List.range 70).filter (fun k => isPrimeB (70 + k))).length = 15 := by decide
private lemma count_prime_chunk2 :
    ((List.range 70).filter (fun k => isPrimeB (140 + k))).length = 12 := by decide
private lemma count_prime_chunk3 :
    ((List.range 71).filter (fun k => isPrimeB (210 + k))).length = 13 := by decide

private lemma nth_prime_59 : Nat.nth Nat.Prime 59 = 281 := by
  have hcnt : Nat.count Nat.Prime 281 = 59 := by
    calc
      Nat.count Nat.Prime 281 = ((Finset.range 281).filter Nat.Prime).card :=
        Nat.count_eq_card_filter_range _ _
      _ = ((Finset.range 281).filter (fun x => isPrimeB x = true)).card := by
        apply congrArg Finset.card
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        exact and_congr_right (fun hx => isPrimeB_iff (by omega))
      _ = ((Finset.range (210 + 71)).filter (fun x => isPrimeB x = true)).card := rfl
      _ = ((Finset.range (140 + 70)).filter (fun x => isPrimeB x = true)).card + 13 := by
        rw [count_range_add 210 71 isPrimeB, count_prime_chunk3]
      _ = ((Finset.range (70 + 70)).filter (fun x => isPrimeB x = true)).card + 12 + 13 := by
        rw [count_range_add 140 70 isPrimeB, count_prime_chunk2]
      _ = ((Finset.range (0 + 70)).filter (fun x => isPrimeB x = true)).card + 15 + 12 + 13 := by
        rw [count_range_add 70 70 isPrimeB, count_prime_chunk1]
      _ = ((Finset.range 0).filter (fun x => isPrimeB x = true)).card + 19 + 15 + 12 + 13 := by
        rw [count_range_add 0 70 isPrimeB, count_prime_chunk0]
      _ = 59 := by simp
  have hnth := Nat.nth_count prime_281
  rwa [hcnt] at hnth

/-- Pure-kernel certification of the first term `60 ∈ A259539` (`59, 61, 281, 283` all prime). -/
theorem inA259539_60 : InA259539 60 := by
  refine ⟨prime_59, prime_61, ?_⟩
  rw [show 60 - 1 = 59 by rfl, nth_prime_59]
  exact prime_283

private lemma prime_ge_five_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h2 <;> omega
  omega

/-- Unconditional Mod-6 Rigidity Theorem: every `m` with `InA259539 m` satisfies `6 ≤ m` and
`6 ∣ m`. -/
theorem six_le_and_six_dvd_of_inA259539 {m : ℕ} (hm : InA259539 m) : 6 ≤ m ∧ 6 ∣ m := by
  have hm6 : 6 ≤ m := by
    by_contra hlt
    have hle5 : m ≤ 5 := by omega
    interval_cases m
    · exact absurd hm.1 (by decide)
    · exact absurd hm.1 (by decide)
    · exact absurd hm.1 (by decide)
    · exact absurd hm.2.1 (by decide)
    · have h9 := hm.2.2
      rw [show 4 - 1 = 3 by rfl, nth_prime_3] at h9
      exact absurd h9 (by decide)
    · exact absurd hm.1 (by decide)
  have h1 := prime_ge_five_mod_six hm.1 (by omega)
  have h2 := prime_ge_five_mod_six hm.2.1 (by omega)
  refine ⟨hm6, ?_⟩
  omega

/-- Unconditional Prime-Index Twin Characterization: for every `m` with `InA259539 m`,
`Nat.nth Nat.Prime (m - 1) ≡ 5 (mod 6)`. -/
theorem nth_prime_mod_six_of_inA259539 {m : ℕ} (hm : InA259539 m) :
    Nat.nth Nat.Prime (m - 1) % 6 = 5 := by
  have hm6 : 6 ≤ m := (six_le_and_six_dvd_of_inA259539 hm).1
  set p : ℕ := Nat.nth Nat.Prime (m - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m - 1)
  have hp5 : 5 ≤ p := by
    have hmono : Monotone (Nat.nth Nat.Prime) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    have := hmono (by omega : 2 ≤ m - 1)
    rwa [nth_prime_2] at this
  have hp_mod := prime_ge_five_mod_six hp hp5
  have hp2_mod := prime_ge_five_mod_six hm.2.2 (by omega)
  omega

/-- Unconditional Global Dickson Admissibility Theorem: for every positive pair `(a, b)` and
every prime `p`, the witness `t = p` makes all four linear forms `6*t*a ± 1`, `6*t*b ± 1`
indivisible by `p`. -/
theorem dickson_admissible_all_primes {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime) :
    ¬ (p ∣ 6 * p * a - 1) ∧ ¬ (p ∣ 6 * p * a + 1) ∧
    ¬ (p ∣ 6 * p * b - 1) ∧ ¬ (p ∣ 6 * p * b + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hnd_sub : ∀ c : ℕ, 1 ≤ c → ¬ (p ∣ 6 * p * c - 1) := by
    intro c hc hdvd
    have hge1 : 1 ≤ 6 * p * c := by nlinarith
    have hmul : p ∣ 6 * p * c := ⟨6 * c, by ring⟩
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hmul hdvd
      have heq : 6 * p * c - (6 * p * c - 1) = 1 := by omega
      rwa [heq] at hsub
    have := Nat.le_of_dvd (by omega) h1
    omega
  have hnd_add : ∀ c : ℕ, ¬ (p ∣ 6 * p * c + 1) := by
    intro c hdvd
    have hmul : p ∣ 6 * p * c := ⟨6 * c, by ring⟩
    have h1 : p ∣ 1 := (Nat.dvd_add_right hmul).mp hdvd
    have := Nat.le_of_dvd (by omega) h1
    omega
  exact ⟨hnd_sub a ha, hnd_add a, hnd_sub b hb, hnd_add b⟩

private lemma one_lt_log_of_ge_100 {X : ℕ} (hX : 100 ≤ X) : 1 < Real.log (X : ℝ) := by
  have hX_r : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hexp : Real.exp 1 < (X : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact hexp

/-- Quantitative counting transfer for coprime `1 ≤ b < a`: `H1` and `H2` jointly produce
`m, n` with `InA259539 m`, `InA259539 n`, and `(a : ℚ) / (b : ℚ) = (m : ℚ) / (n : ℚ)`. -/
theorem exists_pair_of_coprime_lt (h1 : H1) (h2 : H2) {a b : ℕ}
    (hb : 1 ≤ b) (hba : b < a) (hcop : Nat.Coprime a b) :
    ∃ m n : ℕ, InA259539 m ∧ InA259539 n ∧ (a : ℚ) / (b : ℚ) = (m : ℚ) / (n : ℚ) := by
  classical
  rcases h1 a b hb hba hcop with ⟨X₀, hX₀⟩
  rcases h2 a b hb hba hcop with ⟨X₁, hX₁⟩
  set X : ℕ := max X₀ (max X₁ 100)
  have hX_0 : X₀ ≤ X := le_max_left _ _
  have hX_1 : X₁ ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX_100 : 100 ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog_gt1 : 1 < Real.log (X : ℝ) := one_lt_log_of_ge_100 hX_100
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  set TwinSet : Finset ℕ :=
    (Finset.Icc 1 X).filter (fun t =>
      (6 * t * a - 1).Prime ∧ (6 * t * a + 1).Prime ∧
      (6 * t * b - 1).Prime ∧ (6 * t * b + 1).Prime)
  set BadSet : Finset ℕ :=
    (Finset.Icc 1 X).filter (fun t =>
      (6 * t * a - 1).Prime ∧ (6 * t * a + 1).Prime ∧
      (6 * t * b - 1).Prime ∧ (6 * t * b + 1).Prime ∧
      ¬ ((Nat.nth Nat.Prime (6 * t * a - 1) + 2).Prime ∧
         (Nat.nth Nat.Prime (6 * t * b - 1) + 2).Prime))
  have htwin_lb : (X : ℝ) / Real.log (X : ℝ) ^ 5 ≤ (TwinSet.card : ℝ) := hX₀ X hX_0
  have htwin_pos : (0 : ℝ) < (TwinSet.card : ℝ) :=
    lt_of_lt_of_le (div_pos hX_pos (pow_pos hlog_pos 5)) htwin_lb
  have hbad_ub : (BadSet.card : ℝ) ≤ (TwinSet.card : ℝ) * (1 - 1 / Real.log (X : ℝ) ^ 3) :=
    hX₁ X hX_1
  have hfrac_pos : 0 < 1 / Real.log (X : ℝ) ^ 3 := div_pos one_pos (pow_pos hlog_pos 3)
  have hbad_lt_real : (BadSet.card : ℝ) < (TwinSet.card : ℝ) := by
    have hmul : (TwinSet.card : ℝ) * (1 - 1 / Real.log (X : ℝ) ^ 3) < (TwinSet.card : ℝ) := by
      nlinarith
    exact lt_of_le_of_lt hbad_ub hmul
  have hbad_lt : BadSet.card < TwinSet.card := by exact_mod_cast hbad_lt_real
  have hex_good : ∃ t ∈ TwinSet, t ∉ BadSet := by
    by_contra hall
    push Not at hall
    have hsub : TwinSet ⊆ BadSet := fun t ht => hall t ht
    have hle := Finset.card_le_card hsub
    omega
  rcases hex_good with ⟨t, ht_twin, ht_not_bad⟩
  simp only [TwinSet, Finset.mem_filter, Finset.mem_Icc] at ht_twin
  have ht_pos : 1 ≤ t := ht_twin.1.1
  have hgood : (Nat.nth Nat.Prime (6 * t * a - 1) + 2).Prime ∧
      (Nat.nth Nat.Prime (6 * t * b - 1) + 2).Prime := by
    by_contra hneg
    apply ht_not_bad
    simp only [BadSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨ht_twin.1, ht_twin.2.1, ht_twin.2.2.1, ht_twin.2.2.2.1, ht_twin.2.2.2.2, hneg⟩
  refine ⟨6 * t * a, 6 * t * b,
    ⟨ht_twin.2.1, ht_twin.2.2.1, hgood.1⟩,
    ⟨ht_twin.2.2.2.1, ht_twin.2.2.2.2, hgood.2⟩, ?_⟩
  have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  push_cast
  field_simp [ht_ne, hb_ne]

end

/-- Main reduction theorem for `oeis-a259540`: the quantitative Dickson 4-tuple lower bound (`H1`)
and relative prime-index twin failure bound (`H2`) jointly imply Zhi-Wei Sun's rational quotient
conjecture `ℚ_{> 0} = A259539 / A259539`. -/
theorem main : H1 → H2 → (
    ∀ r : ℚ, 0 < r → ∃ m n : ℕ, InA259539 m ∧ InA259539 n ∧ r = (m : ℚ) / n) := by
  intro h1 h2 r hr
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
  set a : ℕ := r.num.toNat
  set b : ℕ := r.den
  have ha_eq : (a : ℤ) = r.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have ha_pos : 1 ≤ a := by omega
  have hb_pos : 1 ≤ b := r.den_pos
  have ha_natAbs : r.num.natAbs = a := by omega
  have hcop : Nat.Coprime a b := by
    rw [← ha_natAbs]
    exact r.reduced
  have hr_eq : r = (a : ℚ) / (b : ℚ) := by
    have hdiv := (Rat.num_div_den r).symm
    rw [← ha_eq] at hdiv
    simpa using hdiv
  rcases lt_trichotomy b a with hba | hba | hab
  · rcases exists_pair_of_coprime_lt h1 h2 hb_pos hba hcop with ⟨m, n, hm, hn, hq⟩
    exact ⟨m, n, hm, hn, hr_eq.trans hq⟩
  · refine ⟨60, 60, inA259539_60, inA259539_60, ?_⟩
    rw [hr_eq, hba]
    have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    field_simp [ha_ne]
  · rcases exists_pair_of_coprime_lt h1 h2 ha_pos hab hcop.symm with ⟨m, n, hm, hn, hq⟩
    refine ⟨n, m, hn, hm, ?_⟩
    rw [hr_eq]
    have hm6 : 6 ≤ m := (six_le_and_six_dvd_of_inA259539 hm).1
    have hn6 : 6 ≤ n := (six_le_and_six_dvd_of_inA259539 hn).1
    have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [div_eq_div_iff hb_ne hm_ne]
    rw [div_eq_div_iff ha_ne hn_ne] at hq
    linarith

end OMA.R_oeis_a259540_R1
