import Mathlib

-- Standalone mirror of Batch-18 reduction `oeis-a107578.R1` (self-contained).

/-!
# OEIS A107578: Prime index of the upper end of the n-th maximal prime gap

Source: https://oeis.org/A107578
Credit: Sudharsan Rajendiran

A107578(n) is the prime index (`pi(p)`) of A000101(n), the upper end of the n-th record (maximal)
gap between consecutive primes: 2, 3, 5, 10, 25, 31, 100, ... Alexei Kourbatov conjectured
(Jan 18 2019) that `log a(n) ~ n/2`.

Conventions: `p k = Nat.nth Nat.Prime k` is the prime with 0-based index `k` (so `p 0 = 2`), and
`gap k = p (k+1) - p k`. Index `k` is a record when `gap j < gap k` for all `j < k`; the n-th record
(n ≥ 1, 0-based `Nat.nth` index `n - 1`) has lower end `p k` and upper end `p (k+1)`, whose
1-based prime index is `k + 2`. There are infinitely many records since prime gaps are unbounded.
The asymptotic is `Asymptotics.IsEquivalent Filter.atTop` over `ℝ`.
-/

namespace OMA.S_oeis_a107578

/-- The gap between the primes with 0-based indices `k + 1` and `k`. -/
noncomputable def gap (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k

/-- Index `k` starts a record (maximal) prime gap. -/
def IsRecord (k : ℕ) : Prop := ∀ j < k, gap j < gap k

/-- A107578(n): the 1-based prime index of the upper end of the n-th record prime gap (n ≥ 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1) + 2

end OMA.S_oeis_a107578

/-!
# First Reduction of `oeis-a107578` (OEIS A107578: Kourbatov's Law for Record Prime-Gap Indices)

Let `gap k = prime(k + 1) - prime(k)` be the `k`-th prime gap (0-indexed), let `IsRecord k` mean
`∀ j < k, gap j < gap k`, and let `a n = Nat.nth IsRecord (n - 1) + 2` (OEIS A107578) be the
1-based prime index of the upper end of the `n`-th maximal prime gap. Alexei Kourbatov (2019)
conjectured that `Real.log (a n) ~ n / 2` as `n → ∞`.

## Unconditional Structural Core Proved Here

1. **Unconditional Infinitude of Record Prime Gaps**: constructs composite factorial blocks
   `(G + 2)! + 2 .. (G + 2)! + (G + 2)` to prove prime gaps are unbounded, hence
   `Set.Infinite {k : ℕ | IsRecord k}`, strict monotonicity of `Nat.nth IsRecord` and of `a`
   on `n ≥ 1`, and `n + 1 ≤ a n`.
2. **Exact Galois-Inversion Identities for the Record-Gap Counting Function**: for
   `R(X) = ((Finset.range X).filter IsRecord).card`, proves the step recurrence
   `R (X + 1) = R X + (if IsRecord X then 1 else 0)` and derives the exact inverse identities
   `R (Nat.nth IsRecord m) = m` and `R (Nat.nth IsRecord m + 1) = m + 1` for every `m : ℕ`.
3. **Pure-Kernel Certification of the First Six Record Prime Gaps**: certifies
   `Nat.nth Nat.Prime 0..30 = [2, 3, ..., 127]` and proves unconditionally
   `Nat.nth IsRecord 0..5 = [0, 1, 3, 8, 23, 29]`, hence `a 1..6 = [2, 3, 5, 10, 25, 31]`.
4. **Exact Dual Counting-to-Index Asymptotic Inversion Theorem**: proves that the two-sided
   record-counting bounds `R(X) ≤ (2 + ε) * log X` (`H1`) and `(2 - ε) * log X ≤ R(X)` (`H2`)
   jointly invert to `Filter.Tendsto (fun n => Real.log (a n) / (n / 2)) atTop (nhds 1)` and
   hence `Asymptotics.IsEquivalent Filter.atTop (fun n => Real.log (a n)) (fun n => n / 2)`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent Dual Counting Bounds)

- `H1`: Asymptotic upper bound on the record-gap count `R(X)` (allows `R(X) = o(log X)`):
  `∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, (R X : ℝ) ≤ (2 + ε) * Real.log (X : ℝ)`.
- `H2`: Asymptotic lower bound on the record-gap count `R(X)` (allows `R(X) = 10 log X`):
  `∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, (2 - ε) * Real.log (X : ℝ) ≤ (R X : ℝ)`.
-/

namespace OMA.R_oeis_a107578_R1

open OMA.S_oeis_a107578

/-- Asymptotic upper bound `R(X) ≤ (2 + ε) log X` on the record-gap counting function. -/
def H1 : Prop :=
  open Classical in
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in Filter.atTop,
      (((Finset.range X).filter IsRecord).card : ℝ) ≤ (2 + ε) * Real.log (X : ℝ)

/-- Asymptotic lower bound `(2 - ε) log X ≤ R(X)` on the record-gap counting function. -/
def H2 : Prop :=
  open Classical in
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in Filter.atTop,
      (2 - ε) * Real.log (X : ℝ) ≤ (((Finset.range X).filter IsRecord).card : ℝ)

section

private lemma count_lt_of_prime_lt {p b : ℕ} (hp : p.Prime) (hpb : p < b) :
    Nat.count Nat.Prime p < Nat.count Nat.Prime b := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpb, hp⟩,
      fun h => Nat.lt_irrefl p (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxp, hxpr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hxp) hpb),
      hxpr⟩

/-- Unconditional unboundedness of prime gaps via composite factorial blocks
`(G + 2)! + 2 .. (G + 2)! + (G + 2)`. -/
theorem exists_gap_gt (G : ℕ) : ∃ k : ℕ, G < gap k := by
  let B : ℕ := (G + 2).factorial + 2
  have hcomp : ∀ t : ℕ, t ≤ G → ¬ (B + t).Prime := by
    intro t ht hp
    have hd_le : t + 2 ≤ G + 2 := by omega
    have hd_dvd_fac : t + 2 ∣ (G + 2).factorial := Nat.dvd_factorial (by omega) hd_le
    have hd_dvd : t + 2 ∣ B + t := by
      have hEq : B + t = (G + 2).factorial + (t + 2) := by omega
      rw [hEq]
      exact dvd_add hd_dvd_fac dvd_rfl
    have hfac_pos : 0 < (G + 2).factorial := Nat.factorial_pos (G + 2)
    rcases hp.eq_one_or_self_of_dvd (t + 2) hd_dvd with h1 | h2 <;> omega
  let m : ℕ := Nat.count Nat.Prime B
  have h2ltB : 2 < B := by
    have hfac : 2 ≤ (G + 2).factorial := by
      have h1 : (2 : ℕ).factorial ≤ (G + 2).factorial := Nat.factorial_le (by omega)
      simpa using h1
    omega
  have hm1 : 1 ≤ m := by
    have h0 : Nat.count Nat.Prime 2 < Nat.count Nat.Prime B :=
      count_lt_of_prime_lt (by decide) h2ltB
    omega
  let k : ℕ := m - 1
  have hpk_prime : (Nat.nth Nat.Prime k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hpk1_prime : (Nat.nth Nat.Prime (k + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)
  have hpk_lt_B : Nat.nth Nat.Prime k < B := by
    have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
    by_contra hge
    push Not at hge
    have hmono : Nat.count Nat.Prime B ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime k) :=
      Nat.count_monotone Nat.Prime hge
    omega
  have hB_le_pk1 : B ≤ Nat.nth Nat.Prime (k + 1) := by
    by_contra hlt
    push Not at hlt
    have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 1)) < Nat.count Nat.Prime B :=
      count_lt_of_prime_lt hpk1_prime hlt
    have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 1)) = k + 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)
    omega
  have hpk1_gt : B + G < Nat.nth Nat.Prime (k + 1) := by
    by_contra hle
    push Not at hle
    have ht : Nat.nth Nat.Prime (k + 1) - B ≤ G := by omega
    have heq : B + (Nat.nth Nat.Prime (k + 1) - B) = Nat.nth Nat.Prime (k + 1) := by omega
    have hnp := hcomp (Nat.nth Nat.Prime (k + 1) - B) ht
    rw [heq] at hnp
    exact hnp hpk1_prime
  refine ⟨k, ?_⟩
  unfold gap
  omega

/-- Unconditional infinitude of record prime-gap indices `{k : ℕ | IsRecord k}`. -/
theorem infinite_isRecord : Set.Infinite {k : ℕ | IsRecord k} := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M : ℕ := (Finset.range (N + 1)).sup gap
  have hex : ∃ k : ℕ, M < gap k := exists_gap_gt M
  let k₀ : ℕ := Nat.find hex
  have hk₀_gt_M : M < gap k₀ := Nat.find_spec hex
  have hk₀_gt_N : N < k₀ := by
    by_contra hle
    push Not at hle
    have hmem : k₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hleM : gap k₀ ≤ M := Finset.le_sup hmem
    omega
  refine ⟨k₀, fun j hjk => ?_, hk₀_gt_N⟩
  have hjle : gap j ≤ M := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex hjk hgt
  omega

/-- Strict monotonicity of `Nat.nth IsRecord`. -/
theorem strictMono_nth_isRecord : StrictMono (Nat.nth IsRecord) :=
  Nat.nth_strictMono infinite_isRecord

/-- Every `m : ℕ` satisfies `m ≤ Nat.nth IsRecord m`. -/
theorem le_nth_isRecord (m : ℕ) : m ≤ Nat.nth IsRecord m :=
  strictMono_nth_isRecord.id_le m

/-- Strict monotonicity of `a` on `n ≥ 1` and lower bound `n + 1 ≤ a n`. -/
theorem a_strictMono_and_bound :
    (∀ m n : ℕ, 1 ≤ m → m < n → a m < a n) ∧ (∀ n : ℕ, 1 ≤ n → n + 1 ≤ a n) := by
  constructor
  · intro m n hm hmn
    unfold a
    have hlt : Nat.nth IsRecord (m - 1) < Nat.nth IsRecord (n - 1) :=
      strictMono_nth_isRecord (by omega)
    omega
  · intro n hn
    unfold a
    have hle := le_nth_isRecord (n - 1)
    omega

/-- Monotone step recurrence for the record-gap counting function `R(X)`. -/
theorem recordCount_succ (X : ℕ) :
    open Classical in
    ((Finset.range (X + 1)).filter IsRecord).card =
      ((Finset.range X).filter IsRecord).card + (if IsRecord X then 1 else 0) := by
  classical
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- Exact Galois-inversion identity at `Nat.nth IsRecord m`: `R(Nat.nth IsRecord m) = m`. -/
theorem recordCount_nth_isRecord (m : ℕ) :
    open Classical in
    ((Finset.range (Nat.nth IsRecord m)).filter IsRecord).card = m := by
  classical
  rw [← Nat.count_eq_card_filter_range]
  exact Nat.count_nth_of_infinite infinite_isRecord m

/-- Exact Galois-inversion identity at `Nat.nth IsRecord m + 1`:
`R(Nat.nth IsRecord m + 1) = m + 1`. -/
theorem recordCount_nth_isRecord_succ (m : ℕ) :
    open Classical in
    ((Finset.range (Nat.nth IsRecord m + 1)).filter IsRecord).card = m + 1 := by
  classical
  rw [recordCount_succ, recordCount_nth_isRecord]
  have hrec : IsRecord (Nat.nth IsRecord m) := Nat.nth_mem_of_infinite infinite_isRecord m
  simp [hrec]

private def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n &&
    ([2, 3, 5, 7, 11] : List ℕ).all (fun d => Nat.ble n d || !(Nat.beq (n % d) 0))

private lemma prime_le_12_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 12) :
    p ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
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

private lemma isPrimeB_iff {n : ℕ} (hn : n < 169) : n.Prime ↔ isPrimeB n = true := by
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
    have hmf12 : n.minFac ≤ 12 := by nlinarith
    have hmflt : n.minFac < n := by nlinarith
    rcases hdiv n.minFac (prime_le_12_mem hmf_p hmf12) with hge | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def primeTbl : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
    83, 89, 97, 101, 103, 107, 109, 113, 127]

private lemma card_filter_range_eq_list_length (m : ℕ) (p : ℕ → Bool) :
    ((Finset.range m).filter (fun x => p x = true)).card = ((List.range m).filter p).length := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ,
      List.filter_append, List.length_append]
    cases hpk : p k with
    | true =>
      have hnot : k ∉ (Finset.range k).filter (fun x => p x = true) := by simp
      have h1 : ([k].filter p).length = 1 := by simp [hpk]
      rw [if_pos rfl, Finset.card_insert_of_notMem hnot, ih, h1]
    | false =>
      have h0 : ([k].filter p).length = 0 := by simp [hpk]
      rw [if_neg Bool.false_ne_true, ih, h0, add_zero]

private lemma primeTbl_cert :
    (List.range 31).all (fun k =>
      let pk := primeTbl.getD k 0
      Nat.ble (pk + 1) 169 && isPrimeB pk &&
        Nat.beq ((List.range pk).filter isPrimeB).length k) = true := by
  decide

private lemma nth_prime_eq_tbl {k : ℕ} (hk : k < 31) :
    Nat.nth Nat.Prime k = primeTbl.getD k 0 := by
  have hall := List.all_eq_true.mp primeTbl_cert k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hall
  have hlt169 : primeTbl.getD k 0 < 169 := by omega
  have hp : (primeTbl.getD k 0).Prime := (isPrimeB_iff hlt169).mpr hall.1.2
  have hcnt : Nat.count Nat.Prime (primeTbl.getD k 0) = k := by
    calc
      Nat.count Nat.Prime (primeTbl.getD k 0) =
          ((Finset.range (primeTbl.getD k 0)).filter Nat.Prime).card :=
        Nat.count_eq_card_filter_range _ _
      _ = ((Finset.range (primeTbl.getD k 0)).filter (fun x => isPrimeB x = true)).card := by
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        exact and_congr_right (fun hx => isPrimeB_iff (by omega))
      _ = ((List.range (primeTbl.getD k 0)).filter isPrimeB).length :=
        card_filter_range_eq_list_length _ _
      _ = k := hall.2
  have hnth := Nat.nth_count hp
  rwa [hcnt] at hnth

private lemma gap_eq_tbl {k : ℕ} (hk : k < 30) :
    gap k = primeTbl.getD (k + 1) 0 - primeTbl.getD k 0 := by
  unfold gap
  rw [nth_prime_eq_tbl (by omega), nth_prime_eq_tbl (by omega)]

private def tblGap (k : ℕ) : ℕ :=
  primeTbl.getD (k + 1) 0 - primeTbl.getD k 0

private lemma tblGap_isRecord_cert :
    ∀ k ∈ Finset.range 30,
      (∀ j ∈ Finset.range k, tblGap j < tblGap k) ↔
        k ∈ ({0, 1, 3, 8, 23, 29} : Finset ℕ) := by
  decide

private lemma isRecord_lt_30_iff {k : ℕ} (hk : k < 30) :
    IsRecord k ↔ k ∈ ({0, 1, 3, 8, 23, 29} : Finset ℕ) := by
  have hiff : IsRecord k ↔ ∀ j ∈ Finset.range k, tblGap j < tblGap k := by
    constructor
    · intro h j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hgj := gap_eq_tbl (by omega : j < 30)
      have hgk := gap_eq_tbl hk
      have := h j hjk
      unfold tblGap
      omega
    · intro h j hjk
      have hgj := gap_eq_tbl (by omega : j < 30)
      have hgk := gap_eq_tbl hk
      have := h j (Finset.mem_range.mpr hjk)
      unfold tblGap at this
      omega
  exact hiff.trans (tblGap_isRecord_cert k (Finset.mem_range.mpr hk))

private lemma nth_isRecord_cert (m k : ℕ) (hk : k < 30)
    (hmem : k ∈ ({0, 1, 3, 8, 23, 29} : Finset ℕ))
    (hcnt : ((Finset.range k).filter
      (fun j => j ∈ ({0, 1, 3, 8, 23, 29} : Finset ℕ))).card = m) :
    Nat.nth IsRecord m = k := by
  classical
  have hrec : IsRecord k := (isRecord_lt_30_iff hk).mpr hmem
  have hcount : Nat.count IsRecord k = m := by
    rw [Nat.count_eq_card_filter_range, ← hcnt]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right (fun hjk => isRecord_lt_30_iff (by omega))
  rw [← hcount]
  exact Nat.nth_count hrec

/-- Pure-kernel certification of the first six values of OEIS A107578:
`a 1..6 = [2, 3, 5, 10, 25, 31]`. -/
theorem a_first_six :
    a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 10 ∧ a 5 = 25 ∧ a 6 = 31 := by
  have r0 : Nat.nth IsRecord 0 = 0 := nth_isRecord_cert 0 0 (by omega) (by decide) (by decide)
  have r1 : Nat.nth IsRecord 1 = 1 := nth_isRecord_cert 1 1 (by omega) (by decide) (by decide)
  have r2 : Nat.nth IsRecord 2 = 3 := nth_isRecord_cert 2 3 (by omega) (by decide) (by decide)
  have r3 : Nat.nth IsRecord 3 = 8 := nth_isRecord_cert 3 8 (by omega) (by decide) (by decide)
  have r4 : Nat.nth IsRecord 4 = 23 := nth_isRecord_cert 4 23 (by omega) (by decide) (by decide)
  have r5 : Nat.nth IsRecord 5 = 29 := nth_isRecord_cert 5 29 (by omega) (by decide) (by decide)
  unfold a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [r0, r1, r2, r3, r4, r5]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  linarith

private lemma log_add_two_le_log_add_one {r : ℕ} (hr : 2 ≤ r) :
    Real.log ((r + 2 : ℕ) : ℝ) ≤ Real.log (r : ℝ) + 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hle : ((r + 2 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
    have : r + 2 ≤ 2 * r := by omega
    exact_mod_cast this
  calc
    Real.log ((r + 2 : ℕ) : ℝ) ≤ Real.log (2 * (r : ℝ)) :=
      Real.log_le_log (by positivity) hle
    _ = Real.log 2 + Real.log (r : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hr_pos)
    _ ≤ Real.log (r : ℝ) + 1 := by linarith [log_two_lt_one]

/-- Exact Dual Counting-to-Index Asymptotic Inversion Theorem: the two-sided counting bounds
`H1` and `H2` imply `Real.log (a n) / (n / 2) → 1`. -/
theorem tendsto_log_a_div_half (h1 : H1) (h2 : H2) :
    Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / ((n : ℝ) / 2)) Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set δ₀ : ℝ := min δ (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hε₁_pos : 0 < δ₀ / 2 := by linarith
  have hε₂_pos : 0 < δ₀ / 4 := by linarith
  rcases Filter.eventually_atTop.mp (h1 (δ₀ / 2) hε₁_pos) with ⟨X₁, hX₁⟩
  rcases Filter.eventually_atTop.mp (h2 (δ₀ / 4) hε₂_pos) with ⟨X₂, hX₂⟩
  set N₃ : ℕ := ⌈8 / δ₀⌉₊ + 1
  set N : ℕ := max (max (X₁ + 3) (X₂ + 3)) (max 10 N₃)
  refine ⟨N, fun n hn => ?_⟩
  have hn_X1 : X₁ + 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_X2 : X₂ + 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_10 : 10 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_N3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set r : ℕ := Nat.nth IsRecord (n - 1)
  have hr_ge : n - 1 ≤ r := le_nth_isRecord (n - 1)
  have hr_ge2 : 2 ≤ r := by omega
  have ha_eq : a n = r + 2 := rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := by linarith
  -- Lower bound via H1 at X = r + 1
  have hX1_le : X₁ ≤ r + 1 := by omega
  have h1_eval := hX₁ (r + 1) hX1_le
  have hR_succ : ((Finset.range (r + 1)).filter IsRecord).card = n := by
    have := recordCount_nth_isRecord_succ (n - 1)
    have hn1 : n - 1 + 1 = n := by omega
    simpa [r, hn1] using this
  rw [hR_succ] at h1_eval
  have hlog_mono : Real.log ((r + 1 : ℕ) : ℝ) ≤ Real.log (a n : ℝ) := by
    rw [ha_eq]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (by omega : r + 1 ≤ r + 2)
  have h2e1_pos : (0 : ℝ) < 2 + δ₀ / 2 := by linarith
  have hlower_raw : (n : ℝ) ≤ (2 + δ₀ / 2) * Real.log (a n : ℝ) :=
    le_trans h1_eval (mul_le_mul_of_nonneg_left hlog_mono (le_of_lt h2e1_pos))
  have hlower : 1 - δ₀ < Real.log (a n : ℝ) / ((n : ℝ) / 2) := by
    rw [lt_div_iff₀ hhalf_pos]
    have hcoeff : (2 + δ₀ / 2) * (1 - δ₀) < 2 := by nlinarith
    have hprod : (2 + δ₀ / 2) * ((1 - δ₀) * ((n : ℝ) / 2)) < (n : ℝ) := by
      have heq : (2 + δ₀ / 2) * ((1 - δ₀) * ((n : ℝ) / 2)) =
          ((2 + δ₀ / 2) * (1 - δ₀)) * ((n : ℝ) / 2) := by ring
      rw [heq]
      nlinarith
    nlinarith
  -- Upper bound via H2 at X = r
  have hX2_le : X₂ ≤ r := by omega
  have h2_eval := hX₂ r hX2_le
  have hR_at : ((Finset.range r).filter IsRecord).card = n - 1 :=
    recordCount_nth_isRecord (n - 1)
  rw [hR_at] at h2_eval
  have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.sub_le n 1)
  have h2e2_pos : (0 : ℝ) < 2 - δ₀ / 4 := by linarith
  have hlog_r_le : (2 - δ₀ / 4) * Real.log (r : ℝ) ≤ (n : ℝ) := le_trans h2_eval hnm1_le
  have hlog_a_le : Real.log (a n : ℝ) ≤ Real.log (r : ℝ) + 1 := by
    rw [ha_eq]
    exact log_add_two_le_log_add_one hr_ge2
  have hn_gt_8d : 8 / δ₀ < (n : ℝ) := by
    have hceil : 8 / δ₀ ≤ (⌈8 / δ₀⌉₊ : ℝ) := Nat.le_ceil (8 / δ₀)
    have hn_r : ((⌈8 / δ₀⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_N3
    push_cast at hn_r
    linarith
  have h2_div_n : 2 < (δ₀ / 4) * (n : ℝ) := by
    have hmul : 8 < (n : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hn_gt_8d
    linarith
  have hupper : Real.log (a n : ℝ) / ((n : ℝ) / 2) < 1 + δ₀ := by
    rw [div_lt_iff₀ hhalf_pos]
    have hcoeff : 2 < (2 - δ₀ / 4) * (1 + δ₀ / 2) := by nlinarith
    have hbound1 : (2 - δ₀ / 4) * (Real.log (r : ℝ) + 1) ≤ (n : ℝ) + 2 := by linarith
    have hbound2 : (n : ℝ) + 2 < (2 - δ₀ / 4) * ((1 + δ₀) * ((n : ℝ) / 2)) := by
      have heq : (2 - δ₀ / 4) * ((1 + δ₀) * ((n : ℝ) / 2)) =
          ((2 - δ₀ / 4) * (1 + δ₀)) * ((n : ℝ) / 2) := by ring
      rw [heq]
      have hcoeff2 : 2 + δ₀ / 2 < (2 - δ₀ / 4) * (1 + δ₀) := by nlinarith
      nlinarith
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

/-- Main reduction theorem for `oeis-a107578`: the dual record-gap counting bounds `H1` and `H2`
jointly imply Kourbatov's asymptotic law `Real.log (a n) ~ n / 2`. -/
theorem main : H1 → H2 → (
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n)) (fun n : ℕ => (n : ℝ) / 2)) := by
  intro h1 h2
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact tendsto_log_a_div_half h1 h2
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith

end OMA.R_oeis_a107578_R1
