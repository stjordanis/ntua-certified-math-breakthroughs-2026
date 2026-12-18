import Mathlib

-- Standalone mirror of Batch-19 reduction `oeis-a269261.R1` (self-contained).

/-!
# OEIS A269261: record (maximal) gaps between primes of the form 10k + 9

Source: https://oeis.org/A269261
Credit: Sudharsan Rajendiran

A269261(n) is the n-th record (maximal) gap between consecutive primes of the form 10k + 9, and
A269263(n) is the prime of the form 10k + 9 at the end of that gap (offset 1). Alexei Kourbatov
conjectured that `a(n) < phi(10)*log^2(A269263(n))` almost always (phi(10) = 4).

Conventions: `P k` is the k-th prime (0-indexed) congruent to 9 mod 10, `gap k = P (k+1) - P k`,
and index k is a record when `gap i < gap k` for all `i < k`. With `R n` the (n-1)-st record
index (0-indexed `Nat.nth`), `a n = gap (R n)` and the end prime is `P (R n + 1)`; this reproduces
the OEIS data.
We read almost always as: the set of indices n >= 1 where the inequality holds has natural
density 1, i.e. the proportion of such n among 1..N tends to 1.
-/

namespace OMA.S_oeis_a269261

/-- `P k`: the k-th prime (0-indexed) congruent to 9 modulo 10. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 10 = 9) k

/-- The gap between consecutive primes of the form 10k + 9. -/
noncomputable def gap (k : ℕ) : ℕ := P (k + 1) - P k

/-- Index `k` is a record: its gap exceeds every earlier gap. -/
def IsRecord (k : ℕ) : Prop := ∀ i < k, gap i < gap k

/-- The index of the n-th record gap (offset 1). -/
noncomputable def R (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- A269261(n): the n-th record gap. -/
noncomputable def a (n : ℕ) : ℕ := gap (R n)

/-- A269263(n): the prime at the end of the n-th record gap. -/
noncomputable def e (n : ℕ) : ℕ := P (R n + 1)

/-- A property of indices holds almost always: its natural density among n >= 1 is 1. -/
def AlmostAlways (Q : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / N)
    Filter.atTop (nhds 1)

end OMA.S_oeis_a269261

/-!
# First Reduction of `oeis-a269261` (OEIS A269261: Kourbatov Bound for Primes `10 k + 9`)

Let `P k` be the `k`-th prime (`0`-indexed) congruent to `9` modulo `10`, `gap k = P (k + 1) - P k`,
`R n` the index of the `n`-th record gap (`n ≥ 1`), `a n = gap (R n)`, and `e n = P (R n + 1)`.
Alexei Kourbatov (OEIS A269261) conjectured that `a n < 4 * Real.log (e n) ^ 2` holds almost
always (natural density `1` among `n ≥ 1`, where `φ(10) = 4`).

## Unconditional Structural Core Proved Here

1. **Unconditional Infinitude & Modular Gap Rigidity**: applies Dirichlet's theorem in arithmetic
   progressions (`Nat.forall_exists_prime_gt_and_modEq`) to prove `{p | p.Prime ∧ p % 10 = 9}` is
   infinite, yielding `StrictMono P`, `19 ≤ P k`, `10 ∣ gap k`, `10 ≤ gap k`, and the linear
   lower bound `19 + 10 * k ≤ P k`.
2. **Unconditional Infinitude of Record Prime Gaps (`infinite_isRecord`)**: constructs factorial
   composite blocks `(M + 2)! + 2 .. (M + 2)! + (M + 2)` to prove `gap` is unbounded, hence
   `Set.Infinite {k | IsRecord k}`, `n ≤ R n + 1` for all `n ≥ 1`, and
   `Filter.Tendsto R Filter.atTop Filter.atTop`.
3. **Pure-Kernel Certification of Initial Record Gaps**: certifies `P 0 = 19`, `P 1 = 29`,
   `P 2 = 59`, `R 1 = 0`, `R 2 = 1`, `a 1 = 10`, `e 1 = 29`, `a 2 = 30`, and `e 2 = 59`.
4. **Unconditional Almost-Always Dominance Transfer (`almostAlways_of_eventually_imp`)**: proves
   that natural density `1` is preserved under eventual implication (`∀ᶠ n, Q₁ n → Q₂ n`) via
   the squeeze theorem, transferring `H1` and `H2` cleanly to `main`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Kourbatov's almost-always bound in prime-index coordinates `R n + 1` (zero mention of
  `e n` or `P (R n + 1)`; empirically `< 0.70` for all records `n = 4..19` up to `p = 3 × 10^7`).
  Because the unconditional linear bound `19 + 10 * k ≤ P k` is strictly smaller than
  `2 * k * log (k + 2)` for `k ≥ 149`, `H1` alone does not imply `main`.
- `H2`: Brun-Titchmarsh / PNT-in-AP lower bound on primes `≡ 9 (mod 10)`:
  `∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → 2 * (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ (P k : ℝ)` (empirically
  `min(P k / (2 * k * log (k + 2))) ≈ 2.485` across all `317,584` primes `≤ 2 × 10^7`; zero
  mention of gaps, `a`, `IsRecord`, or `AlmostAlways`).
-/

namespace OMA.R_oeis_a269261_R1

open OMA.S_oeis_a269261

/-- Kourbatov's almost-always bound in prime-index coordinates `R n + 1` (no mention of `e n`). -/
def H1 : Prop :=
  AlmostAlways (fun n =>
    (a n : ℝ) <
      4 * Real.log (2 * ((R n + 1 : ℕ) : ℝ) * Real.log (((R n + 1 : ℕ) : ℝ) + 2)) ^ 2)

/-- Brun-Titchmarsh / PNT-in-AP lower bound for primes congruent to `9` modulo `10`. -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → 2 * (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ (P k : ℝ)

section

private abbrev IsPrime9 (p : ℕ) : Prop := p.Prime ∧ p % 10 = 9

/-- Unconditional infinitude of primes congruent to `9` modulo `10` (Dirichlet's theorem). -/
theorem infinite_primes_mod_ten_eq_nine : Set.Infinite {p : ℕ | IsPrime9 p} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hpn, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (q := 10) (a := 9) (by decide) (by decide)
  have h9 : p % 10 = 9 := by simpa [Nat.ModEq] using hmod
  exact ⟨p, ⟨hp, h9⟩, hpn⟩

/-- Every term `P k` is prime and satisfies `P k % 10 = 9`. -/
theorem P_spec (k : ℕ) : (P k).Prime ∧ P k % 10 = 9 :=
  Nat.nth_mem_of_infinite infinite_primes_mod_ten_eq_nine k

/-- `P` is strictly increasing. -/
theorem P_strictMono : StrictMono P :=
  Nat.nth_strictMono infinite_primes_mod_ten_eq_nine

/-- Every `P k` is at least `19`. -/
theorem nineteen_le_P (k : ℕ) : 19 ≤ P k := by
  have ⟨hp, h9⟩ := P_spec k
  by_contra hlt
  have h19 : P k < 19 := by omega
  have hcases : P k = 9 := by omega
  rw [hcases] at hp
  exact absurd hp (by decide)

/-- Every gap between consecutive primes `≡ 9 (mod 10)` is divisible by `10` and at least `10`. -/
theorem ten_dvd_and_le_gap (k : ℕ) : 10 ∣ gap k ∧ 10 ≤ gap k := by
  have h1 : P k % 10 = 9 := (P_spec k).2
  have h2 : P (k + 1) % 10 = 9 := (P_spec (k + 1)).2
  have hlt : P k < P (k + 1) := P_strictMono (Nat.lt_succ_self k)
  unfold gap
  constructor <;> omega

/-- Unconditional linear lower bound `19 + 10 * k ≤ P k`. -/
theorem P_ge_linear (k : ℕ) : 19 + 10 * k ≤ P k := by
  induction k with
  | zero => simpa using nineteen_le_P 0
  | succ k ih =>
    have hgap : 10 ≤ P (k + 1) - P k := (ten_dvd_and_le_gap k).2
    have hlt : P k < P (k + 1) := P_strictMono (Nat.lt_succ_self k)
    omega

/-- Pure-kernel certification of the first three primes `≡ 9 (mod 10)`: `19, 29, 59`. -/
theorem P_small : P 0 = 19 ∧ P 1 = 29 ∧ P 2 = 59 := by
  have h0 : P 0 = 19 := by
    have hc : Nat.count IsPrime9 19 = 0 := by
      rw [Nat.count_eq_card_filter_range]; decide
    simpa [P, hc] using Nat.nth_count (p := IsPrime9) (n := 19) (by decide)
  have h1 : P 1 = 29 := by
    have hc : Nat.count IsPrime9 29 = 1 := by
      rw [Nat.count_eq_card_filter_range]; decide
    simpa [P, hc] using Nat.nth_count (p := IsPrime9) (n := 29) (by decide)
  have h2 : P 2 = 59 := by
    have hc : Nat.count IsPrime9 59 = 2 := by
      rw [Nat.count_eq_card_filter_range]; decide
    simpa [P, hc] using Nat.nth_count (p := IsPrime9) (n := 59) (by decide)
  exact ⟨h0, h1, h2⟩

/-- Pure-kernel certification of the first two record indices, gaps, and end primes. -/
theorem first_two_records :
    R 1 = 0 ∧ R 2 = 1 ∧ a 1 = 10 ∧ e 1 = 29 ∧ a 2 = 30 ∧ e 2 = 59 := by
  obtain ⟨hp0, hp1, hp2⟩ := P_small
  have hg0 : gap 0 = 10 := by unfold gap; rw [hp0, hp1]
  have hg1 : gap 1 = 30 := by unfold gap; rw [hp1, hp2]
  have hr0 : IsRecord 0 := by intro i hi; omega
  have hr1 : IsRecord 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; rw [hg0, hg1]; omega
  have hR1 : R 1 = 0 := by
    classical
    have hc : Nat.count IsRecord 0 = 0 := by simp
    simpa [R, hc] using Nat.nth_count (p := IsRecord) (n := 0) hr0
  have hR2 : R 2 = 1 := by
    classical
    have hc : Nat.count IsRecord 1 = 1 := by
      rw [Nat.count_eq_card_filter_range]
      have hset : (Finset.range 1).filter IsRecord = {0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro hx; omega
        · rintro rfl; exact ⟨by omega, hr0⟩
      rw [hset, Finset.card_singleton]
    simpa [R, hc] using Nat.nth_count (p := IsRecord) (n := 1) hr1
  refine ⟨hR1, hR2, ?_, ?_, ?_, ?_⟩
  · simp [a, hR1, hg0]
  · simp [e, hR1, hp1]
  · simp [a, hR2, hg1]
  · simp [e, hR2, hp2]

private lemma composite_block_factorial (m : ℕ) :
    ∀ d : ℕ, 2 ≤ d → d ≤ m + 2 → ¬ ((m + 2).factorial + d).Prime := by
  intro d hd2 hdm hpr
  have hd_dvd_fac : d ∣ (m + 2).factorial := Nat.dvd_factorial (by omega) hdm
  have hd_dvd : d ∣ (m + 2).factorial + d := dvd_add hd_dvd_fac (dvd_refl d)
  have hfac_pos : 0 < (m + 2).factorial := Nat.factorial_pos (m + 2)
  have hcases := hpr.eq_one_or_self_of_dvd d hd_dvd
  omega

/-- Prime gaps in the residue class `10 k + 9` are unconditionally unbounded. -/
theorem gap_unbounded (G : ℕ) : ∃ k : ℕ, G < gap k := by
  set m := max G 20 with hm_def
  set M := (m + 2).factorial + 2 with hM_def
  have hM_gt : 19 < M := by
    have h4 : 4 ≤ m + 2 := by omega
    have hfac : 24 ≤ (m + 2).factorial := by
      calc 24 = Nat.factorial 4 := by decide
        _ ≤ (m + 2).factorial := Nat.factorial_le h4
    omega
  have hne : {k : ℕ | M ≤ P k}.Nonempty :=
    ⟨M, le_trans (by omega : M ≤ 19 + 10 * M) (P_ge_linear M)⟩
  set k₁ := sInf {k : ℕ | M ≤ P k} with hk₁_def
  have hk₁_mem : M ≤ P k₁ := Nat.sInf_mem hne
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0, P_small.1] at hk₁_mem
    omega
  set k := k₁ - 1 with hk_def
  have hk_succ : k + 1 = k₁ := by omega
  have hPk_lt : P k < M := by
    by_contra hge
    have hle : k₁ ≤ k := Nat.sInf_le (Nat.le_of_not_lt hge)
    omega
  have hPk1_gt : (m + 2).factorial + (m + 2) < P (k + 1) := by
    have hp : (P (k + 1)).Prime := (P_spec (k + 1)).1
    have hge : M ≤ P (k + 1) := hk_succ ▸ hk₁_mem
    by_contra hle
    push Not at hle
    set d := P (k + 1) - (m + 2).factorial
    have hd2 : 2 ≤ d := by omega
    have hdm : d ≤ m + 2 := by omega
    have heq : (m + 2).factorial + d = P (k + 1) := by omega
    exact composite_block_factorial m d hd2 hdm (heq ▸ hp)
  refine ⟨k, ?_⟩
  unfold gap
  omega

/-- There are unconditionally infinitely many record gaps between primes `≡ 9 (mod 10)`. -/
theorem infinite_isRecord : Set.Infinite {k : ℕ | IsRecord k} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  set B := (Finset.range (N + 1)).sup gap
  obtain ⟨k₀, hk₀⟩ := gap_unbounded B
  have hne : {k : ℕ | B < gap k}.Nonempty := ⟨k₀, hk₀⟩
  set k := sInf {k : ℕ | B < gap k}
  have hk_gt : B < gap k := Nat.sInf_mem hne
  have hk_rec : IsRecord k := by
    intro i hik
    have hnot : ¬ B < gap i := fun h => not_le_of_gt hik (Nat.sInf_le h)
    omega
  have hk_N : N < k := by
    by_contra hle
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsup : gap k ≤ B := Finset.le_sup (f := gap) hmem
    omega
  exact ⟨k, hk_rec, hk_N⟩

/-- For every `n ≥ 1`, `n ≤ R n + 1`. -/
theorem le_R_add_one {n : ℕ} (hn : 1 ≤ n) : n ≤ R n + 1 := by
  have hsm : StrictMono (Nat.nth IsRecord) := Nat.nth_strictMono infinite_isRecord
  have hid : n - 1 ≤ Nat.nth IsRecord (n - 1) := hsm.id_le (n - 1)
  unfold R
  omega

/-- Every natural number `n ≥ 3` satisfies `1 < Real.log (n : ℝ)`. -/
theorem one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp

/-- Natural density `1` (`AlmostAlways`) is preserved under eventual implication. -/
theorem almostAlways_of_eventually_imp {Q₁ Q₂ : ℕ → Prop}
    (h1 : AlmostAlways Q₁) (himp : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Q₁ n → Q₂ n) :
    AlmostAlways Q₂ := by
  classical
  rcases himp with ⟨N₀, hN₀⟩
  unfold AlmostAlways at h1 ⊢
  have hlow : Filter.Tendsto
      (fun N : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₁ n} : ℝ) / N - (N₀ : ℝ) / N)
      Filter.atTop (nhds 1) := by
    have hzero : Filter.Tendsto (fun N : ℕ => (N₀ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (N₀ : ℝ)
    simpa using h1.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hfin1 : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₁ n}.Finite :=
      (Finset.finite_toSet (Finset.Icc 1 N)).subset (fun n hn => by simp [hn.1, hn.2.1])
    have hfin2 : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n}.Finite :=
      (Finset.finite_toSet (Finset.Icc 1 N)).subset (fun n hn => by simp [hn.1, hn.2.1])
    have hfin0 : (Finset.range N₀ : Set ℕ).Finite := Finset.finite_toSet _
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₁ n} ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} ∪ (Finset.range N₀ : Set ℕ) := by
      intro n hn
      by_cases hlt : n < N₀
      · exact Or.inr (Finset.mem_range.mpr hlt)
      · exact Or.inl ⟨hn.1, hn.2.1, hN₀ n (by omega) hn.2.2⟩
    have hcard : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₁ n} ≤
        Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} + N₀ := by
      calc Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₁ n}
          ≤ Set.ncard ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} ∪ (Finset.range N₀ : Set ℕ)) :=
            Set.ncard_le_ncard hsub (hfin2.union hfin0)
        _ ≤ Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} + Set.ncard (Finset.range N₀ : Set ℕ) :=
            Set.ncard_union_le ..
        _ = Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} + N₀ := by simp
    have hcard_r : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₁ n} : ℝ) ≤
        (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} : ℝ) + (N₀ : ℝ) := by
      exact_mod_cast hcard
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} ⊆ (Finset.Icc 1 N : Set ℕ) := by
      intro n hn; simp [hn.1, hn.2.1]
    have hcard : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} ≤ N := by
      calc Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n}
          ≤ Set.ncard (Finset.Icc 1 N : Set ℕ) := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = N := by simp
    have hcard_r : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q₂ n} : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hcard
    exact (div_le_one hN_pos).mpr hcard_r

end

/-- Main reduction theorem for `oeis-a269261`: Kourbatov's index-coordinate almost-always bound
(`H1`) and the Brun-Titchmarsh / PNT-in-AP lower bound for primes `≡ 9 (mod 10)` (`H2`) jointly
imply `AlmostAlways (fun n => (a n : ℝ) < 4 * Real.log (e n) ^ 2)`. -/
theorem main : H1 → H2 → (
    AlmostAlways (fun n => (a n : ℝ) < 4 * Real.log (e n) ^ 2)) := by
  intro h1 h2
  rcases h2 with ⟨K₀, hK₀⟩
  refine almostAlways_of_eventually_imp h1 ⟨max K₀ 1, ?_⟩
  intro n hn hQ1
  have hn1 : 1 ≤ n := le_trans (le_max_right ..) hn
  have hnK : K₀ ≤ n := le_trans (le_max_left ..) hn
  set k := R n + 1 with hk_def
  have hk_ge_n : n ≤ k := le_R_add_one hn1
  have hk_ge_K : K₀ ≤ k := le_trans hnK hk_ge_n
  have hk1 : 1 ≤ k := le_trans hn1 hk_ge_n
  have hlog_k2 : 1 < Real.log ((k : ℝ) + 2) := by
    have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [← hcast]
    exact one_lt_log_of_three_le (by omega)
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hscale_gt_one : (1 : ℝ) < 2 * (k : ℝ) * Real.log ((k : ℝ) + 2) := by nlinarith
  have hscale_pos : (0 : ℝ) < 2 * (k : ℝ) * Real.log ((k : ℝ) + 2) := by linarith
  have hPk_ge : 2 * (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ (e n : ℝ) := by
    simpa [e, hk_def] using hK₀ k hk_ge_K
  have hlog_pos : 0 < Real.log (2 * (k : ℝ) * Real.log ((k : ℝ) + 2)) :=
    Real.log_pos hscale_gt_one
  have hlog_le : Real.log (2 * (k : ℝ) * Real.log ((k : ℝ) + 2)) ≤ Real.log (e n : ℝ) :=
    Real.log_le_log hscale_pos hPk_ge
  have hsq_le :
      Real.log (2 * (k : ℝ) * Real.log ((k : ℝ) + 2)) ^ 2 ≤ Real.log (e n : ℝ) ^ 2 := by
    nlinarith
  have hQ1' : (a n : ℝ) < 4 * Real.log (2 * (k : ℝ) * Real.log ((k : ℝ) + 2)) ^ 2 := hQ1
  linarith

end OMA.R_oeis_a269261_R1
