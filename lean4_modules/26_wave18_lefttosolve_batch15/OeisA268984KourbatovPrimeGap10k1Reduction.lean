import Mathlib

-- Standalone mirror of Batch-15 reduction `oeis-a268984.R1` (self-contained).

/-!
# OEIS A268984: record (maximal) gaps between primes of the form 10k + 1

Source: https://oeis.org/A268984
Credit: Sudharsan Rajendiran

A268984(n) is the n-th record (maximal) gap between consecutive primes of the form 10k + 1, and
A268986(n) is the prime of the form 10k + 1 at the end of that gap (offset 1). Alexei Kourbatov
conjectured that `a(n) < phi(10)*log^2(A268986(n))` almost always (phi(10) = 4).

Conventions: `P k` is the k-th prime (0-indexed) congruent to 1 mod 10, `gap k = P (k+1) - P k`,
and index k is a record when `gap i < gap k` for all `i < k`. With `R n` the (n-1)-st record
index (0-indexed `Nat.nth`), `a n = gap (R n)` and the end prime is `P (R n + 1)`; this reproduces
the OEIS data.
We read almost always as: the set of indices n >= 1 where the inequality holds has natural
density 1, i.e. the proportion of such n among 1..N tends to 1.
-/

namespace OMA.S_oeis_a268984

/-- `P k`: the k-th prime (0-indexed) congruent to 1 modulo 10. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 10 = 1) k

/-- The gap between consecutive primes of the form 10k + 1. -/
noncomputable def gap (k : ℕ) : ℕ := P (k + 1) - P k

/-- Index `k` is a record: its gap exceeds every earlier gap. -/
def IsRecord (k : ℕ) : Prop := ∀ i < k, gap i < gap k

/-- The index of the n-th record gap (offset 1). -/
noncomputable def R (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- A268984(n): the n-th record gap. -/
noncomputable def a (n : ℕ) : ℕ := gap (R n)

/-- A268986(n): the prime at the end of the n-th record gap. -/
noncomputable def e (n : ℕ) : ℕ := P (R n + 1)

/-- A property of indices holds almost always: its natural density among n >= 1 is 1. -/
def AlmostAlways (Q : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / N)
    Filter.atTop (nhds 1)

end OMA.S_oeis_a268984

/-!
# First Reduction of `oeis-a268984` (OEIS A268984: Record Gaps Between Primes `10k + 1`)

OEIS A268984 lists the `n`-th record (maximal) gap `a n = gap (R n)` between consecutive primes
`P k` congruent to `1 (mod 10)`, with end prime `e n = P (R n + 1)` (A268986). Alexei Kourbatov
conjectured that `a n < φ(10) * log(e n) ^ 2 = 4 * log(e n) ^ 2` holds almost always (natural
density `1` among `n ≥ 1`).

## Unconditional Structural Core Proved Here

1. **Cyclotomic/Dirichlet Infinitude of Primes `≡ 1 (mod 10)`**: proves
   `{p : ℕ | p.Prime ∧ p % 10 = 1}.Infinite` via `Nat.infinite_setOfPred_prime_modEq_one`,
   yielding `StrictMono P`, `(P k).Prime`, `P k % 10 = 1`, `10 ∣ gap k`, and `10 ≤ gap k`.
2. **Factorial Composite-Run Gap Unboundedness**: proves `∀ M : ℕ, ∃ k : ℕ, M ≤ gap k` using
   the consecutive composite block `(M + 5)! + 2, ..., (M + 5)! + (M + 5)`.
3. **Infinitude & Strict Monotonicity of Record Gaps**: proves `{k : ℕ | IsRecord k}.Infinite`,
   strict monotonicity of `R`, `a`, and `e` on `n ≥ 1`, and the index bound `n - 1 ≤ R n`.
4. **Pure-Kernel Certifications**: certifies exact initial primes
   `P 0..5 = [11, 31, 41, 61, 71, 101]`, gaps `gap 0 = 20`, `gap 4 = 30`, and records
   `R 1 = 0`, `R 2 = 4`, `a 1 = 20`, `a 2 = 30`, `e 1 = 31`, `e 2 = 101`.
5. **Explicit Log-Scale Bridging Lemma**: proves unconditionally from `H1` that for all
   `n ≥ max K₀ 3`, `0 < log (R n + 1) + log (log (R n + 1)) ≤ log (e n)`, hence
   `4 * (log (R n + 1) + log (log (R n + 1))) ^ 2 ≤ 4 * log (e n) ^ 2`.
6. **Density-1 Monotone Prefix Transfer Lemma**: proves unconditionally that `AlmostAlways Q`
   and `∃ N₀, ∀ n ≥ N₀, Q n → Q' n` imply `AlmostAlways Q'`.

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Weak Dirichlet-Chebyshev lower bound `∃ K₀, ∀ k ≥ K₀, k * log k ≤ P k` (since the prime
  number theorem in arithmetic progressions gives `P k ~ 4 * k * log k`, a factor of `4` larger).
  Controls only the prime-scale conversion from `R n + 1` to `e n = P (R n + 1)`; imposes no
  upper bound on gaps `a n`.
- `H2`: Almost-all Kourbatov-Cramér record-gap bound in record-index scale `R n + 1`:
  `AlmostAlways (fun n => a n < 4 * (log (R n + 1) + log (log (R n + 1))) ^ 2)`. Controls only
  record-gap growth in index scale; without `H1` it cannot be transferred to `4 * log (e n) ^ 2`.
-/

namespace OMA.R_oeis_a268984_R1

open OMA.S_oeis_a268984

/-- Weak Dirichlet-Chebyshev prime-scale lower bound for primes `≡ 1 (mod 10)`: eventually
`k * log k ≤ P k` (asymptotically `P k ~ 4 * k * log k`). -/
def H1 : Prop :=
  ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → (k : ℝ) * Real.log (k : ℝ) ≤ (P k : ℝ)

/-- Almost-all Kourbatov-Cramér record-gap bound in record-index scale `R n + 1`. -/
def H2 : Prop :=
  AlmostAlways (fun n =>
    (a n : ℝ) <
      4 * (Real.log ((R n + 1 : ℕ) : ℝ) + Real.log (Real.log ((R n + 1 : ℕ) : ℝ))) ^ 2)

section

/-- There are infinitely many primes congruent to `1 (mod 10)`. -/
theorem infinite_primes_mod_ten_eq_one :
    Set.Infinite {p : ℕ | p.Prime ∧ p % 10 = 1} := by
  have h := Nat.infinite_setOfPred_prime_modEq_one (by norm_num : (10 : ℕ) ≠ 0)
  have heq : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 10]} = {p : ℕ | p.Prime ∧ p % 10 = 1} := by
    ext p
    simp [Nat.ModEq]
  rwa [← heq]

/-- Every `P k` is a prime congruent to `1 (mod 10)`. -/
theorem P_spec (k : ℕ) : (P k).Prime ∧ P k % 10 = 1 :=
  Nat.nth_mem_of_infinite infinite_primes_mod_ten_eq_one k

/-- `P` is strictly increasing. -/
theorem P_strictMono : StrictMono P :=
  Nat.nth_strictMono infinite_primes_mod_ten_eq_one

/-- Every consecutive gap between primes `≡ 1 (mod 10)` is divisible by `10` and at least `10`. -/
theorem ten_dvd_gap_and_le (k : ℕ) : 10 ∣ gap k ∧ 10 ≤ gap k := by
  have hlt : P k < P (k + 1) := P_strictMono (Nat.lt_succ_self k)
  have h1 : P k % 10 = 1 := (P_spec k).2
  have h2 : P (k + 1) % 10 = 1 := (P_spec (k + 1)).2
  unfold gap
  constructor <;> omega

/-- Helper identifying `P k` via `Nat.count`. -/
private lemma P_eq_of_count {k p : ℕ} (hp : p.Prime) (hmod : p % 10 = 1)
    (hcnt : Nat.count (fun q => q.Prime ∧ q % 10 = 1) p = k) : P k = p := by
  unfold P
  rw [← hcnt, Nat.nth_count ⟨hp, hmod⟩]

/-- Invariance of `Nat.count` across an interval containing no witnesses. -/
private lemma count_eq_of_forall_not {q : ℕ → Prop} [DecidablePred q] {a b : ℕ}
    (hab : a ≤ b) (hno : ∀ k : ℕ, a ≤ k → k < b → ¬ q k) :
    Nat.count q b = Nat.count q a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, if_neg (hno (a + d) (by omega) (by omega))]
    exact ih (by omega) (fun k hk1 hk2 => hno k hk1 (by omega))

/-- Pure-kernel certifications of the first six primes `≡ 1 (mod 10)`. -/
theorem cert_small_P :
    P 0 = 11 ∧ P 1 = 31 ∧ P 2 = 41 ∧ P 3 = 61 ∧ P 4 = 71 ∧ P 5 = 101 := by
  have hcnt71 : Nat.count (fun q => q.Prime ∧ q % 10 = 1) 71 = 4 := by decide
  have hcnt72 : Nat.count (fun q => q.Prime ∧ q % 10 = 1) 72 = 5 := by
    rw [Nat.count_succ, if_pos (by decide : Nat.Prime 71 ∧ 71 % 10 = 1), hcnt71]
  have hcnt101 : Nat.count (fun q => q.Prime ∧ q % 10 = 1) 101 = 5 := by
    rw [← hcnt72]
    refine count_eq_of_forall_not (by omega : 72 ≤ 101) (fun k hk1 hk2 hk => ?_)
    have hcases : k = 81 ∨ k = 91 := by have := hk.2; omega
    rcases hcases with rfl | rfl
    · exact absurd hk.1 (by decide)
    · exact absurd hk.1 (by decide)
  refine ⟨P_eq_of_count (by decide) (by decide) (by decide),
    P_eq_of_count (by decide) (by decide) (by decide),
    P_eq_of_count (by decide) (by decide) (by decide),
    P_eq_of_count (by decide) (by decide) (by decide),
    P_eq_of_count (by decide) (by decide) hcnt71,
    P_eq_of_count (by decide) (by decide) hcnt101⟩

/-- Factorial composite-run gap unboundedness: gaps between primes `≡ 1 (mod 10)` are
arbitrarily large. -/
theorem gap_unbounded : ∀ M : ℕ, ∃ k : ℕ, M ≤ gap k := by
  classical
  intro M
  set L := Nat.factorial (M + 5) + 2
  have hfac5 : 120 ≤ Nat.factorial (M + 5) := by
    have h := Nat.factorial_le (show 5 ≤ M + 5 by omega)
    norm_num at h
    exact h
  have hP0_lt : P 0 < L := by
    rw [cert_small_P.1]
    omega
  have hex : ∃ k : ℕ, L ≤ P k := ⟨L, P_strictMono.id_le L⟩
  set k₀ := Nat.find hex
  have hk₀_ge : L ≤ P k₀ := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0] at hk₀_ge
    omega
  set k := k₀ - 1
  have hk_succ : k + 1 = k₀ := by omega
  have hPk_lt : P k < L := by
    have hmin := Nat.find_min hex (show k < k₀ by omega)
    omega
  have hnot_in_block : ¬ P k₀ ≤ Nat.factorial (M + 5) + (M + 5) := by
    intro hle
    set j := P k₀ - Nat.factorial (M + 5)
    have hj_ge2 : 2 ≤ j := by omega
    have hj_le : j ≤ M + 5 := by omega
    have hj_dvd_fac : j ∣ Nat.factorial (M + 5) := Nat.dvd_factorial (by omega) hj_le
    have hPk₀_eq : P k₀ = Nat.factorial (M + 5) + j := by omega
    have hj_dvd_P : j ∣ P k₀ := hPk₀_eq ▸ dvd_add hj_dvd_fac (dvd_refl j)
    have hp : (P k₀).Prime := (P_spec k₀).1
    rcases hp.eq_one_or_self_of_dvd j hj_dvd_P with hj1 | hjP
    · omega
    · omega
  refine ⟨k, ?_⟩
  unfold gap
  rw [hk_succ]
  omega

/-- There are infinitely many record-gap indices. -/
theorem infinite_records : Set.Infinite {k : ℕ | IsRecord k} := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro N
  set M := (Finset.range (N + 1)).sup gap + 1
  have hex := gap_unbounded M
  set k₀ := Nat.find hex
  have hk₀_ge : M ≤ gap k₀ := Nat.find_spec hex
  have hgt : N < k₀ := by
    by_contra hle
    have hmem : k₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsup : gap k₀ ≤ (Finset.range (N + 1)).sup gap := Finset.le_sup hmem
    omega
  have hrec : IsRecord k₀ := by
    intro i hi
    have hlt : gap i < M := by
      have hmin := Nat.find_min hex hi
      omega
    omega
  exact ⟨k₀, hrec, hgt⟩

/-- Strict monotonicity of the record-index sequence `R` on `n ≥ 1`. -/
theorem R_strictMono_on {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : R m < R n := by
  unfold R
  exact Nat.nth_strictMono infinite_records (by omega)

/-- Lower bound `n - 1 ≤ R n` for every `n : ℕ`. -/
theorem R_ge_pred (n : ℕ) : n - 1 ≤ R n := by
  unfold R
  exact (Nat.nth_strictMono infinite_records).id_le (n - 1)

/-- Strict monotonicity of record gaps `a` on `n ≥ 1`. -/
theorem a_strictMono_on {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : a m < a n := by
  have hrec : IsRecord (R n) := Nat.nth_mem_of_infinite infinite_records (n - 1)
  exact hrec (R m) (R_strictMono_on hm hmn)

/-- Strict monotonicity of record end-primes `e` on `n ≥ 1`. -/
theorem e_strictMono_on {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : e m < e n := by
  unfold e
  exact P_strictMono (Nat.add_lt_add_right (R_strictMono_on hm hmn) 1)

/-- Pure-kernel certifications of the first two record gaps `a 1 = 20`, `a 2 = 30` and end
primes `e 1 = 31`, `e 2 = 101`. -/
theorem cert_first_two_records :
    gap 0 = 20 ∧ gap 1 = 10 ∧ gap 2 = 20 ∧ gap 3 = 10 ∧ gap 4 = 30 ∧
    R 1 = 0 ∧ R 2 = 4 ∧ a 1 = 20 ∧ a 2 = 30 ∧ e 1 = 31 ∧ e 2 = 101 := by
  classical
  rcases cert_small_P with ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩
  have hg0 : gap 0 = 20 := by unfold gap; rw [hP0, hP1]
  have hg1 : gap 1 = 10 := by unfold gap; rw [hP1, hP2]
  have hg2 : gap 2 = 20 := by unfold gap; rw [hP2, hP3]
  have hg3 : gap 3 = 10 := by unfold gap; rw [hP3, hP4]
  have hg4 : gap 4 = 30 := by unfold gap; rw [hP4, hP5]
  have hr0 : IsRecord 0 := fun i hi => by omega
  have hr1 : ¬ IsRecord 1 := fun h => by have := h 0 (by omega); omega
  have hr2 : ¬ IsRecord 2 := fun h => by have := h 0 (by omega); omega
  have hr3 : ¬ IsRecord 3 := fun h => by have := h 0 (by omega); omega
  have hr4 : IsRecord 4 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  have hR1 : R 1 = 0 := by
    unfold R
    simp only [Nat.sub_self]
    have hcnt : Nat.count IsRecord 0 = 0 := Nat.count_zero _
    rw [← hcnt]
    exact Nat.nth_count hr0
  have hR2 : R 2 = 4 := by
    unfold R
    have hsub : 2 - 1 = 1 := rfl
    rw [hsub]
    have hcnt : Nat.count IsRecord 4 = 1 := by
      rw [Nat.count_succ, if_neg hr3, Nat.count_succ, if_neg hr2,
        Nat.count_succ, if_neg hr1, Nat.count_succ, if_pos hr0, Nat.count_zero]
    rw [← hcnt]
    exact Nat.nth_count hr4
  have ha1 : a 1 = 20 := by unfold a; rw [hR1, hg0]
  have ha2 : a 2 = 30 := by unfold a; rw [hR2, hg4]
  have he1 : e 1 = 31 := by unfold e; rw [hR1, hP1]
  have he2 : e 2 = 101 := by unfold e; rw [hR2, hP5]
  exact ⟨hg0, hg1, hg2, hg3, hg4, hR1, hR2, ha1, ha2, he1, he2⟩

/-- Explicit log-scale bridging lemma: under `H1`, for every sufficiently large `n`,
`0 < log (R n + 1) + log (log (R n + 1)) ≤ log (e n)` and therefore
`4 * (log (R n + 1) + log (log (R n + 1))) ^ 2 ≤ 4 * log (e n) ^ 2`. -/
theorem log_scale_transfer (h1 : H1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      4 * (Real.log ((R n + 1 : ℕ) : ℝ) + Real.log (Real.log ((R n + 1 : ℕ) : ℝ))) ^ 2 ≤
        4 * Real.log (e n : ℝ) ^ 2 := by
  rcases h1 with ⟨K₀, hK₀⟩
  refine ⟨max K₀ 3, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hRn : n - 1 ≤ R n := R_ge_pred n
  have hk_ge_n : n ≤ R n + 1 := by omega
  have hk_ge_K₀ : K₀ ≤ R n + 1 := le_trans (le_max_left K₀ 3) (le_trans hn hk_ge_n)
  have hk_ge_3 : 3 ≤ R n + 1 := le_trans (le_max_right K₀ 3) (le_trans hn hk_ge_n)
  set x : ℝ := ((R n + 1 : ℕ) : ℝ)
  have hx_ge_3 : (3 : ℝ) ≤ x := by
    dsimp [x]
    exact_mod_cast hk_ge_3
  have hx_pos : (0 : ℝ) < x := by linarith
  have hexp_lt_x : Real.exp 1 < x := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hx_ge_3
  have hlog_gt_1 : (1 : ℝ) < Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp_lt_x
    rwa [Real.log_exp] at h
  have hlog_pos : (0 : ℝ) < Real.log x := by linarith
  have hloglog_pos : (0 : ℝ) < Real.log (Real.log x) := Real.log_pos hlog_gt_1
  have hsum_nonneg : (0 : ℝ) ≤ Real.log x + Real.log (Real.log x) := by linarith
  have hP_ge : x * Real.log x ≤ (e n : ℝ) := hK₀ (R n + 1) hk_ge_K₀
  have hprod_pos : (0 : ℝ) < x * Real.log x := mul_pos hx_pos hlog_pos
  have hlog_le : Real.log x + Real.log (Real.log x) ≤ Real.log (e n : ℝ) := by
    rw [← Real.log_mul hx_pos.ne' hlog_pos.ne']
    exact Real.log_le_log hprod_pos hP_ge
  have hsq_le : (Real.log x + Real.log (Real.log x)) ^ 2 ≤ Real.log (e n : ℝ) ^ 2 := by
    nlinarith
  linarith

/-- Density-1 monotone prefix transfer lemma: if `AlmostAlways Q` and `Q n → Q' n` holds for all
sufficiently large `n`, then `AlmostAlways Q'`. -/
theorem almostAlways_of_eventually_imp {Q Q' : ℕ → Prop} (hQ : AlmostAlways Q)
    (himp : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Q n → Q' n) : AlmostAlways Q' := by
  rcases himp with ⟨N₀, hN₀⟩
  let bad : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ N₀}
  have hbad_fin : bad.Finite := (Set.finite_le_nat N₀).subset (fun _ hn => hn.2)
  have hbound : ∀ N : ℕ, 1 ≤ N →
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / (N : ℝ) -
        (Set.ncard bad : ℝ) / (N : ℝ) ≤
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} : ℝ) / (N : ℝ) ∧
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n} : ℝ) / (N : ℝ) ≤ 1 := by
    intro N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    let SQ : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n}
    let SQ' : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q' n}
    have hSQ'_fin : SQ'.Finite := (Set.finite_le_nat N).subset (fun _ hn => hn.2.1)
    have hsub : SQ ⊆ SQ' ∪ bad := by
      rintro n ⟨hn1, hnN, hQn⟩
      by_cases hle : n ≤ N₀
      · exact Or.inr ⟨hn1, hle⟩
      · exact Or.inl ⟨hn1, hnN, hN₀ n (by omega) hQn⟩
    have hcard_nat : Set.ncard SQ ≤ Set.ncard SQ' + Set.ncard bad := by
      calc
        Set.ncard SQ ≤ Set.ncard (SQ' ∪ bad) :=
          Set.ncard_le_ncard hsub (hSQ'_fin.union hbad_fin)
        _ ≤ Set.ncard SQ' + Set.ncard bad := Set.ncard_union_le SQ' bad
    have hcard_real : (Set.ncard SQ : ℝ) ≤ (Set.ncard SQ' : ℝ) + (Set.ncard bad : ℝ) := by
      exact_mod_cast hcard_nat
    have hIcc_card : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N} = N := by
      have heq : {n : ℕ | 1 ≤ n ∧ n ≤ N} = (Finset.Icc 1 N : Set ℕ) := by
        ext n
        simp
      rw [heq, Set.ncard_coe_finset, Nat.card_Icc]
      omega
    have hleN_nat : Set.ncard SQ' ≤ N := by
      rw [← hIcc_card]
      exact Set.ncard_le_ncard (fun _ hn => ⟨hn.1, hn.2.1⟩)
        ((Set.finite_le_nat N).subset (fun _ hn => hn.2))
    have hleN_real : (Set.ncard SQ' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN_nat
    constructor
    · have hdiv := div_le_div_of_nonneg_right hcard_real hNpos.le
      rw [add_div] at hdiv
      linarith
    · exact (div_le_one hNpos).mpr hleN_real
  have hvanish :
      Filter.Tendsto (fun N : ℕ => (Set.ncard bad : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (Set.ncard bad : ℝ)
  have hlower :
      Filter.Tendsto
        (fun N : ℕ =>
          (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} : ℝ) / (N : ℝ) -
            (Set.ncard bad : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
    simpa using hQ.sub hvanish
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun N hN => (hbound N hN).1⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun N hN => (hbound N hN).2⟩

end

/-- Main reduction: combining the prime-scale lower bound (`H1`) via the explicit log-scale
bridging lemma with the index-scale almost-all Kourbatov bound (`H2`) establishes Kourbatov's
conjecture for record gaps between primes `10k + 1`. -/
theorem main : H1 → H2 → (
    AlmostAlways (fun n => (a n : ℝ) < 4 * Real.log (e n) ^ 2)) := by
  intro h1 h2
  rcases log_scale_transfer h1 with ⟨N₀, hN₀⟩
  refine almostAlways_of_eventually_imp h2 ⟨N₀, fun n hn hlt => lt_of_lt_of_le hlt (hN₀ n hn)⟩

end OMA.R_oeis_a268984_R1
