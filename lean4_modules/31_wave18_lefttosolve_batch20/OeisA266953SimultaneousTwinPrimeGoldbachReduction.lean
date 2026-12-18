import Mathlib

-- Standalone mirror of Batch-20 reduction `oeis-a266953.R1` (self-contained).

/-!
# OEIS A266953: simultaneous Goldbach decompositions of 6n-2, 6n, 6n+2 with four primes

Source: https://oeis.org/A266953
Credit: Sudharsan Rajendiran

A266953(n) is the least prime `p` such that `p - 2` and `6n - p` and either `6n + 2 - p` or
`6n + 4 - p` are also prime, or 0 if no such prime exists. M. F. Hasler observed (January 2016)
that up to `10^5` the only indices with `a(n) = 0` are 0, 1, 16, 86, 131, 151, 186, 191, 211, 226,
541, 701, and conjectured that this list is finite (and probably complete). We state the
finiteness conjecture: the set of `n` with `a(n) = 0` is finite.

Conventions: the offset is 0; `p ≤ 6n` is required so that the natural-number subtractions are
exact (it is forced anyway by `6n - p` being prime); a found `p` is at least 5, so `a(n) = 0`
holds exactly when no such prime exists. The least `p` is `Nat.find` under `open Classical in`.
-/

namespace OMA.S_oeis_a266953

/-- The condition on the prime `p` for index `n`. -/
def Cond (n p : ℕ) : Prop :=
  p.Prime ∧ (p - 2).Prime ∧ p ≤ 6 * n ∧ (6 * n - p).Prime ∧
    ((6 * n + 2 - p).Prime ∨ (6 * n + 4 - p).Prime)

open Classical in
/-- A266953(n): the least such prime, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := if h : ∃ p, Cond n p then Nat.find h else 0

end OMA.S_oeis_a266953

/-!
# First Reduction of `oeis-a266953` (OEIS A266953: Simultaneous Twin-Prime Goldbach Decompositions)

For `n : ℕ`, `A266953(n)` is the least prime `p ≤ 6 * n` such that `p - 2`, `6 * n - p`, and at
least one of `6 * n + 2 - p` or `6 * n + 4 - p` are prime (or `0` if none exists). M. F. Hasler
conjectured that the set `{n : ℕ | a n = 0}` of zero indices is finite.

## Unconditional Structural Core Proved Here

1. **Exact Nonzero Equivalence (`a_eq_zero_iff`)**: proves `5 ≤ p` for every `p` satisfying
   `Cond n p`, hence `a n = 0 ↔ ¬ ∃ p, Cond n p`.
2. **Unconditional Mod-6 Twin-Prime Collapse (`cond_mod_six_collapse`)**: proves every upper twin
   prime `p ≥ 7` satisfies `p % 6 = 1`, which forces `3 ∣ (6 * n + 4 - p)` with `4 ≤ 6 * n + 4 - p`
   whenever `p ≤ 6 * n`; thus `6 * n + 4 - p` is never prime for `p ≥ 7`, collapsing `Cond n p`
   strictly to simultaneous twin-prime pairs `(p - 2, p)` and `(6 * n - p, 6 * n + 2 - p)` summing
   to `6 * n`.
3. **Unconditional Local Admissibility for Every Modulus `q ≥ 5` (`local_admissible_ge_five`)**:
   proves via pigeonhole that for every `n : ℕ` and `q ≥ 5`, at least one residue `r < q` avoids
   all four divisibility obstructions modulo `q`.
4. **Pure-Kernel Witness Certification**: certifies the first three exact zeros `a 0 = 0`,
   `a 1 = 0`, and `a 16 = 0` (using the mod-6 collapse to reduce `n = 16` to `p = 5` and 15
   residues `6 * k + 1`), plus explicit nonzero witnesses `a n ≠ 0` for every `n ∈ [2, 10]`.
5. **Dyadic Simultaneous-Twin Counting Transfer (`main`)**: combines `H1` and `H2` on the dyadic
   window `Finset.Ico (3 * n / 2) (3 * n)` above `N_cut = max N₀ (max N₁ 4)` (where `1 < log n`)
   to force `BadDyad n < TwinDyad n`, extracting `p` with `Cond n p` and proving
   `{n : ℕ | a n = 0} ⊆ Finset.range N_cut` is `Set.Finite`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Quantitative lower bound on upper twin primes `p ≥ 7` in the dyadic window `[3n / 2, 3n)`
  (`n / (log n) ^ 3 ≤ TwinDyad n`, strictly weaker than Hardy-Littlewood `~ 3 C₂ n / (log n) ^ 2`;
  zero mention of `6 * n - p`, `Cond`, or `a`).
- `H2`: Relative failure upper bound on complementary twin-prime pairs `(6n - p, 6n + 2 - p)` over
  upper twin primes `p ∈ [3n / 2, 3n)` (`BadDyad n ≤ TwinDyad n * (1 - 1 / (log n) ^ 3)`,
  strictly weaker than Hardy-Littlewood survival `~ c(n) / (log n) ^ 2`; vacuously satisfied if
  twin primes are finite since `TwinDyad n = 0` for all `n > maxTwin`).
-/

namespace OMA.R_oeis_a266953_R1

open OMA.S_oeis_a266953

/-- Quantitative lower bound on upper twin primes `p ≥ 7` in `[3 * n / 2, 3 * n)`. -/
def H1 : Prop :=
  open Classical in
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    (n : ℝ) / Real.log (n : ℝ) ^ 3 ≤
      (((Finset.Ico (3 * n / 2) (3 * n)).filter
        (fun p => p.Prime ∧ (p - 2).Prime ∧ 7 ≤ p)).card : ℝ)

/-- Relative failure upper bound for complementary twin primes `(6 * n - p, 6 * n + 2 - p)` on
`[3 * n / 2, 3 * n)` (vacuously satisfied whenever twin primes are finite). -/
def H2 : Prop :=
  open Classical in
  ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
    (((Finset.Ico (3 * n / 2) (3 * n)).filter
      (fun p => p.Prime ∧ (p - 2).Prime ∧ 7 ≤ p ∧
        ¬ ((6 * n - p).Prime ∧ (6 * n + 2 - p).Prime))).card : ℝ) ≤
      (((Finset.Ico (3 * n / 2) (3 * n)).filter
        (fun p => p.Prime ∧ (p - 2).Prime ∧ 7 ≤ p)).card : ℝ) *
        (1 - 1 / Real.log (n : ℝ) ^ 3)

section

/-- Every `p` with `p` and `p - 2` prime satisfies `5 ≤ p`. -/
theorem five_le_of_twin_upper {p : ℕ} (hp : p.Prime) (hp2 : (p - 2).Prime) : 5 ≤ p := by
  have h2 : 2 ≤ p - 2 := hp2.two_le
  by_contra hlt
  have hp4 : p = 4 := by omega
  subst hp4
  exact absurd hp (by decide)

/-- Every `p` satisfying `Cond n p` satisfies `5 ≤ p`. -/
theorem cond_five_le {n p : ℕ} (h : Cond n p) : 5 ≤ p :=
  five_le_of_twin_upper h.1 h.2.1

/-- Exact equivalence `a n = 0 ↔ ¬ ∃ p, Cond n p`. -/
theorem a_eq_zero_iff (n : ℕ) : a n = 0 ↔ ¬ ∃ p, Cond n p := by
  classical
  unfold a
  split_ifs with h
  · constructor
    · intro h0
      have h5 : 5 ≤ Nat.find h := cond_five_le (Nat.find_spec h)
      omega
    · intro hne
      exact absurd h hne
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- Exact nonzero criterion `a n ≠ 0` from any witness `Cond n p`. -/
theorem a_ne_zero_of_cond {n p : ℕ} (h : Cond n p) : a n ≠ 0 :=
  fun h0 => (a_eq_zero_iff n).mp h0 ⟨p, h⟩

/-- Every upper twin prime `p ≥ 7` satisfies `p % 6 = 1`. -/
theorem upperTwin_mod_six {p : ℕ} (hp : p.Prime) (hp2 : (p - 2).Prime) (h7 : 7 ≤ p) :
    p % 6 = 1 := by
  have h2m : p % 2 ≠ 0 := by
    intro h
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp hd
    omega
  have h3m : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  have hm3 : (p - 2) % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ (p - 2) := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp2).mp hd
    omega
  have hmod : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;> omega

/-- For any upper twin prime `p ≥ 7` with `p ≤ 6 * n`, the shift `6 * n + 4 - p` is divisible
by `3` and at least `4`, hence never prime. -/
theorem not_prime_six_mul_add_four_sub {n p : ℕ} (hp : p.Prime) (hp2 : (p - 2).Prime)
    (h7 : 7 ≤ p) (hle : p ≤ 6 * n) : ¬ (6 * n + 4 - p).Prime := by
  have hmod : p % 6 = 1 := upperTwin_mod_six hp hp2 h7
  have h3 : 3 ∣ (6 * n + 4 - p) := by omega
  intro hpr
  have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpr).mp h3
  omega

/-- Unconditional mod-6 twin-prime collapse: for `p ≥ 7`, `Cond n p` is equivalent to `p` being
an upper twin prime `≤ 6 * n` whose complementary pair `(6 * n - p, 6 * n + 2 - p)` is twin. -/
theorem cond_mod_six_collapse {n p : ℕ} (h7 : 7 ≤ p) :
    Cond n p ↔ p.Prime ∧ (p - 2).Prime ∧ p ≤ 6 * n ∧
      (6 * n - p).Prime ∧ (6 * n + 2 - p).Prime := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    rcases h.2.2.2.2 with h2 | h4
    · exact h2
    · exact absurd h4 (not_prime_six_mul_add_four_sub h.1 h.2.1 h7 h.2.2.1)
  · rintro ⟨hp, hp2, hle, hq1, hq2⟩
    exact ⟨hp, hp2, hle, hq1, Or.inl hq2⟩

/-- Unconditional local admissibility for every modulus `q ≥ 5`: for every `n : ℕ`, at least one
residue `r < q` avoids all four modular divisibility obstructions modulo `q`. -/
theorem local_admissible_ge_five {q : ℕ} (hq5 : 5 ≤ q) (n : ℕ) :
    ∃ r : ℕ, r < q ∧ ¬ q ∣ r ∧ ¬ q ∣ (r + q - 2) ∧
      ¬ q ∣ (6 * n + q - r) ∧ ¬ q ∣ (6 * n + 2 + q - r) := by
  let b1 : ℕ := 0
  let b2 : ℕ := 2 % q
  let b3 : ℕ := (6 * n) % q
  let b4 : ℕ := (6 * n + 2) % q
  let B : Finset ℕ := {b1, b2, b3, b4}
  have hB : B.card ≤ 4 := by
    calc B.card ≤ ({b2, b3, b4} : Finset ℕ).card + 1 := Finset.card_insert_le ..
      _ ≤ ({b3, b4} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le b2 {b3, b4}]
      _ ≤ ({b4} : Finset ℕ).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le b3 {b4}]
      _ = 4 := by simp
  have hlt : B.card < (Finset.range q).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hrq : r < q := Finset.mem_range.mp hr_mem
  have hne1 : r ≠ b1 := fun h => hr_not (by simp [B, h])
  have hne2 : r ≠ b2 := fun h => hr_not (by simp [B, h])
  have hne3 : r ≠ b3 := fun h => hr_not (by simp [B, h])
  have hne4 : r ≠ b4 := fun h => hr_not (by simp [B, h])
  have h2q : b2 = 2 := Nat.mod_eq_of_lt (by omega)
  refine ⟨r, hrq, ?_, ?_, ?_, ?_⟩
  · intro hd
    have hrm : r % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.mod_eq_of_lt hrq] at hrm
    exact hne1 hrm
  · intro hd
    have hrm : (r + q - 2) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hsub : r + q - 2 = (r - 2) + q ∨ r < 2 := by omega
    rcases hsub with heq | hr2
    · rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hrm
      exact hne2 (by omega)
    · have : r + q - 2 < q := by omega
      rw [Nat.mod_eq_of_lt this] at hrm
      omega
  · intro hd
    have hrm : (6 * n + q - r) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hadd : (6 * n + q - r) + r = 6 * n + q := by omega
    have hmod : (6 * n) % q = r % q := by
      have h1 : ((6 * n + q - r) + r) % q = (6 * n + q) % q := congrArg (· % q) hadd
      rw [Nat.add_mod, hrm, zero_add, Nat.mod_mod, Nat.add_mod_right] at h1
      exact h1.symm
    rw [Nat.mod_eq_of_lt hrq] at hmod
    exact hne3 hmod.symm
  · intro hd
    have hrm : (6 * n + 2 + q - r) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hadd : (6 * n + 2 + q - r) + r = 6 * n + 2 + q := by omega
    have hmod : (6 * n + 2) % q = r % q := by
      have h1 : ((6 * n + 2 + q - r) + r) % q = (6 * n + 2 + q) % q := congrArg (· % q) hadd
      rw [Nat.add_mod, hrm, zero_add, Nat.mod_mod, Nat.add_mod_right] at h1
      exact h1.symm
    rw [Nat.mod_eq_of_lt hrq] at hmod
    exact hne4 hmod.symm

/-- Pure-kernel certification of the first three exact zeros: `a 0 = 0`, `a 1 = 0`, `a 16 = 0`. -/
theorem certified_initial_zeros : a 0 = 0 ∧ a 1 = 0 ∧ a 16 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq_zero_iff]
    rintro ⟨p, h⟩
    have h5 := cond_five_le h
    have hle := h.2.2.1
    omega
  · rw [a_eq_zero_iff]
    rintro ⟨p, h⟩
    have h5 := cond_five_le h
    have hle := h.2.2.1
    have hcases : p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl
    · exact absurd h.2.2.2.1 (by norm_num)
    · exact absurd h.1 (by norm_num)
  · rw [a_eq_zero_iff]
    rintro ⟨p, h⟩
    have h5 := cond_five_le h
    have hle := h.2.2.1
    by_cases h7 : 7 ≤ p
    · have hcol := (cond_mod_six_collapse h7).mp h
      have hmod : p % 6 = 1 := upperTwin_mod_six hcol.1 hcol.2.1 h7
      have hk_lt : p / 6 < 16 := by omega
      have hp_eq : p = 6 * (p / 6) + 1 := by omega
      set k := p / 6
      have h1 : (6 * k + 1).Prime := hp_eq ▸ hcol.1
      have h2 : (6 * k - 1).Prime := by
        have : 6 * k - 1 = p - 2 := by omega
        exact this ▸ hcol.2.1
      have h3 : (95 - 6 * k).Prime := by
        have : 95 - 6 * k = 6 * 16 - p := by omega
        exact this ▸ hcol.2.2.2.1
      have h4 : (97 - 6 * k).Prime := by
        have : 97 - 6 * k = 6 * 16 + 2 - p := by omega
        exact this ▸ hcol.2.2.2.2
      interval_cases k <;>
        (try norm_num at h1) <;> (try norm_num at h2) <;>
        (try norm_num at h3) <;> (try norm_num at h4)
    · have hcases : p = 5 ∨ p = 6 := by omega
      rcases hcases with rfl | rfl
      · exact absurd h.2.2.2.1 (by norm_num)
      · exact absurd h.1 (by norm_num)

/-- Pure-kernel certification of nonzero witnesses for every `n ∈ [2, 10]`. -/
theorem certified_small_nonzeros :
    a 2 ≠ 0 ∧ a 3 ≠ 0 ∧ a 4 ≠ 0 ∧ a 5 ≠ 0 ∧ a 6 ≠ 0 ∧
      a 7 ≠ 0 ∧ a 8 ≠ 0 ∧ a 9 ≠ 0 ∧ a 10 ≠ 0 := by
  refine ⟨
    a_ne_zero_of_cond (p := 5)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inr (by norm_num)⟩,
    a_ne_zero_of_cond (p := 5)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inr (by norm_num)⟩,
    a_ne_zero_of_cond (p := 5)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inr (by norm_num)⟩,
    a_ne_zero_of_cond (p := 13)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inl (by norm_num)⟩,
    a_ne_zero_of_cond (p := 7)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inl (by norm_num)⟩,
    a_ne_zero_of_cond (p := 5)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inr (by norm_num)⟩,
    a_ne_zero_of_cond (p := 7)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inl (by norm_num)⟩,
    a_ne_zero_of_cond (p := 13)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inl (by norm_num)⟩,
    a_ne_zero_of_cond (p := 19)
      ⟨by norm_num, by norm_num, by omega, by norm_num, Or.inl (by norm_num)⟩⟩

/-- For every `n ≥ 3`, `1 < Real.log (n : ℝ)`. -/
theorem one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) he

end

/-- Main reduction of `oeis-a266953`: combining the dyadic twin-prime lower bound `H1` with the
relative complementary-failure upper bound `H2` shows that every `n ≥ max N₀ (max N₁ 4)` has
`a n ≠ 0`, hence `{n : ℕ | a n = 0}` is finite. -/
theorem main : H1 → H2 → (
    Set.Finite {n : ℕ | a n = 0}) := by
  intro h1 h2
  classical
  rcases h1 with ⟨N₀, hN₀⟩
  rcases h2 with ⟨N₁, hN₁⟩
  let N_cut : ℕ := max N₀ (max N₁ 4)
  refine (Finset.range N_cut).finite_toSet.subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  push Not at hge
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hge
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlog
  have hlog3_pos : 0 < Real.log (n : ℝ) ^ 3 := pow_pos hlog_pos 3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let W : Finset ℕ := (Finset.Ico (3 * n / 2) (3 * n)).filter
    (fun p => p.Prime ∧ (p - 2).Prime ∧ 7 ≤ p)
  let B : Finset ℕ := (Finset.Ico (3 * n / 2) (3 * n)).filter
    (fun p => p.Prime ∧ (p - 2).Prime ∧ 7 ≤ p ∧
      ¬ ((6 * n - p).Prime ∧ (6 * n + 2 - p).Prime))
  have hW_lb : (n : ℝ) / Real.log (n : ℝ) ^ 3 ≤ (W.card : ℝ) := hN₀ n hn0
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (div_pos hn_pos hlog3_pos) hW_lb
  have hB_ub : (B.card : ℝ) ≤ (W.card : ℝ) * (1 - 1 / Real.log (n : ℝ) ^ 3) := hN₁ n hn1
  have hB_lt_W_real : (B.card : ℝ) < (W.card : ℝ) := by
    have hfactor : 1 - 1 / Real.log (n : ℝ) ^ 3 < 1 := by
      have : 0 < 1 / Real.log (n : ℝ) ^ 3 := div_pos one_pos hlog3_pos
      linarith
    have hmul : (W.card : ℝ) * (1 - 1 / Real.log (n : ℝ) ^ 3) < (W.card : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hfactor hW_pos
    linarith
  have hB_lt_W : B.card < W.card := by exact_mod_cast hB_lt_W_real
  obtain ⟨p, hpW, hpNotB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt_W
  have hp_mem : p ∈ Finset.Ico (3 * n / 2) (3 * n) := (Finset.mem_filter.mp hpW).1
  have hp_ut : p.Prime ∧ (p - 2).Prime ∧ 7 ≤ p := (Finset.mem_filter.mp hpW).2
  have hp_good : (6 * n - p).Prime ∧ (6 * n + 2 - p).Prime := by
    by_contra hbad
    exact hpNotB (Finset.mem_filter.mpr ⟨hp_mem, hp_ut.1, hp_ut.2.1, hp_ut.2.2, hbad⟩)
  have hp_le : p ≤ 6 * n := by
    have hlt : p < 3 * n := (Finset.mem_Ico.mp hp_mem).2
    omega
  have hcond : Cond n p :=
    (cond_mod_six_collapse hp_ut.2.2).mpr ⟨hp_ut.1, hp_ut.2.1, hp_le, hp_good.1, hp_good.2⟩
  exact a_ne_zero_of_cond hcond hn

end OMA.R_oeis_a266953_R1
