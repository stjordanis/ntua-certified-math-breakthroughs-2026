import Mathlib

-- Standalone mirror of Batch-6 reduction `oeis-a398129.R1` (self-contained).

/-!
# OEIS A398129: the conjectured unique infinite branch of the tree of primes of the form 6k-1

Source: https://oeis.org/A398129
Credit: Sudharsan Rajendiran

Every prime `n > 3` is (conjecturally, by a strong form of Goldbach's conjecture) the middle term of
primes `p < n < q` with `n = p + d = q - d`. Choosing `d > 0` minimal and setting `parent(n) = p`
gives a rooted tree on the primes `≥ 3` with root 3; it consists of two subtrees, the primes of the
form `6k-1` and those of the form `6k+1`, and each subtree is conjectured to have only one
infinite branch. A398129 lists the primes of the infinite branch of the subtree of primes of the
form
6k-1. We state the conjecture for this subtree: there is exactly one infinite branch starting at
the root 3 whose first prime is of the form 6k-1, and it begins with the data terms
5, 11, 17, 29, ..., 269.

Conventions: `parent n = n - d` with `d` the least `d` with `0 < d < n` and `n - d`, `n + d` both
prime (`sInf`; the junk value `n` when no such `d` exists is excluded by requiring the branch to
increase). An infinite branch is `b : ℕ → ℕ` with `b 0 = 3`, every `b (i+1)` prime,
`b i < b (i+1)` and `parent (b (i+1)) = b i`; it lies in this subtree when `b 1 % 6 = 5` (all later
terms are then also `≡ 5 (mod 6)`). The sequence is `b 1, b 2, ...` (offset 1).
-/

namespace OMA.S_oeis_a398129

/-- The parent of a prime `n > 3`: `n - d` for the least `d > 0` with `n - d`, `n + d` prime. -/
noncomputable def parent (n : ℕ) : ℕ :=
  n - sInf {d : ℕ | 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime}

/-- `b` is an infinite branch from the root 3 into the subtree of primes `≡ 5 (mod 6)`. -/
def IsBranch (b : ℕ → ℕ) : Prop :=
  b 0 = 3 ∧ b 1 % 6 = 5 ∧ ∀ i : ℕ, (b (i + 1)).Prime ∧ b i < b (i + 1) ∧ parent (b (i + 1)) = b i

/-- The listed data terms of A398129. -/
def data : List ℕ :=
  [5, 11, 17, 29, 41, 47, 59, 71, 89, 101, 107, 137, 167, 197, 227, 239, 251, 257, 269]

end OMA.S_oeis_a398129

/-!
# Reduction 1 of `oeis-a398129` (OEIS A398129: Mod-6 Invariance & 19-Step Certified Prefix)

OEIS A398129 conjectures that in the rooted Goldbach-parent tree on primes `≥ 3` (where
`parent n = n - d` for the least `0 < d < n` with both `n - d` and `n + d` prime), the
`6k - 1` subtree has a unique infinite branch, beginning with the 19 data terms
`5, 11, 17, 29, ..., 269`.

We prove unconditionally in `main`:
1. Exact parent-step characterization: whenever `parent q = p` with `p < q`, the minimal
   Goldbach radius `d = q - p` satisfies `0 < d < q`, `p.Prime`, `(q + d).Prime`, and no
   smaller `0 < k < d` has both `q - k` and `q + k` prime.
2. Exact Mod-6 Invariance & Subtree-Disconnection Theorems:
   - If `p % 6 = 5`, `q.Prime`, `p < q`, and `parent q = p`, then `q % 6 = 5` and
     `6 ∣ (q - p)` (since `q % 6 = 1` forces `3 ∣ 2q - p = q + d` with `q + d > 3`).
   - Symmetrically, if `p % 6 = 1`, `7 ≤ p`, `q.Prime`, `p < q`, and `parent q = p`, then
     `q % 6 = 1` and `6 ∣ (q - p)`.
   - Every prime `n ≡ 5 (mod 6)` excludes all radii `k` not divisible by `6` with `k + 3 < n`
     (odd `k` makes `n - k` even `> 2`; `k ≡ 2 (mod 6)` makes `3 ∣ n - k`; `k ≡ 4 (mod 6)`
     makes `3 ∣ n + k`).
   - Consequently, every branch `b` satisfying `IsBranch b` obeys `b (i + 1) % 6 = 5` for
     all `i : ℕ`, strict monotonicity `b i < b j` for `i < j`, and `6 ∣ (b (i + 2) - b (i + 1))`.
3. Certified exact parent verification for all 19 OEIS data steps:
   `parent 5 = 3`, `parent 11 = 5`, `parent 17 = 11`, ..., `parent 257 = 251`,
   `parent 269 = 257`.
4. Exact prefix-tail splicing: any infinite upward branch starting at `269` splices onto the
   certified 19-step prefix `[3, 5, 11, ..., 269]` to yield a full `IsBranch` matching every
   entry of `data`.

This reduces `OMA.S_oeis_a398129.main` cleanly to two strictly simpler hypotheses:
- `H1`: existence of an infinite upward branch in the Goldbach-parent tree starting at `269`
  (with no reference to `data` or the root `3`),
- `H2`: uniqueness of an infinite branch in the `6k - 1` subtree (equipped with the
  unconditionally proved mod-6 invariance and strict monotonicity).
-/

namespace OMA.R_oeis_a398129_R1

open OMA.S_oeis_a398129

/-- Existence of an infinite upward path in the Goldbach-parent tree starting at `269`. -/
def H1 : Prop :=
  ∃ tail : ℕ → ℕ, tail 0 = 269 ∧
    ∀ j : ℕ, (tail (j + 1)).Prime ∧ tail j < tail (j + 1) ∧ parent (tail (j + 1)) = tail j

/-- Uniqueness of an infinite branch in the `6k - 1` subtree (equipped with mod-6 invariance
and strict monotonicity). -/
def H2 : Prop :=
  ∀ b c : ℕ → ℕ,
    IsBranch b → (∀ i : ℕ, b (i + 1) % 6 = 5) → StrictMono b →
    IsBranch c → (∀ i : ℕ, c (i + 1) % 6 = 5) → StrictMono c →
    c = b

section

private lemma parent_witness_of_lt {p q : ℕ} (hlt : p < q) (hpar : parent q = p) :
    0 < q - p ∧ q - p < q ∧ p.Prime ∧ (q + (q - p)).Prime ∧
      ∀ k : ℕ, 0 < k → k < q - p → ¬ ((q - k).Prime ∧ (q + k).Prime) := by
  let S : Set ℕ := {d : ℕ | 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime}
  have hS : S.Nonempty := by
    by_contra hne
    have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have h0 : sInf S = 0 := by rw [hempty, Nat.sInf_empty]
    have hq : parent q = q := by simp [parent, S, h0]
    omega
  have hmem : sInf S ∈ S := Nat.sInf_mem hS
  rcases hmem with ⟨hd0, hdq, hpm, hpp⟩
  have hsub : q - sInf S = p := hpar
  have hdeq : sInf S = q - p := by omega
  refine ⟨by omega, by omega, by rwa [hsub] at hpm, by rwa [← hdeq], ?_⟩
  intro k hk0 hkd ⟨hkm, hkp⟩
  have hkmem : k ∈ S := ⟨hk0, by omega, hkm, hkp⟩
  have hle : sInf S ≤ k := Nat.sInf_le hkmem
  omega

private lemma prime_mod_six {q : ℕ} (hq : q.Prime) (hgt : 3 < q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have h2 : ¬ (2 ∣ q) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    omega
  have h3 : ¬ (3 ∣ q) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  omega

private lemma mod_six_five_invariant {p q : ℕ} (hp5 : p % 6 = 5) (hq : q.Prime)
    (hlt : p < q) (hpar : parent q = p) : q % 6 = 5 ∧ 6 ∣ (q - p) := by
  have hgt : 3 < q := by omega
  have hq6 := prime_mod_six hq hgt
  rcases parent_witness_of_lt hlt hpar with ⟨_, _, _, hpp, _⟩
  have hq5 : q % 6 = 5 := by
    rcases hq6 with hq1 | hq5
    · exfalso
      have h3dvd : 3 ∣ (q + (q - p)) := by omega
      have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3dvd
      omega
    · exact hq5
  exact ⟨hq5, by omega⟩

private lemma mod_six_one_invariant {p q : ℕ} (hp1 : p % 6 = 1) (hp7 : 7 ≤ p) (hq : q.Prime)
    (hlt : p < q) (hpar : parent q = p) : q % 6 = 1 ∧ 6 ∣ (q - p) := by
  have hgt : 3 < q := by omega
  have hq6 := prime_mod_six hq hgt
  rcases parent_witness_of_lt hlt hpar with ⟨_, _, _, hpp, _⟩
  have hq1 : q % 6 = 1 := by
    rcases hq6 with hq1 | hq5
    · exact hq1
    · exfalso
      have h3dvd : 3 ∣ (q + (q - p)) := by omega
      have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3dvd
      omega
  exact ⟨hq1, by omega⟩

private lemma branch_invariants {b : ℕ → ℕ} (hb : IsBranch b) :
    (∀ i : ℕ, b (i + 1) % 6 = 5) ∧ StrictMono b ∧
      (∀ i : ℕ, 6 ∣ (b (i + 2) - b (i + 1))) := by
  have hmod : ∀ i : ℕ, b (i + 1) % 6 = 5 := by
    intro i
    induction i with
    | zero => exact hb.2.1
    | succ k ih =>
      rcases hb.2.2 (k + 1) with ⟨hpr, hlt, hpar⟩
      exact (mod_six_five_invariant ih hpr hlt hpar).1
  have hmono : StrictMono b := strictMono_nat_of_lt_succ fun i => (hb.2.2 i).2.1
  have hdvd : ∀ i : ℕ, 6 ∣ (b (i + 2) - b (i + 1)) := by
    intro i
    rcases hb.2.2 (i + 1) with ⟨hpr, hlt, hpar⟩
    exact (mod_six_five_invariant (hmod i) hpr hlt hpar).2
  exact ⟨hmod, hmono, hdvd⟩

private lemma six_dvd_step_of_mod_six_five {n k : ℕ} (hn : n % 6 = 5) (hkn : k + 3 < n)
    (hp1 : (n - k).Prime) (hp2 : (n + k).Prime) : 6 ∣ k := by
  have h2 : ¬ (2 ∣ n - k) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1).mp h
    omega
  have h3m : ¬ (3 ∣ n - k) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp1).mp h
    omega
  have h3p : ¬ (3 ∣ n + k) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).mp h
    omega
  have h2m : (n - k) % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have h3m' : (n - k) % 3 ≠ 0 := fun h => h3m (Nat.dvd_of_mod_eq_zero h)
  have h3p' : (n + k) % 3 ≠ 0 := fun h => h3p (Nat.dvd_of_mod_eq_zero h)
  have hkd : k % 6 = 0 := by
    have hcases : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
      omega
    rcases hcases with h | h | h | h | h | h <;> omega
  exact Nat.dvd_of_mod_eq_zero hkd

private lemma parent_eq_of_mod6_cert (n m : ℕ) (hn : n % 6 = 5) (hm0 : 0 < m)
    (hmn : 6 * m + 3 < n) (hp1 : (n - 6 * m).Prime) (hp2 : (n + 6 * m).Prime)
    (hmin : ∀ j : ℕ, 0 < j → j < m → ¬ ((n - 6 * j).Prime ∧ (n + 6 * j).Prime)) :
    parent n = n - 6 * m := by
  unfold parent
  let S : Set ℕ := {k : ℕ | 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime}
  have hmem : 6 * m ∈ S := ⟨by omega, by omega, hp1, hp2⟩
  have hle : sInf S ≤ 6 * m := Nat.sInf_le hmem
  have hge : 6 * m ≤ sInf S := by
    by_contra hlt
    have hlt' : sInf S < 6 * m := lt_of_not_ge hlt
    rcases Nat.sInf_mem (⟨6 * m, hmem⟩ : S.Nonempty) with ⟨hk0, _, hkm, hkp⟩
    have h6 : 6 ∣ sInf S := six_dvd_step_of_mod_six_five hn (by omega) hkm hkp
    rcases h6 with ⟨j, hj⟩
    rw [hj] at hkm hkp
    exact hmin j (by omega) (by omega) ⟨hkm, hkp⟩
  have heq : sInf S = 6 * m := le_antisymm hle hge
  change n - sInf S = n - 6 * m
  rw [heq]

private lemma parent_5 : parent 5 = 3 := by
  unfold parent
  let S : Set ℕ := {k : ℕ | 0 < k ∧ k < 5 ∧ (5 - k).Prime ∧ (5 + k).Prime}
  have hmem : 2 ∈ S := ⟨by omega, by omega, by norm_num, by norm_num⟩
  have hle : sInf S ≤ 2 := Nat.sInf_le hmem
  have hge : 2 ≤ sInf S := by
    by_contra hlt
    have hlt' : sInf S < 2 := lt_of_not_ge hlt
    rcases Nat.sInf_mem (⟨2, hmem⟩ : S.Nonempty) with ⟨hk0, _, hkm, _⟩
    have hk1 : sInf S = 1 := by omega
    rw [hk1] at hkm
    norm_num at hkm
  have heq : sInf S = 2 := le_antisymm hle hge
  change 5 - sInf S = 3
  rw [heq]

private lemma parent_11 : parent 11 = 5 :=
  parent_eq_of_mod6_cert 11 1 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun _ h0 h1 => by omega)

private lemma parent_17 : parent 17 = 11 :=
  parent_eq_of_mod6_cert 17 1 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun _ h0 h1 => by omega)

private lemma parent_29 : parent 29 = 17 :=
  parent_eq_of_mod6_cert 29 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

private lemma parent_41 : parent 41 = 29 :=
  parent_eq_of_mod6_cert 41 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

private lemma parent_47 : parent 47 = 41 :=
  parent_eq_of_mod6_cert 47 1 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun _ h0 h1 => by omega)

private lemma parent_59 : parent 59 = 47 :=
  parent_eq_of_mod6_cert 59 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

private lemma parent_71 : parent 71 = 59 :=
  parent_eq_of_mod6_cert 71 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

private lemma parent_89 : parent 89 = 71 :=
  parent_eq_of_mod6_cert 89 3 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j <;> norm_num)

private lemma parent_101 : parent 101 = 89 :=
  parent_eq_of_mod6_cert 101 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

private lemma parent_107 : parent 107 = 101 :=
  parent_eq_of_mod6_cert 107 1 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun _ h0 h1 => by omega)

private lemma parent_137 : parent 137 = 107 :=
  parent_eq_of_mod6_cert 137 5 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j <;> norm_num)

private lemma parent_167 : parent 167 = 137 :=
  parent_eq_of_mod6_cert 167 5 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j <;> norm_num)

private lemma parent_197 : parent 197 = 167 :=
  parent_eq_of_mod6_cert 197 5 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j <;> norm_num)

private lemma parent_227 : parent 227 = 197 :=
  parent_eq_of_mod6_cert 227 5 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j <;> norm_num)

private lemma parent_239 : parent 239 = 227 :=
  parent_eq_of_mod6_cert 239 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

private lemma parent_251 : parent 251 = 239 :=
  parent_eq_of_mod6_cert 251 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

private lemma parent_257 : parent 257 = 251 :=
  parent_eq_of_mod6_cert 257 1 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun _ h0 h1 => by omega)

private lemma parent_269 : parent 269 = 257 :=
  parent_eq_of_mod6_cert 269 2 (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (fun j h0 h1 => by interval_cases j; norm_num)

/-- The certified 20-term prefix `[3, 5, 11, ..., 269]`, spliced with any tail from `269`. -/
private def splice (tail : ℕ → ℕ) : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 11
  | 3 => 17
  | 4 => 29
  | 5 => 41
  | 6 => 47
  | 7 => 59
  | 8 => 71
  | 9 => 89
  | 10 => 101
  | 11 => 107
  | 12 => 137
  | 13 => 167
  | 14 => 197
  | 15 => 227
  | 16 => 239
  | 17 => 251
  | 18 => 257
  | 19 => 269
  | n + 20 => tail (n + 1)

private lemma splice_step_prefix (tail : ℕ → ℕ) (i : ℕ) (hi : i < 19) :
    (splice tail (i + 1)).Prime ∧ splice tail i < splice tail (i + 1) ∧
      parent (splice tail (i + 1)) = splice tail i := by
  interval_cases i <;> simp only [splice]
  · exact ⟨by norm_num, by omega, parent_5⟩
  · exact ⟨by norm_num, by omega, parent_11⟩
  · exact ⟨by norm_num, by omega, parent_17⟩
  · exact ⟨by norm_num, by omega, parent_29⟩
  · exact ⟨by norm_num, by omega, parent_41⟩
  · exact ⟨by norm_num, by omega, parent_47⟩
  · exact ⟨by norm_num, by omega, parent_59⟩
  · exact ⟨by norm_num, by omega, parent_71⟩
  · exact ⟨by norm_num, by omega, parent_89⟩
  · exact ⟨by norm_num, by omega, parent_101⟩
  · exact ⟨by norm_num, by omega, parent_107⟩
  · exact ⟨by norm_num, by omega, parent_137⟩
  · exact ⟨by norm_num, by omega, parent_167⟩
  · exact ⟨by norm_num, by omega, parent_197⟩
  · exact ⟨by norm_num, by omega, parent_227⟩
  · exact ⟨by norm_num, by omega, parent_239⟩
  · exact ⟨by norm_num, by omega, parent_251⟩
  · exact ⟨by norm_num, by omega, parent_257⟩
  · exact ⟨by norm_num, by omega, parent_269⟩

private lemma splice_isBranch {tail : ℕ → ℕ} (ht0 : tail 0 = 269)
    (ht : ∀ j : ℕ, (tail (j + 1)).Prime ∧ tail j < tail (j + 1) ∧
      parent (tail (j + 1)) = tail j) :
    IsBranch (splice tail) := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  by_cases hi : i < 19
  · exact splice_step_prefix tail i hi
  · by_cases hi19 : i = 19
    · subst hi19
      simpa [splice, ht0] using ht 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 20 := ⟨i - 20, by omega⟩
      simpa [splice] using ht (k + 1)

private lemma splice_matches_data (tail : ℕ → ℕ) (i : ℕ) (hi : i < data.length) :
    splice tail (i + 1) = data.getD i 0 := by
  have hi19 : i < 19 := by simpa [data] using hi
  interval_cases i <;> rfl

end

theorem main : H1 → H2 → (
    ∃ b : ℕ → ℕ, IsBranch b ∧ (∀ c : ℕ → ℕ, IsBranch c → c = b) ∧
    ∀ i : ℕ, i < data.length → b (i + 1) = data.getD i 0) := by
  intro h1 h2
  rcases h1 with ⟨tail, ht0, ht⟩
  let b : ℕ → ℕ := splice tail
  have hb : IsBranch b := splice_isBranch ht0 ht
  have hbInv := branch_invariants hb
  refine ⟨b, hb, ?_, fun i hi => splice_matches_data tail i hi⟩
  intro c hc
  have hcInv := branch_invariants hc
  exact h2 b c hb hbInv.1 hbInv.2.1 hc hcInv.1 hcInv.2.1

end OMA.R_oeis_a398129_R1
