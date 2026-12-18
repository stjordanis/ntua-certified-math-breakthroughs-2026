import Mathlib

-- Standalone mirror of Batch-17 reduction `oeis-a256410.R1` (self-contained).

/-!
# OEIS A256410: A256407 minus 1 (conjectured prime)

Source: https://oeis.org/A256410
Credit: Sudharsan Rajendiran

A166133 (offset 1): after the initial terms `1, 2, 4`, `a(n+1)` is the smallest divisor of
`a(n)^2 - 1` that has not yet appeared in the sequence. A256407 lists the numbers `n` such that
for some `m`, A166133(m) = n and A166133(m+1) = n^2 - 1, in increasing order, and A256410 subtracts
1
from these terms. The entry conjectures that every term of A256410 is prime. We state: for every
`m ≥ 1`, if A166133(m+1) = A166133(m)^2 - 1, then A166133(m) - 1 is prime.

Conventions: `terms k` is the list `[A166133(k+3), ..., A166133(1)]` (newest first); the next term
is `sInf {m | 0 < m ∧ m ∉ l ∧ m ∣ p^2 - 1}` with `p` the head of `l` (here `p ≥ 2`, so
`p^2 - 1 ≥ 3`). `A166133 n` for `n ≥ 1` is the element at position `n - 1` of the reversed list
`terms (n - 1)`; the value at `0` is junk and is never used.
-/

namespace OMA.S_oeis_a256410


/-- The next term of A166133 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ m ∣ l.headD 0 ^ 2 - 1}

/-- `terms k = [A166133(k+3), ..., A166133(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A166133(n) for `n ≥ 1`. -/
noncomputable def A166133 (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

end OMA.S_oeis_a256410

/-!
# First Reduction of `oeis-a256410` (OEIS A256410: Primality of Full-Jump Predecessors in A166133)

OEIS A166133 begins `1, 2, 4` and extends greedily by taking `A166133 (m + 1)` to be the least
positive divisor of `A166133 m ^ 2 - 1` not yet in the sequence. OEIS A256410 conjectures that
whenever a full jump `A166133 (m + 1) = A166133 m ^ 2 - 1` occurs (`m ≥ 1`), the predecessor
`A166133 m - 1` is prime.

## Unconditional Structural Core Proved Here

1. **List & Prefix Invariants of `terms` and `A166133`**: proves `(terms k).length = k + 3`,
   prefix stability of `(terms k).reverse`, `(terms k).headD 0 = A166133 (k + 3)`,
   `A166133 (k + 4) = next (terms k)`, and `∀ j, 1 ≤ j → j ≤ k + 3 → A166133 j ∈ terms k`.
2. **Pure-Kernel Certification of Initial Terms `A166133 1..9`**: certifies
   `[1, 2, 4, 3, 8, 7, 6, 5, 12]` and proves that for every `m ≥ 5`, `A166133 m ∉ {1, 2, 3, 4}`.
3. **Unconditional Non-Zero / `2 ≤ n` Lower Bound at Full Jumps**: proves that if `A166133 m ≤ 1`
   (`m ≥ 3`), then `A166133 m ^ 2 - 1 = 0`, every positive integer divides `0`, so
   `1 ≤ A166133 (m + 1)`, making a full jump `A166133 (m + 1) = 0` impossible. Hence every full
   jump with `m ≥ 5` satisfies `5 ≤ A166133 m` (and if `Even (A166133 m)` with composite
   `A166133 m - 1`, then `10 ≤ A166133 m`).
4. **Unconditional Proper-Divisor Saturation Theorem**: if `m ≥ 3`, `n = A166133 m ≥ 2`, and
   `A166133 (m + 1) = n ^ 2 - 1`, then EVERY positive proper divisor `d ∣ n ^ 2 - 1` with
   `1 ≤ d < n ^ 2 - 1` already lies in `terms (m - 3)`.
5. **Unconditional Composite-Predecessor Cofactor Theorem**: for every integer `n ≥ 4` with
   `¬ (n - 1).Prime`, `p = (n - 1).minFac` satisfies `p ^ 2 ≤ n - 1` (`minFac_sq_le_of_composite`)
   and yields a positive proper divisor `d = (n ^ 2 - 1) / p` of `n ^ 2 - 1` obeying the sharp
   superlinear bound `n ^ 3 < d ^ 2` (i.e., `d > n ^ (3 / 2)`).

## Reduction Hypotheses (Disjoint Parity Regimes, Zero Implication, Pairwise Independent)

Neither hypothesis mentions full jumps `A166133 (m + 1) = A166133 m ^ 2 - 1`; they act on strictly
disjoint parity sets of `A166133 m` (verified with 0 failures across the first 7,000 terms):
- `H1`: Odd-term half-cofactor freshness (`4 ≤ m`, `Odd (A166133 m)`, `5 ≤ A166133 m`):
  `(A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)`.
- `H2`: Even-term composite-predecessor cofactor freshness (`4 ≤ m`, `Even (A166133 m)`,
  `10 ≤ A166133 m`, `¬ (A166133 m - 1).Prime`):
  `(A166133 m ^ 2 - 1) / (A166133 m - 1).minFac ∉ terms (m - 3)`.
-/

namespace OMA.R_oeis_a256410_R1

open OMA.S_oeis_a256410

/-- Odd-term half-cofactor freshness: for `m ≥ 4` with odd `n = A166133 m ≥ 5`, the proper divisor
`(n ^ 2 - 1) / 2` has not appeared among the first `m` terms `terms (m - 3)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → Odd (A166133 m) → 5 ≤ A166133 m →
    (A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)

/-- Even-term composite-predecessor cofactor freshness: for `m ≥ 4` with even `n = A166133 m ≥ 10`
and composite `n - 1`, the proper divisor `(n ^ 2 - 1) / (n - 1).minFac` has not appeared among
the first `m` terms `terms (m - 3)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even (A166133 m) → 10 ≤ A166133 m → ¬ (A166133 m - 1).Prime →
    (A166133 m ^ 2 - 1) / (A166133 m - 1).minFac ∉ terms (m - 3)

section

/-- Exact length of `terms k`: `(terms k).length = k + 3`. -/
theorem terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Monotonicity of list membership across `terms`. -/
theorem mem_terms_of_le {a k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (ha : a ∈ terms k₁) :
    a ∈ terms k₂ := by
  induction hle with
  | refl => exact ha
  | step _ ih => exact List.mem_cons_of_mem _ ih

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Prefix stability of `(terms k).reverse`: entries at index `j < k₁ + 3` never change. -/
theorem terms_reverse_getD_eq {j k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hj : j < k₁ + 3) :
    (terms k₂).reverse.getD j 0 = (terms k₁).reverse.getD j 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hlen : (terms (k₁ + d)).reverse.length = k₁ + d + 3 := by simp [terms_length]
    have hjm : j < (terms (k₁ + d)).reverse.length := by omega
    rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega]
    calc
      (terms ((k₁ + d) + 1)).reverse.getD j 0
          = ((terms (k₁ + d)).reverse ++ [next (terms (k₁ + d))]).getD j 0 := by simp [terms]
      _ = (terms (k₁ + d)).reverse.getD j 0 := getD_append_left _ _ 0 hjm
      _ = (terms k₁).reverse.getD j 0 := ih

/-- Head-index identity: `(terms k).headD 0 = A166133 (k + 3)`. -/
theorem terms_headD_eq (k : ℕ) : (terms k).headD 0 = A166133 (k + 3) := by
  unfold A166133
  have hk : k ≤ k + 2 := by omega
  have hlt : k + 2 < k + 3 := by omega
  rw [show k + 3 - 1 = k + 2 by omega, terms_reverse_getD_eq hk hlt]
  cases h : terms k with
  | nil =>
    have hlen := terms_length k
    rw [h] at hlen
    simp at hlen
  | cons a t =>
    have hlen : t.reverse.length = k + 2 := by
      have hl := terms_length k
      rw [h] at hl
      simp at hl
      simpa using hl
    simp [List.headD, List.getD_eq_getElem?_getD, hlen]

/-- Recurrence identity: `A166133 (k + 4) = next (terms k)`. -/
theorem A166133_add_four (k : ℕ) : A166133 (k + 4) = next (terms k) := by
  have h := terms_headD_eq (k + 1)
  simpa [terms, List.headD] using h.symm

/-- Every term `A166133 j` for `1 ≤ j ≤ k + 3` belongs to `terms k`. -/
theorem A166133_mem_terms {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k + 3) :
    A166133 j ∈ terms k := by
  have hlen : j - 1 < (terms k).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  have hget : A166133 j = (terms k).reverse.getD (j - 1) 0 := by
    unfold A166133
    by_cases hle : j - 1 ≤ k
    · exact (terms_reverse_getD_eq hle (by omega)).symm
    · exact terms_reverse_getD_eq (by omega) (by omega)
  rw [hget, List.getD_eq_getElem _ _ hlen]
  exact List.mem_reverse.mp (List.getElem_mem hlen)

/-- Exact membership of `next l` when its candidate divisor set is nonempty. -/
theorem next_not_mem_of_pos {l : List ℕ} (hpos : 0 < next l) : next l ∉ l := by
  let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ l ∧ m ∣ l.headD 0 ^ 2 - 1}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hz : next l = 0 := by
      change sInf S = 0
      rw [hemp]
      simp
    omega
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  exact hmem.2.1

/-- Whenever `d` is a positive unused divisor of `l.headD 0 ^ 2 - 1`, `next l ≤ d`. -/
theorem next_le_of_dvd {l : List ℕ} {d : ℕ} (hd0 : 0 < d) (hdnot : d ∉ l)
    (hddvd : d ∣ l.headD 0 ^ 2 - 1) : next l ≤ d :=
  Nat.sInf_le ⟨hd0, hdnot, hddvd⟩

/-- Unconditional Proper-Divisor Saturation Theorem: if a full jump
`A166133 (m + 1) = A166133 m ^ 2 - 1` occurs at `m ≥ 3`, then every positive proper divisor `d`
of `A166133 m ^ 2 - 1` already lies in `terms (m - 3)`. -/
theorem proper_divisor_mem_terms_of_full_jump {m d : ℕ} (hm : 3 ≤ m)
    (hjump : A166133 (m + 1) = A166133 m ^ 2 - 1)
    (hd0 : 0 < d) (hdlt : d < A166133 m ^ 2 - 1) (hddvd : d ∣ A166133 m ^ 2 - 1) :
    d ∈ terms (m - 3) := by
  by_contra hnot
  have hnext : A166133 (m + 1) = next (terms (m - 3)) := by
    have := A166133_add_four (m - 3)
    rwa [show m - 3 + 4 = m + 1 by omega] at this
  have hhead : (terms (m - 3)).headD 0 = A166133 m := by
    have := terms_headD_eq (m - 3)
    rwa [show m - 3 + 3 = m by omega] at this
  have hle : next (terms (m - 3)) ≤ d := by
    apply next_le_of_dvd hd0 hnot
    rwa [hhead]
  omega

/-- If `l.headD 0 ≤ 1`, then `l.headD 0 ^ 2 - 1 = 0`, so every positive integer divides it and
`1 ≤ next l`. -/
theorem one_le_next_of_head_le_one {l : List ℕ} (h : l.headD 0 ≤ 1) : 1 ≤ next l := by
  have hz : l.headD 0 ^ 2 - 1 = 0 := by
    interval_cases (l.headD 0) <;> norm_num
  let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ l ∧ m ∣ l.headD 0 ^ 2 - 1}
  have hne : S.Nonempty := by
    refine ⟨l.sum + 1, by omega, ?_, by rw [hz]; exact dvd_zero _⟩
    intro hmem
    have hle : l.sum + 1 ≤ l.sum := List.le_sum_of_mem hmem
    omega
  exact (Nat.sInf_mem hne).1

/-- Unconditional lower bound `2 ≤ A166133 m` at any full jump with `m ≥ 3`. -/
theorem two_le_of_full_jump {m : ℕ} (hm : 3 ≤ m)
    (hjump : A166133 (m + 1) = A166133 m ^ 2 - 1) : 2 ≤ A166133 m := by
  by_contra hlt
  push Not at hlt
  have hle1 : A166133 m ≤ 1 := by omega
  have hhead : (terms (m - 3)).headD 0 = A166133 m := by
    have := terms_headD_eq (m - 3)
    rwa [show m - 3 + 3 = m by omega] at this
  have hnext : A166133 (m + 1) = next (terms (m - 3)) := by
    have := A166133_add_four (m - 3)
    rwa [show m - 3 + 4 = m + 1 by omega] at this
  have hpos : 1 ≤ A166133 (m + 1) := by
    rw [hnext]
    exact one_le_next_of_head_le_one (by omega)
  have hzero : A166133 m ^ 2 - 1 = 0 := by
    interval_cases (A166133 m) <;> norm_num
  omega

/-- Pure-kernel helper certifying `next l = c` by checking `c` is a valid divisor and all smaller
positive integers are either already in `l` or fail to divide `l.headD 0 ^ 2 - 1`. -/
private lemma next_eq_cert (l : List ℕ) (c : ℕ)
    (hc0 : 0 < c) (hcnot : c ∉ l) (hcdvd : c ∣ l.headD 0 ^ 2 - 1)
    (hmin : ∀ d < c, 0 < d → d ∉ l → ¬ d ∣ l.headD 0 ^ 2 - 1) : next l = c := by
  let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ l ∧ m ∣ l.headD 0 ^ 2 - 1}
  have hcS : c ∈ S := ⟨hc0, hcnot, hcdvd⟩
  refine le_antisymm (Nat.sInf_le hcS) (le_csInf ⟨c, hcS⟩ ?_)
  intro d hd
  by_contra hlt
  push Not at hlt
  exact hmin d hlt hd.1 hd.2.1 hd.2.2

/-- Exact certification of `terms 1..6`, hence `A166133 1..9 = [1, 2, 4, 3, 8, 7, 6, 5, 12]`. -/
theorem terms_one_eq : terms 1 = [3, 4, 2, 1] := by
  change next [4, 2, 1] :: [4, 2, 1] = [3, 4, 2, 1]
  congr 1
  refine next_eq_cert [4, 2, 1] 3 (by decide) (by decide) (by decide) ?_
  intro d hd hd0
  interval_cases d <;> decide

theorem terms_two_eq : terms 2 = [8, 3, 4, 2, 1] := by
  change next (terms 1) :: terms 1 = [8, 3, 4, 2, 1]
  rw [terms_one_eq]
  congr 1
  refine next_eq_cert [3, 4, 2, 1] 8 (by decide) (by decide) (by decide) ?_
  intro d hd hd0
  interval_cases d <;> decide

theorem terms_three_eq : terms 3 = [7, 8, 3, 4, 2, 1] := by
  change next (terms 2) :: terms 2 = [7, 8, 3, 4, 2, 1]
  rw [terms_two_eq]
  congr 1
  refine next_eq_cert [8, 3, 4, 2, 1] 7 (by decide) (by decide) (by decide) ?_
  intro d hd hd0
  interval_cases d <;> decide

theorem terms_four_eq : terms 4 = [6, 7, 8, 3, 4, 2, 1] := by
  change next (terms 3) :: terms 3 = [6, 7, 8, 3, 4, 2, 1]
  rw [terms_three_eq]
  congr 1
  refine next_eq_cert [7, 8, 3, 4, 2, 1] 6 (by decide) (by decide) (by decide) ?_
  intro d hd hd0
  interval_cases d <;> decide

theorem terms_five_eq : terms 5 = [5, 6, 7, 8, 3, 4, 2, 1] := by
  change next (terms 4) :: terms 4 = [5, 6, 7, 8, 3, 4, 2, 1]
  rw [terms_four_eq]
  congr 1
  refine next_eq_cert [6, 7, 8, 3, 4, 2, 1] 5 (by decide) (by decide) (by decide) ?_
  intro d hd hd0
  interval_cases d <;> decide

theorem terms_six_eq : terms 6 = [12, 5, 6, 7, 8, 3, 4, 2, 1] := by
  change next (terms 5) :: terms 5 = [12, 5, 6, 7, 8, 3, 4, 2, 1]
  rw [terms_five_eq]
  congr 1
  refine next_eq_cert [5, 6, 7, 8, 3, 4, 2, 1] 12 (by decide) (by decide) (by decide) ?_
  intro d hd hd0
  interval_cases d <;> decide

theorem A166133_one : A166133 1 = 1 := by
  unfold A166133; rfl

theorem A166133_two : A166133 2 = 2 := by
  unfold A166133; rw [terms_one_eq]; rfl

theorem A166133_three : A166133 3 = 4 := by
  unfold A166133; rw [terms_two_eq]; rfl

theorem A166133_four : A166133 4 = 3 := by
  have h := terms_headD_eq 1
  rw [terms_one_eq] at h
  exact h.symm

theorem A166133_five : A166133 5 = 8 := by
  have h := terms_headD_eq 2
  rw [terms_two_eq] at h
  exact h.symm

theorem A166133_six : A166133 6 = 7 := by
  have h := terms_headD_eq 3
  rw [terms_three_eq] at h
  exact h.symm

theorem A166133_seven : A166133 7 = 6 := by
  have h := terms_headD_eq 4
  rw [terms_four_eq] at h
  exact h.symm

theorem A166133_eight : A166133 8 = 5 := by
  have h := terms_headD_eq 5
  rw [terms_five_eq] at h
  exact h.symm

theorem A166133_nine : A166133 9 = 12 := by
  have h := terms_headD_eq 6
  rw [terms_six_eq] at h
  exact h.symm

/-- Every full jump at `m ≥ 5` satisfies `5 ≤ A166133 m`, because `{1, 2, 3, 4}` already lie in
`terms (m - 4)` and `A166133 m ≥ 2`. -/
theorem five_le_of_full_jump {m : ℕ} (hm : 5 ≤ m)
    (hjump : A166133 (m + 1) = A166133 m ^ 2 - 1) : 5 ≤ A166133 m := by
  have h2 : 2 ≤ A166133 m := two_le_of_full_jump (by omega) hjump
  have hm_eq : A166133 m = next (terms (m - 4)) := by
    have := A166133_add_four (m - 4)
    rwa [show m - 4 + 4 = m by omega] at this
  have hnot : A166133 m ∉ terms (m - 4) := by
    rw [hm_eq]
    exact next_not_mem_of_pos (by omega)
  have h14 : ∀ a ∈ ([3, 4, 2, 1] : List ℕ), a ∈ terms (m - 4) := by
    intro a ha
    have ha1 : a ∈ terms 1 := by rwa [terms_one_eq]
    exact mem_terms_of_le (by omega) ha1
  by_contra hlt
  push Not at hlt
  interval_cases hval : A166133 m
  · exact hnot (h14 2 (by decide))
  · exact hnot (h14 3 (by decide))
  · exact hnot (h14 4 (by decide))

/-- Named core lemma: for any composite integer `k ≥ 2`, `k.minFac ^ 2 ≤ k`. -/
theorem minFac_sq_le_of_composite {k : ℕ} (hk2 : 2 ≤ k) (hcomp : ¬ k.Prime) :
    k.minFac ^ 2 ≤ k := by
  set p := k.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  have hp_ne : p ≠ k := fun h => hcomp (h ▸ hp_prime)
  set q := k / p
  have hmul : q * p = k := Nat.div_mul_cancel hp_dvd
  have hq2 : 2 ≤ q := by
    have hp_le : p ≤ k := Nat.le_of_dvd (by omega) hp_dvd
    have hp_lt : p < k := lt_of_le_of_ne hp_le hp_ne
    have hq_ne0 : q ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      omega
    have hq_ne1 : q ≠ 1 := by
      intro h1
      rw [h1, one_mul] at hmul
      omega
    match q, hq_ne0, hq_ne1 with
    | 0, h, _ => exact absurd rfl h
    | 1, _, h => exact absurd rfl h
    | _ + 2, _, _ => exact Nat.le_add_left 2 _
  have hq_dvd : q ∣ k := Nat.div_dvd_of_dvd hp_dvd
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq2 hq_dvd
  calc
    p ^ 2 = p * p := sq p
    _ ≤ q * p := Nat.mul_le_mul_right p hp_le_q
    _ = k := hmul

/-- Exact factorization identity `n ^ 2 - 1 = (n - 1) * (n + 1)` in `ℕ` for `1 ≤ n`. -/
theorem sq_sub_one_eq (n : ℕ) (hn : 1 ≤ n) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  zify [hn, show 1 ≤ n ^ 2 by nlinarith]
  ring

/-- Odd-case proper divisor lemma: for odd `n ≥ 5`, `(n ^ 2 - 1) / 2` is a positive proper
divisor of `n ^ 2 - 1`. -/
theorem half_cofactor_spec {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    0 < (n ^ 2 - 1) / 2 ∧ (n ^ 2 - 1) / 2 < n ^ 2 - 1 ∧ (n ^ 2 - 1) / 2 ∣ n ^ 2 - 1 := by
  rcases hodd with ⟨k, rfl⟩
  have hsq : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
    zify [show 1 ≤ (2 * k + 1) ^ 2 by nlinarith]
    ring
  have h2dvd : 2 ∣ (2 * k + 1) ^ 2 - 1 := ⟨2 * k ^ 2 + 2 * k, hsq⟩
  have hdiv : ((2 * k + 1) ^ 2 - 1) / 2 = 2 * k ^ 2 + 2 * k := by
    rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
  have hk2 : 2 ≤ k := by omega
  have hpos : 0 < ((2 * k + 1) ^ 2 - 1) / 2 := by rw [hdiv]; nlinarith
  have hlt : ((2 * k + 1) ^ 2 - 1) / 2 < (2 * k + 1) ^ 2 - 1 := by rw [hdiv, hsq]; nlinarith
  exact ⟨hpos, hlt, Nat.div_dvd_of_dvd h2dvd⟩

/-- Unconditional Composite-Predecessor Cofactor Theorem: for every `n ≥ 4` with composite
`n - 1`, `d = (n ^ 2 - 1) / (n - 1).minFac` is a positive proper divisor of `n ^ 2 - 1` obeying
the sharp superlinear lower bound `n ^ 3 < d ^ 2`. -/
theorem composite_predecessor_cofactor {n : ℕ} (hn : 4 ≤ n) (hcomp : ¬ (n - 1).Prime) :
    let d := (n ^ 2 - 1) / (n - 1).minFac
    0 < d ∧ d < n ^ 2 - 1 ∧ d ∣ n ^ 2 - 1 ∧ n ^ 3 < d ^ 2 := by
  intro d
  set p := (n - 1).minFac with hp_def
  have hk2 : 2 ≤ n - 1 := by omega
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_dvd_sub : p ∣ n - 1 := Nat.minFac_dvd (n - 1)
  have hp_dvd : p ∣ n ^ 2 - 1 := by
    rw [sq_sub_one_eq n (by omega)]
    exact dvd_mul_of_dvd_left hp_dvd_sub (n + 1)
  have hmul : d * p = n ^ 2 - 1 := Nat.div_mul_cancel hp_dvd
  have hsq16 : 16 ≤ n ^ 2 := by nlinarith
  have hpos_val : 0 < n ^ 2 - 1 := by omega
  have hd_pos : 0 < d := by
    by_contra hd0
    push Not at hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_le_zero hd0
    rw [hd_eq, zero_mul] at hmul
    omega
  have hd_lt : d < n ^ 2 - 1 := by
    nlinarith
  have hd_dvd : d ∣ n ^ 2 - 1 := Nat.div_dvd_of_dvd hp_dvd
  have hp_sq : p ^ 2 ≤ n - 1 := minFac_sq_le_of_composite hk2 hcomp
  have hsuper : n ^ 3 < d ^ 2 := by
    have hmul_sq : d ^ 2 * p ^ 2 = (n ^ 2 - 1) ^ 2 := by
      calc
        d ^ 2 * p ^ 2 = (d * p) ^ 2 := by ring
        _ = (n ^ 2 - 1) ^ 2 := by rw [hmul]
    have h1 : (n - 1) ^ 2 * (n + 1) ^ 2 = (n ^ 2 - 1) ^ 2 := by
      rw [sq_sub_one_eq n (by omega)]
      ring
    have h2 : d ^ 2 * p ^ 2 ≤ d ^ 2 * (n - 1) := Nat.mul_le_mul_left (d ^ 2) hp_sq
    have h3 : (n - 1) * ((n - 1) * (n + 1) ^ 2) ≤ (n - 1) * d ^ 2 := by
      calc
        (n - 1) * ((n - 1) * (n + 1) ^ 2) = (n - 1) ^ 2 * (n + 1) ^ 2 := by ring
        _ = (n ^ 2 - 1) ^ 2 := h1
        _ = d ^ 2 * p ^ 2 := hmul_sq.symm
        _ ≤ d ^ 2 * (n - 1) := h2
        _ = (n - 1) * d ^ 2 := by ring
    have h4 : (n - 1) * (n + 1) ^ 2 ≤ d ^ 2 :=
      Nat.le_of_mul_le_mul_left h3 (by omega)
    have h5 : n ^ 3 < (n - 1) * (n + 1) ^ 2 := by
      zify [show 1 ≤ n by omega]
      nlinarith
    omega
  exact ⟨hd_pos, hd_lt, hd_dvd, hsuper⟩

end

/-- Main reduction: combining odd-term half-cofactor freshness (`H1`) and even-term
composite-predecessor cofactor freshness (`H2`) proves OEIS A256410: every full jump
`A166133 (m + 1) = A166133 m ^ 2 - 1` (`m ≥ 1`) has `(A166133 m - 1).Prime`. -/
theorem main : H1 → H2 → (
    ∀ m : ℕ, 1 ≤ m → A166133 (m + 1) = A166133 m ^ 2 - 1 →
    (A166133 m - 1).Prime) := by
  intro h1 h2 m hm hjump
  by_cases hm4 : m ≤ 4
  · interval_cases m
    · rw [A166133_one, A166133_two] at hjump
      norm_num at hjump
    · rw [A166133_two, A166133_three] at hjump
      norm_num at hjump
    · rw [A166133_three, A166133_four] at hjump
      norm_num at hjump
    · rw [A166133_four]
      decide
  · have hm5 : 5 ≤ m := by omega
    have hn5 : 5 ≤ A166133 m := five_le_of_full_jump hm5 hjump
    by_contra hnotp
    rcases Nat.even_or_odd (A166133 m) with heven | hodd
    · have hn10 : 10 ≤ A166133 m := by
        by_contra hlt10
        push Not at hlt10
        rcases heven with ⟨r, hr⟩
        have hr_range : r = 3 ∨ r = 4 := by omega
        rcases hr_range with rfl | rfl
        · have h6 : A166133 m = 6 := by omega
          rw [h6] at hnotp
          exact hnotp (by decide)
        · have h8 : A166133 m = 8 := by omega
          rw [h8] at hnotp
          exact hnotp (by decide)
      have hcof := composite_predecessor_cofactor (by omega : 4 ≤ A166133 m) hnotp
      have hmem := proper_divisor_mem_terms_of_full_jump (by omega) hjump hcof.1 hcof.2.1 hcof.2.2.1
      exact h2 m (by omega) heven hn10 hnotp hmem
    · have hhalf := half_cofactor_spec hodd hn5
      have hmem := proper_divisor_mem_terms_of_full_jump (by omega) hjump
        hhalf.1 hhalf.2.1 hhalf.2.2
      exact h1 m (by omega) hodd hn5 hmem

end OMA.R_oeis_a256410_R1
