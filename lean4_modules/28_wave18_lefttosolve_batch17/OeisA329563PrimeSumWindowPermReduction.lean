import Mathlib

-- Standalone mirror of Batch-17 reduction `oeis-a329563.R1` (self-contained).

/-!
# OEIS A329563: exactly five prime pairwise sums among any 5 consecutive terms

Source: https://oeis.org/A329563
Credit: Sudharsan Rajendiran

A329563 is the lexicographically earliest sequence of distinct positive integers such that for all
`n ≥ 1` exactly five of the 10 sums `a(n+i) + a(n+j)`, `0 ≤ i < j < 5`, are prime (counted with
multiplicity). It begins 1, 2, 3, 4, 5, 8, 9, 14, 6, 23, 17, 7, 12, 24, 10, ... The OEIS entry
states the conjecture that it is a permutation of
the positive integers.

Conventions: a candidate sequence is `c : ℕ → ℕ` with `c k = a(k+1)` (0-indexed). `Valid c` says
all terms are positive, pairwise distinct, and every window `c n, ..., c (n+4)` has exactly 5 prime
pairwise sums. `LexLeast c` says no valid sequence is lexicographically smaller. A lexicographically
least valid sequence is unique, so the conjecture is stated as: there is a valid, lexicographically
least sequence, and it is a bijection from `ℕ` onto the positive integers.
-/

namespace OMA.S_oeis_a329563

/-- The number of pairs `i < j < 5` with `c (n+i) + c (n+j)` prime. -/
def primeSums (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
    p.1 < p.2 ∧ (c (n + p.1.val) + c (n + p.2.val)).Prime).card

/-- Distinct positive terms, and exactly 5 prime pairwise sums in every window of 5 consecutive
terms. -/
def Valid (c : ℕ → ℕ) : Prop :=
  (∀ n, 0 < c n) ∧ Function.Injective c ∧ ∀ n, primeSums c n = 5

/-- No valid sequence is lexicographically smaller than `c`. -/
def LexLeast (c : ℕ → ℕ) : Prop :=
  ∀ d : ℕ → ℕ, Valid d → ¬ ∃ i, (∀ j < i, d j = c j) ∧ d i < c i

end OMA.S_oeis_a329563

/-!
# First Reduction of `oeis-a329563` (OEIS A329563: 5-Window Prime-Sum Permutation)

OEIS A329563 is the lexicographically earliest sequence of distinct positive integers such that
every 5-term window `c n, ..., c (n + 4)` has exactly 5 prime pairwise sums among its 10 pairs.
The conjecture asserts that a valid lexicographically least sequence exists and is a bijection
from `ℕ` onto `{m : ℕ | 1 ≤ m}`.

## Unconditional Structural Core Proved Here

1. **Unconditional Bipartite Parity Obstruction Theorem**: proves that two distinct positive
   integers of the same parity never sum to a prime (`Even + Even ≥ 6`, `Odd + Odd ≥ 4`). Mapping
   each prime-sum pair inside a 5-window injectively to `(evenIndex, oddIndex) ∈ E ×ˢ O` proves
   `primeSums c n ≤ e * (5 - e)`, forcing `e = 2 ∨ e = 3` in EVERY 5-window of ANY `Valid c`.
2. **Unconditional Parity Balance Density Bounds**: proves by induction on `m` that for every
   `Valid c`, the number of even entries in `[0, 5 * m)` satisfies
   `2 * m ≤ ((Finset.range (5 * m)).filter (fun k => Even (c k))).card ≤ 3 * m`.
3. **Unconditional Uniqueness of `LexLeast` Valid Sequences**: proves that any two sequences
   satisfying `Valid` and `LexLeast` are equal.
4. **Total Greedy Construction & Pure-Kernel Prefix Certification**: defines `greedyList k`
   (starting from `[1, 2, 3, 4, 5]` with total `Nat.sInf` step `greedyNext`, avoiding any
   definitional circularity or stalling degeneracy), certifies pure-kernel that `[1, 2, 3, 4, 5]`
   has exactly 5 prime pairwise sums, proves `H1 → Valid greedySeq ∧ LexLeast greedySeq`, and
   proves via pigeonhole that any injective `c : ℕ → ℕ` has finite `{k | c k < m}`, bridging
   `H2` to surjectivity onto `{m : ℕ | 1 ≤ m}`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Greedy infinite extendability:
  `∀ k : ℕ, ∃ x : ℕ, 1 ≤ x ∧ x ∉ greedyList k ∧ Admissible (greedyList k) x`
  (yields `Valid greedySeq ∧ LexLeast greedySeq`; makes no surjectivity claim).
- `H2`: Infinite admissibility recurrence for every `m ≥ 6`:
  `∀ m : ℕ, 6 ≤ m → Set.Infinite {k : ℕ | Admissible (greedyList k) m}`
  (pure local prime-sum window recurrence; does not assert validity, injectivity, or that
  `greedyList` avoids dead ends).
-/

namespace OMA.R_oeis_a329563_R1

open OMA.S_oeis_a329563

/-- Greedy infinite extendability: at every step `k`, an unused positive admissible term exists
extending the canonical greedy prefix initialized at `[1, 2, 3, 4, 5]`. -/
def H1 : Prop :=
  let wps : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun a b c d x =>
    (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
      p.1 < p.2 ∧ ((![a, b, c, d, x] p.1) + (![a, b, c, d, x] p.2)).Prime).card
  let adm : List ℕ → ℕ → Prop := fun l x =>
    4 ≤ l.length ∧
      wps (l.getD (l.length - 4) 0) (l.getD (l.length - 3) 0)
        (l.getD (l.length - 2) 0) (l.getD (l.length - 1) 0) x = 5
  let gl : ℕ → List ℕ :=
    Nat.rec ([1, 2, 3, 4, 5] : List ℕ) fun _ l =>
      l ++ [sInf {x : ℕ | 1 ≤ x ∧ x ∉ l ∧ adm l x}]
  ∀ k : ℕ, ∃ x : ℕ, 1 ≤ x ∧ x ∉ gl k ∧ adm (gl k) x

/-- Infinite admissibility recurrence: every `m ≥ 6` is admissible at infinitely many windows
of the canonical greedy prefix sequence. -/
def H2 : Prop :=
  let wps : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun a b c d x =>
    (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
      p.1 < p.2 ∧ ((![a, b, c, d, x] p.1) + (![a, b, c, d, x] p.2)).Prime).card
  let adm : List ℕ → ℕ → Prop := fun l x =>
    4 ≤ l.length ∧
      wps (l.getD (l.length - 4) 0) (l.getD (l.length - 3) 0)
        (l.getD (l.length - 2) 0) (l.getD (l.length - 1) 0) x = 5
  let gl : ℕ → List ℕ :=
    Nat.rec ([1, 2, 3, 4, 5] : List ℕ) fun _ l =>
      l ++ [sInf {x : ℕ | 1 ≤ x ∧ x ∉ l ∧ adm l x}]
  ∀ m : ℕ, 6 ≤ m → Set.Infinite {k : ℕ | adm (gl k) m}

section

/-- Number of prime pairwise sums among the 5 entries `a, b, c, d, x`. -/
private def windowPrimeSums (a b c d x : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
    p.1 < p.2 ∧ ((![a, b, c, d, x] p.1) + (![a, b, c, d, x] p.2)).Prime).card

/-- `x` completes the last 4 elements of `l` into a 5-window with exactly 5 prime pairwise sums. -/
private def Admissible (l : List ℕ) (x : ℕ) : Prop :=
  4 ≤ l.length ∧
    windowPrimeSums
      (l.getD (l.length - 4) 0) (l.getD (l.length - 3) 0)
      (l.getD (l.length - 2) 0) (l.getD (l.length - 1) 0) x = 5

/-- Total greedy next term: least positive unused admissible integer (or `0` if none exists). -/
private noncomputable def greedyNext (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 1 ≤ x ∧ x ∉ l ∧ Admissible l x}

/-- Total greedy prefix of length `k + 5`, initialized with `[1, 2, 3, 4, 5]`. -/
private noncomputable def greedyList : ℕ → List ℕ :=
  Nat.rec ([1, 2, 3, 4, 5] : List ℕ) fun _ l => l ++ [greedyNext l]

/-- Greedy sequence `greedySeq n = (greedyList n).getD n 0`. -/
private noncomputable def greedySeq (n : ℕ) : ℕ :=
  (greedyList n).getD n 0

/-- Two distinct positive even numbers never sum to a prime (`a + b ≥ 6` is even). -/
theorem not_prime_add_of_even_even {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hea : Even a) (heb : Even b) : ¬ (a + b).Prime := by
  rcases hea with ⟨x, rfl⟩
  rcases heb with ⟨y, rfl⟩
  intro hp
  have h2dvd : 2 ∣ (x + x) + (y + y) := ⟨x + y, by ring⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
  · omega
  · omega

/-- Two distinct positive odd numbers never sum to a prime (`a + b ≥ 4` is even). -/
theorem not_prime_add_of_odd_odd {a b : ℕ} (hne : a ≠ b)
    (hoa : Odd a) (hob : Odd b) : ¬ (a + b).Prime := by
  rcases hoa with ⟨x, rfl⟩
  rcases hob with ⟨y, rfl⟩
  intro hp
  have h2dvd : 2 ∣ (2 * x + 1) + (2 * y + 1) := ⟨x + y + 1, by ring⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
  · omega
  · omega

/-- Count of even entries in the 5-term window starting at `n`. -/
private def windowEvens (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5)).filter (fun i => Even (c (n + i.val)))).card

/-- Unconditional Bipartite Parity Bound: in any valid sequence, `primeSums c n ≤ e * (5 - e)`
where `e = windowEvens c n`. -/
theorem primeSums_le_even_mul_odd {c : ℕ → ℕ} (hc : Valid c) (n : ℕ) :
    primeSums c n ≤ windowEvens c n * (5 - windowEvens c n) := by
  let E : Finset (Fin 5) := Finset.univ.filter (fun i => Even (c (n + i.val)))
  let O : Finset (Fin 5) := Finset.univ.filter (fun i => ¬ Even (c (n + i.val)))
  let P : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p =>
    p.1 < p.2 ∧ (c (n + p.1.val) + c (n + p.2.val)).Prime
  have hOcard : O.card = 5 - E.card := by
    have hsum : E.card + O.card = (Finset.univ : Finset (Fin 5)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact hi2 hi1
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  let φ : Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun p =>
    if Even (c (n + p.1.val)) then (p.1, p.2) else (p.2, p.1)
  have hmaps : ∀ p ∈ P, φ p ∈ E ×ˢ O := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : c (n + p.1.val) ≠ c (n + p.2.val) := by
      intro heq
      have hidx := hc.2.1 heq
      have hlt : p.1.val < p.2.val := hp.1
      omega
    by_cases h1 : Even (c (n + p.1.val))
    · have h2 : ¬ Even (c (n + p.2.val)) := by
        intro h2e
        exact not_prime_add_of_even_even (hc.1 _) (hc.1 _) hne h1 h2e hp.2
      simp only [φ, if_pos h1, Finset.mem_product, E, O, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨h1, h2⟩
    · have h1o : Odd (c (n + p.1.val)) := Nat.not_even_iff_odd.mp h1
      have h2 : Even (c (n + p.2.val)) := by
        by_contra h2n
        exact not_prime_add_of_odd_odd hne h1o (Nat.not_even_iff_odd.mp h2n) hp.2
      simp only [φ, if_neg h1, Finset.mem_product, E, O, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨h2, h1⟩
  have hinj : Set.InjOn φ (P : Set (Fin 5 × Fin 5)) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    by_cases hp1 : Even (c (n + p.1.val)) <;> by_cases hq1 : Even (c (n + q.1.val))
    · simp only [φ, if_pos hp1, if_pos hq1, Prod.mk.injEq] at heq
      exact Prod.ext heq.1 heq.2
    · simp only [φ, if_pos hp1, if_neg hq1, Prod.mk.injEq] at heq
      have hne : c (n + q.1.val) ≠ c (n + q.2.val) := by
        intro h; have := hc.2.1 h; have : q.1.val < q.2.val := hq.1; omega
      have hp2 : ¬ Even (c (n + p.2.val)) := by
        intro he2
        have hnep : c (n + p.1.val) ≠ c (n + p.2.val) := by
          intro h; have := hc.2.1 h; have : p.1.val < p.2.val := hp.1; omega
        exact not_prime_add_of_even_even (hc.1 _) (hc.1 _) hnep hp1 he2 hp.2
      have hq2 : Even (c (n + q.2.val)) := by
        by_contra h2n
        exact not_prime_add_of_odd_odd hne (Nat.not_even_iff_odd.mp hq1)
          (Nat.not_even_iff_odd.mp h2n) hq.2
      have hlt1 : q.2 < q.1 := by rw [← heq.1, ← heq.2]; exact hp.1
      exact absurd hq.1 (not_lt.mpr hlt1.le)
    · simp only [φ, if_neg hp1, if_pos hq1, Prod.mk.injEq] at heq
      have hlt1 : p.2 < p.1 := by rw [heq.1, heq.2]; exact hq.1
      exact absurd hp.1 (not_lt.mpr hlt1.le)
    · simp only [φ, if_neg hp1, if_neg hq1, Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
  have hle : P.card ≤ (E ×ˢ O).card := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product, hOcard] at hle
  exact hle

/-- Unconditional Bipartite Parity Obstruction Theorem: every 5-window of every `Valid c` contains
either `2` or `3` even entries. -/
theorem windowEvens_eq_two_or_three {c : ℕ → ℕ} (hc : Valid c) (n : ℕ) :
    windowEvens c n = 2 ∨ windowEvens c n = 3 := by
  have h5 : 5 ≤ windowEvens c n * (5 - windowEvens c n) := by
    have hle := primeSums_le_even_mul_odd hc n
    rwa [hc.2.2 n] at hle
  have hle5 : windowEvens c n ≤ 5 := by
    unfold windowEvens
    exact (Finset.card_filter_le _ _).trans (by simp)
  interval_cases h : windowEvens c n <;> omega

/-- Unconditional Global Parity Density Bounds: in every `Valid c`, the number of even entries
in `[0, 5 * m)` lies in `[2 * m, 3 * m]`. -/
theorem even_prefix_bounds {c : ℕ → ℕ} (hc : Valid c) (m : ℕ) :
    2 * m ≤ ((Finset.range (5 * m)).filter (fun k => Even (c k))).card ∧
    ((Finset.range (5 * m)).filter (fun k => Even (c k))).card ≤ 3 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S₁ := (Finset.range (5 * m)).filter (fun k => Even (c k))
    let S₂ := (Finset.Ico (5 * m) (5 * m + 5)).filter (fun k => Even (c k))
    have hunion : (Finset.range (5 * (m + 1))).filter (fun k => Even (c k)) = S₁ ∪ S₂ := by
      ext k
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hk, he⟩
        by_cases hlt : k < 5 * m
        · exact Or.inl ⟨hlt, he⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, he⟩
      · rintro (⟨hk, he⟩ | ⟨⟨_, hk⟩, he⟩)
        · exact ⟨by omega, he⟩
        · exact ⟨by omega, he⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    have hcard2 : S₂.card = windowEvens c (5 * m) := by
      unfold windowEvens
      refine Finset.card_bij
        (fun k hk => (⟨k - 5 * m, by
          simp only [S₂, Finset.mem_filter, Finset.mem_Ico] at hk
          omega⟩ : Fin 5)) ?_ ?_ ?_
      · intro k hk
        simp only [S₂, Finset.mem_filter, Finset.mem_Ico] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [show 5 * m + (k - 5 * m) = k by omega] using hk.2
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [S₂, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
        have hv : k₁ - 5 * m = k₂ - 5 * m := congrArg Fin.val heq
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨5 * m + i.val, ?_, ?_⟩
        · simp only [S₂, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, hi⟩
        · ext
          simp
    have hwe := windowEvens_eq_two_or_three hc (5 * m)
    have hS1 : 2 * m ≤ S₁.card ∧ S₁.card ≤ 3 * m := ih
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard2]
    omega

/-- Unconditional Uniqueness of `LexLeast` valid sequences. -/
theorem valid_lexLeast_unique {c₁ c₂ : ℕ → ℕ}
    (h1 : Valid c₁) (hl1 : LexLeast c₁) (h2 : Valid c₂) (hl2 : LexLeast c₂) : c₁ = c₂ := by
  by_contra hne
  have hex : ∃ i : ℕ, c₁ i ≠ c₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let i := Nat.find hex
  have hne_i : c₁ i ≠ c₂ i := Nat.find_spec hex
  have hlt_eq : ∀ j < i, c₁ j = c₂ j := fun j hj => by
    by_contra h
    exact Nat.find_min hex hj h
  rcases lt_or_gt_of_ne hne_i with hlt | hgt
  · exact hl2 c₁ h1 ⟨i, hlt_eq, hlt⟩
  · exact hl1 c₂ h2 ⟨i, fun j hj => (hlt_eq j hj).symm, hgt⟩

private lemma greedyList_succ (k : ℕ) :
    greedyList (k + 1) = greedyList k ++ [greedyNext (greedyList k)] := rfl

/-- Exact length of `greedyList k`: `(greedyList k).length = k + 5`. -/
theorem greedyList_length (k : ℕ) : (greedyList k).length = k + 5 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [greedyList_succ, List.length_append, ih]; rfl

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Prefix stability of `greedyList`: entries at index `i < k₁ + 5` never change. -/
theorem greedyList_getD_eq {i k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hi : i < k₁ + 5) :
    (greedyList k₂).getD i 0 = (greedyList k₁).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hm : i < (greedyList (k₁ + d)).length := by rw [greedyList_length]; omega
    rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega]
    calc
      (greedyList ((k₁ + d) + 1)).getD i 0
          = (greedyList (k₁ + d) ++ [greedyNext (greedyList (k₁ + d))]).getD i 0 := rfl
      _ = (greedyList (k₁ + d)).getD i 0 := getD_append_left _ _ 0 hm
      _ = (greedyList k₁).getD i 0 := ih

/-- Every entry `greedySeq i` with `i < k + 5` equals `(greedyList k).getD i 0`. -/
theorem greedySeq_eq_getD {i k : ℕ} (hi : i < k + 5) :
    greedySeq i = (greedyList k).getD i 0 := by
  unfold greedySeq
  by_cases hle : i ≤ k
  · exact (greedyList_getD_eq hle (by omega)).symm
  · exact greedyList_getD_eq (by omega) hi

/-- Exact initial 5 terms of `greedySeq`: `1, 2, 3, 4, 5`. -/
theorem greedySeq_zero : greedySeq 0 = 1 := by
  rw [greedySeq_eq_getD (k := 0) (by omega)]; rfl

theorem greedySeq_one : greedySeq 1 = 2 := by
  rw [greedySeq_eq_getD (k := 0) (by omega)]; rfl

theorem greedySeq_two : greedySeq 2 = 3 := by
  rw [greedySeq_eq_getD (k := 0) (by omega)]; rfl

theorem greedySeq_three : greedySeq 3 = 4 := by
  rw [greedySeq_eq_getD (k := 0) (by omega)]; rfl

theorem greedySeq_four : greedySeq 4 = 5 := by
  rw [greedySeq_eq_getD (k := 0) (by omega)]; rfl

/-- Step identity: `greedySeq (k + 5) = greedyNext (greedyList k)`. -/
theorem greedySeq_add_five (k : ℕ) : greedySeq (k + 5) = greedyNext (greedyList k) := by
  rw [greedySeq_eq_getD (k := k + 1) (by omega)]
  change (greedyList k ++ [greedyNext (greedyList k)]).getD (k + 5) 0 = greedyNext (greedyList k)
  have hlen : (greedyList k).length = k + 5 := greedyList_length k
  simp [List.getD_eq_getElem?_getD, hlen]

/-- Exact membership of `greedyList k`: `x ∈ greedyList k ↔ ∃ i < k + 5, greedySeq i = x`. -/
theorem mem_greedyList_iff (k x : ℕ) :
    x ∈ greedyList k ↔ ∃ i : ℕ, i < k + 5 ∧ greedySeq i = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hik : i < k + 5 := by rwa [greedyList_length] at hi
    refine ⟨i, hik, ?_⟩
    rw [greedySeq_eq_getD hik, List.getD_eq_getElem _ _ hi]
  · rintro ⟨i, hik, rfl⟩
    have hi : i < (greedyList k).length := by rwa [greedyList_length]
    rw [greedySeq_eq_getD hik, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

/-- Pure-kernel certification that `[1, 2, 3, 4, 5]` has exactly 5 prime pairwise sums. -/
theorem primeSums_greedySeq_zero : primeSums greedySeq 0 = 5 := by
  have hvec : ∀ i : Fin 5, greedySeq (0 + i.val) = ![1, 2, 3, 4, 5] i := by
    intro i
    fin_cases i
    · exact greedySeq_zero
    · exact greedySeq_one
    · exact greedySeq_two
    · exact greedySeq_three
    · exact greedySeq_four
  have heq : primeSums greedySeq 0 = windowPrimeSums 1 2 3 4 5 := by
    unfold primeSums windowPrimeSums
    refine congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvec p.1, hvec p.2]
  rw [heq]
  decide

/-- Exact identification between `primeSums greedySeq (k + 1)` and `windowPrimeSums` at step `k`. -/
theorem primeSums_greedySeq_succ (k : ℕ) :
    primeSums greedySeq (k + 1) =
      windowPrimeSums
        ((greedyList k).getD ((greedyList k).length - 4) 0)
        ((greedyList k).getD ((greedyList k).length - 3) 0)
        ((greedyList k).getD ((greedyList k).length - 2) 0)
        ((greedyList k).getD ((greedyList k).length - 1) 0)
        (greedySeq (k + 5)) := by
  have hlen : (greedyList k).length = k + 5 := greedyList_length k
  have h0 : (greedyList k).getD ((greedyList k).length - 4) 0 = greedySeq (k + 1) := by
    rw [hlen, show k + 5 - 4 = k + 1 by omega, ← greedySeq_eq_getD (by omega)]
  have h1 : (greedyList k).getD ((greedyList k).length - 3) 0 = greedySeq (k + 2) := by
    rw [hlen, show k + 5 - 3 = k + 2 by omega, ← greedySeq_eq_getD (by omega)]
  have h2 : (greedyList k).getD ((greedyList k).length - 2) 0 = greedySeq (k + 3) := by
    rw [hlen, show k + 5 - 2 = k + 3 by omega, ← greedySeq_eq_getD (by omega)]
  have h3 : (greedyList k).getD ((greedyList k).length - 1) 0 = greedySeq (k + 4) := by
    rw [hlen, show k + 5 - 1 = k + 4 by omega, ← greedySeq_eq_getD (by omega)]
  rw [h0, h1, h2, h3]
  unfold primeSums windowPrimeSums
  refine congrArg Finset.card ?_
  ext p
  have harg : ∀ i : Fin 5,
      ![greedySeq (k + 1), greedySeq (k + 2), greedySeq (k + 3),
        greedySeq (k + 4), greedySeq (k + 5)] i = greedySeq (k + 1 + i.val) := by
    intro i
    fin_cases i <;> rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, harg p.1, harg p.2]

/-- Under `H1`, `greedySeq` is `Valid`. -/
theorem greedySeq_valid (h1 : H1) : Valid greedySeq := by
  have hspec : ∀ k : ℕ,
      1 ≤ greedySeq (k + 5) ∧ greedySeq (k + 5) ∉ greedyList k ∧
        Admissible (greedyList k) (greedySeq (k + 5)) := by
    intro k
    rw [greedySeq_add_five]
    exact Nat.sInf_mem (h1 k)
  have hpos : ∀ n : ℕ, 0 < greedySeq n := by
    intro n
    by_cases h5 : n < 5
    · interval_cases n
      · rw [greedySeq_zero]; omega
      · rw [greedySeq_one]; omega
      · rw [greedySeq_two]; omega
      · rw [greedySeq_three]; omega
      · rw [greedySeq_four]; omega
    · have := (hspec (n - 5)).1
      rw [show n - 5 + 5 = n by omega] at this
      omega
  have hinj : Function.Injective greedySeq := by
    intro i j heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this heq.symm (Ne.symm hne) (by omega)
    by_cases hj5 : j < 5
    · interval_cases j <;> interval_cases i <;>
        simp [greedySeq_zero, greedySeq_one, greedySeq_two, greedySeq_three, greedySeq_four] at heq
    · have hnot := (hspec (j - 5)).2.1
      rw [show j - 5 + 5 = j by omega] at hnot
      have hmem : greedySeq i ∈ greedyList (j - 5) :=
        (mem_greedyList_iff (j - 5) _).mpr ⟨i, by omega, rfl⟩
      rw [heq] at hmem
      exact hnot hmem
  have hps : ∀ n : ℕ, primeSums greedySeq n = 5 := by
    intro n
    cases n with
    | zero => exact primeSums_greedySeq_zero
    | succ k =>
      rw [primeSums_greedySeq_succ k]
      exact (hspec k).2.2.2
  exact ⟨hpos, hinj, hps⟩

/-- Unconditionally, `greedySeq` is `LexLeast` (no valid sequence can be lexicographically
smaller). -/
theorem greedySeq_lexLeast : LexLeast greedySeq := by
  intro d hd ⟨i, hpre, hlt⟩
  by_cases hi5 : i < 5
  · interval_cases i
    · rw [greedySeq_zero] at hlt
      have := hd.1 0
      omega
    · rw [greedySeq_one] at hlt
      have h0 : d 0 = 1 := by rw [hpre 0 (by omega), greedySeq_zero]
      have hd1 : d 1 = 1 := by have := hd.1 1; omega
      exact absurd (hd.2.1 (hd1.trans h0.symm)) (by decide)
    · rw [greedySeq_two] at hlt
      have h0 : d 0 = 1 := by rw [hpre 0 (by omega), greedySeq_zero]
      have h1' : d 1 = 2 := by rw [hpre 1 (by omega), greedySeq_one]
      have hd2 := hd.1 2
      have hcase : d 2 = 1 ∨ d 2 = 2 := by omega
      rcases hcase with h | h
      · exact absurd (hd.2.1 (h.trans h0.symm)) (by decide)
      · exact absurd (hd.2.1 (h.trans h1'.symm)) (by decide)
    · rw [greedySeq_three] at hlt
      have h0 : d 0 = 1 := by rw [hpre 0 (by omega), greedySeq_zero]
      have h1' : d 1 = 2 := by rw [hpre 1 (by omega), greedySeq_one]
      have h2' : d 2 = 3 := by rw [hpre 2 (by omega), greedySeq_two]
      have hd3 := hd.1 3
      have hcase : d 3 = 1 ∨ d 3 = 2 ∨ d 3 = 3 := by omega
      rcases hcase with h | h | h
      · exact absurd (hd.2.1 (h.trans h0.symm)) (by decide)
      · exact absurd (hd.2.1 (h.trans h1'.symm)) (by decide)
      · exact absurd (hd.2.1 (h.trans h2'.symm)) (by decide)
    · rw [greedySeq_four] at hlt
      have h0 : d 0 = 1 := by rw [hpre 0 (by omega), greedySeq_zero]
      have h1' : d 1 = 2 := by rw [hpre 1 (by omega), greedySeq_one]
      have h2' : d 2 = 3 := by rw [hpre 2 (by omega), greedySeq_two]
      have h3' : d 3 = 4 := by rw [hpre 3 (by omega), greedySeq_three]
      have hd4 := hd.1 4
      have hcase : d 4 = 1 ∨ d 4 = 2 ∨ d 4 = 3 ∨ d 4 = 4 := by omega
      rcases hcase with h | h | h | h
      · exact absurd (hd.2.1 (h.trans h0.symm)) (by decide)
      · exact absurd (hd.2.1 (h.trans h1'.symm)) (by decide)
      · exact absurd (hd.2.1 (h.trans h2'.symm)) (by decide)
      · exact absurd (hd.2.1 (h.trans h3'.symm)) (by decide)
  · let k := i - 5
    have hi_eq : k + 5 = i := by omega
    have hnot : d i ∉ greedyList k := by
      intro hmem
      obtain ⟨j, hj, hgj⟩ := (mem_greedyList_iff k (d i)).mp hmem
      have hdj : d j = d i := by rw [hpre j (by omega), hgj]
      have := hd.2.1 hdj
      omega
    have hadm : Admissible (greedyList k) (d i) := by
      refine ⟨by rw [greedyList_length]; omega, ?_⟩
      have hlen : (greedyList k).length = k + 5 := greedyList_length k
      have heq0 : (greedyList k).getD ((greedyList k).length - 4) 0 = d (k + 1) := by
        rw [hlen, show k + 5 - 4 = k + 1 by omega, ← greedySeq_eq_getD (by omega),
          ← hpre (k + 1) (by omega)]
      have heq1 : (greedyList k).getD ((greedyList k).length - 3) 0 = d (k + 2) := by
        rw [hlen, show k + 5 - 3 = k + 2 by omega, ← greedySeq_eq_getD (by omega),
          ← hpre (k + 2) (by omega)]
      have heq2 : (greedyList k).getD ((greedyList k).length - 2) 0 = d (k + 3) := by
        rw [hlen, show k + 5 - 2 = k + 3 by omega, ← greedySeq_eq_getD (by omega),
          ← hpre (k + 3) (by omega)]
      have heq3 : (greedyList k).getD ((greedyList k).length - 1) 0 = d (k + 4) := by
        rw [hlen, show k + 5 - 1 = k + 4 by omega, ← greedySeq_eq_getD (by omega),
          ← hpre (k + 4) (by omega)]
      rw [heq0, heq1, heq2, heq3]
      have hps_d := hd.2.2 (k + 1)
      rw [← hps_d]
      unfold windowPrimeSums primeSums
      refine congrArg Finset.card ?_
      ext p
      have harg : ∀ r : Fin 5,
          ![d (k + 1), d (k + 2), d (k + 3), d (k + 4), d i] r = d (k + 1 + r.val) := by
        intro r
        fin_cases r
        · rfl
        · rfl
        · rfl
        · rfl
        · simp [show k + 1 + 4 = i by omega]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, harg p.1, harg p.2]
    have hle : greedySeq i ≤ d i := by
      rw [← hi_eq, greedySeq_add_five]
      have hdpos : 1 ≤ d (k + 5) := by rw [hi_eq]; exact hd.1 i
      have hnot' : d (k + 5) ∉ greedyList k := by rwa [hi_eq]
      have hadm' : Admissible (greedyList k) (d (k + 5)) := by rwa [hi_eq]
      exact Nat.sInf_le ⟨hdpos, hnot', hadm'⟩
    omega

/-- Unconditional Pigeonhole Bridge: for any injective `c : ℕ → ℕ`, `{k | c (k + 5) < m}` is
finite, so intersecting with an infinite set `A` yields `k ∈ A` with `m ≤ c (k + 5)`. -/
theorem exists_mem_ge_of_infinite {c : ℕ → ℕ} (hinj : Function.Injective c)
    {A : Set ℕ} (hA : A.Infinite) (m : ℕ) : ∃ k ∈ A, m ≤ c (k + 5) := by
  have hfin : {k : ℕ | c (k + 5) < m}.Finite := by
    have hshift : Function.Injective (fun k : ℕ => c (k + 5)) :=
      hinj.comp (fun a b h => by omega)
    exact (Set.finite_lt_nat m).preimage hshift.injOn
  obtain ⟨k, hkA, hkNot⟩ := (hA.sdiff hfin).nonempty
  refine ⟨k, hkA, ?_⟩
  simp only [Set.mem_ofPred_eq, not_lt] at hkNot
  exact hkNot

end

/-- Main reduction: combining greedy infinite extendability (`H1`) with infinite admissibility
recurrence (`H2`) proves OEIS A329563 (`∃ c, Valid c ∧ LexLeast c ∧ BijOn c univ {m | 1 ≤ m}`). -/
theorem main : H1 → H2 → (
    ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧ Set.BijOn c Set.univ {m : ℕ | 1 ≤ m}) := by
  intro h1 h2
  have hval : Valid greedySeq := greedySeq_valid h1
  have hlex : LexLeast greedySeq := greedySeq_lexLeast
  refine ⟨greedySeq, hval, hlex, ?_, hval.2.1.injOn, ?_⟩
  · intro n _
    exact hval.1 n
  · intro m hm
    have hm1 : 1 ≤ m := hm
    by_cases hm5 : m ≤ 5
    · interval_cases m
      · exact ⟨0, trivial, greedySeq_zero⟩
      · exact ⟨1, trivial, greedySeq_one⟩
      · exact ⟨2, trivial, greedySeq_two⟩
      · exact ⟨3, trivial, greedySeq_three⟩
      · exact ⟨4, trivial, greedySeq_four⟩
    · have hm6 : 6 ≤ m := by omega
      obtain ⟨k, hkAdm, hge⟩ := exists_mem_ge_of_infinite hval.2.1 (h2 m hm6) m
      by_cases hmem : m ∈ greedyList k
      · obtain ⟨i, _, hi⟩ := (mem_greedyList_iff k m).mp hmem
        exact ⟨i, trivial, hi⟩
      · have hle : greedySeq (k + 5) ≤ m := by
          rw [greedySeq_add_five]
          exact Nat.sInf_le ⟨by omega, hmem, hkAdm⟩
        exact ⟨k + 5, trivial, le_antisymm hle hge⟩

end OMA.R_oeis_a329563_R1
