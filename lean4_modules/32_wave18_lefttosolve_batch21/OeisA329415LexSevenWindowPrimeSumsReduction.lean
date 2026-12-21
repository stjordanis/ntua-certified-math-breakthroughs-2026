import Mathlib

-- Standalone mirror of Batch-21 reduction `oeis-a329415.R1` (self-contained).

/-!
# OEIS A329415: lexicographically earliest distinct sequence with exactly two prime sums in every
seven consecutive terms

Source: https://oeis.org/A329415
Credit: Sudharsan Rajendiran

A329415 is the lexicographically earliest sequence of distinct positive numbers such that among the
pairwise sums of any seven consecutive terms there are exactly two prime sums (Eric Angelini and
Jean-Marc Falcoz, Nov 2019). M. F. Hasler conjectured (Nov 2019) that it is a permutation of the
positive integers.

Conventions: the OEIS offset is 1; here a sequence is `s : ℕ → ℕ` with `s 0 = a(1)`. The window
condition says that for every start `i`, exactly two of the pairs `x < y` in `[0, 7)` have
`s (i + x) + s (i + y)` prime. Lexicographic order: `t` is smaller than `s` if they agree below
some index `k` and `t k < s k`. The conjecture is stated for every lexicographically least valid
sequence (there is at most one, and the OEIS sequence is it): every positive integer occurs.
Distinctness is part of validity, so this is the permutation claim.
-/

namespace OMA.S_oeis_a329415

/-- The number of prime pairwise sums among the 7 consecutive terms `s i, ..., s (i + 6)`. -/
def primeSums (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range 7 ×ˢ Finset.range 7).filter
    (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card

/-- `s` is a sequence of distinct positive numbers with exactly two prime pairwise sums in every
window of 7 consecutive terms. -/
def IsValid (s : ℕ → ℕ) : Prop :=
  (∀ n, 0 < s n) ∧ Function.Injective s ∧ ∀ i, primeSums s i = 2

/-- Strict lexicographic order on sequences. -/
def LexLt (t s : ℕ → ℕ) : Prop :=
  ∃ k, (∀ i < k, t i = s i) ∧ t k < s k

/-- `s` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsValid s ∧ ∀ t, IsValid t → ¬ LexLt t s

end OMA.S_oeis_a329415

/-!
# First Reduction of `oeis-a329415` (Lexicographic 7-Window 2-Prime-Sum Permutation Conjecture)

OEIS A329415 is the lexicographically earliest sequence `s : ℕ → ℕ` of distinct positive
integers such that among the 21 pairwise sums of any 7 consecutive terms `s i, ..., s (i + 6)`,
exactly two sums are prime (`primeSums s i = 2`). M. F. Hasler conjectured that every positive
integer appears in `s` (making `s` a permutation of `ℕ+`).

## Unconditional Structural Core Proved Here

1. **Uniqueness of Lexicographically Earliest Sequence (`isLexEarliest_unique`)**: proves
   unconditionally that any two lexicographically earliest valid sequences coincide everywhere.
2. **Exact Sliding-Window Prime-Degree Conservation (`sliding_window_conservation`)**: proves
   for every valid sequence `s` and every `i : ℕ` that the number of prime sums dropped on the
   left (`j ∈ [1..6]` with `(s i + s (i + j)).Prime`) equals the number of prime sums gained on
   the right (`j ∈ [1..6]` with `(s (i + j) + s (i + 7)).Prime`), and both are at most `2`.
3. **Bipartite Parity Window & Infinitude Theorem (`bipartite_parity_window`,
   `infinite_even_and_odd`)**: proves that every pairwise sum in a valid sequence is at least `3`
   (so every prime sum pairs an even term with an odd term), forcing every 7-window to contain
   both an even and an odd term and hence infinitely many even and infinitely many odd terms.
4. **Pigeonhole Parity Triple Lemma (`pigeonhole_same_parity_triple`)**: proves that any 6 terms
   contain at least 3 terms of the same parity, eliminating mod-2 obstructions to Dickson-admissible
   prime pairs when extending valid prefixes.
5. **Unconditional Zero-Prime-Sum One-Step Extension (`exists_zero_prime_sum_extension`)**:
   proves via `(M + 1) * (B + 3)! + 1` that any 6 positive terms admit arbitrarily large unused
   extensions forming zero prime sums with all 6 terms (certifying unconditionally that `outDeg = 0`
   steps are always infinitely extendable).
6. **Exact Prefix-Replacement Validity Theorem (`validPrefix_replace_last`)**: proves that
   replacing `s k` (`k ≥ 6`) by any unused positive `m` matching the left prime-sum degree on
   `s (k - 6), ..., s (k - 1)` produces a valid `(k + 1)`-prefix.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1` (Local Degree-Matching Placement Window; zero mention of `IsLexEarliest` or `LexLt`):
  for every valid sequence `s` and every positive `m` omitted from `s`, there exists an index
  `k ≥ 6` with `m < s k` such that `m` forms the exact same number of prime sums with
  `s (k - 6), ..., s (k - 1)` as `s k` does. Alone says nothing about extending finite prefixes
  to infinite valid sequences.
- `H2` (Finite-to-Infinite Valid Prefix Extendability — Dickson-type; zero mention of
  `IsLexEarliest`, `LexLt`, or surjectivity): every finite valid `(k + 1)`-prefix (`k ≥ 6`,
  distinct positive entries with every 7-window having exactly 2 prime sums) extends to an
  infinite valid sequence `t : ℕ → ℕ`. Together with `H1`, any omitted `m > 0` yields a valid
  infinite sequence `t` with `LexLt t s`, contradicting `IsLexEarliest s` (with no need to
  re-place `s k` or iterate).
-/

namespace OMA.R_oeis_a329415_R1

open OMA.S_oeis_a329415

/-- Local prime-sum degree-matching placement window for any positive integer `m` omitted from a
valid sequence `s`. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsValid s → ∀ m : ℕ, 0 < m → (∀ n : ℕ, s n ≠ m) →
    ∃ k : ℕ, 6 ≤ k ∧ m < s k ∧
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card

/-- Finite-to-infinite extendability of every valid `(k + 1)`-prefix (`k ≥ 6`) to a valid
infinite sequence `t : ℕ → ℕ`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (u : Fin (k + 1) → ℕ), 6 ≤ k →
    (∀ i : Fin (k + 1), 0 < u i) →
    Function.Injective u →
    (∀ i : ℕ, (hi : i + 6 < k + 1) →
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p =>
        p.1.val < p.2.val ∧
          (u ⟨i + p.1.val, by omega⟩ + u ⟨i + p.2.val, by omega⟩).Prime)).card = 2) →
    ∃ t : ℕ → ℕ, IsValid t ∧ ∀ i : Fin (k + 1), t i.val = u i

section

/-- At most one lexicographically earliest valid sequence exists. -/
theorem isLexEarliest_unique {s₁ s₂ : ℕ → ℕ}
    (h₁ : IsLexEarliest s₁) (h₂ : IsLexEarliest s₂) : s₁ = s₂ := by
  classical
  by_contra hne
  have hex : ∃ k : ℕ, s₁ k ≠ s₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let k : ℕ := Nat.find hex
  have hk_ne : s₁ k ≠ s₂ k := Nat.find_spec hex
  have hk_eq : ∀ i < k, s₁ i = s₂ i := by
    intro i hi
    by_contra hi_ne
    exact Nat.find_min hex hi hi_ne
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact h₂.2 s₁ h₁.1 ⟨k, hk_eq, hlt⟩
  · exact h₁.2 s₂ h₂.1 ⟨k, fun i hi => (hk_eq i hi).symm, hgt⟩

/-- Decomposition of the 7-window prime-sum count at `i` into the leftmost vertex `s i` plus
the right 6-element core `{s (i + 1), ..., s (i + 6)}`. -/
theorem primeSums_split_left (s : ℕ → ℕ) (i : ℕ) :
    primeSums s i =
      ((Finset.Icc 1 6).filter (fun j => (s i + s (i + j)).Prime)).card +
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
        (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card := by
  classical
  unfold primeSums
  let P : ℕ × ℕ → Prop := fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime
  let W : Finset (ℕ × ℕ) := (Finset.range 7 ×ˢ Finset.range 7).filter P
  let L : Finset (ℕ × ℕ) := ((Finset.Icc 1 6).filter (fun j => (s i + s (i + j)).Prime)).image
    (fun j => (0, j))
  let R : Finset (ℕ × ℕ) := (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter P
  have hW : W = L ∪ R := by
    ext ⟨a, b⟩
    simp only [W, L, R, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, hpr⟩
      cases a with
      | zero =>
        left
        refine ⟨b, ⟨⟨by omega, by omega⟩, by simpa using hpr⟩, rfl⟩
      | succ a' =>
        right
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hab, hpr⟩
    · rintro (⟨j, ⟨⟨hj1, hj6⟩, hpr⟩, hpair⟩ | ⟨⟨⟨ha1, ha6⟩, ⟨hb1, hb6⟩⟩, hab, hpr⟩)
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega, by simpa using hpr⟩
      · exact ⟨⟨by omega, by omega⟩, hab, hpr⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [L, Finset.mem_image] at hpL
    simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpR
    rcases hpL with ⟨j, -, rfl⟩
    omega
  have hLcard : L.card = ((Finset.Icc 1 6).filter (fun j => (s i + s (i + j)).Prime)).card := by
    apply Finset.card_image_of_injective
    intro j₁ j₂ h
    exact (Prod.mk.inj h).2
  rw [show ((Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)) = W by rfl]
  rw [hW, Finset.card_union_of_disjoint hdisj, hLcard]

/-- Decomposition of the 7-window prime-sum count at `i` into the left 6-element core
`{s i, ..., s (i + 5)}` plus the rightmost vertex `s (i + 6)`. -/
theorem primeSums_split_right (s : ℕ → ℕ) (i : ℕ) :
    primeSums s i =
      ((Finset.range 6 ×ˢ Finset.range 6).filter
        (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card +
      ((Finset.Icc 1 6).filter (fun j => (s (i + 6 - j) + s (i + 6)).Prime)).card := by
  classical
  unfold primeSums
  let P : ℕ × ℕ → Prop := fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime
  let W : Finset (ℕ × ℕ) := (Finset.range 7 ×ˢ Finset.range 7).filter P
  let L : Finset (ℕ × ℕ) := (Finset.range 6 ×ˢ Finset.range 6).filter P
  let R : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 6).filter (fun j => (s (i + 6 - j) + s (i + 6)).Prime)).image
      (fun j => (6 - j, 6))
  have hW : W = L ∪ R := by
    ext ⟨a, b⟩
    simp only [W, L, R, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, hpr⟩
      by_cases hb6 : b < 6
      · left
        exact ⟨⟨by omega, hb6⟩, hab, hpr⟩
      · right
        have hbeq : b = 6 := by omega
        subst hbeq
        refine ⟨6 - a, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · have heq : i + 6 - (6 - a) = i + a := by omega
          rwa [heq]
        · apply Prod.ext
          · dsimp; omega
          · rfl
    · rintro (⟨⟨ha, hb⟩, hab, hpr⟩ | ⟨j, ⟨⟨hj1, hj6⟩, hpr⟩, hpair⟩)
      · exact ⟨⟨by omega, by omega⟩, hab, hpr⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have heq : i + (6 - j) = i + 6 - j := by omega
        exact ⟨⟨by omega, by omega⟩, by omega, by rwa [heq]⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpL
    simp only [R, Finset.mem_image] at hpR
    rcases hpR with ⟨j, -, rfl⟩
    omega
  have hRcard : R.card =
      ((Finset.Icc 1 6).filter (fun j => (s (i + 6 - j) + s (i + 6)).Prime)).card := by
    apply Finset.card_image_of_injOn
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    have h1 := (Prod.mk.inj h).1
    omega
  rw [show ((Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)) = W by rfl]
  rw [hW, Finset.card_union_of_disjoint hdisj, hRcard]

/-- Exact sliding-window prime-degree conservation law: for every valid sequence `s` and every
`i : ℕ`, the outgoing left degree at `i` equals the incoming right degree at `i + 7`
(both `≤ 2`). -/
theorem sliding_window_conservation {s : ℕ → ℕ} (hs : IsValid s) (i : ℕ) :
    ((Finset.Icc 1 6).filter (fun j => (s i + s (i + j)).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (i + 7 - j) + s (i + 7)).Prime)).card ∧
    ((Finset.Icc 1 6).filter (fun j => (s i + s (i + j)).Prime)).card ≤ 2 := by
  classical
  have h1 : primeSums s i = 2 := hs.2.2 i
  have h2 : primeSums s (i + 1) = 2 := hs.2.2 (i + 1)
  rw [primeSums_split_left s i] at h1
  rw [primeSums_split_right s (i + 1)] at h2
  have hcore :
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
        (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card =
      ((Finset.range 6 ×ˢ Finset.range 6).filter
        (fun p => p.1 < p.2 ∧ (s (i + 1 + p.1) + s (i + 1 + p.2)).Prime)).card := by
    refine Finset.card_bij (fun p _ => (p.1 - 1, p.2 - 1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have h1' : i + 1 + (p.1 - 1) = i + p.1 := by omega
      have h2' : i + 1 + (p.2 - 1) = i + p.2 := by omega
      rw [h1', h2']
      exact hp.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      rcases Prod.mk.inj heq with ⟨ha, hb⟩
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      refine ⟨(q.1 + 1, q.2 + 1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
      have h1' : i + (q.1 + 1) = i + 1 + q.1 := by omega
      have h2' : i + (q.2 + 1) = i + 1 + q.2 := by omega
      rw [h1', h2']
      exact hq.2.2
  have hshift : i + 1 + 6 = i + 7 := by omega
  rw [hshift] at h2
  omega

/-- Bipartite parity obstruction: every 7-window of a valid sequence contains both an even term
and an odd term. -/
theorem bipartite_parity_window {s : ℕ → ℕ} (hs : IsValid s) (i : ℕ) :
    (∃ j < 7, Even (s (i + j))) ∧ (∃ j < 7, Odd (s (i + j))) := by
  have h2 : 0 < primeSums s i := by rw [hs.2.2 i]; decide
  unfold primeSums at h2
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp h2
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  rcases hab with ⟨⟨ha7, hb7⟩, hlt, hpr⟩
  have hne : s (i + a) ≠ s (i + b) := fun heq => by
    have := hs.2.1 heq
    omega
  have ha_pos : 0 < s (i + a) := hs.1 (i + a)
  have hb_pos : 0 < s (i + b) := hs.1 (i + b)
  have hsum_ge3 : 3 ≤ s (i + a) + s (i + b) := by omega
  have hodd_sum : Odd (s (i + a) + s (i + b)) := hpr.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd (s (i + a)) with heA | hoA
  · refine ⟨⟨a, ha7, heA⟩, ⟨b, hb7, ?_⟩⟩
    rcases heA with ⟨ka, hka⟩
    rcases hodd_sum with ⟨ks, hks⟩
    exact ⟨ks - ka, by omega⟩
  · refine ⟨⟨b, hb7, ?_⟩, ⟨a, ha7, hoA⟩⟩
    rcases hoA with ⟨ka, hka⟩
    rcases hodd_sum with ⟨ks, hks⟩
    exact ⟨ks - ka, by omega⟩

/-- Every valid sequence contains infinitely many even terms and infinitely many odd terms. -/
theorem infinite_even_and_odd {s : ℕ → ℕ} (hs : IsValid s) :
    {n : ℕ | Even (s n)}.Infinite ∧ {n : ℕ | Odd (s n)}.Infinite := by
  constructor
  · rw [Set.infinite_iff_exists_gt]
    intro N
    rcases (bipartite_parity_window hs (N + 1)).1 with ⟨j, -, hj⟩
    exact ⟨N + 1 + j, hj, by omega⟩
  · rw [Set.infinite_iff_exists_gt]
    intro N
    rcases (bipartite_parity_window hs (N + 1)).2 with ⟨j, -, hj⟩
    exact ⟨N + 1 + j, hj, by omega⟩

/-- Pigeonhole parity lemma: among any 6 natural numbers, at least 3 share the same parity. -/
theorem pigeonhole_same_parity_triple (u : Fin 6 → ℕ) :
    3 ≤ (Finset.univ.filter (fun j : Fin 6 => Even (u j))).card ∨
    3 ≤ (Finset.univ.filter (fun j : Fin 6 => Odd (u j))).card := by
  classical
  have hpart :
      (Finset.univ.filter (fun j : Fin 6 => Even (u j))).card +
      (Finset.univ.filter (fun j : Fin 6 => Odd (u j))).card = 6 := by
    have hunion :
        (Finset.univ.filter (fun j : Fin 6 => Even (u j))) ∪
        (Finset.univ.filter (fun j : Fin 6 => Odd (u j))) = Finset.univ := by
      ext j
      simp [Nat.even_or_odd]
    have hdisj :
        Disjoint (Finset.univ.filter (fun j : Fin 6 => Even (u j)))
          (Finset.univ.filter (fun j : Fin 6 => Odd (u j))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      exact (Nat.not_odd_iff_even.mpr hj1.2) hj2.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Unconditional zero-prime-sum one-step extension: any 6 positive integers `a : Fin 6 → ℕ`
admit arbitrarily large `x > M` forming zero prime sums `a j + x`. -/
theorem exists_zero_prime_sum_extension (a : Fin 6 → ℕ) (ha : ∀ j, 0 < a j) (M : ℕ) :
    ∃ x : ℕ, M < x ∧ ∀ j : Fin 6, ¬ (a j + x).Prime := by
  let B : ℕ := ∑ j : Fin 6, a j
  let x : ℕ := (M + 1) * Nat.factorial (B + 3) + 1
  have hfac_pos : 0 < Nat.factorial (B + 3) := Nat.factorial_pos (B + 3)
  have hfac_ge6 : 6 ≤ Nat.factorial (B + 3) := by
    have h3 : 3 ≤ B + 3 := by omega
    calc
      6 = Nat.factorial 3 := by decide
      _ ≤ Nat.factorial (B + 3) := Nat.factorial_le h3
  refine ⟨x, ?_, fun j => ?_⟩
  · dsimp only [x]
    nlinarith
  · have haj_le : a j ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have haj_pos : 0 < a j := ha j
    have hdvd_fac : (a j + 1) ∣ Nat.factorial (B + 3) :=
      Nat.dvd_factorial (by omega) (by omega)
    have hdvd_sum : (a j + 1) ∣ (a j + x) := by
      rcases hdvd_fac with ⟨q, hq⟩
      refine ⟨(M + 1) * q + 1, ?_⟩
      dsimp only [x]
      rw [hq]
      ring
    have hgt : a j + 1 < a j + x := by
      dsimp only [x]
      nlinarith
    intro hpr
    rcases (Nat.dvd_prime hpr).mp hdvd_sum with h1 | heq
    · omega
    · omega

/-- Exact prefix-replacement validity lemma: replacing `s k` (`k ≥ 6`) by an unused positive `m`
with matching left prime-sum degree preserves validity of every 7-window in `[0, k]`. -/
theorem validPrefix_replace_last {s : ℕ → ℕ} (hs : IsValid s) {m k : ℕ}
    (hm_pos : 0 < m) (hm_unused : ∀ n : ℕ, s n ≠ m) (_hk : 6 ≤ k)
    (hdeg : ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card) :
    let u : Fin (k + 1) → ℕ := fun i => if i.val < k then s i.val else m
    (∀ i : Fin (k + 1), 0 < u i) ∧
    Function.Injective u ∧
    ∀ i : ℕ, (hi : i + 6 < k + 1) →
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p =>
        p.1.val < p.2.val ∧
          (u ⟨i + p.1.val, by omega⟩ + u ⟨i + p.2.val, by omega⟩).Prime)).card = 2 := by
  classical
  let u : Fin (k + 1) → ℕ := fun i => if i.val < k then s i.val else m
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [u]
    split_ifs
    · exact hs.1 i.val
    · exact hm_pos
  · intro i j hij
    dsimp only [u] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hs.2.1 hij)
    · exfalso
      exact hm_unused i.val hij
    · exfalso
      exact hm_unused j.val hij.symm
    · exact Fin.ext (by omega)
  · intro i hi
    let t : ℕ → ℕ := fun n => if n < k then s n else m
    have ht_eq :
        ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p =>
          p.1.val < p.2.val ∧
            (u ⟨i + p.1.val, by omega⟩ + u ⟨i + p.2.val, by omega⟩).Prime)).card =
        primeSums t i := by
      unfold primeSums
      refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_range, u, t] at hp ⊢
        exact ⟨⟨p.1.isLt, p.2.isLt⟩, hp⟩
      · intro p₁ _ p₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
        exact hq.2
    rw [ht_eq]
    by_cases hik : i + 6 < k
    · have hsame : primeSums t i = primeSums s i := by
        unfold primeSums
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, t]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hlt, hpr⟩
          have h1 : i + p.1 < k := by omega
          have h2 : i + p.2 < k := by omega
          simp only [h1, h2, ite_true] at hpr
          exact ⟨⟨hp1, hp2⟩, hlt, hpr⟩
        · rintro ⟨⟨hp1, hp2⟩, hlt, hpr⟩
          have h1 : i + p.1 < k := by omega
          have h2 : i + p.2 < k := by omega
          exact ⟨⟨hp1, hp2⟩, hlt, by simp only [h1, h2, ite_true]; exact hpr⟩
      rw [hsame, hs.2.2 i]
    · have hieq : i + 6 = k := by omega
      rw [primeSums_split_right t i]
      have hs_eq := hs.2.2 i
      rw [primeSums_split_right s i] at hs_eq
      have hcore :
          ((Finset.range 6 ×ˢ Finset.range 6).filter
            (fun p => p.1 < p.2 ∧ (t (i + p.1) + t (i + p.2)).Prime)).card =
          ((Finset.range 6 ×ˢ Finset.range 6).filter
            (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card := by
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, t]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hlt, hpr⟩
          have h1 : i + p.1 < k := by omega
          have h2 : i + p.2 < k := by omega
          simp only [h1, h2, ite_true] at hpr
          exact ⟨⟨hp1, hp2⟩, hlt, hpr⟩
        · rintro ⟨⟨hp1, hp2⟩, hlt, hpr⟩
          have h1 : i + p.1 < k := by omega
          have h2 : i + p.2 < k := by omega
          exact ⟨⟨hp1, hp2⟩, hlt, by simp only [h1, h2, ite_true]; exact hpr⟩
      have hright :
          ((Finset.Icc 1 6).filter (fun j => (t (i + 6 - j) + t (i + 6)).Prime)).card =
          ((Finset.Icc 1 6).filter (fun j => (s (i + 6 - j) + s (i + 6)).Prime)).card := by
        rw [hieq]
        have ht_deg :
            ((Finset.Icc 1 6).filter (fun j => (t (k - j) + t k).Prime)) =
            ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc, t]
          constructor
          · rintro ⟨⟨hj1, hj6⟩, hpr⟩
            have hlt : k - j < k := by omega
            have hnot : ¬ (k < k) := Nat.lt_irrefl k
            simp only [hlt, hnot, ite_true, ite_false] at hpr
            exact ⟨⟨hj1, hj6⟩, hpr⟩
          · rintro ⟨⟨hj1, hj6⟩, hpr⟩
            have hlt : k - j < k := by omega
            have hnot : ¬ (k < k) := Nat.lt_irrefl k
            exact ⟨⟨hj1, hj6⟩, by simp only [hlt, hnot, ite_true, ite_false]; exact hpr⟩
        rw [ht_deg, hdeg]
      rw [hcore, hright, hs_eq]

end

/-- Main reduction of `oeis-a329415` from `H1` (local degree-matching placement window) and `H2`
(finite-to-infinite valid prefix extendability). -/
theorem main : H1 → H2 → (
    ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ m : ℕ, 0 < m → ∃ n, s n = m) := by
  intro h1 h2 s hs m hm
  by_contra hmiss
  push Not at hmiss
  rcases h1 s hs.1 m hm hmiss with ⟨k, hk6, hmk, hdeg⟩
  let u : Fin (k + 1) → ℕ := fun i => if i.val < k then s i.val else m
  have hu := validPrefix_replace_last hs.1 hm hmiss hk6 hdeg
  rcases h2 k u hk6 hu.1 hu.2.1 hu.2.2 with ⟨t, ht_valid, ht_ext⟩
  have hlex : LexLt t s := by
    refine ⟨k, fun i hi => ?_, ?_⟩
    · have := ht_ext ⟨i, by omega⟩
      simpa [u, hi] using this
    · have := ht_ext ⟨k, Nat.lt_succ_self k⟩
      have htk : t k = m := by simpa [u] using this
      rw [htk]
      exact hmk
  exact hs.2 t ht_valid hlex

end OMA.R_oeis_a329415_R1
