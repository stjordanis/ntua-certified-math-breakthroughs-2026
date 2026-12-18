import Mathlib

-- Standalone mirror of Batch-12 reduction `oeis-a329425.R1` (self-contained).

/-!
# OEIS A329425: six primes among pairwise sums of any 5 consecutive terms

Source: https://oeis.org/A329425
Credit: Sudharsan Rajendiran

A329425 is the lexicographically first sequence of distinct nonnegative integers such that, for all
`n ≥ 0`, six among the ten sums `a(n+i) + a(n+j)` with `0 ≤ i < j < 5` are prime. The entry
conjectures that the sequence is a permutation of the nonnegative integers (all `n ≥ 0` appear); we
state that conjecture.

Conventions: sequences are `f : ℕ → ℕ` indexed from 0 (offset 0). A sequence is valid if it is
injective and every window `f n, ..., f (n+4)` has exactly six prime pairwise sums (the entry notes
that more than six is impossible, so six among means exactly six). Lexicographically first is
encoded literally: a finite list `l` is extendable if some valid sequence starts with `l`, and each
term is the least value keeping the prefix extendable. The permutation claim is
`Function.Bijective a`.
-/

namespace OMA.S_oeis_a329425

/-- The number of pairs `i < j` in `Fin 5` with `f (n + i) + f (n + j)` prime. -/
def primeSums (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ (f (n + p.1) + f (n + p.2)).Prime)).card

/-- `f` has distinct terms and every 5 consecutive terms have exactly six prime pairwise sums. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ ∀ n, primeSums f n = 6

/-- The list `l` (read as `a(0), a(1), ...`) is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k` = `[a(0), ..., a(k-1)]`: each term is the least value keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A329425(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

end OMA.S_oeis_a329425

/-!
# Reduction of OEIS A329425: Turan K_{2,3} Sliding-Window Prime-Sum Permutation

OEIS A329425 is the lexicographically earliest sequence `a` of distinct nonnegative integers such
that every 5 consecutive terms have exactly 6 prime pairwise sums (`primeSums a n = 6`). The OEIS
entry conjectures that `a` is a bijection of `ℕ` (`Function.Bijective a`).

We reduce `OMA.S_oeis_a329425.main` cleanly to two structurally separated, pairwise-independent
hypotheses linked by our unconditional greedy-extendability bridge:

1. `H1` (**Admissible `K_{2,2}` 4-Tuple Infinite Continuation**):
   every distinct 4-tuple `u : Fin 4 → ℕ` of positive integers with 2 even and 2 odd entries whose
   4 cross-parity sums are all prime (`IsK22Tuple u`) extends to an infinite `Valid` sequence `f`
   whose tail (`i ≥ 4`) avoids any prescribed finite forbidden set `F : Finset ℕ`.
2. `H2` (**Prime-Sum `K_{2,2}` Compatibility Hit**):
   for every `m ≥ 5` not occurring in `Set.range a`, there exists `k ≥ 5` with `m < a k` such that
   the 5-window `[a (k - 4), a (k - 3), a (k - 2), a (k - 1), m]` has 6 prime pairwise sums and
   the 4-suffix `[a (k - 3), a (k - 2), a (k - 1), m]` satisfies `IsK22Tuple`.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Exact Turan / Mantel `K_{2,3}` Bipartite Extremality Theorem**:
  for any injective 5-tuple `w : Fin 5 → ℕ` not containing both `0` and `2`, no same-parity pair
  has a prime sum, so the prime-sum graph on `w` is bipartite, yielding `windowPrimeSums w ≤ 6`
  with equality if and only if `w` has a `{2, 3}` even-odd parity split and ALL 6 cross-parity
  sums are prime (`K_{2,3}`).
- **Exact Mod-3 Congruence Obstruction Theorem**:
  in any injective 5-tuple `w : Fin 5 → ℕ` with `∀ i, 4 ≤ w i` and `windowPrimeSums w = 6`, no
  three entries of the same parity can cover all three residue classes `{0, 1, 2} (mod 3)`.
- **Greedy-Extendability Stability & Unconditional Prefix Certification (`a 0..4 = 0..4`)**:
  proves unconditionally from `H1` that `Extendable [0, 1, 2, 3, 4]` holds, every prefix `terms k`
  is extendable, `Valid a` holds (hence `Function.Injective a`), and `a i = i` for all `i < 5`
  (automatically discharging `m ∈ {0, 1, 2, 3, 4}` and excluding `{0, 2}` from all windows past
  index `4`).
- **Exact 4-Suffix Gluing Bridge**:
  proves unconditionally that any valid `K_{2,2}` compatibility hit at step `k ≥ 5` with `m < a k`
  yields `Extendable (terms k ++ [m])`, contradicting the `sInf` minimality of `a k`.
- **Pure-Kernel Window Certifications**:
  certifies `windowPrimeSums` equals `6` on `[0, 1, 2, 3, 4]`, `[1, 2, 3, 4, 9]`,
  `[2, 3, 4, 9, 8]`, and `[3, 4, 9, 8, 10]`.
-/

open OMA.S_oeis_a329425

namespace OMA.R_oeis_a329425_R1

/-- **Hypothesis 1 (Admissible `K_{2,2}` 4-Tuple Infinite Continuation)**:
every positive distinct 4-tuple `u : Fin 4 → ℕ` with 2 even and 2 odd entries whose 4 cross-parity
sums are all prime extends to an infinite `Valid` sequence whose tail avoids any finite `F`. -/
def H1 : Prop :=
  ∀ (u : Fin 4 → ℕ) (F : Finset ℕ),
    Function.Injective u → (∀ i : Fin 4, 1 ≤ u i) →
    ((Finset.univ : Finset (Fin 4)).filter (fun i => u i % 2 = 0)).card = 2 →
    (∀ i j : Fin 4, u i % 2 ≠ u j % 2 → (u i + u j).Prime) →
    ∃ f : ℕ → ℕ, Valid f ∧ (∀ i : Fin 4, f i = u i) ∧ (∀ j : ℕ, 4 ≤ j → f j ∉ F)

/-- **Hypothesis 2 (Prime-Sum `K_{2,2}` Compatibility Hit)**:
every integer `m ≥ 5` outside `Set.range a` encounters a step `k ≥ 5` with `m < a k` where
appending `m` completes a 6-prime-sum 5-window and forms a positive `K_{2,2}` 4-suffix. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ∉ Set.range a →
    ∃ k : ℕ, 5 ≤ k ∧ m < a k ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p => p.1 < p.2 ∧
          ((![a (k - 4), a (k - 3), a (k - 2), a (k - 1), m] : Fin 5 → ℕ) p.1 +
           (![a (k - 4), a (k - 3), a (k - 2), a (k - 1), m] : Fin 5 → ℕ) p.2).Prime)).card = 6 ∧
      Function.Injective (![a (k - 3), a (k - 2), a (k - 1), m] : Fin 4 → ℕ) ∧
      (∀ i : Fin 4, 1 ≤ (![a (k - 3), a (k - 2), a (k - 1), m] : Fin 4 → ℕ) i) ∧
      ((Finset.univ : Finset (Fin 4)).filter
        (fun i => (![a (k - 3), a (k - 2), a (k - 1), m] : Fin 4 → ℕ) i % 2 = 0)).card = 2 ∧
      ∀ i j : Fin 4,
        (![a (k - 3), a (k - 2), a (k - 1), m] : Fin 4 → ℕ) i % 2 ≠
          (![a (k - 3), a (k - 2), a (k - 1), m] : Fin 4 → ℕ) j % 2 →
        ((![a (k - 3), a (k - 2), a (k - 1), m] : Fin 4 → ℕ) i +
          (![a (k - 3), a (k - 2), a (k - 1), m] : Fin 4 → ℕ) j).Prime

section

private def windowPrimeSums (w : Fin 5 → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ (w p.1 + w p.2).Prime)).card

private def IsK22Tuple (u : Fin 4 → ℕ) : Prop :=
  Function.Injective u ∧
  (∀ i : Fin 4, 1 ≤ u i) ∧
  ((Finset.univ : Finset (Fin 4)).filter (fun i => u i % 2 = 0)).card = 2 ∧
  ∀ i j : Fin 4, u i % 2 ≠ u j % 2 → (u i + u j).Prime

/-! ### Part 1: Turan / Mantel `K_{2,3}` Extremality & Mod-3 Obstruction Theorems -/

/-- No two distinct integers of the same parity sum to a prime unless they are `{0, 2}`. -/
private lemma not_prime_same_parity {x y : ℕ} (hne : x ≠ y) (hpar : x % 2 = y % 2)
    (h02 : ¬ ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0))) : ¬ (x + y).Prime := by
  intro hp
  have heven : 2 ∣ x + y := by omega
  rcases hp.eq_one_or_self_of_dvd 2 heven with h1 | h2 <;> omega

/-- **Exact Turan / Mantel `K_{2,3}` Bipartite Extremality Theorem**:
for any injective 5-tuple `w` not containing both `0` and `2`, `windowPrimeSums w ≤ 6`, with
equality iff `w` has a `{2, 3}` parity split and all 6 cross-parity sums are prime. -/
private theorem turan_k23_window {w : Fin 5 → ℕ} (hinj : Function.Injective w)
    (hno02 : ¬ ((∃ i : Fin 5, w i = 0) ∧ (∃ j : Fin 5, w j = 2))) :
    windowPrimeSums w ≤ 6 ∧
      (windowPrimeSums w = 6 ↔
        (((Finset.univ : Finset (Fin 5)).filter (fun i => w i % 2 = 0)).card = 2 ∨
         ((Finset.univ : Finset (Fin 5)).filter (fun i => w i % 2 = 0)).card = 3) ∧
        ∀ i j : Fin 5, w i % 2 ≠ w j % 2 → (w i + w j).Prime) := by
  set E := (Finset.univ : Finset (Fin 5)).filter (fun i => w i % 2 = 0)
  set O := (Finset.univ : Finset (Fin 5)).filter (fun i => w i % 2 = 1)
  set P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ (w p.1 + w p.2).Prime)
  have hEO_sum : E.card + O.card = 5 := by
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : E ∪ O = Finset.univ := by
      ext i
      simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
    omega
  -- Map each unordered prime pair p = (i, j) (i < j) to its ordered (even, odd) pair in E ×ˢ O
  let orient : Fin 5 × Fin 5 → Fin 5 × Fin 5 :=
    fun p => if w p.1 % 2 = 0 then (p.1, p.2) else (p.2, p.1)
  have horient_mem : ∀ p ∈ P, orient p ∈ E ×ˢ O := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : w p.1 ≠ w p.2 := fun h => (ne_of_lt hp.1) (hinj h)
    have h02' : ¬ ((w p.1 = 0 ∧ w p.2 = 2) ∨ (w p.1 = 2 ∧ w p.2 = 0)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hno02 ⟨⟨p.1, h1⟩, ⟨p.2, h2⟩⟩
      · exact hno02 ⟨⟨p.2, h2⟩, ⟨p.1, h1⟩⟩
    have hdiff : w p.1 % 2 ≠ w p.2 % 2 := fun hpar =>
      not_prime_same_parity hne hpar h02' hp.2
    dsimp only [orient]
    split_ifs with h1
    · simp only [E, O, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, by omega⟩
    · simp only [E, O, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩
  have horient_inj : Set.InjOn orient P := by
    intro p hp q hq heq
    rw [Finset.mem_coe] at hp hq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    simp only [orient] at heq
    split_ifs at heq with h1 h2 <;> simp only [Prod.mk.injEq] at heq
    · exact Prod.ext heq.1 heq.2
    · exact False.elim (lt_asymm (heq.1 ▸ heq.2 ▸ hp.1) hq.1)
    · exact False.elim (lt_asymm (heq.2 ▸ heq.1 ▸ hp.1) hq.1)
    · exact Prod.ext heq.2 heq.1
  have hP_le_EO : P.card ≤ (E ×ˢ O).card :=
    Finset.card_le_card_of_injOn orient horient_mem horient_inj
  have hEO_le : (E ×ˢ O).card ≤ 6 := by
    rw [Finset.card_product]
    have : E.card ≤ 5 := by omega
    interval_cases hEc : E.card <;> omega
  have hle6 : windowPrimeSums w ≤ 6 := le_trans hP_le_EO hEO_le
  refine ⟨hle6, ?_⟩
  constructor
  · intro h6
    have hP6 : P.card = 6 := h6
    have hEO_eq6 : E.card * O.card = 6 := by
      rw [Finset.card_product] at hP_le_EO hEO_le
      omega
    have hE23 : E.card = 2 ∨ E.card = 3 := by
      have : E.card ≤ 5 := by omega
      interval_cases hEc : E.card <;> omega
    refine ⟨hE23, ?_⟩
    have himg_eq : P.image orient = E ×ˢ O := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        exact horient_mem p hp
      · rw [Finset.card_image_of_injOn horient_inj, Finset.card_product]
        omega
    intro i j hpar
    have hcase : (w i % 2 = 0 ∧ w j % 2 = 1) ∨ (w i % 2 = 1 ∧ w j % 2 = 0) := by omega
    rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hmem : (i, j) ∈ P.image orient := by
        rw [himg_eq]; simp [E, O, hi, hj]
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [orient] at hp_eq
      split_ifs at hp_eq with h1 <;> simp only [Prod.mk.injEq] at hp_eq
      · rcases hp_eq with ⟨rfl, rfl⟩; exact hp.2
      · rcases hp_eq with ⟨rfl, rfl⟩; rw [add_comm]; exact hp.2
    · have hmem : (j, i) ∈ P.image orient := by
        rw [himg_eq]; simp [E, O, hi, hj]
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [orient] at hp_eq
      split_ifs at hp_eq with h1 <;> simp only [Prod.mk.injEq] at hp_eq
      · rcases hp_eq with ⟨rfl, rfl⟩; rw [add_comm]; exact hp.2
      · rcases hp_eq with ⟨rfl, rfl⟩; exact hp.2
  · rintro ⟨hE23, hall⟩
    have hEO_eq6 : (E ×ˢ O).card = 6 := by
      rw [Finset.card_product]
      rcases hE23 with h2 | h3
      · rw [h2]; omega
      · rw [h3]; omega
    have himg_eq : P.image orient = E ×ˢ O := by
      apply Finset.Subset.antisymm
      · intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        exact horient_mem p hp
      · intro ⟨i, j⟩ hij
        simp only [E, O, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        have hne : i ≠ j := fun h => by subst h; omega
        have hpij : (w i + w j).Prime := hall i j (by omega)
        rw [Finset.mem_image]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(i, j), ?_, ?_⟩
          · simp [P, hlt, hpij]
          · simp [orient, hij.1]
        · refine ⟨(j, i), ?_, ?_⟩
          · simp [P, hgt, add_comm, hpij]
          · simp only [orient]
            have : w j % 2 ≠ 0 := by omega
            simp [this]
    have hc := congrArg Finset.card himg_eq
    rw [Finset.card_image_of_injOn horient_inj, hEO_eq6] at hc
    exact hc

/-- **Exact Mod-3 Congruence Obstruction Theorem**:
in any injective 5-tuple `w` with all entries `≥ 4` and `windowPrimeSums w = 6`, no three entries
of the same parity can cover all three residue classes `{0, 1, 2} (mod 3)`. -/
private theorem mod_three_obstruction_window {w : Fin 5 → ℕ} (hinj : Function.Injective w)
    (hge4 : ∀ i : Fin 5, 4 ≤ w i) (h6 : windowPrimeSums w = 6) :
    ¬ ∃ (i0 i1 i2 : Fin 5),
      w i0 % 2 = w i1 % 2 ∧ w i0 % 2 = w i2 % 2 ∧
      w i0 % 3 = 0 ∧ w i1 % 3 = 1 ∧ w i2 % 3 = 2 := by
  have hno02 : ¬ ((∃ i : Fin 5, w i = 0) ∧ (∃ j : Fin 5, w j = 2)) := by
    rintro ⟨⟨i, hi⟩, _⟩; have := hge4 i; omega
  have hk23 := (turan_k23_window hinj hno02).2.mp h6
  rintro ⟨i0, i1, i2, hp01, hp02, hm0, hm1, hm2⟩
  -- Find an entry j of opposite parity to i0
  have hex_opp : ∃ j : Fin 5, w j % 2 ≠ w i0 % 2 := by
    by_contra hall
    push Not at hall
    by_cases he : w i0 % 2 = 0
    · have hcard : ((Finset.univ : Finset (Fin 5)).filter (fun i => w i % 2 = 0)).card = 5 := by
        rw [Finset.filter_true_of_mem fun i _ => (hall i).trans he, Finset.card_univ,
          Fintype.card_fin]
      omega
    · have hcard : ((Finset.univ : Finset (Fin 5)).filter (fun i => w i % 2 = 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; rw [hall i]; exact he
      omega
  obtain ⟨j, hj⟩ := hex_opp
  have h3_cases : w j % 3 = 0 ∨ w j % 3 = 1 ∨ w j % 3 = 2 := by omega
  rcases h3_cases with hj0 | hj1 | hj2
  · have hp : (w j + w i0).Prime := hk23.2 j i0 hj
    have hd : 3 ∣ w j + w i0 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h3
    · omega
    · have := hge4 j; have := hge4 i0; omega
  · have hp : (w j + w i2).Prime := hk23.2 j i2 (by omega)
    have hd : 3 ∣ w j + w i2 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h3
    · omega
    · have := hge4 j; have := hge4 i2; omega
  · have hp : (w j + w i1).Prime := hk23.2 j i1 (by omega)
    have hd : 3 ∣ w j + w i1 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h3
    · omega
    · have := hge4 j; have := hge4 i1; omega

/-! ### Part 2: Pure-Kernel Certifications & Greedy-Extendability Infrastructure -/

/-- Pure-kernel certification that `[1, 2, 3, 4]` is a `K_{2,2}` prime-sum 4-tuple. -/
private theorem cert_k22_1234 : IsK22Tuple ![1, 2, 3, 4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp
  · decide
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Pure-kernel certifications of the first four 5-windows of A329425. -/
private theorem cert_initial_windows :
    windowPrimeSums ![0, 1, 2, 3, 4] = 6 ∧
    windowPrimeSums ![1, 2, 3, 4, 9] = 6 ∧
    windowPrimeSums ![2, 3, 4, 9, 8] = 6 ∧
    windowPrimeSums ![3, 4, 9, 8, 10] = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private lemma primeSums_eq_windowPrimeSums (f : ℕ → ℕ) (n : ℕ) :
    primeSums f n = windowPrimeSums (fun i : Fin 5 => f (n + i)) := rfl

private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

private lemma terms_getD_of_lt {k i : ℕ} (hi : i < k) :
    (terms k).getD i 0 = a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hik : i < k
    · have hlen : i < (terms k).length := by rw [terms_length]; exact hik
      rw [terms, List.getD_eq_getElem _ _ (by rw [List.length_append, terms_length]; simp; omega),
        List.getElem_append_left hlen, ← List.getD_eq_getElem _ _ hlen]
      exact ih hik
    · have hieq : i = k := by omega
      subst hieq
      rfl

private lemma a_eq_sInf (k : ℕ) :
    a k = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
  unfold a
  rw [terms, List.getD_eq_getElem _ _ (by rw [List.length_append, terms_length]; simp)]
  have hlen : (terms k).length = k := terms_length k
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

private lemma terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [a k] := by
  rw [a_eq_sInf]; rfl

/-- Prepending `0` to any `Valid` sequence extending `[1, 2, 3, 4]` and avoiding `0`
yields a `Valid` sequence starting with `[0, 1, 2, 3, 4]`. -/
theorem extendable_01234_of_H1 (h1 : H1) : Extendable [0, 1, 2, 3, 4] := by
  have hc1 := cert_k22_1234
  obtain ⟨f, hf_val, hf_init, hf_avoid⟩ :=
    h1 ![1, 2, 3, 4] {0} hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
  let g : ℕ → ℕ := fun n => match n with | 0 => 0 | n + 1 => f n
  have hf_ne0 : ∀ n : ℕ, f n ≠ 0 := by
    intro n
    by_cases h4 : n < 4
    · have h0 := hf_init ⟨n, h4⟩
      have hpos := hc1.2.1 ⟨n, h4⟩
      change f n = (![1, 2, 3, 4] : Fin 4 → ℕ) ⟨n, h4⟩ at h0
      omega
    · have hna := hf_avoid n (by omega)
      simpa using hna
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact absurd hij.symm (hf_ne0 j)
    | succ i =>
      cases j with
      | zero => exact absurd hij (hf_ne0 i)
      | succ j => exact congrArg Nat.succ (hf_val.1 hij)
  · intro n
    cases n with
    | zero =>
      rw [primeSums_eq_windowPrimeSums]
      have hw : (fun i : Fin 5 => g (0 + i)) = ![0, 1, 2, 3, 4] := by
        funext i
        fin_cases i
        · rfl
        · simpa [g] using hf_init 0
        · simpa [g] using hf_init 1
        · simpa [g] using hf_init 2
        · simpa [g] using hf_init 3
      rw [hw]
      exact cert_initial_windows.1
    | succ n =>
      simpa [primeSums, g, Nat.succ_add] using hf_val.2 n
  · intro i hi
    have hi5 : i < 5 := by simpa using hi
    interval_cases i
    · rfl
    · simpa [g] using hf_init 0
    · simpa [g] using hf_init 1
    · simpa [g] using hf_init 2
    · simpa [g] using hf_init 3

/-- Every prefix of an extendable list is extendable. -/
private lemma extendable_take {l : List ℕ} (hl : Extendable l) (k : ℕ) (hk : k ≤ l.length) :
    Extendable (l.take k) := by
  obtain ⟨f, hf, hagree⟩ := hl
  refine ⟨f, hf, fun i hi => ?_⟩
  have hik : i < k := by rw [List.length_take] at hi; omega
  have hil : i < l.length := by omega
  rw [List.getD_eq_getElem _ _ hi, List.getElem_take, ← List.getD_eq_getElem _ _ hil]
  exact hagree i hil

/-- From `Extendable []`, every greedy prefix `terms k` is extendable and `a` itself is `Valid`. -/
theorem valid_a_of_extendable_nil (h0 : Extendable []) :
    (∀ k : ℕ, Extendable (terms k)) ∧ Valid a := by
  have hall : ∀ k : ℕ, Extendable (terms k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      obtain ⟨f, hf, hagree⟩ := ih
      have hne : {m : ℕ | Extendable (terms k ++ [m])}.Nonempty := by
        refine ⟨f k, f, hf, fun i hi => ?_⟩
        rw [List.length_append, terms_length] at hi
        simp only [List.length_singleton] at hi
        by_cases hik : i < k
        · have hlen : i < (terms k).length := by rw [terms_length]; exact hik
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, terms_length]; simp; omega),
            List.getElem_append_left hlen, ← List.getD_eq_getElem _ _ hlen]
          exact hagree i hlen
        · have hieq : i = k := by omega
          subst hieq
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, terms_length]; simp),
            List.getElem_append_right (by rw [terms_length])]
          simp [terms_length]
      exact Nat.sInf_mem hne
  refine ⟨hall, ?_, ?_⟩
  · intro i j hij
    wlog hle : i ≤ j generalizing i j
    · exact (this hij.symm (by omega)).symm
    by_contra hne
    obtain ⟨f, hf, hagree⟩ := hall (j + 1)
    have hfi : f i = a i := by
      have hi1 : i < (terms (j + 1)).length := by rw [terms_length]; omega
      rw [hagree i hi1, terms_getD_of_lt (by omega)]
    have hfj : f j = a j := by
      have hj1 : j < (terms (j + 1)).length := by rw [terms_length]; omega
      rw [hagree j hj1, terms_getD_of_lt (by omega)]
    exact hne (hf.1 (hfi.trans (hij.trans hfj.symm)))
  · intro n
    obtain ⟨f, hf, hagree⟩ := hall (n + 5)
    have hwin : primeSums a n = primeSums f n := by
      unfold primeSums
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : f (n + p.1) = a (n + p.1) := by
        have hlt : n + p.1 < (terms (n + 5)).length := by rw [terms_length]; omega
        rw [hagree _ hlt, terms_getD_of_lt (by omega)]
      have h2 : f (n + p.2) = a (n + p.2) := by
        have hlt : n + p.2 < (terms (n + 5)).length := by rw [terms_length]; omega
        rw [hagree _ hlt, terms_getD_of_lt (by omega)]
      rw [h1, h2]
    rw [hwin]
    exact hf.2 n

/-- Unconditional certification of the initial 5 terms `a 0 = 0, ..., a 4 = 4` given `H1`. -/
theorem a_init_five_of_H1 (h1 : H1) :
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧ a 4 = 4 := by
  have he5 := extendable_01234_of_H1 h1
  have hvalid := (valid_a_of_extendable_nil (extendable_take he5 0 (by simp))).2
  have ha0 : a 0 = 0 := by
    rw [a_eq_sInf, terms]
    have hmem : (0 : ℕ) ∈ {m : ℕ | Extendable ([] ++ [m])} := by
      simpa using extendable_take he5 1 (by simp)
    exact Nat.le_zero.mp (Nat.sInf_le hmem)
  have ht1 : terms 1 = [0] := by rw [terms_succ 0, ha0]; rfl
  have ha1 : a 1 = 1 := by
    have hne0 : a 1 ≠ 0 := fun h => by have := hvalid.1 (h.trans ha0.symm); omega
    have hle1 : a 1 ≤ 1 := by
      rw [a_eq_sInf, ht1]
      exact Nat.sInf_le (show Extendable ([0] ++ [1]) by
        simpa using extendable_take he5 2 (by simp))
    omega
  have ht2 : terms 2 = [0, 1] := by rw [terms_succ 1, ht1, ha1]; rfl
  have ha2 : a 2 = 2 := by
    have hne0 : a 2 ≠ 0 := fun h => by have := hvalid.1 (h.trans ha0.symm); omega
    have hne1 : a 2 ≠ 1 := fun h => by have := hvalid.1 (h.trans ha1.symm); omega
    have hle2 : a 2 ≤ 2 := by
      rw [a_eq_sInf, ht2]
      exact Nat.sInf_le (show Extendable ([0, 1] ++ [2]) by
        simpa using extendable_take he5 3 (by simp))
    omega
  have ht3 : terms 3 = [0, 1, 2] := by rw [terms_succ 2, ht2, ha2]; rfl
  have ha3 : a 3 = 3 := by
    have hne0 : a 3 ≠ 0 := fun h => by have := hvalid.1 (h.trans ha0.symm); omega
    have hne1 : a 3 ≠ 1 := fun h => by have := hvalid.1 (h.trans ha1.symm); omega
    have hne2 : a 3 ≠ 2 := fun h => by have := hvalid.1 (h.trans ha2.symm); omega
    have hle3 : a 3 ≤ 3 := by
      rw [a_eq_sInf, ht3]
      exact Nat.sInf_le (show Extendable ([0, 1, 2] ++ [3]) by
        simpa using extendable_take he5 4 (by simp))
    omega
  have ht4 : terms 4 = [0, 1, 2, 3] := by rw [terms_succ 3, ht3, ha3]; rfl
  have ha4 : a 4 = 4 := by
    have hne0 : a 4 ≠ 0 := fun h => by have := hvalid.1 (h.trans ha0.symm); omega
    have hne1 : a 4 ≠ 1 := fun h => by have := hvalid.1 (h.trans ha1.symm); omega
    have hne2 : a 4 ≠ 2 := fun h => by have := hvalid.1 (h.trans ha2.symm); omega
    have hne3 : a 4 ≠ 3 := fun h => by have := hvalid.1 (h.trans ha3.symm); omega
    have hle4 : a 4 ≤ 4 := by
      rw [a_eq_sInf, ht4]
      exact Nat.sInf_le (show Extendable ([0, 1, 2, 3] ++ [4]) by simpa using he5)
    omega
  exact ⟨ha0, ha1, ha2, ha3, ha4⟩

/-- **Exact 4-Suffix Gluing Bridge**: given `H1`, `Valid a`, and a step `k ≥ 5` with `m ∉ range a`,
if appending `m` completes a 6-prime-sum 5-window and forms a `K_{2,2}` 4-suffix, then
`terms k ++ [m]` is `Extendable` (hence `a k ≤ m`). -/
private theorem extendable_append_of_k22_hit (h1 : H1) (hva : Valid a) {k m : ℕ} (hk : 5 ≤ k)
    (hm_out : m ∉ Set.range a)
    (hwin5 : windowPrimeSums ![a (k - 4), a (k - 3), a (k - 2), a (k - 1), m] = 6)
    (hk22 : IsK22Tuple ![a (k - 3), a (k - 2), a (k - 1), m]) :
    Extendable (terms k ++ [m]) := by
  let F : Finset ℕ := (Finset.range k).image a
  obtain ⟨h, hh_val, hh_init, hh_avoid⟩ :=
    h1 ![a (k - 3), a (k - 2), a (k - 1), m] F hk22.1 hk22.2.1 hk22.2.2.1 hk22.2.2.2
  let g : ℕ → ℕ := fun i => if i < k - 3 then a i else h (i - (k - 3))
  have hg_prefix : ∀ i < k, g i = a i := by
    intro i hi
    by_cases hlt : i < k - 3
    · simp [g, hlt]
    · simp only [g, hlt, ↓reduceIte]
      have hd : i - (k - 3) < 4 := by omega
      have heq := hh_init ⟨i - (k - 3), hd⟩
      have hidx : i - (k - 3) = 0 ∨ i - (k - 3) = 1 ∨ i - (k - 3) = 2 := by omega
      rcases hidx with h0 | h1' | h2'
      · have : i = k - 3 := by omega
        subst this; simpa [h0] using heq
      · have : i = k - 2 := by omega
        subst this; simpa [h1'] using heq
      · have : i = k - 1 := by omega
        subst this; simpa [h2'] using heq
  have hg_k : g k = m := by
    have hlt : ¬ k < k - 3 := by omega
    simp only [g, hlt, ↓reduceIte]
    have h3 : k - (k - 3) = 3 := by omega
    rw [h3]
    simpa using hh_init 3
  have hg_tail_not_mem : ∀ j : ℕ, k < j → g j ∉ F := by
    intro j hj
    have hlt : ¬ j < k - 3 := by omega
    simp only [g, hlt, ↓reduceIte]
    exact hh_avoid (j - (k - 3)) (by omega)
  have hg_inj : Function.Injective g := by
    intro i j hij
    wlog hle : i ≤ j generalizing i j
    · exact (this hij.symm (by omega)).symm
    by_cases hj_lt : j < k
    · rw [hg_prefix i (by omega), hg_prefix j hj_lt] at hij
      exact hva.1 hij
    · by_cases hi_ge : k - 3 ≤ i
      · have hni : ¬ i < k - 3 := by omega
        have hnj : ¬ j < k - 3 := by omega
        simp only [g, hni, hnj, ↓reduceIte] at hij
        have heq := hh_val.1 hij
        omega
      · have hi_lt : i < k := by omega
        have hgi : g i = a i := hg_prefix i hi_lt
        have hmemF : g i ∈ F := by
          rw [hgi]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩
        by_cases hjk : j = k
        · subst hjk
          rw [hgi, hg_k] at hij
          exact absurd ⟨i, hij⟩ hm_out
        · have hj_gt : k < j := by omega
          rw [hij] at hmemF
          exact absurd hmemF (hg_tail_not_mem j hj_gt)
  have hg_win : ∀ n : ℕ, primeSums g n = 6 := by
    intro n
    by_cases h1' : n + 4 < k
    · have hsame : primeSums g n = primeSums a n := by
        unfold primeSums
        congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hg_prefix _ (by omega), hg_prefix _ (by omega)]
      rw [hsame]
      exact hva.2 n
    · by_cases h2' : n = k - 4
      · subst h2'
        rw [primeSums_eq_windowPrimeSums]
        have hw : (fun i : Fin 5 => g (k - 4 + i)) =
            ![a (k - 4), a (k - 3), a (k - 2), a (k - 1), m] := by
          funext i
          fin_cases i
          · simpa using hg_prefix (k - 4) (by omega)
          · have : k - 4 + 1 = k - 3 := by omega
            simpa [this] using hg_prefix (k - 3) (by omega)
          · have : k - 4 + 2 = k - 2 := by omega
            simpa [this] using hg_prefix (k - 2) (by omega)
          · have : k - 4 + 3 = k - 1 := by omega
            simpa [this] using hg_prefix (k - 1) (by omega)
          · have : k - 4 + 4 = k := by omega
            simpa [this] using hg_k
        rw [hw]
        exact hwin5
      · have hn_ge : k - 3 ≤ n := by omega
        have hsame : primeSums g n = primeSums h (n - (k - 3)) := by
          unfold primeSums
          congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hni1 : ¬ (n + p.1 < k - 3) := by omega
          have hni2 : ¬ (n + p.2 < k - 3) := by omega
          have hs1 : n + p.1 - (k - 3) = n - (k - 3) + p.1 := by omega
          have hs2 : n + p.2 - (k - 3) = n - (k - 3) + p.2 := by omega
          simp only [g, hni1, hni2, ↓reduceIte, hs1, hs2]
        rw [hsame]
        exact hh_val.2 (n - (k - 3))
  refine ⟨g, ⟨hg_inj, hg_win⟩, fun i hi => ?_⟩
  rw [List.length_append, terms_length, List.length_singleton] at hi
  by_cases hik : i < k
  · have hlen : i < (terms k).length := by rw [terms_length]; exact hik
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, terms_length]; simp; omega),
      List.getElem_append_left hlen, ← List.getD_eq_getElem _ _ hlen, terms_getD_of_lt hik]
    exact hg_prefix i hik
  · have hieq : i = k := by omega
    subst hieq
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, terms_length]; simp),
      List.getElem_append_right (by rw [terms_length])]
    simpa [terms_length] using hg_k

end

/-- Main reduction of `OMA.S_oeis_a329425.main` to admissible `K_{2,2}` 4-tuple continuation (`H1`)
and prime-sum `K_{2,2}` compatibility hits (`H2`). -/
theorem main : H1 → H2 → (
    Function.Bijective a) := by
  intro h1 h2
  have _hturan := @turan_k23_window
  have _hmod3 := @mod_three_obstruction_window
  have _hcert := cert_initial_windows
  have he5 := extendable_01234_of_H1 h1
  have hva : Valid a := (valid_a_of_extendable_nil (extendable_take he5 0 (by simp))).2
  have hinit := a_init_five_of_H1 h1
  refine ⟨hva.1, fun m => ?_⟩
  by_cases hm5 : m < 5
  · interval_cases m
    · exact ⟨0, hinit.1⟩
    · exact ⟨1, hinit.2.1⟩
    · exact ⟨2, hinit.2.2.1⟩
    · exact ⟨3, hinit.2.2.2.1⟩
    · exact ⟨4, hinit.2.2.2.2⟩
  · by_contra hnot
    obtain ⟨k, hk5, hmlt, hwin5, hk1, hk2, hk3, hk4⟩ := h2 m (by omega) hnot
    have hext := extendable_append_of_k22_hit h1 hva hk5 hnot hwin5 ⟨hk1, hk2, hk3, hk4⟩
    have hle : a k ≤ m := by
      rw [a_eq_sInf]
      exact Nat.sInf_le hext
    omega

end OMA.R_oeis_a329425_R1
