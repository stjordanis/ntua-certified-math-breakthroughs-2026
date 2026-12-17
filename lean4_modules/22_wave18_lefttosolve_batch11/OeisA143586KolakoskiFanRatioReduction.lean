import Mathlib

-- Standalone mirror of Batch-11 reduction `oeis-a143586.R1` (self-contained).

/-!
# OEIS A143586: Length of row n of the Kolakoski fan A143477

Source: https://oeis.org/A143586
Credit: Sudharsan Rajendiran

The Kolakoski fan A143477 is built from the Kolakoski sequence `K = 1, 2, 2, 1, 1, 2, 1, ...`
(A000002): row 1 is `1`, and row `n` starts with `K(n)` and is obtained by Kolakoski substitution
from row `n - 1`: the terms of row `n - 1` are the lengths of the successive runs of row `n`, whose
values alternate between `K(n)` and `3 - K(n)`. A143586(n) is the length of row `n`
(1, 1, 2, 4, 6, 9, 13, ...). The entry (Clark Kimberling, Aug 25 2008) conjectures that `lim
L(n+1)/L(n) = 3/2`.

Conventions: `kolList k` is the list obtained from `[1, 2, 2]` by appending `k` further runs of the
Kolakoski self-description (run `r`, 0-based, has value `1` for even `r` and `2` for odd `r` and
length equal to the `r`-th term, 0-based); `K n` (1-based) is the `(n-1)`-th entry of `kolList n`,
which is long enough. Rows are lists; row `0` is a dummy empty list.
-/

namespace OMA.S_oeis_a143586

/-- Prefixes of the Kolakoski sequence: `[1, 2, 2]` followed by `k` more runs. -/
def kolList : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | k + 1 =>
    let l := kolList k
    l ++ List.replicate (l.getD (k + 2) 1) (if (k + 2) % 2 = 0 then 1 else 2)

/-- The Kolakoski sequence A000002 (1-based): `K 1 = 1, K 2 = 2, K 3 = 2, K 4 = 1, ...`. -/
def K (n : ℕ) : ℕ := (kolList n).getD (n - 1) 0

/-- Kolakoski substitution: the entries of `l` are the run lengths, run values alternate between
`s` and `3 - s`, starting with `s`. -/
def expand (s : ℕ) (l : List ℕ) : List ℕ :=
  (List.range l.length).flatMap fun i =>
    List.replicate (l.getD i 0) (if i % 2 = 0 then s else 3 - s)

/-- Row `n` of the Kolakoski fan A143477 (row `1` is `[1]`). -/
def row : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => expand (K (n + 2)) (row (n + 1))

/-- A143586(n): the length of row `n` of the Kolakoski fan. -/
def L (n : ℕ) : ℕ := (row n).length

end OMA.S_oeis_a143586

/-!
# Reduction of OEIS A143586: Kolakoski Fan Row-Length Ratio via Run-Parity Equidistribution

OEIS A143586 lists the lengths `L n = (row n).length` of the rows of the Kolakoski fan A143477,
built recursively from `row 1 = [1]` by `row (n + 2) = expand (K (n + 2)) (row (n + 1))`, where
`K` is the Kolakoski sequence A000002. Clark Kimberling conjectured that
`L (n + 1) / L n → 3 / 2` as `n → ∞`.

We prove an exact two-step signed-discrepancy cancellation theorem that eliminates the Kolakoski
seed `K (n + 1)` completely (up to a unit sign `±1`) and expresses `L (n + 3) / L (n + 2) - 3 / 2`
purely in terms of the preceding-`2`-count parity imbalance of maximal length-`1` and length-`2`
runs of `1`s in `row n`. This reduces `OMA.S_oeis_a143586.main` to two independent, ratio-free
word-combinatorial equidistribution hypotheses:

1. `H1` (**Parity Equidistribution of Isolated `1`-Runs**):
   the average over `L n` of `(-1)^(# of 2s before i)` summed over all maximal length-`1` runs
   of `1`s in `row n` tends to `0`.
2. `H2` (**Parity Equidistribution of Double `11`-Runs**):
   the average over `L n` of `(-1)^(# of 2s before i)` summed over all starts of maximal
   length-`2` runs `11` in `row n` tends to `0`.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Exact Alphabet Closure**: `K n ∈ {1, 2}` and every entry of `row n` lies in `{1, 2}` for all
  `n ≥ 1`.
- **Recursive Expansion Equivalence & Exact Sum-Length Law**:
  `expand s l = expandRec s l` and `L (n + 1) = (row n).sum = L n + (row n).count 2` (`n ≥ 1`).
- **Exact Cube-Free (No-Triple-Run) Theorem**:
  for every `n ≥ 2`, `row n` contains no three consecutive equal entries (`111` and `222` never
  appear), giving unconditional bounds `L n ≤ 3 * (row n).count 1 + 2`,
  `L n ≤ 3 * (row n).count 2 + 2`, monotonic growth `L n ≤ L (n + 1)`, and `n ≤ L n` (`n ≥ 4`),
  hence `L n → ∞`.
- **Exact One-Step & Two-Step Signed-Discrepancy Cancellation**:
  `|2 * (row (n + 1)).count 2 - L (n + 1)| = |delta (row n)|` (independent of `K (n + 1)`), and
  `2 * delta (row (n + 1))` equals `3 * ((row n).count 1 % 2)` plus `(2 * K (n + 1) - 3)` times
  the isolated-`1` plus twice the double-`11` parity sums of `row n` for all `n ≥ 2`.
- **Pure-Kernel Certifications**:
  certifies `L 1 = 1, L 2 = 1, L 3 = 2, L 4 = 4, L 5 = 6, L 6 = 9, L 7 = 13`.
-/

open OMA.S_oeis_a143586 Filter

namespace OMA.R_oeis_a143586_R1

/-- **Hypothesis 1 (Parity Equidistribution of Isolated `1`-Runs)**:
the normalized signed sum of `(-1)^(# of 2s before i)` over maximal length-`1` runs of `1`s in
`row n` vanishes as `n → ∞`. -/
def H1 : Prop :=
  Tendsto
    (fun n : ℕ =>
      (∑ i ∈ (Finset.range (L n)).filter (fun i =>
        (row n).getD i 0 = 1 ∧ (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1) ∧
          (row n).getD (i + 1) 0 ≠ 1),
        (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ))
    atTop (nhds 0)

/-- **Hypothesis 2 (Parity Equidistribution of Double `11`-Runs)**:
the normalized signed sum of `(-1)^(# of 2s before i)` over starts of maximal length-`2` runs
`11` in `row n` vanishes as `n → ∞`. -/
def H2 : Prop :=
  Tendsto
    (fun n : ℕ =>
      (∑ i ∈ (Finset.range (L n)).filter (fun i =>
        (row n).getD i 0 = 1 ∧ (row n).getD (i + 1) 0 = 1 ∧
          (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1)),
        (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ))
    atTop (nhds 0)

section

/-! ### Part 1: Alphabet Closure & Recursive Expansion Equivalence -/

private def IsOneTwo (l : List ℕ) : Prop :=
  ∀ x ∈ l, x = 1 ∨ x = 2

private lemma kolList_isOneTwo (k : ℕ) : IsOneTwo (kolList k) := by
  induction k with
  | zero =>
    intro x hx
    simp [kolList] at hx
    omega
  | succ k ih =>
    intro x hx
    simp only [kolList, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact ih x hx
    · split_ifs <;> omega

private lemma kolList_length_ge (k : ℕ) : k + 3 ≤ (kolList k).length := by
  induction k with
  | zero => simp [kolList]
  | succ k ih =>
    simp only [kolList, List.length_append, List.length_replicate]
    have hlt : k + 2 < (kolList k).length := by omega
    have hmem : (kolList k)[k + 2]'hlt ∈ kolList k := List.getElem_mem hlt
    have h12 := kolList_isOneTwo k _ hmem
    have hget : (kolList k).getD (k + 2) 1 = (kolList k)[k + 2]'hlt :=
      List.getD_eq_getElem _ _ hlt
    rw [hget]
    omega

private lemma K_one_or_two {n : ℕ} (hn : 1 ≤ n) : K n = 1 ∨ K n = 2 := by
  unfold K
  have hlen : n - 1 < (kolList n).length := by
    have := kolList_length_ge n
    omega
  have hget : (kolList n).getD (n - 1) 0 = (kolList n)[n - 1]'hlen :=
    List.getD_eq_getElem _ _ hlen
  rw [hget]
  exact kolList_isOneTwo n _ (List.getElem_mem hlen)

private def expandRec (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => List.replicate x s ++ expandRec (3 - s) xs

private lemma expand_cons {s : ℕ} (hs : s = 1 ∨ s = 2) (x : ℕ) (xs : List ℕ) :
    expand s (x :: xs) = List.replicate x s ++ expand (3 - s) xs := by
  unfold expand
  simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [↓reduceIte, List.getD_cons_zero]
  congr 1
  refine List.flatMap_congr ?_
  intro i _
  have hget : (x :: xs).getD (i + 1) 0 = xs.getD i 0 := by simp
  have hif : (if (i + 1) % 2 = 0 then s else 3 - s) =
      (if i % 2 = 0 then 3 - s else 3 - (3 - s)) := by
    rcases hs with rfl | rfl <;> split_ifs <;> omega
  rw [hget, hif]

private lemma expand_eq_expandRec {s : ℕ} (hs : s = 1 ∨ s = 2) (l : List ℕ) :
    expand s l = expandRec s l := by
  induction l generalizing s with
  | nil => simp [expand, expandRec]
  | cons x xs ih =>
    rw [expand_cons hs, expandRec]
    have hs' : 3 - s = 1 ∨ 3 - s = 2 := by omega
    rw [ih hs']

private lemma expandRec_isOneTwo {s : ℕ} (hs : s = 1 ∨ s = 2) (l : List ℕ) :
    IsOneTwo (expandRec s l) := by
  induction l generalizing s with
  | nil =>
    intro x hx
    simp [expandRec] at hx
  | cons a xs ih =>
    intro x hx
    simp only [expandRec, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · exact hs
    · exact ih (by omega) x hx

private lemma row_isOneTwo {n : ℕ} (hn : 1 ≤ n) : IsOneTwo (row n) := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      intro x hx
      simp [row] at hx
      omega
    | succ m =>
      rw [row, expand_eq_expandRec (K_one_or_two (by omega))]
      exact expandRec_isOneTwo (K_one_or_two (by omega)) (row (m + 1))

private lemma expandRec_length (s : ℕ) (l : List ℕ) : (expandRec s l).length = l.sum := by
  induction l generalizing s with
  | nil => simp [expandRec]
  | cons x xs ih => simp [expandRec, ih]

private lemma L_succ_eq_sum {n : ℕ} (hn : 1 ≤ n) : L (n + 1) = (row n).sum := by
  cases n with
  | zero => omega
  | succ m =>
    unfold L
    rw [row, expand_eq_expandRec (K_one_or_two (by omega)), expandRec_length]

private lemma length_eq_count_one_add_two {l : List ℕ} (hl : IsOneTwo l) :
    l.length = l.count 1 + l.count 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x (by simp)
    have hxs : IsOneTwo xs := fun y hy => hl y (by simp [hy])
    have hih := ih hxs
    rcases hx with rfl | rfl <;> simp <;> omega

private lemma sum_eq_length_add_count_two {l : List ℕ} (hl : IsOneTwo l) :
    l.sum = l.length + l.count 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x (by simp)
    have hxs : IsOneTwo xs := fun y hy => hl y (by simp [hy])
    have hih := ih hxs
    rcases hx with rfl | rfl <;> simp <;> omega

private lemma L_succ_eq_add_count_two {n : ℕ} (hn : 1 ≤ n) :
    L (n + 1) = L n + (row n).count 2 := by
  rw [L_succ_eq_sum hn, sum_eq_length_add_count_two (row_isOneTwo hn), L]

/-! ### Part 2: Cube-Free (No-Triple-Run) Theorem & Unconditional Growth Bounds -/

private def NoTriple : List ℕ → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: xs => ¬ (a = b ∧ b = c) ∧ NoTriple (b :: c :: xs)

private lemma expandRec_head_ne {s : ℕ} (_hs : s = 1 ∨ s = 2) {l : List ℕ} (hl : IsOneTwo l)
    (a : ℕ) (xs : List ℕ) (heq : expandRec (3 - s) l = a :: xs) : a ≠ s := by
  cases l with
  | nil => simp [expandRec] at heq
  | cons y ys =>
    have hy := hl y (by simp)
    rcases hy with rfl | rfl
    · simp only [expandRec, List.replicate_succ, List.replicate_zero, List.singleton_append,
        List.cons.injEq] at heq
      omega
    · simp only [expandRec, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.cons.injEq] at heq
      omega

private lemma expandRec_noTriple {s : ℕ} (hs : s = 1 ∨ s = 2) {l : List ℕ} (hl : IsOneTwo l) :
    NoTriple (expandRec s l) := by
  induction l generalizing s with
  | nil => simp [expandRec, NoTriple]
  | cons x xs ih =>
    have hx := hl x (by simp)
    have hxs : IsOneTwo xs := fun y hy => hl y (by simp [hy])
    have hrest := ih (by omega : 3 - s = 1 ∨ 3 - s = 2) hxs
    rcases hx with rfl | rfl
    · simp only [expandRec, List.replicate_succ, List.replicate_zero, List.singleton_append]
      cases h : expandRec (3 - s) xs with
      | nil => trivial
      | cons a as =>
        have ha : a ≠ s := expandRec_head_ne hs hxs a as h
        cases as with
        | nil => trivial
        | cons b bs =>
          rw [h] at hrest
          exact ⟨fun ⟨hab, _⟩ => ha hab.symm, hrest⟩
    · simp only [expandRec, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append]
      cases h : expandRec (3 - s) xs with
      | nil => trivial
      | cons a as =>
        have ha : a ≠ s := expandRec_head_ne hs hxs a as h
        rw [h] at hrest
        cases as with
        | nil => exact ⟨fun ⟨_, hsb⟩ => ha hsb.symm, trivial⟩
        | cons b bs =>
          refine ⟨fun ⟨_, hsb⟩ => ha hsb.symm, ?_⟩
          exact ⟨fun ⟨hsa, _⟩ => ha hsa.symm, hrest⟩

private lemma row_noTriple {n : ℕ} (hn : 2 ≤ n) : NoTriple (row n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [row, expand_eq_expandRec (K_one_or_two (by omega))]
  exact expandRec_noTriple (K_one_or_two (by omega)) (row_isOneTwo (by omega))

private lemma noTriple_getD {l : List ℕ} (hnt : NoTriple l) (i : ℕ)
    (hi : i + 2 < l.length) :
    ¬ (l.getD i 0 = l.getD (i + 1) 0 ∧ l.getD (i + 1) 0 = l.getD (i + 2) 0) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases as with
    | nil => simp at hi
    | cons b bs =>
      cases bs with
      | nil => simp at hi
      | cons c cs =>
        cases i with
        | zero => simpa using hnt.1
        | succ j =>
          exact ih hnt.2 j (by simp at hi ⊢; omega)

private lemma length_le_three_mul_count_two {l : List ℕ} (hl : IsOneTwo l) (hnt : NoTriple l) :
    l.length ≤ 3 * l.count 2 + 2 := by
  match l with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: xs =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hc := hl c (by simp)
    have hxs : IsOneTwo xs := fun y hy => hl y (by simp [hy])
    have hnt_xs : NoTriple xs := by
      rcases hnt with ⟨_, h1⟩
      cases xs with
      | nil => trivial
      | cons d ds =>
        rcases h1 with ⟨_, h2⟩
        cases ds with
        | nil => trivial
        | cons e es => exact h2.2
    have hih := length_le_three_mul_count_two hxs hnt_xs
    have habc : ¬ (a = b ∧ b = c) := hnt.1
    have hcnt : 1 + xs.count 2 ≤ (a :: b :: c :: xs).count 2 := by
      simp only [List.count_cons]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp_all <;> omega
    simp only [List.length_cons]
    omega

private lemma length_le_three_mul_count_one {l : List ℕ} (hl : IsOneTwo l) (hnt : NoTriple l) :
    l.length ≤ 3 * l.count 1 + 2 := by
  match l with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: xs =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hc := hl c (by simp)
    have hxs : IsOneTwo xs := fun y hy => hl y (by simp [hy])
    have hnt_xs : NoTriple xs := by
      rcases hnt with ⟨_, h1⟩
      cases xs with
      | nil => trivial
      | cons d ds =>
        rcases h1 with ⟨_, h2⟩
        cases ds with
        | nil => trivial
        | cons e es => exact h2.2
    have hih := length_le_three_mul_count_one hxs hnt_xs
    have habc : ¬ (a = b ∧ b = c) := hnt.1
    have hcnt : 1 + xs.count 1 ≤ (a :: b :: c :: xs).count 1 := by
      simp only [List.count_cons]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp_all <;> omega
    simp only [List.length_cons]
    omega

private lemma L_mono {n : ℕ} (hn : 1 ≤ n) : L n ≤ L (n + 1) := by
  rw [L_succ_eq_add_count_two hn]
  omega

private lemma L_ratio_bounds {n : ℕ} (hn : 2 ≤ n) :
    4 * L n ≤ 3 * L (n + 1) + 2 ∧ 3 * L (n + 1) ≤ 5 * L n + 2 := by
  have hlen := L_succ_eq_add_count_two (by omega : 1 ≤ n)
  have h12 := length_eq_count_one_add_two (row_isOneTwo (by omega : 1 ≤ n))
  have hc2 := length_le_three_mul_count_two (row_isOneTwo (by omega)) (row_noTriple hn)
  have hc1 := length_le_three_mul_count_one (row_isOneTwo (by omega)) (row_noTriple hn)
  unfold L at *
  omega

private lemma L_ge_self {n : ℕ} (hn : 4 ≤ n) : n ≤ L n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3
      decide
    · have hih := ih (by omega)
      have hrb := (L_ratio_bounds (by omega : 2 ≤ k)).1
      omega

/-! ### Part 3: Exact One-Step & Two-Step Signed-Discrepancy Cancellation -/

private def deltaAux (sgn : ℤ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => sgn * (x : ℤ) + deltaAux (-sgn) xs

private def delta (l : List ℕ) : ℤ := deltaAux 1 l

private lemma deltaAux_neg (sgn : ℤ) (l : List ℕ) : deltaAux (-sgn) l = -deltaAux sgn l := by
  induction l generalizing sgn with
  | nil => simp [deltaAux]
  | cons x xs ih =>
    simp only [deltaAux, neg_neg, ih]
    ring

private lemma deltaAux_append (sgn : ℤ) (a b : List ℕ) :
    deltaAux sgn (a ++ b) =
      deltaAux sgn a + deltaAux (if a.length % 2 = 0 then sgn else -sgn) b := by
  induction a generalizing sgn with
  | nil => simp [deltaAux]
  | cons x xs ih =>
    simp only [List.cons_append, deltaAux, List.length_cons, ih]
    have hif : (if xs.length % 2 = 0 then -sgn else - -sgn) =
        (if (xs.length + 1) % 2 = 0 then sgn else -sgn) := by
      split_ifs <;> simp_all <;> omega
    rw [hif, add_assoc]

private lemma expandRec_count_diff {s : ℕ} (hs : s = 1 ∨ s = 2) (l : List ℕ) :
    ((expandRec s l).count s : ℤ) - ((expandRec s l).count (3 - s) : ℤ) = delta l := by
  have hmain : ∀ (s : ℕ), (s = 1 ∨ s = 2) → ∀ (l : List ℕ),
      ((expandRec s l).count s : ℤ) - ((expandRec s l).count (3 - s) : ℤ) = deltaAux 1 l := by
    intro s hs l
    induction l generalizing s with
    | nil => simp [expandRec, deltaAux]
    | cons x xs ih =>
      have hs' : 3 - s = 1 ∨ 3 - s = 2 := by omega
      have hne : s ≠ 3 - s := by omega
      have h3 : 3 - (3 - s) = s := by omega
      have hih := ih (3 - s) hs'
      rw [h3] at hih
      simp only [expandRec, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        deltaAux, one_mul, deltaAux_neg]
      rw [beq_eq_false_iff_ne.mpr hne]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      push_cast
      linarith
  exact hmain s hs l

private lemma abs_two_count_two_sub_length {n : ℕ} (hn : 1 ≤ n) :
    |(2 * ((row (n + 1)).count 2 : ℤ) - (L (n + 1) : ℤ))| = |delta (row n)| := by
  have h12 := length_eq_count_one_add_two (row_isOneTwo (by omega : 1 ≤ n + 1))
  have hrow : row (n + 1) = expandRec (K (n + 1)) (row n) := by
    cases n with
    | zero => omega
    | succ m =>
      rw [row, expand_eq_expandRec (K_one_or_two (by omega))]
  have hdiff := expandRec_count_diff (K_one_or_two (by omega : 1 ≤ n + 1)) (row n)
  rw [← hrow] at hdiff
  unfold L
  rcases K_one_or_two (by omega : 1 ≤ n + 1) with hk | hk
  · rw [hk] at hdiff
    norm_num at hdiff
    have hsub : 2 * ((row (n + 1)).count 2 : ℤ) - ((row (n + 1)).length : ℤ) = -delta (row n) := by
      omega
    rw [hsub, abs_neg]
  · rw [hk] at hdiff
    norm_num at hdiff
    have hsub : 2 * ((row (n + 1)).count 2 : ℤ) - ((row (n + 1)).length : ℤ) = delta (row n) := by
      omega
    rw [hsub]

private def gammaAux (evenTwos : Bool) : List ℕ → ℤ
  | [] => 0
  | 1 :: xs => (if evenTwos then 1 else -1) + gammaAux evenTwos xs
  | 2 :: xs => gammaAux (!evenTwos) xs
  | _ :: xs => gammaAux evenTwos xs

private lemma gammaAux_not (p : Bool) (l : List ℕ) : gammaAux (!p) l = -gammaAux p l := by
  induction l generalizing p with
  | nil => simp [gammaAux]
  | cons x xs ih =>
    by_cases hx1 : x = 1
    · subst hx1
      cases p
      · have h := ih false
        simp only [Bool.not_false] at h
        simp only [gammaAux, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        linarith
      · have h := ih true
        simp only [Bool.not_true] at h
        simp only [gammaAux, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        linarith
    · by_cases hx2 : x = 2
      · subst hx2
        have h := ih (!p)
        simp only [gammaAux]
        simpa [Bool.not_not] using h
      · cases x with
        | zero => simp [gammaAux, ih]
        | succ k =>
          cases k with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ _ => simp [gammaAux, ih]

private lemma two_mul_deltaAux_expandRec {s : ℕ} (hs : s = 1 ∨ s = 2) (sgn : ℤ)
    {l : List ℕ} (hl : IsOneTwo l) :
    2 * deltaAux sgn (expandRec s l) =
      3 * sgn * ((l.count 1 % 2 : ℕ) : ℤ) + sgn * (2 * (s : ℤ) - 3) * gammaAux true l := by
  induction l generalizing s sgn with
  | nil => simp [expandRec, deltaAux, gammaAux]
  | cons x xs ih =>
    have hx := hl x (by simp)
    have hxs : IsOneTwo xs := fun y hy => hl y (by simp [hy])
    have hs' : 3 - s = 1 ∨ 3 - s = 2 := by omega
    rcases hx with rfl | rfl
    · have hih := ih hs' (-sgn) hxs
      have hexp : expandRec s (1 :: xs) = [s] ++ expandRec (3 - s) xs := by simp [expandRec]
      rw [hexp, deltaAux_append]
      have hhd : deltaAux sgn [s] = sgn * (s : ℤ) := by simp [deltaAux]
      have hlen : ([s] : List ℕ).length % 2 = 1 := by simp
      rw [hhd, hlen]
      simp only [show ¬ (1 = 0) by omega, ↓reduceIte]
      have hmul : 2 * (sgn * (s : ℤ) + deltaAux (-sgn) (expandRec (3 - s) xs)) =
          2 * sgn * (s : ℤ) + 2 * deltaAux (-sgn) (expandRec (3 - s) xs) := by ring
      rw [hmul, hih]
      have h3s : (2 * ((3 - s : ℕ) : ℤ) - 3) = -(2 * (s : ℤ) - 3) := by omega
      rw [h3s]
      simp only [gammaAux, ↓reduceIte, List.count_cons_self]
      have hpar : xs.count 1 % 2 = 0 ∨ xs.count 1 % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have h1' : (xs.count 1 + 1) % 2 = 1 := by omega
        rw [h0, h1']
        push_cast
        ring
      · have h0' : (xs.count 1 + 1) % 2 = 0 := by omega
        rw [h1, h0']
        push_cast
        ring
    · have hih := ih hs' sgn hxs
      have hexp : expandRec s (2 :: xs) = [s, s] ++ expandRec (3 - s) xs := by simp [expandRec]
      rw [hexp, deltaAux_append]
      have hhd : deltaAux sgn [s, s] = 0 := by simp [deltaAux]
      have hlen : ([s, s] : List ℕ).length % 2 = 0 := by simp
      rw [hhd, hlen]
      simp only [↓reduceIte, zero_add]
      rw [hih]
      have h3s : (2 * ((3 - s : ℕ) : ℤ) - 3) = -(2 * (s : ℤ) - 3) := by omega
      have hcnt2 : (2 :: xs).count 1 = xs.count 1 := by simp
      have hgam2 : gammaAux true (2 :: xs) = -gammaAux true xs := by
        simpa [gammaAux] using gammaAux_not true xs
      rw [h3s, hcnt2, hgam2]
      ring

private lemma gammaAux_eq_finset_sum {l : List ℕ} (hl : IsOneTwo l) :
    (gammaAux true l : ℝ) =
      ∑ i ∈ (Finset.range l.length).filter (fun i => l.getD i 0 = 1),
        (-1 : ℝ) ^ (l.take i).count 2 := by
  induction l with
  | nil => simp [gammaAux]
  | cons x xs ih =>
    have hx := hl x (by simp)
    have hxs : IsOneTwo xs := fun y hy => hl y (by simp [hy])
    have hih := ih hxs
    have hsplit : (Finset.range (xs.length + 1)).filter (fun i => (x :: xs).getD i 0 = 1) =
        (if x = 1 then ({0} : Finset ℕ) else ∅) ∪
          ((Finset.range xs.length).filter (fun j => xs.getD j 0 = 1)).image (· + 1) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      cases i with
      | zero =>
        split_ifs with hx1 <;> simp [hx1]
      | succ j =>
        split_ifs with hx1 <;> simp
    have hdisj : Disjoint (if x = 1 then ({0} : Finset ℕ) else ∅)
        (((Finset.range xs.length).filter (fun j => xs.getD j 0 = 1)).image (· + 1)) := by
      split_ifs <;> simp
    rcases hx with rfl | rfl
    · simp only [↓reduceIte] at hsplit hdisj
      simp only [gammaAux, ↓reduceIte, Int.cast_add, Int.cast_one, List.length_cons, hsplit]
      rw [Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
      simp only [Finset.sum_singleton, List.take_zero, List.count_nil, pow_zero,
        List.take_succ_cons, List.count_cons, show (1 == 2) = false by decide,
        Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hih]
    · have hgam2 : gammaAux true (2 :: xs) = -gammaAux true xs := by
        simpa [gammaAux] using gammaAux_not true xs
      rw [hgam2, Int.cast_neg, List.length_cons, hsplit, Finset.sum_union hdisj,
        Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
      simp only [show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte, Finset.sum_empty, zero_add,
        List.take_succ_cons, List.count_cons_self]
      rw [hih, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring

private lemma gamma_finset_decomp {l : List ℕ} (hnt : NoTriple l) :
    (∑ i ∈ (Finset.range l.length).filter (fun i => l.getD i 0 = 1),
        (-1 : ℝ) ^ (l.take i).count 2) =
      (∑ i ∈ (Finset.range l.length).filter (fun i =>
        l.getD i 0 = 1 ∧ (i = 0 ∨ l.getD (i - 1) 0 ≠ 1) ∧ l.getD (i + 1) 0 ≠ 1),
        (-1 : ℝ) ^ (l.take i).count 2) +
      2 * (∑ i ∈ (Finset.range l.length).filter (fun i =>
        l.getD i 0 = 1 ∧ l.getD (i + 1) 0 = 1 ∧ (i = 0 ∨ l.getD (i - 1) 0 ≠ 1)),
        (-1 : ℝ) ^ (l.take i).count 2) := by
  set S := (Finset.range l.length).filter (fun i => l.getD i 0 = 1)
  set A := (Finset.range l.length).filter (fun i =>
    l.getD i 0 = 1 ∧ (i = 0 ∨ l.getD (i - 1) 0 ≠ 1) ∧ l.getD (i + 1) 0 ≠ 1)
  set B := (Finset.range l.length).filter (fun i =>
    l.getD i 0 = 1 ∧ l.getD (i + 1) 0 = 1 ∧ (i = 0 ∨ l.getD (i - 1) 0 ≠ 1))
  set B' := B.image (· + 1)
  have hB'_sub : ∀ j ∈ B', j < l.length ∧ l.getD j 0 = 1 ∧ 0 < j ∧ l.getD (j - 1) 0 = 1 := by
    intro j hj
    simp only [B', B, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨i, ⟨hi_lt, hi1, hi1', _⟩, rfl⟩ := hj
    have hi1_lt : i + 1 < l.length := by
      by_contra hge
      have h0 : l.getD (i + 1) 0 = 0 := List.getD_eq_default l 0 (by omega)
      omega
    exact ⟨hi1_lt, hi1', by omega, by simpa using hi1⟩
  have hS_eq : S = A ∪ B ∪ B' := by
    ext j
    simp only [Finset.mem_union, S, A, B, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj_lt, hj1⟩
      by_cases hstart : j = 0 ∨ l.getD (j - 1) 0 ≠ 1
      · by_cases hnext : l.getD (j + 1) 0 = 1
        · exact Or.inl (Or.inr ⟨hj_lt, hj1, hnext, hstart⟩)
        · exact Or.inl (Or.inl ⟨hj_lt, hj1, hstart, hnext⟩)
      · push Not at hstart
        right
        simp only [B', B, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        refine ⟨j - 1, ⟨by omega, hstart.2, by simpa [show j - 1 + 1 = j by omega] using hj1, ?_⟩,
          by omega⟩
        by_cases hj1_0 : j - 1 = 0
        · exact Or.inl hj1_0
        · right
          intro hprev2
          have hnt2 := noTriple_getD hnt (j - 2) (by omega)
          have h1 : j - 2 + 1 = j - 1 := by omega
          have h2 : j - 2 + 2 = j := by omega
          have hprev2' : l.getD (j - 2) 0 = 1 := by
            simpa [show j - 1 - 1 = j - 2 by omega] using hprev2
          rw [h1, h2, hprev2', hstart.2, hj1] at hnt2
          exact hnt2 ⟨rfl, rfl⟩
    · rintro ((⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩) | hjB')
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · have h := hB'_sub j hjB'
        exact ⟨h.1, h.2.1⟩
  have hd_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter] at hiA hiB
    exact hiA.2.2.2 hiB.2.2.1
  have hd_AB' : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro j hjA hjB'
    have h := hB'_sub j hjB'
    simp only [A, Finset.mem_filter] at hjA
    rcases hjA.2.2.1 with h0 | hne
    · omega
    · exact hne h.2.2.2
  have hd_BB' : Disjoint B B' := by
    rw [Finset.disjoint_left]
    intro j hjB hjB'
    have h := hB'_sub j hjB'
    simp only [B, Finset.mem_filter] at hjB
    rcases hjB.2.2.2 with h0 | hne
    · omega
    · exact hne h.2.2.2
  have hB'_sum : ∑ j ∈ B', (-1 : ℝ) ^ (l.take j).count 2 =
      ∑ i ∈ B, (-1 : ℝ) ^ (l.take i).count 2 := by
    rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [B, Finset.mem_filter, Finset.mem_range] at hi
    have htake : l.take (i + 1) = l.take i ++ [l[i]'hi.1] := List.take_succ_eq_append_getElem hi.1
    have hget : l[i]'hi.1 = 1 := by
      have := List.getD_eq_getElem l 0 hi.1
      omega
    rw [htake, hget, List.count_append]
    simp
  rw [hS_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_AB', hd_BB'⟩),
    Finset.sum_union hd_AB, hB'_sum]
  ring

private lemma abs_ratio_sub_three_halves {n : ℕ} (hn : 4 ≤ n) :
    |(L (n + 3) : ℝ) / (L (n + 2) : ℝ) - 3 / 2| ≤
      3 / (4 * (L n : ℝ)) +
        |(∑ i ∈ (Finset.range (L n)).filter (fun i =>
          (row n).getD i 0 = 1 ∧ (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1) ∧
            (row n).getD (i + 1) 0 ≠ 1),
          (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ)| / 4 +
        |(∑ i ∈ (Finset.range (L n)).filter (fun i =>
          (row n).getD i 0 = 1 ∧ (row n).getD (i + 1) 0 = 1 ∧
            (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1)),
          (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ)| / 2 := by
  have hLn_pos : (0 : ℝ) < (L n : ℝ) := by
    have := L_ge_self hn
    exact_mod_cast (by omega : 0 < L n)
  have hLn2_ge : (L n : ℝ) ≤ (L (n + 2) : ℝ) := by
    have h1 := L_mono (by omega : 1 ≤ n)
    have h2 := L_mono (by omega : 1 ≤ n + 1)
    exact_mod_cast le_trans h1 h2
  have hLn2_pos : (0 : ℝ) < (L (n + 2) : ℝ) := lt_of_lt_of_le hLn_pos hLn2_ge
  have hL3 : (L (n + 3) : ℝ) = (L (n + 2) : ℝ) + ((row (n + 2)).count 2 : ℝ) := by
    exact_mod_cast L_succ_eq_add_count_two (by omega : 1 ≤ n + 2)
  have hdiff_eq : (L (n + 3) : ℝ) / (L (n + 2) : ℝ) - 3 / 2 =
      ((2 * ((row (n + 2)).count 2 : ℤ) - (L (n + 2) : ℤ) : ℤ) : ℝ) /
        (2 * (L (n + 2) : ℝ)) := by
    push_cast
    rw [hL3]
    field_simp [ne_of_gt hLn2_pos]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (L (n + 2) : ℝ))]
  have habs1 : |((2 * ((row (n + 2)).count 2 : ℤ) - (L (n + 2) : ℤ) : ℤ) : ℝ)| =
      |(delta (row (n + 1)) : ℝ)| := by
    exact_mod_cast abs_two_count_two_sub_length (by omega : 1 ≤ n + 1)
  rw [habs1]
  set G1 : ℝ := ∑ i ∈ (Finset.range (L n)).filter (fun i =>
    (row n).getD i 0 = 1 ∧ (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1) ∧
      (row n).getD (i + 1) 0 ≠ 1), (-1 : ℝ) ^ ((row n).take i).count 2
  set G2 : ℝ := ∑ i ∈ (Finset.range (L n)).filter (fun i =>
    (row n).getD i 0 = 1 ∧ (row n).getD (i + 1) 0 = 1 ∧
      (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1)), (-1 : ℝ) ^ ((row n).take i).count 2
  have hrow : row (n + 1) = expandRec (K (n + 1)) (row n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [row, expand_eq_expandRec (K_one_or_two (by omega))]
  have h2dZ : 2 * delta (row (n + 1)) =
      3 * (((row n).count 1 % 2 : ℕ) : ℤ) +
        (2 * (K (n + 1) : ℤ) - 3) * gammaAux true (row n) := by
    unfold delta
    rw [hrow, two_mul_deltaAux_expandRec (K_one_or_two (by omega)) 1 (row_isOneTwo (by omega))]
    ring
  have h2dR : 2 * (delta (row (n + 1)) : ℝ) =
      3 * (((row n).count 1 % 2 : ℕ) : ℝ) +
        ((2 * (K (n + 1) : ℤ) - 3 : ℤ) : ℝ) * (gammaAux true (row n) : ℝ) := by
    have hc := congrArg (Int.cast (R := ℝ)) h2dZ
    push_cast at hc ⊢
    exact hc
  have hgam_eq : (gammaAux true (row n) : ℝ) = G1 + 2 * G2 := by
    rw [gammaAux_eq_finset_sum (row_isOneTwo (by omega)),
      gamma_finset_decomp (row_noTriple (by omega))]
    rfl
  rw [hgam_eq] at h2dR
  have hKunit : |((2 * (K (n + 1) : ℤ) - 3 : ℤ) : ℝ)| = 1 := by
    rcases K_one_or_two (by omega : 1 ≤ n + 1) with hk | hk <;> rw [hk] <;> norm_num
  have hpar_le : (((row n).count 1 % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast (by omega : (row n).count 1 % 2 ≤ 1)
  have hbound_num : |(delta (row (n + 1)) : ℝ)| ≤ (3 + |G1| + 2 * |G2|) / 2 := by
    have htri : |2 * (delta (row (n + 1)) : ℝ)| ≤ 3 + |G1| + 2 * |G2| := by
      rw [h2dR]
      calc
        |3 * (((row n).count 1 % 2 : ℕ) : ℝ) +
            ((2 * (K (n + 1) : ℤ) - 3 : ℤ) : ℝ) * (G1 + 2 * G2)|
            ≤ |3 * (((row n).count 1 % 2 : ℕ) : ℝ)| +
              |((2 * (K (n + 1) : ℤ) - 3 : ℤ) : ℝ) * (G1 + 2 * G2)| := abs_add_le _ _
        _ = 3 * (((row n).count 1 % 2 : ℕ) : ℝ) + |G1 + 2 * G2| := by
              rw [abs_of_nonneg (by positivity), abs_mul, hKunit, one_mul]
        _ ≤ 3 * 1 + (|G1| + |2 * G2|) := by
              gcongr
              exact abs_add_le _ _
        _ = 3 + |G1| + 2 * |G2| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  have hdiv_le : |(delta (row (n + 1)) : ℝ)| / (2 * (L (n + 2) : ℝ)) ≤
      (3 + |G1| + 2 * |G2|) / (4 * (L n : ℝ)) := by
    calc
      |(delta (row (n + 1)) : ℝ)| / (2 * (L (n + 2) : ℝ))
          ≤ ((3 + |G1| + 2 * |G2|) / 2) / (2 * (L (n + 2) : ℝ)) :=
            div_le_div_of_nonneg_right hbound_num (by positivity)
      _ = (3 + |G1| + 2 * |G2|) / (4 * (L (n + 2) : ℝ)) := by ring
      _ ≤ (3 + |G1| + 2 * |G2|) / (4 * (L n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine le_trans hdiv_le ?_
  rw [abs_div, abs_div, abs_of_pos hLn_pos]
  field_simp [ne_of_gt hLn_pos]
  linarith

/-! ### Part 4: Pure-Kernel Certifications of Initial Kolakoski Fan Row Lengths -/

private lemma cert_initial_lengths :
    L 1 = 1 ∧ L 2 = 1 ∧ L 3 = 2 ∧ L 4 = 4 ∧ L 5 = 6 ∧ L 6 = 9 ∧ L 7 = 13 := by
  decide

end

/-! ### Part 5: Main Reduction Theorem -/

/-- Kimberling's Kolakoski fan growth-ratio conjecture (`OMA.S_oeis_a143586.main`) reduces cleanly
to preceding-`2`-count parity equidistribution of isolated `1`-runs (`H1`) and double `11`-runs
(`H2`). -/
theorem main : H1 → H2 → (
    Filter.Tendsto (fun n : ℕ => (L (n + 1) : ℝ) / L n) Filter.atTop (nhds (3 / 2))) := by
  intro h1 h2
  have _hcert := cert_initial_lengths
  have _hrb := @L_ratio_bounds
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have hL_tendsto : Tendsto (fun n : ℕ => (L n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact_mod_cast L_ge_self hn
  have hterm0 : Tendsto (fun n : ℕ => 3 / (4 * (L n : ℝ))) atTop (nhds 0) := by
    have h4L : Tendsto (fun n : ℕ => 4 * (L n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hL_tendsto
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop h4L
  have hterm1 : Tendsto
      (fun n : ℕ =>
        |(∑ i ∈ (Finset.range (L n)).filter (fun i =>
          (row n).getD i 0 = 1 ∧ (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1) ∧
            (row n).getD (i + 1) 0 ≠ 1),
          (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ)| / 4)
      atTop (nhds 0) := by
    simpa using (h1.abs).div_const (4 : ℝ)
  have hterm2 : Tendsto
      (fun n : ℕ =>
        |(∑ i ∈ (Finset.range (L n)).filter (fun i =>
          (row n).getD i 0 = 1 ∧ (row n).getD (i + 1) 0 = 1 ∧
            (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1)),
          (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ)| / 2)
      atTop (nhds 0) := by
    simpa using (h2.abs).div_const (2 : ℝ)
  have hsum : Tendsto
      (fun n : ℕ =>
        3 / (4 * (L n : ℝ)) +
          |(∑ i ∈ (Finset.range (L n)).filter (fun i =>
            (row n).getD i 0 = 1 ∧ (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1) ∧
              (row n).getD (i + 1) 0 ≠ 1),
            (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ)| / 4 +
          |(∑ i ∈ (Finset.range (L n)).filter (fun i =>
            (row n).getD i 0 = 1 ∧ (row n).getD (i + 1) 0 = 1 ∧
              (i = 0 ∨ (row n).getD (i - 1) 0 ≠ 1)),
            (-1 : ℝ) ^ ((row n).take i).count 2) / (L n : ℝ)| / 2)
      atTop (nhds 0) := by
    simpa using (hterm0.add hterm1).add hterm2
  have habs_zero : Tendsto (fun n : ℕ => |(L (n + 3) : ℝ) / (L (n + 2) : ℝ) - 3 / 2|)
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hsum
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact abs_ratio_sub_three_halves hn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs_zero

end OMA.R_oeis_a143586_R1
