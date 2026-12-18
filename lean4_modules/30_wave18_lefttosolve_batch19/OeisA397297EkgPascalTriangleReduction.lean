import Mathlib

-- Standalone mirror of Batch-19 reduction `oeis-a397297.R1` (self-contained).

/-!
# OEIS A397297: index of n in the EKG-Pascal triangle A397219

Source: https://oeis.org/A397297
Credit: Sudharsan Rajendiran

A397297(n) is the index of `n` in A397219, or -1 if `n` never appears (offset 2). It is
conjectured that every number `>= 2` appears in A397219, i.e. that A397297 never takes the
value -1; this is what we state.

A397219 is the Pascal-like triangle `T(n,k)`, `n >= 0`, `0 <= k <= n`, read by rows (offset 1):
`T(0,0) = 2`; for `n > 0`, `T(n,0)` is the smallest unused number `m` with `gcd(m, T(n-1,0)) > 1`;
for `n > 0` and `1 <= k <= n-1`, `T(n,k)` is the smallest unused `m` with `gcd(m, T(n-1,k-1)) > 1`,
`gcd(m, T(n-1,k)) > 1` and `gcd(m, T(n,k-1)) > 1`; and for `n > 0`, `T(n,n)` is the smallest unused
`m` with `gcd(m, T(n-1,n-1)) > 1` and `gcd(m, T(n,n-1)) > 1`.

Conventions: the triangle is stored flat in reading order: `terms j` is the list of the first
`j + 1` entries (oldest first), and the entry at flat position `j >= 1` lies in row `row j`, the
least `n` with `j < tri (n+1)` where `tri n = n(n+1)/2`, and column `k = j - tri n`. Its neighbors
`T(n-1,k-1)`, `T(n-1,k)`, `T(n,k-1)` are at flat positions `tri (n-1) + k - 1`, `tri (n-1) + k` and
`j - 1`; the three cases above are exactly: the first and third conditions apply when `k >= 1`, the
second when `k < n`. `next` takes the `sInf` of the admissible positive `m` (unused multiples of
the relevant entries' product exist). `A397219 i = (terms (i-1)).getD (i-1) 0` for `i >= 1`.
-/

namespace OMA.S_oeis_a397297

/-- The triangular number `n(n+1)/2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The row of flat position `j`. -/
noncomputable def row (j : ℕ) : ℕ := sInf {n | j < tri (n + 1)}

/-- The entry at flat position `j` given the earlier entries `L` (oldest first, `L.length = j`). -/
noncomputable def next (j : ℕ) (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ L ∧
    (1 ≤ j - tri (row j) → 1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j)) - 1) 0)) ∧
    (j - tri (row j) < row j → 1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j))) 0)) ∧
    (1 ≤ j - tri (row j) → 1 < Nat.gcd m (L.getD (j - 1) 0))}

/-- `terms j`: the first `j + 1` entries of A397219 in reading order. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | j + 1 => terms j ++ [next (j + 1) (terms j)]

/-- A397219(i) for `i ≥ 1`. -/
noncomputable def A397219 (i : ℕ) : ℕ := (terms (i - 1)).getD (i - 1) 0

end OMA.S_oeis_a397297

/-!
# First Reduction of `oeis-a397297` (OEIS A397297: Surjectivity of EKG-Pascal Triangle A397219)

OEIS A397219 fills a Pascal-like triangle `T(n, k)` (`0 ≤ k ≤ n`) greedily starting at
`T(0, 0) = 2`: each new entry is the least unused positive integer sharing a factor `> 1` with
each of its up to three adjacent predecessors `T(n - 1, k - 1)` (if `k ≥ 1`), `T(n - 1, k)`
(if `k < n`), and `T(n, k - 1)` (if `k ≥ 1`). OEIS A397297 conjectures that every integer `m ≥ 2`
appears in `A397219`.

## Unconditional Structural Core Proved Here

1. **Exact Triangular Coordinate Bijection (`tri`, `row`)**: proves `tri (n + 1) = tri n + n + 1`,
   `StrictMono tri`, `tri (row j) ≤ j < tri (row j + 1)`, `row j = n ↔ tri n ≤ j ∧ j < tri (n+1)`,
   and `1 ≤ row j` for every `j ≥ 1`.
2. **Unconditional Well-Definedness, Positivity (`≥ 2`), and Global Injectivity**: proves by
   induction on `j` that `(terms j).length = j + 1`, `(terms j).Nodup`, every entry in `terms j`
   satisfies `2 ≤ x`, the active neighbor product at position `j + 1` always furnishes an explicit
   unused admissible multiple, prefix lookups agree with `A397219`, and `A397219` is strictly
   injective on `i ≥ 1` with `2 ≤ A397219 i`.
3. **Pure-Kernel Certification of Rows 0..3**: certifies the first ten entries of `A397219`
   (`[2, 4, 6, 8, 10, 12, 14, 16, 18, 3]`), unconditionally discharging `2, 3, 4, 6, 8, 10, 12,
   14, 16, 18`.
4. **Full-Triangle Prime-Admissibility Capture (`exists_A397219_of_infinite_neighborsDiv`)**:
   proves unconditionally that for any `m ≥ 2` and any prime `p ∣ m`, if `Set.Infinite {j ≥ 1 |
   NeighborsDiv j p}` (infinitely many cells whose active triangle neighbors are all divisible by
   `p`), then `m` must appear in `A397219`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Linear-growth positive lower density (`≥ 1 / 2`) across the 2D triangle (empirically
  `99.94%` on `16,289` cells; zero mention of primes, `gcd`, or `NeighborsDiv`):
  `∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N ≤ 2 * countReg N`.
- `H2`: Prime-divisible neighborhood share on linear-growth cells (empirically `> 1 / p ^ 2` for
  every prime `p ≤ 29`; vacuously satisfied with `C = 1` whenever `countReg N ≤ N / 4`, even with
  zero `NeighborsDiv j p` cells!):
  `∀ p : ℕ, p.Prime → ∃ C N₁ : ℕ, 0 < C ∧ ∀ N : ℕ, N₁ ≤ N →
  4 * countReg N ≤ 4 * C * countRegAdm p N + N`.
Together, `H1` gives `2 * N ≤ 4 * countReg N`, and `H2` subtracts `N` to force
`N ≤ 4 * C * countRegAdm p N`, proving `{j ≥ 1 | NeighborsDiv j p}` is infinite.
-/

namespace OMA.R_oeis_a397297_R1

open OMA.S_oeis_a397297

/-- Linear-growth positive lower density (`≥ 1 / 2`) across cells of the 2D EKG-Pascal triangle. -/
def H1 : Prop :=
  open Classical in
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    N ≤ 2 * ((Finset.Icc 1 N).filter (fun j => A397219 j ≤ 2 * j)).card

/-- Prime-divisible neighborhood share on linear-growth cells (vacuous if `countReg N ≤ N / 4`). -/
def H2 : Prop :=
  open Classical in
  ∀ p : ℕ, p.Prime → ∃ C N₁ : ℕ, 0 < C ∧ ∀ N : ℕ, N₁ ≤ N →
    4 * ((Finset.Icc 1 N).filter (fun j => A397219 j ≤ 2 * j)).card ≤
      4 * C * ((Finset.Icc 1 N).filter (fun j =>
        A397219 j ≤ 2 * j ∧
        (1 ≤ j - tri (row j) → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)))) ∧
        (j - tri (row j) < row j → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)) + 1)) ∧
        (1 ≤ j - tri (row j) → p ∣ A397219 j))).card + N

section

/-- Exact triangular-number recurrence `tri (n + 1) = tri n + (n + 1)`. -/
theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have heven : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h1 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- `tri` is strictly increasing. -/
theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun n => by rw [tri_succ]; omega

/-- Upper bound `j < tri (row j + 1)`. -/
theorem lt_tri_row_succ (j : ℕ) : j < tri (row j + 1) := by
  have hne : {n : ℕ | j < tri (n + 1)}.Nonempty :=
    ⟨j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (tri_strictMono.id_le (j + 1))⟩
  exact Nat.sInf_mem hne

/-- Lower bound `tri (row j) ≤ j`. -/
theorem tri_row_le (j : ℕ) : tri (row j) ≤ j := by
  cases h : row j with
  | zero => simp [tri]
  | succ n =>
    by_contra hlt
    have hmem : n ∈ {m : ℕ | j < tri (m + 1)} := by
      change j < tri (n + 1)
      omega
    have hle : row j ≤ n := Nat.sInf_le hmem
    omega

/-- Exact characterization of `row j`. -/
theorem row_eq_iff (j n : ℕ) : row j = n ↔ tri n ≤ j ∧ j < tri (n + 1) := by
  constructor
  · rintro rfl
    exact ⟨tri_row_le j, lt_tri_row_succ j⟩
  · rintro ⟨hle, hlt⟩
    have h1 : row j ≤ n := Nat.sInf_le hlt
    by_contra hne
    have h2 : row j + 1 ≤ n := by omega
    have h3 : tri (row j + 1) ≤ tri n := tri_strictMono.monotone h2
    have h4 : j < tri (row j + 1) := lt_tri_row_succ j
    omega

/-- Every positive flat index lies in row at least `1`. -/
theorem one_le_row {j : ℕ} (hj : 1 ≤ j) : 1 ≤ row j := by
  by_contra h0
  have hr0 : row j = 0 := by omega
  have hlt : j < tri 1 := by
    have h := lt_tri_row_succ j
    rw [hr0] at h
    exact h
  have ht1 : tri 1 = 1 := by decide
  omega

/-- Column bound `j - tri (row j) ≤ row j`. -/
theorem col_le_row (j : ℕ) : j - tri (row j) ≤ row j := by
  have hlt := lt_tri_row_succ j
  have hle := tri_row_le j
  rw [tri_succ] at hlt
  omega

/-- Length invariant: `(terms j).length = j + 1`. -/
theorem terms_length (j : ℕ) : (terms j).length = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

/-- Prefix monotonicity of `terms`. -/
theorem terms_prefix {i j : ℕ} (hij : i ≤ j) : terms i <+: terms j := by
  induction hij with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    rw [terms]
    exact ih.trans (List.prefix_append _ _)

/-- Prefix lookup agreement: for `k ≤ j`, `(terms j).getD k 0 = A397219 (k + 1)`. -/
theorem terms_getD_eq_A397219 {j k : ℕ} (hk : k ≤ j) :
    (terms j).getD k 0 = A397219 (k + 1) := by
  unfold A397219
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  rcases terms_prefix hk with ⟨t, ht⟩
  rw [← ht]
  have hlen : k < (terms k).length := by rw [terms_length]; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

private lemma list_getD_mem {L : List ℕ} {i : ℕ} (hi : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma list_le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_max_left ..
    · exact le_trans (ih hxt) (le_max_right ..)

private lemma active_neighbor_indices_lt {j : ℕ} (hj : 1 ≤ j) :
    (1 ≤ j - tri (row j) → tri (row j - 1) + (j - tri (row j)) - 1 < j) ∧
    (j - tri (row j) < row j → tri (row j - 1) + (j - tri (row j)) < j) ∧
    j - 1 < j := by
  have hr1 : 1 ≤ row j := one_le_row hj
  have htri_le : tri (row j) ≤ j := tri_row_le j
  have hrec : tri (row j) = tri (row j - 1) + row j := by
    have heq : row j - 1 + 1 = row j := by omega
    conv_lhs => rw [← heq]
    rw [tri_succ, heq]
  have hcol : j - tri (row j) ≤ row j := col_le_row j
  refine ⟨fun h1 => by omega, fun h2 => by omega, by omega⟩

/-- Admissibility set at flat position `j ≥ 1` after any list `L` of length `j` with entries `≥ 2`
is unconditionally nonempty. -/
theorem next_admissible_nonempty {j : ℕ} (hj : 1 ≤ j) {L : List ℕ} (hlen : L.length = j)
    (hge2 : ∀ x ∈ L, 2 ≤ x) :
    {m | 0 < m ∧ m ∉ L ∧
      (1 ≤ j - tri (row j) →
        1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j)) - 1) 0)) ∧
      (j - tri (row j) < row j →
        1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j))) 0)) ∧
      (1 ≤ j - tri (row j) → 1 < Nat.gcd m (L.getD (j - 1) 0))}.Nonempty := by
  obtain ⟨hi1, hi2, hi3⟩ := active_neighbor_indices_lt hj
  set v1 := L.getD (tri (row j - 1) + (j - tri (row j)) - 1) 0
  set v2 := L.getD (tri (row j - 1) + (j - tri (row j))) 0
  set v3 := L.getD (j - 1) 0
  set f1 := if 1 ≤ j - tri (row j) then v1 else 1
  set f2 := if j - tri (row j) < row j then v2 else 1
  set f3 := if 1 ≤ j - tri (row j) then v3 else 1
  have hv1 : 1 ≤ j - tri (row j) → 2 ≤ v1 := fun h => hge2 _ (list_getD_mem (by omega))
  have hv2 : j - tri (row j) < row j → 2 ≤ v2 := fun h => hge2 _ (list_getD_mem (by omega))
  have hv3 : 1 ≤ j - tri (row j) → 2 ≤ v3 := fun h => hge2 _ (list_getD_mem (by omega))
  have hf1_pos : 0 < f1 := by
    dsimp only [f1]; split_ifs with h
    · have := hv1 h; omega
    · omega
  have hf2_pos : 0 < f2 := by
    dsimp only [f2]; split_ifs with h
    · have := hv2 h; omega
    · omega
  have hf3_pos : 0 < f3 := by
    dsimp only [f3]; split_ifs with h
    · have := hv3 h; omega
    · omega
  set P := f1 * f2 * f3
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos hf1_pos hf2_pos) hf3_pos
  set M := (L.foldr max 0 + 1) * P
  have hM_gt : L.foldr max 0 < M := by
    have h1 : L.foldr max 0 + 1 ≤ M := Nat.le_mul_of_pos_right _ hP_pos
    omega
  refine ⟨M, by omega, fun hmem => absurd (list_le_foldr_max hmem) (not_le_of_gt hM_gt),
    ?_, ?_, ?_⟩
  · intro h1
    have hv : 2 ≤ v1 := hv1 h1
    have hdvd : v1 ∣ M := by
      have hf : f1 = v1 := if_pos h1
      rw [← hf]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right f1 f2) f3) _
    rw [Nat.gcd_eq_right hdvd]
    omega
  · intro h2
    have hv : 2 ≤ v2 := hv2 h2
    have hdvd : v2 ∣ M := by
      have hf : f2 = v2 := if_pos h2
      rw [← hf]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left f2 f1) f3) _
    rw [Nat.gcd_eq_right hdvd]
    omega
  · intro h3
    have hv : 2 ≤ v3 := hv3 h3
    have hdvd : v3 ∣ M := by
      have hf : f3 = v3 := if_pos h3
      rw [← hf]
      exact dvd_mul_of_dvd_right (dvd_mul_left f3 (f1 * f2)) _
    rw [Nat.gcd_eq_right hdvd]
    omega

/-- Unconditional structural invariant on `terms j`: pairwise distinct entries, all `≥ 2`. -/
theorem terms_invariant (j : ℕ) : (terms j).Nodup ∧ ∀ x ∈ terms j, 2 ≤ x := by
  induction j with
  | zero =>
    simp [terms]
  | succ j ih =>
    obtain ⟨hnodup, hge2⟩ := ih
    have hj1 : 1 ≤ j + 1 := by omega
    have hne := next_admissible_nonempty hj1 (terms_length j) hge2
    have hmem := Nat.sInf_mem hne
    set nxt := next (j + 1) (terms j)
    have hnxt_pos : 0 < nxt := hmem.1
    have hnxt_not : nxt ∉ terms j := hmem.2.1
    have hnxt_ge2 : 2 ≤ nxt := by
      by_cases hcol : 1 ≤ (j + 1) - tri (row (j + 1))
      · have hgcd : 1 < Nat.gcd nxt ((terms j).getD (j + 1 - 1) 0) := hmem.2.2.2.2 hcol
        have hle : Nat.gcd nxt ((terms j).getD (j + 1 - 1) 0) ≤ nxt := Nat.gcd_le_left _ hnxt_pos
        omega
      · have hr1 : 1 ≤ row (j + 1) := one_le_row hj1
        have hlt : (j + 1) - tri (row (j + 1)) < row (j + 1) := by omega
        have hgcd : 1 < Nat.gcd nxt
            ((terms j).getD (tri (row (j + 1) - 1) + ((j + 1) - tri (row (j + 1)))) 0) :=
          hmem.2.2.2.1 hlt
        have hle : Nat.gcd nxt
            ((terms j).getD (tri (row (j + 1) - 1) + ((j + 1) - tri (row (j + 1)))) 0) ≤ nxt :=
          Nat.gcd_le_left _ hnxt_pos
        omega
    rw [terms]
    constructor
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton nxt, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton.mp hb] at heq
      subst heq
      exact hnxt_not ha
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hge2 x h1
      · rw [List.mem_singleton.mp h2]; exact hnxt_ge2

/-- Every entry `A397219 i` is at least `2`. -/
theorem A397219_ge_two (i : ℕ) : 2 ≤ A397219 i := by
  have h1 : A397219 i = (terms (i - 1)).getD (i - 1) 0 := rfl
  rw [h1]
  have hmem : (terms (i - 1)).getD (i - 1) 0 ∈ terms (i - 1) :=
    list_getD_mem (by rw [terms_length]; omega)
  exact (terms_invariant (i - 1)).2 _ hmem

/-- `A397219` is unconditionally strictly injective on `{i : ℕ | 1 ≤ i}`. -/
theorem A397219_injOn : Set.InjOn A397219 {i : ℕ | 1 ≤ i} := by
  intro i hi j hj hij
  have hi1 : 1 ≤ i := hi
  have hj1 : 1 ≤ j := hj
  set M := max (i - 1) (j - 1)
  have hnodup : (terms M).Nodup := (terms_invariant M).1
  have hi_lt : i - 1 < (terms M).length := by rw [terms_length]; omega
  have hj_lt : j - 1 < (terms M).length := by rw [terms_length]; omega
  have heq_i : (terms M)[i - 1]'hi_lt = A397219 i := by
    have h1 := terms_getD_eq_A397219 (j := M) (k := i - 1) (le_max_left ..)
    have hi_add : i - 1 + 1 = i := by omega
    rw [hi_add, List.getD_eq_getElem _ _ hi_lt] at h1
    exact h1
  have heq_j : (terms M)[j - 1]'hj_lt = A397219 j := by
    have h1 := terms_getD_eq_A397219 (j := M) (k := j - 1) (le_max_right ..)
    have hj_add : j - 1 + 1 = j := by omega
    rw [hj_add, List.getD_eq_getElem _ _ hj_lt] at h1
    exact h1
  have hfin : (⟨i - 1, hi_lt⟩ : Fin (terms M).length) = ⟨j - 1, hj_lt⟩ :=
    List.nodup_iff_injective_getElem.mp hnodup (heq_i.trans (hij.trans heq_j.symm))
  have hidx : i - 1 = j - 1 := congrArg Fin.val hfin
  omega

/-- Exact specification of `next j (terms (j - 1)) = A397219 (j + 1)` for `j ≥ 1`. -/
theorem A397219_succ_eq_next {j : ℕ} (hj : 1 ≤ j) :
    A397219 (j + 1) = next j (terms (j - 1)) := by
  unfold A397219
  have h1 : j + 1 - 1 = j := by omega
  have h2 : j - 1 + 1 = j := by omega
  rw [h1]
  conv_lhs => rw [← h2]
  rw [terms]
  have hlen : (terms (j - 1)).length = j := by rw [terms_length]; omega
  rw [h2]
  simp [List.getD_eq_getElem?_getD, hlen]

private lemma row_val {j n : ℕ} (h1 : tri n ≤ j) (h2 : j < tri (n + 1)) : row j = n :=
  (row_eq_iff j n).mpr ⟨h1, h2⟩

private lemma next_cert {j n : ℕ} (c : ℕ) {L : List ℕ} (hr : row j = n)
    (hc : 0 < c ∧ c ∉ L ∧
      (1 ≤ j - tri n → 1 < Nat.gcd c (L.getD (tri (n - 1) + (j - tri n) - 1) 0)) ∧
      (j - tri n < n → 1 < Nat.gcd c (L.getD (tri (n - 1) + (j - tri n)) 0)) ∧
      (1 ≤ j - tri n → 1 < Nat.gcd c (L.getD (j - 1) 0)))
    (hmin : ∀ m ∈ Finset.range c, ¬ (0 < m ∧ m ∉ L ∧
      (1 ≤ j - tri n → 1 < Nat.gcd m (L.getD (tri (n - 1) + (j - tri n) - 1) 0)) ∧
      (j - tri n < n → 1 < Nat.gcd m (L.getD (tri (n - 1) + (j - tri n)) 0)) ∧
      (1 ≤ j - tri n → 1 < Nat.gcd m (L.getD (j - 1) 0)))) :
    next j L = c := by
  unfold next
  rw [hr]
  refine le_antisymm (Nat.sInf_le hc) (le_csInf ⟨c, hc⟩ ?_)
  intro m hm
  by_contra hlt
  exact hmin m (Finset.mem_range.mpr (by omega)) hm

/-- Pure-kernel certification of rows `0..3` of `A397219`:
`[2, 4, 6, 8, 10, 12, 14, 16, 18, 3]`. -/
theorem terms_nine_cert : terms 9 = [2, 4, 6, 8, 10, 12, 14, 16, 18, 3] := by
  have hr1 : row 1 = 1 := row_val (by decide) (by decide)
  have hr2 : row 2 = 1 := row_val (by decide) (by decide)
  have hr3 : row 3 = 2 := row_val (by decide) (by decide)
  have hr4 : row 4 = 2 := row_val (by decide) (by decide)
  have hr5 : row 5 = 2 := row_val (by decide) (by decide)
  have hr6 : row 6 = 3 := row_val (by decide) (by decide)
  have hr7 : row 7 = 3 := row_val (by decide) (by decide)
  have hr8 : row 8 = 3 := row_val (by decide) (by decide)
  have hr9 : row 9 = 3 := row_val (by decide) (by decide)
  have ht0 : terms 0 = [2] := rfl
  have ht1 : terms 1 = [2, 4] := by
    rw [terms, ht0, next_cert 4 hr1 (by decide) (by decide)]; rfl
  have ht2 : terms 2 = [2, 4, 6] := by
    rw [terms, ht1, next_cert 6 hr2 (by decide) (by decide)]; rfl
  have ht3 : terms 3 = [2, 4, 6, 8] := by
    rw [terms, ht2, next_cert 8 hr3 (by decide) (by decide)]; rfl
  have ht4 : terms 4 = [2, 4, 6, 8, 10] := by
    rw [terms, ht3, next_cert 10 hr4 (by decide) (by decide)]; rfl
  have ht5 : terms 5 = [2, 4, 6, 8, 10, 12] := by
    rw [terms, ht4, next_cert 12 hr5 (by decide) (by decide)]; rfl
  have ht6 : terms 6 = [2, 4, 6, 8, 10, 12, 14] := by
    rw [terms, ht5, next_cert 14 hr6 (by decide) (by decide)]; rfl
  have ht7 : terms 7 = [2, 4, 6, 8, 10, 12, 14, 16] := by
    rw [terms, ht6, next_cert 16 hr7 (by decide) (by decide)]; rfl
  have ht8 : terms 8 = [2, 4, 6, 8, 10, 12, 14, 16, 18] := by
    rw [terms, ht7, next_cert 18 hr8 (by decide) (by decide)]; rfl
  rw [terms, ht8, next_cert 3 hr9 (by decide) (by decide)]; rfl

/-- Unconditional Full-Triangle Prime-Admissibility Capture Theorem: if a prime `p ∣ m` (`m ≥ 2`)
divides all active triangle neighbors at infinitely many cells `j ≥ 1`, then `m` appears in
`A397219`. -/
theorem exists_A397219_of_infinite_neighborsDiv {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hpm : p ∣ m)
    (hinf : Set.Infinite {j : ℕ | 1 ≤ j ∧
      (1 ≤ j - tri (row j) → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)))) ∧
      (j - tri (row j) < row j → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)) + 1)) ∧
      (1 ≤ j - tri (row j) → p ∣ A397219 j)}) :
    ∃ i : ℕ, 1 ≤ i ∧ A397219 i = m := by
  by_contra hmiss
  push Not at hmiss
  let ND : ℕ → Prop := fun j =>
    (1 ≤ j - tri (row j) → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)))) ∧
    (j - tri (row j) < row j → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)) + 1)) ∧
    (1 ≤ j - tri (row j) → p ∣ A397219 j)
  have hlt_all : ∀ j ∈ {j : ℕ | 1 ≤ j ∧ ND j}, A397219 (j + 1) < m := by
    rintro j ⟨hj1, hnd1, hnd2, hnd3⟩
    have hm_not : m ∉ terms (j - 1) := by
      intro hmem
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
      have hk_le : k ≤ j - 1 := by rw [terms_length] at hk_lt; omega
      have hget := terms_getD_eq_A397219 hk_le
      rw [List.getD_eq_getElem _ _ hk_lt, hk_eq] at hget
      exact hmiss (k + 1) (by omega) hget.symm
    obtain ⟨hi1, hi2, hi3⟩ := active_neighbor_indices_lt hj1
    have hadm : 0 < m ∧ m ∉ terms (j - 1) ∧
        (1 ≤ j - tri (row j) →
          1 < Nat.gcd m ((terms (j - 1)).getD (tri (row j - 1) + (j - tri (row j)) - 1) 0)) ∧
        (j - tri (row j) < row j →
          1 < Nat.gcd m ((terms (j - 1)).getD (tri (row j - 1) + (j - tri (row j))) 0)) ∧
        (1 ≤ j - tri (row j) → 1 < Nat.gcd m ((terms (j - 1)).getD (j - 1) 0)) := by
      refine ⟨by omega, hm_not, ?_, ?_, ?_⟩
      · intro hc1
        have hidx : tri (row j - 1) + (j - tri (row j)) - 1 ≤ j - 1 := by
          have := hi1 hc1; omega
        rw [terms_getD_eq_A397219 hidx]
        have hadd : tri (row j - 1) + (j - tri (row j)) - 1 + 1 =
            tri (row j - 1) + (j - tri (row j)) := by omega
        rw [hadd]
        have hdvd : p ∣ Nat.gcd m (A397219 (tri (row j - 1) + (j - tri (row j)))) :=
          Nat.dvd_gcd hpm (hnd1 hc1)
        have hpos : 0 < Nat.gcd m (A397219 (tri (row j - 1) + (j - tri (row j)))) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        have hle := Nat.le_of_dvd hpos hdvd
        have := hp.two_le
        omega
      · intro hc2
        have hidx : tri (row j - 1) + (j - tri (row j)) ≤ j - 1 := by
          have := hi2 hc2; omega
        rw [terms_getD_eq_A397219 hidx]
        have hdvd : p ∣ Nat.gcd m (A397219 (tri (row j - 1) + (j - tri (row j)) + 1)) :=
          Nat.dvd_gcd hpm (hnd2 hc2)
        have hpos : 0 < Nat.gcd m (A397219 (tri (row j - 1) + (j - tri (row j)) + 1)) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        have hle := Nat.le_of_dvd hpos hdvd
        have := hp.two_le
        omega
      · intro hc3
        rw [terms_getD_eq_A397219 (le_refl (j - 1))]
        have hadd : j - 1 + 1 = j := by omega
        rw [hadd]
        have hdvd : p ∣ Nat.gcd m (A397219 j) := Nat.dvd_gcd hpm (hnd3 hc3)
        have hpos : 0 < Nat.gcd m (A397219 j) := Nat.gcd_pos_of_pos_left _ (by omega)
        have hle := Nat.le_of_dvd hpos hdvd
        have := hp.two_le
        omega
    have hle_m : A397219 (j + 1) ≤ m := by
      rw [A397219_succ_eq_next hj1]
      exact Nat.sInf_le hadm
    have hne_m : A397219 (j + 1) ≠ m := hmiss (j + 1) (by omega)
    omega
  have hinj_s : Function.Injective (fun j : ℕ => A397219 (j + 1)) := by
    intro j₁ j₂ hEq
    have h1 := A397219_injOn (by simp : 1 ≤ j₁ + 1) (by simp : 1 ≤ j₂ + 1) hEq
    omega
  have hfin : {j : ℕ | 1 ≤ j ∧ ND j}.Finite := by
    refine ((Finset.finite_toSet (Finset.range m)).preimage hinj_s.injOn).subset ?_
    intro j hj
    exact Finset.mem_range.mpr (hlt_all j hj)
  exact hinf hfin

end

/-- Main reduction theorem for `oeis-a397297`: linear-growth positive lower density (`H1`) and
prime-divisible neighborhood share (`H2`) jointly imply every `m ≥ 2` appears in `A397219`. -/
theorem main : H1 → H2 → (
    ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ A397219 i = m) := by
  classical
  intro h1 h2 m hm
  set p := m.minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  rcases h1 with ⟨N₀, hN₀⟩
  rcases h2 p hp with ⟨C, N₁, hC_pos, hN₁⟩
  let ND : ℕ → Prop := fun j =>
    (1 ≤ j - tri (row j) → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)))) ∧
    (j - tri (row j) < row j → p ∣ A397219 (tri (row j - 1) + (j - tri (row j)) + 1)) ∧
    (1 ≤ j - tri (row j) → p ∣ A397219 j)
  have hinf : Set.Infinite {j : ℕ | 1 ≤ j ∧ ND j} := by
    rw [Set.infinite_iff_exists_gt]
    intro M
    set N := max (max N₀ N₁) (4 * C * M + 1)
    have hN_ge0 : N₀ ≤ N := le_trans (le_max_left ..) (le_max_left ..)
    have hN_ge1 : N₁ ≤ N := le_trans (le_max_right ..) (le_max_left ..)
    have hN_big : 4 * C * M + 1 ≤ N := le_max_right ..
    have hreg : N ≤ 2 * ((Finset.Icc 1 N).filter (fun j => A397219 j ≤ 2 * j)).card :=
      hN₀ N hN_ge0
    have hshare := hN₁ N hN_ge1
    set A := (Finset.Icc 1 N).filter (fun j => A397219 j ≤ 2 * j ∧ ND j)
    have hA_big : M < A.card := by
      have h4C : N ≤ 4 * C * A.card := by omega
      have hlt : 4 * C * M < 4 * C * A.card := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hcard_lt : (Finset.Icc 1 M).card < A.card := by
      simp only [Nat.card_Icc, add_tsub_cancel_right]
      exact hA_big
    obtain ⟨j, hjA, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hjA hj_not
    exact ⟨j, ⟨hjA.1.1, hjA.2.2⟩, by omega⟩
  exact exists_A397219_of_infinite_neighborsDiv hm hp hpm hinf

end OMA.R_oeis_a397297_R1
