import Mathlib

-- Standalone mirror of Batch-13 reduction `oeis-a398149.R1` (self-contained).

/-!
# OEIS A398149: distinct row and column sums on a square spiral

Source: https://oeis.org/A398149
Credit: Sudharsan Rajendiran

A398149 places numbers on a square spiral: a(1) = 1, and for n > 1, a(n) is the smallest
positive number such that, after placing it, the sums of the numbers in each row and each column
are all distinct. The entry conjectures that all positive numbers eventually appear.

Conventions: as in the worked examples of the entry, only rows and columns that contain at least
one placed number are counted, and the row sums and column sums together must be pairwise
distinct (after a(2) = 2 the sums are 3 for the row and 1, 2 for the columns). A suitable value
always exists, since a large enough number makes the two sums it changes new and different. This
greedy rule reproduces the OEIS data. tab n is the list a(1), ..., a(n) for n ≥ 1, and term k
(counting from 0) sits at cell pos k of the spiral (east, south, west, north, run lengths
1, 1, 2, 2, 3, 3, ...; the orientation does not affect the condition).
-/

namespace OMA.S_oeis_a398149

/-- The direction of the `r`-th run of the spiral: east, south, west, north, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, -1) else if r % 4 = 2 then (-1, 0) else (0, 1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the `k`-th term of the spiral (counting from `0`). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- The sum of the placed numbers of `L` in row `y`. -/
def rowSum (L : List ℕ) (y : ℤ) : ℕ :=
  (((List.range L.length).filter fun k => (pos k).2 = y).map fun k => L.getD k 0).sum

/-- The sum of the placed numbers of `L` in column `x`. -/
def colSum (L : List ℕ) (x : ℤ) : ℕ :=
  (((List.range L.length).filter fun k => (pos k).1 = x).map fun k => L.getD k 0).sum

/-- All sums of occupied rows and occupied columns are pairwise distinct. -/
def SumsDistinct (L : List ℕ) : Prop :=
  ((((List.range L.length).map fun k => (pos k).2).dedup.map (rowSum L)) ++
    (((List.range L.length).map fun k => (pos k).1).dedup.map (colSum L))).Nodup

/-- The next term after the list `L` of placed terms. -/
noncomputable def next (L : List ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ SumsDistinct (L ++ [m])}

/-- `tab n` is the list a(1), ..., a(n) (tab 0 is unused). -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => tab (n + 1) ++ [next (tab (n + 1))]

end OMA.S_oeis_a398149

/-!
# First Reduction of `oeis-a398149` (OEIS A398149: Distinct Row & Column Sums on a 2D Square Spiral)

OEIS A398149 places positive integers along the 2D square spiral `pos 0 = (0, 0)`,
`pos 1 = (1, 0)`, `pos 2 = (1, -1)`, ..., starting with `a 1 = 1` and choosing each subsequent
term as the smallest positive integer such that all occupied row sums and occupied column sums
are pairwise distinct. The conjecture states that every positive integer eventually appears.

## Unconditional Structural Core Proved Here

1. **Exact 2D Spiral Geometry & Cardinal Adjacency**: proves exact run-length prefix sums of
   `moves R`, stabilization of `pos k`, exact closed-form shell coordinates on every 4-edge
   spiral layer `s` (`pos (4*s^2 + 2*s) = (-s, s)`, etc.), **full injectivity**
   `Function.Injective pos`, and **cardinal step adjacency**
   `(pos (k + 1)).1 = (pos k).1 ∨ (pos (k + 1)).2 = (pos k).2`.
2. **Exact Row/Column Update & Unconditional `r0 ≠ c0` Invariant**: proves exact `rowSum`/`colSum`
   append formulas, proves unconditionally from cardinal adjacency + `SumsDistinct` that the
   current cell's pre-existing row sum and column sum are always distinct (`r0 ≠ c0`) at every
   step `k ≥ 1`, and proves the exact equivalence
   `SumsDistinct (L ++ [m]) ↔ (r0 + m ∉ otherSums L ∧ c0 + m ∉ otherSums L)`.
3. **Unconditional Well-Definedness & Sublinear Pigeonhole Bound**: proves that the greedy
   candidate set is nonempty at every step, `∀ n ≥ 2, SumsDistinct (tab n)`,
   `∀ n, ∀ x ∈ tab n, 0 < x`, and `1 ≤ next (tab k) ≤ 2 * (otherSums (tab k)).card + 1`.
4. **Pure-Kernel Certifications**: certifies `tab 1 = [1]`, `tab 2 = [1, 2]`, `tab 3 = [1, 2, 2]`,
   `tab 4 = [1, 2, 2, 4]`, and `tab 5 = [1, 2, 2, 4, 1]` (discharging `m ∈ {1, 2, 4}`).

## Reduction Hypotheses (Pairwise Independent)

- `H1` (Infinite Prefix-Collision Steps): for every `m ≥ 2`, infinitely many steps `k ≥ 1` have
  every smaller shift `j ∈ {1, ..., m - 1}` colliding with an existing other row or column sum
  of `tab k`.
- `H2` (Non-Overshoot / Free-Escape Alignment): for every `m ≥ 2` and every infinite set `K` of
  prefix-collision steps, at least one `k ∈ K` has both `rowSum + m` and `colSum + m` avoiding
  all other active row and column sums of `tab k`.
-/

namespace OMA.R_oeis_a398149_R1

open OMA.S_oeis_a398149

/-- Infinite prefix-collision steps: for every `m ≥ 2`, there are infinitely many steps `k ≥ 1`
at which every `j ∈ Finset.Ico 1 m` produces a collision between either `rowSum (tab k) py + j`
or `colSum (tab k) px + j` and some other occupied row or column sum of `tab k`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    Set.Infinite {k : ℕ | 1 ≤ k ∧
      ∀ j ∈ Finset.Ico 1 m,
        ∃ i < (tab k).length,
          ((pos i).2 ≠ (pos k).2 ∧
            rowSum (tab k) (pos k).2 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            rowSum (tab k) (pos k).2 + j = colSum (tab k) (pos i).1) ∨
          ((pos i).2 ≠ (pos k).2 ∧
            colSum (tab k) (pos k).1 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            colSum (tab k) (pos k).1 + j = colSum (tab k) (pos i).1)}

/-- Non-overshoot free-escape alignment: for every `m ≥ 2` and every infinite set `K` of steps
`k ≥ 1` where every `j ∈ Finset.Ico 1 m` collides with some other occupied row or column sum,
there exists `k ∈ K` where neither `rowSum (tab k) py + m` nor `colSum (tab k) px + m` collides
with any other occupied row or column sum of `tab k`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ K : Set ℕ, K.Infinite →
    (∀ k ∈ K, 1 ≤ k ∧
      ∀ j ∈ Finset.Ico 1 m,
        ∃ i < (tab k).length,
          ((pos i).2 ≠ (pos k).2 ∧
            rowSum (tab k) (pos k).2 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            rowSum (tab k) (pos k).2 + j = colSum (tab k) (pos i).1) ∨
          ((pos i).2 ≠ (pos k).2 ∧
            colSum (tab k) (pos k).1 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            colSum (tab k) (pos k).1 + j = colSum (tab k) (pos i).1)) →
    ∃ k ∈ K,
      ∀ i < (tab k).length,
        ((pos i).2 ≠ (pos k).2 →
          rowSum (tab k) (pos k).2 + m ≠ rowSum (tab k) (pos i).2 ∧
          colSum (tab k) (pos k).1 + m ≠ rowSum (tab k) (pos i).2) ∧
        ((pos i).1 ≠ (pos k).1 →
          rowSum (tab k) (pos k).2 + m ≠ colSum (tab k) (pos i).1 ∧
          colSum (tab k) (pos k).1 + m ≠ colSum (tab k) (pos i).1)

section

/-! ### Part 1: Exact 2D Spiral Geometry, Cardinal Adjacency & Injectivity of `pos` -/

private lemma moves_succ (R : ℕ) :
    moves (R + 1) = moves R ++ List.replicate (R / 2 + 1) (dir R) := by
  unfold moves
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma moves_length_ge (R : ℕ) : R ≤ (moves R).length := by
  induction R with
  | zero => simp [moves]
  | succ r ih =>
    rw [moves_succ, List.length_append, List.length_replicate]
    omega

private lemma moves_append_prefix {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    ∃ rest, moves R₂ = moves R₁ ++ rest := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step m _ ih =>
    obtain ⟨rest, hr⟩ := ih
    exact ⟨rest ++ List.replicate (m / 2 + 1) (dir m), by
      rw [moves_succ, hr, List.append_assoc]⟩

private lemma moves_take_eq {R₁ R₂ k : ℕ} (hR : R₁ ≤ R₂) (hk : k ≤ (moves R₁).length) :
    (moves R₁).take k = (moves R₂).take k := by
  obtain ⟨rest, hrest⟩ := moves_append_prefix hR
  rw [hrest, List.take_append_of_le_length hk]

private lemma dir_cardinal (r : ℕ) :
    dir r = (1, 0) ∨ dir r = (0, -1) ∨ dir r = (-1, 0) ∨ dir r = (0, 1) := by
  unfold dir
  have hm : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [h]

private lemma mem_moves_cardinal {v : ℤ × ℤ} {R : ℕ} (hv : v ∈ moves R) :
    v = (1, 0) ∨ v = (0, -1) ∨ v = (-1, 0) ∨ v = (0, 1) := by
  unfold moves at hv
  rw [List.mem_flatMap] at hv
  obtain ⟨r, _, hrep⟩ := hv
  rw [List.mem_replicate] at hrep
  rw [hrep.2]
  exact dir_cardinal r

/-- Exact step relation `pos (k + 1) = pos k + v` for a cardinal unit vector `v`. -/
theorem pos_succ_step (k : ℕ) :
    ∃ v : ℤ × ℤ, (v = (1, 0) ∨ v = (0, -1) ∨ v = (-1, 0) ∨ v = (0, 1)) ∧
      pos (k + 1) = pos k + v := by
  unfold pos
  have hlen1 : k < (moves (2 * (k + 1) + 2)).length := by
    have := moves_length_ge (2 * (k + 1) + 2)
    omega
  have htake_k : (moves (2 * k + 2)).take k = (moves (2 * (k + 1) + 2)).take k :=
    moves_take_eq (by omega) (le_trans (by omega) (moves_length_ge (2 * k + 2)))
  rw [htake_k, List.take_succ_eq_append_getElem hlen1, List.sum_append, List.sum_singleton]
  refine ⟨(moves (2 * (k + 1) + 2))[k], mem_moves_cardinal (List.getElem_mem hlen1), rfl⟩

/-- Unconditional cardinal adjacency: consecutive spiral cells share either their x-coordinate
or their y-coordinate (with L1 distance 1). -/
theorem pos_step_adjacent (k : ℕ) :
    (pos (k + 1)).1 = (pos k).1 ∨ (pos (k + 1)).2 = (pos k).2 := by
  obtain ⟨v, hv, hstep⟩ := pos_succ_step k
  rw [hstep]
  rcases hv with rfl | rfl | rfl | rfl
  · right; simp
  · left; simp
  · right; simp
  · left; simp

private lemma moves_length_exact (R : ℕ) :
    (moves R).length = ∑ r ∈ Finset.range R, (r / 2 + 1) := by
  induction R with
  | zero => simp [moves]
  | succ r ih =>
    rw [moves_succ, List.length_append, List.length_replicate, ih, Finset.sum_range_succ]

private lemma sum_run_lengths_4s (s : ℕ) :
    ∑ r ∈ Finset.range (4 * s), (r / 2 + 1) = 4 * s ^ 2 + 2 * s := by
  induction s with
  | zero => simp
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h0 : (4 * m) / 2 = 2 * m := by omega
    have h1 : (4 * m + 1) / 2 = 2 * m := by omega
    have h2 : (4 * m + 2) / 2 = 2 * m + 1 := by omega
    have h3 : (4 * m + 3) / 2 = 2 * m + 1 := by omega
    rw [h0, h1, h2, h3]
    ring

private lemma replicate_sum_prod (n : ℕ) (v : ℤ × ℤ) :
    (List.replicate n v).sum = ((n : ℤ) * v.1, (n : ℤ) * v.2) := by
  induction n with
  | zero => simp; rfl
  | succ m ih =>
    rw [List.replicate_succ, List.sum_cons, ih]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

private lemma moves_sum_4s (s : ℕ) :
    (moves (4 * s)).sum = (-(s : ℤ), (s : ℤ)) := by
  induction s with
  | zero => simp [moves]; rfl
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4, moves_succ, moves_succ, moves_succ, moves_succ]
    simp only [List.sum_append, ih, replicate_sum_prod]
    have d0 : dir (4 * m) = (1, 0) := by unfold dir; simp [Nat.mul_mod_right]
    have d1 : dir (4 * m + 1) = (0, -1) := by unfold dir; simp [show (4 * m + 1) % 4 = 1 by omega]
    have d2 : dir (4 * m + 2) = (-1, 0) := by unfold dir; simp [show (4 * m + 2) % 4 = 2 by omega]
    have d3 : dir (4 * m + 3) = (0, 1) := by unfold dir; simp [show (4 * m + 3) % 4 = 3 by omega]
    rw [d0, d1, d2, d3]
    have h0 : (4 * m) / 2 + 1 = 2 * m + 1 := by omega
    have h1 : (4 * m + 1) / 2 + 1 = 2 * m + 1 := by omega
    have h2 : (4 * m + 2) / 2 + 1 = 2 * m + 2 := by omega
    have h3 : (4 * m + 3) / 2 + 1 = 2 * m + 2 := by omega
    rw [h0, h1, h2, h3]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

private lemma pos_of_moves_eq {k R : ℕ} (hk : k ≤ (moves R).length) :
    pos k = ((moves R).take k).sum := by
  unfold pos
  by_cases hR : R ≤ 2 * k + 2
  · rw [← moves_take_eq hR hk]
  · rw [moves_take_eq (R₁ := 2 * k + 2) (R₂ := R) (by omega)
      (le_trans (by omega) (moves_length_ge (2 * k + 2)))]

/-- Closed-form coordinates on the 4 edges of spiral shell `s`:
- Edge 0 (`t ≤ 2s`): `pos (4s² + 2s + t) = (-s + t, s)`
- Edge 1 (`t ≤ 2s`): `pos (4s² + 4s + 1 + t) = (s + 1, s - t)`
- Edge 2 (`t ≤ 2s + 1`): `pos (4s² + 6s + 2 + t) = (s + 1 - t, -s - 1)`
- Edge 3 (`t ≤ 2s + 1`): `pos (4s² + 8s + 4 + t) = (-s - 1, -s - 1 + t)`. -/
theorem pos_shell_coords (s : ℕ) :
    (∀ t ≤ 2 * s, pos (4 * s ^ 2 + 2 * s + t) = (-(s : ℤ) + t, (s : ℤ))) ∧
    (∀ t ≤ 2 * s, pos (4 * s ^ 2 + 4 * s + 1 + t) = ((s : ℤ) + 1, (s : ℤ) - t)) ∧
    (∀ t ≤ 2 * s + 1, pos (4 * s ^ 2 + 6 * s + 2 + t) = ((s : ℤ) + 1 - t, -(s : ℤ) - 1)) ∧
    (∀ t ≤ 2 * s + 1, pos (4 * s ^ 2 + 8 * s + 4 + t) = (-(s : ℤ) - 1, -(s : ℤ) - 1 + t)) := by
  have hL0 : (moves (4 * s)).length = 4 * s ^ 2 + 2 * s := by
    rw [moves_length_exact, sum_run_lengths_4s]
  have d0 : dir (4 * s) = (1, 0) := by unfold dir; simp [Nat.mul_mod_right]
  have d1 : dir (4 * s + 1) = (0, -1) := by unfold dir; simp [show (4 * s + 1) % 4 = 1 by omega]
  have d2 : dir (4 * s + 2) = (-1, 0) := by unfold dir; simp [show (4 * s + 2) % 4 = 2 by omega]
  have d3 : dir (4 * s + 3) = (0, 1) := by unfold dir; simp [show (4 * s + 3) % 4 = 3 by omega]
  have r0 : (4 * s) / 2 + 1 = 2 * s + 1 := by omega
  have r1 : (4 * s + 1) / 2 + 1 = 2 * s + 1 := by omega
  have r2 : (4 * s + 2) / 2 + 1 = 2 * s + 2 := by omega
  have r3 : (4 * s + 3) / 2 + 1 = 2 * s + 2 := by omega
  have hS0 : (moves (4 * s)).sum = (-(s : ℤ), (s : ℤ)) := moves_sum_4s s
  have hL1 : (moves (4 * s + 1)).length = 4 * s ^ 2 + 4 * s + 1 := by
    rw [moves_succ, List.length_append, List.length_replicate, hL0, r0]; ring
  have hS1 : (moves (4 * s + 1)).sum = ((s : ℤ) + 1, (s : ℤ)) := by
    rw [moves_succ, List.sum_append, hS0, replicate_sum_prod, d0, r0]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have hL2 : (moves (4 * s + 2)).length = 4 * s ^ 2 + 6 * s + 2 := by
    rw [moves_succ, List.length_append, List.length_replicate, hL1, r1]; ring
  have hS2 : (moves (4 * s + 2)).sum = ((s : ℤ) + 1, -(s : ℤ) - 1) := by
    rw [moves_succ, List.sum_append, hS1, replicate_sum_prod, d1, r1]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have hL3 : (moves (4 * s + 3)).length = 4 * s ^ 2 + 8 * s + 4 := by
    rw [moves_succ, List.length_append, List.length_replicate, hL2, r2]; ring
  have hS3 : (moves (4 * s + 3)).sum = (-(s : ℤ) - 1, -(s : ℤ) - 1) := by
    rw [moves_succ, List.sum_append, hS2, replicate_sum_prod, d2, r2]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have hL4 : (moves (4 * s + 4)).length = 4 * s ^ 2 + 10 * s + 6 := by
    rw [moves_succ, List.length_append, List.length_replicate, hL3, r3]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [pos_of_moves_eq (R := 4 * s + 1) (by omega), moves_succ,
      List.take_append, List.take_of_length_le (by omega), hL0,
      show 4 * s ^ 2 + 2 * s + t - (4 * s ^ 2 + 2 * s) = t by omega,
      List.take_replicate, Nat.min_eq_left (by omega), List.sum_append, hS0,
      replicate_sum_prod, d0]
    ext <;> simp
  · intro t ht
    rw [pos_of_moves_eq (R := 4 * s + 2) (by omega), moves_succ,
      List.take_append, List.take_of_length_le (by omega), hL1,
      show 4 * s ^ 2 + 4 * s + 1 + t - (4 * s ^ 2 + 4 * s + 1) = t by omega,
      List.take_replicate, Nat.min_eq_left (by omega), List.sum_append, hS1,
      replicate_sum_prod, d1]
    ext
    · simp
    · simp; ring
  · intro t ht
    rw [pos_of_moves_eq (R := 4 * s + 3) (by omega), moves_succ,
      List.take_append, List.take_of_length_le (by omega), hL2,
      show 4 * s ^ 2 + 6 * s + 2 + t - (4 * s ^ 2 + 6 * s + 2) = t by omega,
      List.take_replicate, Nat.min_eq_left (by omega), List.sum_append, hS2,
      replicate_sum_prod, d2]
    ext
    · simp; ring
    · simp
  · intro t ht
    rw [pos_of_moves_eq (R := 4 * s + 4) (by omega), moves_succ,
      List.take_append, List.take_of_length_le (by omega), hL3,
      show 4 * s ^ 2 + 8 * s + 4 + t - (4 * s ^ 2 + 8 * s + 4) = t by omega,
      List.take_replicate, Nat.min_eq_left (by omega), List.sum_append, hS3,
      replicate_sum_prod, d3]
    ext <;> simp

/-- Inverse decoding of any lattice point `(x, y)` back to its exact spiral index, proving
`Function.Injective pos` (every spiral cell is visited at most once). -/
private def decodeSpiral (p : ℤ × ℤ) : ℕ :=
  let x := p.1
  let y := p.2
  if -y ≤ x ∧ x ≤ y then
    let s := y.toNat
    4 * s ^ 2 + 2 * s + (x + s).toNat
  else if 1 - x ≤ y ∧ y < x then
    let s := (x - 1).toNat
    4 * s ^ 2 + 4 * s + 1 + (s - y).toNat
  else if y < 0 ∧ y < x ∧ x ≤ -y then
    let s := (-y - 1).toNat
    4 * s ^ 2 + 6 * s + 2 + (s + 1 - x).toNat
  else
    let s := (-x - 1).toNat
    4 * s ^ 2 + 8 * s + 4 + (y + s + 1).toNat

private lemma exists_shell_decomp (k : ℕ) :
    ∃ s : ℕ, 4 * s ^ 2 + 2 * s ≤ k ∧ k < 4 * (s + 1) ^ 2 + 2 * (s + 1) := by
  induction k with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨s, hlo, hhi⟩ := ih
    by_cases hlt : m + 1 < 4 * (s + 1) ^ 2 + 2 * (s + 1)
    · exact ⟨s, by omega, hlt⟩
    · refine ⟨s + 1, by omega, ?_⟩
      have heq : m + 1 = 4 * (s + 1) ^ 2 + 2 * (s + 1) := by omega
      rw [heq]
      nlinarith

private lemma decodeSpiral_pos (k : ℕ) : decodeSpiral (pos k) = k := by
  obtain ⟨s, hlo, hhi⟩ := exists_shell_decomp k
  obtain ⟨e0, e1, e2, e3⟩ := pos_shell_coords s
  have hnext : 4 * (s + 1) ^ 2 + 2 * (s + 1) = 4 * s ^ 2 + 10 * s + 6 := by ring
  rw [hnext] at hhi
  by_cases c0 : k ≤ 4 * s ^ 2 + 4 * s
  · set t := k - (4 * s ^ 2 + 2 * s)
    have hk : k = 4 * s ^ 2 + 2 * s + t := by omega
    rw [hk, e0 t (by omega)]
    unfold decodeSpiral
    simp only
    rw [if_pos (by omega)]
    have h1 : (s : ℤ).toNat = s := Int.toNat_natCast s
    have h2 : (-(s : ℤ) + (t : ℤ) + (s : ℤ)).toNat = t := by
      have : -(s : ℤ) + (t : ℤ) + (s : ℤ) = (t : ℤ) := by ring
      rw [this, Int.toNat_natCast]
    rw [h1, h2]
  · by_cases c1 : k ≤ 4 * s ^ 2 + 6 * s + 1
    · set t := k - (4 * s ^ 2 + 4 * s + 1)
      have hk : k = 4 * s ^ 2 + 4 * s + 1 + t := by omega
      rw [hk, e1 t (by omega)]
      unfold decodeSpiral
      simp only
      rw [if_neg (by omega), if_pos (by omega)]
      have h1 : ((s : ℤ) + 1 - 1).toNat = s := by
        have : (s : ℤ) + 1 - 1 = (s : ℤ) := by ring
        rw [this, Int.toNat_natCast]
      have h2 : ((s : ℤ) - ((s : ℤ) - (t : ℤ))).toNat = t := by
        have : (s : ℤ) - ((s : ℤ) - (t : ℤ)) = (t : ℤ) := by ring
        rw [this, Int.toNat_natCast]
      rw [h1, h2]
    · by_cases c2 : k ≤ 4 * s ^ 2 + 8 * s + 3
      · set t := k - (4 * s ^ 2 + 6 * s + 2)
        have hk : k = 4 * s ^ 2 + 6 * s + 2 + t := by omega
        rw [hk, e2 t (by omega)]
        unfold decodeSpiral
        simp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have h1 : (-(-(s : ℤ) - 1) - 1).toNat = s := by
          have : -(-(s : ℤ) - 1) - 1 = (s : ℤ) := by ring
          rw [this, Int.toNat_natCast]
        have h2 : ((s : ℤ) + 1 - ((s : ℤ) + 1 - (t : ℤ))).toNat = t := by
          have : (s : ℤ) + 1 - ((s : ℤ) + 1 - (t : ℤ)) = (t : ℤ) := by ring
          rw [this, Int.toNat_natCast]
        rw [h1, h2]
      · set t := k - (4 * s ^ 2 + 8 * s + 4)
        have hk : k = 4 * s ^ 2 + 8 * s + 4 + t := by omega
        rw [hk, e3 t (by omega)]
        unfold decodeSpiral
        simp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have h1 : (-(-(s : ℤ) - 1) - 1).toNat = s := by
          have : -(-(s : ℤ) - 1) - 1 = (s : ℤ) := by ring
          rw [this, Int.toNat_natCast]
        have h2 : (-(s : ℤ) - 1 + (t : ℤ) + (s : ℤ) + 1).toNat = t := by
          have : -(s : ℤ) - 1 + (t : ℤ) + (s : ℤ) + 1 = (t : ℤ) := by ring
          rw [this, Int.toNat_natCast]
        rw [h1, h2]

/-- Unconditional injectivity of the 2D square spiral `pos : ℕ → ℤ × ℤ`. -/
theorem pos_injective : Function.Injective pos :=
  Function.LeftInverse.injective decodeSpiral_pos

/-! ### Part 2: Exact Row/Column Sum Updates & Unconditional `r0 ≠ c0` Invariant -/

private lemma rowSum_append (L : List ℕ) (m : ℕ) (y : ℤ) :
    rowSum (L ++ [m]) y = if (pos L.length).2 = y then rowSum L y + m else rowSum L y := by
  unfold rowSum
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.filter_singleton]
  have hleft :
      ((List.range L.length).filter (fun k => (pos k).2 = y)).map (fun k => (L ++ [m]).getD k 0) =
      ((List.range L.length).filter (fun k => (pos k).2 = y)).map (fun k => L.getD k 0) := by
    refine List.map_congr_left fun k hk => ?_
    have hk_lt : k < L.length := List.mem_range.mp (List.mem_filter.mp hk).1
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_lt]
  have hlast : (L ++ [m]).getD L.length 0 = m := by
    simp [List.getD_eq_getElem?_getD]
  by_cases hy : (pos L.length).2 = y
  · rw [if_pos hy, decide_eq_true hy]
    simp only [cond_true, List.map_append, List.map_singleton, hleft, hlast, List.sum_append,
      List.sum_singleton]
  · rw [if_neg hy, decide_eq_false hy]
    simp only [cond_false, List.append_nil, hleft]

private lemma colSum_append (L : List ℕ) (m : ℕ) (x : ℤ) :
    colSum (L ++ [m]) x = if (pos L.length).1 = x then colSum L x + m else colSum L x := by
  unfold colSum
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.filter_singleton]
  have hleft :
      ((List.range L.length).filter (fun k => (pos k).1 = x)).map (fun k => (L ++ [m]).getD k 0) =
      ((List.range L.length).filter (fun k => (pos k).1 = x)).map (fun k => L.getD k 0) := by
    refine List.map_congr_left fun k hk => ?_
    have hk_lt : k < L.length := List.mem_range.mp (List.mem_filter.mp hk).1
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_lt]
  have hlast : (L ++ [m]).getD L.length 0 = m := by
    simp [List.getD_eq_getElem?_getD]
  by_cases hx : (pos L.length).1 = x
  · rw [if_pos hx, decide_eq_true hx]
    simp only [cond_true, List.map_append, List.map_singleton, hleft, hlast, List.sum_append,
      List.sum_singleton]
  · rw [if_neg hx, decide_eq_false hx]
    simp only [cond_false, List.append_nil, hleft]

private lemma rowSum_pos_of_mem {L : List ℕ} (hpos : ∀ v ∈ L, 0 < v)
    {i : ℕ} (hi : i < L.length) : 0 < rowSum L (pos i).2 := by
  unfold rowSum
  have hmem : L.getD i 0 ∈
      ((List.range L.length).filter (fun k => (pos k).2 = (pos i).2)).map (fun k => L.getD k 0) :=
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp⟩, rfl⟩
  have hle : L.getD i 0 ≤
      (((List.range L.length).filter (fun k => (pos k).2 = (pos i).2)).map
        (fun k => L.getD k 0)).sum :=
    List.le_sum_of_mem hmem
  have hget : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hv : 0 < L[i] := hpos L[i] (List.getElem_mem hi)
  omega

private lemma colSum_pos_of_mem {L : List ℕ} (hpos : ∀ v ∈ L, 0 < v)
    {i : ℕ} (hi : i < L.length) : 0 < colSum L (pos i).1 := by
  unfold colSum
  have hmem : L.getD i 0 ∈
      ((List.range L.length).filter (fun k => (pos k).1 = (pos i).1)).map (fun k => L.getD k 0) :=
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp⟩, rfl⟩
  have hle : L.getD i 0 ≤
      (((List.range L.length).filter (fun k => (pos k).1 = (pos i).1)).map
        (fun k => L.getD k 0)).sum :=
    List.le_sum_of_mem hmem
  have hget : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hv : 0 < L[i] := hpos L[i] (List.getElem_mem hi)
  omega

private lemma rowSum_eq_zero_of_not_mem {L : List ℕ} {y : ℤ}
    (h : ∀ i < L.length, (pos i).2 ≠ y) : rowSum L y = 0 := by
  unfold rowSum
  have hf : (List.range L.length).filter (fun k => (pos k).2 = y) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    simpa using h k (List.mem_range.mp hk)
  simp [hf]

private lemma colSum_eq_zero_of_not_mem {L : List ℕ} {x : ℤ}
    (h : ∀ i < L.length, (pos i).1 ≠ x) : colSum L x = 0 := by
  unfold colSum
  have hf : (List.range L.length).filter (fun k => (pos k).1 = x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    simpa using h k (List.mem_range.mp hk)
  simp [hf]

private lemma sumsDistinct_iff_pairwise (L : List ℕ) :
    SumsDistinct L ↔
      (∀ i < L.length, ∀ j < L.length, (pos i).2 ≠ (pos j).2 →
        rowSum L (pos i).2 ≠ rowSum L (pos j).2) ∧
      (∀ i < L.length, ∀ j < L.length, (pos i).1 ≠ (pos j).1 →
        colSum L (pos i).1 ≠ colSum L (pos j).1) ∧
      (∀ i < L.length, ∀ j < L.length,
        rowSum L (pos i).2 ≠ colSum L (pos j).1) := by
  unfold SumsDistinct
  set rs := ((List.range L.length).map (fun k => (pos k).2)).dedup
  set cs := ((List.range L.length).map (fun k => (pos k).1)).dedup
  have hrs_nd : rs.Nodup := List.nodup_dedup _
  have hcs_nd : cs.Nodup := List.nodup_dedup _
  have hrs_mem : ∀ y, y ∈ rs ↔ ∃ i < L.length, (pos i).2 = y := by
    intro y
    simp [rs, List.mem_dedup]
  have hcs_mem : ∀ x, x ∈ cs ↔ ∃ i < L.length, (pos i).1 = x := by
    intro x
    simp [cs, List.mem_dedup]
  rw [List.nodup_append, List.nodup_map_iff_inj_on hrs_nd, List.nodup_map_iff_inj_on hcs_nd]
  constructor
  · rintro ⟨hrr, hcc, hrc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj hne heq
      exact hne (hrr _ ((hrs_mem _).mpr ⟨i, hi, rfl⟩) _ ((hrs_mem _).mpr ⟨j, hj, rfl⟩) heq)
    · intro i hi j hj hne heq
      exact hne (hcc _ ((hcs_mem _).mpr ⟨i, hi, rfl⟩) _ ((hcs_mem _).mpr ⟨j, hj, rfl⟩) heq)
    · intro i hi j hj heq
      exact hrc _ (List.mem_map.mpr ⟨_, (hrs_mem _).mpr ⟨i, hi, rfl⟩, rfl⟩)
        _ (List.mem_map.mpr ⟨_, (hcs_mem _).mpr ⟨j, hj, rfl⟩, rfl⟩) heq
  · rintro ⟨hrr, hcc, hrc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      obtain ⟨i, hi, rfl⟩ := (hrs_mem y₁).mp hy₁
      obtain ⟨j, hj, rfl⟩ := (hrs_mem y₂).mp hy₂
      by_contra hne
      exact hrr i hi j hj hne heq
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨i, hi, rfl⟩ := (hcs_mem x₁).mp hx₁
      obtain ⟨j, hj, rfl⟩ := (hcs_mem x₂).mp hx₂
      by_contra hne
      exact hcc i hi j hj hne heq
    · intro a ha b hb heq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := (hrs_mem y).mp hy
      obtain ⟨j, hj, rfl⟩ := (hcs_mem x).mp hx
      exact hrc i hi j hj heq

/-- Unconditional `r0 ≠ c0` invariant: at any positive list `L` with `L.length = 1` or
`SumsDistinct L`, the current cell `pos L.length` has `rowSum L py ≠ colSum L px`. -/
theorem rowSum_ne_colSum_next {L : List ℕ} (hlen : 1 ≤ L.length)
    (hpos : ∀ v ∈ L, 0 < v) (hvalid : L.length = 1 ∨ SumsDistinct L) :
    rowSum L (pos L.length).2 ≠ colSum L (pos L.length).1 := by
  by_cases hr : ∃ i < L.length, (pos i).2 = (pos L.length).2
  · by_cases hc : ∃ j < L.length, (pos j).1 = (pos L.length).1
    · rcases hvalid with h1 | hsd
      · obtain ⟨i, hi, hy⟩ := hr
        obtain ⟨j, hj, hx⟩ := hc
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        rw [h1] at hx hy
        have hp0 : pos 0 = (0, 0) := by decide
        have hp1 : pos 1 = (1, 0) := by decide
        rw [hp0, hp1] at hx
        omega
      · obtain ⟨i, hi, hy⟩ := hr
        obtain ⟨j, hj, hx⟩ := hc
        rw [← hy, ← hx]
        exact ((sumsDistinct_iff_pairwise L).mp hsd).2.2 i hi j hj
    · push Not at hc
      obtain ⟨i, hi, hy⟩ := hr
      rw [← hy, colSum_eq_zero_of_not_mem hc]
      exact (rowSum_pos_of_mem hpos hi).ne'
  · push Not at hr
    have hadj := pos_step_adjacent (L.length - 1)
    rw [show L.length - 1 + 1 = L.length by omega] at hadj
    rcases hadj with hx | hy
    · rw [rowSum_eq_zero_of_not_mem hr, hx]
      exact (colSum_pos_of_mem hpos (by omega)).ne
    · exfalso
      exact hr (L.length - 1) (by omega) hy.symm

/-- Exact collision characterization of `SumsDistinct (L ++ [m])`: appending `m` preserves
distinctness of all occupied row and column sums iff neither `rowSum L py + m` nor
`colSum L px + m` hits any other occupied row or column sum of `L`. -/
theorem sumsDistinct_append_iff {L : List ℕ} {m : ℕ} (hlen : 1 ≤ L.length)
    (hpos : ∀ v ∈ L, 0 < v) (hvalid : L.length = 1 ∨ SumsDistinct L) :
    SumsDistinct (L ++ [m]) ↔
      ∀ i < L.length,
        ((pos i).2 ≠ (pos L.length).2 →
          rowSum L (pos L.length).2 + m ≠ rowSum L (pos i).2 ∧
          colSum L (pos L.length).1 + m ≠ rowSum L (pos i).2) ∧
        ((pos i).1 ≠ (pos L.length).1 →
          rowSum L (pos L.length).2 + m ≠ colSum L (pos i).1 ∧
          colSum L (pos L.length).1 + m ≠ colSum L (pos i).1) := by
  have hrc0 : rowSum L (pos L.length).2 ≠ colSum L (pos L.length).1 :=
    rowSum_ne_colSum_next hlen hpos hvalid
  have hlen_app : (L ++ [m]).length = L.length + 1 := by simp
  rw [sumsDistinct_iff_pairwise (L ++ [m])]
  constructor
  · rintro ⟨hrr, hcc, hrc⟩ i hi
    have hi' : i < (L ++ [m]).length := by omega
    have hk' : L.length < (L ++ [m]).length := by omega
    constructor
    · intro hny
      have h1 := hrr L.length hk' i hi' hny.symm
      have h2 := hrc i hi' L.length hk'
      rw [rowSum_append, if_pos rfl, rowSum_append, if_neg hny.symm] at h1
      rw [rowSum_append, if_neg hny.symm, colSum_append, if_pos rfl] at h2
      exact ⟨h1, h2.symm⟩
    · intro hnx
      have h1 := hrc L.length hk' i hi'
      have h2 := hcc L.length hk' i hi' hnx.symm
      rw [rowSum_append, if_pos rfl, colSum_append, if_neg hnx.symm] at h1
      rw [colSum_append, if_pos rfl, colSum_append, if_neg hnx.symm] at h2
      exact ⟨h1, h2⟩
  · intro havoid
    have hold_rr : ∀ i < L.length, ∀ j < L.length, (pos i).2 ≠ (pos j).2 →
        rowSum L (pos i).2 ≠ rowSum L (pos j).2 := by
      rcases hvalid with h1 | hsd
      · intro i hi j hj hne
        have hij : i = j := by omega
        subst hij
        exact absurd rfl hne
      · exact ((sumsDistinct_iff_pairwise L).mp hsd).1
    have hold_cc : ∀ i < L.length, ∀ j < L.length, (pos i).1 ≠ (pos j).1 →
        colSum L (pos i).1 ≠ colSum L (pos j).1 := by
      rcases hvalid with h1 | hsd
      · intro i hi j hj hne
        have hij : i = j := by omega
        subst hij
        exact absurd rfl hne
      · exact ((sumsDistinct_iff_pairwise L).mp hsd).2.1
    have hold_rc : ∀ i < L.length, ∀ j < L.length,
        (pos i).2 ≠ (pos L.length).2 → (pos j).1 ≠ (pos L.length).1 →
        rowSum L (pos i).2 ≠ colSum L (pos j).1 := by
      rcases hvalid with h1 | hsd
      · intro i hi j hj hny hnx
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        rw [h1] at hny
        have hp0 : pos 0 = (0, 0) := by decide
        have hp1 : pos 1 = (1, 0) := by decide
        rw [hp0, hp1] at hny
        exact absurd rfl hny
      · intro i hi j hj _ _
        exact ((sumsDistinct_iff_pairwise L).mp hsd).2.2 i hi j hj
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj hne
      rw [rowSum_append, rowSum_append]
      by_cases hi_y : (pos L.length).2 = (pos i).2
      · rw [if_pos hi_y, if_neg (by omega), ← hi_y]
        have hj_lt : j < L.length := by
          have : j ≠ L.length := fun heq => hne (by rw [← hi_y, heq])
          omega
        exact ((havoid j hj_lt).1 (by omega)).1
      · by_cases hj_y : (pos L.length).2 = (pos j).2
        · rw [if_neg hi_y, if_pos hj_y, ← hj_y]
          have hi_lt : i < L.length := by
            have : i ≠ L.length := fun heq => hne (by rw [← hj_y, heq])
            omega
          exact (((havoid i hi_lt).1 (by omega)).1).symm
        · rw [if_neg hi_y, if_neg hj_y]
          have hi_lt : i < L.length := by
            have : i ≠ L.length := fun heq => hi_y (by rw [heq])
            omega
          have hj_lt : j < L.length := by
            have : j ≠ L.length := fun heq => hj_y (by rw [heq])
            omega
          exact hold_rr i hi_lt j hj_lt hne
    · intro i hi j hj hne
      rw [colSum_append, colSum_append]
      by_cases hi_x : (pos L.length).1 = (pos i).1
      · rw [if_pos hi_x, if_neg (by omega), ← hi_x]
        have hj_lt : j < L.length := by
          have : j ≠ L.length := fun heq => hne (by rw [← hi_x, heq])
          omega
        exact ((havoid j hj_lt).2 (by omega)).2
      · by_cases hj_x : (pos L.length).1 = (pos j).1
        · rw [if_neg hi_x, if_pos hj_x, ← hj_x]
          have hi_lt : i < L.length := by
            have : i ≠ L.length := fun heq => hne (by rw [← hj_x, heq])
            omega
          exact (((havoid i hi_lt).2 (by omega)).2).symm
        · rw [if_neg hi_x, if_neg hj_x]
          have hi_lt : i < L.length := by
            have : i ≠ L.length := fun heq => hi_x (by rw [heq])
            omega
          have hj_lt : j < L.length := by
            have : j ≠ L.length := fun heq => hj_x (by rw [heq])
            omega
          exact hold_cc i hi_lt j hj_lt hne
    · intro i hi j hj
      rw [rowSum_append, colSum_append]
      by_cases hi_y : (pos L.length).2 = (pos i).2
      · by_cases hj_x : (pos L.length).1 = (pos j).1
        · rw [if_pos hi_y, if_pos hj_x, ← hi_y, ← hj_x]
          omega
        · rw [if_pos hi_y, if_neg hj_x, ← hi_y]
          have hj_lt : j < L.length := by
            have : j ≠ L.length := fun heq => hj_x (by rw [heq])
            omega
          exact ((havoid j hj_lt).2 (by omega)).1
      · by_cases hj_x : (pos L.length).1 = (pos j).1
        · rw [if_neg hi_y, if_pos hj_x, ← hj_x]
          have hi_lt : i < L.length := by
            have : i ≠ L.length := fun heq => hi_y (by rw [heq])
            omega
          exact (((havoid i hi_lt).1 (by omega)).2).symm
        · rw [if_neg hi_y, if_neg hj_x]
          have hi_lt : i < L.length := by
            have : i ≠ L.length := fun heq => hi_y (by rw [heq])
            omega
          have hj_lt : j < L.length := by
            have : j ≠ L.length := fun heq => hj_x (by rw [heq])
            omega
          exact hold_rc i hi_lt j hj_lt (by omega) (by omega)

/-! ### Part 3: Unconditional Greedy Well-Definedness & Pigeonhole Upper Bound -/

/-- The finite set of active row and column sums outside the current cell's row and column. -/
private def otherSums (L : List ℕ) : Finset ℕ :=
  (((Finset.range L.length).filter (fun i => (pos i).2 ≠ (pos L.length).2)).image
      (fun i => rowSum L (pos i).2)) ∪
  (((Finset.range L.length).filter (fun i => (pos i).1 ≠ (pos L.length).1)).image
      (fun i => colSum L (pos i).1))

/-- Unconditional pigeonhole existence and explicit upper bound: for any valid list `L`,
there exists `m ∈ [1, 2 * (otherSums L).card + 1]` with `SumsDistinct (L ++ [m])`. -/
private theorem exists_valid_next_le {L : List ℕ} (hlen : 1 ≤ L.length)
    (hpos : ∀ v ∈ L, 0 < v) (hvalid : L.length = 1 ∨ SumsDistinct L) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * (otherSums L).card + 1 ∧ SumsDistinct (L ++ [m]) := by
  set S := otherSums L
  set r0 := rowSum L (pos L.length).2
  set c0 := colSum L (pos L.length).1
  set bad := S.image (fun s => s - r0) ∪ S.image (fun s => s - c0)
  set cand := Finset.Icc 1 (2 * S.card + 1)
  have hcard_bad : bad.card ≤ 2 * S.card := by
    calc bad.card
        ≤ (S.image (fun s => s - r0)).card + (S.image (fun s => s - c0)).card :=
          Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * S.card := by omega
  have hcard_cand : cand.card = 2 * S.card + 1 := by
    simp [cand]
  have hlt : bad.card < cand.card := by omega
  obtain ⟨m, hm_cand, hm_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hm_bounds := Finset.mem_Icc.mp hm_cand
  refine ⟨m, hm_bounds.1, hm_bounds.2, ?_⟩
  rw [sumsDistinct_append_iff hlen hpos hvalid]
  intro i hi
  constructor
  · intro hny
    have hs_mem : rowSum L (pos i).2 ∈ S := by
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hny⟩, rfl⟩
    constructor
    · intro heq
      apply hm_not_bad
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rowSum L (pos i).2, hs_mem, ?_⟩)
      omega
    · intro heq
      apply hm_not_bad
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨rowSum L (pos i).2, hs_mem, ?_⟩)
      omega
  · intro hnx
    have hs_mem : colSum L (pos i).1 ∈ S := by
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hnx⟩, rfl⟩
    constructor
    · intro heq
      apply hm_not_bad
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨colSum L (pos i).1, hs_mem, ?_⟩)
      omega
    · intro heq
      apply hm_not_bad
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨colSum L (pos i).1, hs_mem, ?_⟩)
      omega

/-- Unconditional structural invariants of `tab n` for all `n ≥ 1`: exact length `n`, all
entries positive, and `SumsDistinct (tab n)` for all `n ≥ 2`. -/
theorem tab_invariants (n : ℕ) (hn : 1 ≤ n) :
    (tab n).length = n ∧ (∀ v ∈ tab n, 0 < v) ∧ (n = 1 ∨ SumsDistinct (tab n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨rfl, ?_, Or.inl rfl⟩
    intro v hv
    simp [tab] at hv
    omega
  | succ k hk ih =>
    obtain ⟨hlen, hpos, hvalid⟩ := ih
    have hex := exists_valid_next_le (by omega) hpos (by
      rcases hvalid with h1 | hsd
      · exact Or.inl (by omega)
      · exact Or.inr hsd)
    obtain ⟨m0, hm0_pos, _, hm0_sd⟩ := hex
    have hne : {m : ℕ | 0 < m ∧ SumsDistinct (tab k ++ [m])}.Nonempty :=
      ⟨m0, by omega, hm0_sd⟩
    have hmem := Nat.sInf_mem hne
    have htab_succ : tab (k + 1) = tab k ++ [next (tab k)] := by
      cases k with
      | zero => omega
      | succ j => rfl
    rw [htab_succ]
    refine ⟨by simp [hlen], ?_, Or.inr hmem.2⟩
    intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hpos v hv
    · exact hmem.1

private lemma card_otherSums_le (L : List ℕ) : (otherSums L).card ≤ 2 * L.length := by
  unfold otherSums
  have h1 : (((Finset.range L.length).filter (fun i => (pos i).2 ≠ (pos L.length).2)).image
      (fun i => rowSum L (pos i).2)).card ≤ L.length :=
    le_trans Finset.card_image_le
      (le_trans (Finset.card_filter_le _ _) (by simp))
  have h2 : (((Finset.range L.length).filter (fun i => (pos i).1 ≠ (pos L.length).1)).image
      (fun i => colSum L (pos i).1)).card ≤ L.length :=
    le_trans Finset.card_image_le
      (le_trans (Finset.card_filter_le _ _) (by simp))
  exact le_trans (Finset.card_union_le _ _) (by omega)

/-- Unconditional linear pigeonhole bound on every greedy step `next (tab k)` (`k ≥ 1`):
`1 ≤ next (tab k) ≤ 4 * k + 1`. -/
theorem next_tab_bound {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ next (tab k) ∧ next (tab k) ≤ 4 * k + 1 := by
  obtain ⟨hlen, hpos, hvalid⟩ := tab_invariants k hk
  have hvalid' : (tab k).length = 1 ∨ SumsDistinct (tab k) := by
    rcases hvalid with h1 | hsd
    · exact Or.inl (by omega)
    · exact Or.inr hsd
  obtain ⟨m0, hm0_pos, hm0_le, hm0_sd⟩ := exists_valid_next_le (by omega) hpos hvalid'
  have hne : {m : ℕ | 0 < m ∧ SumsDistinct (tab k ++ [m])}.Nonempty := ⟨m0, by omega, hm0_sd⟩
  have hcard : (otherSums (tab k)).card ≤ 2 * k := by
    have := card_otherSums_le (tab k)
    omega
  exact ⟨(Nat.sInf_mem hne).1,
    le_trans (Nat.sInf_le ⟨by omega, hm0_sd⟩) (by omega)⟩

/-! ### Part 4: Pure-Kernel Certifications `tab 1..5` -/

private lemma next_eq_of_cert {L : List ℕ} {m : ℕ}
    (hm0 : 0 < m) (hm_sd : SumsDistinct (L ++ [m]))
    (hlt : ∀ j, 0 < j → j < m → ¬ SumsDistinct (L ++ [j])) :
    next L = m := by
  have hne : {v : ℕ | 0 < v ∧ SumsDistinct (L ++ [v])}.Nonempty := ⟨m, hm0, hm_sd⟩
  refine le_antisymm (Nat.sInf_le ⟨hm0, hm_sd⟩) ?_
  by_contra hlt_next
  have hmem := Nat.sInf_mem hne
  exact hlt (next L) hmem.1 (not_le.mp hlt_next) hmem.2

/-- Pure-kernel certification: `tab 2 = [1, 2]`. -/
theorem cert_tab_2 : tab 2 = [1, 2] := by
  have h : next [1] = 2 := by
    refine next_eq_of_cert (by decide) (by unfold SumsDistinct; decide) ?_
    intro j hj0 hjm
    have hj1 : j = 1 := by omega
    subst hj1
    unfold SumsDistinct
    decide
  change [1] ++ [next [1]] = [1, 2]
  rw [h]
  rfl

/-- Pure-kernel certification: `tab 3 = [1, 2, 2]`. -/
theorem cert_tab_3 : tab 3 = [1, 2, 2] := by
  have h : next [1, 2] = 2 := by
    refine next_eq_of_cert (by decide) (by unfold SumsDistinct; decide) ?_
    intro j hj0 hjm
    have hj1 : j = 1 := by omega
    subst hj1
    unfold SumsDistinct
    decide
  change tab 2 ++ [next (tab 2)] = [1, 2, 2]
  rw [cert_tab_2, h]
  rfl

/-- Pure-kernel certification: `tab 4 = [1, 2, 2, 4]`. -/
theorem cert_tab_4 : tab 4 = [1, 2, 2, 4] := by
  have h : next [1, 2, 2] = 4 := by
    refine next_eq_of_cert (by decide) (by unfold SumsDistinct; decide) ?_
    intro j hj0 hjm
    interval_cases j <;> (unfold SumsDistinct; decide)
  change tab 3 ++ [next (tab 3)] = [1, 2, 2, 4]
  rw [cert_tab_3, h]
  rfl

/-- Pure-kernel certification: `tab 5 = [1, 2, 2, 4, 1]`. -/
theorem cert_tab_5 : tab 5 = [1, 2, 2, 4, 1] := by
  have h : next [1, 2, 2, 4] = 1 := by
    refine next_eq_of_cert (by decide) (by unfold SumsDistinct; decide) ?_
    intro j hj0 hjm
    omega
  change tab 4 ++ [next (tab 4)] = [1, 2, 2, 4, 1]
  rw [cert_tab_4, h]
  rfl

/-! ### Part 5: Main Reduction Theorem -/

/-- Main reduction of `OMA.S_oeis_a398149.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → (
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ∈ tab n) := by
  intro h1 h2 m hm
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨1, by simp [tab]⟩
  have hm2 : 2 ≤ m := by omega
  set K : Set ℕ := {k : ℕ | 1 ≤ k ∧
      ∀ j ∈ Finset.Ico 1 m,
        ∃ i < (tab k).length,
          ((pos i).2 ≠ (pos k).2 ∧
            rowSum (tab k) (pos k).2 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            rowSum (tab k) (pos k).2 + j = colSum (tab k) (pos i).1) ∨
          ((pos i).2 ≠ (pos k).2 ∧
            colSum (tab k) (pos k).1 + j = rowSum (tab k) (pos i).2) ∨
          ((pos i).1 ≠ (pos k).1 ∧
            colSum (tab k) (pos k).1 + j = colSum (tab k) (pos i).1)}
  have hK_inf : K.Infinite := h1 m hm2
  obtain ⟨k, hkK, hfree⟩ := h2 m hm2 K hK_inf (fun _ hk => hk)
  obtain ⟨hk1, hblocked⟩ := hkK
  obtain ⟨hlen, hpos, hvalid⟩ := tab_invariants k hk1
  have hvalid' : (tab k).length = 1 ∨ SumsDistinct (tab k) := by
    rcases hvalid with h1' | hsd
    · exact Or.inl (by omega)
    · exact Or.inr hsd
  have hm_sd : SumsDistinct (tab k ++ [m]) := by
    rw [sumsDistinct_append_iff (by omega) hpos hvalid']
    intro i hi
    have hf := hfree i hi
    rwa [hlen]
  have hlt_fail : ∀ j, 0 < j → j < m → ¬ SumsDistinct (tab k ++ [j]) := by
    intro j hj0 hjm hsd_j
    have hiff := (sumsDistinct_append_iff (by omega) hpos hvalid').mp hsd_j
    obtain ⟨i, hi, hcoll⟩ := hblocked j (Finset.mem_Ico.mpr ⟨hj0, hjm⟩)
    have hiff_i := hiff i hi
    rw [hlen] at hiff_i
    rcases hcoll with ⟨hny, heq⟩ | ⟨hnx, heq⟩ | ⟨hny, heq⟩ | ⟨hnx, heq⟩
    · exact (hiff_i.1 hny).1 heq
    · exact (hiff_i.2 hnx).1 heq
    · exact (hiff_i.1 hny).2 heq
    · exact (hiff_i.2 hnx).2 heq
  have hnext_eq : next (tab k) = m := next_eq_of_cert hm hm_sd hlt_fail
  refine ⟨k + 1, ?_⟩
  have htab_succ : tab (k + 1) = tab k ++ [next (tab k)] := by
    cases k with
    | zero => omega
    | succ j => rfl
  rw [htab_succ, hnext_eq]
  simp

end

end OMA.R_oeis_a398149_R1
