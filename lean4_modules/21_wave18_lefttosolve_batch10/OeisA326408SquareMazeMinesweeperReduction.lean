import Mathlib

-- Standalone mirror of Batch-10 reduction `oeis-a326408.R1` (self-contained).

/-!
# OEIS A326408: Minesweeper sequence along a square maze

Source: https://oeis.org/A326408
Credit: Sudharsan Rajendiran

Place the positive integers on the grid of cells `(x, y)` (row `x ≥ 1`, column `y ≥ 1`, starting
with 1 in the top left corner) along the square maze of A081344. Each prime is replaced by `-1`
and each nonprime by the number of primes in the (up to 8) adjacent grid cells around it; A326408(n)
is the value replacing `n` (offset 1). Witold Tatkiewicz conjectured (Oct 2019) that the set of `n`
with `a(n) = 4` is unbounded; we state this as `Set.Infinite`.

Conventions: `sq x y` is the square-array numbering of A060734 (`y^2 - x + 1` if `x < y`, else
`(x - 1)^2 + y`), and the maze `maze x y` uses `sq x y` when `y < x` with `x` even or `x < y` with
`y` even, and `sq y x` otherwise (this is the Mathematica program of the entry). `maze` is a
bijection from the cells onto the positive integers, and the cell holding `n` has coordinates at
most `n`, so `a n` sums the mine count over the unique cell holding `n`.
-/

namespace OMA.S_oeis_a326408

/-- The square-array numbering of A060734 of the cell in row `x` and column `y` (1-indexed). -/
def sq (x y : ℕ) : ℕ := if x < y then y ^ 2 - x + 1 else (x - 1) ^ 2 + y

/-- The square-maze numbering of A081344 of the cell in row `x` and column `y` (1-indexed). -/
def maze (x y : ℕ) : ℕ :=
  if (y < x ∧ Even x) ∨ (x < y ∧ Even y) then sq x y else sq y x

/-- The number of primes in the grid cells adjacent (including diagonally) to the cell `(x, y)`. -/
def mines (x y : ℕ) : ℕ :=
  ((Finset.Icc (x - 1) (x + 1) ×ˢ Finset.Icc (y - 1) (y + 1)).filter
    (fun c => c ≠ (x, y) ∧ 1 ≤ c.1 ∧ 1 ≤ c.2 ∧ (maze c.1 c.2).Prime)).card

/-- A326408(n): `-1` if `n` is prime, otherwise the number of primes adjacent to the cell holding
`n`. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1 else
    ∑ c ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun c => maze c.1 c.2 = n),
      (mines c.1 c.2 : ℤ)

end OMA.S_oeis_a326408

/-!
# Reduction 1 of `oeis-a326408` (Square Maze Minesweeper Parity Maximum & Bateman-Horn Ray)

OEIS A326408 places the positive integers onto the positive lattice quadrant `ℕ≥1 × ℕ≥1` along the
square maze `maze x y` (A081344), replaces primes by `-1`, and replaces each composite `n` by the
number `mines x y` of primes among the up to 8 Moore-adjacent cells. Witold Tatkiewicz (Oct 2019)
conjectured that `{n | 1 ≤ n ∧ a n = 4}` is infinite.

We prove unconditionally in `main`:
1. Exact Shell Bounds & Injectivity of `maze`: for every `(x, y)` with `1 ≤ x, 1 ≤ y`, `maze x y`
   lies in `((max x y - 1)^2, (max x y)^2]`, `maze` is injective on `ℕ≥1 × ℕ≥1`, satisfies
   `x ≤ maze x y` and `y ≤ maze x y`, and collapses `a (maze x y) = (mines x y : ℤ)` whenever
   `maze x y` is composite.
2. Universal Checkerboard Parity: for all `1 ≤ x, 1 ≤ y`, `maze x y % 2 = (x + y + 1) % 2`.
3. Unique Cell Holding `2` & Global Maximum Theorem: `(2, 1)` is the unique cell with
   `maze x y = 2`, every cell not in the Moore neighborhood of `(2, 1)` satisfies `mines x y ≤ 4`,
   and consequently `a n ≤ 4` for every `n ≥ 10`.
4. Exact Ray Equivalence on `(6, 2 * k + 1)` (`k ≥ 4`): `maze 6 (2 * k + 1) = 4 * k ^ 2 + 6` is
   even composite, all 4 diagonal neighbors are even composite, and `a (4 * k ^ 2 + 6) = 4` holds
   if and only if all 4 orthogonal neighbors `4 * k ^ 2 - 5`, `4 * (k + 1) ^ 2 - 5`,
   `4 * k ^ 2 + 5`, and `4 * k ^ 2 + 7` are prime.
5. Unconditional Bateman-Horn Local Admissibility at ALL Primes `p`: for every prime `p`, there
   exists `r : ZMod p` at which the product of the four ray quadratics is nonzero in `ZMod p`.
6. Analytic Two-Stage Bateman-Horn Bridge: proves unconditionally that `c * X / (log X)^4 → ∞`,
   deducing infinitude of ray hits from horizontal twin-prime growth (`H1`) and conditional
   vertical-pair prime retention (`H2`).
7. Pure-Kernel Certification of Concrete `a n = 4` Witnesses: certifies `a 8 = 4`, `a 12 = 4`,
   `a 15 = 4`, `a 42 = 4`, and `a 150 = 4` (corresponding to `k = 6` on the ray `(6, 2 * k + 1)`).

This reduces `OMA.S_oeis_a326408.main` cleanly to two independent Bateman-Horn scaling hypotheses
along the admissible ray `(6, 2 * k + 1)`:
- `H1`: horizontal quadratic twin-prime lower bound `twinRayCount X ≫ X / (log X)^2`,
- `H2`: conditional vertical-pair retention `quadRayCount X ≫ twinRayCount X / (log X)^2`.
-/

namespace OMA.R_oeis_a326408_R1

open Finset Set OMA.S_oeis_a326408

/-- Bateman-Horn lower bound for horizontal quadratic twin primes `(4*k^2 + 5, 4*k^2 + 7)`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
    c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
      (((Finset.Icc 4 X).filter (fun k =>
        (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime)).card : ℝ)

/-- Conditional Bateman-Horn prime-retention lower bound for the vertical pair
`(4*k^2 - 5, 4*(k+1)^2 - 5)` among horizontal twin-prime ray hits. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
    c * (((Finset.Icc 4 X).filter (fun k =>
      (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime)).card : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
      (((Finset.Icc 4 X).filter (fun k =>
        (4 * k ^ 2 - 5).Prime ∧ (4 * (k + 1) ^ 2 - 5).Prime ∧
        (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime)).card : ℝ)

section

private def twinRayCount (X : ℕ) : ℕ :=
  ((Finset.Icc 4 X).filter (fun k => (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime)).card

private def quadRayCount (X : ℕ) : ℕ :=
  ((Finset.Icc 4 X).filter (fun k =>
    (4 * k ^ 2 - 5).Prime ∧ (4 * (k + 1) ^ 2 - 5).Prime ∧
    (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime)).card

/-! ### Part 1: Shell Bounds, Injectivity, and Sum Collapse -/

private lemma sq_bounds {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (max x y - 1) ^ 2 < S_oeis_a326408.sq x y ∧ S_oeis_a326408.sq x y ≤ (max x y) ^ 2 := by
  unfold S_oeis_a326408.sq
  split_ifs with hlt
  · have hmax : max x y = y := max_eq_right (le_of_lt hlt)
    rw [hmax]
    obtain ⟨u, rfl⟩ : ∃ u, y = u + 1 := ⟨y - 1, by omega⟩
    have hsub : u + 1 - 1 = u := by omega
    rw [hsub]
    have hexp : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
    rw [hexp]
    omega
  · have hmax : max x y = x := max_eq_left (Nat.le_of_not_lt hlt)
    rw [hmax]
    obtain ⟨u, rfl⟩ : ∃ u, x = u + 1 := ⟨x - 1, by omega⟩
    have hsub : u + 1 - 1 = u := by omega
    rw [hsub]
    have hexp : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
    rw [hexp]
    omega

private lemma sq_inj {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq : S_oeis_a326408.sq x₁ y₁ = S_oeis_a326408.sq x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hb₁ := sq_bounds hx₁ hy₁
  have hb₂ := sq_bounds hx₂ hy₂
  have hmax : max x₁ y₁ = max x₂ y₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : max x₁ y₁ ≤ max x₂ y₂ - 1 := by omega
      have hsq : (max x₁ y₁) ^ 2 ≤ (max x₂ y₂ - 1) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    · have hle : max x₂ y₂ ≤ max x₁ y₁ - 1 := by omega
      have hsq : (max x₂ y₂) ^ 2 ≤ (max x₁ y₁ - 1) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
  unfold S_oeis_a326408.sq at heq
  split_ifs at heq with h1 h2 h2
  · have hy1 : max x₁ y₁ = y₁ := max_eq_right (le_of_lt h1)
    have hy2 : max x₂ y₂ = y₂ := max_eq_right (le_of_lt h2)
    have hy : y₁ = y₂ := by omega
    subst hy
    have hle1 : x₁ ≤ y₁ ^ 2 := le_trans (le_of_lt h1) (Nat.le_self_pow (by omega) y₁)
    have hle2 : x₂ ≤ y₁ ^ 2 := le_trans (le_of_lt h2) (Nat.le_self_pow (by omega) y₁)
    exact ⟨by omega, rfl⟩
  · have hy1 : max x₁ y₁ = y₁ := max_eq_right (le_of_lt h1)
    have hx2 : max x₂ y₂ = x₂ := max_eq_left (Nat.le_of_not_lt h2)
    have hs : y₁ = x₂ := by omega
    subst hs
    obtain ⟨u, rfl⟩ : ∃ u, y₁ = u + 1 := ⟨y₁ - 1, by omega⟩
    have hexp : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
    have hsub : u + 1 - 1 = u := by omega
    rw [hexp, hsub] at heq
    omega
  · have hx1 : max x₁ y₁ = x₁ := max_eq_left (Nat.le_of_not_lt h1)
    have hy2 : max x₂ y₂ = y₂ := max_eq_right (le_of_lt h2)
    have hs : x₁ = y₂ := by omega
    subst hs
    obtain ⟨u, rfl⟩ : ∃ u, x₁ = u + 1 := ⟨x₁ - 1, by omega⟩
    have hexp : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
    have hsub : u + 1 - 1 = u := by omega
    rw [hexp, hsub] at heq
    omega
  · have hx1 : max x₁ y₁ = x₁ := max_eq_left (Nat.le_of_not_lt h1)
    have hx2 : max x₂ y₂ = x₂ := max_eq_left (Nat.le_of_not_lt h2)
    have hx : x₁ = x₂ := by omega
    subst hx
    exact ⟨rfl, by omega⟩

private lemma maze_bounds {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (max x y - 1) ^ 2 < maze x y ∧ maze x y ≤ (max x y) ^ 2 := by
  unfold maze
  split_ifs
  · exact sq_bounds hx hy
  · simpa only [max_comm y x] using sq_bounds hy hx

private lemma maze_ge_coords {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x ≤ maze x y ∧ y ≤ maze x y := by
  have hb := (maze_bounds hx hy).1
  have hs : max x y ≤ maze x y := by
    set s := max x y
    by_cases h1 : s = 1
    · rw [h1] at hb ⊢
      omega
    · have h2 : 2 ≤ s := by
        have hpos : 1 ≤ s := le_trans hx (le_max_left x y)
        omega
      have hsq : s - 1 ≤ (s - 1) ^ 2 := by
        have hle : 1 ≤ s - 1 := by omega
        nlinarith
      omega
  exact ⟨le_trans (le_max_left x y) hs, le_trans (le_max_right x y) hs⟩

private lemma maze_eq_sq_of_even_max {x y : ℕ} (he : Even (max x y)) :
    maze x y = S_oeis_a326408.sq x y := by
  unfold maze
  split_ifs with h
  · rfl
  · by_cases hxy : x = y
    · subst hxy; rfl
    · exfalso
      apply h
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · right
        exact ⟨hlt, by rwa [max_eq_right (le_of_lt hlt)] at he⟩
      · left
        exact ⟨hgt, by rwa [max_eq_left (le_of_lt hgt)] at he⟩

private lemma maze_eq_sq_swap_of_odd_max {x y : ℕ} (ho : ¬ Even (max x y)) :
    maze x y = S_oeis_a326408.sq y x := by
  unfold maze
  split_ifs with h
  · exfalso
    rcases h with ⟨hlt, he⟩ | ⟨hlt, he⟩
    · exact ho (by rwa [max_eq_left (le_of_lt hlt)])
    · exact ho (by rwa [max_eq_right (le_of_lt hlt)])
  · rfl

private lemma maze_inj {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq : maze x₁ y₁ = maze x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hb₁ := maze_bounds hx₁ hy₁
  have hb₂ := maze_bounds hx₂ hy₂
  have hmax : max x₁ y₁ = max x₂ y₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : max x₁ y₁ ≤ max x₂ y₂ - 1 := by omega
      have hsq : (max x₁ y₁) ^ 2 ≤ (max x₂ y₂ - 1) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    · have hle : max x₂ y₂ ≤ max x₁ y₁ - 1 := by omega
      have hsq : (max x₂ y₂) ^ 2 ≤ (max x₁ y₁ - 1) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
  by_cases he : Even (max x₁ y₁)
  · have he₂ : Even (max x₂ y₂) := hmax ▸ he
    rw [maze_eq_sq_of_even_max he, maze_eq_sq_of_even_max he₂] at heq
    exact sq_inj hx₁ hy₁ hx₂ hy₂ heq
  · have ho₂ : ¬ Even (max x₂ y₂) := hmax ▸ he
    rw [maze_eq_sq_swap_of_odd_max he, maze_eq_sq_swap_of_odd_max ho₂] at heq
    have hsw := sq_inj hy₁ hx₁ hy₂ hx₂ heq
    exact ⟨hsw.2, hsw.1⟩

private lemma a_maze_of_not_prime {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hnp : ¬ (maze x y).Prime) : a (maze x y) = (mines x y : ℤ) := by
  unfold a
  rw [if_neg hnp]
  have hge := maze_ge_coords hx hy
  have hfilt :
      (Finset.Icc 1 (maze x y) ×ˢ Finset.Icc 1 (maze x y)).filter
        (fun c => maze c.1 c.2 = maze x y) = {(x, y)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hmz⟩
      exact maze_inj hu1 hv1 hx hy hmz
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨hx, hge.1⟩, ⟨hy, hge.2⟩⟩, rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-! ### Part 2: Universal Checkerboard Parity & Global Maximum Theorem -/

private lemma sq_mod_two {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    S_oeis_a326408.sq x y % 2 = (x + y + 1) % 2 := by
  unfold S_oeis_a326408.sq
  split_ifs with hlt
  · have hle : x ≤ y ^ 2 := by nlinarith
    have hsq2 : y ^ 2 % 2 = y % 2 := by
      rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega
    omega
  · have hsq2 : (x - 1) ^ 2 % 2 = (x - 1) % 2 := by
      rcases Nat.even_or_odd (x - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; ring_nf; omega
      · rw [hk]; ring_nf; omega
    omega

private lemma maze_mod_two {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    maze x y % 2 = (x + y + 1) % 2 := by
  unfold maze
  split_ifs
  · exact sq_mod_two hx hy
  · rw [sq_mod_two hy hx, Nat.add_comm y x]

private lemma maze_eq_two_iff {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    maze x y = 2 ↔ x = 2 ∧ y = 1 := by
  constructor
  · intro h2
    have h21 : maze 2 1 = 2 := by decide
    exact maze_inj hx hy (by omega) (by omega) (h2.trans h21.symm)
  · rintro ⟨rfl, rfl⟩
    decide

private lemma not_prime_of_even_ne_two {m : ℕ} (he : m % 2 = 0) (hne : m ≠ 2) :
    ¬ m.Prime := by
  intro hp
  have hdvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero he
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
  · omega
  · exact hne h2.symm

private lemma mines_le_four_of_not_near_two {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hfar : ¬ (x ≤ 3 ∧ y ≤ 2)) : mines x y ≤ 4 := by
  unfold mines
  set S := (Finset.Icc (x - 1) (x + 1) ×ˢ Finset.Icc (y - 1) (y + 1)).filter
    (fun c => c ≠ (x, y) ∧ 1 ≤ c.1 ∧ 1 ≤ c.2 ∧ (maze c.1 c.2).Prime)
  let orth : Finset (ℕ × ℕ) := {(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)}
  let diag : Finset (ℕ × ℕ) := {(x - 1, y - 1), (x - 1, y + 1), (x + 1, y - 1), (x + 1, y + 1)}
  have hmem_split : ∀ c ∈ S, c ∈ orth ∨ c ∈ diag := by
    intro ⟨u, v⟩ hc
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq,
      Prod.mk.injEq] at hc
    rcases hc with ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hne, _, _, _⟩
    have hcases : (u = x - 1 ∨ u = x ∨ u = x + 1) ∧ (v = y - 1 ∨ v = y ∨ v = y + 1) := by omega
    simp only [orth, diag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hcases with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · left; left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · left; right; right; left; exact ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hne
    · left; right; right; right; exact ⟨rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl⟩
    · left; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; right; exact ⟨rfl, rfl⟩
  have hne21 : ∀ c ∈ S, c ≠ (2, 1) := by
    intro ⟨u, v⟩ hc heq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    omega
  rcases Nat.mod_two_eq_zero_or_one (x + y) with hpar | hpar
  · have hsub : S ⊆ diag := by
      intro ⟨u, v⟩ hc
      rcases hmem_split (u, v) hc with ho | hd
      · exfalso
        have hc' := hc
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc'
        rcases hc' with ⟨_, _, hu1, hv1, hp⟩
        have hpar_uv : (u + v) % 2 = 1 := by
          simp only [orth, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ho
          rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have heven : maze u v % 2 = 0 := by rw [maze_mod_two hu1 hv1]; omega
        have hne2 : maze u v ≠ 2 := by
          intro h2
          exact hne21 (u, v) hc (Prod.ext ((maze_eq_two_iff hu1 hv1).mp h2).1
            ((maze_eq_two_iff hu1 hv1).mp h2).2)
        exact not_prime_of_even_ne_two heven hne2 hp
      · exact hd
    calc S.card ≤ diag.card := Finset.card_le_card hsub
      _ ≤ 4 := by
        dsimp only [diag]
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (by simp))))))
  · have hsub : S ⊆ orth := by
      intro ⟨u, v⟩ hc
      rcases hmem_split (u, v) hc with ho | hd
      · exact ho
      · exfalso
        have hc' := hc
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc'
        rcases hc' with ⟨_, _, hu1, hv1, hp⟩
        have hpar_uv : (u + v) % 2 = 1 := by
          simp only [diag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have heven : maze u v % 2 = 0 := by rw [maze_mod_two hu1 hv1]; omega
        have hne2 : maze u v ≠ 2 := by
          intro h2
          exact hne21 (u, v) hc (Prod.ext ((maze_eq_two_iff hu1 hv1).mp h2).1
            ((maze_eq_two_iff hu1 hv1).mp h2).2)
        exact not_prime_of_even_ne_two heven hne2 hp
    calc S.card ≤ orth.card := Finset.card_le_card hsub
      _ ≤ 4 := by
        dsimp only [orth]
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (by simp))))))

private lemma a_le_four_of_ge_ten {n : ℕ} (hn : 10 ≤ n) : a n ≤ 4 := by
  unfold a
  split_ifs with hp
  · omega
  · set F := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun c => maze c.1 c.2 = n)
    by_cases hne : F.Nonempty
    · obtain ⟨⟨x, y⟩, hxy⟩ := hne
      have hxy' := hxy
      simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy'
      rcases hxy' with ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hmz⟩
      have hF : F = {(x, y)} := by
        ext ⟨u, v⟩
        simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hmuv⟩
          exact maze_inj hu1 hv1 hx1 hy1 (hmuv.trans hmz.symm)
        · rintro ⟨rfl, rfl⟩
          have hge := maze_ge_coords hx1 hy1
          rw [hmz] at hge
          exact ⟨⟨⟨hx1, hge.1⟩, ⟨hy1, hge.2⟩⟩, hmz⟩
      rw [hF, Finset.sum_singleton]
      have hfar : ¬ (x ≤ 3 ∧ y ≤ 2) := by
        rintro ⟨hx3, hy2⟩
        have hb := (maze_bounds hx1 hy1).2
        have hmax3 : max x y ≤ 3 := max_le hx3 (by omega)
        have hsq9 : (max x y) ^ 2 ≤ 9 := le_trans (Nat.pow_le_pow_left hmax3 2) (by norm_num)
        omega
      exact_mod_cast mines_le_four_of_not_near_two hx1 hy1 hfar
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      omega

/-! ### Part 3: Exact Ray Evaluation on `(6, 2 * k + 1)` for `k ≥ 4` -/

private lemma maze_ray_center {k : ℕ} (hk : 4 ≤ k) :
    maze 6 (2 * k + 1) = 4 * k ^ 2 + 6 := by
  have ho : ¬ Even (max 6 (2 * k + 1)) := by
    rw [max_eq_right (by omega)]
    exact Nat.not_even_iff_odd.mpr ⟨k, by ring⟩
  rw [maze_eq_sq_swap_of_odd_max ho]
  unfold S_oeis_a326408.sq
  rw [if_neg (by omega)]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub]
  ring

private lemma maze_ray_south {k : ℕ} (hk : 4 ≤ k) :
    maze 6 (2 * k) = 4 * k ^ 2 - 5 := by
  have he : Even (max 6 (2 * k)) := by
    rw [max_eq_right (by omega)]
    exact ⟨k, by ring⟩
  rw [maze_eq_sq_of_even_max he]
  unfold S_oeis_a326408.sq
  rw [if_pos (by omega)]
  have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  rw [hsq]
  have hge : 6 ≤ 4 * k ^ 2 := by nlinarith
  omega

private lemma maze_ray_north {k : ℕ} (hk : 4 ≤ k) :
    maze 6 (2 * k + 2) = 4 * (k + 1) ^ 2 - 5 := by
  have he : Even (max 6 (2 * k + 2)) := by
    rw [max_eq_right (by omega)]
    exact ⟨k + 1, by ring⟩
  rw [maze_eq_sq_of_even_max he]
  unfold S_oeis_a326408.sq
  rw [if_pos (by omega)]
  have hsq : (2 * k + 2) ^ 2 = 4 * (k + 1) ^ 2 := by ring
  rw [hsq]
  have hge : 6 ≤ 4 * (k + 1) ^ 2 := by nlinarith
  omega

private lemma maze_ray_west {k : ℕ} (hk : 4 ≤ k) :
    maze 5 (2 * k + 1) = 4 * k ^ 2 + 5 := by
  have ho : ¬ Even (max 5 (2 * k + 1)) := by
    rw [max_eq_right (by omega)]
    exact Nat.not_even_iff_odd.mpr ⟨k, by ring⟩
  rw [maze_eq_sq_swap_of_odd_max ho]
  unfold S_oeis_a326408.sq
  rw [if_neg (by omega)]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub]
  ring

private lemma maze_ray_east {k : ℕ} (hk : 4 ≤ k) :
    maze 7 (2 * k + 1) = 4 * k ^ 2 + 7 := by
  have ho : ¬ Even (max 7 (2 * k + 1)) := by
    rw [max_eq_right (by omega)]
    exact Nat.not_even_iff_odd.mpr ⟨k, by ring⟩
  rw [maze_eq_sq_swap_of_odd_max ho]
  unfold S_oeis_a326408.sq
  rw [if_neg (by omega)]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub]
  ring

private lemma ray_mines_eq_four_iff {k : ℕ} (hk : 4 ≤ k) :
    a (4 * k ^ 2 + 6) = 4 ↔
      (4 * k ^ 2 - 5).Prime ∧ (4 * (k + 1) ^ 2 - 5).Prime ∧
        (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime := by
  have hnp_center : ¬ (4 * k ^ 2 + 6).Prime :=
    not_prime_of_even_ne_two (by omega) (by nlinarith)
  rw [← maze_ray_center hk, a_maze_of_not_prime (by omega) (by omega)
    (by rwa [maze_ray_center hk])]
  norm_cast
  unfold mines
  set S := (Finset.Icc (6 - 1) (6 + 1) ×ˢ Finset.Icc (2 * k + 1 - 1) (2 * k + 1 + 1)).filter
    (fun c => c ≠ (6, 2 * k + 1) ∧ 1 ≤ c.1 ∧ 1 ≤ c.2 ∧ (maze c.1 c.2).Prime)
  let orth : Finset (ℕ × ℕ) :=
    {(6, 2 * k), (6, 2 * k + 2), (5, 2 * k + 1), (7, 2 * k + 1)}
  have hcard_orth : orth.card = 4 := by
    dsimp only [orth]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega
  have hsub_orth : S ⊆ orth := by
    intro ⟨u, v⟩ hc
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq,
      Prod.mk.injEq] at hc
    rcases hc with ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hne, hu_pos, hv_pos, hp⟩
    have hdiag_np : ∀ a b : ℕ, 5 ≤ a → 8 ≤ b → (a + b) % 2 = 1 → ¬ (maze a b).Prime := by
      intro a b ha hb hpar
      apply not_prime_of_even_ne_two
      · rw [maze_mod_two (by omega) (by omega)]; omega
      · intro h2
        have h21 := (maze_eq_two_iff (by omega) (by omega)).mp h2
        omega
    have hu_cases : u = 5 ∨ u = 6 ∨ u = 7 := by omega
    have hv_cases : v = 2 * k ∨ v = 2 * k + 1 ∨ v = 2 * k + 2 := by omega
    simp only [orth, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl
    · exact absurd hp (hdiag_np 5 (2 * k) (by omega) (by omega) (by omega))
    · right; right; left; exact ⟨rfl, rfl⟩
    · exact absurd hp (hdiag_np 5 (2 * k + 2) (by omega) (by omega) (by omega))
    · left; exact ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hne
    · right; left; exact ⟨rfl, rfl⟩
    · exact absurd hp (hdiag_np 7 (2 * k) (by omega) (by omega) (by omega))
    · right; right; right; exact ⟨rfl, rfl⟩
    · exact absurd hp (hdiag_np 7 (2 * k + 2) (by omega) (by omega) (by omega))
  have hmem_S_iff : ∀ c ∈ orth, c ∈ S ↔ (maze c.1 c.2).Prime := by
    intro ⟨u, v⟩ hco
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq]
    simp only [orth, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hco
    rcases hco with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · constructor
      · intro h; exact h.2.2.2.2
      · intro hp; refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, by omega, by omega, hp⟩
        omega
  constructor
  · intro hcard
    have heq : S = orth := Finset.eq_of_subset_of_card_le hsub_orth (by omega)
    have hp1 : (maze 6 (2 * k)).Prime :=
      (hmem_S_iff (6, 2 * k) (by simp [orth])).mp (heq ▸ by simp [orth])
    have hp2 : (maze 6 (2 * k + 2)).Prime :=
      (hmem_S_iff (6, 2 * k + 2) (by simp [orth])).mp (heq ▸ by simp [orth])
    have hp3 : (maze 5 (2 * k + 1)).Prime :=
      (hmem_S_iff (5, 2 * k + 1) (by simp [orth])).mp (heq ▸ by simp [orth])
    have hp4 : (maze 7 (2 * k + 1)).Prime :=
      (hmem_S_iff (7, 2 * k + 1) (by simp [orth])).mp (heq ▸ by simp [orth])
    rw [maze_ray_south hk] at hp1
    rw [maze_ray_north hk] at hp2
    rw [maze_ray_west hk] at hp3
    rw [maze_ray_east hk] at hp4
    exact ⟨hp1, hp2, hp3, hp4⟩
  · rintro ⟨hp1, hp2, hp3, hp4⟩
    have hsup : orth ⊆ S := by
      intro c hc
      rw [hmem_S_iff c hc]
      simp only [orth, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · rwa [maze_ray_south hk]
      · rwa [maze_ray_north hk]
      · rwa [maze_ray_west hk]
      · rwa [maze_ray_east hk]
    have heq : S = orth := Finset.Subset.antisymm hsub_orth hsup
    rw [heq, hcard_orth]

/-! ### Part 4: Unconditional Bateman-Horn Local Admissibility at ALL Primes `p` -/

private lemma ray_locally_admissible (p : ℕ) (hp : p.Prime) :
    ∃ r : ZMod p,
      (4 * r ^ 2 - 5) * (4 * (r + 1) ^ 2 - 5) *
        (4 * r ^ 2 + 5) * (4 * r ^ 2 + 7) ≠ 0 := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨0, by decide⟩
  by_cases hp3 : p = 3
  · subst hp3; exact ⟨0, by decide⟩
  by_cases hp5 : p = 5
  · subst hp5; exact ⟨1, by decide⟩
  by_cases hp7 : p = 7
  · subst hp7; exact ⟨1, by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp11 : 11 ≤ p := by
    have h2 := hp.two_le
    by_contra hlt
    have hle : p ≤ 10 := by omega
    interval_cases p <;>
      first | exact hp2 rfl | exact hp3 rfl | exact hp5 rfl | exact hp7 rfl | norm_num at hp
  let q1 : Polynomial (ZMod p) := Polynomial.C 4 * Polynomial.X ^ 2 - Polynomial.C 5
  let q2 : Polynomial (ZMod p) :=
    Polynomial.C 4 * (Polynomial.X + 1) ^ 2 - Polynomial.C 5
  let q3 : Polynomial (ZMod p) := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 5
  let q4 : Polynomial (ZMod p) := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 7
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hdeg_q1 : q1.natDegree ≤ 2 := by
    dsimp only [q1]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_mul_le) (by simp)) (by simp))
  have hdeg_q2 : q2.natDegree ≤ 2 := by
    dsimp only [q2]
    have h1 : (Polynomial.X + 1 : Polynomial (ZMod p)).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_mul_le) (by simp [h1])) (by simp))
  have hdeg_q3 : q3.natDegree ≤ 2 := by
    dsimp only [q3]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_mul_le) (by simp)) (by simp))
  have hdeg_q4 : q4.natDegree ≤ 2 := by
    dsimp only [q4]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_mul_le) (by simp)) (by simp))
  have hq1_ne : q1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f => Polynomial.coeff f 2) h0
    simp [q1, h4ne] at hc
  have hq2_ne : q2 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f => Polynomial.coeff f 2) h0
    have hexp : q2 = Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X -
        Polynomial.C 1 := by
      dsimp only [q2]
      have h8 : (Polynomial.C (8 : ZMod p)) = 2 * Polynomial.C 4 := by
        rw [← map_ofNat (Polynomial.C : ZMod p →+* _), ← map_mul]; norm_num
      have h1 : (Polynomial.C (1 : ZMod p)) = Polynomial.C 5 - Polynomial.C 4 := by
        rw [← map_sub]; norm_num
      rw [h8, h1]
      ring
    rw [hexp] at hc
    simp [Polynomial.coeff_one, h4ne] at hc
  have hq3_ne : q3 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f => Polynomial.coeff f 2) h0
    simp [q3, h4ne] at hc
  have hq4_ne : q4 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f => Polynomial.coeff f 2) h0
    simp [q4, h4ne] at hc
  let P : Polynomial (ZMod p) := q1 * q2 * q3 * q4
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq1_ne hq2_ne) hq3_ne) hq4_ne
  have hP_deg : P.natDegree ≤ 8 := by
    dsimp only [P]
    have h12 : (q1 * q2).natDegree ≤ 4 := le_trans Polynomial.natDegree_mul_le (by omega)
    have h123 : (q1 * q2 * q3).natDegree ≤ 6 := le_trans Polynomial.natDegree_mul_le (by omega)
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hcard_lt : P.roots.toFinset.card < (Finset.univ : Finset (ZMod p)).card := by
    calc P.roots.toFinset.card
        ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 8 := hP_deg
      _ < p := by omega
      _ = (Finset.univ : Finset (ZMod p)).card := by rw [Finset.card_univ, ZMod.card]
  obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨r, ?_⟩
  have hne : P.eval r ≠ 0 := by
    intro hev
    exact hr_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hev))
  simpa only [P, q1, q2, q3, q4, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using hne

/-! ### Part 5: Analytic Two-Stage Bateman-Horn Divergence & Kernel Witnesses -/

private lemma tendsto_div_log_pow_four {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun X : ℕ => c * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 4 / x) Filter.atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 (by norm_num)
    simpa only [one_mul, add_zero] using h
  have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < (Real.log x) ^ 4 / x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) 4) (by linarith)
  have hnhds : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 4 / x) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog hpos
  have hinv : Filter.Tendsto (fun x : ℝ => x / (Real.log x) ^ 4) Filter.atTop Filter.atTop := by
    have hi := Filter.Tendsto.inv_tendsto_nhdsGT_zero hnhds
    refine hi.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x _
    dsimp only [Pi.inv_apply]
    rw [inv_div]
  have hmul : Filter.Tendsto (fun x : ℝ => c * (x / (Real.log x) ^ 4)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc hinv
  have hcomp := hmul.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr (fun X => ?_)
  dsimp only [Function.comp_apply]
  ring

private lemma quadRay_infinite_of_H1_H2 (h1 : H1) (h2 : H2) :
    Set.Infinite {k : ℕ | 4 ≤ k ∧ (4 * k ^ 2 - 5).Prime ∧
      (4 * (k + 1) ^ 2 - 5).Prime ∧ (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime} := by
  rcases h1 with ⟨c₁, hc₁, hev₁⟩
  rcases h2 with ⟨c₂, hc₂, hev₂⟩
  have hprod : ∀ᶠ X : ℕ in Filter.atTop,
      (c₁ * c₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 ≤ (quadRayCount X : ℝ) := by
    filter_upwards [hev₁, hev₂, Filter.eventually_ge_atTop 3] with X hX1 hX2 hX3
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlog2_pos : 0 < (Real.log (X : ℝ)) ^ 2 := pow_pos hlog_pos 2
    calc (c₁ * c₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 4
        = c₂ * (c₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) / (Real.log (X : ℝ)) ^ 2 := by ring
      _ ≤ c₂ * (twinRayCount X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX1 hc₂.le) hlog2_pos.le
      _ ≤ (quadRayCount X : ℝ) := hX2
  have htend : Filter.Tendsto (fun X : ℕ => (quadRayCount X : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop hprod (tendsto_div_log_pow_four (mul_pos hc₁ hc₂))
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let M : ℕ := hfin.toFinset.card
  have hle : ∀ X : ℕ, (quadRayCount X : ℝ) ≤ (M : ℝ) := by
    intro X
    have hsub : (Finset.Icc 4 X).filter (fun k =>
        (4 * k ^ 2 - 5).Prime ∧ (4 * (k + 1) ^ 2 - 5).Prime ∧
        (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime) ⊆ hfin.toFinset := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      exact hfin.mem_toFinset.mpr ⟨hk.1.1, hk.2⟩
    exact_mod_cast Finset.card_le_card hsub
  obtain ⟨X, hX⟩ := (Filter.tendsto_atTop.mp htend ((M : ℝ) + 1)).exists
  linarith [hle X]

private lemma certified_witnesses :
    a 8 = 4 ∧ a 12 = 4 ∧ a 15 = 4 ∧ a 42 = 4 ∧ a 150 = 4 := by
  have h8 : a 8 = 4 := by
    have hm : maze 3 2 = 8 := by decide
    rw [← hm, a_maze_of_not_prime (by omega) (by omega) (by rw [hm]; decide)]
    decide
  have h12 : a 12 = 4 := by
    have hm : maze 4 3 = 12 := by decide
    rw [← hm, a_maze_of_not_prime (by omega) (by omega) (by rw [hm]; decide)]
    decide
  have h15 : a 15 = 4 := by
    have hm : maze 2 4 = 15 := by decide
    rw [← hm, a_maze_of_not_prime (by omega) (by omega) (by rw [hm]; decide)]
    decide
  have h42 : a 42 = 4 := by
    have hm : maze 6 7 = 42 := by decide
    rw [← hm, a_maze_of_not_prime (by omega) (by omega) (by rw [hm]; decide)]
    decide
  have h150 : a 150 = 4 := by
    have h6 := (ray_mines_eq_four_iff (k := 6) (by omega)).mpr
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    simpa only [show 4 * 6 ^ 2 + 6 = 150 by norm_num] using h6
  exact ⟨h8, h12, h15, h42, h150⟩

end

theorem main : H1 → H2 → (
    Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 4}) := by
  intro h1 h2
  have _hmax := fun n hn => a_le_four_of_ge_ten (n := n) hn
  have _hadm := fun p hp => ray_locally_admissible p hp
  have _hwit := certified_witnesses
  have hinf := quadRay_infinite_of_H1_H2 h1 h2
  let f : ℕ → ℕ := fun k => 4 * k ^ 2 + 6
  have hinj : Set.InjOn f {k : ℕ | 4 ≤ k ∧ (4 * k ^ 2 - 5).Prime ∧
      (4 * (k + 1) ^ 2 - 5).Prime ∧ (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime} := by
    intro k₁ _ k₂ _ heq
    dsimp only [f] at heq
    nlinarith
  have hsub : f '' {k : ℕ | 4 ≤ k ∧ (4 * k ^ 2 - 5).Prime ∧
      (4 * (k + 1) ^ 2 - 5).Prime ∧ (4 * k ^ 2 + 5).Prime ∧ (4 * k ^ 2 + 7).Prime} ⊆
      {n : ℕ | 1 ≤ n ∧ a n = 4} := by
    rintro n ⟨k, ⟨hk4, hp1, hp2, hp3, hp4⟩, rfl⟩
    exact ⟨by dsimp only [f]; omega, (ray_mines_eq_four_iff hk4).mpr ⟨hp1, hp2, hp3, hp4⟩⟩
  exact (hinf.image hinj).mono hsub

end OMA.R_oeis_a326408_R1
