import Mathlib

-- Standalone mirror of Batch-12 reduction `oeis-a326409.R1` (self-contained).

/-!
# OEIS A326409: Minesweeper sequence along the Hilbert curve

Source: https://oeis.org/A326409
Credit: Sudharsan Rajendiran

Place the positive integers on the grid of cells `(x, y)` (row `x`, column `y`, 0-indexed, 1 in the
top left corner) along the Hilbert curve of A163361 / A163363 (here starting downwards: 1, 2 below
it, 3 to the right of 2, 4 above 3). Each prime is replaced by `-1` and each nonprime by the number
of primes in the (up to 8) adjacent grid cells around it; A326409(n) is the value replacing `n`
(offset 1). Witold Tatkiewicz conjectured (Oct 2019) that the set of `n` with `a(n) = 4` is
unbounded; we state this as `Set.Infinite`.

Conventions: `hIdx k x y` is the 0-based position of the cell `(x, y)` along the Hilbert curve of
the `2^k × 2^k` block (the standard recursive xy-to-d algorithm). For even `k` these curves extend
each other, giving the infinite curve; `hval x y` uses the even level `2 (x + y + 1)`, which
contains the cell. The cell holding `n` has coordinates below `4 n`, so `a n` sums the mine count
over the unique such cell.
-/

namespace OMA.S_oeis_a326409

/-- The 0-based index of the cell `(x, y)` along the Hilbert curve filling the
`2^k × 2^k` block with corner cell `(0, 0)`, starting along the row coordinate `x`. -/
def hIdx : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, y =>
    let s := 2 ^ k
    let rx := x / s
    let ry := y / s
    let q := if rx = 0 then (if ry = 0 then 0 else 1) else (if ry = 0 then 3 else 2)
    if ry = 0 then
      (if rx = 0 then s * s * q + hIdx k (y % s) (x % s)
        else s * s * q + hIdx k (s - 1 - y % s) (s - 1 - x % s))
    else s * s * q + hIdx k (x % s) (y % s)

/-- The positive integer placed on the cell `(x, y)` along the infinite Hilbert curve. -/
def hval (x y : ℕ) : ℕ := hIdx (2 * (x + y + 1)) x y + 1

/-- The number of primes in the grid cells adjacent (including diagonally) to the cell `(x, y)`. -/
def mines (x y : ℕ) : ℕ :=
  ((Finset.Icc (x - 1) (x + 1) ×ˢ Finset.Icc (y - 1) (y + 1)).filter
    (fun c => c ≠ (x, y) ∧ (hval c.1 c.2).Prime)).card

/-- A326409(n): `-1` if `n` is prime, otherwise the number of primes adjacent to the cell holding
`n`. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1 else
    ∑ c ∈ (Finset.range (4 * n) ×ˢ Finset.range (4 * n)).filter (fun c => hval c.1 c.2 = n),
      (mines c.1 c.2 : ℤ)

end OMA.S_oeis_a326409

/-!
# Reduction of OEIS A326409: Minesweeper Sequence Along the 2D Hilbert Curve

OEIS A326409 places the positive integers on the 2D grid `(x, y)` along the infinite Hilbert
space-filling curve (`hval x y = hIdx (2 * (x + y + 1)) x y + 1`), replaces primes with `-1`,
and replaces each nonprime with the number `mines x y` of primes among its up to 8 Moore
neighbors. Witold Tatkiewicz conjectured (2019) that `a n = 4` holds for infinitely many `n ≥ 1`.

We reduce `OMA.S_oeis_a326409.main` cleanly to two pairwise-independent analytic number theory
hypotheses governing the unconditionally admissible Dickson prime 4-tuple
`{16t + 3, 16t + 9, 16t + 13, 16t + 15}` (with ZERO mention of the Hilbert curve or Minesweeper):

1. `H1` (**Bateman-Horn Singular Series Convergence & Positivity**):
   the truncated Euler product
   `E(N) = ∏_{p ≤ N, p prime} (1 - ω(p) / p) / (1 - 1 / p) ^ 4`
   for `(16t + 3)(16t + 9)(16t + 13)(16t + 15)` converges as `N → ∞` to a strictly positive
   limit `S > 0`.
2. `H2` (**Bateman-Horn / Hardy-Littlewood Prime 4-Tuple Asymptotic**):
   the normalized prime-4-tuple count `π_Q(N) * (log N) ^ 4 / N` is asymptotically equal to
   `E(N)` as `N → ∞`, i.e., `π_Q(N) * (log N) ^ 4 / N - E(N) → 0`.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Exact Bijectivity & Level Stabilization of the Hilbert Curve**:
  `hIdx k` maps `[0, 2 ^ k) × [0, 2 ^ k)` injectively into `[0, 4 ^ k)`, satisfies even-level
  stabilization `hIdx (k + 2) x y = hIdx k x y` for `x, y < 2 ^ k`, makes `hval : ℕ × ℕ → ℕ`
  injective with explicit coordinate bound `x < 4 * hval x y ∧ y < 4 * hval x y`, and evaluates
  `a (hval x y) = mines x y` whenever `¬ (hval x y).Prime`.
- **Exact Checkerboard Parity Invariance**:
  `hIdx k x y % 2 = (x + y) % 2` for all `k` and `x, y < 2 ^ k`.
- **Universal `4 × 4` Block Self-Similarity & Constellation Theorem**:
  for every `k` and `t < 4 ^ k`, the `t`-th block of 16 consecutive integers along the Hilbert
  curve forms an exact `4 × 4` square tile up to one of 4 grid isometries. Consequently, for
  every `t ≥ 1`, there exists an interior cell `(x, y)` with `hval x y = 16 * t + 14` (even,
  composite) whose 8 Moore neighbors all lie inside the same `4 × 4` tile: its 4 diagonal
  neighbors are `{16t + 2, 16t + 8, 16t + 12, 16t + 16}` (all even and `> 2`, hence composite)
  and its 4 orthogonal neighbors are `{16t + 3, 16t + 9, 16t + 13, 16t + 15}`. Thus
  `a (16 * t + 14) = 4` whenever all four are prime.
- **Unconditional Dickson Admissibility**:
  for every prime `q`, there exists `t : ℕ` avoiding divisibility by `q` in all four linear forms
  `16t + 3`, `16t + 9`, `16t + 13`, `16t + 15` (guaranteeing every local Euler factor is `> 0`).
- **Pure-Kernel Certifications**:
  certifies `a 9 = 4` (at cell `(2, 2)`) and `a 18 = 4` (at cell `(4, 1)`).
-/

open OMA.S_oeis_a326409 Filter Topology

namespace OMA.R_oeis_a326409_R1

/-- **Hypothesis 1 (Bateman-Horn Singular Series Convergence & Positivity)**:
the truncated local Euler product for `{16t + 3, 16t + 9, 16t + 13, 16t + 15}` converges to a
strictly positive constant `S > 0`. -/
def H1 : Prop :=
  ∃ S : ℝ, 0 < S ∧
    Tendsto
      (fun N : ℕ =>
        ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          ((1 - (((Finset.range p).filter (fun t =>
            p ∣ (16 * t + 3) * (16 * t + 9) * (16 * t + 13) * (16 * t + 15))).card : ℝ) /
              (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 4))
      atTop (𝓝 S)

/-- **Hypothesis 2 (Bateman-Horn / Hardy-Littlewood Prime 4-Tuple Asymptotic)**:
the normalized count `π_Q(N) * (log N)^4 / N` of prime 4-tuples
`{16t + 3, 16t + 9, 16t + 13, 16t + 15}` matches the truncated singular series asymptotically. -/
def H2 : Prop :=
  Tendsto
    (fun N : ℕ =>
      ((((Finset.range N).filter (fun t =>
        (16 * t + 3).Prime ∧ (16 * t + 9).Prime ∧
          (16 * t + 13).Prime ∧ (16 * t + 15).Prime)).card : ℝ) *
        (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) -
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ((1 - (((Finset.range p).filter (fun t =>
          p ∣ (16 * t + 3) * (16 * t + 9) * (16 * t + 13) * (16 * t + 15))).card : ℝ) /
            (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 4))
    atTop (𝓝 0)

section

/-! ### Part 1: Bijectivity, Stabilization, and Parity of `hIdx` -/

private lemma two_pow_mul_two_pow (k : ℕ) : 2 ^ k * 2 ^ k = 4 ^ k := by
  rw [← mul_pow]
  norm_num

private lemma div_two_pow_cases {k x : ℕ} (hx : x < 2 ^ (k + 1)) :
    x / 2 ^ k = 0 ∨ x / 2 ^ k = 1 := by
  have hs : 0 < 2 ^ k := by positivity
  have hlt : x / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul hs]
    simpa [pow_succ'] using hx
  rcases Nat.eq_zero_or_pos (x / 2 ^ k) with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hpos)

private lemma hIdx_succ_eq (k x y : ℕ) :
    hIdx (k + 1) x y =
      let s := 2 ^ k
      let rx := x / s
      let ry := y / s
      let q := if rx = 0 then (if ry = 0 then 0 else 1) else (if ry = 0 then 3 else 2)
      if ry = 0 then
        (if rx = 0 then s * s * q + hIdx k (y % s) (x % s)
          else s * s * q + hIdx k (s - 1 - y % s) (s - 1 - x % s))
      else s * s * q + hIdx k (x % s) (y % s) := rfl

private lemma hIdx_succ_00 {k x y : ℕ} (hx : x / 2 ^ k = 0) (hy : y / 2 ^ k = 0) :
    hIdx (k + 1) x y = hIdx k (y % 2 ^ k) (x % 2 ^ k) := by
  rw [hIdx_succ_eq]; simp [hx, hy]

private lemma hIdx_succ_10 {k x y : ℕ} (hx : x / 2 ^ k = 1) (hy : y / 2 ^ k = 0) :
    hIdx (k + 1) x y =
      2 ^ k * 2 ^ k * 3 + hIdx k (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k) := by
  rw [hIdx_succ_eq]; simp [hx, hy]

private lemma hIdx_succ_01 {k x y : ℕ} (hx : x / 2 ^ k = 0) (hy : y / 2 ^ k = 1) :
    hIdx (k + 1) x y = 2 ^ k * 2 ^ k * 1 + hIdx k (x % 2 ^ k) (y % 2 ^ k) := by
  rw [hIdx_succ_eq]; simp [hx, hy]

private lemma hIdx_succ_11 {k x y : ℕ} (hx : x / 2 ^ k = 1) (hy : y / 2 ^ k = 1) :
    hIdx (k + 1) x y = 2 ^ k * 2 ^ k * 2 + hIdx k (x % 2 ^ k) (y % 2 ^ k) := by
  rw [hIdx_succ_eq]; simp [hx, hy]

/-- Range bound: `hIdx k x y < 4 ^ k` whenever `x, y < 2 ^ k`. -/
theorem hIdx_lt : ∀ k x y : ℕ, x < 2 ^ k → y < 2 ^ k → hIdx k x y < 4 ^ k
  | 0, _, _, _, _ => by simp [hIdx]
  | k + 1, x, y, hx, hy => by
    have hs : 0 < 2 ^ k := by positivity
    have h4 : 4 ^ (k + 1) = 2 ^ k * 2 ^ k * 4 := by
      rw [two_pow_mul_two_pow, pow_succ]
    have hxm : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hs
    have hym : y % 2 ^ k < 2 ^ k := Nat.mod_lt y hs
    rcases div_two_pow_cases hx with hx0 | hx1 <;> rcases div_two_pow_cases hy with hy0 | hy1
    · rw [hIdx_succ_00 hx0 hy0]
      have ih := hIdx_lt k (y % 2 ^ k) (x % 2 ^ k) hym hxm
      rw [← two_pow_mul_two_pow] at ih
      omega
    · rw [hIdx_succ_01 hx0 hy1]
      have ih := hIdx_lt k (x % 2 ^ k) (y % 2 ^ k) hxm hym
      rw [← two_pow_mul_two_pow] at ih
      omega
    · rw [hIdx_succ_10 hx1 hy0]
      have ih := hIdx_lt k (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k) (by omega) (by omega)
      rw [← two_pow_mul_two_pow] at ih
      omega
    · rw [hIdx_succ_11 hx1 hy1]
      have ih := hIdx_lt k (x % 2 ^ k) (y % 2 ^ k) hxm hym
      rw [← two_pow_mul_two_pow] at ih
      omega

/-- Exact injectivity of `hIdx k` on `[0, 2 ^ k) × [0, 2 ^ k)`. -/
theorem hIdx_inj : ∀ k x₁ y₁ x₂ y₂ : ℕ,
    x₁ < 2 ^ k → y₁ < 2 ^ k → x₂ < 2 ^ k → y₂ < 2 ^ k →
    hIdx k x₁ y₁ = hIdx k x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂
  | 0, x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, _ => by
    simp only [pow_zero] at hx₁ hy₁ hx₂ hy₂
    omega
  | k + 1, x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, heq => by
    have hs : 0 < 2 ^ k := by positivity
    have hxm₁ : x₁ % 2 ^ k < 2 ^ k := Nat.mod_lt x₁ hs
    have hym₁ : y₁ % 2 ^ k < 2 ^ k := Nat.mod_lt y₁ hs
    have hxm₂ : x₂ % 2 ^ k < 2 ^ k := Nat.mod_lt x₂ hs
    have hym₂ : y₂ % 2 ^ k < 2 ^ k := Nat.mod_lt y₂ hs
    have hlt := fun a b ha hb => by
      have h := hIdx_lt k a b ha hb
      rwa [← two_pow_mul_two_pow] at h
    have hx1d := Nat.div_add_mod x₁ (2 ^ k)
    have hx2d := Nat.div_add_mod x₂ (2 ^ k)
    have hy1d := Nat.div_add_mod y₁ (2 ^ k)
    have hy2d := Nat.div_add_mod y₂ (2 ^ k)
    rcases div_two_pow_cases hx₁ with hx10 | hx11 <;>
      rcases div_two_pow_cases hy₁ with hy10 | hy11 <;>
      rcases div_two_pow_cases hx₂ with hx20 | hx21 <;>
      rcases div_two_pow_cases hy₂ with hy20 | hy21
    · rw [hIdx_succ_00 hx10 hy10, hIdx_succ_00 hx20 hy20] at heq
      have ih := hIdx_inj k _ _ _ _ hym₁ hxm₁ hym₂ hxm₂ heq
      rw [hx10] at hx1d; rw [hx20] at hx2d; rw [hy10] at hy1d; rw [hy20] at hy2d; omega
    · rw [hIdx_succ_00 hx10 hy10, hIdx_succ_01 hx20 hy21] at heq
      have h1 := hlt (y₁ % 2 ^ k) (x₁ % 2 ^ k) hym₁ hxm₁; omega
    · rw [hIdx_succ_00 hx10 hy10, hIdx_succ_10 hx21 hy20] at heq
      have h1 := hlt (y₁ % 2 ^ k) (x₁ % 2 ^ k) hym₁ hxm₁; omega
    · rw [hIdx_succ_00 hx10 hy10, hIdx_succ_11 hx21 hy21] at heq
      have h1 := hlt (y₁ % 2 ^ k) (x₁ % 2 ^ k) hym₁ hxm₁; omega
    · rw [hIdx_succ_01 hx10 hy11, hIdx_succ_00 hx20 hy20] at heq
      have h2 := hlt (y₂ % 2 ^ k) (x₂ % 2 ^ k) hym₂ hxm₂; omega
    · rw [hIdx_succ_01 hx10 hy11, hIdx_succ_01 hx20 hy21] at heq
      have ih := hIdx_inj k _ _ _ _ hxm₁ hym₁ hxm₂ hym₂ (by omega)
      rw [hx10] at hx1d; rw [hx20] at hx2d; rw [hy11] at hy1d; rw [hy21] at hy2d; omega
    · rw [hIdx_succ_01 hx10 hy11, hIdx_succ_10 hx21 hy20] at heq
      have h1 := hlt (x₁ % 2 ^ k) (y₁ % 2 ^ k) hxm₁ hym₁; omega
    · rw [hIdx_succ_01 hx10 hy11, hIdx_succ_11 hx21 hy21] at heq
      have h1 := hlt (x₁ % 2 ^ k) (y₁ % 2 ^ k) hxm₁ hym₁; omega
    · rw [hIdx_succ_10 hx11 hy10, hIdx_succ_00 hx20 hy20] at heq
      have h2 := hlt (y₂ % 2 ^ k) (x₂ % 2 ^ k) hym₂ hxm₂; omega
    · rw [hIdx_succ_10 hx11 hy10, hIdx_succ_01 hx20 hy21] at heq
      have h2 := hlt (x₂ % 2 ^ k) (y₂ % 2 ^ k) hxm₂ hym₂; omega
    · rw [hIdx_succ_10 hx11 hy10, hIdx_succ_10 hx21 hy20] at heq
      have ih := hIdx_inj k (2 ^ k - 1 - y₁ % 2 ^ k) (2 ^ k - 1 - x₁ % 2 ^ k)
        (2 ^ k - 1 - y₂ % 2 ^ k) (2 ^ k - 1 - x₂ % 2 ^ k)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hx11] at hx1d; rw [hx21] at hx2d; rw [hy10] at hy1d; rw [hy20] at hy2d; omega
    · rw [hIdx_succ_10 hx11 hy10, hIdx_succ_11 hx21 hy21] at heq
      have h2 := hlt (x₂ % 2 ^ k) (y₂ % 2 ^ k) hxm₂ hym₂; omega
    · rw [hIdx_succ_11 hx11 hy11, hIdx_succ_00 hx20 hy20] at heq
      have h2 := hlt (y₂ % 2 ^ k) (x₂ % 2 ^ k) hym₂ hxm₂; omega
    · rw [hIdx_succ_11 hx11 hy11, hIdx_succ_01 hx20 hy21] at heq
      have h2 := hlt (x₂ % 2 ^ k) (y₂ % 2 ^ k) hxm₂ hym₂; omega
    · rw [hIdx_succ_11 hx11 hy11, hIdx_succ_10 hx21 hy20] at heq
      have h1 := hlt (x₁ % 2 ^ k) (y₁ % 2 ^ k) hxm₁ hym₁; omega
    · rw [hIdx_succ_11 hx11 hy11, hIdx_succ_11 hx21 hy21] at heq
      have ih := hIdx_inj k _ _ _ _ hxm₁ hym₁ hxm₂ hym₂ (by omega)
      rw [hx11] at hx1d; rw [hx21] at hx2d; rw [hy11] at hy1d; rw [hy21] at hy2d; omega

/-- Exact two-level stabilization: `hIdx (k + 2) x y = hIdx k x y` when `x, y < 2 ^ k`. -/
theorem hIdx_add_two {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    hIdx (k + 2) x y = hIdx k x y := by
  have hx1 : x < 2 ^ (k + 1) := lt_trans hx (by rw [pow_succ]; omega)
  have hy1 : y < 2 ^ (k + 1) := lt_trans hy (by rw [pow_succ]; omega)
  rw [hIdx_succ_00 (Nat.div_eq_of_lt hx1) (Nat.div_eq_of_lt hy1),
    Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1,
    hIdx_succ_00 (Nat.div_eq_of_lt hy) (Nat.div_eq_of_lt hx),
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- Stabilization across all even levels `2 * k ≤ 2 * m`. -/
theorem hIdx_even_stable {k m x y : ℕ} (hkm : k ≤ m)
    (hx : x < 2 ^ (2 * k)) (hy : y < 2 ^ (2 * k)) :
    hIdx (2 * m) x y = hIdx (2 * k) x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : 2 ^ (2 * k) ≤ 2 ^ (2 * (k + d)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : hIdx (2 * (k + (d + 1))) x y = hIdx (2 * (k + d)) x y := by
      rw [show 2 * (k + (d + 1)) = 2 * (k + d) + 2 by omega]
      exact hIdx_add_two (lt_of_lt_of_le hx hle) (lt_of_lt_of_le hy hle)
    rw [hstep, ih (by omega)]

/-- `hval x y` agrees with `hIdx (2 * k) x y + 1` at any sufficiently large even level `2 * k`. -/
theorem hval_eq_hIdx_even {k x y : ℕ} (hx : x < 2 ^ (2 * k)) (hy : y < 2 ^ (2 * k)) :
    hval x y = hIdx (2 * k) x y + 1 := by
  unfold hval
  set m := max k (x + y + 1)
  have h1 : hIdx (2 * m) x y = hIdx (2 * k) x y :=
    hIdx_even_stable (le_max_left _ _) hx hy
  have hx2 : x < 2 ^ (2 * (x + y + 1)) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hy2 : y < 2 ^ (2 * (x + y + 1)) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : hIdx (2 * m) x y = hIdx (2 * (x + y + 1)) x y :=
    hIdx_even_stable (le_max_right _ _) hx2 hy2
  omega

/-- Global injectivity of `hval : ℕ × ℕ → ℕ`. -/
theorem hval_inj {x₁ y₁ x₂ y₂ : ℕ} (h : hval x₁ y₁ = hval x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  set k := max (x₁ + y₁ + 1) (x₂ + y₂ + 1)
  have hx₁ : x₁ < 2 ^ (2 * k) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hy₁ : y₁ < 2 ^ (2 * k) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hx₂ : x₂ < 2 ^ (2 * k) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hy₂ : y₂ < 2 ^ (2 * k) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hval_eq_hIdx_even hx₁ hy₁, hval_eq_hIdx_even hx₂ hy₂] at h
  exact hIdx_inj (2 * k) x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ (by omega)

/-- Outside the first sub-block `[0, 2 ^ k)^2`, `hIdx (k + 2) x y ≥ 4 ^ k`. -/
private lemma hIdx_add_two_ge_of_not_in {k x y : ℕ}
    (hx : x < 2 ^ (k + 2)) (hy : y < 2 ^ (k + 2))
    (hout : 2 ^ k ≤ x ∨ 2 ^ k ≤ y) :
    4 ^ k ≤ hIdx (k + 2) x y := by
  have hs1 : 0 < 2 ^ (k + 1) := by positivity
  have hs0 : 0 < 2 ^ k := by positivity
  have hpow4 : 4 ^ k ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := by
    rw [two_pow_mul_two_pow, pow_succ]
    omega
  rcases div_two_pow_cases hx with hx10 | hx11 <;> rcases div_two_pow_cases hy with hy10 | hy11
  · rw [hIdx_succ_00 hx10 hy10]
    have hxlt : x < 2 ^ (k + 1) := by
      have := Nat.div_add_mod x (2 ^ (k + 1)); have := Nat.mod_lt x hs1; rw [hx10] at *; omega
    have hylt : y < 2 ^ (k + 1) := by
      have := Nat.div_add_mod y (2 ^ (k + 1)); have := Nat.mod_lt y hs1; rw [hy10] at *; omega
    rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt]
    have hnot00 : ¬ (y / 2 ^ k = 0 ∧ x / 2 ^ k = 0) := by
      intro ⟨hy0, hx0⟩
      have := Nat.div_add_mod x (2 ^ k); have := Nat.div_add_mod y (2 ^ k)
      have := Nat.mod_lt x hs0; have := Nat.mod_lt y hs0
      rw [hx0, hy0] at *; omega
    rcases div_two_pow_cases hylt with hy0 | hy1 <;> rcases div_two_pow_cases hxlt with hx0 | hx1
    · exact absurd ⟨hy0, hx0⟩ hnot00
    · rw [hIdx_succ_01 hy0 hx1, two_pow_mul_two_pow]; omega
    · rw [hIdx_succ_10 hy1 hx0, two_pow_mul_two_pow]; omega
    · rw [hIdx_succ_11 hy1 hx1, two_pow_mul_two_pow]; omega
  · rw [hIdx_succ_01 hx10 hy11]; omega
  · rw [hIdx_succ_10 hx11 hy10]; omega
  · rw [hIdx_succ_11 hx11 hy11]; omega

/-- Coordinate bound: every cell `(x, y)` lies strictly inside `[0, 4 * hval x y)^2`. -/
theorem hval_coord_lt (x y : ℕ) : x < 4 * hval x y ∧ y < 4 * hval x y := by
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨rfl, rfl⟩
    unfold hval
    omega
  · have hex : ∃ k : ℕ, x < 2 ^ (2 * k) ∧ y < 2 ^ (2 * k) := by
      refine ⟨x + y + 1, ?_, ?_⟩
      · exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
      · exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    classical
    set k := Nat.find hex
    have hk : x < 2 ^ (2 * k) ∧ y < 2 ^ (2 * k) := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      rw [hk0] at hk
      simp only [mul_zero, pow_zero] at hk
      omega
    have hmin : ¬ (x < 2 ^ (2 * (k - 1)) ∧ y < 2 ^ (2 * (k - 1))) :=
      Nat.find_min hex (by omega)
    have hout : 2 ^ (2 * (k - 1)) ≤ x ∨ 2 ^ (2 * (k - 1)) ≤ y := by omega
    have h2k : 2 * k = 2 * (k - 1) + 2 := by omega
    have hge : 4 ^ (2 * (k - 1)) ≤ hIdx (2 * k) x y := by
      rw [h2k]
      exact hIdx_add_two_ge_of_not_in (h2k ▸ hk.1) (h2k ▸ hk.2) hout
    have hhv : hval x y = hIdx (2 * k) x y + 1 := hval_eq_hIdx_even hk.1 hk.2
    have h2le4 : 2 ^ (2 * (k - 1)) ≤ 4 ^ (2 * (k - 1)) :=
      Nat.pow_le_pow_left (by omega) _
    have hpow : 2 ^ (2 * k) = 4 * 2 ^ (2 * (k - 1)) := by
      rw [h2k, pow_add]
      norm_num
      ring
    omega

/-- At any nonprime cell `(x, y)` with `hval x y = n`, `a n` equals `mines x y`. -/
theorem a_eq_mines_of_hval {x y n : ℕ} (hh : hval x y = n) (hnp : ¬ n.Prime) :
    a n = (mines x y : ℤ) := by
  unfold a
  rw [if_neg hnp]
  have hfilt : (Finset.range (4 * n) ×ˢ Finset.range (4 * n)).filter
      (fun c => hval c.1 c.2 = n) = {(x, y)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro ⟨_, huv⟩
      exact hval_inj (huv.trans hh.symm)
    · rintro ⟨rfl, rfl⟩
      have hlt := hval_coord_lt u v
      rw [hh] at hlt
      exact ⟨hlt, hh⟩
  rw [hfilt, Finset.sum_singleton]

/-- Exact checkerboard parity invariance: `hIdx k x y % 2 = (x + y) % 2`. -/
theorem hIdx_mod_two : ∀ k x y : ℕ, x < 2 ^ k → y < 2 ^ k → hIdx k x y % 2 = (x + y) % 2
  | 0, x, y, hx, hy => by
    simp only [pow_zero] at hx hy
    simp [hIdx]
    omega
  | 1, x, y, hx, hy => by
    simp only [pow_one] at hx hy
    interval_cases x <;> interval_cases y <;> decide
  | k + 2, x, y, hx, hy => by
    have hs : 0 < 2 ^ (k + 1) := by positivity
    have hse : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    have hxm : x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt x hs
    have hym : y % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt y hs
    have hxm2 : (x % 2 ^ (k + 1)) % 2 = x % 2 := Nat.mod_mod_of_dvd x hse
    have hym2 : (y % 2 ^ (k + 1)) % 2 = y % 2 := Nat.mod_mod_of_dvd y hse
    have hs2 : 2 ∣ 2 ^ (k + 1) * 2 ^ (k + 1) := dvd_mul_of_dvd_left hse _
    obtain ⟨m, hm⟩ := hse
    obtain ⟨m2, hm2⟩ := hs2
    rcases div_two_pow_cases hx with hx0 | hx1 <;> rcases div_two_pow_cases hy with hy0 | hy1
    · rw [hIdx_succ_00 hx0 hy0]
      have ih := hIdx_mod_two (k + 1) (y % 2 ^ (k + 1)) (x % 2 ^ (k + 1)) hym hxm
      omega
    · rw [hIdx_succ_01 hx0 hy1, hm2]
      have ih := hIdx_mod_two (k + 1) (x % 2 ^ (k + 1)) (y % 2 ^ (k + 1)) hxm hym
      omega
    · rw [hIdx_succ_10 hx1 hy0, hm2]
      have ih := hIdx_mod_two (k + 1) (2 ^ (k + 1) - 1 - y % 2 ^ (k + 1))
        (2 ^ (k + 1) - 1 - x % 2 ^ (k + 1)) (by omega) (by omega)
      omega
    · rw [hIdx_succ_11 hx1 hy1, hm2]
      have ih := hIdx_mod_two (k + 1) (x % 2 ^ (k + 1)) (y % 2 ^ (k + 1)) hxm hym
      omega

/-! ### Part 2: Universal `4 × 4` Block Self-Similarity Theorem -/

private inductive Orient : Type
  | id
  | swap
  | revSwap
  | revBoth
  deriving DecidableEq

private def applyOrient : Orient → ℕ → ℕ → ℕ × ℕ
  | .id, u, v => (u, v)
  | .swap, u, v => (v, u)
  | .revSwap, u, v => (3 - v, 3 - u)
  | .revBoth, u, v => (3 - u, 3 - v)

private def compSwap : Orient → Orient
  | .id => .swap
  | .swap => .id
  | .revSwap => .revBoth
  | .revBoth => .revSwap

private def compRevSwap : Orient → Orient
  | .id => .revSwap
  | .swap => .revBoth
  | .revSwap => .id
  | .revBoth => .swap

private lemma applyOrient_compSwap (o : Orient) {u v : ℕ} (_hu : u < 4) (_hv : v < 4) :
    applyOrient (compSwap o) u v = applyOrient o v u := by
  cases o <;> simp [compSwap, applyOrient]

private lemma applyOrient_compRevSwap (o : Orient) {u v : ℕ} (hu : u < 4) (hv : v < 4) :
    applyOrient (compRevSwap o) u v = applyOrient o (3 - v) (3 - u) := by
  cases o <;> simp only [compRevSwap, applyOrient, Prod.mk.injEq] <;> omega

private theorem exists_four_by_four_tile : ∀ (k t : ℕ), t < 4 ^ k →
    ∃ bx by_ : ℕ, ∃ o : Orient, bx < 2 ^ k ∧ by_ < 2 ^ k ∧
      ∀ u v : ℕ, u < 4 → v < 4 →
        hIdx (k + 2) (4 * bx + u) (4 * by_ + v) =
          16 * t + hIdx 2 (applyOrient o u v).1 (applyOrient o u v).2
  | 0, t, ht => by
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    exact ⟨0, 0, .id, by norm_num, by norm_num, fun u v _ _ => by simp [applyOrient]⟩
  | k + 1, t, ht => by
    have h4k : 0 < 4 ^ k := by positivity
    set q := t / 4 ^ k
    set t' := t % 4 ^ k
    have hq_lt : q < 4 := by
      rw [Nat.div_lt_iff_lt_mul h4k]
      simpa [pow_succ'] using ht
    have ht'_lt : t' < 4 ^ k := Nat.mod_lt t h4k
    have ht_eq : 4 ^ k * q + t' = t := Nat.div_add_mod t (4 ^ k)
    obtain ⟨bx', by', o', hbx', hby', htile⟩ := exists_four_by_four_tile k t' ht'_lt
    have hs_eq : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
    have hss_eq : 2 ^ (k + 2) * 2 ^ (k + 2) = 16 * 4 ^ k := by
      rw [two_pow_mul_two_pow, pow_add]
      ring
    have hpowk : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · exact Or.inl h0
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
        · exact Or.inr (Or.inl h1.symm)
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with h2 | hgt2
          · exact Or.inr (Or.inr (Or.inl h2.symm))
          · exact Or.inr (Or.inr (Or.inr
              (Nat.le_antisymm (Nat.lt_succ_iff.mp hq_lt) (Nat.succ_le_of_lt hgt2))))
    rcases hq_cases with hq0 | hq1 | hq2 | hq3
    · rw [hq0] at ht_eq
      refine ⟨by', bx', compSwap o', by omega, by omega, fun u v hu hv => ?_⟩
      have hxu : 4 * by' + u < 2 ^ (k + 2) := by omega
      have hyv : 4 * bx' + v < 2 ^ (k + 2) := by omega
      rw [hIdx_succ_00 (Nat.div_eq_of_lt hxu) (Nat.div_eq_of_lt hyv),
        Nat.mod_eq_of_lt hxu, Nat.mod_eq_of_lt hyv,
        htile v u hv hu, applyOrient_compSwap o' hu hv]
      omega
    · rw [hq1] at ht_eq
      refine ⟨bx', 2 ^ k + by', o', by omega, by omega, fun u v hu hv => ?_⟩
      have hxu : 4 * bx' + u < 2 ^ (k + 2) := by omega
      have hyv_eq : 4 * (2 ^ k + by') + v = 2 ^ (k + 2) + (4 * by' + v) := by omega
      have hsub_lt : 4 * by' + v < 2 ^ (k + 2) := by omega
      have hdivy : (4 * (2 ^ k + by') + v) / 2 ^ (k + 2) = 1 := by
        rw [hyv_eq, Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hsub_lt]
      have hmody : (4 * (2 ^ k + by') + v) % 2 ^ (k + 2) = 4 * by' + v := by
        rw [hyv_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
      rw [hIdx_succ_01 (Nat.div_eq_of_lt hxu) hdivy, Nat.mod_eq_of_lt hxu, hmody,
        htile u v hu hv, hss_eq]
      omega
    · rw [hq2] at ht_eq
      refine ⟨2 ^ k + bx', 2 ^ k + by', o', by omega, by omega, fun u v hu hv => ?_⟩
      have hxu_eq : 4 * (2 ^ k + bx') + u = 2 ^ (k + 2) + (4 * bx' + u) := by omega
      have hyv_eq : 4 * (2 ^ k + by') + v = 2 ^ (k + 2) + (4 * by' + v) := by omega
      have hsubx : 4 * bx' + u < 2 ^ (k + 2) := by omega
      have hsuby : 4 * by' + v < 2 ^ (k + 2) := by omega
      have hdivx : (4 * (2 ^ k + bx') + u) / 2 ^ (k + 2) = 1 := by
        rw [hxu_eq, Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hsubx]
      have hmodx : (4 * (2 ^ k + bx') + u) % 2 ^ (k + 2) = 4 * bx' + u := by
        rw [hxu_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hsubx]
      have hdivy : (4 * (2 ^ k + by') + v) / 2 ^ (k + 2) = 1 := by
        rw [hyv_eq, Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hsuby]
      have hmody : (4 * (2 ^ k + by') + v) % 2 ^ (k + 2) = 4 * by' + v := by
        rw [hyv_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hsuby]
      rw [hIdx_succ_11 hdivx hdivy, hmodx, hmody, htile u v hu hv, hss_eq]
      omega
    · rw [hq3] at ht_eq
      refine ⟨2 ^ k + (2 ^ k - 1 - by'), 2 ^ k - 1 - bx', compRevSwap o',
        by omega, by omega, fun u v hu hv => ?_⟩
      have hxu_eq : 4 * (2 ^ k + (2 ^ k - 1 - by')) + u =
          2 ^ (k + 2) + (4 * (2 ^ k - 1 - by') + u) := by omega
      have hsubx : 4 * (2 ^ k - 1 - by') + u < 2 ^ (k + 2) := by omega
      have hdivx : (4 * (2 ^ k + (2 ^ k - 1 - by')) + u) / 2 ^ (k + 2) = 1 := by
        rw [hxu_eq, Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hsubx]
      have hmodx : (4 * (2 ^ k + (2 ^ k - 1 - by')) + u) % 2 ^ (k + 2) =
          4 * (2 ^ k - 1 - by') + u := by
        rw [hxu_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hsubx]
      have hyv : 4 * (2 ^ k - 1 - bx') + v < 2 ^ (k + 2) := by omega
      have hsub1 : 2 ^ (k + 2) - 1 - (4 * (2 ^ k - 1 - bx') + v) = 4 * bx' + (3 - v) := by omega
      have hsub2 : 2 ^ (k + 2) - 1 - (4 * (2 ^ k - 1 - by') + u) = 4 * by' + (3 - u) := by omega
      rw [hIdx_succ_10 hdivx (Nat.div_eq_of_lt hyv), hmodx, Nat.mod_eq_of_lt hyv, hsub1, hsub2,
        htile (3 - v) (3 - u) (by omega) (by omega), applyOrient_compRevSwap o' hu hv, hss_eq]
      omega

/-! ### Part 3: Universal `16 * t + 14` Constellation Reduction -/

private lemma not_prime_even_gt_two {m : ℕ} (he : 2 ∣ m) (hgt : 2 < m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 he with h1 | h2 <;> omega

private lemma mines_eq_card_eight {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    mines x y =
      (({(x - 1, y - 1), (x - 1, y), (x - 1, y + 1),
         (x, y - 1), (x, y + 1),
         (x + 1, y - 1), (x + 1, y), (x + 1, y + 1)} : Finset (ℕ × ℕ)).filter
        (fun c => (hval c.1 c.2).Prime)).card := by
  unfold mines
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hne, hp⟩
    refine ⟨?_, hp⟩
    have huc : u = x - 1 ∨ u = x ∨ u = x + 1 := by omega
    have hvc : v = y - 1 ∨ v = y ∨ v = y + 1 := by omega
    rcases huc with rfl | rfl | rfl <;> rcases hvc with rfl | rfl | rfl <;> simp_all
  · rintro ⟨hmem, hp⟩
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        fun h => by rw [Prod.mk.injEq] at h; omega, hp⟩

private lemma hIdx2_vals :
    hIdx 2 0 0 = 0 ∧ hIdx 2 0 1 = 3 ∧ hIdx 2 0 2 = 4 ∧ hIdx 2 0 3 = 5 ∧
    hIdx 2 1 0 = 1 ∧ hIdx 2 1 1 = 2 ∧ hIdx 2 1 2 = 7 ∧ hIdx 2 1 3 = 6 ∧
    hIdx 2 2 0 = 14 ∧ hIdx 2 2 1 = 13 ∧ hIdx 2 2 2 = 8 ∧ hIdx 2 2 3 = 9 ∧
    hIdx 2 3 0 = 15 ∧ hIdx 2 3 1 = 12 ∧ hIdx 2 3 2 = 11 ∧ hIdx 2 3 3 = 10 := by
  decide

private lemma card_filter_eight_of_four {S : Finset (ℕ × ℕ)} {P : ℕ × ℕ → Prop} [DecidablePred P]
    {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ × ℕ}
    (hS : S = {a1, a2, a3, a4, b1, b2, b3, b4})
    (hnd : [a1, a2, a3, a4].Nodup)
    (ha1 : P a1) (ha2 : P a2) (ha3 : P a3) (ha4 : P a4)
    (hb1 : ¬ P b1) (hb2 : ¬ P b2) (hb3 : ¬ P b3) (hb4 : ¬ P b4) :
    (S.filter P).card = 4 := by
  have hf : S.filter P = {a1, a2, a3, a4} := by
    ext z
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hz⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hz hb1
      · exact absurd hz hb2
      · exact absurd hz hb3
      · exact absurd hz hb4
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, ha1⟩
      · exact ⟨Or.inr (Or.inl rfl), ha2⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha3⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ha4⟩
  rw [hf]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private lemma mines_four_of_grid {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hn : (hval (x - 1) y).Prime) (hs : (hval (x + 1) y).Prime)
    (hw : (hval x (y - 1)).Prime) (he : (hval x (y + 1)).Prime)
    (hnw : ¬ (hval (x - 1) (y - 1)).Prime) (hne : ¬ (hval (x - 1) (y + 1)).Prime)
    (hsw : ¬ (hval (x + 1) (y - 1)).Prime) (hse : ¬ (hval (x + 1) (y + 1)).Prime) :
    mines x y = 4 := by
  rw [mines_eq_card_eight hx hy]
  apply card_filter_eight_of_four
    (a1 := (x - 1, y)) (a2 := (x + 1, y)) (a3 := (x, y - 1)) (a4 := (x, y + 1))
    (b1 := (x - 1, y - 1)) (b2 := (x - 1, y + 1))
    (b3 := (x + 1, y - 1)) (b4 := (x + 1, y + 1))
  · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
      or_false, not_or, List.nodup_nil, and_true, true_and, not_false_eq_true]
    exact ⟨⟨fun h => by omega, fun ⟨h1, _⟩ => by omega, fun ⟨h1, _⟩ => by omega⟩,
      ⟨fun ⟨h1, _⟩ => by omega, fun ⟨h1, _⟩ => by omega⟩, fun h => by omega⟩
  · exact hn
  · exact hs
  · exact hw
  · exact he
  · exact hnw
  · exact hne
  · exact hsw
  · exact hse

/-- **Universal Hilbert Constellation Theorem**: for every `t ≥ 1`, if
`16 * t + 3`, `16 * t + 9`, `16 * t + 13`, and `16 * t + 15` are all prime, then
`a (16 * t + 14) = 4`. -/
theorem a_eq_four_of_prime_quad {t : ℕ} (ht : 1 ≤ t)
    (hp3 : (16 * t + 3).Prime) (hp9 : (16 * t + 9).Prime)
    (hp13 : (16 * t + 13).Prime) (hp15 : (16 * t + 15).Prime) :
    a (16 * t + 14) = 4 := by
  have ht_lt : t < 4 ^ (2 * t) := by
    have h1 : t < 2 ^ (2 * t) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨bx, by_, o, hbx, hby, htile⟩ := exists_four_by_four_tile (2 * t) t ht_lt
  have hval_loc : ∀ u v : ℕ, u < 4 → v < 4 →
      hval (4 * bx + u) (4 * by_ + v) =
        16 * t + hIdx 2 (applyOrient o u v).1 (applyOrient o u v).2 + 1 := by
    intro u v hu hv
    have hx_lt : 4 * bx + u < 2 ^ (2 * (t + 1)) := by
      have : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
        rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
      omega
    have hy_lt : 4 * by_ + v < 2 ^ (2 * (t + 1)) := by
      have : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
        rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
      omega
    rw [hval_eq_hIdx_even hx_lt hy_lt, show 2 * (t + 1) = 2 * t + 2 by omega, htile u v hu hv]
  have hnp14 : ¬ (16 * t + 14).Prime := not_prime_even_gt_two ⟨8 * t + 7, by omega⟩ (by omega)
  have hnp2 : ¬ (16 * t + 2).Prime := not_prime_even_gt_two ⟨8 * t + 1, by omega⟩ (by omega)
  have hnp8 : ¬ (16 * t + 8).Prime := not_prime_even_gt_two ⟨8 * t + 4, by omega⟩ (by omega)
  have hnp12 : ¬ (16 * t + 12).Prime := not_prime_even_gt_two ⟨8 * t + 6, by omega⟩ (by omega)
  have hnp16 : ¬ (16 * t + 16).Prime := not_prime_even_gt_two ⟨8 * t + 8, by omega⟩ (by omega)
  have h2v := hIdx2_vals
  have hx2m : 4 * bx + 2 - 1 = 4 * bx + 1 := by omega
  have hx2p : 4 * bx + 2 + 1 = 4 * bx + 3 := by omega
  have hy1m : 4 * by_ + 1 - 1 = 4 * by_ + 0 := by omega
  have hy1p : 4 * by_ + 1 + 1 = 4 * by_ + 2 := by omega
  have hx1m : 4 * bx + 1 - 1 = 4 * bx + 0 := by omega
  have hx1p : 4 * bx + 1 + 1 = 4 * bx + 2 := by omega
  have hy2m : 4 * by_ + 2 - 1 = 4 * by_ + 1 := by omega
  have hy2p : 4 * by_ + 2 + 1 = 4 * by_ + 3 := by omega
  cases o
  · have hc : hval (4 * bx + 2) (4 * by_ + 1) = 16 * t + 14 := by
      rw [hval_loc 2 1 (by omega) (by omega)]; simp [applyOrient, h2v]
    rw [a_eq_mines_of_hval hc hnp14]
    have hm : mines (4 * bx + 2) (4 * by_ + 1) = 4 := by
      refine mines_four_of_grid (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hx2m, hval_loc 1 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp3
      · rw [hx2p, hval_loc 3 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp13
      · rw [hy1m, hval_loc 2 0 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp15
      · rw [hy1p, hval_loc 2 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp9
      · rw [hx2m, hy1m, hval_loc 1 0 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp2
      · rw [hx2m, hy1p, hval_loc 1 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp8
      · rw [hx2p, hy1m, hval_loc 3 0 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp16
      · rw [hx2p, hy1p, hval_loc 3 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp12
    exact_mod_cast hm
  · have hc : hval (4 * bx + 1) (4 * by_ + 2) = 16 * t + 14 := by
      rw [hval_loc 1 2 (by omega) (by omega)]; simp [applyOrient, h2v]
    rw [a_eq_mines_of_hval hc hnp14]
    have hm : mines (4 * bx + 1) (4 * by_ + 2) = 4 := by
      refine mines_four_of_grid (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hx1m, hval_loc 0 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp15
      · rw [hx1p, hval_loc 2 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp9
      · rw [hy2m, hval_loc 1 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp3
      · rw [hy2p, hval_loc 1 3 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp13
      · rw [hx1m, hy2m, hval_loc 0 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp2
      · rw [hx1m, hy2p, hval_loc 0 3 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp16
      · rw [hx1p, hy2m, hval_loc 2 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp8
      · rw [hx1p, hy2p, hval_loc 2 3 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp12
    exact_mod_cast hm
  · have hc : hval (4 * bx + 2) (4 * by_ + 1) = 16 * t + 14 := by
      rw [hval_loc 2 1 (by omega) (by omega)]; simp [applyOrient, h2v]
    rw [a_eq_mines_of_hval hc hnp14]
    have hm : mines (4 * bx + 2) (4 * by_ + 1) = 4 := by
      refine mines_four_of_grid (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hx2m, hval_loc 1 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp9
      · rw [hx2p, hval_loc 3 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp15
      · rw [hy1m, hval_loc 2 0 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp13
      · rw [hy1p, hval_loc 2 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp3
      · rw [hx2m, hy1m, hval_loc 1 0 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp12
      · rw [hx2m, hy1p, hval_loc 1 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp8
      · rw [hx2p, hy1m, hval_loc 3 0 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp16
      · rw [hx2p, hy1p, hval_loc 3 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp2
    exact_mod_cast hm
  · have hc : hval (4 * bx + 1) (4 * by_ + 2) = 16 * t + 14 := by
      rw [hval_loc 1 2 (by omega) (by omega)]; simp [applyOrient, h2v]
    rw [a_eq_mines_of_hval hc hnp14]
    have hm : mines (4 * bx + 1) (4 * by_ + 2) = 4 := by
      refine mines_four_of_grid (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hx1m, hval_loc 0 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp13
      · rw [hx1p, hval_loc 2 2 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp3
      · rw [hy2m, hval_loc 1 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp9
      · rw [hy2p, hval_loc 1 3 (by omega) (by omega)]; simpa [applyOrient, h2v] using hp15
      · rw [hx1m, hy2m, hval_loc 0 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp12
      · rw [hx1m, hy2p, hval_loc 0 3 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp16
      · rw [hx1p, hy2m, hval_loc 2 1 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp8
      · rw [hx1p, hy2p, hval_loc 2 3 (by omega) (by omega)]; simpa [applyOrient, h2v] using hnp2
    exact_mod_cast hm

/-! ### Part 4: Unconditional Dickson Admissibility & Pure-Kernel Certifications -/

private lemma card_bad_mod_le_one {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ((Finset.range q).filter (fun t => q ∣ 16 * t + d)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t₁ ht₁ t₂ ht₂
  simp only [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
  have hcop : Nat.Coprime 16 q := by
    have h2 : Nat.Coprime 2 q := ((hq.coprime_iff_not_dvd).2 (by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      have hge := hq.two_le
      omega)).symm
    simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h2.pow_left 4
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this t₂ t₁ ht₂ ht₁ (by omega)).symm
  have hdvd : q ∣ 16 * (t₂ - t₁) := by
    obtain ⟨a, ha⟩ := ht₁.2
    obtain ⟨b, hb⟩ := ht₂.2
    have hba : a ≤ b := by nlinarith
    refine ⟨b - a, ?_⟩
    zify [hle, hba]
    have ha' : (16 : ℤ) * t₁ + d = q * a := by exact_mod_cast ha
    have hb' : (16 : ℤ) * t₂ + d = q * b := by exact_mod_cast hb
    linarith
  have hdvd2 : q ∣ t₂ - t₁ := hcop.symm.dvd_of_dvd_mul_left hdvd
  rcases Nat.eq_zero_or_pos (t₂ - t₁) with hz | hpos
  · omega
  · have := Nat.le_of_dvd hpos hdvd2
    omega

/-- **Unconditional Dickson Admissibility**: for every prime `q`, there exists `t : ℕ` avoiding
divisibility by `q` in all four linear forms `16t + 3`, `16t + 9`, `16t + 13`, `16t + 15`. -/
theorem dickson_admissible_16t (q : ℕ) (hq : q.Prime) :
    ∃ t : ℕ, ¬ q ∣ 16 * t + 3 ∧ ¬ q ∣ 16 * t + 9 ∧
      ¬ q ∣ 16 * t + 13 ∧ ¬ q ∣ 16 * t + 15 := by
  by_cases h2 : q = 2
  · subst h2; exact ⟨0, by norm_num⟩
  by_cases h3 : q = 3
  · subst h3; exact ⟨1, by norm_num⟩
  by_cases h5 : q = 5
  · subst h5; exact ⟨3, by norm_num⟩
  have hq7 : 7 ≤ q := by
    have := hq.two_le
    have h4 : q ≠ 4 := fun h => by subst h; norm_num at hq
    have h6 : q ≠ 6 := fun h => by subst h; norm_num at hq
    omega
  set S3 := (Finset.range q).filter (fun t => q ∣ 16 * t + 3)
  set S9 := (Finset.range q).filter (fun t => q ∣ 16 * t + 9)
  set S13 := (Finset.range q).filter (fun t => q ∣ 16 * t + 13)
  set S15 := (Finset.range q).filter (fun t => q ∣ 16 * t + 15)
  set U := S3 ∪ S9 ∪ S13 ∪ S15
  have hU_card : U.card ≤ 4 := by
    have c3 : S3.card ≤ 1 := card_bad_mod_le_one (d := 3) hq h2
    have c9 : S9.card ≤ 1 := card_bad_mod_le_one (d := 9) hq h2
    have c13 : S13.card ≤ 1 := card_bad_mod_le_one (d := 13) hq h2
    have c15 : S15.card ≤ 1 := card_bad_mod_le_one (d := 15) hq h2
    calc U.card
        ≤ (S3 ∪ S9 ∪ S13).card + S15.card := Finset.card_union_le _ _
      _ ≤ (S3 ∪ S9).card + S13.card + S15.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ S3.card + S9.card + S13.card + S15.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 4 := by omega
  have hne : ((Finset.range q) \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range q ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  obtain ⟨t, ht⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_range, U, S3, S9, S13, S15, Finset.mem_union,
    Finset.mem_filter, not_or] at ht
  exact ⟨t, fun h => ht.2.1.1.1 ⟨ht.1, h⟩, fun h => ht.2.1.1.2 ⟨ht.1, h⟩,
    fun h => ht.2.1.2 ⟨ht.1, h⟩, fun h => ht.2.2 ⟨ht.1, h⟩⟩

/-- Pure-kernel certification of the first term: `a 9 = 4` (cell `(2, 2)`). -/
theorem cert_a_nine : a 9 = 4 := by
  have hloc : ∀ x y : ℕ, x < 4 → y < 4 → hval x y = hIdx 2 x y + 1 :=
    fun x y hx hy => hval_eq_hIdx_even (k := 1) (by simpa using hx) (by simpa using hy)
  have hc : hval 2 2 = 9 := by rw [hloc 2 2 (by omega) (by omega)]; decide
  rw [a_eq_mines_of_hval hc (by norm_num)]
  have hm : mines 2 2 = 4 := by
    rw [mines_eq_card_eight (by omega) (by omega)]
    apply card_filter_eight_of_four
      (a1 := (1, 1)) (a2 := (1, 3)) (a3 := (3, 1)) (a4 := (3, 3))
      (b1 := (1, 2)) (b2 := (2, 1)) (b3 := (2, 3)) (b4 := (3, 2))
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · decide
    · rw [hloc 1 1 (by omega) (by omega)]; decide
    · rw [hloc 1 3 (by omega) (by omega)]; decide
    · rw [hloc 3 1 (by omega) (by omega)]; decide
    · rw [hloc 3 3 (by omega) (by omega)]; decide
    · rw [hloc 1 2 (by omega) (by omega)]; decide
    · rw [hloc 2 1 (by omega) (by omega)]; decide
    · rw [hloc 2 3 (by omega) (by omega)]; decide
    · rw [hloc 3 2 (by omega) (by omega)]; decide
  exact_mod_cast hm

/-- Pure-kernel certification of the second interior witness: `a 18 = 4` (cell `(4, 1)`). -/
theorem cert_a_eighteen : a 18 = 4 := by
  have hloc : ∀ x y : ℕ, x < 16 → y < 16 → hval x y = hIdx 4 x y + 1 :=
    fun x y hx hy => hval_eq_hIdx_even (k := 2) (by simpa using hx) (by simpa using hy)
  have hc : hval 4 1 = 18 := by rw [hloc 4 1 (by omega) (by omega)]; decide
  rw [a_eq_mines_of_hval hc (by norm_num)]
  have hm : mines 4 1 = 4 := by
    rw [mines_eq_card_eight (by omega) (by omega)]
    apply card_filter_eight_of_four
      (a1 := (3, 1)) (a2 := (4, 0)) (a3 := (4, 2)) (a4 := (5, 1))
      (b1 := (3, 0)) (b2 := (3, 2)) (b3 := (5, 0)) (b4 := (5, 2))
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · decide
    · rw [hloc 3 1 (by omega) (by omega)]; decide
    · rw [hloc 4 0 (by omega) (by omega)]; decide
    · rw [hloc 4 2 (by omega) (by omega)]; decide
    · rw [hloc 5 1 (by omega) (by omega)]; decide
    · rw [hloc 3 0 (by omega) (by omega)]; decide
    · rw [hloc 3 2 (by omega) (by omega)]; decide
    · rw [hloc 5 0 (by omega) (by omega)]; decide
    · rw [hloc 5 2 (by omega) (by omega)]; decide
  exact_mod_cast hm

/-- Asymptotic vanishing `(log N) ^ 4 / N → 0` as `N → ∞`. -/
private lemma tendsto_log_pow_four_div_nat :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ 4 / x) atTop (𝓝 0) := by
    simpa [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 4 one_ne_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

end

/-- Main reduction of `OMA.S_oeis_a326409.main` to Bateman-Horn singular series positivity (`H1`)
and asymptotic prime 4-tuple approximation (`H2`) via the universal `4 × 4` Hilbert block
self-similarity theorem. -/
theorem main : H1 → H2 → (
    Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 4}) := by
  intro h1 h2
  have _hpar := hIdx_mod_two
  have _hadm := dickson_admissible_16t
  have _hc9 := cert_a_nine
  have _hc18 := cert_a_eighteen
  obtain ⟨S, hS_pos, hE_lim⟩ := h1
  set Q : ℕ → Prop := fun t =>
    (16 * t + 3).Prime ∧ (16 * t + 9).Prime ∧ (16 * t + 13).Prime ∧ (16 * t + 15).Prime
  have hpi_lim : Tendsto
      (fun N : ℕ => (((Finset.range N).filter Q).card : ℝ) * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))
      atTop (𝓝 S) := by
    have hsum := h2.add hE_lim
    simpa [Q] using hsum
  have hQ_inf : Set.Infinite {t : ℕ | Q t} := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hcard_le : ∀ N : ℕ, ((Finset.range N).filter Q).card ≤ B + 1 := by
      intro N
      have hsub : (Finset.range N).filter Q ⊆ Finset.range (B + 1) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
        have := hB ht.2
        omega
      calc ((Finset.range N).filter Q).card
          ≤ (Finset.range (B + 1)).card := Finset.card_le_card hsub
        _ = B + 1 := Finset.card_range (B + 1)
    have hupper : Tendsto
        (fun N : ℕ => ((B + 1 : ℕ) : ℝ) * ((Real.log (N : ℝ)) ^ 4 / (N : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_log_pow_four_div_nat.const_mul ((B + 1 : ℕ) : ℝ)
    have hle : S ≤ 0 := by
      refine le_of_tendsto_of_tendsto hpi_lim hupper ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlog4 : 0 ≤ (Real.log (N : ℝ)) ^ 4 := by positivity
      have hc : (((Finset.range N).filter Q).card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_le N
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hc (div_nonneg hlog4 hNpos.le)
    linarith
  have hQ1 : ({t : ℕ | Q t} \ {0}).Infinite := hQ_inf.sdiff (Set.finite_singleton 0)
  have hinj : Set.InjOn (fun t : ℕ => 16 * t + 14) ({t : ℕ | Q t} \ {0}) := by
    intro t₁ _ t₂ _ heq
    dsimp only at heq
    omega
  refine (hQ1.image hinj).mono ?_
  rintro n ⟨t, ⟨⟨hp3, hp9, hp13, hp15⟩, ht0⟩, rfl⟩
  have ht1 : 1 ≤ t := by simp only [Set.mem_singleton_iff] at ht0; omega
  dsimp only
  exact ⟨by omega, a_eq_four_of_prime_quad ht1 hp3 hp9 hp13 hp15⟩

end OMA.R_oeis_a326409_R1
