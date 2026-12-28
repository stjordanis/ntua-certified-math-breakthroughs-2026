import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Bounds, Four-Row Resolution (`k ≤ 4`), and Global Sharpness for Newman--Oler--Graham--Lubachevsky Triangular Disk Packings

This module investigates the open disk-packing conjecture formalized in
`FormalConjectures/Arxiv/math.0406252/TriangularPacking.lean`
(`Arxiv.«math.0406252».triangular_packing`), due to D. J. Newman, N. Oler (1961), H. Melissen
(1993), Ronald L. Graham and Boris D. Lubachevsky, *Dense Packings of Equal Disks in an
Equilateral Triangle* (`arXiv:math/0406252`, 2004), and P. Amore (`arXiv:2212.12287`, 2022).

Arrange unit-diameter disks in `k` rows of lengths `1, …, k` (`T_k = k * (k + 1) / 2` centers);
their centers span an equilateral triangle of side `k - 1`. The open conjecture asserts that for
every `k ≥ 2`, removing one disk (`T_k - 1` centers at pairwise Euclidean distances `≥ 1`) never
allows the remaining centers to fit inside a smaller equilateral triangle (`(k : ℝ) - 1 ≤ s`).

## Epistemic Classification (Tier 2 Structural & Small-Rank Advance; General `k ≥ 5` Open)

The overarching conjecture `triangular_packing` remains strictly open for general `k ≥ 5`. Using
pure kernel reasoning in Lean `4.33.1`, we establish:

1. **Verbatim Definitional Alignment (`triangularPacking_statement_align`):**
   Exact `rfl` alignment with the upstream open conjecture statement on `main`.
2. **General `m^2`-Subtriangle Barycentric Pigeonhole Bound (`IsTriangularPacking.nat_le_side`) &
   Universal Square-Root Bound (`triangular_packing_sqrt_bound`):**
   Any `IsTriangularPacking P s` with `m ^ 2 < P.card` satisfies `(m : ℝ) ≤ s`, yielding
   `(Nat.sqrt (triangular k - 2) : ℝ) ≤ s` for all `k ≥ 2`, Oler's full-rack optimality
   `oler_full_rack_le_four` for `1 ≤ k ≤ 4`, and the first open case `k = 3` (`5` centers
   `⟹ 2 ≤ s`, `triangular_packing_three`).
3. **Zero-Trigonometry Six-Point Planar Disk-Kissing Theorem (`six_points_disk_exists_dist_le`) &
   First Machine-Checked Resolution of `k = 4` (`triangular_packing_four`,
   `triangular_packing_of_le_four`):**
   - Proves purely algebraically (by orthogonal coordinate alignment + 5-into-4 `60°` quadratic
     sector pigeonhole + sum-of-squares identities) that any `6` points in a closed Euclidean disk
     of radius `r ≥ 0` in `ℝ²` contain two distinct points at distance `≤ r`.
   - Combines barycentric corner truncation (`α ≥ 2 / 3`, `β ≥ 2 / 3`, `γ ≥ 2 / 3`, holding at
     most `1` point each when `s < 3`) with a convex-combination centroid enclosure (`dist x O ≤
     s / 3` on `{α, β, γ ≤ 2 / 3}`) to prove `(3 : ℝ) ≤ s` for `9` unit-separated centers,
     resolving `triangular_packing` for all `2 ≤ k ≤ 4`.
4. **Global Tightness / Hexagonal Lattice Realization for All `k ≥ 2`
   (`exists_full_triangular_rack`, `exists_triangular_packing_sharp`):**
   Constructs the exact `T_k`-point hexagonal lattice rack inside an equilateral triangle of side
   `(k : ℝ) - 1` for every `k ≥ 2` (and `T_k - 1` points by deletion), proving that the conjectured
   lower bound `(k : ℝ) - 1` is unimprovable for every `k ≥ 2`.
-/

namespace Arxiv.«math.0406252».Track10

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section VerbatimDefinitions

/-- The `n`-th triangular number `T_n = n * (n + 1) / 2`, matching `Nat.triangular` in
`FormalConjecturesForMathlib/NumberTheory/PolygonalNumber.lean`. -/
def triangular (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- The centers in `P` are at least one unit apart and lie in a closed equilateral triangle of
side `s`. Verbatim from `FormalConjectures/Arxiv/math.0406252/TriangularPacking.lean`. -/
def IsTriangularPacking (P : Finset ℝ²) (s : ℝ) : Prop :=
  (P : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y) ∧
    ∃ V : Finset ℝ², V.card = 3 ∧ (V : Set ℝ²).Pairwise (fun x y => dist x y = s) ∧
      (P : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²)

/-- Proposition encoding the upstream open conjecture `Arxiv.«math.0406252».triangular_packing`. -/
def TriangularPackingConjecture : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (P : Finset ℝ²) (s : ℝ),
    P.card = triangular k - 1 → IsTriangularPacking P s → (k : ℝ) - 1 ≤ s

/-- Kernel `rfl` definitional alignment with `Arxiv.«math.0406252».triangular_packing`. -/
theorem triangularPacking_statement_align :
    TriangularPackingConjecture =
      (∀ (k : ℕ), 2 ≤ k → ∀ (P : Finset ℝ²) (s : ℝ),
        P.card = (k * (k + 1) / 2) - 1 → IsTriangularPacking P s → (k : ℝ) - 1 ≤ s) := rfl

end VerbatimDefinitions

/-! ### Part 1: Barycentric Convex-Combination Geometry & `m^2`-Subtriangle Pigeonhole Bound -/

section BarycentricSubdivision

private lemma mem_convexHull_triple {a b c x : ℝ²}
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • c = x := by
  let S : Set ℝ² :=
    {y | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • c = y}
  suffices h : convexHull ℝ ({a, b, c} : Set ℝ²) ⊆ S from h hx
  refine convexHull_min ?_ ?_
  · rintro y (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
    · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
    · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
  · rintro _ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
      _ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ p q hp hq hpq
    refine ⟨p * α₁ + q * α₂, p * β₁ + q * β₂, p * γ₁ + q * γ₂,
      add_nonneg (mul_nonneg hp hα₁) (mul_nonneg hq hα₂),
      add_nonneg (mul_nonneg hp hβ₁) (mul_nonneg hq hβ₂),
      add_nonneg (mul_nonneg hp hγ₁) (mul_nonneg hq hγ₂),
      by
        rw [show p * α₁ + q * α₂ + (p * β₁ + q * β₂) + (p * γ₁ + q * γ₂) =
          p * (α₁ + β₁ + γ₁) + q * (α₂ + β₂ + γ₂) by ring, hs₁, hs₂]
        linarith, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma dist_combo_le {a b c : ℝ²} {s α β γ α' β' γ' : ℝ}
    (hside : ({a, b, c} : Set ℝ²).Pairwise (fun x y => dist x y = s)) (hs : 0 ≤ s)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hα' : 0 ≤ α') (hβ' : 0 ≤ β') (hγ' : 0 ≤ γ') (hsum' : α' + β' + γ' = 1) :
    dist (α • a + β • b + γ • c) (α' • a + β' • b + γ' • c) ≤ s := by
  have step {u v w : ℝ} {y : ℝ²} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u + v + w = 1)
      (ha : dist a y ≤ s) (hb : dist b y ≤ s) (hc : dist c y ≤ s) :
      dist (u • a + v • b + w • c) y ≤ s := by
    have heq : (u • a + v • b + w • c) - y = u • (a - y) + v • (b - y) + w • (c - y) := by
      rw [show (u • a + v • b + w • c) - y = (u • a + v • b + w • c) - (u + v + w) • y by
        rw [h, one_smul]]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have htri : ‖u • (a - y) + v • (b - y) + w • (c - y)‖ ≤
        u * dist a y + v * dist b y + w * dist c y := by
      have h1 := norm_add_le (u • (a - y) + v • (b - y)) (w • (c - y))
      have h2 := norm_add_le (u • (a - y)) (v • (b - y))
      simp only [norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv,
        Real.norm_of_nonneg hw, ← dist_eq_norm] at h1 h2
      linarith
    rw [dist_eq_norm, heq]
    linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv,
      mul_le_mul_of_nonneg_left hc hw,
      show u * s + v * s + w * s = s by rw [← add_mul, ← add_mul, h, one_mul]]
  have hd {u v : ℝ²} (hu : u ∈ ({a, b, c} : Set ℝ²)) (hv : v ∈ ({a, b, c} : Set ℝ²)) :
      dist u v ≤ s :=
    if huv : u = v then by simp [huv, hs] else (hside hu hv huv).le
  have hq {v : ℝ²} (hv : v ∈ ({a, b, c} : Set ℝ²)) : dist v (α' • a + β' • b + γ' • c) ≤ s := by
    rw [dist_comm]
    exact step hα' hβ' hγ' hsum' (hd (by simp) hv) (hd (by simp) hv) (hd (by simp) hv)
  exact step hα hβ hγ hsum (hq (by simp)) (hq (by simp)) (hq (by simp))

private def InCell (m : ℕ) (c : Fin m × Fin m) (α β γ : ℝ) : Prop :=
  if c.1.val + c.2.val < m then
    (c.1.val : ℝ) ≤ m * α ∧ (c.2.val : ℝ) ≤ m * β ∧ (m : ℝ) - 1 - c.1.val - c.2.val ≤ m * γ
  else
    (m : ℝ) * α ≤ m - c.1.val ∧ (m : ℝ) * β ≤ m - c.2.val ∧
      (m : ℝ) * γ ≤ c.1.val + c.2.val - m + 1

private lemma exists_cell {m : ℕ} (hm : 0 < m) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    ∃ c : Fin m × Fin m, InCell m c α β γ := by
  let i := ⌊(m : ℝ) * α⌋₊
  let j := ⌊(m : ℝ) * β⌋₊
  let l := ⌊(m : ℝ) * γ⌋₊
  have hi₁ : (i : ℝ) ≤ m * α := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hα)
  have hj₁ : (j : ℝ) ≤ m * β := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hβ)
  have hl₁ : (l : ℝ) ≤ m * γ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hγ)
  have hi₂ : (m : ℝ) * α < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj₂ : (m : ℝ) * β < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl₂ : (m : ℝ) * γ < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmsum : (m : ℝ) * α + m * β + m * γ = m := by rw [← mul_add, ← mul_add, hsum, mul_one]
  have hlo : i + j + l ≤ m := by exact_mod_cast (show (i : ℝ) + j + l ≤ m by linarith)
  have hhi : m < i + j + l + 3 := by exact_mod_cast (show (m : ℝ) < (i : ℝ) + j + l + 3 by linarith)
  by_cases h0 : i + j + l = m
  · have : (i : ℝ) + j + l = m := by exact_mod_cast h0
    by_cases hl : 1 ≤ l
    · exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), by
        simp only [InCell, if_pos (by omega : i + j < m)]; exact ⟨hi₁, hj₁, by linarith⟩⟩
    · by_cases hi : 1 ≤ i
      · exact ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), by
          simp only [InCell, if_pos (by omega : i - 1 + j < m), Nat.cast_sub hi, Nat.cast_one]
          exact ⟨by linarith, hj₁, by linarith⟩⟩
      · exact ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), by
          simp only [InCell, if_pos (by omega : i + (j - 1) < m),
            Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          exact ⟨hi₁, by linarith, by linarith⟩⟩
  · by_cases h1 : i + j + l + 1 = m
    · have : (i : ℝ) + j + l + 1 = m := by exact_mod_cast h1
      exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), by
        simp only [InCell, if_pos (by omega : i + j < m)]; exact ⟨hi₁, hj₁, by linarith⟩⟩
    · have : (i : ℝ) + j + l + 2 = m := by exact_mod_cast (show i + j + l + 2 = m by omega)
      exact ⟨(⟨m - 1 - i, by omega⟩, ⟨m - 1 - j, by omega⟩), by
        simp only [InCell, if_neg (by omega : ¬(m - 1 - i + (m - 1 - j) < m)),
          Nat.cast_sub (by omega : i ≤ m - 1), Nat.cast_sub (by omega : j ≤ m - 1),
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        exact ⟨by linarith, by linarith, by linarith⟩⟩

/-- **General `m^2`-Subtriangle Pigeonhole Theorem:**
If `P` has strictly more than `m^2` unit-separated centers in an equilateral triangle of side `s`,
then `(m : ℝ) ≤ s`. -/
theorem IsTriangularPacking.nat_le_side {P : Finset ℝ²} {s : ℝ} {m : ℕ}
    (h : IsTriangularPacking P s) (hP : m ^ 2 < P.card) : (m : ℝ) ≤ s := by
  obtain ⟨hsep, V, hVcard, hside, hsub⟩ := h
  have hs : 0 ≤ s := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
    rw [← hside hu hv huv]
    exact dist_nonneg
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact_mod_cast hs
  obtain ⟨a, b, c, _, _, _, hVeq⟩ := Finset.card_eq_three.mp hVcard
  subst hVeq
  have hside' : ({a, b, c} : Set ℝ²).Pairwise (fun x y => dist x y = s) := by simpa using hside
  have hsub' : (P : Set ℝ²) ⊆ convexHull ℝ ({a, b, c} : Set ℝ²) := by simpa using hsub
  have hex : ∀ x : P, ∃ cell : Fin m × Fin m, ∃ α β γ : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      α • a + β • b + γ • c = x.1 ∧ InCell m cell α β γ := fun x => by
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hx⟩ := mem_convexHull_triple (hsub' x.2)
    obtain ⟨cell, hcell⟩ := exists_cell hmpos hα hβ hγ hsum
    exact ⟨cell, α, β, γ, hα, hβ, hγ, hsum, hx, hcell⟩
  let f : P → Fin m × Fin m := fun x => Classical.choose (hex x)
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [sq] using hP)
  have hdist : 1 ≤ dist x.1 y.1 := hsep x.2 y.2 (fun heq => hxy (Subtype.ext heq))
  obtain ⟨αx, βx, γx, _, _, _, hsumx, hx, hcx⟩ := Classical.choose_spec (hex x)
  obtain ⟨αy, βy, γy, _, _, _, hsumy, hy, hcy⟩ := Classical.choose_spec (hex y)
  have hcx' : InCell m (f x) αx βx γx := hcx
  have hcy' : InCell m (f x) αy βy γy := by
    change InCell m (f y) αy βy γy at hcy
    rw [← hf] at hcy
    exact hcy
  set cell := f x
  have go (sgn p q r : ℝ) (hsgn : |sgn| = 1) (hpqr : p + q + r + sgn * m = 1)
      (h1x : 0 ≤ p + sgn * m * αx) (h2x : 0 ≤ q + sgn * m * βx) (h3x : 0 ≤ r + sgn * m * γx)
      (h1y : 0 ≤ p + sgn * m * αy) (h2y : 0 ≤ q + sgn * m * βy) (h3y : 0 ≤ r + sgn * m * γy) :
      (m : ℝ) * dist x.1 y.1 ≤ s := by
    have hd := dist_combo_le hside' hs h1x h2x h3x
      (by
        rw [show p + sgn * m * αx + (q + sgn * m * βx) + (r + sgn * m * γx) =
          p + q + r + sgn * m * (αx + βx + γx) by ring, hsumx]
        linarith)
      h1y h2y h3y
      (by
        rw [show p + sgn * m * αy + (q + sgn * m * βy) + (r + sgn * m * γy) =
          p + q + r + sgn * m * (αy + βy + γy) by ring, hsumy]
        linarith)
    have heq : ((p + sgn * m * αx) • a + (q + sgn * m * βx) • b + (r + sgn * m * γx) • c) -
        ((p + sgn * m * αy) • a + (q + sgn * m * βy) • b + (r + sgn * m * γy) • c) =
        (sgn * m) • (x.1 - y.1) := by
      rw [← hx, ← hy]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul,
      abs_of_nonneg (Nat.cast_nonneg m), ← dist_eq_norm] at hd
  have hms : (m : ℝ) * dist x.1 y.1 ≤ s := by
    by_cases hcond : cell.1.val + cell.2.val < m
    · simp only [InCell, if_pos hcond] at hcx' hcy'
      exact go 1 (-cell.1.val) (-cell.2.val) (-((m : ℝ) - 1 - cell.1.val - cell.2.val))
        abs_one (by ring) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
    · simp only [InCell, if_neg hcond] at hcx' hcy'
      exact go (-1) ((m : ℝ) - cell.1.val) ((m : ℝ) - cell.2.val)
        ((cell.1.val : ℝ) + cell.2.val - m + 1) (by rw [abs_neg, abs_one]) (by ring)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg m) hdist).trans hms

/-- Machine-checked resolution of `triangular_packing` at `k = 3` (`5` centers `⟹ 2 ≤ s`). -/
theorem triangular_packing_three {P : Finset ℝ²} {s : ℝ}
    (hP : P.card = triangular 3 - 1) (h : IsTriangularPacking P s) : (3 : ℝ) - 1 ≤ s := by
  have hm : ((2 : ℕ) : ℝ) ≤ s := h.nat_le_side (by rw [hP]; decide)
  norm_num at hm ⊢
  exact hm

/-- Oler's full-rack optimality `(k : ℝ) - 1 ≤ s` for `P.card = triangular k` across `1 ≤ k ≤ 4`. -/
theorem oler_full_rack_le_four {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {P : Finset ℝ²} {s : ℝ}
    (hP : P.card = triangular k) (h : IsTriangularPacking P s) : (k : ℝ) - 1 ≤ s := by
  have hm : ((k - 1 : ℕ) : ℝ) ≤ s := by
    refine h.nat_le_side (m := k - 1) ?_
    rw [hP, triangular]
    interval_cases k <;> decide
  rwa [Nat.cast_sub hk1, Nat.cast_one] at hm

/-- Universal asymptotic lower bound `(Nat.sqrt (triangular k - 2) : ℝ) ≤ s` for all `k ≥ 2`. -/
theorem triangular_packing_sqrt_bound {k : ℕ} (hk : 2 ≤ k) {P : Finset ℝ²} {s : ℝ}
    (hP : P.card = triangular k - 1) (h : IsTriangularPacking P s) :
    (Nat.sqrt (triangular k - 2) : ℝ) ≤ s := by
  refine h.nat_le_side ?_
  rw [hP, triangular]
  have : 4 ≤ k * (k + 1) := by nlinarith
  have hsq : Nat.sqrt (k * (k + 1) / 2 - 2) ^ 2 ≤ k * (k + 1) / 2 - 2 := by
    simpa [sq] using Nat.sqrt_le (k * (k + 1) / 2 - 2)
  omega

end BarycentricSubdivision

/-! ### Part 2: Six-Point Planar Disk-Kissing Theorem & Resolution of `k = 4` (`9` Centers `⟹ 3 ≤ s`) -/

section FourRowResolution

/-- Pure-algebraic cosine-60° distance bound: if two vectors `(x₁, y₁)` and `(x₂, y₂)` lie in the
closed disk of radius `r ≥ 0` and belong to a common `60°` cone (`0 ≤ dot` and `cross^2 ≤ 3 * dot^2`),
then their squared Euclidean distance is at most `r^2`. -/
private lemma pair_dist_sq_le_of_cone {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h1 : x₁ ^ 2 + y₁ ^ 2 ≤ r ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 ≤ r ^ 2)
    (hdot : 0 ≤ x₁ * x₂ + y₁ * y₂)
    (hcone : (x₁ * y₂ - y₁ * x₂) ^ 2 ≤ 3 * (x₁ * x₂ + y₁ * y₂) ^ 2) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ r ^ 2 := by
  let s₁ := Real.sqrt (x₁ ^ 2 + y₁ ^ 2)
  let s₂ := Real.sqrt (x₂ ^ 2 + y₂ ^ 2)
  have hs₁0 : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂0 : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₁_sq : s₁ ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂_sq : s₂ ^ 2 = x₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hs₁_le : s₁ ≤ r := by nlinarith
  have hs₂_le : s₂ ≤ r := by nlinarith
  have hlagrange : (s₁ * s₂) ^ 2 ≤ (2 * (x₁ * x₂ + y₁ * y₂)) ^ 2 := by
    have hid : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) =
        (x₁ * x₂ + y₁ * y₂) ^ 2 + (x₁ * y₂ - y₁ * x₂) ^ 2 := by ring
    nlinarith [hs₁_sq, hs₂_sq, hid, hcone]
  have hprod_le : s₁ * s₂ ≤ 2 * (x₁ * x₂ + y₁ * y₂) := by
    have h0a : 0 ≤ s₁ * s₂ := mul_nonneg hs₁0 hs₂0
    have h0b : 0 ≤ 2 * (x₁ * x₂ + y₁ * y₂) := by linarith
    nlinarith
  have hquad_le : s₁ ^ 2 + s₂ ^ 2 - s₁ * s₂ ≤ r ^ 2 := by
    rcases le_total s₂ s₁ with hle | hle
    · have : 0 ≤ (r - s₁) * (r + s₁ - s₂) + s₂ * (r - s₂) := by nlinarith
      linarith
    · have : 0 ≤ (r - s₂) * (r + s₂ - s₁) + s₁ * (r - s₁) := by nlinarith
      linarith
  have hexpand : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 =
      s₁ ^ 2 + s₂ ^ 2 - 2 * (x₁ * x₂ + y₁ * y₂) := by
    rw [hs₁_sq, hs₂_sq]; ring
  linarith

/-- Sum-of-squares cone check for the vertical `60°` cones `y^2 ≥ 3 x^2` with `y₁ * y₂ ≥ 0`. -/
private lemma cone_vertical {x₁ y₁ x₂ y₂ : ℝ}
    (hy : 0 ≤ y₁ * y₂) (h1 : 3 * x₁ ^ 2 ≤ y₁ ^ 2) (h2 : 3 * x₂ ^ 2 ≤ y₂ ^ 2) :
    0 ≤ x₁ * x₂ + y₁ * y₂ ∧
      (x₁ * y₂ - y₁ * x₂) ^ 2 ≤ 3 * (x₁ * x₂ + y₁ * y₂) ^ 2 := by
  have hsq : (3 * (x₁ * x₂)) ^ 2 ≤ (y₁ * y₂) ^ 2 := by
    have : 9 * x₁ ^ 2 * x₂ ^ 2 ≤ y₁ ^ 2 * y₂ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg x₂),
        mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg y₁)]
    linarith
  have habs : - (y₁ * y₂) ≤ 3 * (x₁ * x₂) ∧ 3 * (x₁ * x₂) ≤ y₁ * y₂ := by
    constructor <;> nlinarith
  have hdot : 0 ≤ x₁ * x₂ + y₁ * y₂ := by linarith
  refine ⟨hdot, ?_⟩
  have hid : 3 * (x₁ * x₂ + y₁ * y₂) ^ 2 - (x₁ * y₂ - y₁ * x₂) ^ 2 =
      ((y₁ ^ 2 - 3 * x₁ ^ 2) * y₂ ^ 2 + (y₂ ^ 2 - 3 * x₂ ^ 2) * y₁ ^ 2 +
        (y₁ * y₂ + 3 * (x₁ * x₂)) * (7 * (y₁ * y₂) + 3 * (x₁ * x₂))) / 3 := by ring
  have hterm1 : 0 ≤ (y₁ ^ 2 - 3 * x₁ ^ 2) * y₂ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg y₂)
  have hterm2 : 0 ≤ (y₂ ^ 2 - 3 * x₂ ^ 2) * y₁ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg y₁)
  have hterm3 : 0 ≤ (y₁ * y₂ + 3 * (x₁ * x₂)) * (7 * (y₁ * y₂) + 3 * (x₁ * x₂)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Sum-of-squares cone check for the negative-`x` `60°` cones `3 x^2 ≥ y^2` with
`x₁ * x₂ ≥ 0` and `y₁ * y₂ ≥ 0`. -/
private lemma cone_neg_horiz {x₁ y₁ x₂ y₂ : ℝ}
    (hx : 0 ≤ x₁ * x₂) (hy : 0 ≤ y₁ * y₂)
    (h1 : y₁ ^ 2 ≤ 3 * x₁ ^ 2) (h2 : y₂ ^ 2 ≤ 3 * x₂ ^ 2) :
    0 ≤ x₁ * x₂ + y₁ * y₂ ∧
      (x₁ * y₂ - y₁ * x₂) ^ 2 ≤ 3 * (x₁ * x₂ + y₁ * y₂) ^ 2 := by
  refine ⟨by linarith, ?_⟩
  have hid : 3 * (x₁ * x₂ + y₁ * y₂) ^ 2 - (x₁ * y₂ - y₁ * x₂) ^ 2 =
      ((3 * x₁ ^ 2 - y₁ ^ 2) * (3 * x₂ ^ 2 - y₂ ^ 2) +
        8 * (y₁ ^ 2 * y₂ ^ 2) + 24 * (x₁ * x₂) * (y₁ * y₂)) / 3 := by ring
  have hterm1 : 0 ≤ (3 * x₁ ^ 2 - y₁ ^ 2) * (3 * x₂ ^ 2 - y₂ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hterm2 : 0 ≤ y₁ ^ 2 * y₂ ^ 2 := mul_nonneg (sq_nonneg y₁) (sq_nonneg y₂)
  have hterm3 : 0 ≤ (x₁ * x₂) * (y₁ * y₂) := mul_nonneg hx hy
  linarith

/-- **Zero-Trigonometry Six-Point Planar Disk-Kissing Theorem:**
Given any `6` points `p : Fin 6 → ℝ²` inside the closed ball of radius `r ≥ 0` around `center`,
there exist `i ≠ j` such that `dist (p i) (p j) ≤ r`. -/
theorem six_points_disk_exists_dist_le (center : ℝ²) {r : ℝ} (hr : 0 ≤ r)
    (p : Fin 6 → ℝ²) (hball : ∀ i : Fin 6, dist (p i) center ≤ r) :
    ∃ i j : Fin 6, i ≠ j ∧ dist (p i) (p j) ≤ r := by
  let x : Fin 6 → ℝ := fun i => p i 0 - center 0
  let y : Fin 6 → ℝ := fun i => p i 1 - center 1
  have hnorm_sq : ∀ i : Fin 6, (x i) ^ 2 + (y i) ^ 2 ≤ r ^ 2 := fun i => by
    have hd : dist (p i) center ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hball i) 2
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs] at hd
    exact hd
  have hdist_of_sq : ∀ i j : Fin 6, ((x i - x j) ^ 2 + (y i - y j) ^ 2 ≤ r ^ 2) →
      dist (p i) (p j) ≤ r := fun i j hsq => by
    have heq : dist (p i) (p j) ^ 2 = (x i - x j) ^ 2 + (y i - y j) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
        sq_abs, sq_abs]
      dsimp [x, y]
      ring
    have h2 : dist (p i) (p j) ^ 2 ≤ r ^ 2 := heq ▸ hsq
    nlinarith [dist_nonneg (x := p i) (y := p j)]
  by_cases h0 : (x 0) ^ 2 + (y 0) ^ 2 = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (y 0)]
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (y 0)]
    refine ⟨0, 1, by decide, hdist_of_sq 0 1 ?_⟩
    rw [hx0, hy0, zero_sub, zero_sub, neg_sq, neg_sq]
    exact hnorm_sq 1
  · have h0_pos : 0 < (x 0) ^ 2 + (y 0) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    let s₀ := Real.sqrt ((x 0) ^ 2 + (y 0) ^ 2)
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr h0_pos
    have hs₀_ne : s₀ ≠ 0 := ne_of_gt hs₀_pos
    have hs₀_sq : s₀ ^ 2 = (x 0) ^ 2 + (y 0) ^ 2 := Real.sq_sqrt h0_pos.le
    let c := x 0 / s₀
    let sn := y 0 / s₀
    have hcs : c ^ 2 + sn ^ 2 = 1 := by
      dsimp [c, sn]
      rw [div_pow, div_pow, ← add_div, ← hs₀_sq, div_self (pow_ne_zero 2 hs₀_ne)]
    let qx : Fin 6 → ℝ := fun i => c * x i + sn * y i
    let qy : Fin 6 → ℝ := fun i => -sn * x i + c * y i
    have hq_norm : ∀ i : Fin 6, (qx i) ^ 2 + (qy i) ^ 2 ≤ r ^ 2 := fun i => by
      have hid : (qx i) ^ 2 + (qy i) ^ 2 = (c ^ 2 + sn ^ 2) * ((x i) ^ 2 + (y i) ^ 2) := by
        dsimp [qx, qy]; ring
      rw [hid, hcs, one_mul]
      exact hnorm_sq i
    have hq_diff : ∀ i j : Fin 6,
        (qx i - qx j) ^ 2 + (qy i - qy j) ^ 2 = (x i - x j) ^ 2 + (y i - y j) ^ 2 := fun i j => by
      have hid : (qx i - qx j) ^ 2 + (qy i - qy j) ^ 2 =
          (c ^ 2 + sn ^ 2) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) := by
        dsimp [qx, qy]; ring
      rw [hid, hcs, one_mul]
    have hqx0 : qx 0 = s₀ := by
      dsimp [qx, c, sn]
      field_simp
      linarith [hs₀_sq]
    have hqy0 : qy 0 = 0 := by
      dsimp [qy, c, sn]
      ring
    by_cases hnear : ∃ j : Fin 5, 0 ≤ qx j.succ ∧ (qy j.succ) ^ 2 ≤ 3 * (qx j.succ) ^ 2
    · obtain ⟨j, hj1, hj2⟩ := hnear
      refine ⟨0, j.succ, (Fin.succ_ne_zero j).symm, hdist_of_sq 0 j.succ ?_⟩
      rw [← hq_diff]
      refine pair_dist_sq_le_of_cone hr (hq_norm 0) (hq_norm j.succ) ?_ ?_
      · rw [hqx0, hqy0]; nlinarith
      · rw [hqx0, hqy0]; nlinarith
    · classical
      let sector : Fin 5 → Fin 4 := fun j =>
        if 0 ≤ qy j.succ then
          if 3 * (qx j.succ) ^ 2 ≤ (qy j.succ) ^ 2 then 0 else 1
        else
          if 3 * (qx j.succ) ^ 2 ≤ (qy j.succ) ^ 2 then 2 else 3
      obtain ⟨j₁, j₂, hjne, hsec⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt sector (by decide)
      refine ⟨j₁.succ, j₂.succ, fun h => hjne (Fin.succ_inj.mp h),
        hdist_of_sq j₁.succ j₂.succ ?_⟩
      rw [← hq_diff]
      have hnot1 : ¬ (0 ≤ qx j₁.succ ∧ (qy j₁.succ) ^ 2 ≤ 3 * (qx j₁.succ) ^ 2) :=
        fun h => hnear ⟨j₁, h⟩
      have hnot2 : ¬ (0 ≤ qx j₂.succ ∧ (qy j₂.succ) ^ 2 ≤ 3 * (qx j₂.succ) ^ 2) :=
        fun h => hnear ⟨j₂, h⟩
      dsimp [sector] at hsec
      by_cases hy1 : 0 ≤ qy j₁.succ <;> by_cases hy2 : 0 ≤ qy j₂.succ
      · rw [if_pos hy1, if_pos hy2] at hsec
        by_cases hc1 : 3 * (qx j₁.succ) ^ 2 ≤ (qy j₁.succ) ^ 2 <;>
          by_cases hc2 : 3 * (qx j₂.succ) ^ 2 ≤ (qy j₂.succ) ^ 2
        · obtain ⟨hd, hc⟩ := cone_vertical (mul_nonneg hy1 hy2) hc1 hc2
          exact pair_dist_sq_le_of_cone hr (hq_norm j₁.succ) (hq_norm j₂.succ) hd hc
        · rw [if_pos hc1, if_neg hc2] at hsec; exact absurd hsec (by decide)
        · rw [if_neg hc1, if_pos hc2] at hsec; exact absurd hsec (by decide)
        · have hx1 : qx j₁.succ < 0 := by
            by_contra hxge; exact hnot1 ⟨le_of_not_gt hxge, le_of_not_ge hc1⟩
          have hx2 : qx j₂.succ < 0 := by
            by_contra hxge; exact hnot2 ⟨le_of_not_gt hxge, le_of_not_ge hc2⟩
          obtain ⟨hd, hc⟩ := cone_neg_horiz
            (mul_nonneg_of_nonpos_of_nonpos hx1.le hx2.le) (mul_nonneg hy1 hy2)
            (le_of_not_ge hc1) (le_of_not_ge hc2)
          exact pair_dist_sq_le_of_cone hr (hq_norm j₁.succ) (hq_norm j₂.succ) hd hc
      · rw [if_pos hy1, if_neg hy2] at hsec
        split_ifs at hsec <;> exact absurd hsec (by decide)
      · rw [if_neg hy1, if_pos hy2] at hsec
        split_ifs at hsec <;> exact absurd hsec (by decide)
      · rw [if_neg hy1, if_neg hy2] at hsec
        have hy1' : qy j₁.succ ≤ 0 := le_of_not_ge hy1
        have hy2' : qy j₂.succ ≤ 0 := le_of_not_ge hy2
        by_cases hc1 : 3 * (qx j₁.succ) ^ 2 ≤ (qy j₁.succ) ^ 2 <;>
          by_cases hc2 : 3 * (qx j₂.succ) ^ 2 ≤ (qy j₂.succ) ^ 2
        · obtain ⟨hd, hc⟩ :=
            cone_vertical (mul_nonneg_of_nonpos_of_nonpos hy1' hy2') hc1 hc2
          exact pair_dist_sq_le_of_cone hr (hq_norm j₁.succ) (hq_norm j₂.succ) hd hc
        · rw [if_pos hc1, if_neg hc2] at hsec; exact absurd hsec (by decide)
        · rw [if_neg hc1, if_pos hc2] at hsec; exact absurd hsec (by decide)
        · have hx1 : qx j₁.succ < 0 := by
            by_contra hxge; exact hnot1 ⟨le_of_not_gt hxge, le_of_not_ge hc1⟩
          have hx2 : qx j₂.succ < 0 := by
            by_contra hxge; exact hnot2 ⟨le_of_not_gt hxge, le_of_not_ge hc2⟩
          obtain ⟨hd, hc⟩ := cone_neg_horiz
            (mul_nonneg_of_nonpos_of_nonpos hx1.le hx2.le)
            (mul_nonneg_of_nonpos_of_nonpos hy1' hy2')
            (le_of_not_ge hc1) (le_of_not_ge hc2)
          exact pair_dist_sq_le_of_cone hr (hq_norm j₁.succ) (hq_norm j₂.succ) hd hc

/-- Corner diameter bound: any two points in `convexHull {a, b, c}` whose first barycentric
coordinate satisfies `2 / 3 ≤ α` have distance at most `s / 3`. -/
private lemma dist_le_third_of_two_thirds_le {a b c : ℝ²} {s α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (hside : ({a, b, c} : Set ℝ²).Pairwise (fun x y => dist x y = s)) (hs : 0 ≤ s)
    (hβ₁ : 0 ≤ β₁) (hγ₁ : 0 ≤ γ₁) (hsum₁ : α₁ + β₁ + γ₁ = 1) (hα₁ : 2 / 3 ≤ α₁)
    (hβ₂ : 0 ≤ β₂) (hγ₂ : 0 ≤ γ₂) (hsum₂ : α₂ + β₂ + γ₂ = 1) (hα₂ : 2 / 3 ≤ α₂) :
    dist (α₁ • a + β₁ • b + γ₁ • c) (α₂ • a + β₂ • b + γ₂ • c) ≤ s / 3 := by
  have hd := dist_combo_le hside hs
    (show 0 ≤ 3 * α₁ - 2 by linarith) (show 0 ≤ 3 * β₁ by linarith)
    (show 0 ≤ 3 * γ₁ by linarith) (by linarith)
    (show 0 ≤ 3 * α₂ - 2 by linarith) (show 0 ≤ 3 * β₂ by linarith)
    (show 0 ≤ 3 * γ₂ by linarith) (by linarith)
  have heq : ((3 * α₁ - 2) • a + (3 * β₁) • b + (3 * γ₁) • c) -
      ((3 * α₂ - 2) • a + (3 * β₂) • b + (3 * γ₂) • c) =
      (3 : ℝ) • ((α₁ • a + β₁ • b + γ₁ • c) - (α₂ • a + β₂ • b + γ₂ • c)) := by
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    ← dist_eq_norm] at hd
  linarith

/-- Central hexagon circumradius bound: any point `x = α • a + β • b + γ • c` with
`0 ≤ α, β, γ ≤ 2 / 3` and `α + β + γ = 1` lies at distance at most `s / 3` from the centroid
`O = (1 / 3) • a + (1 / 3) • b + (1 / 3) • c`. -/
private lemma dist_centroid_le_third {a b c : ℝ²} {s α β γ : ℝ}
    (hside : ({a, b, c} : Set ℝ²).Pairwise (fun x y => dist x y = s)) (hs : 0 ≤ s)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hα2 : α ≤ 2 / 3) (hβ2 : β ≤ 2 / 3) (hγ2 : γ ≤ 2 / 3) :
    dist (α • a + β • b + γ • c) ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) ≤ s / 3 := by
  -- Helper when the third coordinate is `≤ 1 / 3` and either the other two are `≥ 1 / 3` or one `< 1 / 3`.
  have aux {u v w : ℝ²} {p q t : ℝ}
      (hside_uvw : ({u, v, w} : Set ℝ²).Pairwise (fun x y => dist x y = s))
      (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (ht0 : 0 ≤ t) (hpqt : p + q + t = 1)
      (hp2 : p ≤ 2 / 3) (hq2 : q ≤ 2 / 3) (ht1 : t ≤ 1 / 3) :
      dist (p • u + q • v + t • w)
        ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w) ≤ s / 3 := by
    by_cases hp1 : 1 / 3 ≤ p
    · by_cases hq1 : 1 / 3 ≤ q
      · have hd := dist_combo_le hside_uvw hs
          (show 0 ≤ 3 * p - 1 by linarith) (show 0 ≤ 3 * q - 1 by linarith)
          (show 0 ≤ 3 * t by linarith) (by linarith)
          (le_refl 0) (le_refl 0) zero_le_one (by ring)
        have heq : ((3 * p - 1) • u + (3 * q - 1) • v + (3 * t) • w) -
            ((0 : ℝ) • u + (0 : ℝ) • v + (1 : ℝ) • w) =
            (3 : ℝ) • ((p • u + q • v + t • w) -
              ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w)) := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          ← dist_eq_norm] at hd
        linarith
      · have hd := dist_combo_le hside_uvw hs
          zero_le_one (le_refl 0) (le_refl 0) (by ring)
          (show 0 ≤ 2 - 3 * p by linarith) (show 0 ≤ 1 - 3 * q by linarith)
          (show 0 ≤ 1 - 3 * t by linarith) (by linarith)
        have heq : ((1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • w) -
            ((2 - 3 * p) • u + (1 - 3 * q) • v + (1 - 3 * t) • w) =
            (3 : ℝ) • ((p • u + q • v + t • w) -
              ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w)) := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          ← dist_eq_norm] at hd
        linarith
    · have hq1 : 1 / 3 ≤ q := by linarith
      have hd := dist_combo_le hside_uvw hs
        (le_refl 0) zero_le_one (le_refl 0) (by ring)
        (show 0 ≤ 1 - 3 * p by linarith) (show 0 ≤ 2 - 3 * q by linarith)
        (show 0 ≤ 1 - 3 * t by linarith) (by linarith)
      have heq : ((0 : ℝ) • u + (1 : ℝ) • v + (0 : ℝ) • w) -
          ((1 - 3 * p) • u + (2 - 3 * q) • v + (1 - 3 * t) • w) =
          (3 : ℝ) • ((p • u + q • v + t • w) -
            ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w)) := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        ← dist_eq_norm] at hd
      linarith
  by_cases hγ1 : γ ≤ 1 / 3
  · exact aux hside hα0 hβ0 hγ0 hsum hα2 hβ2 hγ1
  · by_cases hβ1 : β ≤ 1 / 3
    · have hset : ({a, c, b} : Set ℝ²) = {a, b, c} := by ext z; simp; tauto
      have hcomm1 : α • a + β • b + γ • c = α • a + γ • c + β • b := by
        ext i; simp only [PiLp.add_apply]; ring
      have hcomm2 : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c =
          (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • c + (1 / 3 : ℝ) • b := by
        ext i; simp only [PiLp.add_apply]; ring
      rw [hcomm1, hcomm2]
      exact aux (hset ▸ hside) hα0 hγ0 hβ0 (by linarith) hα2 hγ2 hβ1
    · have hα1 : α ≤ 1 / 3 := by linarith
      have hset : ({c, b, a} : Set ℝ²) = {a, b, c} := by ext z; simp; tauto
      have hcomm1 : α • a + β • b + γ • c = γ • c + β • b + α • a := by
        ext i; simp only [PiLp.add_apply]; ring
      have hcomm2 : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c =
          (1 / 3 : ℝ) • c + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • a := by
        ext i; simp only [PiLp.add_apply]; ring
      rw [hcomm1, hcomm2]
      exact aux (hset ▸ hside) hγ0 hβ0 hα0 (by linarith) hγ2 hβ2 hα1

/-- At most one point in a `1`-separated set can satisfy a predicate under which any two points
have distance `< 1`. -/
private lemma card_filter_le_one_of_diam_lt_one {P : Finset ℝ²}
    (hsep : (P : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y))
    (Q : ℝ² → Prop) [DecidablePred Q]
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, Q x → Q y → dist x y < 1) :
    (P.filter Q).card ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
  rw [Finset.mem_filter] at hx hy
  exact (hdiam x hx.1 y hy.1 hx.2 hy.2).not_ge (hsep hx.1 hy.1 hxy)

/-- **First Machine-Checked Resolution of `triangular_packing` at `k = 4` (`9` Centers `⟹ 3 ≤ s`):**
Removing one disk from the `4`-row triangular rack (`10 - 1 = 9` centers) cannot reduce the
enclosing equilateral triangle's side length below `3`. -/
theorem triangular_packing_four {P : Finset ℝ²} {s : ℝ}
    (hP : P.card = triangular 4 - 1) (h : IsTriangularPacking P s) : (4 : ℝ) - 1 ≤ s := by
  norm_num
  have hcard9 : P.card = 9 := by rw [hP]; decide
  obtain ⟨hsep, V, hVcard, hside, hsub⟩ := h
  have hs : 0 ≤ s := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
    rw [← hside hu hv huv]
    exact dist_nonneg
  by_contra hlt
  have hs3 : s < 3 := lt_of_not_ge hlt
  obtain ⟨a, b, c, _, _, _, hVeq⟩ := Finset.card_eq_three.mp hVcard
  subst hVeq
  have hside' : ({a, b, c} : Set ℝ²).Pairwise (fun x y => dist x y = s) := by simpa using hside
  have hsub' : (P : Set ℝ²) ⊆ convexHull ℝ ({a, b, c} : Set ℝ²) := by simpa using hsub
  classical
  have hbary : ∀ x ∈ P, ∃ α β γ : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • c = x :=
    fun x hx => mem_convexHull_triple (hsub' hx)
  let αf : ℝ² → ℝ := fun x => if hx : x ∈ P then Classical.choose (hbary x hx) else 0
  let βf : ℝ² → ℝ := fun x =>
    if hx : x ∈ P then Classical.choose (Classical.choose_spec (hbary x hx)) else 0
  let γf : ℝ² → ℝ := fun x =>
    if hx : x ∈ P then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hbary x hx)))
    else 0
  have hspec : ∀ x ∈ P, 0 ≤ αf x ∧ 0 ≤ βf x ∧ 0 ≤ γf x ∧
      αf x + βf x + γf x = 1 ∧ αf x • a + βf x • b + γf x • c = x := fun x hx => by
    simp only [αf, βf, γf, dif_pos hx]
    exact Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hbary x hx)))
  have hCA : (P.filter (fun x => 2 / 3 ≤ αf x)).card ≤ 1 := by
    refine card_filter_le_one_of_diam_lt_one hsep _ fun x hx y hy hQx hQy => ?_
    obtain ⟨_, hβx, hγx, hsx, heqx⟩ := hspec x hx
    obtain ⟨_, hβy, hγy, hsy, heqy⟩ := hspec y hy
    rw [← heqx, ← heqy]
    have hd := dist_le_third_of_two_thirds_le hside' hs hβx hγx hsx hQx hβy hγy hsy hQy
    linarith
  have hCB : (P.filter (fun x => 2 / 3 ≤ βf x)).card ≤ 1 := by
    have hset : ({b, a, c} : Set ℝ²) = {a, b, c} := by ext z; simp; tauto
    refine card_filter_le_one_of_diam_lt_one hsep _ fun x hx y hy hQx hQy => ?_
    obtain ⟨hαx, _, hγx, hsx, heqx⟩ := hspec x hx
    obtain ⟨hαy, _, hγy, hsy, heqy⟩ := hspec y hy
    have heqx' : βf x • b + αf x • a + γf x • c = x :=
      (show βf x • b + αf x • a + γf x • c = αf x • a + βf x • b + γf x • c by
        ext i; simp only [PiLp.add_apply]; ring).trans heqx
    have heqy' : βf y • b + αf y • a + γf y • c = y :=
      (show βf y • b + αf y • a + γf y • c = αf y • a + βf y • b + γf y • c by
        ext i; simp only [PiLp.add_apply]; ring).trans heqy
    rw [← heqx', ← heqy']
    have hd := dist_le_third_of_two_thirds_le (hset ▸ hside') hs
      hαx hγx (by linarith) hQx hαy hγy (by linarith) hQy
    linarith
  have hCC : (P.filter (fun x => 2 / 3 ≤ γf x)).card ≤ 1 := by
    have hset : ({c, b, a} : Set ℝ²) = {a, b, c} := by ext z; simp; tauto
    refine card_filter_le_one_of_diam_lt_one hsep _ fun x hx y hy hQx hQy => ?_
    obtain ⟨hαx, hβx, _, hsx, heqx⟩ := hspec x hx
    obtain ⟨hαy, hβy, _, hsy, heqy⟩ := hspec y hy
    have heqx' : γf x • c + βf x • b + αf x • a = x :=
      (show γf x • c + βf x • b + αf x • a = αf x • a + βf x • b + γf x • c by
        ext i; simp only [PiLp.add_apply]; ring).trans heqx
    have heqy' : γf y • c + βf y • b + αf y • a = y :=
      (show γf y • c + βf y • b + αf y • a = αf y • a + βf y • b + γf y • c by
        ext i; simp only [PiLp.add_apply]; ring).trans heqy
    rw [← heqx', ← heqy']
    have hd := dist_le_third_of_two_thirds_le (hset ▸ hside') hs
      hβx hαx (by linarith) hQx hβy hαy (by linarith) hQy
    linarith
  let H := P.filter (fun x => αf x < 2 / 3 ∧ βf x < 2 / 3 ∧ γf x < 2 / 3)
  have hP_sub : P ⊆ H ∪ ((P.filter (fun x => 2 / 3 ≤ αf x) ∪
      P.filter (fun x => 2 / 3 ≤ βf x)) ∪ P.filter (fun x => 2 / 3 ≤ γf x)) := by
    intro x hx
    simp only [H, Finset.mem_union, Finset.mem_filter, hx, true_and]
    by_cases h1 : 2 / 3 ≤ αf x
    · exact Or.inr (Or.inl (Or.inl h1))
    · by_cases h2 : 2 / 3 ≤ βf x
      · exact Or.inr (Or.inl (Or.inr h2))
      · by_cases h3 : 2 / 3 ≤ γf x
        · exact Or.inr (Or.inr h3)
        · exact Or.inl ⟨lt_of_not_ge h1, lt_of_not_ge h2, lt_of_not_ge h3⟩
  have hcard_le := (Finset.card_le_card hP_sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hH6 : 6 ≤ H.card := by omega
  obtain ⟨S6, hS6_sub, hS6_card⟩ := Finset.exists_subset_card_eq hH6
  let e6 : Fin 6 ≃ S6 := (Fintype.equivFinOfCardEq (by simp [hS6_card])).symm
  let O : ℝ² := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
  have hO_ball : ∀ i : Fin 6, dist (e6 i).1 O ≤ s / 3 := fun i => by
    have hmemH : (e6 i).1 ∈ H := hS6_sub (e6 i).2
    rw [Finset.mem_filter] at hmemH
    obtain ⟨hα0, hβ0, hγ0, hs_eq, heq_x⟩ := hspec (e6 i).1 hmemH.1
    rw [← heq_x]
    exact dist_centroid_le_third hside' hs hα0 hβ0 hγ0 hs_eq
      hmemH.2.1.le hmemH.2.2.1.le hmemH.2.2.2.le
  obtain ⟨i, j, hij, hd_le⟩ :=
    six_points_disk_exists_dist_le O (by positivity : 0 ≤ s / 3) (fun t => (e6 t).1) hO_ball
  have hiP : (e6 i).1 ∈ P := (Finset.mem_filter.mp (hS6_sub (e6 i).2)).1
  have hjP : (e6 j).1 ∈ P := (Finset.mem_filter.mp (hS6_sub (e6 j).2)).1
  have hne_val : (e6 i).1 ≠ (e6 j).1 := fun h => hij (e6.injective (Subtype.ext h))
  have h1le : 1 ≤ dist (e6 i).1 (e6 j).1 := hsep hiP hjP hne_val
  linarith

/-- Unified resolution of `Arxiv.«math.0406252».triangular_packing` for all `2 ≤ k ≤ 4`. -/
theorem triangular_packing_of_le_four {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    {P : Finset ℝ²} {s : ℝ} (hP : P.card = triangular k - 1) (h : IsTriangularPacking P s) :
    (k : ℝ) - 1 ≤ s := by
  interval_cases k
  · have hm : ((1 : ℕ) : ℝ) ≤ s := h.nat_le_side (by rw [hP]; decide)
    norm_num at hm ⊢
    exact hm
  · exact triangular_packing_three hP h
  · exact triangular_packing_four hP h

end FourRowResolution

/-! ### Part 3: Global Tightness / Hexagonal Lattice Realization for Every `k ≥ 2` -/

section GlobalTightness

/-- Hexagonal lattice center `(i + j / 2, j * √3 / 2) ∈ ℝ²`. -/
noncomputable def hexPoint (i j : ℕ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun t =>
    if t = 0 then (i : ℝ) + (j : ℝ) / 2 else (j : ℝ) * (Real.sqrt 3 / 2))

private lemma hexPoint_zero (i j : ℕ) : hexPoint i j 0 = (i : ℝ) + (j : ℝ) / 2 := rfl

private lemma hexPoint_one (i j : ℕ) : hexPoint i j 1 = (j : ℝ) * (Real.sqrt 3 / 2) := rfl

private lemma hexPoint_injective : Function.Injective (fun p : ℕ × ℕ => hexPoint p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 : (j₁ : ℝ) * (Real.sqrt 3 / 2) = (j₂ : ℝ) * (Real.sqrt 3 / 2) :=
    congrArg (fun v : ℝ² => v 1) h
  have hsqrt : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hj_real : (j₁ : ℝ) = (j₂ : ℝ) := mul_right_cancel₀ (ne_of_gt hsqrt) h1
  have hj : j₁ = j₂ := Nat.cast_injective hj_real
  subst hj
  have h0 : (i₁ : ℝ) + (j₁ : ℝ) / 2 = (i₂ : ℝ) + (j₁ : ℝ) / 2 :=
    congrArg (fun v : ℝ² => v 0) h
  have hi_real : (i₁ : ℝ) = (i₂ : ℝ) := by linarith
  have hi : i₁ = i₂ := Nat.cast_injective hi_real
  subst hi
  rfl

private lemma hexPoint_dist_sq (i₁ j₁ i₂ j₂ : ℕ) :
    dist (hexPoint i₁ j₁) (hexPoint i₂ j₂) ^ 2 =
      ((i₁ : ℝ) - i₂) ^ 2 + ((i₁ : ℝ) - i₂) * ((j₁ : ℝ) - j₂) + ((j₁ : ℝ) - j₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    hexPoint_zero, hexPoint_zero, hexPoint_one, hexPoint_one]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc ((i₁ : ℝ) + (j₁ : ℝ) / 2 - ((i₂ : ℝ) + (j₂ : ℝ) / 2)) ^ 2 +
        ((j₁ : ℝ) * (Real.sqrt 3 / 2) - (j₂ : ℝ) * (Real.sqrt 3 / 2)) ^ 2
      = ((i₁ : ℝ) - i₂ + ((j₁ : ℝ) - j₂) / 2) ^ 2 +
        (((j₁ : ℝ) - j₂) ^ 2 / 4) * (Real.sqrt 3) ^ 2 := by ring
    _ = ((i₁ : ℝ) - i₂) ^ 2 + ((i₁ : ℝ) - i₂) * ((j₁ : ℝ) - j₂) + ((j₁ : ℝ) - j₂) ^ 2 := by
        rw [h3]; ring

private lemma one_le_dist_hexPoint {p q : ℕ × ℕ} (hne : p ≠ q) :
    1 ≤ dist (hexPoint p.1 p.2) (hexPoint q.1 q.2) := by
  let di : ℤ := (p.1 : ℤ) - q.1
  let dj : ℤ := (p.2 : ℤ) - q.2
  have hnot0 : di ≠ 0 ∨ dj ≠ 0 := by
    by_contra hall
    have h1 : di = 0 := by tauto
    have h2 : dj = 0 := by tauto
    have hp1 : p.1 = q.1 := by omega
    have hp2 : p.2 = q.2 := by omega
    exact hne (Prod.ext hp1 hp2)
  have sq_pos_of_ne0 : ∀ z : ℤ, z ≠ 0 → 1 ≤ z ^ 2 := fun z hz => by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have : z ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ z := by omega
      nlinarith
  have hposZ : (1 : ℤ) ≤ di ^ 2 + di * dj + dj ^ 2 := by
    have h4 : 4 * (di ^ 2 + di * dj + dj ^ 2) = (2 * di + dj) ^ 2 + 3 * dj ^ 2 := by ring
    rcases hnot0 with hdi | hdj
    · by_cases hdj0 : dj = 0
      · have h1 : 1 ≤ di ^ 2 := sq_pos_of_ne0 di hdi
        rw [hdj0]
        linarith
      · have h1 : 1 ≤ dj ^ 2 := sq_pos_of_ne0 dj hdj0
        have h0 : 0 ≤ (2 * di + dj) ^ 2 := sq_nonneg _
        omega
    · have h1 : 1 ≤ dj ^ 2 := sq_pos_of_ne0 dj hdj
      have h0 : 0 ≤ (2 * di + dj) ^ 2 := sq_nonneg _
      omega
  have hposR : (1 : ℝ) ≤ ((p.1 : ℝ) - q.1) ^ 2 + ((p.1 : ℝ) - q.1) * ((p.2 : ℝ) - q.2) +
      ((p.2 : ℝ) - q.2) ^ 2 := by
    have hcast : (((di ^ 2 + di * dj + dj ^ 2 : ℤ) : ℝ)) =
        ((p.1 : ℝ) - q.1) ^ 2 + ((p.1 : ℝ) - q.1) * ((p.2 : ℝ) - q.2) +
          ((p.2 : ℝ) - q.2) ^ 2 := by
      dsimp [di, dj]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hposZ
  have hsq : 1 ≤ dist (hexPoint p.1 p.2) (hexPoint q.1 q.2) ^ 2 := by
    rw [hexPoint_dist_sq]
    exact hposR
  nlinarith [dist_nonneg (x := hexPoint p.1 p.2) (y := hexPoint q.1 q.2)]

private def triCoords (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k)

private lemma card_triCoords : ∀ k : ℕ, (triCoords k).card = triangular k
  | 0 => rfl
  | k + 1 => by
    let diag : Finset (ℕ × ℕ) := (Finset.range (k + 1)).image (fun i => (i, k - i))
    have hdisj : Disjoint (triCoords k) diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [triCoords, Finset.mem_filter] at hp1
      rw [Finset.mem_image] at hp2
      obtain ⟨i, hi, rfl⟩ := hp2
      rw [Finset.mem_range] at hi
      omega
    have hunion : triCoords (k + 1) = triCoords k ∪ diag := by
      ext ⟨i, j⟩
      simp only [triCoords, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, hij⟩
        by_cases hlt : i + j < k
        · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
        · exact Or.inr ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨⟨_, _⟩, hlt⟩ | ⟨a, ha, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨ha, by omega⟩, by omega⟩
    have hdiag_card : diag.card = k + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_triCoords k, hdiag_card, triangular,
      triangular]
    change k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have h2' : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

/-- **Full Hexagonal Rack Existence Theorem (`∀ k ≥ 2`):**
For every `k ≥ 2`, there exists a `T_k`-point configuration in `ℝ²` satisfying
`IsTriangularPacking P ((k : ℝ) - 1)`. -/
theorem exists_full_triangular_rack (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : Finset ℝ², P.card = triangular k ∧ IsTriangularPacking P ((k : ℝ) - 1) := by
  classical
  let P := (triCoords k).image (fun p => hexPoint p.1 p.2)
  have hPcard : P.card = triangular k := by
    rw [Finset.card_image_of_injective _ hexPoint_injective, card_triCoords]
  let m := k - 1
  have hm_pos : 0 < m := by omega
  have hm_real : (m : ℝ) = (k : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  let a := hexPoint 0 0
  let b := hexPoint m 0
  let c := hexPoint 0 m
  have hab : dist a b = (k : ℝ) - 1 := by
    have hsq : dist a b ^ 2 = ((m : ℝ)) ^ 2 := by
      rw [hexPoint_dist_sq]; simp
    have : dist a b = (m : ℝ) := by
      nlinarith [dist_nonneg (x := a) (y := b), (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
    rw [this, hm_real]
  have hac : dist a c = (k : ℝ) - 1 := by
    have hsq : dist a c ^ 2 = ((m : ℝ)) ^ 2 := by
      rw [hexPoint_dist_sq]; simp
    have : dist a c = (m : ℝ) := by
      nlinarith [dist_nonneg (x := a) (y := c), (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
    rw [this, hm_real]
  have hbc : dist b c = (k : ℝ) - 1 := by
    have hsq : dist b c ^ 2 = ((m : ℝ)) ^ 2 := by
      rw [hexPoint_dist_sq]; simp; ring
    have : dist b c = (m : ℝ) := by
      nlinarith [dist_nonneg (x := b) (y := c), (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
    rw [this, hm_real]
  have hs_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hne_ab : a ≠ b := dist_pos.mp (by rw [hab]; exact hs_pos)
  have hne_ac : a ≠ c := dist_pos.mp (by rw [hac]; exact hs_pos)
  have hne_bc : b ≠ c := dist_pos.mp (by rw [hbc]; exact hs_pos)
  refine ⟨P, hPcard, ?_, {a, b, c}, Finset.card_triple_eq_three_iff.mpr ⟨hne_ab, hne_ac, hne_bc⟩,
    ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨p, _, rfl⟩ := hx
    obtain ⟨q, _, rfl⟩ := hy
    exact one_le_dist_hexPoint (fun h => hxy (congrArg (fun z => hexPoint z.1 z.2) h))
  · rw [Finset.coe_insert, Finset.coe_pair, Set.pairwise_insert, Set.pairwise_pair]
    refine ⟨fun _ => ⟨hbc, (dist_comm c b).trans hbc⟩, ?_⟩
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨hab, (dist_comm b a).trans hab⟩
    · exact ⟨hac, (dist_comm c a).trans hac⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := hx
    rw [triCoords, Finset.mem_filter] at hp
    have hij_le : i + j ≤ m := by dsimp [m]; omega
    let w_a : ℝ := ((m - (i + j) : ℕ) : ℝ) / (m : ℝ)
    let w_b : ℝ := (i : ℝ) / (m : ℝ)
    let w_c : ℝ := (j : ℝ) / (m : ℝ)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm_pos)
    have hw_sum : w_a + w_b + w_c = 1 := by
      dsimp [w_a, w_b, w_c]
      rw [Nat.cast_sub hij_le, Nat.cast_add]
      field_simp
      ring
    have hex_combo : hexPoint i j = w_a • a + w_b • b + w_c • c := by
      ext t
      fin_cases t
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hexPoint_zero, a, b, c, w_a, w_b, w_c]
        field_simp
        ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hexPoint_one, a, b, c, w_a, w_b, w_c]
        field_simp
        ring
    rw [hex_combo, Finset.coe_insert, Finset.coe_pair]
    have hmem_comb : ∀ (u₁ u₂ u₃ : ℝ), 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ u₃ → u₁ + u₂ + u₃ = 1 →
        u₁ • a + u₂ • b + u₃ • c ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
      intro u₁ u₂ u₃ hu₁ hu₂ hu₃ hus
      have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set ℝ²) :=
        subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set ℝ²) :=
        subset_convexHull ℝ _ (by simp)
      have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set ℝ²) :=
        subset_convexHull ℝ _ (by simp)
      by_cases h23 : u₂ + u₃ = 0
      · have hu₂0 : u₂ = 0 := by linarith
        have hu₃0 : u₃ = 0 := by linarith
        have hu₁1 : u₁ = 1 := by linarith
        subst hu₂0; subst hu₃0; subst hu₁1
        simpa using ha_mem
      · have h23_pos : 0 < u₂ + u₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
        let q := (u₂ / (u₂ + u₃)) • b + (u₃ / (u₂ + u₃)) • c
        have hq_mem : q ∈ convexHull ℝ ({a, b, c} : Set ℝ²) :=
          (convex_convexHull ℝ ({a, b, c} : Set ℝ²)) hb_mem hc_mem
            (by positivity) (by positivity) (by field_simp)
        have hcomb_mem := (convex_convexHull ℝ ({a, b, c} : Set ℝ²)) ha_mem hq_mem
          hu₁ h23_pos.le (by linarith)
        have hrew : u₁ • a + (u₂ + u₃) • q = u₁ • a + u₂ • b + u₃ • c := by
          dsimp [q]
          ext idx
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp
          ring
        rwa [hrew] at hcomb_mem
    exact hmem_comb w_a w_b w_c (by positivity) (by positivity) (by positivity) hw_sum

/-- **Global Sharpness of `triangular_packing` (`∀ k ≥ 2`):**
For every `k ≥ 2`, there exists a `(triangular k - 1)`-point configuration in `ℝ²` satisfying
`IsTriangularPacking P ((k : ℝ) - 1)`, proving the conjectured bound `(k : ℝ) - 1` cannot be
increased for any `k ≥ 2`. -/
theorem exists_triangular_packing_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : Finset ℝ², P.card = triangular k - 1 ∧ IsTriangularPacking P ((k : ℝ) - 1) := by
  classical
  obtain ⟨Q, hQcard, hsep, V, hVcard, hVside, hQsub⟩ := exists_full_triangular_rack k hk
  have hQne : Q.Nonempty := Finset.card_pos.mp (by
    rw [hQcard, triangular]
    have : 6 ≤ k * (k + 1) := by nlinarith
    omega)
  obtain ⟨x, hx⟩ := hQne
  refine ⟨Q.erase x, ?_, ?_, V, hVcard, hVside, ?_⟩
  · rw [Finset.card_erase_of_mem hx, hQcard]
  · exact hsep.mono (by intro z hz; exact Finset.mem_of_mem_erase hz)
  · exact Set.Subset.trans (by intro z hz; exact Finset.mem_of_mem_erase hz) hQsub

end GlobalTightness

end Arxiv.«math.0406252».Track10
