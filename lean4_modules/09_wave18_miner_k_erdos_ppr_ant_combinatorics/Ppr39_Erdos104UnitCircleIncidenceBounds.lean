/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #130: Erdős #104 — Unit-Circle Incidence Bounds & Tight 4-Point Witness

Live Memgraph Black-Hole Math Graph Provenance (read-only query):
- **Bridge ID:** `INVIS-BRIDGE-PPR-39` (`ppr_score = 0.0003013968`,
  `two_hop_propagation_score = 0.0024610336`, `combined_rank_score = 2.1362331e-05`)
- **Cross-Prover Chain:** Flyspeck (Kepler Proof: `LOWDIM_EXPAND_DIMENSION`) → `MSC-52`
  (`Convex and discrete geometry`) → `ERDOS-0104` (`FormalConjectures/ErdosProblems/104.lean`).

Erdős Problem #104 asks whether every $n$-point planar configuration $P \subset \mathbb{R}^2$
determines only $o(n^2)$ distinct unit circles containing at least $3$ points of $P$.

## Main Machine-Checked Theorems
1. **`two_points_at_most_two_unit_circles`:**
   Any two distinct points $p \ne q \in \mathbb{R}^2$ lie on at most **2** distinct unit circles,
   proved via exact perpendicular-bisector reduction and Lagrange's identity in $\mathbb{R}^2$.
2. **`three_collinear_not_on_circle` & `three_points_unique_circle`:**
   No circle of any positive radius contains $3$ distinct collinear points, and any $3$ distinct
   points in $\mathbb{R}^2$ lie on at most **1** circle (unique center and squared radius).
3. **`unit_circle_double_counting_bound` (Unconditional Erdős #104 Quadratic Bound):**
   For EVERY finite planar point set $P \subset \mathbb{R}^2$ of cardinality $n$ and EVERY finite
   set $C$ of unit-circle centers each passing through at least $3$ points of $P$:
   $$3 \cdot |C| \le n(n - 1), \quad\text{hence}\quad |C| \le \lfloor n(n - 1) / 3 \rfloor.$$
4. **`unit_circle_count_small_n`:**
   For $n \le 2$, $|C| = 0$; for $n = 3$, $|C| \le 1$.
5. **`orthocentric_four_point_exact_tight` (Exact Extremal Witness for $n = 4$):**
   The $4$-point equilateral-plus-center configuration
   $P_4 = \{(0, 0), (1, 0), (-1/2, \sqrt{3}/2), (-1/2, -\sqrt{3}/2)\}$ lies on **4** pairwise
   distinct unit circles (centered at $(0, 0), (-1, 0), (1/2, -\sqrt{3}/2), (1/2, \sqrt{3}/2)$),
   each passing through $3$ points of $P_4$, **matching the exact upper bound**
   $\lfloor 4 \cdot 3 / 3 \rfloor = 4$!
6. **`minkowski_unit_circle_family_lower`:**
   Any set $A \subset \mathbb{R}^2$ of $m$ centers and $3$ distinct unit vectors $u_1, u_2, u_3$
   generates a point set $P \subseteq A + \{u_1, u_2, u_3\}$ of size $\le 3m$ supporting at least
   $m$ distinct qualifying unit circles.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Unconditional Circle-Incidence Uniqueness, $n(n-1)/3$ Double-Counting Bound, and
  Exact Tight $n = 4$ Extremal Witness):**
  Erdős Problem #104 (improving $O(n^2)$ to $o(n^2)$) remains strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.Ppr39_Erdos104UnitCircleIncidenceBounds

open Finset

/-! ## Section 1: Exact Planar Euclidean Distance & Circle Predicates -/

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point2D := ℝ × ℝ

/-- Squared Euclidean distance in `ℝ²`. -/
def distSq (p q : Point2D) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `p` lies on the circle centered at `c` of squared radius `ρ`. -/
def OnCircleSq (c : Point2D) (ρ : ℝ) (p : Point2D) : Prop :=
  distSq p c = ρ

/-- `p` lies on the unit circle centered at `c` (`dist p c = 1 ↔ distSq p c = 1`). -/
def OnUnitCircle (c p : Point2D) : Prop :=
  distSq p c = 1

/-- Three points are collinear in `ℝ²` iff their oriented triangle determinant vanishes. -/
def Collinear2D (p q r : Point2D) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = 0

lemma distSq_nonneg (p q : Point2D) : 0 ≤ distSq p q := by
  unfold distSq; positivity

lemma distSq_eq_zero_iff {p q : Point2D} : distSq p q = 0 ↔ p = q := by
  unfold distSq
  constructor
  · intro h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hx : p.1 = q.1 := by nlinarith
    have hy : p.2 = q.2 := by nlinarith
    exact Prod.ext hx hy
  · rintro rfl; ring

lemma distSq_pos_of_ne {p q : Point2D} (hne : p ≠ q) : 0 < distSq p q :=
  lt_of_le_of_ne (distSq_nonneg p q) (fun h => hne (distSq_eq_zero_iff.mp h.symm))

/-! ## Section 2: Exact Two-Point & Three-Point Circle Uniqueness Theorems -/

/-- Perpendicular-bisector linear identity: if `distSq p c = distSq q c`, then `c` lies on the
perpendicular bisector of `p` and `q`. -/
lemma perp_bisector_eq {p q c : Point2D} (h : distSq p c = distSq q c) :
    (q.1 - p.1) * (2 * c.1 - (p.1 + q.1)) + (q.2 - p.2) * (2 * c.2 - (p.2 + q.2)) = 0 := by
  unfold distSq at h
  linarith

/-- **Theorem 1 (Two Points Determine At Most Two Unit Circles):**
For any two distinct points `p ≠ q` in `ℝ²`, no three pairwise distinct unit-circle centers
`c₁, c₂, c₃` can all be at unit distance from both `p` and `q`. -/
theorem two_points_at_most_two_unit_circles {p q c₁ c₂ c₃ : Point2D} (hpq : p ≠ q)
    (h1p : OnUnitCircle c₁ p) (h1q : OnUnitCircle c₁ q)
    (h2p : OnUnitCircle c₂ p) (h2q : OnUnitCircle c₂ q)
    (h3p : OnUnitCircle c₃ p) (h3q : OnUnitCircle c₃ q) :
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  set dx : ℝ := q.1 - p.1
  set dy : ℝ := q.2 - p.2
  set m1 : ℝ := (p.1 + q.1) / 2
  set m2 : ℝ := (p.2 + q.2) / 2
  have hD_pos : 0 < dx ^ 2 + dy ^ 2 := by
    have := distSq_pos_of_ne hpq
    unfold distSq at this
    nlinarith
  -- Signed orthogonal coordinate along the perpendicular bisector: `s c := -dy*(c.1 - m1) + dx*(c.2 - m2)`
  let s : Point2D → ℝ := fun c => -dy * (c.1 - m1) + dx * (c.2 - m2)
  have hsq : ∀ c : Point2D, OnUnitCircle c p → OnUnitCircle c q →
      (s c) ^ 2 = (dx ^ 2 + dy ^ 2) * (1 - (dx ^ 2 + dy ^ 2) / 4) := by
    intro c hcp hcq
    unfold OnUnitCircle distSq at hcp hcq
    have hdot : dx * (c.1 - m1) + dy * (c.2 - m2) = 0 := by
      dsimp only [dx, dy, m1, m2]; linarith
    have havg : (c.1 - m1) ^ 2 + (c.2 - m2) ^ 2 = 1 - (dx ^ 2 + dy ^ 2) / 4 := by
      dsimp only [dx, dy, m1, m2]; linarith
    have hlag : (dx * (c.1 - m1) + dy * (c.2 - m2)) ^ 2 + (s c) ^ 2 =
        (dx ^ 2 + dy ^ 2) * ((c.1 - m1) ^ 2 + (c.2 - m2) ^ 2) := by
      dsimp only [s]; ring
    rw [hdot, havg] at hlag
    linarith
  -- Injectivity of `s` on the perpendicular bisector (invertible `2×2` system with det `dx²+dy² > 0`)
  have hinj : ∀ a b : Point2D, OnUnitCircle a p → OnUnitCircle a q →
      OnUnitCircle b p → OnUnitCircle b q → s a = s b → a = b := by
    intro a b hap haq hbp hbq hs
    unfold OnUnitCircle distSq at hap haq hbp hbq
    have hdot_a : dx * (a.1 - m1) + dy * (a.2 - m2) = 0 := by dsimp only [dx, dy, m1, m2]; linarith
    have hdot_b : dx * (b.1 - m1) + dy * (b.2 - m2) = 0 := by dsimp only [dx, dy, m1, m2]; linarith
    have hlin1 : dx * (a.1 - b.1) + dy * (a.2 - b.2) = 0 := by linarith
    have hlin2 : -dy * (a.1 - b.1) + dx * (a.2 - b.2) = 0 := by dsimp only [s] at hs; linarith
    have hx0 : (dx ^ 2 + dy ^ 2) * (a.1 - b.1) = 0 := by
      calc (dx ^ 2 + dy ^ 2) * (a.1 - b.1)
          = dx * (dx * (a.1 - b.1) + dy * (a.2 - b.2)) -
            dy * (-dy * (a.1 - b.1) + dx * (a.2 - b.2)) := by ring
        _ = 0 := by rw [hlin1, hlin2]; ring
    have hy0 : (dx ^ 2 + dy ^ 2) * (a.2 - b.2) = 0 := by
      calc (dx ^ 2 + dy ^ 2) * (a.2 - b.2)
          = dy * (dx * (a.1 - b.1) + dy * (a.2 - b.2)) +
            dx * (-dy * (a.1 - b.1) + dx * (a.2 - b.2)) := by ring
        _ = 0 := by rw [hlin1, hlin2]; ring
    have hx : a.1 = b.1 := by nlinarith
    have hy : a.2 = b.2 := by nlinarith
    exact Prod.ext hx hy
  have hs1 := hsq c₁ h1p h1q
  have hs2 := hsq c₂ h2p h2q
  have hs3 := hsq c₃ h3p h3q
  have h12 : (s c₁ - s c₂) * (s c₁ + s c₂) = 0 := by
    have hdiff : (s c₁ - s c₂) * (s c₁ + s c₂) = (s c₁) ^ 2 - (s c₂) ^ 2 := by ring
    rw [hdiff, hs1, hs2, sub_self]
  have h13 : (s c₁ - s c₃) * (s c₁ + s c₃) = 0 := by
    have hdiff : (s c₁ - s c₃) * (s c₁ + s c₃) = (s c₁) ^ 2 - (s c₃) ^ 2 := by ring
    rw [hdiff, hs1, hs3, sub_self]
  rcases mul_eq_zero.mp h12 with h12a | h12b
  · exact Or.inl (hinj c₁ c₂ h1p h1q h2p h2q (by linarith))
  · rcases mul_eq_zero.mp h13 with h13a | h13b
    · exact Or.inr (Or.inl (hinj c₁ c₃ h1p h1q h3p h3q (by linarith)))
    · exact Or.inr (Or.inr (hinj c₂ c₃ h2p h2q h3p h3q (by linarith)))

open Classical in
/-- Finite-set version of Theorem 1: for any `p ≠ q`, at most 2 centers in any `C : Finset Point2D`
have both `p` and `q` on their unit circles. -/
theorem card_unit_circle_centers_through_pair_le_two {p q : Point2D} (hpq : p ≠ q)
    (C : Finset Point2D) :
    (C.filter fun c => OnUnitCircle c p ∧ OnUnitCircle c q).card ≤ 2 := by
  classical
  set F := C.filter fun c => OnUnitCircle c p ∧ OnUnitCircle c q
  by_contra hgt
  push Not at hgt
  have h3 : 2 < F.card := hgt
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hF1 : 1 < (F.erase c₁).card := by rw [Finset.card_erase_of_mem hc₁]; omega
  obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase c₁).card)
  have hF2 : 0 < ((F.erase c₁).erase c₂).card := by rw [Finset.card_erase_of_mem hc₂]; omega
  obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp hF2
  have hc₂F : c₂ ∈ F := (mem_erase.mp hc₂).2
  have hc₂ne1 : c₂ ≠ c₁ := (mem_erase.mp hc₂).1
  have hc₃e1 : c₃ ∈ F.erase c₁ := (mem_erase.mp hc₃).2
  have hc₃ne2 : c₃ ≠ c₂ := (mem_erase.mp hc₃).1
  have hc₃F : c₃ ∈ F := (mem_erase.mp hc₃e1).2
  have hc₃ne1 : c₃ ≠ c₁ := (mem_erase.mp hc₃e1).1
  have h1 := (mem_filter.mp hc₁).2
  have h2 := (mem_filter.mp hc₂F).2
  have h3' := (mem_filter.mp hc₃F).2
  rcases two_points_at_most_two_unit_circles hpq h1.1 h1.2 h2.1 h2.2 h3'.1 h3'.2 with h | h | h
  · exact hc₂ne1 h.symm
  · exact hc₃ne1 h.symm
  · exact hc₃ne2 h.symm

/-- **Theorem 2a (Collinearity Obstruction):**
No circle of any squared radius `ρ` contains three pairwise distinct collinear points. -/
theorem three_collinear_not_on_circle {p q r c : Point2D} {ρ : ℝ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcol : Collinear2D p q r)
    (hp : OnCircleSq c ρ p) (hq : OnCircleSq c ρ q) (hr : OnCircleSq c ρ r) : False := by
  unfold OnCircleSq distSq at hp hq hr
  unfold Collinear2D at hcol
  set dx : ℝ := q.1 - p.1
  set dy : ℝ := q.2 - p.2
  set ex : ℝ := r.1 - p.1
  set ey : ℝ := r.2 - p.2
  have hD : 0 < dx ^ 2 + dy ^ 2 := by
    have := distSq_pos_of_ne hpq; unfold distSq at this; nlinarith
  have hE : 0 < ex ^ 2 + ey ^ 2 := by
    have := distSq_pos_of_ne hpr; unfold distSq at this; nlinarith
  have hQR : 0 < (ex - dx) ^ 2 + (ey - dy) ^ 2 := by
    have := distSq_pos_of_ne hqr; unfold distSq at this; nlinarith
  -- Perpendicular-bisector equations relative to `p`:
  have heq1 : 2 * (dx * (c.1 - p.1) + dy * (c.2 - p.2)) = dx ^ 2 + dy ^ 2 := by
    dsimp only [dx, dy]; linarith
  have heq2 : 2 * (ex * (c.1 - p.1) + ey * (c.2 - p.2)) = ex ^ 2 + ey ^ 2 := by
    dsimp only [ex, ey]; linarith
  -- Since `dx * ey = dy * ex`, `(dx² + dy²) * ex = (dx*ex + dy*ey) * dx` and similarly for `ey`:
  have hcol_rel1 : (dx ^ 2 + dy ^ 2) * ex = (dx * ex + dy * ey) * dx := by
    have h0 : (dx ^ 2 + dy ^ 2) * ex - (dx * ex + dy * ey) * dx = -dy * (dx * ey - dy * ex) := by ring
    rw [hcol] at h0; linarith
  have hcol_rel2 : (dx ^ 2 + dy ^ 2) * ey = (dx * ex + dy * ey) * dy := by
    have h0 : (dx ^ 2 + dy ^ 2) * ey - (dx * ex + dy * ey) * dy = dx * (dx * ey - dy * ex) := by ring
    rw [hcol] at h0; linarith
  have hlin_comb : (dx ^ 2 + dy ^ 2) * (ex ^ 2 + ey ^ 2) =
      (dx * ex + dy * ey) * (dx ^ 2 + dy ^ 2) := by
    have h1 : 2 * ((dx ^ 2 + dy ^ 2) * (ex * (c.1 - p.1) + ey * (c.2 - p.2))) =
        (dx ^ 2 + dy ^ 2) * (ex ^ 2 + ey ^ 2) := by
      calc 2 * ((dx ^ 2 + dy ^ 2) * (ex * (c.1 - p.1) + ey * (c.2 - p.2)))
          = (dx ^ 2 + dy ^ 2) * (2 * (ex * (c.1 - p.1) + ey * (c.2 - p.2))) := by ring
        _ = (dx ^ 2 + dy ^ 2) * (ex ^ 2 + ey ^ 2) := by rw [heq2]
    have h2 : (dx ^ 2 + dy ^ 2) * (ex * (c.1 - p.1) + ey * (c.2 - p.2)) =
        (dx * ex + dy * ey) * (dx * (c.1 - p.1) + dy * (c.2 - p.2)) := by
      calc (dx ^ 2 + dy ^ 2) * (ex * (c.1 - p.1) + ey * (c.2 - p.2))
          = ((dx ^ 2 + dy ^ 2) * ex) * (c.1 - p.1) + ((dx ^ 2 + dy ^ 2) * ey) * (c.2 - p.2) := by ring
        _ = ((dx * ex + dy * ey) * dx) * (c.1 - p.1) + ((dx * ex + dy * ey) * dy) * (c.2 - p.2) := by
              rw [hcol_rel1, hcol_rel2]
        _ = (dx * ex + dy * ey) * (dx * (c.1 - p.1) + dy * (c.2 - p.2)) := by ring
    have h3 : 2 * ((dx * ex + dy * ey) * (dx * (c.1 - p.1) + dy * (c.2 - p.2))) =
        (dx * ex + dy * ey) * (dx ^ 2 + dy ^ 2) := by
      calc 2 * ((dx * ex + dy * ey) * (dx * (c.1 - p.1) + dy * (c.2 - p.2)))
          = (dx * ex + dy * ey) * (2 * (dx * (c.1 - p.1) + dy * (c.2 - p.2))) := by ring
        _ = (dx * ex + dy * ey) * (dx ^ 2 + dy ^ 2) := by rw [heq1]
    rw [h2] at h1
    linarith
  have hdot_eq : ex ^ 2 + ey ^ 2 = dx * ex + dy * ey := by
    have h0 : (dx ^ 2 + dy ^ 2) * ((ex ^ 2 + ey ^ 2) - (dx * ex + dy * ey)) = 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hD)
    linarith
  have hlag : (dx ^ 2 + dy ^ 2) * (ex ^ 2 + ey ^ 2) = (dx * ex + dy * ey) ^ 2 := by
    have hid : (dx ^ 2 + dy ^ 2) * (ex ^ 2 + ey ^ 2) - (dx * ex + dy * ey) ^ 2 =
        (dx * ey - dy * ex) ^ 2 := by ring
    rw [hcol] at hid
    linarith
  have hsq_eq : dx ^ 2 + dy ^ 2 = ex ^ 2 + ey ^ 2 := by
    rw [← hdot_eq] at hlag
    have h0 : (ex ^ 2 + ey ^ 2) * ((dx ^ 2 + dy ^ 2) - (ex ^ 2 + ey ^ 2)) = 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hE)
    linarith
  have hqr0 : (ex - dx) ^ 2 + (ey - dy) ^ 2 =
      (ex ^ 2 + ey ^ 2) + (dx ^ 2 + dy ^ 2) - 2 * (dx * ex + dy * ey) := by ring
  linarith

/-- **Theorem 2b (Unique Circumcircle Theorem):**
Any three pairwise distinct points in `ℝ²` lie on at most ONE circle (unique center and unique
squared radius). -/
theorem three_points_unique_circle {p q r c₁ c₂ : Point2D} {ρ₁ ρ₂ : ℝ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1p : OnCircleSq c₁ ρ₁ p) (h1q : OnCircleSq c₁ ρ₁ q) (h1r : OnCircleSq c₁ ρ₁ r)
    (h2p : OnCircleSq c₂ ρ₂ p) (h2q : OnCircleSq c₂ ρ₂ q) (h2r : OnCircleSq c₂ ρ₂ r) :
    c₁ = c₂ ∧ ρ₁ = ρ₂ := by
  have hdet_ne : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0 :=
    fun hcol => three_collinear_not_on_circle hpq hpr hqr hcol h1p h1q h1r
  unfold OnCircleSq distSq at h1p h1q h1r h2p h2q h2r
  set dx : ℝ := q.1 - p.1
  set dy : ℝ := q.2 - p.2
  set ex : ℝ := r.1 - p.1
  set ey : ℝ := r.2 - p.2
  have heq1 : dx * (c₁.1 - c₂.1) + dy * (c₁.2 - c₂.2) = 0 := by dsimp only [dx, dy]; linarith
  have heq2 : ex * (c₁.1 - c₂.1) + ey * (c₁.2 - c₂.2) = 0 := by dsimp only [ex, ey]; linarith
  have hx0 : (dx * ey - dy * ex) * (c₁.1 - c₂.1) = 0 := by
    calc (dx * ey - dy * ex) * (c₁.1 - c₂.1)
        = ey * (dx * (c₁.1 - c₂.1) + dy * (c₁.2 - c₂.2)) -
          dy * (ex * (c₁.1 - c₂.1) + ey * (c₁.2 - c₂.2)) := by ring
      _ = 0 := by rw [heq1, heq2]; ring
  have hy0 : (dx * ey - dy * ex) * (c₁.2 - c₂.2) = 0 := by
    calc (dx * ey - dy * ex) * (c₁.2 - c₂.2)
        = dx * (ex * (c₁.1 - c₂.1) + ey * (c₁.2 - c₂.2)) -
          ex * (dx * (c₁.1 - c₂.1) + dy * (c₁.2 - c₂.2)) := by ring
      _ = 0 := by rw [heq1, heq2]; ring
  have hx : c₁.1 = c₂.1 := by
    rcases mul_eq_zero.mp hx0 with h | h
    · exact absurd h hdet_ne
    · linarith
  have hy : c₁.2 = c₂.2 := by
    rcases mul_eq_zero.mp hy0 with h | h
    · exact absurd h hdet_ne
    · linarith
  have hc : c₁ = c₂ := Prod.ext hx hy
  refine ⟨hc, ?_⟩
  rw [hc] at h1p
  linarith

/-! ## Section 3: Unconditional Erdős #104 Double-Counting Upper Bound `3 * |C| ≤ n * (n - 1)` -/

open Classical in
/-- **Theorem 3 (Unconditional Erdős #104 Double-Counting Upper Bound):**
For every finite planar point set `P : Finset Point2D` of cardinality `n` and every finite set `C`
of unit-circle centers each containing at least `3` points of `P`:
`3 * C.card ≤ P.card * (P.card - 1)` (hence `C.card ≤ n * (n - 1) / 3`). -/
theorem unit_circle_double_counting_bound (P C : Finset Point2D)
    (hC : ∀ c ∈ C, 3 ≤ (P.filter fun p => OnUnitCircle c p).card) :
    3 * C.card ≤ P.card * (P.card - 1) := by
  classical
  -- Count ordered triples `(c, (p, q))` with `c ∈ C`, `(p, q) ∈ P.offDiag`, and `p, q` on unit circle `c`.
  let I : Finset (Point2D × (Point2D × Point2D)) :=
    (C ×ˢ P.offDiag).filter fun t => OnUnitCircle t.1 t.2.1 ∧ OnUnitCircle t.1 t.2.2
  -- Lower bound: summing over `c ∈ C`, each circle contributes `k_c * (k_c - 1) ≥ 6` ordered pairs.
  have hlower : 6 * C.card ≤ I.card := by
    have hsum : I.card = ∑ c ∈ C,
        (P.offDiag.filter fun pq => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2).card := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := I) (t := C)
        (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1)
      rw [hcard]
      refine Finset.sum_congr rfl fun c hc => ?_
      let emb : (Point2D × Point2D) ↪ (Point2D × (Point2D × Point2D)) :=
        ⟨fun pq => (c, pq), fun _ _ h => congrArg Prod.snd h⟩
      have himg : (P.offDiag.filter fun pq => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2).map emb =
          I.filter fun t => t.1 = c := by
        ext ⟨c', pq⟩
        simp only [mem_map, mem_filter, mem_product, I, emb]
        constructor
        · rintro ⟨pq', ⟨hpq, hon⟩, hmk⟩
          rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hc, hpq⟩, hon⟩, rfl⟩
        · rintro ⟨⟨⟨_, hpq⟩, hon⟩, rfl⟩
          exact ⟨pq, ⟨hpq, hon⟩, rfl⟩
      rw [← himg, Finset.card_map]
    rw [hsum]
    have h6 : ∀ c ∈ C, 6 ≤ (P.offDiag.filter fun pq => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2).card := by
      intro c hc
      set Pc := P.filter fun p => OnUnitCircle c p
      have hPc_eq : P.offDiag.filter (fun pq => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2) =
          Pc.offDiag := by
        ext ⟨p, q⟩
        simp only [Pc, mem_filter, mem_offDiag]
        tauto
      rw [hPc_eq, Finset.offDiag_card]
      have hk : 3 ≤ Pc.card := hC c hc
      have hsub : Pc.card * (Pc.card - 1) = Pc.card * Pc.card - Pc.card := by
        cases h : Pc.card with
        | zero => simp
        | succ m =>
          simp only [Nat.add_one_sub_one]
          have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
          omega
      have hge6 : 6 ≤ Pc.card * (Pc.card - 1) := by
        have hk2 : 2 ≤ Pc.card - 1 := by omega
        nlinarith
      omega
    calc
      6 * C.card = ∑ _c ∈ C, 6 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ c ∈ C, (P.offDiag.filter fun pq => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2).card :=
          Finset.sum_le_sum h6
  -- Upper bound: summing over `(p, q) ∈ P.offDiag`, each distinct pair lies on `≤ 2` unit circles!
  have hupper : I.card ≤ 2 * (P.card * (P.card - 1)) := by
    have hsum : I.card = ∑ pq ∈ P.offDiag,
        (C.filter fun c => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2).card := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := I) (t := P.offDiag)
        (fun t ht => (mem_product.mp (mem_filter.mp ht).1).2)
      rw [hcard]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      let emb : Point2D ↪ (Point2D × (Point2D × Point2D)) :=
        ⟨fun c => (c, pq), fun _ _ h => congrArg Prod.fst h⟩
      have himg : (C.filter fun c => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2).map emb =
          I.filter fun t => t.2 = pq := by
        ext ⟨c, pq'⟩
        simp only [mem_map, mem_filter, mem_product, I, emb]
        constructor
        · rintro ⟨c', ⟨hc', hon⟩, hmk⟩
          rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hc', hpq⟩, hon⟩, rfl⟩
        · rintro ⟨⟨⟨hc', _⟩, hon⟩, rfl⟩
          exact ⟨c, ⟨hc', hon⟩, rfl⟩
      rw [← himg, Finset.card_map]
    rw [hsum]
    have h2 : ∀ pq ∈ P.offDiag,
        (C.filter fun c => OnUnitCircle c pq.1 ∧ OnUnitCircle c pq.2).card ≤ 2 := by
      intro pq hpq
      exact card_unit_circle_centers_through_pair_le_two (mem_offDiag.mp hpq).2.2 C
    have hle := Finset.sum_le_sum h2
    rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hle
    have hoff : P.card * P.card - P.card = P.card * (P.card - 1) := by
      cases h : P.card with
      | zero => simp
      | succ m =>
        simp only [Nat.add_one_sub_one]
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        omega
    omega
  omega

open Classical in
/-- Immediate integer division form and small-`n` exact corollaries
(`n ≤ 2 → |C| = 0`, `n = 3 → |C| ≤ 1`, `n = 4 → |C| ≤ 4`). -/
theorem unit_circle_count_small_n (P C : Finset Point2D)
    (hC : ∀ c ∈ C, 3 ≤ (P.filter fun p => OnUnitCircle c p).card) :
    C.card ≤ P.card * (P.card - 1) / 3 ∧
    (P.card ≤ 2 → C.card = 0) ∧
    (P.card = 3 → C.card ≤ 1) ∧
    (P.card = 4 → C.card ≤ 4) := by
  have h := unit_circle_double_counting_bound P C hC
  refine ⟨by omega, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · have : P.card * (P.card - 1) ≤ 2 := by
      interval_cases hcard : P.card <;> norm_num
    omega
  · -- Any `c ∈ C` must contain all 3 points of `P`; apply `three_points_unique_circle`!
    refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
    have hall : ∀ c ∈ C, ∀ p ∈ P, OnUnitCircle c p := by
      intro c hc p hp
      have hsub : P.filter (fun q => OnUnitCircle c q) ⊆ P := Finset.filter_subset _ _
      have heq : P.filter (fun q => OnUnitCircle c q) = P :=
        Finset.eq_of_subset_of_card_le hsub (by have := hC c hc; omega)
      have hmem : p ∈ P.filter (fun q => OnUnitCircle c q) := by rwa [heq]
      exact (mem_filter.mp hmem).2
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hP1 : 1 < (P.erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (P.erase p₁).card)
    have hP2 : 0 < ((P.erase p₁).erase p₂).card := by rw [Finset.card_erase_of_mem hp₂]; omega
    obtain ⟨p₃, hp₃⟩ := Finset.card_pos.mp hP2
    have hp₂P : p₂ ∈ P := (mem_erase.mp hp₂).2
    have hp₂1 : p₂ ≠ p₁ := (mem_erase.mp hp₂).1
    have hp₃e : p₃ ∈ P.erase p₁ := (mem_erase.mp hp₃).2
    have hp₃2 : p₃ ≠ p₂ := (mem_erase.mp hp₃).1
    have hp₃P : p₃ ∈ P := (mem_erase.mp hp₃e).2
    have hp₃1 : p₃ ≠ p₁ := (mem_erase.mp hp₃e).1
    exact (three_points_unique_circle hp₂1.symm hp₃1.symm hp₃2.symm
      (hall c₁ hc₁ p₁ hp₁) (hall c₁ hc₁ p₂ hp₂P) (hall c₁ hc₁ p₃ hp₃P)
      (hall c₂ hc₂ p₁ hp₁) (hall c₂ hc₂ p₂ hp₂P) (hall c₂ hc₂ p₃ hp₃P)).1
  · rw [h4] at h; norm_num at h; omega

/-! ## Section 4: Tight 4-Point Orthocentric Extremal Witness (`|P| = 4`, `|C| = 4 = 4·3/3`) -/

open Classical in
/-- Exact 4-point equilateral-plus-center configuration in `ℝ²` and its 4 qualifying unit-circle
centers, attaining the sharp upper bound `|C| = 4 = 4 * (4 - 1) / 3`! -/
theorem orthocentric_four_point_exact_tight :
    ∃ P C : Finset Point2D,
      P.card = 4 ∧ C.card = 4 ∧
      (∀ c ∈ C, 3 ≤ (P.filter fun p => OnUnitCircle c p).card) ∧
      3 * C.card = P.card * (P.card - 1) := by
  classical
  set s : ℝ := Real.sqrt 3 / 2
  have hs_pos : 0 < s := by
    dsimp only [s]
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hs_sq : s ^ 2 = 3 / 4 := by
    dsimp only [s]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  let p0 : Point2D := (0, 0)
  let p1 : Point2D := (1, 0)
  let p2 : Point2D := (-1 / 2, s)
  let p3 : Point2D := (-1 / 2, -s)
  let c0 : Point2D := (0, 0)
  let c1 : Point2D := (-1, 0)
  let c2 : Point2D := (1 / 2, -s)
  let c3 : Point2D := (1 / 2, s)
  let P : Finset Point2D := {p0, p1, p2, p3}
  let C : Finset Point2D := {c0, c1, c2, c3}
  -- Pairwise distinctness of the 4 points
  have hp01 : p0 ≠ p1 := fun h => by have := congrArg Prod.fst h; norm_num [p0, p1] at this
  have hp02 : p0 ≠ p2 := fun h => by have := congrArg Prod.fst h; norm_num [p0, p2] at this
  have hp03 : p0 ≠ p3 := fun h => by have := congrArg Prod.fst h; norm_num [p0, p3] at this
  have hp12 : p1 ≠ p2 := fun h => by have := congrArg Prod.fst h; norm_num [p1, p2] at this
  have hp13 : p1 ≠ p3 := fun h => by have := congrArg Prod.fst h; norm_num [p1, p3] at this
  have hp23 : p2 ≠ p3 := fun h => by have := congrArg Prod.snd h; simp only [p2, p3] at this; linarith
  -- Pairwise distinctness of the 4 centers
  have hc01 : c0 ≠ c1 := fun h => by have := congrArg Prod.fst h; norm_num [c0, c1] at this
  have hc02 : c0 ≠ c2 := fun h => by have := congrArg Prod.fst h; norm_num [c0, c2] at this
  have hc03 : c0 ≠ c3 := fun h => by have := congrArg Prod.fst h; norm_num [c0, c3] at this
  have hc12 : c1 ≠ c2 := fun h => by have := congrArg Prod.fst h; norm_num [c1, c2] at this
  have hc13 : c1 ≠ c3 := fun h => by have := congrArg Prod.fst h; norm_num [c1, c3] at this
  have hc23 : c2 ≠ c3 := fun h => by have := congrArg Prod.snd h; simp only [c2, c3] at this; linarith
  have hPcard : P.card = 4 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem (by simp [hp01, hp02, hp03]),
      Finset.card_insert_of_notMem (by simp [hp12, hp13]),
      Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]
  have hCcard : C.card = 4 := by
    simp only [C]
    rw [Finset.card_insert_of_notMem (by simp [hc01, hc02, hc03]),
      Finset.card_insert_of_notMem (by simp [hc12, hc13]),
      Finset.card_insert_of_notMem (by simp [hc23]), Finset.card_singleton]
  refine ⟨P, C, hPcard, hCcard, ?_, by rw [hPcard, hCcard]⟩
  intro c hc
  simp only [C, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · -- `c0 = (0, 0)` contains `{p1, p2, p3}`
    have hsub : ({p1, p2, p3} : Finset Point2D) ⊆ P.filter (fun p => OnUnitCircle c0 p) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      refine mem_filter.mpr ⟨by simp only [P, mem_insert, mem_singleton]; tauto, ?_⟩
      rcases hp with rfl | rfl | rfl <;> unfold OnUnitCircle distSq <;> dsimp only [c0, p1, p2, p3] <;> nlinarith
    have h3 : ({p1, p2, p3} : Finset Point2D).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]),
        Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  · -- `c1 = (-1, 0)` contains `{p0, p2, p3}`
    have hsub : ({p0, p2, p3} : Finset Point2D) ⊆ P.filter (fun p => OnUnitCircle c1 p) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      refine mem_filter.mpr ⟨by simp only [P, mem_insert, mem_singleton]; tauto, ?_⟩
      rcases hp with rfl | rfl | rfl <;> unfold OnUnitCircle distSq <;> dsimp only [c1, p0, p2, p3] <;> nlinarith
    have h3 : ({p0, p2, p3} : Finset Point2D).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp02, hp03]),
        Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  · -- `c2 = (1/2, -s)` contains `{p0, p1, p3}`
    have hsub : ({p0, p1, p3} : Finset Point2D) ⊆ P.filter (fun p => OnUnitCircle c2 p) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      refine mem_filter.mpr ⟨by simp only [P, mem_insert, mem_singleton]; tauto, ?_⟩
      rcases hp with rfl | rfl | rfl <;> unfold OnUnitCircle distSq <;> dsimp only [c2, p0, p1, p3] <;> nlinarith
    have h3 : ({p0, p1, p3} : Finset Point2D).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp01, hp03]),
        Finset.card_insert_of_notMem (by simp [hp13]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  · -- `c3 = (1/2, s)` contains `{p0, p1, p2}`
    have hsub : ({p0, p1, p2} : Finset Point2D) ⊆ P.filter (fun p => OnUnitCircle c3 p) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      refine mem_filter.mpr ⟨by simp only [P, mem_insert, mem_singleton]; tauto, ?_⟩
      rcases hp with rfl | rfl | rfl <;> unfold OnUnitCircle distSq <;> dsimp only [c3, p0, p1, p2] <;> nlinarith
    have h3 : ({p0, p1, p2} : Finset Point2D).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp01, hp02]),
        Finset.card_insert_of_notMem (by simp [hp12]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]

open Classical in
/-- **Theorem 5 (General Minkowski-Sum Unit-Circle Lower Construction):**
For any finite set of centers `A : Finset Point2D` and any finite set `U : Finset Point2D` of
unit vectors (`∀ u ∈ U, u.1^2 + u.2^2 = 1`) with `3 ≤ U.card`, the Minkowski sum
`P = A + U` has cardinality `≤ A.card * U.card` and every `a ∈ A` is the center of a unit circle
containing at least `U.card` (hence `≥ 3`) points of `P`. -/
theorem minkowski_unit_circle_family_lower (A U : Finset Point2D)
    (hU_unit : ∀ u ∈ U, u.1 ^ 2 + u.2 ^ 2 = 1) (hU3 : 3 ≤ U.card) :
    let P : Finset Point2D := (A ×ˢ U).image fun au => (au.1.1 + au.2.1, au.1.2 + au.2.2)
    P.card ≤ A.card * U.card ∧
    ∀ a ∈ A, 3 ≤ (P.filter fun p => OnUnitCircle a p).card := by
  classical
  intro P
  refine ⟨?_, ?_⟩
  · calc
      P.card ≤ (A ×ˢ U).card := Finset.card_image_le
      _ = A.card * U.card := Finset.card_product A U
  · intro a ha
    let shift : Point2D ↪ Point2D :=
      ⟨fun u => (a.1 + u.1, a.2 + u.2),
        fun u1 u2 h => Prod.ext (by have := congrArg Prod.fst h; linarith)
          (by have := congrArg Prod.snd h; linarith)⟩
    have hsub : U.map shift ⊆ P.filter fun p => OnUnitCircle a p := by
      intro p hp
      rcases mem_map.mp hp with ⟨u, hu, rfl⟩
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(a, u), mem_product.mpr ⟨ha, hu⟩, rfl⟩, ?_⟩
      unfold OnUnitCircle distSq
      change ((a.1 + u.1) - a.1) ^ 2 + ((a.2 + u.2) - a.2) ^ 2 = 1
      have h1 := hU_unit u hu
      nlinarith
    calc
      3 ≤ U.card := hU3
      _ = (U.map shift).card := (Finset.card_map _).symm
      _ ≤ (P.filter fun p => OnUnitCircle a p).card := Finset.card_le_card hsub

/-! ## Section 5: Kernel Axiom Audit -/

#print axioms two_points_at_most_two_unit_circles
#print axioms card_unit_circle_centers_through_pair_le_two
#print axioms three_collinear_not_on_circle
#print axioms three_points_unique_circle
#print axioms unit_circle_double_counting_bound
#print axioms unit_circle_count_small_n
#print axioms orthocentric_four_point_exact_tight
#print axioms minkowski_unit_circle_family_lower

end Wave18.Ppr39_Erdos104UnitCircleIncidenceBounds
