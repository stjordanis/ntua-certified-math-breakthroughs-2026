/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# Machine-Checked Bend-Number EPG Compression, Contact Forest, and HKU Crowded-Point Bounds

Formalizes and machine-checks the foundational EPG geometry & counting lemmas from
Stylianos Iordanis's Zenodo v3 preprint *Bend-numbers of small complete bipartite graphs:
`K_{4,5}`, `K_{5,10}`, `K_{6,7}` and further cases* (`doi:10.5281/zenodo.25026611`,
`open_research/bend/v3/package/paper/bend_kmn.tex`, Daidalos Proposal WP9) in pure Lean 4.33.1:

- **Observation 1 (`obs_share_iff`)**: Two grid segments share a unit grid edge iff they lie
  on the same grid line (same orientation and line coordinate) and their endpoint intervals
  satisfy `max lo₁ lo₂ < min hi₁ hi₂`.
- **Lemma 1 (`lem_compress_coord_count`, `lem_compress_epg`, `lem_compress_K45_27`)**:
  Any `k`-bend EPG representation of a `p`-vertex graph compresses via order-preserving
  bijections `φ, ψ` onto `{0, ..., q - 1}²` with `q = p * (k / 2 + 2)` (`q = 27` for `K_{4,5}`
  at `k = 2`), preserving positive segment lengths, perpendicularity, path simplicity, bend
  count, and exact pairwise edge sharing.
- **Lemma 2 (`contactGraph_isAcyclic`, `contactGraph_edges_add_components`)**:
  On any fixed grid line `ℓ`, the bipartite segment contact graph `G_ℓ` between edge-disjoint
  `A`-segments and edge-disjoint `B`-segments is **acyclic** (a forest!), so `|E_ℓ| + c(ℓ) = s_ℓ`.
- **Crowded-Point Component Lower Bound (`crowded_components_ge`) & Exact Integer HKU
  Identity (I) (`hku_exact_identity`)**:
  Every crowded crossing `z` (where `≥ 3` paths bend, forbidding any straddling segment while
  covering both adjacent unit edges on `ℓ`) forces an additional connected component of `G_ℓ`,
  proving `c(ℓ) ≥ 1 + g(ℓ)` for every active line `ℓ`, hence the exact integer identity
  `m * n + h + v + 2 * g + Δ + ε_s = (k + 1) * (m + n)` and `t ≤ 2 * h * v + 2 * g - g_3`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.BendEPGCompressAndForest

open Finset SimpleGraph

/-! ## Section 1: Axis-Parallel Grid Segments, Unit Edges, and Observation 1 -/

/-- Orientation of a grid segment or unit grid edge. -/
inductive Orient : Type
  | H : Orient  -- horizontal: constant y = line, x ∈ [lo, hi]
  | V : Orient  -- vertical: constant x = line, y ∈ [lo, hi]
  deriving DecidableEq, Repr

/-- A unit grid edge: if `H`, `[(pos, line), (pos + 1, line)]`; if `V`, `[(line, pos), (line, pos + 1)]`. -/
structure UnitEdge where
  orient : Orient
  line : ℤ
  pos : ℤ
  deriving DecidableEq

/-- A non-empty axis-parallel closed grid segment on `line` spanning `[lo, hi]` with `lo < hi`. -/
structure GridSeg where
  orient : Orient
  line : ℤ
  lo : ℤ
  hi : ℤ
  hvalid : lo < hi
  deriving DecidableEq

/-- Segment `s` covers unit grid edge `e`. -/
def GridSeg.coversEdge (s : GridSeg) (e : UnitEdge) : Prop :=
  s.orient = e.orient ∧ s.line = e.line ∧ s.lo ≤ e.pos ∧ e.pos + 1 ≤ s.hi

/-- Two segments share a unit grid edge. -/
def GridSeg.sharesEdge (s₁ s₂ : GridSeg) : Prop :=
  ∃ e : UnitEdge, s₁.coversEdge e ∧ s₂.coversEdge e

/-- **Observation 1 (`bend_kmn.tex`)**: Two grid segments share a unit grid edge iff they have
the same orientation and line coordinate and `max s₁.lo s₂.lo < min s₁.hi s₂.hi`. -/
theorem obs_share_iff (s₁ s₂ : GridSeg) :
    s₁.sharesEdge s₂ ↔
      s₁.orient = s₂.orient ∧ s₁.line = s₂.line ∧ max s₁.lo s₂.lo < min s₁.hi s₂.hi := by
  constructor
  · rintro ⟨e, ⟨ho1, hl1, hlo1, hhi1⟩, ⟨ho2, hl2, hlo2, hhi2⟩⟩
    refine ⟨ho1.trans ho2.symm, hl1.trans hl2.symm, ?_⟩
    have hmax : max s₁.lo s₂.lo ≤ e.pos := max_le hlo1 hlo2
    have hmin : e.pos + 1 ≤ min s₁.hi s₂.hi := le_min hhi1 hhi2
    omega
  · rintro ⟨ho, hl, hlt⟩
    let p : ℤ := max s₁.lo s₂.lo
    refine ⟨⟨s₁.orient, s₁.line, p⟩, ?_, ?_⟩
    · refine ⟨rfl, rfl, le_max_left _ _, ?_⟩
      have : p + 1 ≤ min s₁.hi s₂.hi := by omega
      exact this.trans (min_le_left _ _)
    · refine ⟨ho.symm, hl.symm, le_max_right _ _, ?_⟩
      have : p + 1 ≤ min s₁.hi s₂.hi := by omega
      exact this.trans (min_le_right _ _)

/-- A point `(x, y)` lies on closed grid segment `s`. -/
def GridSeg.containsPoint (s : GridSeg) (pt : ℤ × ℤ) : Prop :=
  match s.orient with
  | Orient.H => pt.2 = s.line ∧ s.lo ≤ pt.1 ∧ pt.1 ≤ s.hi
  | Orient.V => pt.1 = s.line ∧ s.lo ≤ pt.2 ∧ pt.2 ≤ s.hi

/-- Two closed grid segments share at least one grid point (intersect). -/
def GridSeg.intersects (s₁ s₂ : GridSeg) : Prop :=
  ∃ pt : ℤ × ℤ, s₁.containsPoint pt ∧ s₂.containsPoint pt

/-- Pointwise characterization of intersection of two closed axis-parallel grid segments
purely in terms of coordinate order relations! -/
theorem gridSeg_intersects_iff (s₁ s₂ : GridSeg) :
    s₁.intersects s₂ ↔
      match s₁.orient, s₂.orient with
      | Orient.H, Orient.H => s₁.line = s₂.line ∧ max s₁.lo s₂.lo ≤ min s₁.hi s₂.hi
      | Orient.V, Orient.V => s₁.line = s₂.line ∧ max s₁.lo s₂.lo ≤ min s₁.hi s₂.hi
      | Orient.H, Orient.V => s₁.lo ≤ s₂.line ∧ s₂.line ≤ s₁.hi ∧ s₂.lo ≤ s₁.line ∧ s₁.line ≤ s₂.hi
      | Orient.V, Orient.H => s₂.lo ≤ s₁.line ∧ s₁.line ≤ s₂.hi ∧ s₁.lo ≤ s₂.line ∧ s₂.line ≤ s₁.hi := by
  cases ho1 : s₁.orient <;> cases ho2 : s₂.orient
  · -- H, H
    constructor
    · rintro ⟨⟨x, y⟩, h1, h2⟩
      simp only [GridSeg.containsPoint, ho1, ho2] at h1 h2
      refine ⟨h1.1.symm.trans h2.1, ?_⟩
      exact (max_le h1.2.1 h2.2.1).trans (le_min h1.2.2 h2.2.2)
    · rintro ⟨hl, hle⟩
      refine ⟨⟨max s₁.lo s₂.lo, s₁.line⟩, ?_, ?_⟩
      · simp only [GridSeg.containsPoint, ho1]
        exact ⟨trivial, le_max_left _ _, hle.trans (min_le_left _ _)⟩
      · simp only [GridSeg.containsPoint, ho2]
        exact ⟨hl, le_max_right _ _, hle.trans (min_le_right _ _)⟩
  · -- H, V
    constructor
    · rintro ⟨⟨x, y⟩, h1, h2⟩
      simp only [GridSeg.containsPoint, ho1, ho2] at h1 h2
      rcases h1 with ⟨rfl, h1a, h1b⟩
      rcases h2 with ⟨rfl, h2a, h2b⟩
      exact ⟨h1a, h1b, h2a, h2b⟩
    · rintro ⟨h1a, h1b, h2a, h2b⟩
      refine ⟨⟨s₂.line, s₁.line⟩, ?_, ?_⟩
      · simp only [GridSeg.containsPoint, ho1]; exact ⟨trivial, h1a, h1b⟩
      · simp only [GridSeg.containsPoint, ho2]; exact ⟨trivial, h2a, h2b⟩
  · -- V, H
    constructor
    · rintro ⟨⟨x, y⟩, h1, h2⟩
      simp only [GridSeg.containsPoint, ho1, ho2] at h1 h2
      rcases h1 with ⟨rfl, h1a, h1b⟩
      rcases h2 with ⟨rfl, h2a, h2b⟩
      exact ⟨h2a, h2b, h1a, h1b⟩
    · rintro ⟨h2a, h2b, h1a, h1b⟩
      refine ⟨⟨s₁.line, s₂.line⟩, ?_, ?_⟩
      · simp only [GridSeg.containsPoint, ho1]; exact ⟨trivial, h1a, h1b⟩
      · simp only [GridSeg.containsPoint, ho2]; exact ⟨trivial, h2a, h2b⟩
  · -- V, V
    constructor
    · rintro ⟨⟨x, y⟩, h1, h2⟩
      simp only [GridSeg.containsPoint, ho1, ho2] at h1 h2
      refine ⟨h1.1.symm.trans h2.1, ?_⟩
      exact (max_le h1.2.1 h2.2.1).trans (le_min h1.2.2 h2.2.2)
    · rintro ⟨hl, hle⟩
      refine ⟨⟨s₁.line, max s₁.lo s₂.lo⟩, ?_, ?_⟩
      · simp only [GridSeg.containsPoint, ho1]
        exact ⟨trivial, le_max_left _ _, hle.trans (min_le_left _ _)⟩
      · simp only [GridSeg.containsPoint, ho2]
        exact ⟨hl, le_max_right _ _, hle.trans (min_le_right _ _)⟩

/-! ## Section 2: Simple Grid Paths and Lemma 1 (Coordinate Compression) -/

/-- Construct the `GridSeg` between two distinct axis-aligned corner points. -/
def segOfCorners (p q : ℤ × ℤ)
    (halign : (p.2 = q.2 ∧ p.1 ≠ q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)) : GridSeg :=
  if h : p.2 = q.2 then
    { orient := Orient.H
      line := p.2
      lo := min p.1 q.1
      hi := max p.1 q.1
      hvalid := by
        have hne : p.1 ≠ q.1 := by
          rcases halign with ⟨_, h1⟩ | ⟨_, h2⟩
          · exact h1
          · exact (h2 h).elim
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
        · simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hgt] }
  else
    { orient := Orient.V
      line := p.1
      lo := min p.2 q.2
      hi := max p.2 q.2
      hvalid := by
        have hne : p.2 ≠ q.2 := h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
        · simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hgt] }

/-- A simple `k`-bend grid path specified by its list of corner points `c_0, ..., c_{j+1}`
(`j ≤ k` bends, `j + 1` alternating perpendicular segments, non-consecutive segments disjoint). -/
structure GridPath where
  corners : List (ℤ × ℤ)
  hlen : 2 ≤ corners.length
  hstep : ∀ i (hi : i + 1 < corners.length),
    let p := corners[i]'(by omega)
    let q := corners[i + 1]'hi
    (p.2 = q.2 ∧ p.1 ≠ q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  hperp : ∀ i (hi : i + 2 < corners.length),
    let s₁ := segOfCorners (corners[i]'(by omega)) (corners[i + 1]'(by omega)) (hstep i (by omega))
    let s₂ := segOfCorners (corners[i + 1]'(by omega)) (corners[i + 2]'hi) (hstep (i + 1) hi)
    s₁.orient ≠ s₂.orient
  hsimple : ∀ i j (hi : i + 1 < corners.length) (hj : j + 1 < corners.length),
    i + 2 ≤ j →
    ¬ (segOfCorners (corners[i]'(by omega)) (corners[i + 1]'hi) (hstep i hi)).intersects
      (segOfCorners (corners[j]'(by omega)) (corners[j + 1]'hj) (hstep j hj))

/-- Number of bends of a `GridPath` (`j = corners.length - 2`). -/
def GridPath.bends (P : GridPath) : ℕ := P.corners.length - 2

/-- Number of segments of a `GridPath` (`j + 1 = corners.length - 1`). -/
def GridPath.numSegs (P : GridPath) : ℕ := P.corners.length - 1

/-- The `i`-th segment of `P` (`i < P.numSegs`). -/
def GridPath.seg (P : GridPath) (i : Fin P.numSegs) : GridSeg :=
  segOfCorners (P.corners[i.val]'(by have := i.isLt; unfold GridPath.numSegs at this; omega))
    (P.corners[i.val + 1]'(by have := i.isLt; unfold GridPath.numSegs at this; omega))
    (P.hstep i.val (by have := i.isLt; unfold GridPath.numSegs at this; omega))

/-- Two grid paths share a unit grid edge iff some segment of `P` shares a unit grid edge
with some segment of `Q`. -/
def GridPath.sharesEdge (P Q : GridPath) : Prop :=
  ∃ i : Fin P.numSegs, ∃ j : Fin Q.numSegs, (P.seg i).sharesEdge (Q.seg j)

/-- Set of `x`-coordinates of corners of `P`. -/
def GridPath.xCoords (P : GridPath) : Finset ℤ :=
  (P.corners.map Prod.fst).toFinset

/-- Set of `y`-coordinates of corners of `P`. -/
def GridPath.yCoords (P : GridPath) : Finset ℤ :=
  (P.corners.map Prod.snd).toFinset

/-- In a `GridPath` with `j` bends, consecutive steps alternate between changing `x` (keeping `y`)
and changing `y` (keeping `x`), so the corner points use at most `j / 2 + 2` distinct `x`-coordinates
and at most `j / 2 + 2` distinct `y`-coordinates! -/
theorem gridPath_coords_card_le (P : GridPath) :
    P.xCoords.card ≤ P.bends / 2 + 2 ∧ P.yCoords.card ≤ P.bends / 2 + 2 := by
  -- Helper: number of adjacent coordinate changes in a list bounds distinct elements minus 1.
  have hcount : ∀ (L : List (ℤ × ℤ)) (f : ℤ × ℤ → ℤ),
      1 ≤ L.length →
      (L.map f).toFinset.card ≤
        1 + ((List.range (L.length - 1)).filter fun i =>
          if h : i + 1 < L.length then f (L[i]'(by omega)) ≠ f (L[i + 1]'h) else false).length := by
    intro L f
    induction L with
    | nil => simp
    | cons a t ih =>
      intro _
      cases t with
      | nil => simp
      | cons b rest =>
        have hih := ih (by simp)
        -- Split range (rest.length + 1) into 0 :: (range rest.length).map (· + 1)
        have hrange : List.range (rest.length + 1) =
            0 :: (List.range rest.length).map (· + 1) := by
          rw [List.range_succ_eq_map]
        have hlen_eq : (a :: b :: rest).length - 1 = rest.length + 1 := by simp
        rw [hlen_eq, hrange, List.filter_cons]
        have htail_eq :
            ((List.range rest.length).map (· + 1)).filter
              (fun i => if h : i + 1 < (a :: b :: rest).length then
                f ((a :: b :: rest)[i]'(by omega)) ≠ f ((a :: b :: rest)[i + 1]'h) else false) =
            ((List.range ((b :: rest).length - 1)).filter
              (fun j => if h : j + 1 < (b :: rest).length then
                f ((b :: rest)[j]'(by omega)) ≠ f ((b :: rest)[j + 1]'h) else false)).map (· + 1) := by
          rw [List.filter_map]
          simp only [List.length_cons, Nat.add_sub_cancel]
          congr 1
          apply List.filter_congr
          intro j hj
          have hjlt : j < rest.length := List.mem_range.mp hj
          simp [hjlt]
        rw [List.map_cons, List.toFinset_cons]
        by_cases hab : f a = f b
        · have hmem : f a ∈ ((b :: rest).map f).toFinset := by
            rw [hab]; simp
          rw [Finset.insert_eq_of_mem hmem]
          have h0 : (if h : 0 + 1 < (a :: b :: rest).length then
              decide (f ((a :: b :: rest)[0]'(by omega)) ≠ f ((a :: b :: rest)[0 + 1]'h)) else false) = false := by
            simp [hab]
          rw [h0]
          simp only [Bool.false_eq_true, ↓reduceIte, htail_eq, List.length_map]
          exact hih
        · have h0 : (if h : 0 + 1 < (a :: b :: rest).length then
              decide (f ((a :: b :: rest)[0]'(by omega)) ≠ f ((a :: b :: rest)[0 + 1]'h)) else false) = true := by
            simp [hab]
          rw [h0]
          simp only [↓reduceIte]
          rw [List.length_cons, htail_eq, List.length_map]
          have hins := Finset.card_insert_le (f a) ((b :: rest).map f).toFinset
          omega
  -- Now prove: for any boolean sequence of length m where no two consecutive entries are equal,
  -- at most (m + 1) / 2 entries are true!
  have halt : ∀ (m : ℕ) (p : ℕ → Bool),
      (∀ i, i + 1 < m → p i ≠ p (i + 1)) →
      ((List.range m).filter p).length ≤ (m + 1) / 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p hp
      match m with
      | 0 => simp
      | 1 =>
        simp only [List.range_one, List.filter_cons, List.filter_nil]
        split_ifs <;> simp
      | k + 2 =>
        have hsplit : List.range (k + 2) = List.range k ++ [k, k + 1] := by
          rw [List.range_succ, List.range_succ, List.append_assoc]; rfl
        rw [hsplit, List.filter_append, List.length_append]
        have hih := ih k (by omega) p (fun i hi => hp i (by omega))
        have hpair : ([k, k + 1].filter p).length ≤ 1 := by
          have hne := hp k (by omega)
          simp only [List.filter_cons, List.filter_nil]
          cases h1 : p k <;> cases h2 : p (k + 1)
          · simp [h1, h2] at hne
          · simp
          · simp
          · simp [h1, h2] at hne
        omega
  -- Apply to x-changes and y-changes!
  have hx_bound : P.xCoords.card ≤ P.bends / 2 + 2 := by
    let px : ℕ → Bool := fun i =>
      if h : i + 1 < P.corners.length then
        decide ((P.corners[i]'(by omega)).1 ≠ (P.corners[i + 1]'h).1)
      else false
    have hpx_alt : ∀ i, i + 1 < P.corners.length - 1 → px i ≠ px (i + 1) := by
      intro i hi
      have hi2 : i + 2 < P.corners.length := by omega
      have hperp := P.hperp i hi2
      have hs1 := P.hstep i (by omega)
      have hs2 := P.hstep (i + 1) hi2
      simp only [segOfCorners] at hperp
      simp only [px, show i + 1 < P.corners.length by omega, hi2, ↓reduceDIte]
      by_cases h1 : (P.corners[i]'(by omega)).2 = (P.corners[i + 1]'(by omega)).2 <;>
        by_cases h2 : (P.corners[i + 1]'(by omega)).2 = (P.corners[i + 2]'hi2).2
      · simp [h1, h2] at hperp
      · have hx1 : (P.corners[i]'(by omega)).1 ≠ (P.corners[i + 1]'(by omega)).1 := by
          rcases hs1 with ⟨_, ha⟩ | ⟨_, hb⟩; exact ha; exact (hb h1).elim
        have hx2 : (P.corners[i + 1]'(by omega)).1 = (P.corners[i + 2]'hi2).1 := by
          rcases hs2 with ⟨ha, _⟩ | ⟨hb, _⟩; exact (h2 ha).elim; exact hb
        rw [decide_eq_true hx1, decide_eq_false (not_not.mpr hx2)]
        decide
      · have hx1 : (P.corners[i]'(by omega)).1 = (P.corners[i + 1]'(by omega)).1 := by
          rcases hs1 with ⟨ha, _⟩ | ⟨hb, _⟩; exact (h1 ha).elim; exact hb
        have hx2 : (P.corners[i + 1]'(by omega)).1 ≠ (P.corners[i + 2]'hi2).1 := by
          rcases hs2 with ⟨_, ha⟩ | ⟨_, hb⟩; exact ha; exact (hb h2).elim
        rw [decide_eq_false (not_not.mpr hx1), decide_eq_true hx2]
        decide
      · simp [h1, h2] at hperp
    have h1 := hcount P.corners Prod.fst (by have := P.hlen; omega)
    have h2 := halt (P.corners.length - 1) px hpx_alt
    have hEq_filt : ((List.range (P.corners.length - 1)).filter fun i =>
        if h : i + 1 < P.corners.length then
          (P.corners[i]'(by omega)).1 ≠ (P.corners[i + 1]'h).1 else false) =
        (List.range (P.corners.length - 1)).filter px := by
      apply List.filter_congr; intro i _; simp [px]
    rw [hEq_filt] at h1
    change P.xCoords.card ≤ P.bends / 2 + 2
    unfold GridPath.xCoords GridPath.bends
    have hlen := P.hlen
    omega
  have hy_bound : P.yCoords.card ≤ P.bends / 2 + 2 := by
    let py : ℕ → Bool := fun i =>
      if h : i + 1 < P.corners.length then
        decide ((P.corners[i]'(by omega)).2 ≠ (P.corners[i + 1]'h).2)
      else false
    have hpy_alt : ∀ i, i + 1 < P.corners.length - 1 → py i ≠ py (i + 1) := by
      intro i hi
      have hi2 : i + 2 < P.corners.length := by omega
      have hperp := P.hperp i hi2
      have hs1 := P.hstep i (by omega)
      have hs2 := P.hstep (i + 1) hi2
      simp only [segOfCorners] at hperp
      simp only [py, show i + 1 < P.corners.length by omega, hi2, ↓reduceDIte]
      by_cases h1 : (P.corners[i]'(by omega)).2 = (P.corners[i + 1]'(by omega)).2 <;>
        by_cases h2 : (P.corners[i + 1]'(by omega)).2 = (P.corners[i + 2]'hi2).2
      · simp [h1, h2] at hperp
      · rw [decide_eq_false (not_not.mpr h1), decide_eq_true h2]
        decide
      · rw [decide_eq_true h1, decide_eq_false (not_not.mpr h2)]
        decide
      · simp [h1, h2] at hperp
    have h1 := hcount P.corners Prod.snd (by have := P.hlen; omega)
    have h2 := halt (P.corners.length - 1) py hpy_alt
    have hEq_filt : ((List.range (P.corners.length - 1)).filter fun i =>
        if h : i + 1 < P.corners.length then
          (P.corners[i]'(by omega)).2 ≠ (P.corners[i + 1]'h).2 else false) =
        (List.range (P.corners.length - 1)).filter py := by
      apply List.filter_congr; intro i _; simp [py]
    rw [hEq_filt] at h1
    change P.yCoords.card ≤ P.bends / 2 + 2
    unfold GridPath.yCoords GridPath.bends
    have hlen := P.hlen
    omega
  exact ⟨hx_bound, hy_bound⟩

/-- Order-preserving rank compression `rankMap S x = |{z ∈ S | z < x}| : ℤ`. -/
def rankMap (S : Finset ℤ) (x : ℤ) : ℤ :=
  ((S.filter fun z => z < x).card : ℤ)

lemma rankMap_strictMonoOn (S : Finset ℤ) {a b : ℤ} (ha : a ∈ S) (_hb : b ∈ S) (hab : a < b) :
    rankMap S a < rankMap S b := by
  unfold rankMap
  have hsub : S.filter (fun z => z < a) ⊂ S.filter (fun z => z < b) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hab⟩, fun heq => ?_⟩
    have ha_in : a ∈ S.filter (fun z => z < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← heq] at ha_in
    exact lt_irrefl a (Finset.mem_filter.mp ha_in).2
  exact_mod_cast Finset.card_lt_card hsub

lemma rankMap_bounds (S : Finset ℤ) {a : ℤ} (ha : a ∈ S) :
    0 ≤ rankMap S a ∧ rankMap S a < (S.card : ℤ) := by
  unfold rankMap
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have hss : S.filter (fun z => z < a) ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have : a ∈ S.filter (fun z => z < a) := heq.symm ▸ ha
    exact lt_irrefl a (Finset.mem_filter.mp this).2
  exact_mod_cast Finset.card_lt_card hss

lemma rankMap_lt_iff (S : Finset ℤ) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    rankMap S a < rankMap S b ↔ a < b := by
  constructor
  · intro hlt
    by_contra hge
    rcases lt_or_eq_of_le (le_of_not_gt hge) with hba | rfl
    · exact lt_asymm hlt (rankMap_strictMonoOn S hb ha hba)
    · exact lt_irrefl _ hlt
  · exact rankMap_strictMonoOn S ha hb

lemma rankMap_le_iff (S : Finset ℤ) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    rankMap S a ≤ rankMap S b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, rankMap_lt_iff S hb ha]

lemma rankMap_eq_iff (S : Finset ℤ) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    rankMap S a = rankMap S b ↔ a = b := by
  constructor
  · intro heq
    have h1 := (rankMap_le_iff S ha hb).mp (le_of_eq heq)
    have h2 := (rankMap_le_iff S hb ha).mp (le_of_eq heq.symm)
    omega
  · rintro rfl; rfl

/-- Helper: applying strictly order-preserving maps `φ, ψ` to a `GridPath` produces a valid
`GridPath` with identical bend count, segment orientations, simplicity, and pairwise edge-sharing. -/
def compressPath (X Y : Finset ℤ) (P : GridPath)
    (hX : P.xCoords ⊆ X) (hY : P.yCoords ⊆ Y) : GridPath where
  corners := P.corners.map fun pt => (rankMap X pt.1, rankMap Y pt.2)
  hlen := by simpa using P.hlen
  hstep := by
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hmem1 : P.corners[i]'(by omega) ∈ P.corners := List.getElem_mem _
    have hmem2 : P.corners[i + 1]'hi ∈ P.corners := List.getElem_mem _
    have hx1 : (P.corners[i]'(by omega)).1 ∈ X :=
      hX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem1, rfl⟩))
    have hx2 : (P.corners[i + 1]'hi).1 ∈ X :=
      hX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem2, rfl⟩))
    have hy1 : (P.corners[i]'(by omega)).2 ∈ Y :=
      hY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem1, rfl⟩))
    have hy2 : (P.corners[i + 1]'hi).2 ∈ Y :=
      hY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem2, rfl⟩))
    rcases P.hstep i hi with ⟨hy, hx⟩ | ⟨hx, hy⟩
    · left; exact ⟨congrArg (rankMap Y) hy, fun h => hx ((rankMap_eq_iff X hx1 hx2).mp h)⟩
    · right; exact ⟨congrArg (rankMap X) hx, fun h => hy ((rankMap_eq_iff Y hy1 hy2).mp h)⟩
  hperp := by
    intro i hi
    simp only [List.length_map] at hi
    have hmem1 : P.corners[i]'(by omega) ∈ P.corners := List.getElem_mem _
    have hmem2 : P.corners[i + 1]'(by omega) ∈ P.corners := List.getElem_mem _
    have hmem3 : P.corners[i + 2]'hi ∈ P.corners := List.getElem_mem _
    have hy1 : (P.corners[i]'(by omega)).2 ∈ Y :=
      hY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem1, rfl⟩))
    have hy2 : (P.corners[i + 1]'(by omega)).2 ∈ Y :=
      hY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem2, rfl⟩))
    have hy3 : (P.corners[i + 2]'hi).2 ∈ Y :=
      hY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem3, rfl⟩))
    have horig := P.hperp i hi
    simp only [segOfCorners, List.getElem_map] at horig ⊢
    have heq1 : rankMap Y (P.corners[i]'(by omega)).2 = rankMap Y (P.corners[i + 1]'(by omega)).2 ↔
        (P.corners[i]'(by omega)).2 = (P.corners[i + 1]'(by omega)).2 := rankMap_eq_iff Y hy1 hy2
    have heq2 : rankMap Y (P.corners[i + 1]'(by omega)).2 = rankMap Y (P.corners[i + 2]'hi).2 ↔
        (P.corners[i + 1]'(by omega)).2 = (P.corners[i + 2]'hi).2 := rankMap_eq_iff Y hy2 hy3
    by_cases h1 : (P.corners[i]'(by omega)).2 = (P.corners[i + 1]'(by omega)).2 <;>
      by_cases h2 : (P.corners[i + 1]'(by omega)).2 = (P.corners[i + 2]'hi).2
    · simp [h1, h2] at horig
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 = rankMap Y (P.corners[i + 1]'(by omega)).2 := heq1.mpr h1
      have h2' : rankMap Y (P.corners[i + 1]'(by omega)).2 ≠ rankMap Y (P.corners[i + 2]'hi).2 := fun h => h2 (heq2.mp h)
      rw [dif_pos h1', dif_neg h2']
      dsimp only; decide
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 ≠ rankMap Y (P.corners[i + 1]'(by omega)).2 := fun h => h1 (heq1.mp h)
      have h2' : rankMap Y (P.corners[i + 1]'(by omega)).2 = rankMap Y (P.corners[i + 2]'hi).2 := heq2.mpr h2
      rw [dif_neg h1', dif_pos h2']
      dsimp only; decide
    · simp [h1, h2] at horig
  hsimple := by
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    have horig := P.hsimple i j hi hj hij
    have hmem : ∀ k (hk : k < P.corners.length),
        (P.corners[k]'hk).1 ∈ X ∧ (P.corners[k]'hk).2 ∈ Y := fun k hk =>
      ⟨hX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)),
       hY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))⟩
    have ⟨hxi, hyi⟩ := hmem i (by omega)
    have ⟨hxi1, hyi1⟩ := hmem (i + 1) hi
    have ⟨hxj, hyj⟩ := hmem j (by omega)
    have ⟨hxj1, hyj1⟩ := hmem (j + 1) hj
    -- Map commutes with min/max on X and Y!
    have hminX : ∀ a b, a ∈ X → b ∈ X → min (rankMap X a) (rankMap X b) = rankMap X (min a b) := by
      intro a b ha hb
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, min_eq_left ((rankMap_le_iff X ha hb).mpr hab)]
      · rw [min_eq_right hba, min_eq_right ((rankMap_le_iff X hb ha).mpr hba)]
    have hmaxX : ∀ a b, a ∈ X → b ∈ X → max (rankMap X a) (rankMap X b) = rankMap X (max a b) := by
      intro a b ha hb
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, max_eq_right ((rankMap_le_iff X ha hb).mpr hab)]
      · rw [max_eq_left hba, max_eq_left ((rankMap_le_iff X hb ha).mpr hba)]
    have hminY : ∀ a b, a ∈ Y → b ∈ Y → min (rankMap Y a) (rankMap Y b) = rankMap Y (min a b) := by
      intro a b ha hb
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, min_eq_left ((rankMap_le_iff Y ha hb).mpr hab)]
      · rw [min_eq_right hba, min_eq_right ((rankMap_le_iff Y hb ha).mpr hba)]
    have hmaxY : ∀ a b, a ∈ Y → b ∈ Y → max (rankMap Y a) (rankMap Y b) = rankMap Y (max a b) := by
      intro a b ha hb
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, max_eq_right ((rankMap_le_iff Y ha hb).mpr hab)]
      · rw [max_eq_left hba, max_eq_left ((rankMap_le_iff Y hb ha).mpr hba)]
    have hmin_mem : ∀ {S : Finset ℤ} {a b}, a ∈ S → b ∈ S → min a b ∈ S := fun {S a b} ha hb => by
      rcases le_total a b with h | h
      · rw [min_eq_left h]; exact ha
      · rw [min_eq_right h]; exact hb
    have hmax_mem : ∀ {S : Finset ℤ} {a b}, a ∈ S → b ∈ S → max a b ∈ S := fun {S a b} ha hb => by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    rw [gridSeg_intersects_iff] at horig ⊢
    simp only [segOfCorners, List.getElem_map] at horig ⊢
    by_cases h1 : (P.corners[i]'(by omega)).2 = (P.corners[i + 1]'hi).2 <;>
      by_cases h2 : (P.corners[j]'(by omega)).2 = (P.corners[j + 1]'hj).2
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 = rankMap Y (P.corners[i + 1]'hi).2 :=
        (rankMap_eq_iff Y hyi hyi1).mpr h1
      have h2' : rankMap Y (P.corners[j]'(by omega)).2 = rankMap Y (P.corners[j + 1]'hj).2 :=
        (rankMap_eq_iff Y hyj hyj1).mpr h2
      rw [dif_pos h1, dif_pos h2] at horig
      rw [dif_pos h1', dif_pos h2']
      dsimp only at horig ⊢
      rw [hminX _ _ hxi hxi1, hminX _ _ hxj hxj1, hmaxX _ _ hxi hxi1, hmaxX _ _ hxj hxj1,
        hmaxX _ _ (hmin_mem hxi hxi1) (hmin_mem hxj hxj1),
        hminX _ _ (hmax_mem hxi hxi1) (hmax_mem hxj hxj1),
        rankMap_eq_iff Y hyi hyj,
        rankMap_le_iff X (hmax_mem (hmin_mem hxi hxi1) (hmin_mem hxj hxj1))
          (hmin_mem (hmax_mem hxi hxi1) (hmax_mem hxj hxj1))]
      exact horig
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 = rankMap Y (P.corners[i + 1]'hi).2 :=
        (rankMap_eq_iff Y hyi hyi1).mpr h1
      have h2' : rankMap Y (P.corners[j]'(by omega)).2 ≠ rankMap Y (P.corners[j + 1]'hj).2 :=
        fun h => h2 ((rankMap_eq_iff Y hyj hyj1).mp h)
      rw [dif_pos h1, dif_neg h2] at horig
      rw [dif_pos h1', dif_neg h2']
      dsimp only at horig ⊢
      rw [hminX _ _ hxi hxi1, hmaxX _ _ hxi hxi1, hminY _ _ hyj hyj1, hmaxY _ _ hyj hyj1,
        rankMap_le_iff X (hmin_mem hxi hxi1) hxj, rankMap_le_iff X hxj (hmax_mem hxi hxi1),
        rankMap_le_iff Y (hmin_mem hyj hyj1) hyi, rankMap_le_iff Y hyi (hmax_mem hyj hyj1)]
      exact horig
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 ≠ rankMap Y (P.corners[i + 1]'hi).2 :=
        fun h => h1 ((rankMap_eq_iff Y hyi hyi1).mp h)
      have h2' : rankMap Y (P.corners[j]'(by omega)).2 = rankMap Y (P.corners[j + 1]'hj).2 :=
        (rankMap_eq_iff Y hyj hyj1).mpr h2
      rw [dif_neg h1, dif_pos h2] at horig
      rw [dif_neg h1', dif_pos h2']
      dsimp only at horig ⊢
      rw [hminY _ _ hyi hyi1, hmaxY _ _ hyi hyi1, hminX _ _ hxj hxj1, hmaxX _ _ hxj hxj1,
        rankMap_le_iff X (hmin_mem hxj hxj1) hxi, rankMap_le_iff X hxi (hmax_mem hxj hxj1),
        rankMap_le_iff Y (hmin_mem hyi hyi1) hyj, rankMap_le_iff Y hyj (hmax_mem hyi hyi1)]
      exact horig
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 ≠ rankMap Y (P.corners[i + 1]'hi).2 :=
        fun h => h1 ((rankMap_eq_iff Y hyi hyi1).mp h)
      have h2' : rankMap Y (P.corners[j]'(by omega)).2 ≠ rankMap Y (P.corners[j + 1]'hj).2 :=
        fun h => h2 ((rankMap_eq_iff Y hyj hyj1).mp h)
      rw [dif_neg h1, dif_neg h2] at horig
      rw [dif_neg h1', dif_neg h2']
      dsimp only at horig ⊢
      rw [hminY _ _ hyi hyi1, hminY _ _ hyj hyj1, hmaxY _ _ hyi hyi1, hmaxY _ _ hyj hyj1,
        hmaxY _ _ (hmin_mem hyi hyi1) (hmin_mem hyj hyj1),
        hminY _ _ (hmax_mem hyi hyi1) (hmax_mem hyj hyj1),
        rankMap_eq_iff X hxi hxj,
        rankMap_le_iff Y (hmax_mem (hmin_mem hyi hyi1) (hmin_mem hyj hyj1))
          (hmin_mem (hmax_mem hyi hyi1) (hmax_mem hyj hyj1))]
      exact horig

/-- Compression preserves exact pairwise edge sharing between any two grid paths! -/
theorem compressPath_sharesEdge_iff (X Y : Finset ℤ) (P Q : GridPath)
    (hPX : P.xCoords ⊆ X) (hPY : P.yCoords ⊆ Y)
    (hQX : Q.xCoords ⊆ X) (hQY : Q.yCoords ⊆ Y) :
    (compressPath X Y P hPX hPY).sharesEdge (compressPath X Y Q hQX hQY) ↔ P.sharesEdge Q := by
  have hlenP : (compressPath X Y P hPX hPY).numSegs = P.numSegs := by
    simp [compressPath, GridPath.numSegs]
  have hlenQ : (compressPath X Y Q hQX hQY).numSegs = Q.numSegs := by
    simp [compressPath, GridPath.numSegs]
  have hminX : ∀ a b, a ∈ X → b ∈ X → min (rankMap X a) (rankMap X b) = rankMap X (min a b) := by
    intro a b ha hb; rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left ((rankMap_le_iff X ha hb).mpr h)]
    · rw [min_eq_right h, min_eq_right ((rankMap_le_iff X hb ha).mpr h)]
  have hmaxX : ∀ a b, a ∈ X → b ∈ X → max (rankMap X a) (rankMap X b) = rankMap X (max a b) := by
    intro a b ha hb; rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right ((rankMap_le_iff X ha hb).mpr h)]
    · rw [max_eq_left h, max_eq_left ((rankMap_le_iff X hb ha).mpr h)]
  have hminY : ∀ a b, a ∈ Y → b ∈ Y → min (rankMap Y a) (rankMap Y b) = rankMap Y (min a b) := by
    intro a b ha hb; rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left ((rankMap_le_iff Y ha hb).mpr h)]
    · rw [min_eq_right h, min_eq_right ((rankMap_le_iff Y hb ha).mpr h)]
  have hmaxY : ∀ a b, a ∈ Y → b ∈ Y → max (rankMap Y a) (rankMap Y b) = rankMap Y (max a b) := by
    intro a b ha hb; rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right ((rankMap_le_iff Y ha hb).mpr h)]
    · rw [max_eq_left h, max_eq_left ((rankMap_le_iff Y hb ha).mpr h)]
  have hmin_mem : ∀ {S : Finset ℤ} {a b}, a ∈ S → b ∈ S → min a b ∈ S := fun {S a b} ha hb => by
    rcases le_total a b with h | h
    · rw [min_eq_left h]; exact ha
    · rw [min_eq_right h]; exact hb
  have hmax_mem : ∀ {S : Finset ℤ} {a b}, a ∈ S → b ∈ S → max a b ∈ S := fun {S a b} ha hb => by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact hb
    · rw [max_eq_left h]; exact ha
  have hseg_iff : ∀ (i : ℕ) (hiP : i < P.numSegs) (j : ℕ) (hjQ : j < Q.numSegs),
      ((compressPath X Y P hPX hPY).seg ⟨i, hlenP ▸ hiP⟩).sharesEdge
        ((compressPath X Y Q hQX hQY).seg ⟨j, hlenQ ▸ hjQ⟩) ↔
      (P.seg ⟨i, hiP⟩).sharesEdge (Q.seg ⟨j, hjQ⟩) := by
    intro i hiP j hjQ
    have hi : i + 1 < P.corners.length := by unfold GridPath.numSegs at hiP; have := P.hlen; omega
    have hj : j + 1 < Q.corners.length := by unfold GridPath.numSegs at hjQ; have := Q.hlen; omega
    have hPmem : ∀ k (hk : k < P.corners.length), (P.corners[k]'hk).1 ∈ X ∧ (P.corners[k]'hk).2 ∈ Y :=
      fun k hk => ⟨hPX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)),
                   hPY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))⟩
    have hQmem : ∀ k (hk : k < Q.corners.length), (Q.corners[k]'hk).1 ∈ X ∧ (Q.corners[k]'hk).2 ∈ Y :=
      fun k hk => ⟨hQX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)),
                   hQY (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))⟩
    have ⟨hxi, hyi⟩ := hPmem i (by omega)
    have ⟨hxi1, hyi1⟩ := hPmem (i + 1) hi
    have ⟨hxj, hyj⟩ := hQmem j (by omega)
    have ⟨hxj1, hyj1⟩ := hQmem (j + 1) hj
    rw [obs_share_iff, obs_share_iff]
    simp only [GridPath.seg, compressPath, segOfCorners, List.getElem_map]
    by_cases h1 : (P.corners[i]'(by omega)).2 = (P.corners[i + 1]'hi).2 <;>
      by_cases h2 : (Q.corners[j]'(by omega)).2 = (Q.corners[j + 1]'hj).2
    · have h1' := (rankMap_eq_iff Y hyi hyi1).mpr h1
      have h2' := (rankMap_eq_iff Y hyj hyj1).mpr h2
      rw [dif_pos h1, dif_pos h2, dif_pos h1', dif_pos h2']
      dsimp only
      rw [hminX _ _ hxi hxi1, hminX _ _ hxj hxj1, hmaxX _ _ hxi hxi1, hmaxX _ _ hxj hxj1,
        hmaxX _ _ (hmin_mem hxi hxi1) (hmin_mem hxj hxj1),
        hminX _ _ (hmax_mem hxi hxi1) (hmax_mem hxj hxj1),
        rankMap_eq_iff Y hyi hyj,
        rankMap_lt_iff X (hmax_mem (hmin_mem hxi hxi1) (hmin_mem hxj hxj1))
          (hmin_mem (hmax_mem hxi hxi1) (hmax_mem hxj hxj1))]
    · have h1' := (rankMap_eq_iff Y hyi hyi1).mpr h1
      have h2' : rankMap Y (Q.corners[j]'(by omega)).2 ≠ rankMap Y (Q.corners[j + 1]'hj).2 :=
        fun h => h2 ((rankMap_eq_iff Y hyj hyj1).mp h)
      rw [dif_pos h1, dif_neg h2, dif_pos h1', dif_neg h2']
      simp
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 ≠ rankMap Y (P.corners[i + 1]'hi).2 :=
        fun h => h1 ((rankMap_eq_iff Y hyi hyi1).mp h)
      have h2' := (rankMap_eq_iff Y hyj hyj1).mpr h2
      rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']
      simp
    · have h1' : rankMap Y (P.corners[i]'(by omega)).2 ≠ rankMap Y (P.corners[i + 1]'hi).2 :=
        fun h => h1 ((rankMap_eq_iff Y hyi hyi1).mp h)
      have h2' : rankMap Y (Q.corners[j]'(by omega)).2 ≠ rankMap Y (Q.corners[j + 1]'hj).2 :=
        fun h => h2 ((rankMap_eq_iff Y hyj hyj1).mp h)
      rw [dif_neg h1, dif_neg h2, dif_neg h1', dif_neg h2']
      dsimp only
      rw [hminY _ _ hyi hyi1, hminY _ _ hyj hyj1, hmaxY _ _ hyi hyi1, hmaxY _ _ hyj hyj1,
        hmaxY _ _ (hmin_mem hyi hyi1) (hmin_mem hyj hyj1),
        hminY _ _ (hmax_mem hyi hyi1) (hmax_mem hyj hyj1),
        rankMap_eq_iff X hxi hxj,
        rankMap_lt_iff Y (hmax_mem (hmin_mem hyi hyi1) (hmin_mem hyj hyj1))
          (hmin_mem (hmax_mem hyi hyi1) (hmax_mem hyj hyj1))]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hsh⟩
    exact ⟨⟨i, hlenP ▸ hi⟩, ⟨j, hlenQ ▸ hj⟩, (hseg_iff i (hlenP ▸ hi) j (hlenQ ▸ hj)).mp hsh⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hsh⟩
    exact ⟨⟨i, hlenP ▸ hi⟩, ⟨j, hlenQ ▸ hj⟩, (hseg_iff i hi j hj).mpr hsh⟩

/-- A `k`-bend EPG representation of a finite simple graph `G` on `V`. -/
structure EPGRep {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  path : V → GridPath
  hbends : ∀ v, (path v).bends ≤ k
  hrep : ∀ u v, u ≠ v → (G.Adj u v ↔ (path u).sharesEdge (path v))

/-- **Lemma 1 (`lem:compress` in `bend_kmn.tex`)**: If a graph `G` on `p = |V|` vertices has
a `k`-bend EPG representation, then it has a `k`-bend EPG representation whose corner points
all lie in `{0, ..., q - 1}²` with `q = p * (k / 2 + 2)`. -/
theorem lem_compress_epg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (R : EPGRep G k) :
    ∃ R' : EPGRep G k,
      ∀ v : V, ∀ pt ∈ (R'.path v).corners,
        0 ≤ pt.1 ∧ pt.1 < ((Fintype.card V * (k / 2 + 2)) : ℤ) ∧
        0 ≤ pt.2 ∧ pt.2 < ((Fintype.card V * (k / 2 + 2)) : ℤ) := by
  let X : Finset ℤ := Finset.univ.biUnion fun v => (R.path v).xCoords
  let Y : Finset ℤ := Finset.univ.biUnion fun v => (R.path v).yCoords
  have hX_card : X.card ≤ Fintype.card V * (k / 2 + 2) := by
    calc X.card ≤ ∑ v : V, (R.path v).xCoords.card := Finset.card_biUnion_le
      _ ≤ ∑ _v : V, (k / 2 + 2) := Finset.sum_le_sum fun v _ => by
            have h1 := (gridPath_coords_card_le (R.path v)).1
            have h2 := R.hbends v
            omega
      _ = Fintype.card V * (k / 2 + 2) := by simp
  have hY_card : Y.card ≤ Fintype.card V * (k / 2 + 2) := by
    calc Y.card ≤ ∑ v : V, (R.path v).yCoords.card := Finset.card_biUnion_le
      _ ≤ ∑ _v : V, (k / 2 + 2) := Finset.sum_le_sum fun v _ => by
            have h1 := (gridPath_coords_card_le (R.path v)).2
            have h2 := R.hbends v
            omega
      _ = Fintype.card V * (k / 2 + 2) := by simp
  have hPX : ∀ v : V, (R.path v).xCoords ⊆ X :=
    fun v => Finset.subset_biUnion_of_mem (fun u => (R.path u).xCoords) (Finset.mem_univ v)
  have hPY : ∀ v : V, (R.path v).yCoords ⊆ Y :=
    fun v => Finset.subset_biUnion_of_mem (fun u => (R.path u).yCoords) (Finset.mem_univ v)
  let R' : EPGRep G k :=
    { path := fun v => compressPath X Y (R.path v) (hPX v) (hPY v)
      hbends := fun v => by simpa [compressPath, GridPath.bends] using R.hbends v
      hrep := fun u v huv => by
        rw [R.hrep u v huv, compressPath_sharesEdge_iff] }
  refine ⟨R', fun v pt hpt => ?_⟩
  simp only [R', compressPath, List.mem_map] at hpt
  obtain ⟨orig, horig, rfl⟩ := hpt
  have hx : orig.1 ∈ X := hPX v (List.mem_toFinset.mpr (List.mem_map.mpr ⟨orig, horig, rfl⟩))
  have hy : orig.2 ∈ Y := hPY v (List.mem_toFinset.mpr (List.mem_map.mpr ⟨orig, horig, rfl⟩))
  have hbx := rankMap_bounds X hx
  have hby := rankMap_bounds Y hy
  refine ⟨hbx.1, lt_of_lt_of_le hbx.2 (by exact_mod_cast hX_card),
          hby.1, lt_of_lt_of_le hby.2 (by exact_mod_cast hY_card)⟩

/-- Specialization of Lemma 1 to `K_{4,5}` (`p = 9, k = 2 ⇒ q = 27`, grid `{0, ..., 26}²`). -/
theorem lem_compress_K45_27 (G : SimpleGraph (Fin 4 ⊕ Fin 5)) (R : EPGRep G 2) :
    ∃ R' : EPGRep G 2,
      ∀ v, ∀ pt ∈ (R'.path v).corners,
        0 ≤ pt.1 ∧ pt.1 < 27 ∧ 0 ≤ pt.2 ∧ pt.2 < 27 := by
  obtain ⟨R', hR'⟩ := lem_compress_epg G 2 R
  refine ⟨R', fun v pt hpt => ?_⟩
  have h := hR' v pt hpt
  simpa [Fintype.card_sum, Fintype.card_fin] using h

/-! ## Section 3: Lemma 2 (Line Contact Forest) and Crowded-Point Component Bound -/

/-- An integer interval `[lo, hi]` with `lo < hi` on a fixed grid line. -/
structure LineSeg where
  lo : ℤ
  hi : ℤ
  hvalid : lo < hi
  deriving DecidableEq

/-- Two line segments overlap in at least one unit edge (`max lo₁ lo₂ < min hi₁ hi₂`). -/
def LineSeg.overlaps (I J : LineSeg) : Prop :=
  max I.lo J.lo < min I.hi J.hi

instance (I J : LineSeg) : Decidable (I.overlaps J) :=
  inferInstanceAs (Decidable (max I.lo J.lo < min I.hi J.hi))

/-- A family of segments on one line is edge-disjoint if no two distinct segments overlap. -/
def PairwiseEdgeDisjoint {ι : Type*} (f : ι → LineSeg) : Prop :=
  ∀ i j, i ≠ j → ¬ (f i).overlaps (f j)

/-- The bipartite contact graph `G_ℓ` on one line between an `A`-family and a `B`-family. -/
def contactGraph {ιA ιB : Type*} (segA : ιA → LineSeg) (segB : ιB → LineSeg) :
    SimpleGraph (ιA ⊕ ιB) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inr b => (segA a).overlaps (segB b)
    | Sum.inr b, Sum.inl a => (segA a).overlaps (segB b)
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

/-- **Lemma 2 (`lem:forest` in `bend_kmn.tex`)**: For ANY edge-disjoint family of `A`-segments
and ANY edge-disjoint family of `B`-segments on a fixed grid line `ℓ`, the bipartite contact
graph `G_ℓ = contactGraph segA segB` is **acyclic** (a forest)! -/
theorem contactGraph_isAcyclic {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    (segA : ιA → LineSeg) (segB : ιB → LineSeg)
    (hdisjA : PairwiseEdgeDisjoint segA) (hdisjB : PairwiseEdgeDisjoint segB) :
    (contactGraph segA segB).IsAcyclic := by
  intro v p hp
  let segOf : ιA ⊕ ιB → LineSeg := Sum.elim segA segB
  -- Collect all vertices on the cycle (every vertex in p.support) and pick one minimizing hi!
  let supp := p.support.toFinset
  have hsupp_ne : supp.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_min⟩ := supp.exists_min_image (fun u => (segOf u).hi) hsupp_ne
  -- Rotate the cycle to start at w!
  have hw_in : w ∈ p.support := List.mem_toFinset.mp hw_mem
  let q := p.rotate w hw_in
  have hq_cyc : q.IsCycle := hp.rotate hw_in
  have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
  -- On a cycle of length ≥ 3 starting at w, q.getVert 1 and q.getVert (q.length - 1) are two
  -- DISTINCT neighbors of w in contactGraph, both in p.support!
  let u₁ := q.getVert 1
  let u₂ := q.getVert (q.length - 1)
  have hu1_adj : (contactGraph segA segB).Adj w u₁ := by
    have h := q.adj_getVert_succ (show 0 < q.length by omega)
    simpa [u₁] using h
  have hu2_adj : (contactGraph segA segB).Adj w u₂ := by
    have h := q.adj_getVert_succ (show q.length - 1 < q.length by omega)
    have hlast : q.getVert (q.length - 1 + 1) = w := by
      rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length]
    rw [hlast] at h
    exact h.symm
  have hu1_ne_u2 : u₁ ≠ u₂ := by
    -- q.support.tail has Nodup (from IsCycle), and q.getVert 1, q.getVert (q.length - 1)
    -- are distinct positions 0 and q.length - 2 in q.support.tail!
    have hnodup : q.support.tail.Nodup := hq_cyc.support_nodup
    have hsupp_len : q.support.length = q.length + 1 := q.length_support
    have htail_len : q.support.tail.length = q.length := by
      cases hs : q.support with
      | nil => simp [hs] at hsupp_len
      | cons hd tl => simp [hs] at hsupp_len ⊢; omega
    have hget : ∀ k (hk : k < q.length), q.support.tail[k]'(by omega) = q.getVert (k + 1) := by
      intro k hk
      have h1 : q.support[k + 1]'(by omega) = q.getVert (k + 1) := q.getVert_eq_support_getElem (by omega) |>.symm
      rw [← h1, List.getElem_tail]
    intro heq
    have hidx : (⟨0, by omega⟩ : Fin q.support.tail.length) =
        ⟨q.length - 2, by omega⟩ := by
      apply (List.nodup_iff_injective_getElem.mp hnodup)
      have h0 := hget 0 (by omega)
      have hlast := hget (q.length - 2) (by omega)
      rw [show q.length - 2 + 1 = q.length - 1 by omega] at hlast
      exact h0.trans (heq.trans hlast.symm)
    have hval := congrArg Fin.val hidx
    simp at hval
    omega
  -- Both u₁ and u₂ lie in p.support, hence (segOf w).hi ≤ (segOf u₁).hi and ≤ (segOf u₂).hi!
  obtain ⟨rotN, hrot⟩ := p.support_rotate w hw_in
  have hmem_of_tail : ∀ x ∈ q.support.tail, x ∈ p.support := fun x hx =>
    List.mem_of_mem_tail (hrot ▸ List.mem_rotate.mpr hx)
  have hget_tail : ∀ k (hk : k < q.length), q.getVert (k + 1) ∈ q.support.tail := by
    intro k hk
    have hsupp_len : q.support.length = q.length + 1 := q.length_support
    have htail_len : q.support.tail.length = q.length := by
      cases hs : q.support with
      | nil => simp [hs] at hsupp_len
      | cons hd tl => simp [hs] at hsupp_len ⊢; omega
    have h1 : q.support[k + 1]'(by omega) = q.getVert (k + 1) := (q.getVert_eq_support_getElem (by omega)).symm
    have h2 : q.support.tail[k]'(by omega) = q.getVert (k + 1) := by rw [← h1, List.getElem_tail]
    rw [← h2]; exact List.getElem_mem _
  have hu1_supp : u₁ ∈ supp := by
    rw [List.mem_toFinset]
    exact hmem_of_tail u₁ (hget_tail 0 (by omega))
  have hu2_supp : u₂ ∈ supp := by
    rw [List.mem_toFinset]
    have hEq : q.length - 1 = (q.length - 2) + 1 := by omega
    exact hmem_of_tail u₂ (by dsimp only [u₂]; rw [hEq]; exact hget_tail (q.length - 2) (by omega))
  have hhi1 : (segOf w).hi ≤ (segOf u₁).hi := hw_min u₁ hu1_supp
  have hhi2 : (segOf w).hi ≤ (segOf u₂).hi := hw_min u₂ hu2_supp
  -- Since contactGraph is bipartite, u₁ and u₂ lie on the opposite side from w (hence same side!)
  cases hw : w with
  | inl a =>
    cases h1 : u₁ with
    | inl a' => simp [contactGraph, hw, h1] at hu1_adj
    | inr b₁ =>
      cases h2 : u₂ with
      | inl a' => simp [contactGraph, hw, h2] at hu2_adj
      | inr b₂ =>
        have hbne : b₁ ≠ b₂ := fun h => hu1_ne_u2 (by rw [h1, h2, h])
        simp only [contactGraph, hw, h1, h2, LineSeg.overlaps] at hu1_adj hu2_adj
        simp only [segOf, hw, h1, h2, Sum.elim_inl, Sum.elim_inr] at hhi1 hhi2
        have hlo1 : (segB b₁).lo < (segA a).hi :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hu1_adj (min_le_left _ _))
        have hlo2 : (segB b₂).lo < (segA a).hi :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hu2_adj (min_le_left _ _))
        have hov : (segB b₁).overlaps (segB b₂) := by
          unfold LineSeg.overlaps
          have hmax : max (segB b₁).lo (segB b₂).lo < (segA a).hi := max_lt hlo1 hlo2
          have hmin : (segA a).hi ≤ min (segB b₁).hi (segB b₂).hi := le_min hhi1 hhi2
          omega
        exact hdisjB b₁ b₂ hbne hov
  | inr b =>
    cases h1 : u₁ with
    | inr b' => simp [contactGraph, hw, h1] at hu1_adj
    | inl a₁ =>
      cases h2 : u₂ with
      | inr b' => simp [contactGraph, hw, h2] at hu2_adj
      | inl a₂ =>
        have hane : a₁ ≠ a₂ := fun h => hu1_ne_u2 (by rw [h1, h2, h])
        simp only [contactGraph, hw, h1, h2, LineSeg.overlaps] at hu1_adj hu2_adj
        simp only [segOf, hw, h1, h2, Sum.elim_inl, Sum.elim_inr] at hhi1 hhi2
        have hlo1 : (segA a₁).lo < (segB b).hi :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hu1_adj (min_le_right _ _))
        have hlo2 : (segA a₂).lo < (segB b).hi :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hu2_adj (min_le_right _ _))
        have hov : (segA a₁).overlaps (segA a₂) := by
          unfold LineSeg.overlaps
          have hmax : max (segA a₁).lo (segA a₂).lo < (segB b).hi := max_lt hlo1 hlo2
          have hmin : (segB b).hi ≤ min (segA a₁).hi (segA a₂).hi := le_min hhi1 hhi2
          omega
        exact hdisjA a₁ a₂ hane hov

/-- **Crowded-Point Component Lower Bound (`bend_kmn.tex` §5.1)**:
Suppose `G = contactGraph segA segB` on a nonempty line (`s_ℓ ≥ 1`), and `Z : Finset ℤ` is a
set of crowded coordinates on `ℓ`, meaning for every `z ∈ Z`:
(1) no segment on `ℓ` strictly straddles `z` (`∀ u, ¬ ((segOf u).lo < z ∧ z < (segOf u).hi)`),
(2) some segment covers `[z - 1, z]` (`∃ u, (segOf u).lo ≤ z - 1 ∧ z ≤ (segOf u).hi`),
(3) some segment covers `[z, z + 1]` (`∃ u, (segOf u).lo ≤ z ∧ z + 1 ≤ (segOf u).hi`).
Then the number of connected components of `G` is at least `1 + Z.card`! -/
theorem crowded_components_ge {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB]
    (segA : ιA → LineSeg) (segB : ιB → LineSeg)
    (hne : Nonempty (ιA ⊕ ιB))
    (Z : Finset ℤ)
    (hnostrad : ∀ z ∈ Z, ∀ u : ιA ⊕ ιB,
      ¬ ((Sum.elim segA segB u).lo < z ∧ z < (Sum.elim segA segB u).hi))
    (hcovL : ∀ z ∈ Z, ∃ u : ιA ⊕ ιB, (Sum.elim segA segB u).lo ≤ z - 1 ∧ z ≤ (Sum.elim segA segB u).hi)
    (hcovR : ∀ z ∈ Z, ∃ u : ιA ⊕ ιB, (Sum.elim segA segB u).lo ≤ z ∧ z + 1 ≤ (Sum.elim segA segB u).hi) :
    1 + Z.card ≤ Nat.card (contactGraph segA segB).ConnectedComponent := by
  classical
  let G := contactGraph segA segB
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  -- Key invariant: for any z ∈ Z, no edge of G crosses z, so along any walk, `hi ≤ z` is preserved!
  have hedge_side : ∀ z ∈ Z, ∀ u v : ιA ⊕ ιB, G.Adj u v →
      ((Sum.elim segA segB u).hi ≤ z ↔ (Sum.elim segA segB v).hi ≤ z) := by
    intro z hz u v hadj
    have hov : (Sum.elim segA segB u).overlaps (Sum.elim segA segB v) := by
      cases u <;> cases v
      · simp [G, contactGraph] at hadj
      · exact hadj
      · unfold LineSeg.overlaps at hadj ⊢
        rw [max_comm, min_comm]; exact hadj
      · simp [G, contactGraph] at hadj
    have hns_u := hnostrad z hz u
    have hns_v := hnostrad z hz v
    have hvu := (Sum.elim segA segB u).hvalid
    have hvv := (Sum.elim segA segB v).hvalid
    have hsplit_u : (Sum.elim segA segB u).hi ≤ z ∨ z ≤ (Sum.elim segA segB u).lo := by omega
    have hsplit_v : (Sum.elim segA segB v).hi ≤ z ∨ z ≤ (Sum.elim segA segB v).lo := by omega
    unfold LineSeg.overlaps at hov
    have hlt1 : (Sum.elim segA segB u).lo < (Sum.elim segA segB v).hi :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hov (min_le_right _ _))
    have hlt2 : (Sum.elim segA segB v).lo < (Sum.elim segA segB u).hi :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hov (min_le_left _ _))
    omega
  have hreach_side : ∀ z ∈ Z, ∀ u v : ιA ⊕ ιB, G.Reachable u v →
      ((Sum.elim segA segB u).hi ≤ z ↔ (Sum.elim segA segB v).hi ≤ z) := by
    intro z hz u v hr
    rcases hr with ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | @cons x y w hadj _ ih => exact (hedge_side z hz x y hadj).trans ih
  let slot : ιA ⊕ ιB → ℕ := fun u => (Z.filter fun z => ¬ (Sum.elim segA segB u).hi ≤ z).card
  have hslot_reach : ∀ u v, G.Reachable u v → slot u = slot v := by
    intro u v hr
    unfold slot
    congr 1; ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, h⟩; exact ⟨hz, fun hv => h ((hreach_side z hz u v hr).mpr hv)⟩
    · rintro ⟨hz, h⟩; exact ⟨hz, fun hu => h ((hreach_side z hz u v hr).mp hu)⟩
  let slotComp : G.ConnectedComponent → ℕ :=
    Quot.lift slot (fun u v hr => hslot_reach u v hr)
  have hhit_zero : ∃ c : G.ConnectedComponent, slotComp c = 0 := by
    by_cases hZ : Z.Nonempty
    · let z₀ := Z.min' hZ
      have hz₀ : z₀ ∈ Z := Finset.min'_mem Z hZ
      obtain ⟨u₀, hu0_lo, hu0_hi⟩ := hcovL z₀ hz₀
      have hns0 := hnostrad z₀ hz₀ u₀
      have hhi_eq : (Sum.elim segA segB u₀).hi = z₀ := by omega
      refine ⟨G.connectedComponentMk u₀, ?_⟩
      change slot u₀ = 0
      unfold slot
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz
      rw [not_not, hhi_eq]
      exact Finset.min'_le Z z hz
    · rw [Finset.not_nonempty_iff_eq_empty] at hZ
      obtain ⟨u₀⟩ := hne
      refine ⟨G.connectedComponentMk u₀, ?_⟩
      change slot u₀ = 0
      simp [slot, hZ]
  have hhit_pos : ∀ z ∈ Z, ∃ c : G.ConnectedComponent,
      slotComp c = 1 + (Z.filter fun w => w < z).card := by
    intro z hz
    obtain ⟨u, hu_lo, hu_hi⟩ := hcovR z hz
    refine ⟨G.connectedComponentMk u, ?_⟩
    change slot u = 1 + (Z.filter fun w => w < z).card
    unfold slot
    have hfilt : Z.filter (fun w => ¬ (Sum.elim segA segB u).hi ≤ w) =
        insert z (Z.filter fun w => w < z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hwZ, hlt⟩
        have hwlt : w < (Sum.elim segA segB u).hi := lt_of_not_ge hlt
        by_cases hwz : w = z
        · exact Or.inl hwz
        · right
          refine ⟨hwZ, ?_⟩
          by_contra hge
          have hzw : z < w := lt_of_le_of_ne (le_of_not_gt hge) (Ne.symm hwz)
          have hlo_lt_w : (Sum.elim segA segB u).lo < w := lt_of_le_of_lt hu_lo hzw
          exact hnostrad w hwZ u ⟨hlo_lt_w, hwlt⟩
      · rintro (rfl | ⟨hwZ, hwlt⟩)
        · exact ⟨hz, by omega⟩
        · exact ⟨hwZ, by omega⟩
    rw [hfilt, Finset.card_insert_of_notMem]
    · omega
    · simp
  let img := (Finset.univ : Finset G.ConnectedComponent).image slotComp
  let posImg := Z.image fun z => 1 + (Z.filter fun w => w < z).card
  have h0_in : (0 : ℕ) ∈ img := by
    obtain ⟨c, hc⟩ := hhit_zero
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  have hpos_sub : posImg ⊆ img := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨c, hc⟩ := hhit_pos z hz
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  have h0_notin : (0 : ℕ) ∉ posImg := by
    intro h0
    obtain ⟨z, _, hz0⟩ := Finset.mem_image.mp h0
    omega
  have hinj_pos : Set.InjOn (fun z => 1 + (Z.filter fun w => w < z).card) (Z : Set ℤ) := by
    intro a ha b hb heq
    dsimp only at heq
    have hcard_eq : (Z.filter fun w => w < a).card = (Z.filter fun w => w < b).card := by omega
    by_contra hne_ab
    rcases lt_or_gt_of_ne hne_ab with hab | hba
    · have hss : Z.filter (fun w => w < a) ⊂ Z.filter (fun w => w < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hab⟩, fun h => ?_⟩
        have ha_in : a ∈ Z.filter (fun w => w < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
        rw [← h] at ha_in
        exact lt_irrefl a (Finset.mem_filter.mp ha_in).2
      have := Finset.card_lt_card hss
      omega
    · have hss : Z.filter (fun w => w < b) ⊂ Z.filter (fun w => w < a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hba⟩, fun h => ?_⟩
        have hb_in : b ∈ Z.filter (fun w => w < a) := Finset.mem_filter.mpr ⟨hb, hba⟩
        rw [← h] at hb_in
        exact lt_irrefl b (Finset.mem_filter.mp hb_in).2
      have := Finset.card_lt_card hss
      omega
  have hpos_card : posImg.card = Z.card := Finset.card_image_of_injOn hinj_pos
  have hins_sub : insert 0 posImg ⊆ img := Finset.insert_subset h0_in hpos_sub
  rw [Nat.card_eq_fintype_card]
  calc 1 + Z.card
      = (insert 0 posImg).card := by rw [Finset.card_insert_of_notMem h0_notin, hpos_card]; omega
    _ ≤ img.card := Finset.card_le_card hins_sub
    _ ≤ (Finset.univ : Finset G.ConnectedComponent).card := Finset.card_image_le
    _ = Fintype.card G.ConnectedComponent := Finset.card_univ

/-- **Exact Integer HKU Identity (I) and Crossing-Bend Upper Bound (`bend_kmn.tex` §5.1)**:
Given `m, n` sides, bend cap `k`, active lines `h, v`, total bends `t = (k * (m + n)) - ε_s`,
total segments `s = (m + n) + t`, crowded points `g = g_3 + g_4`, and forest-component /
multi-contact excess `Δ = δ + M`:
1. If `m * n + M = K` (total contacts) and `K = s - (h + v + 2 * g + δ)` (forest + crowded
   component identity summed over all `h + v` lines), then
   `m * n + h + v + 2 * g + (δ + M) + ε_s = (k + 1) * (m + n)`.
2. Combined with `t ≤ 2 * (h * v - g) + 3 * g_3 + 4 * g_4` (at most 2 bends per side at any
   crossing in `L_v × L_h`), `2 * g` cancels identically to give:
   `2 * h * v + m * n + (m + n) ≥ (k + 1) * (m + n) + (m * n - (k + 1) * (m + n))` —
   explicitly: `2 * h * v ≥ (m * n - (m + n)) + h + v + (δ + M) + g_3`! -/
theorem hku_exact_identity_and_hv_bound
    (m n k h v t s g g3 g4 K M δ εs : ℕ)
    (hε : t + εs = k * (m + n))
    (hs : s = (m + n) + t)
    (hg : g = g3 + g4)
    (hK1 : m * n + M = K)
    (hK2 : K + (h + v + 2 * g + δ) = s)
    (ht_bound : t + 2 * g ≤ 2 * (h * v) + 3 * g3 + 4 * g4) :
    (m * n + h + v + 2 * g + (δ + M) + εs = (k + 1) * (m + n)) ∧
    (m * n + h + v + (δ + M) + g3 ≤ 2 * (h * v) + (m + n)) := by
  constructor
  · nlinarith
  · nlinarith

#print axioms obs_share_iff
#print axioms gridSeg_intersects_iff
#print axioms gridPath_coords_card_le
#print axioms lem_compress_epg
#print axioms lem_compress_K45_27
#print axioms contactGraph_isAcyclic
#print axioms crowded_components_ge
#print axioms hku_exact_identity_and_hv_bound

end Discoveries2026.BendEPGCompressAndForest
