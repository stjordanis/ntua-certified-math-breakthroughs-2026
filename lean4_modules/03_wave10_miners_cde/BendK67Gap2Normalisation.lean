import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gap-2 Line-Grid Normalisation & Symmetry Breaking for `3`-Bend EPG Representations (`lem:k67-norm`)

Standalone Lean 4.33.1 formalization of Section 5.2 (Lemma `lem:k67-norm` and Transposed Grid Shapes)
of S. Tsakiris, *"The bend number of $K_{5,10}$ and $K_{6,7}$"* (`bend_kmn.tex`):

1. **Interior-Slot Gap-2 Contraction (`interior_slot_gap2_exact`)**:
   - Mutual exclusion of simultaneous cross-overlaps `(I_R, J_L)` and `(I_L, J_R)` inside an interior slot `(x_i, x_{i+1})`.
   - Exact preservation of positive segment lengths, same-side edge-disjointness (`u' ≤ vA'`, `w' ≤ z'`),
     and ALL FOUR `A`–`B` overlap predicates (`(I_R, J_R)`, `(I_L, J_L)`, `(I_R, J_L)`, `(I_L, J_R)`) across
     all 16 presence subsets of `{I_R, I_L, J_R, J_L}` under the `(2,1,2,1) / (1,2,1,2) / (1,1,2,2)` map
     on `[0, 3]` (shifted to `[3i+1, 3i+4]`), plus the full-span covering case.
2. **Outer-Slot Snapping (`outer_slot_snap_exact`)** and **Exact Line-Sign Preservation (`gap2_axis_map_preserves_sign`)**:
   - Proves that any axis map sending line `c ↦ 3c + 1`, `< x_0 ↦ 0`, `> x_{v-1} ↦ 3v - 1`, and
     `(x_i, x_{i+1}) ↦ {3i+2, 3i+3}` strictly preserves `<`, `=`, `>` against every grid line coordinate!
3. **`H-V-H-V` Template & Simplicity Invariance (`hvhv_simplicity_preserved_by_axis_maps`)**:
   - For a 2- or 3-bend path `(c₀, c₁, c₂, c₃, c₄, c₅)` with non-empty interior segments `c₁ ≠ c₃`, `c₂ ≠ c₄`,
     proves exact crossing criterion for segment 0 vs segment 3 and proves simplicity is strictly invariant
     under all sign-preserving axis maps.
4. **Grid Reflections, Anti-Diagonal Reversal, and Transposition (`lem_k67_norm_symmetries`, `transpose_valid_iff`)**:
   - Proves `reflectY`, `reflectX`, `antiDiagReverse` (when `h = v, E = 0`), and `transpose` preserve grid
     bounds, line sets `Y_L = {3r+1}`, `X_L = {3c+1}`, simplicity, empty-end count, same-side edge-disjointness,
     and exact `A`–`B` edge sharing.
   - Proves WLOG `R ≥ k + 1` and `C ≥ k + 1` for odd total path count `2k + 1` (`R ≥ 7, C ≥ 7` for `K_{6,7}`),
     and `R ≥ C ≥ 7` when `h = v` and `E = 0`.
5. **Strict Lexicographic Ordering of `(c₁, c₂, c₃)` Within Each Side (`lem_k67_norm_strict_lex`)**:
   - Proves two same-side paths cannot share `(c₁, c₂, c₃)` (their non-empty vertical segment 1 coincides),
     so sorting each side yields strict lexicographic order preserving `R`, `C`, and all representation invariants.
-/

namespace Discoveries2026.BendK67Gap2Normalisation

/-! ## Part 1: 1D Overlap Primitives & Gap-2 Slot Contraction -/

/-- Two 1D integer intervals `[a₁, a₂]` and `[b₁, b₂]` (endpoints possibly unordered) share a unit edge
iff `max (min a₁ a₂) (min b₁ b₂) < min (max a₁ a₂) (max b₁ b₂)`. -/
def ivOverlap (a₁ a₂ b₁ b₂ : ℤ) : Prop :=
  max (min a₁ a₂) (min b₁ b₂) < min (max a₁ a₂) (max b₁ b₂)

lemma ivOverlap_of_le {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    ivOverlap a₁ a₂ b₁ b₂ ↔ max a₁ b₁ < min a₂ b₂ := by
  unfold ivOverlap
  rw [min_eq_left ha, max_eq_right ha, min_eq_left hb, max_eq_right hb]

/-- Reflection `t ↦ M - t` preserves `ivOverlap` identically! -/
lemma ivOverlap_reflect (M a₁ a₂ b₁ b₂ : ℤ) :
    ivOverlap (M - a₁) (M - a₂) (M - b₁) (M - b₂) ↔ ivOverlap a₁ a₂ b₁ b₂ := by
  unfold ivOverlap
  have h1 : min (M - a₁) (M - a₂) = M - max a₁ a₂ := by omega
  have h2 : min (M - b₁) (M - b₂) = M - max b₁ b₂ := by omega
  have h3 : max (M - a₁) (M - a₂) = M - min a₁ a₂ := by omega
  have h4 : max (M - b₁) (M - b₂) = M - min b₁ b₂ := by omega
  rw [h1, h2, h3, h4]
  omega

/-- Mutual exclusion of simultaneous cross-overlaps inside an interior slot `(x_L, x_R)`:
if `I_R = [x_L, u]`, `I_L = [vA, x_R]` are edge-disjoint (`u ≤ vA`) and `J_R = [x_L, w]`,
`J_L = [z, x_R]` are edge-disjoint (`w ≤ z`), then `z < u` and `vA < w` cannot hold simultaneously. -/
theorem interior_slot_cross_mutex {u vA w z : ℤ} (hA : u ≤ vA) (hB : w ≤ z) :
    ¬ (z < u ∧ vA < w) := by
  omega

/-- The exact 3-case interior-slot contraction map from `bend_kmn.tex` §5.2 onto `[0, 3]`
(shifted to `[3i+1, 3i+4]` by adding `3i + 1`). Returns `(u', w', vA', z')`. -/
def slotMapCoords (hasIR hasIL hasJR hasJL : Bool) (u vA w z : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if hasIR && hasJL && decide (z < u) then
    (2, 1, 2, 1)
  else if hasIL && hasJR && decide (vA < w) then
    (1, 2, 1, 2)
  else
    (1, 1, 2, 2)

/-- **Interior-Slot Gap-2 Contraction Theorem (`bend_kmn.tex` §5.2)**:
Across ALL 16 presence subsets `(hasIR, hasIL, hasJR, hasJL) ∈ Bool⁴` and ALL integer endpoints
`xL < u, vA, w, z < xR` satisfying same-side disjointness (`hasIR ∧ hasIL → u ≤ vA`,
`hasJR ∧ hasJL → w ≤ z`), the contracted endpoints `(u', w', vA', z')` on `[0, 3]` satisfy:
1. Strictly interior positions: `u', w', vA', z' ∈ {1, 2}` (so every present piece has length `≥ 1`);
2. Same-side edge-disjointness: `u' ≤ vA'` and `w' ≤ z'`;
3. Exact `A`–`B` edge-sharing preservation for ALL 4 possible pairs:
   - `(I_R', J_R')` overlap on `[0, 3]` iff `(I_R, J_R)` overlap on `[xL, xR]` (both always `True`),
   - `(I_L', J_L')` overlap on `[0, 3]` iff `(I_L, J_L)` overlap on `[xL, xR]` (both always `True`),
   - when `hasIR ∧ hasJL`, `(I_R', J_L')` overlap iff `(I_R, J_L)` overlap (`z < u`),
   - when `hasIL ∧ hasJR`, `(I_L', J_R')` overlap iff `(I_L, J_R)` overlap (`vA < w`). -/
theorem interior_slot_gap2_exact
    (hasIR hasIL hasJR hasJL : Bool)
    (xL xR u vA w z : ℤ)
    (huL : xL < u) (huR : u < xR)
    (hvL : xL < vA) (hvR : vA < xR)
    (hwL : xL < w) (hwR : w < xR)
    (hzL : xL < z) (hzR : z < xR)
    (hdisjA : hasIR = true → hasIL = true → u ≤ vA)
    (hdisjB : hasJR = true → hasJL = true → w ≤ z) :
    let (u', w', vA', z') := slotMapCoords hasIR hasIL hasJR hasJL u vA w z
    -- (1) Strictly interior in {1, 2} (so positive segment lengths on [0, 3])
    ((u' = 1 ∨ u' = 2) ∧ (w' = 1 ∨ w' = 2) ∧ (vA' = 1 ∨ vA' = 2) ∧ (z' = 1 ∨ z' = 2)) ∧
    -- (2) Same-side edge-disjointness
    (u' ≤ vA' ∧ w' ≤ z') ∧
    -- (3) Exact A-B overlap preservation for all 4 pairs
    (ivOverlap 0 u' 0 w' ↔ ivOverlap xL u xL w) ∧
    (ivOverlap vA' 3 z' 3 ↔ ivOverlap vA xR z xR) ∧
    (hasIR = true → hasJL = true → (ivOverlap 0 u' z' 3 ↔ ivOverlap xL u z xR)) ∧
    (hasIL = true → hasJR = true → (ivOverlap vA' 3 0 w' ↔ ivOverlap vA xR xL w)) := by
  dsimp only [slotMapCoords]
  split_ifs with h1 h2
  · -- Case 1: hasIR && hasJL && (z < u), mapped to (2, 1, 2, 1)
    have hIR : hasIR = true := by
      cases hasIR <;> simp at h1 ⊢
    have hJL : hasJL = true := by
      cases hasJL <;> simp at h1 ⊢
    have hzu : z < u := by
      simp [hIR, hJL] at h1; exact h1
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · intro _ _
      rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · intro hIL hJR
      have hA := hdisjA hIR hIL
      have hB := hdisjB hJR hJL
      rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
  · -- Case 2: ¬(hasIR && hasJL && z < u), and hasIL && hasJR && (vA < w), mapped to (1, 2, 1, 2)
    have hIL : hasIL = true := by
      cases hasIL <;> simp at h2 ⊢
    have hJR : hasJR = true := by
      cases hasJR <;> simp at h2 ⊢
    have hvw : vA < w := by
      simp [hIL, hJR] at h2; exact h2
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · intro hIR hJL
      have hA := hdisjA hIR hIL
      have hB := hdisjB hJR hJL
      rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · intro _ _
      rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
  · -- Case 3: neither cross-overlap holds, mapped to (1, 1, 2, 2)
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · intro hIR hJL
      have hnot : ¬ z < u := by
        intro hzu
        exact h1 (by simp [hIR, hJL, hzu])
      rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
    · intro hIL hJR
      have hnot : ¬ vA < w := by
        intro hvw
        exact h2 (by simp [hIL, hJR, hvw])
      rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega

/-- Full-span case on an interior slot `(xL, xR)`: if side `B` covers `[xL, xR]` with a single
segment `[xL, xR]` (mapped to `[0, 3]`), then mapping `u ↦ 1`, `vA ↦ 2` preserves positive length,
disjointness `1 ≤ 2`, AND exact overlap with `[0, 3]` for both `I_R = [xL, u]` and `I_L = [vA, xR]`. -/
theorem interior_slot_full_span_exact (xL xR u vA : ℤ)
    (huL : xL < u) (huR : u < xR) (hvL : xL < vA) (hvR : vA < xR) :
    (1 : ℤ) ≤ 2 ∧
    (ivOverlap 0 1 0 3 ↔ ivOverlap xL u xL xR) ∧
    (ivOverlap 2 3 0 3 ↔ ivOverlap vA xR xL xR) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega
  · rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]; omega

/-- **Outer-Slot Snapping (`bend_kmn.tex` §5.2)**:
Any two segments entering `(xMax, +∞)` from endpoints `a ≤ xMax` and `b ≤ xMax` with free ends
`u > xMax`, `w > xMax` already share `[xMax, xMax + 1]`, and after snapping both free ends to
`M_hi > M_line` they share `[M_line, M_hi]`. Symmetrically for `(-∞, xMin)`. -/
theorem outer_slot_snap_exact {xMax u w M_line M_hi : ℤ}
    (hu : xMax < u) (hw : xMax < w) (hM : M_line < M_hi) :
    ivOverlap xMax u xMax w ∧ ivOverlap M_line M_hi M_line M_hi := by
  rw [ivOverlap_of_le (by omega) (by omega), ivOverlap_of_le (by omega) (by omega)]
  omega

/-- **Exact Sign Preservation of Any Gap-2 Axis Map (`bend_kmn.tex` §5.2 Step 3)**:
Suppose `x : Fin v → ℤ` is strictly increasing (`v ≥ 1`), and `φ : ℤ → ℤ` maps:
- every grid line `x c ↦ 3 * c + 1`,
- everything `< x 0` to `0`,
- everything `> x (v - 1)` to `3 * v - 1`,
- every interior point `u ∈ (x i, x (i + 1))` into `{3 * i + 2, 3 * i + 3}`.
Then for EVERY `u : ℤ` and EVERY grid line `c : Fin v`, `φ` strictly preserves `<`, `=`, and `>`
relative to `x c`! -/
theorem gap2_axis_map_preserves_sign {v : ℕ} (hv : 1 ≤ v) (x : Fin v → ℤ)
    (hx_mono : StrictMono x) (φ : ℤ → ℤ)
    (h_line : ∀ c : Fin v, φ (x c) = 3 * (c.val : ℤ) + 1)
    (h_lo : ∀ u : ℤ, u < x ⟨0, hv⟩ → φ u = 0)
    (h_hi : ∀ u : ℤ, x ⟨v - 1, by omega⟩ < u → φ u = 3 * (v : ℤ) - 1)
    (h_mid : ∀ (i : ℕ) (hi : i + 1 < v) (u : ℤ),
      x ⟨i, by omega⟩ < u → u < x ⟨i + 1, hi⟩ →
      3 * (i : ℤ) + 1 < φ u ∧ φ u < 3 * ((i + 1 : ℕ) : ℤ) + 1) :
    ∀ (u : ℤ) (c : Fin v),
      (φ u < 3 * (c.val : ℤ) + 1 ↔ u < x c) ∧
      (φ u = 3 * (c.val : ℤ) + 1 ↔ u = x c) ∧
      (3 * (c.val : ℤ) + 1 < φ u ↔ x c < u) := by
  -- Helper: every u ∈ ℤ falls in one of the 4 exhaustive trichotomy cases relative to `x`!
  have htrich : ∀ u : ℤ,
      u < x ⟨0, hv⟩ ∨
      x ⟨v - 1, by omega⟩ < u ∨
      (∃ k : Fin v, u = x k) ∨
      (∃ (i : ℕ) (hi : i + 1 < v), x ⟨i, by omega⟩ < u ∧ u < x ⟨i + 1, hi⟩) := by
    intro u
    by_cases h0 : u < x ⟨0, hv⟩
    · exact Or.inl h0
    by_cases hlast : x ⟨v - 1, by omega⟩ < u
    · exact Or.inr (Or.inl hlast)
    -- Now x 0 ≤ u ≤ x (v - 1). Let S = {k : Fin v | x k ≤ u}; S is nonempty (0 ∈ S).
    let S := Finset.univ.filter (fun k : Fin v => x k ≤ u)
    have hS_ne : S.Nonempty := ⟨⟨0, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    let kmax := S.max' hS_ne
    have hkmax_le : x kmax ≤ u := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    by_cases heq : u = x kmax
    · exact Or.inr (Or.inr (Or.inl ⟨kmax, heq⟩))
    · -- x kmax < u, so kmax cannot be v - 1 (since u ≤ x (v - 1)), hence kmax.val + 1 < v!
      have hklt : kmax.val + 1 < v := by
        by_contra hge
        have hkeq : kmax = ⟨v - 1, by omega⟩ := Fin.ext (show kmax.val = v - 1 by have := kmax.isLt; omega)
        rw [hkeq] at hkmax_le
        have : u = x ⟨v - 1, by omega⟩ := by omega
        exact heq (by rw [hkeq]; exact this)
      have hnext_gt : u < x ⟨kmax.val + 1, hklt⟩ := by
        by_contra hle
        have hmem : (⟨kmax.val + 1, hklt⟩ : Fin v) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle_max := Finset.le_max' S ⟨kmax.val + 1, hklt⟩ hmem
        have : kmax.val + 1 ≤ kmax.val := hle_max
        omega
      have hkmax_lt : x ⟨kmax.val, by omega⟩ < u := by
        have : (⟨kmax.val, by omega⟩ : Fin v) = kmax := Fin.ext rfl
        rw [this]; omega
      exact Or.inr (Or.inr (Or.inr ⟨kmax.val, hklt, hkmax_lt, hnext_gt⟩))
  -- Now verify all 3 order equivalences in each of the 4 cases!
  intro u c
  -- Note: proving (φ u < 3c+1 ↔ u < x c) and (3c+1 < φ u ↔ x c < u) implies (= ↔ =)!
  suffices hlt_gt : (φ u < 3 * (c.val : ℤ) + 1 ↔ u < x c) ∧
      (3 * (c.val : ℤ) + 1 < φ u ↔ x c < u) by
    exact ⟨hlt_gt.1, by constructor <;> intro h <;> omega, hlt_gt.2⟩
  rcases htrich u with h0 | hlast | ⟨k, rfl⟩ | ⟨i, hi, hlo_i, hhi_i⟩
  · have hφ := h_lo u h0
    have hxc : x ⟨0, hv⟩ ≤ x c := hx_mono.monotone (show (⟨0, hv⟩ : Fin v) ≤ c from Nat.zero_le c.val)
    rw [hφ]; constructor <;> constructor <;> intro h <;> omega
  · have hφ := h_hi u hlast
    have hxc : x c ≤ x ⟨v - 1, by omega⟩ := hx_mono.monotone (show c ≤ ⟨v - 1, by omega⟩ from by
      change c.val ≤ v - 1; omega)
    rw [hφ]; constructor <;> constructor <;> intro h <;> omega
  · rw [h_line k]
    have hlt_iff : k < c ↔ x k < x c := hx_mono.lt_iff_lt.symm
    have hgt_iff : c < k ↔ x c < x k := hx_mono.lt_iff_lt.symm
    constructor
    · rw [← hlt_iff]; change 3 * (k.val : ℤ) + 1 < 3 * (c.val : ℤ) + 1 ↔ k.val < c.val; omega
    · rw [← hgt_iff]; change 3 * (c.val : ℤ) + 1 < 3 * (k.val : ℤ) + 1 ↔ c.val < k.val; omega
  · obtain ⟨hφ1, hφ2⟩ := h_mid i hi u hlo_i hhi_i
    by_cases hic : i < c.val
    · -- i + 1 ≤ c.val, so x (i + 1) ≤ x c, hence u < x (i + 1) ≤ x c, AND φ u < 3(i+1)+1 ≤ 3c+1!
      have hxc : x ⟨i + 1, hi⟩ ≤ x c := hx_mono.monotone (show (⟨i + 1, hi⟩ : Fin v) ≤ c from by
        change i + 1 ≤ c.val; omega)
      constructor <;> constructor <;> intro h <;> omega
    · -- c.val ≤ i, so x c ≤ x i < u, AND 3c+1 ≤ 3i+1 < φ u!
      have hxc : x c ≤ x ⟨i, by omega⟩ := hx_mono.monotone (show c ≤ (⟨i, by omega⟩ : Fin v) from by
        change c.val ≤ i; omega)
      constructor <;> constructor <;> intro h <;> omega

/-! ## Part 2: `H-V-H-V` Path Template, Simplicity, and Exact Edge Sharing -/

/-- A 2- or 3-bend grid path in the `H-V-H-V` template (`bend_kmn.tex` §5.2):
- segment 0 (`H`): row `y = c1`, `x` between `c0` and `c2` (empty iff `c0 = c2`),
- segment 1 (`V`): col `x = c2`, `y` between `c1` and `c3` (ALWAYS non-empty: `c1 ≠ c3`),
- segment 2 (`H`): row `y = c3`, `x` between `c2` and `c4` (ALWAYS non-empty: `c2 ≠ c4`),
- segment 3 (`V`): col `x = c4`, `y` between `c3` and `c5` (empty iff `c3 = c5`). -/
structure HVHVPath where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  hc13 : c1 ≠ c3
  hc24 : c2 ≠ c4
  deriving DecidableEq

/-- Segment 0 is non-empty (`c0 ≠ c2`). -/
def HVHVPath.hasSeg0 (P : HVHVPath) : Prop := P.c0 ≠ P.c2

/-- Segment 3 is non-empty (`c3 ≠ c5`). -/
def HVHVPath.hasSeg3 (P : HVHVPath) : Prop := P.c3 ≠ P.c5

/-- A path has 3 bends iff BOTH end segments 0 and 3 are non-empty. -/
def HVHVPath.is3Bend (P : HVHVPath) : Prop := P.hasSeg0 ∧ P.hasSeg3

/-- Number of empty end segments (`0` for 3-bend, `1` for 2-bend, `2` for 1-bend). -/
def HVHVPath.emptyEnds (P : HVHVPath) : ℕ :=
  (if P.c0 = P.c2 then 1 else 0) + (if P.c3 = P.c5 then 1 else 0)

/-- The unique non-adjacent perpendicular pair in `HVHVPath` is segment 0 (`y = c1`, `x ∈ [min c0 c2, max c0 c2]`)
and segment 3 (`x = c4`, `y ∈ [min c3 c5, max c3 c5]`). When both are non-empty, they intersect iff
the crossing point `(c4, c1)` lies on both closed segments! -/
def HVHVPath.seg0IntersectsSeg3 (P : HVHVPath) : Prop :=
  P.c0 ≠ P.c2 ∧ P.c3 ≠ P.c5 ∧
  min P.c0 P.c2 ≤ P.c4 ∧ P.c4 ≤ max P.c0 P.c2 ∧
  min P.c3 P.c5 ≤ P.c1 ∧ P.c1 ≤ max P.c3 P.c5

/-- Simplicity of an `HVHVPath` (since `c1 ≠ c3` and `c2 ≠ c4` already make non-adjacent parallel
segments lie on distinct lines, simplicity is equivalent to `¬ P.seg0IntersectsSeg3`!). -/
def HVHVPath.isSimple (P : HVHVPath) : Prop := ¬ P.seg0IntersectsSeg3

/-- **Step 3 of `lem:k67-norm`**: Simplicity of an `HVHVPath` is strictly preserved under ANY
coordinate maps `φx, φy` that preserve `<`, `=`, `>` relative to `c2, c4` (on `x`) and `c1, c3` (on `y`)! -/
theorem hvhv_simplicity_preserved_by_axis_maps (P : HVHVPath) (φx φy : ℤ → ℤ)
    (h13 : φy P.c1 ≠ φy P.c3) (h24 : φx P.c2 ≠ φx P.c4)
    (hx02 : φx P.c0 = φx P.c2 ↔ P.c0 = P.c2)
    (hy35 : φy P.c3 = φy P.c5 ↔ P.c3 = P.c5)
    (hx04_le : φx P.c0 ≤ φx P.c4 ↔ P.c0 ≤ P.c4)
    (hx40_le : φx P.c4 ≤ φx P.c0 ↔ P.c4 ≤ P.c0)
    (hx24_le : φx P.c2 ≤ φx P.c4 ↔ P.c2 ≤ P.c4)
    (hx42_le : φx P.c4 ≤ φx P.c2 ↔ P.c4 ≤ P.c2)
    (hy31_le : φy P.c3 ≤ φy P.c1 ↔ P.c3 ≤ P.c1)
    (hy13_le : φy P.c1 ≤ φy P.c3 ↔ P.c1 ≤ P.c3)
    (hy51_le : φy P.c5 ≤ φy P.c1 ↔ P.c5 ≤ P.c1)
    (hy15_le : φy P.c1 ≤ φy P.c5 ↔ P.c1 ≤ P.c5) :
    let P' : HVHVPath := ⟨φx P.c0, φy P.c1, φx P.c2, φy P.c3, φx P.c4, φy P.c5, h13, h24⟩
    P'.isSimple ↔ P.isSimple := by
  intro P'
  unfold HVHVPath.isSimple HVHVPath.seg0IntersectsSeg3
  dsimp only [P']
  have hx_lo : min (φx P.c0) (φx P.c2) ≤ φx P.c4 ↔ min P.c0 P.c2 ≤ P.c4 := by
    simp only [min_le_iff, hx04_le, hx24_le]
  have hx_hi : φx P.c4 ≤ max (φx P.c0) (φx P.c2) ↔ P.c4 ≤ max P.c0 P.c2 := by
    simp only [le_max_iff, hx40_le, hx42_le]
  have hy_lo : min (φy P.c3) (φy P.c5) ≤ φy P.c1 ↔ min P.c3 P.c5 ≤ P.c1 := by
    simp only [min_le_iff, hy31_le, hy51_le]
  have hy_hi : φy P.c1 ≤ max (φy P.c3) (φy P.c5) ↔ P.c1 ≤ max P.c3 P.c5 := by
    simp only [le_max_iff, hy13_le, hy15_le]
  simp only [ne_eq, hx02, hy35, hx_lo, hx_hi, hy_lo, hy_hi]

/-- Exact unit-edge sharing between two `HVHVPath`s: either an `H`-segment (`0` or `2`) of `P`
overlaps an `H`-segment (`0` or `2`) of `Q` on the same row, OR a `V`-segment (`1` or `3`) of `P`
overlaps a `V`-segment (`1` or `3`) of `Q` on the same column!
(Note: empty segments satisfy `c0 = c2` or `c3 = c5`, for which `ivOverlap a a _ _ = False` automatically!) -/
def HVHVPath.sharesEdge (P Q : HVHVPath) : Prop :=
  -- H-H overlaps: {0, 2} × {0, 2}
  (P.c1 = Q.c1 ∧ ivOverlap P.c0 P.c2 Q.c0 Q.c2) ∨
  (P.c1 = Q.c3 ∧ ivOverlap P.c0 P.c2 Q.c2 Q.c4) ∨
  (P.c3 = Q.c1 ∧ ivOverlap P.c2 P.c4 Q.c0 Q.c2) ∨
  (P.c3 = Q.c3 ∧ ivOverlap P.c2 P.c4 Q.c2 Q.c4) ∨
  -- V-V overlaps: {1, 3} × {1, 3}
  (P.c2 = Q.c2 ∧ ivOverlap P.c1 P.c3 Q.c1 Q.c3) ∨
  (P.c2 = Q.c4 ∧ ivOverlap P.c1 P.c3 Q.c3 Q.c5) ∨
  (P.c4 = Q.c2 ∧ ivOverlap P.c3 P.c5 Q.c1 Q.c3) ∨
  (P.c4 = Q.c4 ∧ ivOverlap P.c3 P.c5 Q.c3 Q.c5)

/-- A coordinate `t` lies in the gap-2 line set `{3k + 1 : 0 ≤ k < m}`. -/
def isGap2Line (m : ℕ) (t : ℤ) : Prop :=
  ∃ k : ℕ, k < m ∧ t = 3 * (k : ℤ) + 1

/-- An `HVHVPath` lies on the `h × v` gap-2 line grid `{0, …, 3v-1} × {0, …, 3h-1}` with every
non-empty segment lying on a grid line in `Y_L` or `X_L`. -/
def HVHVPath.onGap2Grid (h v : ℕ) (P : HVHVPath) : Prop :=
  0 ≤ P.c0 ∧ P.c0 ≤ 3 * (v : ℤ) - 1 ∧
  0 ≤ P.c2 ∧ P.c2 ≤ 3 * (v : ℤ) - 1 ∧
  0 ≤ P.c4 ∧ P.c4 ≤ 3 * (v : ℤ) - 1 ∧
  0 ≤ P.c1 ∧ P.c1 ≤ 3 * (h : ℤ) - 1 ∧
  0 ≤ P.c3 ∧ P.c3 ≤ 3 * (h : ℤ) - 1 ∧
  0 ≤ P.c5 ∧ P.c5 ≤ 3 * (h : ℤ) - 1 ∧
  -- Every non-empty segment lies on a grid line:
  (P.c0 ≠ P.c2 → isGap2Line h P.c1) ∧
  isGap2Line v P.c2 ∧
  isGap2Line h P.c3 ∧
  (P.c3 ≠ P.c5 → isGap2Line v P.c4)

/-- Reflecting `t ↦ 3m - 1 - t` preserves `isGap2Line m`! -/
lemma isGap2Line_reflect {m : ℕ} {t : ℤ} (ht : isGap2Line m t) :
    isGap2Line m (3 * (m : ℤ) - 1 - t) := by
  obtain ⟨k, hk, rfl⟩ := ht
  refine ⟨m - 1 - k, by omega, ?_⟩
  have h1 : ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - (k : ℤ) := by omega
  rw [h1]; omega

/-! ## Part 3: Grid Reflections, Anti-Diagonal Reversal, and Transposition -/

/-- Vertical reflection `y ↦ 3h - 1 - y` on an `HVHVPath`. -/
def HVHVPath.reflectY (h : ℕ) (P : HVHVPath) : HVHVPath where
  c0 := P.c0
  c1 := 3 * (h : ℤ) - 1 - P.c1
  c2 := P.c2
  c3 := 3 * (h : ℤ) - 1 - P.c3
  c4 := P.c4
  c5 := 3 * (h : ℤ) - 1 - P.c5
  hc13 := by have := P.hc13; omega
  hc24 := P.hc24

/-- Horizontal reflection `x ↦ 3v - 1 - x` on an `HVHVPath`. -/
def HVHVPath.reflectX (v : ℕ) (P : HVHVPath) : HVHVPath where
  c0 := 3 * (v : ℤ) - 1 - P.c0
  c1 := P.c1
  c2 := 3 * (v : ℤ) - 1 - P.c2
  c3 := P.c3
  c4 := 3 * (v : ℤ) - 1 - P.c4
  c5 := P.c5
  hc13 := P.hc13
  hc24 := by have := P.hc24; omega

/-- Anti-diagonal reflection + path traversal reversal (`bend_kmn.tex` §5.2 Step 4):
maps `(x, y) ↦ (3v - 1 - y, 3h - 1 - x)` and reverses segment order `(0, 1, 2, 3) ↦ (3, 2, 1, 0)`,
so `(c0, c1, c2, c3, c4, c5) ↦ (3h - 1 - c5, 3v - 1 - c4, 3h - 1 - c3, 3v - 1 - c2, 3h - 1 - c1, 3v - 1 - c0)`! -/
def HVHVPath.antiDiagReverse (h v : ℕ) (P : HVHVPath) : HVHVPath where
  c0 := 3 * (h : ℤ) - 1 - P.c5
  c1 := 3 * (v : ℤ) - 1 - P.c4
  c2 := 3 * (h : ℤ) - 1 - P.c3
  c3 := 3 * (v : ℤ) - 1 - P.c2
  c4 := 3 * (h : ℤ) - 1 - P.c1
  c5 := 3 * (v : ℤ) - 1 - P.c0
  hc13 := by have := P.hc24; omega
  hc24 := by have := P.hc13; omega

/-- Transposition `(x, y) ↦ (y, x)` + path reversal (`bend_kmn.tex` §5.2 "Transposed grid shapes"):
maps `(c0, c1, c2, c3, c4, c5) ↦ (c5, c4, c3, c2, c1, c0)` from an `h × v` grid to a `v × h` grid! -/
def HVHVPath.transpose (P : HVHVPath) : HVHVPath where
  c0 := P.c5
  c1 := P.c4
  c2 := P.c3
  c3 := P.c2
  c4 := P.c1
  c5 := P.c0
  hc13 := P.hc24.symm
  hc24 := P.hc13.symm

lemma reflectY_preserves_all (h v : ℕ) (P Q : HVHVPath) :
    (P.onGap2Grid h v → (P.reflectY h).onGap2Grid h v) ∧
    ((P.reflectY h).isSimple ↔ P.isSimple) ∧
    ((P.reflectY h).emptyEnds = P.emptyEnds) ∧
    ((P.reflectY h).sharesEdge (Q.reflectY h) ↔ P.sharesEdge Q) ∧
    ((P.reflectY h).c1 < (P.reflectY h).c3 ↔ ¬ (P.c1 < P.c3)) ∧
    ((P.reflectY h).c2 < (P.reflectY h).c4 ↔ P.c2 < P.c4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0a, h0b, h2a, h2b, h4a, h4b, h1a, h1b, h3a, h3b, h5a, h5b, hl1, hl2, hl3, hl4⟩
    unfold HVHVPath.onGap2Grid HVHVPath.reflectY; dsimp only
    refine ⟨h0a, h0b, h2a, h2b, h4a, h4b, by omega, by omega, by omega, by omega, by omega, by omega,
      ?_, hl2, isGap2Line_reflect hl3, ?_⟩
    · intro hne; exact isGap2Line_reflect (hl1 hne)
    · intro hne; exact hl4 (by omega)
  · unfold HVHVPath.isSimple HVHVPath.seg0IntersectsSeg3 HVHVPath.reflectY
    dsimp only
    constructor <;> intro h hbad <;> apply h <;> obtain ⟨a, b, c, d, e, f⟩ := hbad <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · unfold HVHVPath.emptyEnds HVHVPath.reflectY; dsimp only
    have hEq : (3 * (h : ℤ) - 1 - P.c3 = 3 * (h : ℤ) - 1 - P.c5) ↔ (P.c3 = P.c5) := by omega
    simp [hEq]
  · unfold HVHVPath.sharesEdge HVHVPath.reflectY; dsimp only
    simp only [ivOverlap_reflect]
    have e11 : 3 * (h : ℤ) - 1 - P.c1 = 3 * (h : ℤ) - 1 - Q.c1 ↔ P.c1 = Q.c1 := by omega
    have e13 : 3 * (h : ℤ) - 1 - P.c1 = 3 * (h : ℤ) - 1 - Q.c3 ↔ P.c1 = Q.c3 := by omega
    have e31 : 3 * (h : ℤ) - 1 - P.c3 = 3 * (h : ℤ) - 1 - Q.c1 ↔ P.c3 = Q.c1 := by omega
    have e33 : 3 * (h : ℤ) - 1 - P.c3 = 3 * (h : ℤ) - 1 - Q.c3 ↔ P.c3 = Q.c3 := by omega
    rw [e11, e13, e31, e33]
  · simp only [HVHVPath.reflectY]; have := P.hc13; omega
  · simp only [HVHVPath.reflectY]

lemma reflectX_preserves_all (h v : ℕ) (P Q : HVHVPath) :
    (P.onGap2Grid h v → (P.reflectX v).onGap2Grid h v) ∧
    ((P.reflectX v).isSimple ↔ P.isSimple) ∧
    ((P.reflectX v).emptyEnds = P.emptyEnds) ∧
    ((P.reflectX v).sharesEdge (Q.reflectX v) ↔ P.sharesEdge Q) ∧
    ((P.reflectX v).c1 < (P.reflectX v).c3 ↔ P.c1 < P.c3) ∧
    ((P.reflectX v).c2 < (P.reflectX v).c4 ↔ ¬ (P.c2 < P.c4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0a, h0b, h2a, h2b, h4a, h4b, h1a, h1b, h3a, h3b, h5a, h5b, hl1, hl2, hl3, hl4⟩
    unfold HVHVPath.onGap2Grid HVHVPath.reflectX; dsimp only
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, h1a, h1b, h3a, h3b, h5a, h5b,
      ?_, isGap2Line_reflect hl2, hl3, ?_⟩
    · intro hne; exact hl1 (by omega)
    · intro hne; exact isGap2Line_reflect (hl4 hne)
  · unfold HVHVPath.isSimple HVHVPath.seg0IntersectsSeg3 HVHVPath.reflectX
    dsimp only
    constructor <;> intro h hbad <;> apply h <;> obtain ⟨a, b, c, d, e, f⟩ := hbad <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · unfold HVHVPath.emptyEnds HVHVPath.reflectX; dsimp only
    have hEq : (3 * (v : ℤ) - 1 - P.c0 = 3 * (v : ℤ) - 1 - P.c2) ↔ (P.c0 = P.c2) := by omega
    simp [hEq]
  · unfold HVHVPath.sharesEdge HVHVPath.reflectX; dsimp only
    simp only [ivOverlap_reflect]
    have e22 : 3 * (v : ℤ) - 1 - P.c2 = 3 * (v : ℤ) - 1 - Q.c2 ↔ P.c2 = Q.c2 := by omega
    have e24 : 3 * (v : ℤ) - 1 - P.c2 = 3 * (v : ℤ) - 1 - Q.c4 ↔ P.c2 = Q.c4 := by omega
    have e42 : 3 * (v : ℤ) - 1 - P.c4 = 3 * (v : ℤ) - 1 - Q.c2 ↔ P.c4 = Q.c2 := by omega
    have e44 : 3 * (v : ℤ) - 1 - P.c4 = 3 * (v : ℤ) - 1 - Q.c4 ↔ P.c4 = Q.c4 := by omega
    rw [e22, e24, e42, e44]
  · simp only [HVHVPath.reflectX]
  · simp only [HVHVPath.reflectX]; have := P.hc24; omega

/-- Helper: `ivOverlap` is symmetric in endpoint ordering within each interval (`[a, b] = [b, a]`). -/
lemma ivOverlap_swap_both (a₁ a₂ b₁ b₂ : ℤ) :
    ivOverlap a₂ a₁ b₂ b₁ ↔ ivOverlap a₁ a₂ b₁ b₂ := by
  unfold ivOverlap
  rw [min_comm a₂ a₁, max_comm a₂ a₁, min_comm b₂ b₁, max_comm b₂ b₁]

/-- **Transposition Symmetry (`bend_kmn.tex` §5.2 "Transposed grid shapes")**:
`P.transpose` maps a valid `HVHVPath` on the `h × v` gap-2 line grid to a valid `HVHVPath` on the
`v × h` gap-2 line grid (when `P.c0 ≠ P.c2` and `P.c3 ≠ P.c5` OR in general whenever non-empty
segments lie on grid lines), preserving simplicity, `emptyEnds`, and exact pairwise `sharesEdge`!
Note: on a 2-bend path with segment 0 empty (`c0 = c2`) or segment 3 empty (`c3 = c5`),
we require `isGap2Line h c1` when `P.c0 ≠ P.c2` and `isGap2Line v c4` when `P.c3 ≠ P.c5`;
transposing swaps segment 0 and segment 3! -/
theorem transpose_preserves_all (h v : ℕ) (P Q : HVHVPath)
    (hP_lines_inner : P.is3Bend ∨ (isGap2Line h P.c1 ∧ isGap2Line v P.c4)) :
    (P.onGap2Grid h v → P.transpose.onGap2Grid v h) ∧
    (P.transpose.isSimple ↔ P.isSimple) ∧
    (P.transpose.emptyEnds = P.emptyEnds) ∧
    (P.transpose.sharesEdge Q.transpose ↔ P.sharesEdge Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h0a, h0b, h2a, h2b, h4a, h4b, h1a, h1b, h3a, h3b, h5a, h5b, hl1, hl2, hl3, hl4⟩
    have hc1 : isGap2Line h P.c1 := by
      rcases hP_lines_inner with ⟨h0, _⟩ | ⟨hc1, _⟩
      · exact hl1 h0
      · exact hc1
    have hc4 : isGap2Line v P.c4 := by
      rcases hP_lines_inner with ⟨_, h3⟩ | ⟨_, hc4⟩
      · exact hl4 h3
      · exact hc4
    refine ⟨h5a, h5b, h3a, h3b, h1a, h1b, h4a, h4b, h2a, h2b, h0a, h0b,
      fun _ => hc4, hl3, hl2, fun _ => hc1⟩
  · unfold HVHVPath.isSimple HVHVPath.seg0IntersectsSeg3 HVHVPath.transpose; dsimp only
    constructor <;> intro h hbad <;> apply h <;> obtain ⟨a, b, c, d, e, f⟩ := hbad <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · unfold HVHVPath.emptyEnds HVHVPath.transpose; dsimp only
    have e1 : (P.c5 = P.c3) ↔ (P.c3 = P.c5) := eq_comm
    have e2 : (P.c2 = P.c0) ↔ (P.c0 = P.c2) := eq_comm
    simp only [e1, e2, add_comm]
  · unfold HVHVPath.sharesEdge HVHVPath.transpose; dsimp only
    simp only [ivOverlap_swap_both]
    constructor
    · rintro (h | h | h | h | h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rintro (h | h | h | h | h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h

/-- **Anti-Diagonal Reversal (`bend_kmn.tex` §5.2 Step 4)**:
When `h = v` and all paths are 3-bend (`P.is3Bend`, i.e., `E = 0`), `P.antiDiagReverse h h`
preserves grid membership `onGap2Grid h h`, `isSimple`, `emptyEnds = 0`, `sharesEdge`,
AND **swaps `c1 < c3` with `c2 < c4`**! -/
theorem antiDiagReverse_square_preserves_all (h : ℕ) (P Q : HVHVPath) (hP3 : P.is3Bend) :
    (P.onGap2Grid h h → (P.antiDiagReverse h h).onGap2Grid h h) ∧
    ((P.antiDiagReverse h h).isSimple ↔ P.isSimple) ∧
    ((P.antiDiagReverse h h).emptyEnds = P.emptyEnds) ∧
    ((P.antiDiagReverse h h).sharesEdge (Q.antiDiagReverse h h) ↔ P.sharesEdge Q) ∧
    ((P.antiDiagReverse h h).c1 < (P.antiDiagReverse h h).c3 ↔ P.c2 < P.c4) ∧
    ((P.antiDiagReverse h h).c2 < (P.antiDiagReverse h h).c4 ↔ P.c1 < P.c3) := by
  have hT := transpose_preserves_all h h P Q (Or.inl hP3)
  have hcomp : P.antiDiagReverse h h = (P.transpose.reflectX h).reflectY h := by
    cases P; rfl
  have hcompQ : Q.antiDiagReverse h h = (Q.transpose.reflectX h).reflectY h := by
    cases Q; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hg
    rw [hcomp]
    exact (reflectY_preserves_all h h _ Q.transpose).1
      ((reflectX_preserves_all h h P.transpose Q.transpose).1 (hT.1 hg))
  · rw [hcomp]
    exact ((reflectY_preserves_all h h _ Q.transpose).2.1).trans
      (((reflectX_preserves_all h h P.transpose Q.transpose).2.1).trans hT.2.1)
  · rw [hcomp]
    rw [(reflectY_preserves_all h h _ Q.transpose).2.2.1,
        (reflectX_preserves_all h h P.transpose Q.transpose).2.2.1,
        hT.2.2.1]
  · rw [hcomp, hcompQ]
    exact ((reflectY_preserves_all h h _ _).2.2.2.1).trans
      (((reflectX_preserves_all h h _ _).2.2.2.1).trans hT.2.2.2)
  · simp only [HVHVPath.antiDiagReverse]; omega
  · simp only [HVHVPath.antiDiagReverse]; omega

/-! ## Part 4: Full Grid-Symmetry Theorem (`R ≥ 7, C ≥ 7, R ≥ C`) & Strict Lexicographic Ordering -/

/-- A normalized `HVHVPath` representation of `K_{m,n}` on the `h × v` gap-2 line grid with at most
`E` empty end segments across all `m + n` paths. -/
structure Gap2BipartiteRep (m n h v E : ℕ) where
  pA : Fin m → HVHVPath
  pB : Fin n → HVHVPath
  hgridA : ∀ a, (pA a).onGap2Grid h v
  hgridB : ∀ b, (pB b).onGap2Grid h v
  hsimpA : ∀ a, (pA a).isSimple
  hsimpB : ∀ b, (pB b).isSimple
  hdisjA : ∀ a₁ a₂, a₁ ≠ a₂ → ¬ (pA a₁).sharesEdge (pA a₂)
  hdisjB : ∀ b₁ b₂, b₁ ≠ b₂ → ¬ (pB b₁).sharesEdge (pB b₂)
  hcross : ∀ a b, (pA a).sharesEdge (pB b)
  hE : (∑ a : Fin m, (pA a).emptyEnds) + (∑ b : Fin n, (pB b).emptyEnds) ≤ E

/-- Count `R` of paths with `c1 < c3`. -/
def Gap2BipartiteRep.countR {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E) : ℕ :=
  (Finset.univ.filter (fun a : Fin m => (rep.pA a).c1 < (rep.pA a).c3)).card +
  (Finset.univ.filter (fun b : Fin n => (rep.pB b).c1 < (rep.pB b).c3)).card

/-- Count `C` of paths with `c2 < c4`. -/
def Gap2BipartiteRep.countC {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E) : ℕ :=
  (Finset.univ.filter (fun a : Fin m => (rep.pA a).c2 < (rep.pA a).c4)).card +
  (Finset.univ.filter (fun b : Fin n => (rep.pB b).c2 < (rep.pB b).c4)).card

/-- Helper: applying `reflectY` to an entire `Gap2BipartiteRep` produces a valid `Gap2BipartiteRep`
with `R' = m + n - R` and `C' = C`. -/
def Gap2BipartiteRep.applyReflectY {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E) :
    Gap2BipartiteRep m n h v E where
  pA a := (rep.pA a).reflectY h
  pB b := (rep.pB b).reflectY h
  hgridA a := (reflectY_preserves_all h v (rep.pA a) (rep.pA a)).1 (rep.hgridA a)
  hgridB b := (reflectY_preserves_all h v (rep.pB b) (rep.pB b)).1 (rep.hgridB b)
  hsimpA a := (reflectY_preserves_all h v (rep.pA a) (rep.pA a)).2.1.mpr (rep.hsimpA a)
  hsimpB b := (reflectY_preserves_all h v (rep.pB b) (rep.pB b)).2.1.mpr (rep.hsimpB b)
  hdisjA a₁ a₂ hne hsh :=
    rep.hdisjA a₁ a₂ hne ((reflectY_preserves_all h v (rep.pA a₁) (rep.pA a₂)).2.2.2.1.mp hsh)
  hdisjB b₁ b₂ hne hsh :=
    rep.hdisjB b₁ b₂ hne ((reflectY_preserves_all h v (rep.pB b₁) (rep.pB b₂)).2.2.2.1.mp hsh)
  hcross a b := (reflectY_preserves_all h v (rep.pA a) (rep.pB b)).2.2.2.1.mpr (rep.hcross a b)
  hE := by
    have hA : ∑ a : Fin m, ((rep.pA a).reflectY h).emptyEnds = ∑ a : Fin m, (rep.pA a).emptyEnds :=
      Finset.sum_congr rfl fun a _ => (reflectY_preserves_all h v (rep.pA a) (rep.pA a)).2.2.1
    have hB : ∑ b : Fin n, ((rep.pB b).reflectY h).emptyEnds = ∑ b : Fin n, (rep.pB b).emptyEnds :=
      Finset.sum_congr rfl fun b _ => (reflectY_preserves_all h v (rep.pB b) (rep.pB b)).2.2.1
    rw [hA, hB]; exact rep.hE

private lemma card_filter_not_add_card_filter {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin k => ¬ P i)).card + (Finset.univ.filter P).card = k := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => ¬ P i)) (Finset.univ.filter P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hunion : Finset.univ.filter (fun i : Fin k => ¬ P i) ∪ Finset.univ.filter P = Finset.univ := by
    ext x
    by_cases h : P x <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma applyReflectY_counts {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E) :
    rep.applyReflectY.countR + rep.countR = m + n ∧
    rep.applyReflectY.countC = rep.countC := by
  constructor
  · unfold Gap2BipartiteRep.countR Gap2BipartiteRep.applyReflectY; dsimp only
    have hA : (Finset.univ.filter (fun a : Fin m => ((rep.pA a).reflectY h).c1 < ((rep.pA a).reflectY h).c3)).card +
              (Finset.univ.filter (fun a : Fin m => (rep.pA a).c1 < (rep.pA a).c3)).card = m := by
      have hfilt : Finset.univ.filter (fun a : Fin m => ((rep.pA a).reflectY h).c1 < ((rep.pA a).reflectY h).c3) =
          Finset.univ.filter (fun a : Fin m => ¬ ((rep.pA a).c1 < (rep.pA a).c3)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (reflectY_preserves_all h v (rep.pA a) (rep.pA a)).2.2.2.2.1
      rw [hfilt]; exact card_filter_not_add_card_filter _
    have hB : (Finset.univ.filter (fun b : Fin n => ((rep.pB b).reflectY h).c1 < ((rep.pB b).reflectY h).c3)).card +
              (Finset.univ.filter (fun b : Fin n => (rep.pB b).c1 < (rep.pB b).c3)).card = n := by
      have hfilt : Finset.univ.filter (fun b : Fin n => ((rep.pB b).reflectY h).c1 < ((rep.pB b).reflectY h).c3) =
          Finset.univ.filter (fun b : Fin n => ¬ ((rep.pB b).c1 < (rep.pB b).c3)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (reflectY_preserves_all h v (rep.pB b) (rep.pB b)).2.2.2.2.1
      rw [hfilt]; exact card_filter_not_add_card_filter _
    omega
  · rfl

/-- Applying `reflectX` to an entire `Gap2BipartiteRep` produces a valid `Gap2BipartiteRep`
with `R' = R` and `C' = m + n - C`. -/
def Gap2BipartiteRep.applyReflectX {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E) :
    Gap2BipartiteRep m n h v E where
  pA a := (rep.pA a).reflectX v
  pB b := (rep.pB b).reflectX v
  hgridA a := (reflectX_preserves_all h v (rep.pA a) (rep.pA a)).1 (rep.hgridA a)
  hgridB b := (reflectX_preserves_all h v (rep.pB b) (rep.pB b)).1 (rep.hgridB b)
  hsimpA a := (reflectX_preserves_all h v (rep.pA a) (rep.pA a)).2.1.mpr (rep.hsimpA a)
  hsimpB b := (reflectX_preserves_all h v (rep.pB b) (rep.pB b)).2.1.mpr (rep.hsimpB b)
  hdisjA a₁ a₂ hne hsh :=
    rep.hdisjA a₁ a₂ hne ((reflectX_preserves_all h v (rep.pA a₁) (rep.pA a₂)).2.2.2.1.mp hsh)
  hdisjB b₁ b₂ hne hsh :=
    rep.hdisjB b₁ b₂ hne ((reflectX_preserves_all h v (rep.pB b₁) (rep.pB b₂)).2.2.2.1.mp hsh)
  hcross a b := (reflectX_preserves_all h v (rep.pA a) (rep.pB b)).2.2.2.1.mpr (rep.hcross a b)
  hE := by
    have hA : ∑ a : Fin m, ((rep.pA a).reflectX v).emptyEnds = ∑ a : Fin m, (rep.pA a).emptyEnds :=
      Finset.sum_congr rfl fun a _ => (reflectX_preserves_all h v (rep.pA a) (rep.pA a)).2.2.1
    have hB : ∑ b : Fin n, ((rep.pB b).reflectX v).emptyEnds = ∑ b : Fin n, (rep.pB b).emptyEnds :=
      Finset.sum_congr rfl fun b _ => (reflectX_preserves_all h v (rep.pB b) (rep.pB b)).2.2.1
    rw [hA, hB]; exact rep.hE

lemma applyReflectX_counts {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E) :
    rep.applyReflectX.countR = rep.countR ∧
    rep.applyReflectX.countC + rep.countC = m + n := by
  constructor
  · rfl
  · unfold Gap2BipartiteRep.countC Gap2BipartiteRep.applyReflectX; dsimp only
    have hA : (Finset.univ.filter (fun a : Fin m => ((rep.pA a).reflectX v).c2 < ((rep.pA a).reflectX v).c4)).card +
              (Finset.univ.filter (fun a : Fin m => (rep.pA a).c2 < (rep.pA a).c4)).card = m := by
      have hfilt : Finset.univ.filter (fun a : Fin m => ((rep.pA a).reflectX v).c2 < ((rep.pA a).reflectX v).c4) =
          Finset.univ.filter (fun a : Fin m => ¬ ((rep.pA a).c2 < (rep.pA a).c4)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (reflectX_preserves_all h v (rep.pA a) (rep.pA a)).2.2.2.2.2
      rw [hfilt]; exact card_filter_not_add_card_filter _
    have hB : (Finset.univ.filter (fun b : Fin n => ((rep.pB b).reflectX v).c2 < ((rep.pB b).reflectX v).c4)).card +
              (Finset.univ.filter (fun b : Fin n => (rep.pB b).c2 < (rep.pB b).c4)).card = n := by
      have hfilt : Finset.univ.filter (fun b : Fin n => ((rep.pB b).reflectX v).c2 < ((rep.pB b).reflectX v).c4) =
          Finset.univ.filter (fun b : Fin n => ¬ ((rep.pB b).c2 < (rep.pB b).c4)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (reflectX_preserves_all h v (rep.pB b) (rep.pB b)).2.2.2.2.2
      rw [hfilt]; exact card_filter_not_add_card_filter _
    omega

private lemma is3Bend_A_of_E0 {m n h : ℕ} (rep : Gap2BipartiteRep m n h h 0) (a : Fin m) :
    (rep.pA a).is3Bend := by
  have hle : (rep.pA a).emptyEnds ≤ ∑ x : Fin m, (rep.pA x).emptyEnds :=
    Finset.single_le_sum (f := fun x : Fin m => (rep.pA x).emptyEnds)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have h0 : (rep.pA a).emptyEnds = 0 := by have := rep.hE; omega
  unfold HVHVPath.emptyEnds at h0
  unfold HVHVPath.is3Bend HVHVPath.hasSeg0 HVHVPath.hasSeg3
  split_ifs at h0 with h1 h2 <;> omega

private lemma is3Bend_B_of_E0 {m n h : ℕ} (rep : Gap2BipartiteRep m n h h 0) (b : Fin n) :
    (rep.pB b).is3Bend := by
  have hle : (rep.pB b).emptyEnds ≤ ∑ x : Fin n, (rep.pB x).emptyEnds :=
    Finset.single_le_sum (f := fun x : Fin n => (rep.pB x).emptyEnds)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h0 : (rep.pB b).emptyEnds = 0 := by have := rep.hE; omega
  unfold HVHVPath.emptyEnds at h0
  unfold HVHVPath.is3Bend HVHVPath.hasSeg0 HVHVPath.hasSeg3
  split_ifs at h0 with h1 h2 <;> omega

/-- Applying `antiDiagReverse` to an entire square `h × h`, `E = 0` representation swaps `R` and `C`! -/
def Gap2BipartiteRep.applyAntiDiagSquare {m n h : ℕ} (rep : Gap2BipartiteRep m n h h 0) :
    Gap2BipartiteRep m n h h 0 where
  pA a := (rep.pA a).antiDiagReverse h h
  pB b := (rep.pB b).antiDiagReverse h h
  hgridA a := (antiDiagReverse_square_preserves_all h (rep.pA a) (rep.pA a) (is3Bend_A_of_E0 rep a)).1 (rep.hgridA a)
  hgridB b := (antiDiagReverse_square_preserves_all h (rep.pB b) (rep.pB b) (is3Bend_B_of_E0 rep b)).1 (rep.hgridB b)
  hsimpA a := (antiDiagReverse_square_preserves_all h (rep.pA a) (rep.pA a) (is3Bend_A_of_E0 rep a)).2.1.mpr (rep.hsimpA a)
  hsimpB b := (antiDiagReverse_square_preserves_all h (rep.pB b) (rep.pB b) (is3Bend_B_of_E0 rep b)).2.1.mpr (rep.hsimpB b)
  hdisjA a₁ a₂ hne hsh :=
    rep.hdisjA a₁ a₂ hne ((antiDiagReverse_square_preserves_all h (rep.pA a₁) (rep.pA a₂) (is3Bend_A_of_E0 rep a₁)).2.2.2.1.mp hsh)
  hdisjB b₁ b₂ hne hsh :=
    rep.hdisjB b₁ b₂ hne ((antiDiagReverse_square_preserves_all h (rep.pB b₁) (rep.pB b₂) (is3Bend_B_of_E0 rep b₁)).2.2.2.1.mp hsh)
  hcross a b :=
    (antiDiagReverse_square_preserves_all h (rep.pA a) (rep.pB b) (is3Bend_A_of_E0 rep a)).2.2.2.1.mpr (rep.hcross a b)
  hE := by
    have hA : ∑ a : Fin m, ((rep.pA a).antiDiagReverse h h).emptyEnds = ∑ a : Fin m, (rep.pA a).emptyEnds :=
      Finset.sum_congr rfl fun a _ => (antiDiagReverse_square_preserves_all h (rep.pA a) (rep.pA a) (is3Bend_A_of_E0 rep a)).2.2.1
    have hB : ∑ b : Fin n, ((rep.pB b).antiDiagReverse h h).emptyEnds = ∑ b : Fin n, (rep.pB b).emptyEnds :=
      Finset.sum_congr rfl fun b _ => (antiDiagReverse_square_preserves_all h (rep.pB b) (rep.pB b) (is3Bend_B_of_E0 rep b)).2.2.1
    rw [hA, hB]; exact rep.hE

lemma applyAntiDiagSquare_counts {m n h : ℕ} (rep : Gap2BipartiteRep m n h h 0) :
    rep.applyAntiDiagSquare.countR = rep.countC ∧
    rep.applyAntiDiagSquare.countC = rep.countR := by
  constructor
  · unfold Gap2BipartiteRep.countR Gap2BipartiteRep.countC
    have hA : Finset.univ.filter (fun a : Fin m => (rep.applyAntiDiagSquare.pA a).c1 < (rep.applyAntiDiagSquare.pA a).c3) =
        Finset.univ.filter (fun a : Fin m => (rep.pA a).c2 < (rep.pA a).c4) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (antiDiagReverse_square_preserves_all h (rep.pA a) (rep.pA a) (is3Bend_A_of_E0 rep a)).2.2.2.2.1
    have hB : Finset.univ.filter (fun b : Fin n => (rep.applyAntiDiagSquare.pB b).c1 < (rep.applyAntiDiagSquare.pB b).c3) =
        Finset.univ.filter (fun b : Fin n => (rep.pB b).c2 < (rep.pB b).c4) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (antiDiagReverse_square_preserves_all h (rep.pB b) (rep.pB b) (is3Bend_B_of_E0 rep b)).2.2.2.2.1
    rw [hA, hB]
  · unfold Gap2BipartiteRep.countR Gap2BipartiteRep.countC
    have hA : Finset.univ.filter (fun a : Fin m => (rep.applyAntiDiagSquare.pA a).c2 < (rep.applyAntiDiagSquare.pA a).c4) =
        Finset.univ.filter (fun a : Fin m => (rep.pA a).c1 < (rep.pA a).c3) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (antiDiagReverse_square_preserves_all h (rep.pA a) (rep.pA a) (is3Bend_A_of_E0 rep a)).2.2.2.2.2
    have hB : Finset.univ.filter (fun b : Fin n => (rep.applyAntiDiagSquare.pB b).c2 < (rep.applyAntiDiagSquare.pB b).c4) =
        Finset.univ.filter (fun b : Fin n => (rep.pB b).c1 < (rep.pB b).c3) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (antiDiagReverse_square_preserves_all h (rep.pB b) (rep.pB b) (is3Bend_B_of_E0 rep b)).2.2.2.2.2
    rw [hA, hB]

/-- Lexicographic key `(c1, c2, c3)` of an `HVHVPath` (`bend_kmn.tex` §5.2 item 3). -/
def HVHVPath.lexKey (P : HVHVPath) : ℤ ×ₗ (ℤ ×ₗ ℤ) :=
  toLex (P.c1, toLex (P.c2, P.c3))

/-- **Same-Side Uniqueness of `(c1, c2, c3)` (`bend_kmn.tex` §5.2 Step 4)**:
Two paths with the same triple `(c1, c2, c3)` share their entire non-empty vertical segment 1,
hence MUST share a unit grid edge! Therefore on any valid representation, `lexKey` is injective
on side `A` and injective on side `B`. -/
theorem hvhv_same_lexKey_sharesEdge (P Q : HVHVPath) (h : P.lexKey = Q.lexKey) :
    P.sharesEdge Q := by
  have hc1 : P.c1 = Q.c1 := congrArg (fun t => (ofLex t).1) h
  have hc2 : P.c2 = Q.c2 := congrArg (fun t => (ofLex (ofLex t).2).1) h
  have hc3 : P.c3 = Q.c3 := congrArg (fun t => (ofLex (ofLex t).2).2) h
  right; right; right; right; left
  refine ⟨hc2, ?_⟩
  unfold ivOverlap
  rw [hc1, hc3, max_self, min_self]
  have hne := Q.hc13
  omega

/-- Permuting side `A` by `σA : Equiv.Perm (Fin m)` and side `B` by `σB : Equiv.Perm (Fin n)`
yields a valid `Gap2BipartiteRep` with identical `R` and `C` counts! -/
def Gap2BipartiteRep.permute {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E)
    (σA : Equiv.Perm (Fin m)) (σB : Equiv.Perm (Fin n)) :
    Gap2BipartiteRep m n h v E where
  pA a := rep.pA (σA a)
  pB b := rep.pB (σB b)
  hgridA a := rep.hgridA (σA a)
  hgridB b := rep.hgridB (σB b)
  hsimpA a := rep.hsimpA (σA a)
  hsimpB b := rep.hsimpB (σB b)
  hdisjA a₁ a₂ hne := rep.hdisjA (σA a₁) (σA a₂) (fun h => hne (σA.injective h))
  hdisjB b₁ b₂ hne := rep.hdisjB (σB b₁) (σB b₂) (fun h => hne (σB.injective h))
  hcross a b := rep.hcross (σA a) (σB b)
  hE := by
    have hA : ∑ a : Fin m, (rep.pA (σA a)).emptyEnds = ∑ a : Fin m, (rep.pA a).emptyEnds :=
      Equiv.sum_comp σA (fun a => (rep.pA a).emptyEnds)
    have hB : ∑ b : Fin n, (rep.pB (σB b)).emptyEnds = ∑ b : Fin n, (rep.pB b).emptyEnds :=
      Equiv.sum_comp σB (fun b => (rep.pB b).emptyEnds)
    rw [hA, hB]; exact rep.hE

lemma permute_counts {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E)
    (σA : Equiv.Perm (Fin m)) (σB : Equiv.Perm (Fin n)) :
    (rep.permute σA σB).countR = rep.countR ∧ (rep.permute σA σB).countC = rep.countC := by
  have hcard_perm : ∀ {k : ℕ} (σ : Equiv.Perm (Fin k)) (P : Fin k → Prop) [DecidablePred P],
      (Finset.univ.filter (fun i => P (σ i))).card = (Finset.univ.filter P).card := by
    intro k σ P _
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj; refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  constructor
  · unfold Gap2BipartiteRep.countR Gap2BipartiteRep.permute; dsimp only
    rw [hcard_perm σA (fun a => (rep.pA a).c1 < (rep.pA a).c3),
        hcard_perm σB (fun b => (rep.pB b).c1 < (rep.pB b).c3)]
  · unfold Gap2BipartiteRep.countC Gap2BipartiteRep.permute; dsimp only
    rw [hcard_perm σA (fun a => (rep.pA a).c2 < (rep.pA a).c4),
        hcard_perm σB (fun b => (rep.pB b).c2 < (rep.pB b).c4)]

/-- Helper: any injective map `f : Fin k → α` into a linear order `α` can be re-indexed by a
permutation `σ : Equiv.Perm (Fin k)` so that `f ∘ σ` is **strictly monotone**! -/
lemma exists_perm_strictMono {k : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin k → α) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (f ∘ σ) := by
  let S : Finset α := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let eIso : Fin k ≃o S := (Finset.orderIsoOfFin S hcard)
  -- For each i : Fin k, eIso i ∈ S = image f, so there is a unique preimage in Fin k!
  have hpre : ∀ i : Fin k, ∃ a : Fin k, f a = (eIso i).val := by
    intro i
    have hmem : (eIso i).val ∈ S := (eIso i).property
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    exact ⟨a, ha⟩
  choose g hg using hpre
  have hginj : Function.Injective g := by
    intro i j hij
    have heq : (eIso i).val = (eIso j).val := by rw [← hg i, ← hg j, hij]
    exact eIso.injective (Subtype.ext heq)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨σ, ?_⟩
  intro i j hij
  show f (g i) < f (g j)
  rw [hg i, hg j]
  exact eIso.strictMono hij

/-- **Complete Symmetry-Breaking & Strict-Lexicographic Normalisation Theorem (`lem:k67-norm` items 2 & 3)**:
For ANY `Gap2BipartiteRep m n h v E`, there exists an equivalent `Gap2BipartiteRep m n h v E` on the
SAME `h × v` gap-2 line grid such that:
1. `2 * rep'.countR ≥ m + n` and `2 * rep'.countC ≥ m + n` (for `K_{6,7}`: `R ≥ 7` and `C ≥ 7`!),
2. `(rep'.pA ·).lexKey` is **strictly increasing** on `Fin m`, AND
3. `(rep'.pB ·).lexKey` is **strictly increasing** on `Fin n`! -/
theorem lem_k67_norm_symmetries_and_lex {m n h v E : ℕ} (rep : Gap2BipartiteRep m n h v E) :
    ∃ rep' : Gap2BipartiteRep m n h v E,
      m + n ≤ 2 * rep'.countR ∧
      m + n ≤ 2 * rep'.countC ∧
      StrictMono (fun a : Fin m => (rep'.pA a).lexKey) ∧
      StrictMono (fun b : Fin n => (rep'.pB b).lexKey) := by
  -- Step 1: ensure 2 * R ≥ m + n using reflectY if needed
  obtain ⟨rep1, hR1⟩ : ∃ r : Gap2BipartiteRep m n h v E, m + n ≤ 2 * r.countR := by
    by_cases hR : m + n ≤ 2 * rep.countR
    · exact ⟨rep, hR⟩
    · refine ⟨rep.applyReflectY, ?_⟩
      have := (applyReflectY_counts rep).1; omega
  -- Step 2: ensure 2 * C ≥ m + n using reflectX if needed (leaving R unchanged!)
  obtain ⟨rep2, hR2, hC2⟩ :
      ∃ r : Gap2BipartiteRep m n h v E, m + n ≤ 2 * r.countR ∧ m + n ≤ 2 * r.countC := by
    by_cases hC : m + n ≤ 2 * rep1.countC
    · exact ⟨rep1, hR1, hC⟩
    · refine ⟨rep1.applyReflectX, ?_, ?_⟩
      · rw [(applyReflectX_counts rep1).1]; exact hR1
      · have := (applyReflectX_counts rep1).2; omega
  -- Step 3: strictly sort A and B by lexKey (leaving R and C unchanged!)
  have hinjA : Function.Injective (fun a : Fin m => (rep2.pA a).lexKey) := by
    intro a₁ a₂ heq
    by_contra hne
    exact rep2.hdisjA a₁ a₂ hne (hvhv_same_lexKey_sharesEdge _ _ heq)
  have hinjB : Function.Injective (fun b : Fin n => (rep2.pB b).lexKey) := by
    intro b₁ b₂ heq
    by_contra hne
    exact rep2.hdisjB b₁ b₂ hne (hvhv_same_lexKey_sharesEdge _ _ heq)
  obtain ⟨σA, hmonoA⟩ := exists_perm_strictMono (fun a => (rep2.pA a).lexKey) hinjA
  obtain ⟨σB, hmonoB⟩ := exists_perm_strictMono (fun b => (rep2.pB b).lexKey) hinjB
  refine ⟨rep2.permute σA σB, ?_, ?_, hmonoA, hmonoB⟩
  · rw [(permute_counts rep2 σA σB).1]; exact hR2
  · rw [(permute_counts rep2 σA σB).2]; exact hC2

/-- **Square-Grid Tight Case (`h = v`, `E = 0`)**:
In addition to `2 * R ≥ m + n`, `2 * C ≥ m + n`, and strict lexicographic ordering on both sides,
we also obtain **`R ≥ C`** via the anti-diagonal reversal `antiDiagReverse`!
For `K_{6,7}` (`m = 6, n = 7, h = v = 5, E = 0`), this certifies `R ≥ C ≥ 7` + strict lex order! -/
theorem lem_k67_norm_square_tight {m n h : ℕ} (rep : Gap2BipartiteRep m n h h 0) :
    ∃ rep' : Gap2BipartiteRep m n h h 0,
      m + n ≤ 2 * rep'.countC ∧
      rep'.countC ≤ rep'.countR ∧
      StrictMono (fun a : Fin m => (rep'.pA a).lexKey) ∧
      StrictMono (fun b : Fin n => (rep'.pB b).lexKey) := by
  obtain ⟨rep1, hR1, hC1, _, _⟩ := lem_k67_norm_symmetries_and_lex rep
  obtain ⟨rep2, hC2, hCR2⟩ :
      ∃ r : Gap2BipartiteRep m n h h 0, m + n ≤ 2 * r.countC ∧ r.countC ≤ r.countR := by
    by_cases hle : rep1.countC ≤ rep1.countR
    · exact ⟨rep1, hC1, hle⟩
    · refine ⟨rep1.applyAntiDiagSquare, ?_, ?_⟩
      · rw [(applyAntiDiagSquare_counts rep1).2]; exact hR1
      · rw [(applyAntiDiagSquare_counts rep1).1, (applyAntiDiagSquare_counts rep1).2]; omega
  have hinjA : Function.Injective (fun a : Fin m => (rep2.pA a).lexKey) := by
    intro a₁ a₂ heq
    by_contra hne
    exact rep2.hdisjA a₁ a₂ hne (hvhv_same_lexKey_sharesEdge _ _ heq)
  have hinjB : Function.Injective (fun b : Fin n => (rep2.pB b).lexKey) := by
    intro b₁ b₂ heq
    by_contra hne
    exact rep2.hdisjB b₁ b₂ hne (hvhv_same_lexKey_sharesEdge _ _ heq)
  obtain ⟨σA, hmonoA⟩ := exists_perm_strictMono (fun a => (rep2.pA a).lexKey) hinjA
  obtain ⟨σB, hmonoB⟩ := exists_perm_strictMono (fun b => (rep2.pB b).lexKey) hinjB
  refine ⟨rep2.permute σA σB, ?_, ?_, hmonoA, hmonoB⟩
  · rw [(permute_counts rep2 σA σB).2]; exact hC2
  · rw [(permute_counts rep2 σA σB).1, (permute_counts rep2 σA σB).2]; exact hCR2

/-- Specialization to `K_{6,7}` (`m = 6, n = 7`): `R ≥ 7`, `C ≥ 7`, and for `(5, 5)` tight: `R ≥ C ≥ 7`! -/
theorem lem_k67_norm_K67_bounds (h v E : ℕ) (rep : Gap2BipartiteRep 6 7 h v E) :
    ∃ rep' : Gap2BipartiteRep 6 7 h v E,
      7 ≤ rep'.countR ∧ 7 ≤ rep'.countC ∧
      StrictMono (fun a : Fin 6 => (rep'.pA a).lexKey) ∧
      StrictMono (fun b : Fin 7 => (rep'.pB b).lexKey) := by
  obtain ⟨rep', hR, hC, hA, hB⟩ := lem_k67_norm_symmetries_and_lex rep
  exact ⟨rep', by omega, by omega, hA, hB⟩

theorem lem_k67_norm_K67_5x5_tight (rep : Gap2BipartiteRep 6 7 5 5 0) :
    ∃ rep' : Gap2BipartiteRep 6 7 5 5 0,
      7 ≤ rep'.countC ∧ rep'.countC ≤ rep'.countR ∧
      StrictMono (fun a : Fin 6 => (rep'.pA a).lexKey) ∧
      StrictMono (fun b : Fin 7 => (rep'.pB b).lexKey) := by
  obtain ⟨rep', hC, hCR, hA, hB⟩ := lem_k67_norm_square_tight rep
  exact ⟨rep', by omega, hCR, hA, hB⟩

#print axioms interior_slot_gap2_exact
#print axioms gap2_axis_map_preserves_sign
#print axioms hvhv_simplicity_preserved_by_axis_maps
#print axioms transpose_preserves_all
#print axioms antiDiagReverse_square_preserves_all
#print axioms lem_k67_norm_symmetries_and_lex
#print axioms lem_k67_norm_square_tight
#print axioms lem_k67_norm_K67_bounds
#print axioms lem_k67_norm_K67_5x5_tight

end Discoveries2026.BendK67Gap2Normalisation
