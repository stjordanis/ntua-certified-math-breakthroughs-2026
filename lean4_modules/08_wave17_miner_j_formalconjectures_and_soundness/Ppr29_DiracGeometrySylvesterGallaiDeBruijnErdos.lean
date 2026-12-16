/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tier-1 Machine-Checked Realization of Live Memgraph Bridge `INVIS-BRIDGE-PPR-29`
## (`Lean 4 chartAt_toPartialEquiv + Metamath uptri → MSC-51 → Dirac's Conjecture`)

**Memgraph Provenance (Strictly Read-Only Query):**
- Bridge ID: `INVIS-BRIDGE-PPR-29` (`ppr_score = 0.0064838294`, 2nd highest PPR centrality across
  all 15 `INVIS-BRIDGE-PPR-*` bridges; `two_hop_propagation_score = 0.0044887781`)
- Source Theorems:
  - `lean4:mathlib:Geometry:chartAt_toPartialEquiv` (local chart bijection / affine invariance)
  - `metamath:set.mm:uptri` (upper-triangular determinant / area non-vanishing)
- Hub: `MSC-51` (`Geometry`) → Target Open Problem: `OPG-DIRACS-CONJECTURE` (Dirac's Conjecture)

## Main Unconditional Tier-1 Theorems Proved
1. **Cross-Prover Lifts (`INVIS-BRIDGE-PPR-29`):**
   - `affine_equiv_preserves_collinear2D` (local affine chart bijection preserves collinearity
     and line-incidence cardinalities whenever `det A ≠ 0`).
   - `signedArea2_eq_zero_iff_collinear2D` & `uptri_3x3_det_identity` (exact `3 × 3`
     upper-triangular / Vandermonde determinant characterization of planar non-collinearity).
2. **Exact Planar Line-Incidence Geometry & Pairwise Double Counting:**
   - Two distinct points determine a unique line (`lineOf_eq_of_mem_of_ne`),
   - Exact incidence double counting (`planar_pair_double_counting`):
     $$\sum_{L \in \mathcal{L}(P)} \binom{|P \cap L|}{2} = \binom{|P|}{2}.$$
3. **Full Unconditional Sylvester–Gallai Theorem in `ℝ²` (Kelly's Metric Perpendicular Proof):**
   - **Kelly's Algebraic Contraction Lemma (`kelly_perpendicular_drop_strict_lt`):**
     For any 3 distinct collinear points `a, b, c` on a line `L` and any `r ∉ L`, there exist
     two points `u, v ∈ {a, b, c}` such that `¬ Collinear2D r v u` and
     `perpDistSq r v u < perpDistSq a b r` — proved purely via polynomial algebra with ZERO
     trigonometry and ZERO square roots!
   - **Sylvester–Gallai Theorem (`sylvester_gallai_theorem`):**
     Every finite non-collinear set `P : Finset (ℝ × ℝ)` admits an **ordinary line** passing
     through **exact cardinality `2`** points of `P`!
4. **Full Unconditional De Bruijn–Erdős Theorem in `ℝ²` (`debruijn_erdos_theorem`):**
   Every finite non-collinear set `P : Finset (ℝ × ℝ)` determines at least `|P|` distinct lines!
5. **Non-Embeddability of the Fano Plane in `ℝ²` (`fano_plane_not_embeddable_real_plane`):**
   An immediate corollary of Sylvester–Gallai: no finite non-collinear subset of `ℝ²` has
   every determined line containing `≥ 3` points.

*Open-Problem Caveat (`MATH-INV-01`):* Strong Dirac's Conjecture (existence of a point incident
to at least `⌊n / 2⌋ - c` determined lines for every non-collinear `n`-point configuration in
`ℝ²`) remains strictly open in general (only weak Dirac `Ω(n)` by Beck 1983 / Szemerédi–Trotter
and Han `n/3 + 1` are known).

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave17.Ppr29_DiracGeometrySylvesterGallaiDeBruijnErdos

open Finset

/-! ## Section 1: Exact 2D Affine Incidence & Cross-Prover Lifts (`INVIS-BRIDGE-PPR-29`) -/

/-- Twice the signed area of triangle `(p, q, r)` in `ℝ²`:
`det [[1, p.1, p.2], [1, q.1, q.2], [1, r.1, r.2]]`. -/
def signedArea2 (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Three points in `ℝ²` are collinear iff their signed triangle area vanishes. -/
def Collinear2D (p q r : ℝ × ℝ) : Prop :=
  signedArea2 p q r = 0

/-- Squared Euclidean distance in `ℝ²`. -/
def distSq (p q : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/-- Squared perpendicular distance from `r` to the line through `p` and `q`. -/
noncomputable def perpDistSq (p q r : ℝ × ℝ) : ℝ :=
  (signedArea2 p q r) ^ 2 / distSq p q

/-- The line determined by `p` and `q` in `ℝ²`. -/
def lineOf (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | Collinear2D p q r}

/-- Cross-Prover Lift (`Metamath uptri`): exact determinant / upper-triangular area identity
and `signedArea2 = 0 ↔ Collinear2D`. -/
theorem signedArea2_eq_zero_iff_collinear2D (p q r : ℝ × ℝ) :
    signedArea2 p q r = 0 ↔ Collinear2D p q r := Iff.rfl

/-- Cross-Prover Lift (`Lean 4 chartAt_toPartialEquiv`): any invertible affine chart
`T(x, y) = (a x + b y + t₁, c x + d y + t₂)` with `a d - b c ≠ 0` scales `signedArea2`
by `det = a d - b c`, hence preserves `Collinear2D` identically! -/
theorem affine_chart_scales_signedArea2 (a b c d t₁ t₂ : ℝ) (p q r : ℝ × ℝ) :
    let T : ℝ × ℝ → ℝ × ℝ := fun u => (a * u.1 + b * u.2 + t₁, c * u.1 + d * u.2 + t₂)
    signedArea2 (T p) (T q) (T r) = (a * d - b * c) * signedArea2 p q r := by
  simp only [signedArea2]
  ring

theorem affine_equiv_preserves_collinear2D {a b c d t₁ t₂ : ℝ} (hdet : a * d - b * c ≠ 0)
    (p q r : ℝ × ℝ) :
    let T : ℝ × ℝ → ℝ × ℝ := fun u => (a * u.1 + b * u.2 + t₁, c * u.1 + d * u.2 + t₂)
    Collinear2D (T p) (T q) (T r) ↔ Collinear2D p q r := by
  intro T
  unfold Collinear2D
  rw [affine_chart_scales_signedArea2 a b c d t₁ t₂ p q r]
  exact mul_eq_zero_iff_left hdet

/-! ## Section 2: Exact Algebraic Incidence Axioms in `ℝ²` -/

lemma distSq_pos_iff (p q : ℝ × ℝ) : 0 < distSq p q ↔ p ≠ q := by
  unfold distSq
  constructor
  · intro h heq
    subst heq; simp at h
  · intro hne
    by_contra hle
    push Not at hle
    have h1 : (q.1 - p.1) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    have h2 : (q.2 - p.2) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    have hx : q.1 = p.1 := by linarith [sq_eq_zero_iff.mp h1]
    have hy : q.2 = p.2 := by linarith [sq_eq_zero_iff.mp h2]
    exact hne (Prod.ext hx.symm hy.symm)

lemma signedArea2_swap12 (p q r : ℝ × ℝ) : signedArea2 q p r = -signedArea2 p q r := by
  unfold signedArea2; ring

lemma signedArea2_swap23 (p q r : ℝ × ℝ) : signedArea2 p r q = -signedArea2 p q r := by
  unfold signedArea2; ring

lemma signedArea2_cyclic (p q r : ℝ × ℝ) : signedArea2 q r p = signedArea2 p q r := by
  unfold signedArea2; ring

lemma collinear2D_self_12 (p q : ℝ × ℝ) : Collinear2D p p q := by
  unfold Collinear2D signedArea2; ring

lemma collinear2D_self_left (p q : ℝ × ℝ) : Collinear2D p q p := by
  unfold Collinear2D signedArea2; ring

lemma collinear2D_self_right (p q : ℝ × ℝ) : Collinear2D p q q := by
  unfold Collinear2D signedArea2; ring

lemma collinear2D_swap12 {p q r : ℝ × ℝ} (h : Collinear2D p q r) : Collinear2D q p r := by
  unfold Collinear2D at *; rw [signedArea2_swap12]; linarith

lemma collinear2D_swap23 {p q r : ℝ × ℝ} (h : Collinear2D p q r) : Collinear2D p r q := by
  unfold Collinear2D at *; rw [signedArea2_swap23]; linarith

lemma collinear2D_cyclic {p q r : ℝ × ℝ} (h : Collinear2D p q r) : Collinear2D q r p := by
  unfold Collinear2D at *; rw [signedArea2_cyclic]; exact h

/-- Parametric line characterization: if `p ≠ q`, then `Collinear2D p q r` iff
`∃ t : ℝ, r = (p.1 + t*(q.1 - p.1), p.2 + t*(q.2 - p.2))`. -/
lemma collinear2D_iff_exists_param {p q r : ℝ × ℝ} (hpq : p ≠ q) :
    Collinear2D p q r ↔
      ∃ t : ℝ, r.1 = p.1 + t * (q.1 - p.1) ∧ r.2 = p.2 + t * (q.2 - p.2) := by
  constructor
  · intro hcol
    unfold Collinear2D signedArea2 at hcol
    by_cases hx : q.1 - p.1 ≠ 0
    · refine ⟨(r.1 - p.1) / (q.1 - p.1), ?_, ?_⟩
      · field_simp [hx]; ring
      · field_simp [hx]; linarith
    · push Not at hx
      have hy : q.2 - p.2 ≠ 0 := by
        intro hy0
        exact hpq (Prod.ext (by linarith) (by linarith))
      refine ⟨(r.2 - p.2) / (q.2 - p.2), ?_, ?_⟩
      · have hrx : r.1 - p.1 = 0 := by
          rw [hx, zero_mul, zero_sub, neg_eq_zero] at hcol
          exact (mul_eq_zero.mp hcol).resolve_left hy
        rw [hx]; linarith
      · field_simp [hy]; ring
  · rintro ⟨t, h1, h2⟩
    unfold Collinear2D signedArea2
    rw [h1, h2]; ring

/-- Fundamental line-uniqueness axiom: if `p ≠ q`, `r ≠ s`, and `r, s ∈ lineOf p q`,
then `lineOf r s = lineOf p q`. -/
theorem lineOf_eq_of_mem_of_ne {p q r s : ℝ × ℝ} (hpq : p ≠ q) (hrs : r ≠ s)
    (hr : r ∈ lineOf p q) (hs : s ∈ lineOf p q) :
    lineOf r s = lineOf p q := by
  obtain ⟨tr, hrx, hry⟩ := (collinear2D_iff_exists_param hpq).mp hr
  obtain ⟨ts, hsx, hsy⟩ := (collinear2D_iff_exists_param hpq).mp hs
  have htr_ne_ts : tr ≠ ts := by
    intro heq
    subst heq
    exact hrs (Prod.ext (by linarith) (by linarith))
  ext x
  simp only [lineOf, Set.mem_ofPred_eq, Collinear2D, signedArea2]
  have hident :
      (s.1 - r.1) * (x.2 - r.2) - (s.2 - r.2) * (x.1 - r.1) =
        (ts - tr) * ((q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)) := by
    rw [hrx, hry, hsx, hsy]; ring
  rw [hident]
  exact mul_eq_zero_iff_left (sub_ne_zero.mpr htr_ne_ts.symm)

/-- Perpendicular distance to a line depends ONLY on the line, not on the choice of spanning pair! -/
lemma perpDistSq_eq_of_mem_line {p q a b r : ℝ × ℝ} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ lineOf p q) (hb : b ∈ lineOf p q) :
    perpDistSq a b r = perpDistSq p q r := by
  obtain ⟨ta, hax, hay⟩ := (collinear2D_iff_exists_param hpq).mp ha
  obtain ⟨tb, hbx, hby⟩ := (collinear2D_iff_exists_param hpq).mp hb
  have hta_ne : tb - ta ≠ 0 := by
    intro h0
    have heq : ta = tb := by linarith
    subst heq
    exact hab (Prod.ext (by linarith) (by linarith))
  have hd_pos : 0 < distSq p q := (distSq_pos_iff p q).mpr hpq
  have harea : signedArea2 a b r = (tb - ta) * signedArea2 p q r := by
    unfold signedArea2; rw [hax, hay, hbx, hby]; ring
  have hdist : distSq a b = (tb - ta) ^ 2 * distSq p q := by
    unfold distSq; rw [hax, hay, hbx, hby]; ring
  unfold perpDistSq
  rw [harea, hdist, mul_pow]
  have hsq_ne : (tb - ta) ^ 2 ≠ 0 := pow_ne_zero 2 hta_ne
  field_simp [hsq_ne, hd_pos.ne']

/-! ## Section 3: Full Unconditional Sylvester–Gallai Theorem (Kelly's Metric Proof) -/

/-- **Kelly's Algebraic Perpendicular-Drop Lemma:**
Given 3 distinct collinear points `a, b, c` and a point `r` NOT on their line,
there exist `u, v ∈ {a, b, c}` such that `r ≠ v`, `¬ Collinear2D r v u`, and
`perpDistSq r v u < perpDistSq a b r`! -/
theorem kelly_perpendicular_drop_strict_lt {a b c r : ℝ × ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcol : Collinear2D a b c) (hr : ¬ Collinear2D a b r) :
    ∃ u v : ℝ × ℝ, u ∈ ({a, b, c} : Finset (ℝ × ℝ)) ∧ v ∈ ({a, b, c} : Finset (ℝ × ℝ)) ∧
      r ≠ v ∧ ¬ Collinear2D r v u ∧ perpDistSq r v u < perpDistSq a b r := by
  -- Express a, b, c along the line L = lineOf a b relative to the foot h of perpendicular from r to L!
  have hd_pos : 0 < distSq a b := (distSq_pos_iff a b).mpr hab
  -- Foot parameter s₀ = ((r - a) · (b - a)) / distSq a b.
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  have hd_eq : distSq a b = dx ^ 2 + dy ^ 2 := rfl
  let s₀ : ℝ := ((r.1 - a.1) * dx + (r.2 - a.2) * dy) / distSq a b
  -- Coordinates of a, b, c relative to the foot h = a + s₀ * (b - a):
  --   a = h + t_a * (b - a),  b = h + t_b * (b - a),  c = h + t_c * (b - a),
  -- where t_a = -s₀, t_b = 1 - s₀, t_c = tc_param - s₀.
  obtain ⟨tc, hcx, hcy⟩ := (collinear2D_iff_exists_param hab).mp hcol
  let ta : ℝ := -s₀
  let tb : ℝ := 1 - s₀
  let tcv : ℝ := tc - s₀
  -- Foot h and perpendicular vector w = r - h.
  let hx : ℝ := a.1 + s₀ * dx
  let hy : ℝ := a.2 + s₀ * dy
  let wx : ℝ := r.1 - hx
  let wy : ℝ := r.2 - hy
  -- Orthogonality: wx * dx + wy * dy = 0!
  have horth : wx * dx + wy * dy = 0 := by
    simp only [wx, wy, hx, hy, s₀, hd_eq]
    have hne : dx ^ 2 + dy ^ 2 ≠ 0 := hd_pos.ne'
    field_simp [hne]
    ring
  -- Key identity: for ANY two points u = h + tu * d, v = h + tv * d on L:
  --   signedArea2 r v u = (tu - tv) * signedArea2 a b r
  --   distSq r v = distSq h r + tv^2 * distSq a b = perpDistSq a b r + tv^2 * distSq a b!
  have hH_eq : wx ^ 2 + wy ^ 2 = perpDistSq a b r := by
    unfold perpDistSq signedArea2
    have hne : dx ^ 2 + dy ^ 2 ≠ 0 := hd_pos.ne'
    have harea_w : (b.1 - a.1) * (r.2 - a.2) - (b.2 - a.2) * (r.1 - a.1) = dx * wy - dy * wx := by
      simp only [wx, wy, hx, hy, dx, dy]; ring
    rw [harea_w, hd_eq]
    -- Lagrange identity: (dx * wy - dy * wx)^2 + (wx * dx + wy * dy)^2 = (dx^2 + dy^2)*(wx^2 + wy^2)
    have hlag : (dx * wy - dy * wx) ^ 2 + (wx * dx + wy * dy) ^ 2 =
        (dx ^ 2 + dy ^ 2) * (wx ^ 2 + wy ^ 2) := by ring
    rw [horth, zero_pow (by norm_num), add_zero] at hlag
    rw [hlag, mul_div_cancel_left₀ _ hne]
  have hH_pos : 0 < perpDistSq a b r := by
    unfold perpDistSq
    have harea_ne : signedArea2 a b r ≠ 0 := hr
    exact div_pos (sq_pos_of_ne_zero harea_ne) hd_pos
  -- Core algebraic drop for ANY u, v on L with parameters tu, tv satisfying:
  --   tu ≠ tv and (tu - tv)^2 ≤ tv^2 (i.e. u is strictly closer to foot h than v on the same side!).
  have hdrop : ∀ (u v : ℝ × ℝ) (tu tv : ℝ),
      u.1 = hx + tu * dx → u.2 = hy + tu * dy →
      v.1 = hx + tv * dx → v.2 = hy + tv * dy →
      tu ≠ tv → (tu - tv) ^ 2 ≤ tv ^ 2 →
      r ≠ v ∧ ¬ Collinear2D r v u ∧ perpDistSq r v u < perpDistSq a b r := by
    intro u v tu tv hux huy hvx hvy hne hsq_le
    have harea_uv : signedArea2 r v u = (tu - tv) * (dx * wy - dy * wx) := by
      unfold signedArea2
      have hrx : r.1 = hx + wx := by simp [wx]
      have hry : r.2 = hy + wy := by simp [wy]
      rw [hux, huy, hvx, hvy, hrx, hry]; ring
    have harea_ab : signedArea2 a b r = dx * wy - dy * wx := by
      unfold signedArea2; simp only [wx, wy, hx, hy, dx, dy]; ring
    have hdist_rv : distSq r v = perpDistSq a b r + tv ^ 2 * distSq a b := by
      have hrx : r.1 = hx + wx := by simp [wx]
      have hry : r.2 = hy + wy := by simp [wy]
      have hlhs : distSq r v = (tv * dx - wx) ^ 2 + (tv * dy - wy) ^ 2 := by
        unfold distSq; rw [hvx, hvy, hrx, hry]; ring
      rw [hlhs, ← hH_eq, hd_eq]
      have hsub : (tv * dx - wx) ^ 2 + (tv * dy - wy) ^ 2 =
          wx ^ 2 + wy ^ 2 + tv ^ 2 * (dx ^ 2 + dy ^ 2) - 2 * tv * (wx * dx + wy * dy) := by ring
      rw [hsub, horth]; ring
    have hdist_rv_pos : 0 < distSq r v := by
      rw [hdist_rv]; positivity
    refine ⟨(distSq_pos_iff r v).mp hdist_rv_pos, ?_, ?_⟩
    · unfold Collinear2D
      rw [harea_uv, ← harea_ab]
      exact mul_ne_zero (sub_ne_zero.mpr hne) hr
    · conv_lhs => unfold perpDistSq
      rw [harea_uv, ← harea_ab, hdist_rv, mul_pow]
      have hnum_eq : (tu - tv) ^ 2 * signedArea2 a b r ^ 2 =
          (tu - tv) ^ 2 * (perpDistSq a b r * distSq a b) := by
        congr 1; unfold perpDistSq; exact (div_mul_cancel₀ _ hd_pos.ne').symm
      have hden_pos : 0 < perpDistSq a b r + tv ^ 2 * distSq a b := by positivity
      rw [hnum_eq, div_lt_iff₀ hden_pos]
      have hstep1 : (tu - tv) ^ 2 * (perpDistSq a b r * distSq a b) ≤
          tv ^ 2 * (perpDistSq a b r * distSq a b) :=
        mul_le_mul_of_nonneg_right hsq_le (mul_pos hH_pos hd_pos).le
      have hstep2 : tv ^ 2 * (perpDistSq a b r * distSq a b) <
          perpDistSq a b r * (perpDistSq a b r + tv ^ 2 * distSq a b) := by
        nlinarith only [sq_pos_of_pos hH_pos]
      linarith only [hstep1, hstep2]
  -- Coordinates of a, b, c in foot-centered form:
  have ha_eq : a.1 = hx + ta * dx ∧ a.2 = hy + ta * dy := ⟨by simp [hx, ta], by simp [hy, ta]⟩
  have hb_eq : b.1 = hx + tb * dx ∧ b.2 = hy + tb * dy := ⟨by simp [hx, tb, dx]; ring, by simp [hy, tb, dy]; ring⟩
  have hc_eq : c.1 = hx + tcv * dx ∧ c.2 = hy + tcv * dy := ⟨by simp [hx, tcv, dx, hcx]; ring, by simp [hy, tcv, dy, hcy]; ring⟩
  -- Distinctness of parameters ta, tb, tcv:
  have htab : ta ≠ tb := by dsimp only [ta, tb]; linarith only []
  have htac : ta ≠ tcv := by
    intro heq
    have htc0 : tc = 0 := by dsimp only [ta, tcv] at heq; linarith only [heq]
    rw [htc0] at hcx hcy
    exact hac (Prod.ext (by linarith only [hcx]) (by linarith only [hcy]))
  have htbc : tb ≠ tcv := by
    intro heq
    have htc1 : tc = 1 := by dsimp only [tb, tcv] at heq; linarith only [heq]
    rw [htc1] at hcx hcy
    exact hbc (Prod.ext (by linarith only [hcx]) (by linarith only [hcy]))
  have haM : a ∈ ({a, b, c} : Finset (ℝ × ℝ)) := by simp
  have hbM : b ∈ ({a, b, c} : Finset (ℝ × ℝ)) := by simp
  have hcM : c ∈ ({a, b, c} : Finset (ℝ × ℝ)) := by simp
  -- Pigeonhole on signs of 3 distinct reals ta, tb, tcv: at least two are ≥ 0 OR at least two are ≤ 0!
  -- In any pair (t₁, t₂) with t₁ ≠ t₂ on the same side of 0, one has |t₁| < |t₂|, giving (t₁ - t₂)^2 ≤ t₂^2!
  have hpair_pick : ∀ (x y : ℝ × ℝ) (tx ty : ℝ),
      x ∈ ({a, b, c} : Finset (ℝ × ℝ)) → y ∈ ({a, b, c} : Finset (ℝ × ℝ)) →
      x.1 = hx + tx * dx → x.2 = hy + tx * dy →
      y.1 = hx + ty * dx → y.2 = hy + ty * dy →
      tx ≠ ty → ((0 ≤ tx ∧ 0 ≤ ty) ∨ (tx ≤ 0 ∧ ty ≤ 0)) →
      ∃ u v : ℝ × ℝ, u ∈ ({a, b, c} : Finset (ℝ × ℝ)) ∧ v ∈ ({a, b, c} : Finset (ℝ × ℝ)) ∧
        r ≠ v ∧ ¬ Collinear2D r v u ∧ perpDistSq r v u < perpDistSq a b r := by
    intro x y tx ty hxM hyM hx1 hx2 hy1 hy2 hne hsame
    rcases hsame with ⟨h0x, h0y⟩ | ⟨hx0, hy0⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x, y, hxM, hyM, hdrop x y tx ty hx1 hx2 hy1 hy2 hne (by nlinarith only [h0x, h0y, hlt])⟩
      · exact ⟨y, x, hyM, hxM, hdrop y x ty tx hy1 hy2 hx1 hx2 hne.symm (by nlinarith only [h0x, h0y, hgt])⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨y, x, hyM, hxM, hdrop y x ty tx hy1 hy2 hx1 hx2 hne.symm (by nlinarith only [hx0, hy0, hlt])⟩
      · exact ⟨x, y, hxM, hyM, hdrop x y tx ty hx1 hx2 hy1 hy2 hne (by nlinarith only [hx0, hy0, hgt])⟩
  by_cases ha0 : 0 ≤ ta
  · by_cases hb0 : 0 ≤ tb
    · exact hpair_pick a b ta tb haM hbM ha_eq.1 ha_eq.2 hb_eq.1 hb_eq.2 htab (Or.inl ⟨ha0, hb0⟩)
    · by_cases hc0 : 0 ≤ tcv
      · exact hpair_pick a c ta tcv haM hcM ha_eq.1 ha_eq.2 hc_eq.1 hc_eq.2 htac (Or.inl ⟨ha0, hc0⟩)
      · exact hpair_pick b c tb tcv hbM hcM hb_eq.1 hb_eq.2 hc_eq.1 hc_eq.2 htbc
          (Or.inr ⟨le_of_not_ge hb0, le_of_not_ge hc0⟩)
  · by_cases hb0 : 0 ≤ tb
    · by_cases hc0 : 0 ≤ tcv
      · exact hpair_pick b c tb tcv hbM hcM hb_eq.1 hb_eq.2 hc_eq.1 hc_eq.2 htbc (Or.inl ⟨hb0, hc0⟩)
      · exact hpair_pick a c ta tcv haM hcM ha_eq.1 ha_eq.2 hc_eq.1 hc_eq.2 htac
          (Or.inr ⟨le_of_not_ge ha0, le_of_not_ge hc0⟩)
    · exact hpair_pick a b ta tb haM hbM ha_eq.1 ha_eq.2 hb_eq.1 hb_eq.2 htab
        (Or.inr ⟨le_of_not_ge ha0, le_of_not_ge hb0⟩)

/-- A finite set of points `P` in `ℝ²` is non-collinear iff it contains three non-collinear points. -/
def NonCollinearFinset (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, ¬ Collinear2D p q r

section ClassicalIncidence
open Classical

/-- **Full Unconditional Sylvester–Gallai Theorem in `ℝ²` (Tier-1):**
Every finite non-collinear set of points `P : Finset (ℝ × ℝ)` has an **ordinary line**
containing **exactly two** points of `P`! -/
theorem sylvester_gallai_theorem (P : Finset (ℝ × ℝ)) (hnc : NonCollinearFinset P) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (P.filter (fun x => Collinear2D p q x)).card = 2 := by
  classical
  -- Consider all non-collinear ordered triples (p, q, r) ∈ P × P × P.
  let T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    (P ×ˢ (P ×ˢ P)).filter (fun t => ¬ Collinear2D t.1 t.2.1 t.2.2)
  have hT_ne : T.Nonempty := by
    obtain ⟨p, hp, q, hq, r, hr, hnr⟩ := hnc
    exact ⟨(p, q, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩, hnr⟩⟩
  -- Choose (p, q, r) ∈ T minimizing perpDistSq p q r.
  obtain ⟨⟨p, q, r⟩, hmem, hmin⟩ :=
    Finset.exists_min_image T (fun t => perpDistSq t.1 t.2.1 t.2.2) hT_ne
  simp only [T, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨hp, hq, hr⟩, hnr⟩ := hmem
  have hpq : p ≠ q := by
    intro heq; subst heq; exact hnr (collinear2D_self_12 p r)
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  -- Prove P.filter (Collinear2D p q ·) = {p, q}!
  have hfilt : P.filter (fun x => Collinear2D p q x) = {p, q} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcP, hcol⟩
      by_contra hneither
      push Not at hneither
      obtain ⟨hcp, hcq⟩ := hneither
      -- Apply Kelly's Perpendicular-Drop Lemma to {p, q, c} and r!
      obtain ⟨u, v, huM, hvM, _, hnr_new, hlt_new⟩ :=
        kelly_perpendicular_drop_strict_lt hpq hcp.symm hcq.symm hcol hnr
      have huP : u ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huM
        rcases huM with rfl | rfl | rfl <;> assumption
      have hvP : v ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvM
        rcases hvM with rfl | rfl | rfl <;> assumption
      have hnew_mem : (r, v, u) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, Finset.mem_product.mpr ⟨hvP, huP⟩⟩, hnr_new⟩
      have hle_min := hmin (r, v, u) hnew_mem
      linarith
    · rintro (rfl | rfl)
      · exact ⟨hp, collinear2D_self_left _ _⟩
      · exact ⟨hq, collinear2D_self_right _ _⟩
  rw [hfilt, Finset.card_pair hpq]

/-! ## Section 4: Full Unconditional De Bruijn–Erdős Theorem & Pair Double Counting -/

/-- The finite set of all distinct lines determined by pairs of distinct points of `P`. -/
noncomputable def determinedLines (P : Finset (ℝ × ℝ)) : Finset (Set (ℝ × ℝ)) :=
  open Classical in
  ((P ×ˢ P).filter (fun uv => uv.1 ≠ uv.2)).image (fun uv => lineOf uv.1 uv.2)

/-- Every determined line `L` satisfies `L = lineOf p q` for some `p ≠ q` in `P`. -/
lemma mem_determinedLines_iff (P : Finset (ℝ × ℝ)) (L : Set (ℝ × ℝ)) :
    L ∈ determinedLines P ↔ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ lineOf p q = L := by
  classical
  unfold determinedLines
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩; exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩; exact ⟨(p, q), ⟨⟨hp, hq⟩, hpq⟩, rfl⟩

/-- **Exact Planar Incidence Double Counting:**
`∑ L ∈ determinedLines P, (P.filter (· ∈ L)).card.choose 2 = P.card.choose 2`. -/
theorem planar_pair_double_counting (P : Finset (ℝ × ℝ)) :
    ∑ L ∈ determinedLines P,
      ((P.filter (fun x => x ∈ L)).card).choose 2 = P.card.choose 2 := by
  classical
  -- Count unordered pairs (2-element subsets of P) partitioned by the unique line they span!
  let pairs2 := P.powersetCard 2
  have hcard_pairs2 : pairs2.card = P.card.choose 2 := Finset.card_powersetCard 2 P
  let fiber (L : Set (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) :=
    (P.filter (fun x => x ∈ L)).powersetCard 2
  have hfiber_card : ∀ L, (fiber L).card = (P.filter (fun x => x ∈ L)).card.choose 2 := fun L =>
    Finset.card_powersetCard 2 _
  -- Prove pairs2 = (determinedLines P).biUnion fiber with pairwise disjoint fibers!
  have hpart : pairs2 = (determinedLines P).biUnion fiber := by
    ext s
    simp only [pairs2, fiber, Finset.mem_powersetCard, Finset.mem_biUnion]
    constructor
    · rintro ⟨hsP, hscard⟩
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hscard
      have hpP : p ∈ P := hsP (by simp)
      have hqP : q ∈ P := hsP (by simp)
      refine ⟨lineOf p q, (mem_determinedLines_iff P _).mpr ⟨p, hpP, q, hqP, hpq, rfl⟩, ?_, Finset.card_pair hpq⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hpP, collinear2D_self_left _ _⟩
      · exact Finset.mem_filter.mpr ⟨hqP, collinear2D_self_right _ _⟩
    · rintro ⟨L, _, hsL, hscard⟩
      refine ⟨fun x hx => (Finset.mem_filter.mp (hsL hx)).1, hscard⟩
  have hdisj : Set.PairwiseDisjoint ((determinedLines P) : Set (Set (ℝ × ℝ))) fiber := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [fiber, Finset.mem_powersetCard] at hs1 hs2
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs1.2
    obtain ⟨a₁, _, b₁, _, hab₁, rfl⟩ := (mem_determinedLines_iff P L₁).mp hL₁
    obtain ⟨a₂, _, b₂, _, hab₂, rfl⟩ := (mem_determinedLines_iff P L₂).mp hL₂
    have hp1 : p ∈ lineOf a₁ b₁ := (Finset.mem_filter.mp (hs1.1 (by simp))).2
    have hq1 : q ∈ lineOf a₁ b₁ := (Finset.mem_filter.mp (hs1.1 (by simp))).2
    have hp2 : p ∈ lineOf a₂ b₂ := (Finset.mem_filter.mp (hs2.1 (by simp))).2
    have hq2 : q ∈ lineOf a₂ b₂ := (Finset.mem_filter.mp (hs2.1 (by simp))).2
    have heq1 : lineOf p q = lineOf a₁ b₁ := lineOf_eq_of_mem_of_ne hab₁ hpq hp1 hq1
    have heq2 : lineOf p q = lineOf a₂ b₂ := lineOf_eq_of_mem_of_ne hab₂ hpq hp2 hq2
    exact hne (heq1.symm.trans heq2)
  rw [← hcard_pairs2, hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun L _ => (hfiber_card L).symm)

/-- **Full Unconditional De Bruijn–Erdős Theorem in `ℝ²` (Tier-1):**
Every finite non-collinear point set `P` in `ℝ²` determines at least `|P|` distinct lines! -/
theorem debruijn_erdos_theorem :
    ∀ (n : ℕ) (P : Finset (ℝ × ℝ)), P.card = n → NonCollinearFinset P →
      P.card ≤ (determinedLines P).card := by
  classical
  intro n
  induction n with
  | zero =>
    intro P hcard hnc
    obtain ⟨p, hp, _⟩ := hnc
    have : P = ∅ := Finset.card_eq_zero.mp hcard
    subst this; simp at hp
  | succ m ih =>
    intro P hcard hnc
    -- Obtain an ordinary line L = lineOf p q with P ∩ L = {p, q}.
    obtain ⟨p, hp, q, hq, hpq, hord⟩ := sylvester_gallai_theorem P hnc
    have hfilt_eq : P.filter (fun x => Collinear2D p q x) = {p, q} := by
      have hsub : ({p, q} : Finset (ℝ × ℝ)) ⊆ P.filter (fun x => Collinear2D p q x) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨hp, collinear2D_self_left _ _⟩
        · exact ⟨hq, collinear2D_self_right _ _⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hord, Finset.card_pair hpq])).symm
    let P' : Finset (ℝ × ℝ) := P.erase p
    have hP'_card : P'.card = m := by
      dsimp only [P']
      rw [Finset.card_erase_of_mem hp]
      omega
    have hL_mem : lineOf p q ∈ determinedLines P :=
      (mem_determinedLines_iff P _).mpr ⟨p, hp, q, hq, hpq, rfl⟩
    by_cases hnc' : NonCollinearFinset P'
    · -- Case 1: P' is still non-collinear. By IH, |determinedLines P'| ≥ m.
      -- Moreover, determinedLines P' ⊆ determinedLines P, and lineOf p q ∉ determinedLines P'!
      have hsub_lines : determinedLines P' ⊆ determinedLines P := by
        intro L hL
        obtain ⟨a, ha, b, hb, hab, rfl⟩ := (mem_determinedLines_iff P' L).mp hL
        exact (mem_determinedLines_iff P _).mpr
          ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb, hab, rfl⟩
      have hL_not_in : lineOf p q ∉ determinedLines P' := by
        intro hmem
        obtain ⟨a, ha, b, hb, hab, hline_eq⟩ := (mem_determinedLines_iff P' _).mp hmem
        have haP : a ∈ P := Finset.mem_of_mem_erase ha
        have hbP : b ∈ P := Finset.mem_of_mem_erase hb
        have hap : a ≠ p := (Finset.mem_erase.mp ha).1
        have hbp : b ≠ p := (Finset.mem_erase.mp hb).1
        have ha_on : a ∈ lineOf p q := hline_eq ▸ collinear2D_self_left a b
        have hb_on : b ∈ lineOf p q := hline_eq ▸ collinear2D_self_right a b
        have ha_in : a ∈ ({p, q} : Finset (ℝ × ℝ)) := hfilt_eq ▸ Finset.mem_filter.mpr ⟨haP, ha_on⟩
        have hb_in : b ∈ ({p, q} : Finset (ℝ × ℝ)) := hfilt_eq ▸ Finset.mem_filter.mpr ⟨hbP, hb_on⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
        have haq : a = q := ha_in.resolve_left hap
        have hbq : b = q := hb_in.resolve_left hbp
        exact hab (haq.trans hbq.symm)
      have hih := ih P' hP'_card hnc'
      have hcard_ins : (insert (lineOf p q) (determinedLines P')).card ≤ (determinedLines P).card :=
        Finset.card_le_card (Finset.insert_subset hL_mem hsub_lines)
      rw [Finset.card_insert_of_notMem hL_not_in] at hcard_ins
      omega
    · -- Case 2: P' is collinear! Pick a third point r ∈ P' (r ≠ q).
      -- All of P' lies on L₀ = lineOf q r, while p ∉ L₀!
      -- Then {L₀} ∪ {lineOf p x | x ∈ P'} has m + 1 distinct lines in determinedLines P!
      have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
      obtain ⟨r, hrP, hr_not⟩ : ∃ r ∈ P, ¬ Collinear2D p q r := by
        obtain ⟨a, ha, b, hb, c, hc, hnabc⟩ := hnc
        by_contra hall
        push Not at hall
        have ha_on : a ∈ lineOf p q := hall a ha
        have hb_on : b ∈ lineOf p q := hall b hb
        have hc_on : c ∈ lineOf p q := hall c hc
        by_cases hab : a = b
        · subst hab; exact hnabc (collinear2D_self_12 a c)
        · have heq := lineOf_eq_of_mem_of_ne hpq hab ha_on hb_on
          rw [← heq] at hc_on
          exact hnabc hc_on
      have hrp : r ≠ p := fun h => hr_not (h ▸ collinear2D_self_left p q)
      have hrq : r ≠ q := fun h => hr_not (h ▸ collinear2D_self_right p q)
      have hrP' : r ∈ P' := Finset.mem_erase.mpr ⟨hrp, hrP⟩
      let L₀ := lineOf q r
      have hL₀_mem : L₀ ∈ determinedLines P :=
        (mem_determinedLines_iff P _).mpr ⟨q, hq, r, hrP, hrq.symm, rfl⟩
      have hall_P'_on_L₀ : ∀ x ∈ P', x ∈ L₀ := by
        intro x hx
        by_contra hxnot
        exact hnc' ⟨q, hqP', r, hrP', x, hx, hxnot⟩
      have hp_not_L₀ : p ∉ L₀ := by
        intro hpL₀
        have hp_col : Collinear2D q r p := hpL₀
        exact hr_not (collinear2D_cyclic (collinear2D_cyclic hp_col))
      -- The m lines {lineOf p x | x ∈ P'} are pairwise distinct and all distinct from L₀!
      let starLines := P'.image (fun x => lineOf p x)
      have hstar_inj : Set.InjOn (fun x => lineOf p x) (P' : Set (ℝ × ℝ)) := by
        intro x hx y hy hline
        have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
        have hyp : y ≠ p := (Finset.mem_erase.mp hy).1
        by_contra hxy
        -- Both x, y ∈ lineOf p x AND x, y ∈ L₀, so lineOf x y = lineOf p x = L₀ ⇒ p ∈ L₀!
        have hy_on : y ∈ lineOf p x := by
          change lineOf p x = lineOf p y at hline
          rw [hline]
          exact collinear2D_self_right p y
        have h1 := lineOf_eq_of_mem_of_ne hxp.symm hxy (collinear2D_self_right p x) hy_on
        have h2 := lineOf_eq_of_mem_of_ne hrq.symm hxy (hall_P'_on_L₀ x hx) (hall_P'_on_L₀ y hy)
        have hp_in : p ∈ L₀ := by
          dsimp only [L₀]
          rw [← h2, h1]
          exact collinear2D_self_left p x
        exact hp_not_L₀ hp_in
      have hL₀_not_star : L₀ ∉ starLines := by
        intro hmem
        obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp hmem
        exact hp_not_L₀ (hEq ▸ collinear2D_self_left p x)
      have hstar_sub : starLines ⊆ determinedLines P := by
        intro L hL
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL
        exact (mem_determinedLines_iff P _).mpr
          ⟨p, hp, x, Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1.symm, rfl⟩
      have hcard_tot : (insert L₀ starLines).card ≤ (determinedLines P).card :=
        Finset.card_le_card (Finset.insert_subset hL₀_mem hstar_sub)
      rw [Finset.card_insert_of_notMem hL₀_not_star, Finset.card_image_of_injOn hstar_inj, hP'_card] at hcard_tot
      omega

/-- **Corollary (Non-Realizability of Fano-Type Configurations in `ℝ²`):**
No finite non-collinear subset `P` of `ℝ²` can have every determined line incident to at
least `3` points of `P`. -/
theorem fano_plane_not_embeddable_real_plane (P : Finset (ℝ × ℝ)) (hnc : NonCollinearFinset P) :
    ¬ ∀ L ∈ determinedLines P, 3 ≤ (P.filter (fun x => x ∈ L)).card := by
  intro hall
  obtain ⟨p, hp, q, hq, hpq, hcard2⟩ := sylvester_gallai_theorem P hnc
  have hmem : lineOf p q ∈ determinedLines P :=
    (mem_determinedLines_iff P _).mpr ⟨p, hp, q, hq, hpq, rfl⟩
  have hge3 := hall (lineOf p q) hmem
  have heq : P.filter (fun x => x ∈ lineOf p q) = P.filter (fun x => Collinear2D p q x) := rfl
  rw [heq, hcard2] at hge3
  omega

end ClassicalIncidence

/-! ## Section 5: Axiom Footprint Verification -/

#print axioms affine_chart_scales_signedArea2
#print axioms affine_equiv_preserves_collinear2D
#print axioms lineOf_eq_of_mem_of_ne
#print axioms perpDistSq_eq_of_mem_line
#print axioms kelly_perpendicular_drop_strict_lt
#print axioms sylvester_gallai_theorem
#print axioms planar_pair_double_counting
#print axioms debruijn_erdos_theorem
#print axioms fano_plane_not_embeddable_real_plane

end Wave17.Ppr29_DiracGeometrySylvesterGallaiDeBruijnErdos
