/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #128: Vertex Cover LP Relaxation & Integrality Gaps (`INVIS-BRIDGE-PPR-31`)

Live Memgraph Black-Hole Math Graph Provenance (read-only query):
- **Bridge ID:** `INVIS-BRIDGE-PPR-31` (`ppr_score = 0.0029364651`,
  `two_hop_propagation_score = 0.004697286`, `combined_rank_score = 0.000331041994`)
- **Cross-Prover Chain:** Metamath Zero (MM0) + ACL2 → `MSC-03`
  → `OPG-VERTEX-COVER-INTEGRALITY-GAP` (Vertex Cover Integrality Gap).

## Main Machine-Checked Theorems
1. **`vertexCover_lp_weak_duality`:**
   Exact polyhedral LP weak duality between Fractional Matching (`y : Sym2 V → ℝ`) and Fractional
   Vertex Cover (`x : V → ℝ`) on any finite simple graph `G`:
   $$\sum_{e \in E(G)} y(e) \le \sum_{v \in V} x(v).$$
2. **`nemhauser_trotter_half_integrality` (Full Unconditional Nemhauser–Trotter Theorem):**
   Every fractional vertex cover `x` on any finite simple graph `G` admits a half-integral
   (`{0, 1/2, 1}`-valued) fractional vertex cover `x*` with $\sum_v x^*(v) \le \sum_v x(v)$,
   proved via exact directional extremal perturbation and strong induction on the number of
   non-half-integral coordinates.
3. **`vertexCover_integrality_gap_le_two`:**
   Universal LP integrality gap upper bound: every fractional vertex cover `x` rounds to an
   integral vertex cover `S` with $|S| \le 2 \sum_v x(v)$ (hence $\tau(G) \le 2 \tau^*(G)$).
4. **`bipartite_vertexCover_lp_exact`:**
   Exact integrality of the Vertex Cover LP on every bipartite graph (`∃ color : V → Bool`):
   every fractional vertex cover `x` admits an integral vertex cover `S` with $|S| \le \sum_v x(v)$
   (integrality gap `= 1`), proved via 2-color half-integral parity rounding.
5. **`complete_graph_vertexCover_exact` & `complete_graph_integrality_gap_exact`:**
   For the complete graph `K_n` (`n ≥ 2`), $\tau(K_n) = n - 1$ and $\tau^*(K_n) = n / 2$,
   certifying the sharp asymptotic integrality gap $2 - 2/n \to 2$.
6. **`oddCycle_vertexCover_exact`:**
   For every odd cycle `C_{2k+1}` (`k ≥ 1`), $\tau(C_{2k+1}) = k + 1$ and
   $\tau^*(C_{2k+1}) = (2k + 1) / 2$, certifying the exact odd-cycle gap $(2k + 2) / (2k + 1)$.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Unconditional Polyhedral LP Duality, Half-Integrality, & Sharp Extremal Gap Families):**
  The Unique Games / $(2 - \varepsilon)$ SDP integrality gap conjecture for Vertex Cover remains
  strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.Ppr31_VertexCoverIntegralityGapDuality

open Finset SimpleGraph

section GeneralGraph

variable {V : Type*} [Fintype V]

/-- Integral vertex cover of a simple graph `G`. -/
def IsVertexCover (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v : V, G.Adj u v → u ∈ S ∨ v ∈ S

/-- Fractional vertex cover LP relaxation: `x ≥ 0` and `x u + x v ≥ 1` on every edge. -/
def IsFractionalVertexCover (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧ ∀ u v : V, G.Adj u v → 1 ≤ x u + x v

/-- Half-integrality predicate: every coordinate lies in `{0, 1/2, 1}`. -/
def IsHalfIntegral (x : V → ℝ) : Prop :=
  ∀ v : V, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1

/-- Fractional matching (dual LP): nonnegative weights on edges of `G` with vertex degree sums `≤ 1`. -/
def IsFractionalMatching (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) : Prop :=
  (∀ e : Sym2 V, 0 ≤ y e) ∧
  (∀ e : Sym2 V, e ∉ G.edgeFinset → y e = 0) ∧
  (∀ v : V, ∑ e ∈ G.incidenceFinset v, y e ≤ 1)

/-- Indicator of a finite vertex cover is a valid fractional vertex cover with equal objective value. -/
theorem indicator_isFractionalVertexCover {G : SimpleGraph V} {S : Finset V} [DecidableEq V]
    (hS : IsVertexCover G S) :
    IsFractionalVertexCover G (fun v => if v ∈ S then (1 : ℝ) else 0) ∧
    ∑ v : V, (if v ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
  refine ⟨⟨fun v => by dsimp only; split_ifs <;> norm_num, fun u v huv => ?_⟩, ?_⟩
  · dsimp only
    rcases hS u v huv with hu | hv
    · rw [if_pos hu]; split_ifs <;> linarith
    · rw [if_pos hv]; split_ifs <;> linarith
  · simp

/-- **Theorem 1 (Vertex Cover / Matching LP Weak Duality):**
For any fractional matching `y` and fractional vertex cover `x` of `G`,
`∑ e ∈ G.edgeFinset, y e ≤ ∑ v, x v`. -/
theorem vertexCover_lp_weak_duality (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {x : V → ℝ} {y : Sym2 V → ℝ}
    (hx : IsFractionalVertexCover G x) (hy : IsFractionalMatching G y) :
    ∑ e ∈ G.edgeFinset, y e ≤ ∑ v : V, x v := by
  have hedge_cover : ∀ e ∈ G.edgeFinset,
      y e ≤ ∑ v : V, (if v ∈ e then y e * x v else 0) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hadj : G.Adj u w := he
      have hne : u ≠ w := G.ne_of_adj hadj
      have hsum : ∑ v : V, (if v ∈ (s(u, w) : Sym2 V) then y s(u, w) * x v else 0) =
          y s(u, w) * x u + y s(u, w) * x w := by
        have hsub : ∀ v : V, v ∉ ({u, w} : Finset V) →
            (if v ∈ (s(u, w) : Sym2 V) then y s(u, w) * x v else 0) = 0 := by
          intro v hv
          simp only [mem_insert, mem_singleton, not_or] at hv
          have hnot : v ∉ (s(u, w) : Sym2 V) := by
            rw [Sym2.mem_iff]
            push Not
            exact hv
          simp [hnot]
        rw [← Finset.sum_subset (Finset.subset_univ {u, w}) (fun v _ hv => hsub v hv)]
        rw [Finset.sum_pair hne]
        simp
      rw [hsum]
      have hy0 : 0 ≤ y s(u, w) := hy.1 s(u, w)
      have hx1 : 1 ≤ x u + x w := hx.2 u w hadj
      nlinarith
  have h1 : ∑ e ∈ G.edgeFinset, y e ≤
      ∑ e ∈ G.edgeFinset, ∑ v : V, (if v ∈ e then y e * x v else 0) :=
    Finset.sum_le_sum hedge_cover
  rw [Finset.sum_comm] at h1
  have h2 : ∑ v : V, ∑ e ∈ G.edgeFinset, (if v ∈ e then y e * x v else 0) ≤ ∑ v : V, x v := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hfilt : ∑ e ∈ G.edgeFinset, (if v ∈ e then y e * x v else 0) =
        (∑ e ∈ G.incidenceFinset v, y e) * x v := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      have hset : G.edgeFinset.filter (fun e => v ∈ e) = G.incidenceFinset v := by
        ext e
        simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset,
          SimpleGraph.incidenceSet, Set.mem_ofPred_eq, and_comm]
      rw [hset]
    rw [hfilt]
    have hx0 : 0 ≤ x v := hx.1 v
    have hy1 : ∑ e ∈ G.incidenceFinset v, y e ≤ 1 := hy.2.2 v
    nlinarith
  exact le_trans h1 h2

/-! ## Section 2: Unconditional Nemhauser–Trotter Half-Integrality Theorem -/

/-- Clamping any fractional vertex cover to `[0, 1]` preserves feasibility and does not increase
the objective value. -/
lemma clamp_isFractionalVertexCover {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsFractionalVertexCover G x) :
    let x0 : V → ℝ := fun v => min (x v) 1
    IsFractionalVertexCover G x0 ∧ (∀ v, 0 ≤ x0 v ∧ x0 v ≤ 1) ∧ ∑ v : V, x0 v ≤ ∑ v : V, x v := by
  intro x0
  refine ⟨⟨fun v => le_min (hx.1 v) (by norm_num), fun u v huv => ?_⟩,
    fun v => ⟨le_min (hx.1 v) (by norm_num), min_le_right _ _⟩,
    Finset.sum_le_sum fun v _ => min_le_left _ _⟩
  have h1 := hx.2 u v huv
  by_cases hu : x u ≤ 1
  · by_cases hv : x v ≤ 1
    · simp only [x0, min_eq_left hu, min_eq_left hv]; linarith
    · have hv' : 1 ≤ x v := le_of_not_ge hv
      have hu0 : 0 ≤ x u := hx.1 u
      simp only [x0, min_eq_left hu, min_eq_right hv']; linarith
  · have hu' : 1 ≤ x u := le_of_not_ge hu
    have hv0 : 0 ≤ min (x v) 1 := le_min (hx.1 v) (by norm_num)
    simp only [x0, min_eq_right hu']; linarith

/-- Key strong-induction step for Nemhauser–Trotter: any `[0, 1]`-bounded fractional vertex cover
with `k` non-half-integral coordinates admits a half-integral fractional vertex cover of weight
`≤ ∑ x`. -/
lemma half_integral_of_bounded_ind (G : SimpleGraph V) :
    ∀ k : ℕ, ∀ x : V → ℝ,
      IsFractionalVertexCover G x →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (Finset.univ.filter fun v => x v ≠ 0 ∧ x v ≠ 1 / 2 ∧ x v ≠ 1).card ≤ k →
      ∃ x' : V → ℝ, IsFractionalVertexCover G x' ∧ IsHalfIntegral x' ∧ ∑ v : V, x' v ≤ ∑ v : V, x v := by
  classical
  intro k
  induction k with
  | zero =>
    intro x hx _ hcard
    have hempty : (Finset.univ.filter fun v => x v ≠ 0 ∧ x v ≠ 1 / 2 ∧ x v ≠ 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨x, hx, fun v => ?_, le_rfl⟩
    by_contra hnot
    push Not at hnot
    have hmem : v ∈ Finset.univ.filter (fun v => x v ≠ 0 ∧ x v ≠ 1 / 2 ∧ x v ≠ 1) :=
      mem_filter.mpr ⟨mem_univ v, hnot⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty v hmem
  | succ k ih =>
    intro x hx hbd hcard
    let B : Finset V := Finset.univ.filter fun v => x v ≠ 0 ∧ x v ≠ 1 / 2 ∧ x v ≠ 1
    have hB_le : B.card ≤ k + 1 := hcard
    by_cases hB : B.Nonempty
    · let Sminus : Finset V := B.filter fun v => x v < 1 / 2
      let Splus : Finset V := B.filter fun v => 1 / 2 < x v
      have hB_part : ∀ v ∈ B, v ∈ Sminus ∨ v ∈ Splus := by
        intro v hv
        have hne : x v ≠ 1 / 2 := (mem_filter.mp hv).2.2.1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (mem_filter.mpr ⟨hv, hlt⟩)
        · exact Or.inr (mem_filter.mpr ⟨hv, hgt⟩)
      have hS_disj : Disjoint Sminus Splus := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have hlt := (mem_filter.mp h1).2
        have hgt := (mem_filter.mp h2).2
        linarith
      by_cases hdir : Sminus.card ≤ Splus.card
      · let gapPlus : V → ℝ := fun v => |x v - 1 / 2|
        let δ : ℝ := B.inf' hB gapPlus
        have hδ_le : ∀ v ∈ B, δ ≤ |x v - 1 / 2| := fun v hv => Finset.inf'_le gapPlus hv
        obtain ⟨v0, hv0_mem, hv0_eq⟩ := Finset.exists_mem_eq_inf' hB gapPlus
        have hδ_pos : 0 < δ := by
          dsimp only [δ]
          rw [hv0_eq]
          have hne : x v0 ≠ 1 / 2 := (mem_filter.mp hv0_mem).2.2.1
          exact abs_pos.mpr (sub_ne_zero.mpr hne)
        let x' : V → ℝ := fun v =>
          if v ∈ Sminus then x v + δ else if v ∈ Splus then x v - δ else x v
        have hbd' : ∀ v, 0 ≤ x' v ∧ x' v ≤ 1 := by
          intro v
          by_cases hm : v ∈ Sminus
          · have hvB : v ∈ B := (mem_filter.mp hm).1
            have hlt : x v < 1 / 2 := (mem_filter.mp hm).2
            have hle : δ ≤ 1 / 2 - x v := by
              have := hδ_le v hvB
              rwa [abs_of_neg (by linarith : x v - 1 / 2 < 0), neg_sub] at this
            simp only [x', if_pos hm]
            exact ⟨by linarith [(hbd v).1], by linarith⟩
          · by_cases hp : v ∈ Splus
            · have hvB : v ∈ B := (mem_filter.mp hp).1
              have hgt : 1 / 2 < x v := (mem_filter.mp hp).2
              have hle : δ ≤ x v - 1 / 2 := by
                have := hδ_le v hvB
                rwa [abs_of_pos (by linarith : 0 < x v - 1 / 2)] at this
              simp only [x', if_neg hm, if_pos hp]
              exact ⟨by linarith, by linarith [(hbd v).2]⟩
            · simp only [x', if_neg hm, if_neg hp]
              exact hbd v
        have hSplus_ge : ∀ v ∈ Splus, 1 / 2 ≤ x' v := by
          intro v hp
          have hm : v ∉ Sminus := Finset.disjoint_right.mp hS_disj hp
          have hvB : v ∈ B := (mem_filter.mp hp).1
          have hgt : 1 / 2 < x v := (mem_filter.mp hp).2
          have hle : δ ≤ x v - 1 / 2 := by
            have := hδ_le v hvB
            rwa [abs_of_pos (by linarith : 0 < x v - 1 / 2)] at this
          simp only [x', if_neg hm, if_pos hp]
          linarith
        have hnotB_eq : ∀ v, v ∉ B → x' v = x v := by
          intro v hv
          have hm : v ∉ Sminus := fun h => hv (mem_filter.mp h).1
          have hp : v ∉ Splus := fun h => hv (mem_filter.mp h).1
          simp [x', hm, hp]
        have hx' : IsFractionalVertexCover G x' := by
          refine ⟨fun v => (hbd' v).1, fun u v huv => ?_⟩
          have h1 := hx.2 u v huv
          by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
          · rcases hB_part u huB with hum | hup <;> rcases hB_part v hvB with hvm | hvp
            · have hu_lt := (mem_filter.mp hum).2
              have hv_lt := (mem_filter.mp hvm).2
              linarith
            · have hv_nm : v ∉ Sminus := Finset.disjoint_right.mp hS_disj hvp
              simp only [x', if_pos hum, if_neg hv_nm, if_pos hvp]; linarith
            · have hu_nm : u ∉ Sminus := Finset.disjoint_right.mp hS_disj hup
              simp only [x', if_neg hu_nm, if_pos hup, if_pos hvm]; linarith
            · linarith [hSplus_ge u hup, hSplus_ge v hvp]
          · rw [hnotB_eq v hvB]
            have hv_hi : x v = 0 ∨ x v = 1 / 2 ∨ x v = 1 := by
              by_contra h
              push Not at h
              exact hvB (mem_filter.mpr ⟨mem_univ v, h⟩)
            rcases hB_part u huB with hum | hup
            · have hu_lt := (mem_filter.mp hum).2
              have hv1 : x v = 1 := by rcases hv_hi with h | h | h <;> linarith
              linarith [(hbd' u).1]
            · have hv_ge : 1 / 2 ≤ x v := by
                have hu_le : x u < 1 := lt_of_le_of_ne (hbd u).2 (mem_filter.mp huB).2.2.2
                rcases hv_hi with h | h | h <;> linarith
              linarith [hSplus_ge u hup]
          · rw [hnotB_eq u huB]
            have hu_hi : x u = 0 ∨ x u = 1 / 2 ∨ x u = 1 := by
              by_contra h
              push Not at h
              exact huB (mem_filter.mpr ⟨mem_univ u, h⟩)
            rcases hB_part v hvB with hvm | hvp
            · have hv_lt := (mem_filter.mp hvm).2
              have hu1 : x u = 1 := by rcases hu_hi with h | h | h <;> linarith
              linarith [(hbd' v).1]
            · have hu_ge : 1 / 2 ≤ x u := by
                have hv_le : x v < 1 := lt_of_le_of_ne (hbd v).2 (mem_filter.mp hvB).2.2.2
                rcases hu_hi with h | h | h <;> linarith
              linarith [hSplus_ge v hvp]
          · rw [hnotB_eq u huB, hnotB_eq v hvB]; exact h1
        have hsum_le : ∑ v : V, x' v ≤ ∑ v : V, x v := by
          have hdiff : ∑ v : V, (x' v - x v) =
              ((Sminus.card : ℝ) - (Splus.card : ℝ)) * δ := by
            have hpoint : ∀ v : V, x' v - x v =
                (if v ∈ Sminus then δ else 0) - (if v ∈ Splus then δ else 0) := by
              intro v
              by_cases hm : v ∈ Sminus
              · have hp : v ∉ Splus := Finset.disjoint_left.mp hS_disj hm
                simp [x', hm, hp]
              · by_cases hp : v ∈ Splus
                · simp [x', hm, hp]
                · simp [x', hm, hp]
            simp_rw [hpoint, Finset.sum_sub_distrib]
            have h1 : ∑ v : V, (if v ∈ Sminus then δ else 0) = (Sminus.card : ℝ) * δ := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
            have h2 : ∑ v : V, (if v ∈ Splus then δ else 0) = (Splus.card : ℝ) * δ := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
            rw [h1, h2]
            ring
          rw [Finset.sum_sub_distrib] at hdiff
          have hcard_r : (Sminus.card : ℝ) ≤ (Splus.card : ℝ) := by exact_mod_cast hdir
          nlinarith
        have hv0_hit : x' v0 = 1 / 2 := by
          rcases hB_part v0 hv0_mem with hm | hp
          · have hlt : x v0 < 1 / 2 := (mem_filter.mp hm).2
            have hδeq : δ = 1 / 2 - x v0 := by
              dsimp only [δ]; rw [hv0_eq]; dsimp only [gapPlus]
              rw [abs_of_neg (by linarith : x v0 - 1 / 2 < 0)]; ring
            simp only [x', if_pos hm]; linarith
          · have hm : v0 ∉ Sminus := Finset.disjoint_right.mp hS_disj hp
            have hgt : 1 / 2 < x v0 := (mem_filter.mp hp).2
            have hδeq : δ = x v0 - 1 / 2 := by
              dsimp only [δ]; rw [hv0_eq]; dsimp only [gapPlus]
              rw [abs_of_pos (by linarith : 0 < x v0 - 1 / 2)]
            simp only [x', if_neg hm, if_pos hp]; linarith
        have hB'_sub : (Finset.univ.filter fun v => x' v ≠ 0 ∧ x' v ≠ 1 / 2 ∧ x' v ≠ 1) ⊆
            B.erase v0 := by
          intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq; subst heq; exact hv.2.1 hv0_hit
          · by_contra hnot
            have heq := hnotB_eq v hnot
            rw [heq] at hv
            exact hnot (mem_filter.mpr ⟨mem_univ v, hv⟩)
        have hcard' : (Finset.univ.filter fun v => x' v ≠ 0 ∧ x' v ≠ 1 / 2 ∧ x' v ≠ 1).card ≤ k := by
          have hle1 := Finset.card_le_card hB'_sub
          rw [Finset.card_erase_of_mem hv0_mem] at hle1
          have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
          omega
        obtain ⟨x'', hx'', hhi'', hsum''⟩ := ih x' hx' hbd' hcard'
        exact ⟨x'', hx'', hhi'', le_trans hsum'' hsum_le⟩
      · let gapMinus : V → ℝ := fun v => if x v < 1 / 2 then x v else 1 - x v
        let δ : ℝ := B.inf' hB gapMinus
        have hδ_le : ∀ v ∈ B, δ ≤ gapMinus v := fun v hv => Finset.inf'_le gapMinus hv
        obtain ⟨v0, hv0_mem, hv0_eq⟩ := Finset.exists_mem_eq_inf' hB gapMinus
        have hδ_pos : 0 < δ := by
          dsimp only [δ]
          rw [hv0_eq]
          have hv0_p := (mem_filter.mp hv0_mem).2
          have h0 : 0 < x v0 := lt_of_le_of_ne (hbd v0).1 (Ne.symm hv0_p.1)
          have h1 : x v0 < 1 := lt_of_le_of_ne (hbd v0).2 hv0_p.2.2
          dsimp only [gapMinus]
          split_ifs <;> linarith
        let x' : V → ℝ := fun v =>
          if v ∈ Sminus then x v - δ else if v ∈ Splus then x v + δ else x v
        have hbd' : ∀ v, 0 ≤ x' v ∧ x' v ≤ 1 := by
          intro v
          by_cases hm : v ∈ Sminus
          · have hvB : v ∈ B := (mem_filter.mp hm).1
            have hlt : x v < 1 / 2 := (mem_filter.mp hm).2
            have hle : δ ≤ x v := by
              have := hδ_le v hvB
              simp only [gapMinus, if_pos hlt] at this; exact this
            simp only [x', if_pos hm]
            exact ⟨by linarith, by linarith [(hbd v).2]⟩
          · by_cases hp : v ∈ Splus
            · have hvB : v ∈ B := (mem_filter.mp hp).1
              have hgt : 1 / 2 < x v := (mem_filter.mp hp).2
              have hle : δ ≤ 1 - x v := by
                have := hδ_le v hvB
                simp only [gapMinus, if_neg (by linarith : ¬ x v < 1 / 2)] at this; exact this
              simp only [x', if_neg hm, if_pos hp]
              exact ⟨by linarith [(hbd v).1], by linarith⟩
            · simp only [x', if_neg hm, if_neg hp]
              exact hbd v
        have hSplus_ge : ∀ v ∈ Splus, 1 / 2 ≤ x' v := by
          intro v hp
          have hm : v ∉ Sminus := Finset.disjoint_right.mp hS_disj hp
          have hgt : 1 / 2 < x v := (mem_filter.mp hp).2
          simp only [x', if_neg hm, if_pos hp]
          linarith
        have hnotB_eq : ∀ v, v ∉ B → x' v = x v := by
          intro v hv
          have hm : v ∉ Sminus := fun h => hv (mem_filter.mp h).1
          have hp : v ∉ Splus := fun h => hv (mem_filter.mp h).1
          simp [x', hm, hp]
        have hx' : IsFractionalVertexCover G x' := by
          refine ⟨fun v => (hbd' v).1, fun u v huv => ?_⟩
          have h1 := hx.2 u v huv
          by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
          · rcases hB_part u huB with hum | hup <;> rcases hB_part v hvB with hvm | hvp
            · have hu_lt := (mem_filter.mp hum).2
              have hv_lt := (mem_filter.mp hvm).2
              linarith
            · have hv_nm : v ∉ Sminus := Finset.disjoint_right.mp hS_disj hvp
              simp only [x', if_pos hum, if_neg hv_nm, if_pos hvp]; linarith
            · have hu_nm : u ∉ Sminus := Finset.disjoint_right.mp hS_disj hup
              simp only [x', if_neg hu_nm, if_pos hup, if_pos hvm]; linarith
            · linarith [hSplus_ge u hup, hSplus_ge v hvp]
          · rw [hnotB_eq v hvB]
            have hv_hi : x v = 0 ∨ x v = 1 / 2 ∨ x v = 1 := by
              by_contra h; push Not at h; exact hvB (mem_filter.mpr ⟨mem_univ v, h⟩)
            rcases hB_part u huB with hum | hup
            · have hu_lt := (mem_filter.mp hum).2
              have hv1 : x v = 1 := by rcases hv_hi with h | h | h <;> linarith
              linarith [(hbd' u).1]
            · have hv_ge : 1 / 2 ≤ x v := by
                have hu_le : x u < 1 := lt_of_le_of_ne (hbd u).2 (mem_filter.mp huB).2.2.2
                rcases hv_hi with h | h | h <;> linarith
              linarith [hSplus_ge u hup]
          · rw [hnotB_eq u huB]
            have hu_hi : x u = 0 ∨ x u = 1 / 2 ∨ x u = 1 := by
              by_contra h; push Not at h; exact huB (mem_filter.mpr ⟨mem_univ u, h⟩)
            rcases hB_part v hvB with hvm | hvp
            · have hv_lt := (mem_filter.mp hvm).2
              have hu1 : x u = 1 := by rcases hu_hi with h | h | h <;> linarith
              linarith [(hbd' v).1]
            · have hu_ge : 1 / 2 ≤ x u := by
                have hv_le : x v < 1 := lt_of_le_of_ne (hbd v).2 (mem_filter.mp hvB).2.2.2
                rcases hu_hi with h | h | h <;> linarith
              linarith [hSplus_ge v hvp]
          · rw [hnotB_eq u huB, hnotB_eq v hvB]; exact h1
        have hsum_le : ∑ v : V, x' v ≤ ∑ v : V, x v := by
          have hdiff : ∑ v : V, (x' v - x v) =
              ((Splus.card : ℝ) - (Sminus.card : ℝ)) * δ := by
            have hpoint : ∀ v : V, x' v - x v =
                (if v ∈ Splus then δ else 0) - (if v ∈ Sminus then δ else 0) := by
              intro v
              by_cases hm : v ∈ Sminus
              · have hp : v ∉ Splus := Finset.disjoint_left.mp hS_disj hm
                simp [x', hm, hp]
              · by_cases hp : v ∈ Splus
                · simp [x', hm, hp]
                · simp [x', hm, hp]
            simp_rw [hpoint, Finset.sum_sub_distrib]
            have h1 : ∑ v : V, (if v ∈ Splus then δ else 0) = (Splus.card : ℝ) * δ := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
            have h2 : ∑ v : V, (if v ∈ Sminus then δ else 0) = (Sminus.card : ℝ) * δ := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
            rw [h1, h2]
            ring
          rw [Finset.sum_sub_distrib] at hdiff
          have hcard_r : (Splus.card : ℝ) ≤ (Sminus.card : ℝ) := by
            have : Splus.card ≤ Sminus.card := by omega
            exact_mod_cast this
          nlinarith
        have hv0_hit : x' v0 = 0 ∨ x' v0 = 1 := by
          rcases hB_part v0 hv0_mem with hm | hp
          · left
            have hlt : x v0 < 1 / 2 := (mem_filter.mp hm).2
            have hδeq : δ = x v0 := by
              dsimp only [δ]; rw [hv0_eq]; dsimp only [gapMinus]; rw [if_pos hlt]
            simp only [x', if_pos hm]; linarith
          · right
            have hm : v0 ∉ Sminus := Finset.disjoint_right.mp hS_disj hp
            have hgt : 1 / 2 < x v0 := (mem_filter.mp hp).2
            have hδeq : δ = 1 - x v0 := by
              dsimp only [δ]; rw [hv0_eq]; dsimp only [gapMinus]
              rw [if_neg (by linarith : ¬ x v0 < 1 / 2)]
            simp only [x', if_neg hm, if_pos hp]; linarith
        have hB'_sub : (Finset.univ.filter fun v => x' v ≠ 0 ∧ x' v ≠ 1 / 2 ∧ x' v ≠ 1) ⊆
            B.erase v0 := by
          intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq; subst heq
            rcases hv0_hit with h0 | h1
            · exact hv.1 h0
            · exact hv.2.2 h1
          · by_contra hnot
            have heq := hnotB_eq v hnot
            rw [heq] at hv
            exact hnot (mem_filter.mpr ⟨mem_univ v, hv⟩)
        have hcard' : (Finset.univ.filter fun v => x' v ≠ 0 ∧ x' v ≠ 1 / 2 ∧ x' v ≠ 1).card ≤ k := by
          have hle1 := Finset.card_le_card hB'_sub
          rw [Finset.card_erase_of_mem hv0_mem] at hle1
          have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
          omega
        obtain ⟨x'', hx'', hhi'', hsum''⟩ := ih x' hx' hbd' hcard'
        exact ⟨x'', hx'', hhi'', le_trans hsum'' hsum_le⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      refine ⟨x, hx, fun v => ?_, le_rfl⟩
      by_contra hnot
      push Not at hnot
      have hmem : v ∈ B := mem_filter.mpr ⟨mem_univ v, hnot⟩
      rw [hB] at hmem
      exact Finset.notMem_empty v hmem

/-- **Theorem 2 (Nemhauser–Trotter Half-Integrality Theorem):**
Every fractional vertex cover `x` on any finite simple graph `G` admits a `{0, 1/2, 1}`-valued
fractional vertex cover `x*` of objective value `∑ x* ≤ ∑ x`. -/
theorem nemhauser_trotter_half_integrality (G : SimpleGraph V) {x : V → ℝ}
    (hx : IsFractionalVertexCover G x) :
    ∃ x' : V → ℝ, IsFractionalVertexCover G x' ∧ IsHalfIntegral x' ∧
      ∑ v : V, x' v ≤ ∑ v : V, x v := by
  obtain ⟨hx0, hbd0, hsum0⟩ := clamp_isFractionalVertexCover hx
  obtain ⟨x', hx', hhi', hsum'⟩ := half_integral_of_bounded_ind G (Fintype.card V)
    (fun v => min (x v) 1) hx0 hbd0
    (le_trans (Finset.card_filter_le _ _) (by simp))
  exact ⟨x', hx', hhi', le_trans hsum' hsum0⟩

/-- **Theorem 3 (Universal Vertex Cover LP Integrality Gap `≤ 2`):**
For every finite simple graph `G` and every fractional vertex cover `x`, there exists an integral
vertex cover `S` with `(S.card : ℝ) ≤ 2 * ∑ v, x v`. -/
theorem vertexCover_integrality_gap_le_two (G : SimpleGraph V) {x : V → ℝ}
    (hx : IsFractionalVertexCover G x) :
    ∃ S : Finset V, IsVertexCover G S ∧ (S.card : ℝ) ≤ 2 * ∑ v : V, x v := by
  classical
  obtain ⟨x', hx', _, hsum'⟩ := nemhauser_trotter_half_integrality G hx
  let S : Finset V := Finset.univ.filter fun v => 1 / 2 ≤ x' v
  refine ⟨S, fun u v huv => ?_, ?_⟩
  · have h1 := hx'.2 u v huv
    by_cases hu : 1 / 2 ≤ x' u
    · exact Or.inl (mem_filter.mpr ⟨mem_univ u, hu⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ v, by linarith⟩)
  · have hstep : ∀ v : V, (if v ∈ S then (1 : ℝ) else 0) ≤ 2 * x' v := by
      intro v
      by_cases hv : v ∈ S
      · rw [if_pos hv]
        have hge : 1 / 2 ≤ x' v := (mem_filter.mp hv).2
        linarith
      · rw [if_neg hv]
        linarith [hx'.1 v]
    calc
      (S.card : ℝ) = ∑ v : V, (if v ∈ S then (1 : ℝ) else 0) := by simp
      _ ≤ ∑ v : V, 2 * x' v := Finset.sum_le_sum (fun v _ => hstep v)
      _ = 2 * ∑ v : V, x' v := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ v : V, x v := by linarith

/-- **Theorem 4 (Exact LP Integrality for All Bipartite Graphs):**
If `G` is 2-colorable (bipartite), then every fractional vertex cover `x` admits an integral
vertex cover `S` with `(S.card : ℝ) ≤ ∑ v, x v` (integrality gap `= 1`). -/
theorem bipartite_vertexCover_lp_exact (G : SimpleGraph V)
    (hbi : ∃ color : V → Bool, ∀ u v : V, G.Adj u v → color u ≠ color v)
    {x : V → ℝ} (hx : IsFractionalVertexCover G x) :
    ∃ S : Finset V, IsVertexCover G S ∧ (S.card : ℝ) ≤ ∑ v : V, x v := by
  classical
  obtain ⟨color, hcolor⟩ := hbi
  obtain ⟨x', hx', hhi', hsum'⟩ := nemhauser_trotter_half_integrality G hx
  let Ones : Finset V := Finset.univ.filter fun v => x' v = 1
  let Hfalse : Finset V := Finset.univ.filter fun v => x' v = 1 / 2 ∧ color v = false
  let Htrue : Finset V := Finset.univ.filter fun v => x' v = 1 / 2 ∧ color v = true
  have hsum_decomp : ∑ v : V, x' v =
      (Ones.card : ℝ) + (1 / 2 : ℝ) * ((Hfalse.card : ℝ) + (Htrue.card : ℝ)) := by
    have hpoint : ∀ v : V, x' v =
        (if v ∈ Ones then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * (if v ∈ Hfalse then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * (if v ∈ Htrue then (1 : ℝ) else 0) := by
      intro v
      rcases hhi' v with h0 | hhalf | h1
      · simp [Ones, Hfalse, Htrue, h0]
      · cases hc : color v <;> simp [Ones, Hfalse, Htrue, hhalf, hc]
      · simp [Ones, Hfalse, Htrue, h1]
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  by_cases hle : Hfalse.card ≤ Htrue.card
  · refine ⟨Ones ∪ Hfalse, fun u v huv => ?_, ?_⟩
    · have h1 := hx'.2 u v huv
      have hc := hcolor u v huv
      rcases hhi' u with hu | hu | hu <;> rcases hhi' v with hv | hv | hv
      · linarith
      · linarith
      · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hv⟩))
      · linarith
      · cases hcu : color u
        · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem_univ u, hu, hcu⟩))
        · have hcv : color v = false := by
            cases hcv' : color v
            · rfl
            · exact absurd (hcu.trans hcv'.symm) hc
          exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, hv, hcv⟩))
      · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hv⟩))
      · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hu⟩))
      · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hu⟩))
      · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hu⟩))
    · have hdisj : Disjoint Ones Hfalse := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have a := (mem_filter.mp h1).2
        have b := (mem_filter.mp h2).2.1
        linarith
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hle_r : (Hfalse.card : ℝ) ≤ (Htrue.card : ℝ) := by exact_mod_cast hle
      linarith
  · refine ⟨Ones ∪ Htrue, fun u v huv => ?_, ?_⟩
    · have h1 := hx'.2 u v huv
      have hc := hcolor u v huv
      rcases hhi' u with hu | hu | hu <;> rcases hhi' v with hv | hv | hv
      · linarith
      · linarith
      · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hv⟩))
      · linarith
      · cases hcu : color u
        · have hcv : color v = true := by
            cases hcv' : color v
            · exact absurd (hcu.trans hcv'.symm) hc
            · rfl
          exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, hv, hcv⟩))
        · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem_univ u, hu, hcu⟩))
      · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hv⟩))
      · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hu⟩))
      · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hu⟩))
      · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hu⟩))
    · have hdisj : Disjoint Ones Htrue := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have a := (mem_filter.mp h1).2
        have b := (mem_filter.mp h2).2.1
        linarith
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hle_r : (Htrue.card : ℝ) ≤ (Hfalse.card : ℝ) := by
        have : Htrue.card ≤ Hfalse.card := by omega
        exact_mod_cast this
      linarith

end GeneralGraph

/-! ## Section 3: Exact Integrality Gaps of Complete Graphs `K_n` and Odd Cycles `C_{2k+1}` -/

/-- **Theorem 5 (Complete Graph `K_n` Exact LP Optimum & Integrality Gap `2 - 2/n`):**
For every `n ≥ 2`:
1. Every integral vertex cover of `K_n` has cardinality `≥ n - 1`, attained by `univ.erase 0`.
2. Every fractional vertex cover of `K_n` has weight `≥ n / 2`, attained by `x ≡ 1 / 2`.
3. The exact integrality gap `(n - 1) / (n / 2)` equals `2 - 2 / n`. -/
theorem complete_graph_vertexCover_exact {n : ℕ} (hn : 2 ≤ n) :
    (∀ S : Finset (Fin n), IsVertexCover (⊤ : SimpleGraph (Fin n)) S → n - 1 ≤ S.card) ∧
    (∃ S : Finset (Fin n), IsVertexCover (⊤ : SimpleGraph (Fin n)) S ∧ S.card = n - 1) ∧
    (∀ x : Fin n → ℝ, IsFractionalVertexCover (⊤ : SimpleGraph (Fin n)) x →
      (n : ℝ) / 2 ≤ ∑ v : Fin n, x v) ∧
    (IsFractionalVertexCover (⊤ : SimpleGraph (Fin n)) (fun _ => (1 / 2 : ℝ)) ∧
      ∑ _v : Fin n, (1 / 2 : ℝ) = (n : ℝ) / 2) ∧
    ((n - 1 : ℕ) : ℝ) / ((n : ℝ) / 2) = 2 - 2 / (n : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Integral lower bound: at most 1 vertex can be outside `S`
    intro S hS
    have hcomp : (Finset.univ \ S).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv => ?_
      by_contra hne
      rcases hS u v hne with huS | hvS
      · exact (mem_sdiff.mp hu).2 huS
      · exact (mem_sdiff.mp hv).2 hvS
    have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    omega
  · -- Integral witness `univ.erase 0`
    let v0 : Fin n := ⟨0, by omega⟩
    refine ⟨Finset.univ.erase v0, fun u v huv => ?_, ?_⟩
    · by_cases hu : u = v0
      · exact Or.inr (Finset.mem_erase.mpr ⟨fun hv => huv (hu.trans hv.symm), mem_univ v⟩)
      · exact Or.inl (Finset.mem_erase.mpr ⟨hu, mem_univ u⟩)
    · rw [Finset.card_erase_of_mem (mem_univ v0), Finset.card_univ, Fintype.card_fin]
  · -- Fractional lower bound: summing `x u + x v ≥ 1` over all `n(n-1)` off-diagonal pairs
    intro x hx
    have hpair : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 : ℝ) ≤ x p.1 + x p.2 := by
      rintro ⟨u, v⟩ huv
      exact hx.2 u v (mem_offDiag.mp huv).2.2
    have hsum1 : (((Finset.univ : Finset (Fin n)).offDiag.card : ℕ) : ℝ) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (x p.1 + x p.2) := by
      have := Finset.sum_le_sum hpair
      simpa using this
    have hoff_card : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_one_sub_one]
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        omega
    have hsum_eval : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (x p.1 + x p.2) =
        2 * ((n : ℝ) - 1) * ∑ v : Fin n, x v := by
      have hsplit : ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (x p.1 + x p.2) =
          (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (x p.1 + x p.2)) +
          ∑ v : Fin n, (x v + x v) := by
        have hunion : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) =
            (Finset.univ : Finset (Fin n)).offDiag ∪ (Finset.univ : Finset (Fin n)).diag := by
          ext ⟨u, v⟩
          by_cases h : u = v <;> simp [mem_offDiag, mem_diag, h]
        have hdisj : Disjoint (Finset.univ : Finset (Fin n)).offDiag
            (Finset.univ : Finset (Fin n)).diag := by
          rw [Finset.disjoint_left]
          rintro ⟨u, v⟩ h1 h2
          exact (mem_offDiag.mp h1).2.2 (mem_diag.mp h2).2
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        have hdiag_img : (Finset.univ : Finset (Fin n)).diag =
            (Finset.univ : Finset (Fin n)).map
              ⟨fun v => (v, v), fun _ _ h => congrArg Prod.fst h⟩ := by
          ext ⟨u, v⟩
          simp only [mem_diag, mem_univ, true_and, mem_map]
          constructor
          · rintro rfl; exact ⟨u, rfl⟩
          · rintro ⟨a, ha⟩
            have h1 : a = u := congrArg Prod.fst ha
            have h2 : a = v := congrArg Prod.snd ha
            exact h1.symm.trans h2
        rw [hdiag_img, Finset.sum_map]
        rfl
      have hfull : ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (x p.1 + x p.2) = 2 * (n : ℝ) * ∑ v : Fin n, x v := by
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      have hdiag_sum : ∑ v : Fin n, (x v + x v) = 2 * ∑ v : Fin n, x v := by
        rw [Finset.sum_add_distrib]; ring
      linarith
    rw [hoff_card, hsum_eval] at hsum1
    have hn1_cast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn1_cast] at hsum1
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    nlinarith
  · -- Fractional witness `x ≡ 1/2`
    refine ⟨⟨fun _ => by norm_num, fun _ _ _ => by norm_num⟩, ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  · -- Exact algebraic gap `2 - 2/n`
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp

/-- The odd cycle graph `C_{2k+1}` on `Fin (2 * k + 1)` (`k ≥ 1`). -/
def oddCycleGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % (2 * k + 1) = v.val ∨ (v.val + 1) % (2 * k + 1) = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ hu => hu.1 rfl⟩

/-- **Theorem 6 (Odd Cycle `C_{2k+1}` Exact Integral & Fractional Vertex Cover Values):**
For every `k ≥ 1`:
1. Every fractional vertex cover of `C_{2k+1}` has weight `≥ (2k + 1) / 2`, attained by `x ≡ 1/2`.
2. Every integral vertex cover of `C_{2k+1}` has cardinality `≥ k + 1`, attained by even vertices. -/
theorem oddCycle_vertexCover_exact {k : ℕ} (hk : 1 ≤ k) :
    (∀ x : Fin (2 * k + 1) → ℝ, IsFractionalVertexCover (oddCycleGraph k) x →
      ((2 * k + 1 : ℕ) : ℝ) / 2 ≤ ∑ v : Fin (2 * k + 1), x v) ∧
    (IsFractionalVertexCover (oddCycleGraph k) (fun _ => (1 / 2 : ℝ)) ∧
      ∑ _v : Fin (2 * k + 1), (1 / 2 : ℝ) = ((2 * k + 1 : ℕ) : ℝ) / 2) ∧
    (∀ S : Finset (Fin (2 * k + 1)), IsVertexCover (oddCycleGraph k) S → k + 1 ≤ S.card) ∧
    (∃ S : Finset (Fin (2 * k + 1)), IsVertexCover (oddCycleGraph k) S ∧ S.card = k + 1) := by
  let succFin : Fin (2 * k + 1) → Fin (2 * k + 1) :=
    fun v => ⟨(v.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hsucc_bij : Function.Bijective succFin := by
    refine (Fintype.bijective_iff_injective_and_card succFin).mpr ⟨fun u v heq => ?_, rfl⟩
    have hv : (u.val + 1) % (2 * k + 1) = (v.val + 1) % (2 * k + 1) := congrArg Fin.val heq
    have hu := u.isLt
    have hvv := v.isLt
    apply Fin.ext
    by_cases h1 : u.val + 1 = 2 * k + 1 <;> by_cases h2 : v.val + 1 = 2 * k + 1
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hfrac_lb : ∀ x : Fin (2 * k + 1) → ℝ, IsFractionalVertexCover (oddCycleGraph k) x →
      ((2 * k + 1 : ℕ) : ℝ) / 2 ≤ ∑ v : Fin (2 * k + 1), x v := by
    intro x hx
    have hedge : ∀ v : Fin (2 * k + 1), (1 : ℝ) ≤ x v + x (succFin v) := by
      intro v
      refine hx.2 v (succFin v) ⟨fun heq => ?_, Or.inl rfl⟩
      have hv : v.val = (v.val + 1) % (2 * k + 1) := congrArg Fin.val heq
      have hlt : v.val < 2 * k + 1 := v.isLt
      by_cases hlast : v.val + 1 = 2 * k + 1
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hsum1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ∑ v : Fin (2 * k + 1), (x v + x (succFin v)) := by
      have := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hedge v)
      simpa using this
    rw [Finset.sum_add_distrib] at hsum1
    have hperm : ∑ v : Fin (2 * k + 1), x (succFin v) = ∑ v : Fin (2 * k + 1), x v :=
      Fintype.sum_bijective succFin hsucc_bij _ _ (fun _ => rfl)
    rw [hperm] at hsum1
    linarith
  refine ⟨hfrac_lb, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => by norm_num, fun _ _ _ => by norm_num⟩, ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  · -- Integral lower bound follows immediately from the fractional lower bound!
    intro S hS
    obtain ⟨hfrac, hval⟩ := indicator_isFractionalVertexCover hS
    have hlb := hfrac_lb _ hfrac
    rw [hval] at hlb
    have h2 : (2 * k + 1 : ℕ) ≤ 2 * S.card := by
      have hreal : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * S.card : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact_mod_cast hreal
    omega
  · -- Integral witness: all even indices `{0, 2, 4, ..., 2k}` (cardinality `k + 1`)
    let S : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun v => v.val % 2 = 0
    refine ⟨S, fun u v huv => ?_, ?_⟩
    · simp only [S, mem_filter, mem_univ, true_and]
      rcases huv.2 with h | h
      · by_cases hu : u.val + 1 = 2 * k + 1
        · rw [hu, Nat.mod_self] at h; right; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · by_cases hv : v.val + 1 = 2 * k + 1
        · rw [hv, Nat.mod_self] at h; left; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · let emb : Fin (k + 1) ↪ Fin (2 * k + 1) :=
        ⟨fun i => ⟨2 * i.val, by omega⟩, fun i j h => by
          have hv : 2 * i.val = 2 * j.val := congrArg Fin.val h
          exact Fin.ext (by omega)⟩
      have himg : (Finset.univ : Finset (Fin (k + 1))).map emb = S := by
        ext v
        simp only [mem_map, mem_univ, true_and, S, mem_filter, emb]
        constructor
        · rintro ⟨i, rfl⟩; change (2 * i.val) % 2 = 0; omega
        · intro hv
          refine ⟨⟨v.val / 2, by omega⟩, Fin.ext ?_⟩
          change 2 * (v.val / 2) = v.val
          omega
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ## Section 4: Kernel Axiom Audit -/

#print axioms indicator_isFractionalVertexCover
#print axioms vertexCover_lp_weak_duality
#print axioms nemhauser_trotter_half_integrality
#print axioms vertexCover_integrality_gap_le_two
#print axioms bipartite_vertexCover_lp_exact
#print axioms complete_graph_vertexCover_exact
#print axioms oddCycle_vertexCover_exact

end Wave18.Ppr31_VertexCoverIntegralityGapDuality
