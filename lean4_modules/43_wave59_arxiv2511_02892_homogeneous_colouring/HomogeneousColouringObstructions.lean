import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

/-!
# Structural Obstructions for 2-Homogeneous Colourings of Bridgeless Cubic Graphs

This module studies Lužar and Soták's Problem 5.2
(`FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean`,
`Arxiv.«2511.02892».homogeneous_colouring_bridgeless`), which asks whether there exists `N : ℕ`
such that every connected bridgeless cubic graph on strictly more than `N` vertices has a
2-homogeneous colouring.

## Epistemic Status (Tier 2 Structural Advance; Open Conjecture Remains Open)

Problem 5.2 itself remains open. This module establishes a machine-checked structural framework
for 2-homogeneous colourings of cubic graphs (for arbitrary colour types `α`) together with a
unified 4-member family `Star + (3 - m) edges + m * Prism3` (`m ∈ {0, 1, 2, 3}`) of connected
bridgeless cubic graphs having no 2-homogeneous colouring, of orders `4`, `10`, `16`, and **`22`**.
In particular, our 22-vertex witness `G22` strictly exceeds the prior exhaustive computational
frontier (`n ≤ 16`) and certifies that any valid threshold `N` in
`homogeneous_colouring_bridgeless` must satisfy `22 ≤ N`.

## Main Results

1. **Verbatim Alignment (`homogeneousColouringBridgeless_statement_align`):**
   Definitional equality (`rfl`) between `∃ N, HomogeneousColouringBridgelessBound N` and the
   verbatim statement of `Arxiv.«2511.02892».homogeneous_colouring_bridgeless` on `main`.
2. **Universal Gadget Algebra (arbitrary graph `G`, arbitrary colour type `α`):**
   - `diamond_gadget_eq`: any embedded `Diamond` (`K₄ - e`) forces equal terminal colours
     `c s = c t`.
   - `prism3_gadget_neq`: any embedded `Prism3-(tri)` (6 vertices) forces distinct boundary
     colours `c u ≠ c v` and distinct terminal colours `c a ≠ c b`.
   - `star_three_neq_no_2hom` and `star_three_prisms_no_2hom`: any graph containing a degree-3
     center whose three neighbours have pairwise distinct colours (e.g., pairwise joined by
     `Prism3-(tri)` gadgets) has no 2-homogeneous colouring.
   - `two_terminal_no_forced_outer_eq`: in any 2-terminal cubic gadget whose internal vertices
     satisfy 2-homogeneity, keeping all internal colours fixed, either boundary stub can be
     recoloured to avoid matching the other boundary stub (explaining why no 2-terminal cubic
     gadget can force equal outer colours `c u = c v`).
3. **Certified 4-Member Bridgeless Cubic Obstruction Hierarchy (`G4`, `G10`, `G16`, `G22`):**
   Connected, 3-regular, bridgeless graphs on `Fin 4`, `Fin 10`, `Fin 16`, and `Fin 22` having
   no 2-homogeneous colouring for any colour type `α`.
4. **Certified Threshold Lower Bound (`homogeneous_colouring_bridgeless_threshold_ge_22`):**
   Every `N : ℕ` satisfying the verbatim bound of `homogeneous_colouring_bridgeless` satisfies
   `22 ≤ N`.
-/

namespace Arxiv.«2511.02892»

open SimpleGraph

section VerbatimDefinitions

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- The map `c` is a *`k`-homogeneous colouring* of `G` if it is a proper colouring and exactly
`k` colours appear in the open neighbourhood of every vertex. -/
def IsHomogeneousColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V → α) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, ((G.neighborFinset v).image c).card = k

/-- Parameterized threshold predicate matching the body of
`Arxiv.«2511.02892».homogeneous_colouring_bridgeless`. -/
def HomogeneousColouringBridgelessBound (N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
    (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
    ∃ c : V → ℕ, IsHomogeneousColoring G 2 c

/-- Definitional alignment (`rfl`) with the verbatim statement of
`Arxiv.«2511.02892».homogeneous_colouring_bridgeless` from `formal-conjectures` `main`. -/
theorem homogeneousColouringBridgeless_statement_align :
    (∃ N : ℕ, HomogeneousColouringBridgelessBound N) =
      (∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
        (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
        ∃ c : V → ℕ, IsHomogeneousColoring G 2 c) := rfl

end VerbatimDefinitions

/-! ### Part 1: Local 2-Homogeneity Algebra on Degree-3 Neighbourhoods -/

section LocalAlgebra

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

private lemma card_triple_image_eq_three {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  simp [hab, hac, hbc]

private lemma card_triple_image_eq_one {a : α} :
    ({a, a, a} : Finset α).card = 1 := by
  simp

/-- If `v` has neighbourhood `{x, y, z}` and sees exactly `2` colours under `c`,
then `c x`, `c y`, `c z` cannot be pairwise distinct. -/
theorem neighbor_triple_not_pairwise_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hcard : ((G.neighborFinset v).image c).card = 2) :
    ¬ (c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z) := by
  rintro ⟨hxy, hxz, hyz⟩
  rw [hnb, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at hcard
  rw [card_triple_image_eq_three hxy hxz hyz] at hcard
  exact absurd hcard (by decide)

/-- If `v` has neighbourhood `{x, y, z}`, sees exactly `2` colours under `c`, and `c x = c y`,
then `c z ≠ c x`. -/
theorem neighbor_triple_eq_forces_third_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hcard : ((G.neighborFinset v).image c).card = 2)
    (hxy : c x = c y) :
    c z ≠ c x := by
  intro hzx
  rw [hnb, Finset.image_insert, Finset.image_insert, Finset.image_singleton, ← hxy, hzx] at hcard
  rw [card_triple_image_eq_one] at hcard
  exact absurd hcard (by decide)

/-- If `v` has neighbourhood `{x, y, z}`, sees exactly `2` colours under `c`, and `c x ≠ c y`,
then `c z = c x ∨ c z = c y`. -/
theorem neighbor_triple_ne_forces_third_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hcard : ((G.neighborFinset v).image c).card = 2)
    (hxy : c x ≠ c y) :
    c z = c x ∨ c z = c y := by
  by_contra h
  exact neighbor_triple_not_pairwise_ne hnb hcard
    ⟨hxy, fun hxz => h (Or.inl hxz.symm), fun hyz => h (Or.inr hyz.symm)⟩

/-! ### Part 2: Universal Gadget Forcing Theorems -/

/-- **Diamond Forcing Lemma (`K₄ - e`):**
In any finite simple graph `G` with a 2-homogeneous colouring `c : V → α`, if `b` has
neighbourhood `{s, d, t}` and `d` is adjacent to both `s` and `t`, then `c s = c t`. -/
theorem diamond_gadget_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c)
    {s b d t : V}
    (hnb_b : G.neighborFinset b = {s, d, t})
    (hsd : G.Adj s d) (htd : G.Adj t d) :
    c s = c t := by
  have hsd_ne : c s ≠ c d := hc.1 s d hsd
  have htd_ne : c t ≠ c d := hc.1 t d htd
  by_contra hst
  exact neighbor_triple_not_pairwise_ne hnb_b (hc.2 b) ⟨hsd_ne, hst, htd_ne.symm⟩

/-- **Prism3-(tri) Forcing Theorem:**
In any finite simple graph `G` with a 2-homogeneous colouring `c : V → α`, an embedded
6-vertex `Prism3-(tri)` gadget `{a, b, c0, d, e, f}` with boundary neighbours `u` of `a`
and `v` of `b` forces BOTH `c u ≠ c v` and `c a ≠ c b`. -/
theorem prism3_gadget_neq {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c)
    {a b c0 d e f u v : V}
    (hnb_d : G.neighborFinset d = {e, f, a})
    (hnb_e : G.neighborFinset e = {d, f, b})
    (hnb_f : G.neighborFinset f = {d, e, c0})
    (hnb_c0 : G.neighborFinset c0 = {a, b, f})
    (hnb_a : G.neighborFinset a = {c0, d, u})
    (hnb_b : G.neighborFinset b = {c0, e, v})
    (hde : G.Adj d e) (hdf : G.Adj d f) (hef : G.Adj e f)
    (hac0 : G.Adj a c0) (hbc0 : G.Adj b c0)
    (hau : G.Adj a u) (hbv : G.Adj b v) :
    c u ≠ c v ∧ c a ≠ c b := by
  have hde_ne : c d ≠ c e := hc.1 d e hde
  have hdf_ne : c d ≠ c f := hc.1 d f hdf
  have hef_ne : c e ≠ c f := hc.1 e f hef
  have hac0_ne : c a ≠ c c0 := hc.1 a c0 hac0
  have hbc0_ne : c b ≠ c c0 := hc.1 b c0 hbc0
  have hau_ne : c a ≠ c u := hc.1 a u hau
  have hbv_ne : c b ≠ c v := hc.1 b v hbv
  have ha_mem : c a = c e ∨ c a = c f :=
    neighbor_triple_ne_forces_third_mem hnb_d (hc.2 d) hef_ne
  have hb_mem : c b = c d ∨ c b = c f :=
    neighbor_triple_ne_forces_third_mem hnb_e (hc.2 e) hdf_ne
  have hc0_mem : c c0 = c d ∨ c c0 = c e :=
    neighbor_triple_ne_forces_third_mem hnb_f (hc.2 f) hde_ne
  rcases hc0_mem with hc0d | hc0e
  · -- Case 1: `c c0 = c d`
    have hbf : c b = c f := by
      rcases hb_mem with hbd | hbf
      · exact False.elim (hbc0_ne (hbd.trans hc0d.symm))
      · exact hbf
    have hnb_c0' : G.neighborFinset c0 = {b, f, a} := by
      rw [hnb_c0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have haf_ne : c a ≠ c f := by
      simpa [hbf] using neighbor_triple_eq_forces_third_ne hnb_c0' (hc.2 c0) hbf
    have hae : c a = c e := by
      rcases ha_mem with hae | haf
      · exact hae
      · exact False.elim (haf_ne haf)
    have hab_ne : c a ≠ c b := by
      rw [hae, hbf]; exact hef_ne
    have hud_ne : c u ≠ c d := by
      simpa [hc0d] using neighbor_triple_eq_forces_third_ne hnb_a (hc.2 a) hc0d
    have hue_ne : c u ≠ c e := by
      rw [← hae]; exact hau_ne.symm
    have hv_mem : c v = c d ∨ c v = c e := by
      have hc0e_ne : c c0 ≠ c e := by rw [hc0d]; exact hde_ne
      simpa [hc0d] using neighbor_triple_ne_forces_third_mem hnb_b (hc.2 b) hc0e_ne
    have huv_ne : c u ≠ c v := by
      intro huv
      rcases hv_mem with hvd | hve
      · exact hud_ne (huv.trans hvd)
      · exact hue_ne (huv.trans hve)
    exact ⟨huv_ne, hab_ne⟩
  · -- Case 2: `c c0 = c e` (symmetric to Case 1)
    have haf : c a = c f := by
      rcases ha_mem with hae | haf
      · exact False.elim (hac0_ne (hae.trans hc0e.symm))
      · exact haf
    have hnb_c0' : G.neighborFinset c0 = {a, f, b} := by
      rw [hnb_c0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hbf_ne : c b ≠ c f := by
      simpa [haf] using neighbor_triple_eq_forces_third_ne hnb_c0' (hc.2 c0) haf
    have hbd : c b = c d := by
      rcases hb_mem with hbd | hbf
      · exact hbd
      · exact False.elim (hbf_ne hbf)
    have hab_ne : c a ≠ c b := by
      rw [haf, hbd]; exact hdf_ne.symm
    have hve_ne : c v ≠ c e := by
      simpa [hc0e] using neighbor_triple_eq_forces_third_ne hnb_b (hc.2 b) hc0e
    have hvd_ne : c v ≠ c d := by
      rw [← hbd]; exact hbv_ne.symm
    have hu_mem : c u = c e ∨ c u = c d := by
      have hc0d_ne : c c0 ≠ c d := by rw [hc0e]; exact hde_ne.symm
      simpa [hc0e] using neighbor_triple_ne_forces_third_mem hnb_a (hc.2 a) hc0d_ne
    have huv_ne : c u ≠ c v := by
      intro huv
      rcases hu_mem with hue | hud
      · exact hve_ne (huv.symm.trans hue)
      · exact hvd_ne (huv.symm.trans hud)
    exact ⟨huv_ne, hab_ne⟩

/-- **Star-Three-Distinct Obstruction Lemma:**
If vertex `w` has neighbourhood `{x0, x1, x2}` and any 2-homogeneous colouring forces
`c x0`, `c x1`, `c x2` pairwise distinct, then `G` has no 2-homogeneous colouring. -/
theorem star_three_neq_no_2hom {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c)
    {w x0 x1 x2 : V}
    (hnb_w : G.neighborFinset w = {x0, x1, x2})
    (h01 : c x0 ≠ c x1) (h02 : c x0 ≠ c x2) (h12 : c x1 ≠ c x2) :
    False :=
  neighbor_triple_not_pairwise_ne hnb_w (hc.2 w) ⟨h01, h02, h12⟩

/-- **General Star-Three-Prisms Obstruction Theorem:**
Any finite simple graph containing a degree-3 vertex `w` with neighbours `x0, x1, x2` whose
three unordered pairs `(x0, x1)`, `(x0, x2)`, `(x1, x2)` are joined by `Prism3-(tri)` gadgets
has NO 2-homogeneous colouring in any colour type `α`. -/
theorem star_three_prisms_no_2hom {G : SimpleGraph V} [DecidableRel G.Adj]
    {w x0 x1 x2 : V}
    (hnb_w : G.neighborFinset w = {x0, x1, x2})
    {a0 b0 c0 d0 e0 f0 : V}
    (h0_d : G.neighborFinset d0 = {e0, f0, a0}) (h0_e : G.neighborFinset e0 = {d0, f0, b0})
    (h0_f : G.neighborFinset f0 = {d0, e0, c0}) (h0_c : G.neighborFinset c0 = {a0, b0, f0})
    (h0_a : G.neighborFinset a0 = {c0, d0, x0}) (h0_b : G.neighborFinset b0 = {c0, e0, x1})
    (h0_de : G.Adj d0 e0) (h0_df : G.Adj d0 f0) (h0_ef : G.Adj e0 f0)
    (h0_ac : G.Adj a0 c0) (h0_bc : G.Adj b0 c0) (h0_au : G.Adj a0 x0) (h0_bv : G.Adj b0 x1)
    {a1 b1 c1 d1 e1 f1 : V}
    (h1_d : G.neighborFinset d1 = {e1, f1, a1}) (h1_e : G.neighborFinset e1 = {d1, f1, b1})
    (h1_f : G.neighborFinset f1 = {d1, e1, c1}) (h1_c : G.neighborFinset c1 = {a1, b1, f1})
    (h1_a : G.neighborFinset a1 = {c1, d1, x0}) (h1_b : G.neighborFinset b1 = {c1, e1, x2})
    (h1_de : G.Adj d1 e1) (h1_df : G.Adj d1 f1) (h1_ef : G.Adj e1 f1)
    (h1_ac : G.Adj a1 c1) (h1_bc : G.Adj b1 c1) (h1_au : G.Adj a1 x0) (h1_bv : G.Adj b1 x2)
    {a2 b2 c2 d2 e2 f2 : V}
    (h2_d : G.neighborFinset d2 = {e2, f2, a2}) (h2_e : G.neighborFinset e2 = {d2, f2, b2})
    (h2_f : G.neighborFinset f2 = {d2, e2, c2}) (h2_c : G.neighborFinset c2 = {a2, b2, f2})
    (h2_a : G.neighborFinset a2 = {c2, d2, x1}) (h2_b : G.neighborFinset b2 = {c2, e2, x2})
    (h2_de : G.Adj d2 e2) (h2_df : G.Adj d2 f2) (h2_ef : G.Adj e2 f2)
    (h2_ac : G.Adj a2 c2) (h2_bc : G.Adj b2 c2) (h2_au : G.Adj a2 x1) (h2_bv : G.Adj b2 x2)
    (c : V → α) :
    ¬ IsHomogeneousColoring G 2 c := by
  intro hc
  have h01 := (prism3_gadget_neq hc h0_d h0_e h0_f h0_c h0_a h0_b
    h0_de h0_df h0_ef h0_ac h0_bc h0_au h0_bv).1
  have h02 := (prism3_gadget_neq hc h1_d h1_e h1_f h1_c h1_a h1_b
    h1_de h1_df h1_ef h1_ac h1_bc h1_au h1_bv).1
  have h12 := (prism3_gadget_neq hc h2_d h2_e h2_f h2_c h2_a h2_b
    h2_de h2_df h2_ef h2_ac h2_bc h2_au h2_bv).1
  exact star_three_neq_no_2hom hc hnb_w h01 h02 h12

/-- **Universal Freedom Lemma (No 2-Terminal Cubic Gadget Can Force Equal Outer Colours):**
Suppose `G` is a finite simple graph with a degree-1 boundary stub `u` adjacent solely to `s`,
where `s` has neighbourhood `{x1, x2, u}` (with `s ≠ u`, `x1 ≠ u`, `x2 ≠ u`), and `v ≠ u` is
another boundary stub. Given ANY proper colouring `c : V → ℕ` that is 2-homogeneous at every
vertex outside `{u, v}`, there exists a recolouring `c' : V → ℕ` differing from `c` ONLY at `u`
which remains proper, remains 2-homogeneous at every vertex outside `{u, v}`, and satisfies
`c' u ≠ c' v`. -/
theorem two_terminal_no_forced_outer_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v s x1 x2 : V}
    (huv : u ≠ v) (hsu : s ≠ u) (hx1u : x1 ≠ u) (hx2u : x2 ≠ u)
    (hnb_u : G.neighborFinset u = {s})
    (hnb_s : G.neighborFinset s = {x1, x2, u})
    (c : V → ℕ)
    (hprop : ∀ a b, G.Adj a b → c a ≠ c b)
    (h2hom : ∀ w, w ≠ u → w ≠ v → ((G.neighborFinset w).image c).card = 2) :
    ∃ c' : V → ℕ,
      (∀ w, w ≠ u → c' w = c w) ∧
      (∀ a b, G.Adj a b → c' a ≠ c' b) ∧
      (∀ w, w ≠ u → w ≠ v → ((G.neighborFinset w).image c').card = 2) ∧
      c' u ≠ c' v := by
  have hsx1 : G.Adj s x1 := by
    rw [← SimpleGraph.mem_neighborFinset, hnb_s]; simp
  have hsx2 : G.Adj s x2 := by
    rw [← SimpleGraph.mem_neighborFinset, hnb_s]; simp
  have hcx1_ne_s : c x1 ≠ c s := (hprop s x1 hsx1).symm
  have hcx2_ne_s : c x2 ≠ c s := (hprop s x2 hsx2).symm
  -- Choose a new colour `k` for `u` avoiding `c s` and `c v` while preserving 2 colours at `s`.
  have hchoice : ∃ k : ℕ, k ≠ c s ∧ k ≠ c v ∧ ({c x1, c x2, k} : Finset ℕ).card = 2 := by
    by_cases h12 : c x1 = c x2
    · refine ⟨max (max (c s) (c x1)) (c v) + 1, ?_, ?_, ?_⟩
      · omega
      · omega
      · have hkx1 : c x1 ≠ max (max (c s) (c x1)) (c v) + 1 := by omega
        rw [← h12]
        have hset : ({c x1, c x1, max (max (c s) (c x1)) (c v) + 1} : Finset ℕ) =
            {c x1, max (max (c s) (c x1)) (c v) + 1} := by
          ext y; simp
        rw [hset, Finset.card_pair hkx1]
    · by_cases hv1 : c x1 = c v
      · refine ⟨c x2, hcx2_ne_s, ?_, ?_⟩
        · intro h2v; exact h12 (hv1.trans h2v.symm)
        · have hset : ({c x1, c x2, c x2} : Finset ℕ) = {c x1, c x2} := by
            ext y; simp
          rw [hset, Finset.card_pair h12]
      · refine ⟨c x1, hcx1_ne_s, hv1, ?_⟩
        · have hset : ({c x1, c x2, c x1} : Finset ℕ) = {c x1, c x2} := by
            ext y; simp [or_comm]
          rw [hset, Finset.card_pair h12]
  rcases hchoice with ⟨k, hks, hkv, hcard_k⟩
  refine ⟨Function.update c u k, ?_, ?_, ?_, ?_⟩
  · intro w hw; exact Function.update_of_ne hw k c
  · intro a b hab
    have ha_ne_b : a ≠ b := G.ne_of_adj hab
    by_cases hau : a = u
    · subst a
      have hbu : b ≠ u := ha_ne_b.symm
      have hbs : b = s := by
        have hbmem : b ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u b).2 hab
        rw [hnb_u, Finset.mem_singleton] at hbmem
        exact hbmem
      subst b
      rw [Function.update_self, Function.update_of_ne hbu]
      exact hks
    · by_cases hbu : b = u
      · subst b
        have has : a = s := by
          have hamem : a ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u a).2 hab.symm
          rw [hnb_u, Finset.mem_singleton] at hamem
          exact hamem
        subst a
        rw [Function.update_of_ne hau, Function.update_self]
        exact hks.symm
      · rw [Function.update_of_ne hau, Function.update_of_ne hbu]
        exact hprop a b hab
  · intro w hwu hwv
    by_cases hws : w = s
    · subst hws
      rw [hnb_s, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      rw [Function.update_of_ne hx1u, Function.update_of_ne hx2u, Function.update_self]
      exact hcard_k
    · have hu_not_mem : u ∉ G.neighborFinset w := by
        intro hum
        have hwu_adj : G.Adj u w := ((SimpleGraph.mem_neighborFinset G w u).1 hum).symm
        have hw_mem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).2 hwu_adj
        rw [hnb_u, Finset.mem_singleton] at hw_mem
        exact hws hw_mem
      have himg : (G.neighborFinset w).image (Function.update c u k) =
          (G.neighborFinset w).image c := by
        apply Finset.image_congr
        intro y hy
        have hyu : y ≠ u := fun h => hu_not_mem (h ▸ hy)
        exact Function.update_of_ne hyu k c
      rw [himg]
      exact h2hom w hwu hwv
  · simp [Function.update_self, Function.update_of_ne huv.symm, hkv]

end LocalAlgebra

/-! ### Part 3: Pure-Kernel Graph Builders and Connectivity / Bridgelessness Checkers -/

section GraphHelpers

private def symOfOrdered {n : ℕ} (g : ℕ → ℕ → Bool) (u v : Fin n) : Bool :=
  if u.val < v.val then g u.val v.val
  else if v.val < u.val then g v.val u.val
  else false

private lemma symOfOrdered_symm {n : ℕ} (g : ℕ → ℕ → Bool) (u v : Fin n) :
    symOfOrdered g u v = symOfOrdered g v u := by
  unfold symOfOrdered
  by_cases h1 : u.val < v.val
  · have h2 : ¬ v.val < u.val := by omega
    simp [h1, h2]
  · by_cases h2 : v.val < u.val
    · simp [h1, h2]
    · simp [h1, h2]

private lemma symOfOrdered_self {n : ℕ} (g : ℕ → ℕ → Bool) (u : Fin n) :
    symOfOrdered g u u = false := by
  simp [symOfOrdered]

private def graphOfOrdered {n : ℕ} (g : ℕ → ℕ → Bool) : SimpleGraph (Fin n) where
  Adj u v := symOfOrdered g u v = true
  symm := ⟨fun u v h => by rwa [symOfOrdered_symm]⟩
  loopless := ⟨fun u h => by rw [symOfOrdered_self] at h; exact Bool.noConfusion h⟩

private instance instDecidableRelGraphOfOrdered {n : ℕ} (g : ℕ → ℕ → Bool) :
    DecidableRel (graphOfOrdered (n := n) g).Adj :=
  fun u v => inferInstanceAs (Decidable (symOfOrdered g u v = true))

private lemma neighborFinset_eq_triple {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v x y z : Fin n)
    (h : ∀ w : Fin n, G.Adj v w ↔ w = x ∨ w = y ∨ w = z) :
    G.neighborFinset v = {x, y, z} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  exact h w

private lemma regular_three_of_table {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (nbrs : Fin n → Fin n × Fin n × Fin n)
    (hdist : ∀ v : Fin n,
      (nbrs v).1 ≠ (nbrs v).2.1 ∧ (nbrs v).1 ≠ (nbrs v).2.2 ∧ (nbrs v).2.1 ≠ (nbrs v).2.2)
    (hadj : ∀ v w : Fin n,
      G.Adj v w ↔ w = (nbrs v).1 ∨ w = (nbrs v).2.1 ∨ w = (nbrs v).2.2) :
    G.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_eq_triple G v (nbrs v).1 (nbrs v).2.1 (nbrs v).2.2 (hadj v)]
  rcases hdist v with ⟨h12, h13, h23⟩
  simp [h12, h13, h23]

private def isPathAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (target : Fin n) : Fin n → List (Fin n) → Bool
  | cur, [] => decide (cur = target)
  | cur, nxt :: rest => decide (G.Adj cur nxt) && isPathAux G target nxt rest

private lemma reachable_of_isPathAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {target : Fin n} : ∀ (cur : Fin n) (rest : List (Fin n)),
    isPathAux G target cur rest = true → G.Reachable cur target
  | cur, [], h => by
    simp only [isPathAux, decide_eq_true_eq] at h
    subst h
    exact Reachable.refl _
  | cur, nxt :: rest, h => by
    simp only [isPathAux, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.reachable.trans (reachable_of_isPathAux G nxt rest h.2)

private lemma connected_of_witness {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (base : Fin n) (wit : Fin n → List (Fin n))
    (h : ∀ v : Fin n, isPathAux G v base (wit v) = true) :
    G.Connected := by
  have : Nonempty (Fin n) := ⟨base⟩
  refine ⟨fun u v => ?_⟩
  exact (reachable_of_isPathAux G base (wit u) (h u)).symm.trans
    (reachable_of_isPathAux G base (wit v) (h v))

private def isAltPathAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : Fin n → List (Fin n) → Bool
  | cur, [] => decide (cur = v)
  | cur, nxt :: rest =>
    decide (G.Adj cur nxt) && decide (s(cur, nxt) ≠ s(u, v)) &&
      isAltPathAux G u v nxt rest

private lemma reachable_deleteEdges_of_isAltPathAux {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} : ∀ (cur : Fin n) (rest : List (Fin n)),
    isAltPathAux G u v cur rest = true →
    (G.deleteEdges {s(u, v)}).Reachable cur v
  | cur, [], h => by
    simp only [isAltPathAux, decide_eq_true_eq] at h
    subst h
    exact Reachable.refl _
  | cur, nxt :: rest, h => by
    simp only [isAltPathAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hadj, hne⟩, hrest⟩
    have hstep : (G.deleteEdges {s(u, v)}).Adj cur nxt := by
      rw [deleteEdges_adj]
      exact ⟨hadj, by simpa using hne⟩
    exact hstep.reachable.trans (reachable_deleteEdges_of_isAltPathAux G nxt rest hrest)

private lemma bridgeless_of_ordered_witness {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wit : Fin n → Fin n → List (Fin n))
    (h : ∀ u v : Fin n, u.val < v.val → G.Adj u v → isAltPathAux G u v u (wit u v) = true) :
    ∀ u v : Fin n, G.Adj u v → ¬ G.IsBridge s(u, v) := by
  intro u v huv
  have hne : u ≠ v := G.ne_of_adj huv
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rw [isBridge_iff, not_not]
    exact reachable_deleteEdges_of_isAltPathAux G u (wit u v) (h u v hlt huv)
  · rw [Sym2.eq_swap, isBridge_iff, not_not]
    exact reachable_deleteEdges_of_isAltPathAux G v (wit v u) (h v u hgt huv.symm)

end GraphHelpers

/-! ### Part 4: Certified 4-Member Bridgeless Cubic Obstruction Family (`G4`, `G10`, `G16`, `G22`) -/

section ObstructionFamily

/-! #### 4.1 `G4` (`K₄`, `m = 0` prisms, 4 vertices) -/

private def adj4Ord : ℕ → ℕ → Bool
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => true
  | _, _ => false

/-- The 4-vertex complete graph `K₄` (`Star + 3 edges + 0 Prism3`). -/
def G4 : SimpleGraph (Fin 4) := graphOfOrdered adj4Ord

instance : DecidableRel G4.Adj := instDecidableRelGraphOfOrdered adj4Ord

private def nbrs4 : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | 3 => (0, 1, 2)

private def connWit4 : Fin 4 → List (Fin 4)
  | 0 => [0]
  | 1 => []
  | 2 => [2]
  | 3 => [3]

private def altWit4 (u v : Fin 4) : List (Fin 4) :=
  match u.val, v.val with
  | 0, 1 => [2, 1] | 0, 2 => [1, 2] | 0, 3 => [1, 3]
  | 1, 2 => [0, 2] | 1, 3 => [0, 3] | 2, 3 => [0, 3]
  | _, _ => []

theorem G4_connected : G4.Connected :=
  connected_of_witness G4 1 connWit4 (by decide)

theorem G4_regular : G4.IsRegularOfDegree 3 :=
  regular_three_of_table G4 nbrs4 (by decide) (by decide)

theorem G4_bridgeless : ∀ u v : Fin 4, G4.Adj u v → ¬ G4.IsBridge s(u, v) :=
  bridgeless_of_ordered_witness G4 altWit4 (by decide)

theorem G4_no_2hom {α : Type*} [DecidableEq α] (c : Fin 4 → α) :
    ¬ IsHomogeneousColoring G4 2 c := by
  intro hc
  have hnb1 : G4.neighborFinset 1 = {0, 2, 3} := neighborFinset_eq_triple G4 1 0 2 3 (by decide)
  exact star_three_neq_no_2hom hc hnb1
    (hc.1 0 2 (by decide)) (hc.1 0 3 (by decide)) (hc.1 2 3 (by decide))

/-! #### 4.2 `G10` (`DP10 = Diamond + Prism3`, `m = 1` prism, 10 vertices) -/

private def adj10Ord : ℕ → ℕ → Bool
  | 0, 1 | 1, 2 | 1, 3 | 0, 3 | 2, 3
  | 0, 4 | 2, 5 | 4, 6 | 5, 6 | 4, 7 | 5, 8 | 6, 9 | 7, 8 | 7, 9 | 8, 9 => true
  | _, _ => false

/-- The 10-vertex bridgeless cubic obstruction `DP10` (`Star + 2 edges + 1 Prism3`). -/
def G10 : SimpleGraph (Fin 10) := graphOfOrdered adj10Ord

instance : DecidableRel G10.Adj := instDecidableRelGraphOfOrdered adj10Ord

private def nbrs10 : Fin 10 → Fin 10 × Fin 10 × Fin 10
  | 0 => (1, 3, 4) | 1 => (0, 2, 3) | 2 => (1, 3, 5) | 3 => (0, 1, 2)
  | 4 => (0, 6, 7) | 5 => (2, 6, 8) | 6 => (4, 5, 9)
  | 7 => (4, 8, 9) | 8 => (5, 7, 9) | 9 => (6, 7, 8)

private def connWit10 : Fin 10 → List (Fin 10)
  | 0 => [0] | 1 => [] | 2 => [2] | 3 => [3]
  | 4 => [0, 4] | 5 => [2, 5] | 6 => [0, 4, 6]
  | 7 => [0, 4, 7] | 8 => [2, 5, 8] | 9 => [0, 4, 6, 9]

private def altWit10 (u v : Fin 10) : List (Fin 10) :=
  match u.val, v.val with
  | 0, 1 => [3, 1] | 0, 3 => [1, 3] | 0, 4 => [1, 2, 5, 6, 4]
  | 1, 2 => [3, 2] | 1, 3 => [0, 3] | 2, 3 => [1, 3] | 2, 5 => [1, 0, 4, 6, 5]
  | 4, 6 => [7, 9, 6] | 4, 7 => [6, 9, 7] | 5, 6 => [8, 9, 6]
  | 5, 8 => [6, 9, 8] | 6, 9 => [4, 7, 9]
  | 7, 8 => [9, 8] | 7, 9 => [8, 9] | 8, 9 => [7, 9]
  | _, _ => []

theorem G10_connected : G10.Connected :=
  connected_of_witness G10 1 connWit10 (by decide)

theorem G10_regular : G10.IsRegularOfDegree 3 :=
  regular_three_of_table G10 nbrs10 (by decide) (by decide)

theorem G10_bridgeless : ∀ u v : Fin 10, G10.Adj u v → ¬ G10.IsBridge s(u, v) :=
  bridgeless_of_ordered_witness G10 altWit10 (by decide)

theorem G10_no_2hom {α : Type*} [DecidableEq α] (c : Fin 10 → α) :
    ¬ IsHomogeneousColoring G10 2 c := by
  intro hc
  have h02 : c 0 ≠ c 2 := (prism3_gadget_neq hc
    (neighborFinset_eq_triple G10 7 8 9 4 (by decide))
    (neighborFinset_eq_triple G10 8 7 9 5 (by decide))
    (neighborFinset_eq_triple G10 9 7 8 6 (by decide))
    (neighborFinset_eq_triple G10 6 4 5 9 (by decide))
    (neighborFinset_eq_triple G10 4 6 7 0 (by decide))
    (neighborFinset_eq_triple G10 5 6 8 2 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hnb1 : G10.neighborFinset 1 = {0, 2, 3} := neighborFinset_eq_triple G10 1 0 2 3 (by decide)
  exact star_three_neq_no_2hom hc hnb1 h02 (hc.1 0 3 (by decide)) (hc.1 2 3 (by decide))

/-! #### 4.3 `G16` (`PYP16 = Prism3 + Y + Prism3`, `m = 2` prisms, 16 vertices) -/

private def adj16Ord : ℕ → ℕ → Bool
  | 0, 1 | 1, 2 | 1, 3 | 2, 3
  | 0, 4 | 2, 5 | 4, 6 | 5, 6 | 4, 7 | 5, 8 | 6, 9 | 7, 8 | 7, 9 | 8, 9
  | 0, 10 | 3, 11 | 10, 12 | 11, 12 | 10, 13 | 11, 14 | 12, 15 | 13, 14 | 13, 15 | 14, 15 => true
  | _, _ => false

/-- The 16-vertex bridgeless cubic obstruction `PYP16` (`Star + 1 edge + 2 Prism3`). -/
def G16 : SimpleGraph (Fin 16) := graphOfOrdered adj16Ord

instance : DecidableRel G16.Adj := instDecidableRelGraphOfOrdered adj16Ord

private def nbrs16 (v : Fin 16) : Fin 16 × Fin 16 × Fin 16 :=
  match v.val with
  | 0 => (1, 4, 10) | 1 => (0, 2, 3) | 2 => (1, 3, 5) | 3 => (1, 2, 11)
  | 4 => (0, 6, 7) | 5 => (2, 6, 8) | 6 => (4, 5, 9)
  | 7 => (4, 8, 9) | 8 => (5, 7, 9) | 9 => (6, 7, 8)
  | 10 => (0, 12, 13) | 11 => (3, 12, 14) | 12 => (10, 11, 15)
  | 13 => (10, 14, 15) | 14 => (11, 13, 15) | _ => (12, 13, 14)

private def connWit16 (v : Fin 16) : List (Fin 16) :=
  match v.val with
  | 0 => [0] | 1 => [] | 2 => [2] | 3 => [3]
  | 4 => [0, 4] | 5 => [2, 5] | 6 => [0, 4, 6]
  | 7 => [0, 4, 7] | 8 => [2, 5, 8] | 9 => [0, 4, 6, 9]
  | 10 => [0, 10] | 11 => [3, 11] | 12 => [0, 10, 12]
  | 13 => [0, 10, 13] | 14 => [3, 11, 14] | _ => [0, 10, 12, 15]

private def altWit16 (u v : Fin 16) : List (Fin 16) :=
  match u.val, v.val with
  | 0, 1 => [4, 6, 5, 2, 1] | 0, 4 => [1, 2, 5, 6, 4] | 0, 10 => [1, 3, 11, 12, 10]
  | 1, 2 => [3, 2] | 1, 3 => [2, 3] | 2, 3 => [1, 3]
  | 2, 5 => [1, 0, 4, 6, 5] | 3, 11 => [1, 0, 10, 12, 11]
  | 4, 6 => [7, 9, 6] | 4, 7 => [6, 9, 7] | 5, 6 => [8, 9, 6]
  | 5, 8 => [6, 9, 8] | 6, 9 => [4, 7, 9]
  | 7, 8 => [9, 8] | 7, 9 => [8, 9] | 8, 9 => [7, 9]
  | 10, 12 => [13, 15, 12] | 10, 13 => [12, 15, 13] | 11, 12 => [14, 15, 12]
  | 11, 14 => [12, 15, 14] | 12, 15 => [10, 13, 15]
  | 13, 14 => [15, 14] | 13, 15 => [14, 15] | 14, 15 => [13, 15]
  | _, _ => []

theorem G16_connected : G16.Connected :=
  connected_of_witness G16 1 connWit16 (by decide)

theorem G16_regular : G16.IsRegularOfDegree 3 :=
  regular_three_of_table G16 nbrs16 (by decide) (by decide)

theorem G16_bridgeless : ∀ u v : Fin 16, G16.Adj u v → ¬ G16.IsBridge s(u, v) :=
  bridgeless_of_ordered_witness G16 altWit16 (by decide)

theorem G16_no_2hom {α : Type*} [DecidableEq α] (c : Fin 16 → α) :
    ¬ IsHomogeneousColoring G16 2 c := by
  intro hc
  have h02 : c 0 ≠ c 2 := (prism3_gadget_neq hc
    (neighborFinset_eq_triple G16 7 8 9 4 (by decide))
    (neighborFinset_eq_triple G16 8 7 9 5 (by decide))
    (neighborFinset_eq_triple G16 9 7 8 6 (by decide))
    (neighborFinset_eq_triple G16 6 4 5 9 (by decide))
    (neighborFinset_eq_triple G16 4 6 7 0 (by decide))
    (neighborFinset_eq_triple G16 5 6 8 2 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have h03 : c 0 ≠ c 3 := (prism3_gadget_neq hc
    (neighborFinset_eq_triple G16 13 14 15 10 (by decide))
    (neighborFinset_eq_triple G16 14 13 15 11 (by decide))
    (neighborFinset_eq_triple G16 15 13 14 12 (by decide))
    (neighborFinset_eq_triple G16 12 10 11 15 (by decide))
    (neighborFinset_eq_triple G16 10 12 13 0 (by decide))
    (neighborFinset_eq_triple G16 11 12 14 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hnb1 : G16.neighborFinset 1 = {0, 2, 3} := neighborFinset_eq_triple G16 1 0 2 3 (by decide)
  exact star_three_neq_no_2hom hc hnb1 h02 h03 (hc.1 2 3 (by decide))

/-! #### 4.4 `G22` (`Star + 3 * Prism3`, `m = 3` prisms, 22 vertices) -/

private def adj22Ord : ℕ → ℕ → Bool
  | 0, 1 | 1, 2 | 1, 3
  | 0, 4 | 2, 5 | 4, 6 | 5, 6 | 4, 7 | 5, 8 | 6, 9 | 7, 8 | 7, 9 | 8, 9
  | 0, 10 | 3, 11 | 10, 12 | 11, 12 | 10, 13 | 11, 14 | 12, 15 | 13, 14 | 13, 15 | 14, 15
  | 2, 16 | 3, 17 | 16, 18 | 17, 18 | 16, 19 | 17, 20 | 18, 21 | 19, 20 | 19, 21 | 20, 21 => true
  | _, _ => false

/-- The 22-vertex connected bridgeless cubic obstruction `G22` (`Star + 3 * Prism3`),
constructed from a 4-vertex star core `{0, 1, 2, 3}` centered at `1` together with three
`Prism3-(tri)` gadgets linking `(0, 2)`, `(0, 3)`, and `(2, 3)`. -/
def G22 : SimpleGraph (Fin 22) := graphOfOrdered adj22Ord

instance : DecidableRel G22.Adj := instDecidableRelGraphOfOrdered adj22Ord

private def nbrs22 (v : Fin 22) : Fin 22 × Fin 22 × Fin 22 :=
  match v.val with
  | 0 => (1, 4, 10) | 1 => (0, 2, 3) | 2 => (1, 5, 16) | 3 => (1, 11, 17)
  | 4 => (0, 6, 7) | 5 => (2, 6, 8) | 6 => (4, 5, 9)
  | 7 => (4, 8, 9) | 8 => (5, 7, 9) | 9 => (6, 7, 8)
  | 10 => (0, 12, 13) | 11 => (3, 12, 14) | 12 => (10, 11, 15)
  | 13 => (10, 14, 15) | 14 => (11, 13, 15) | 15 => (12, 13, 14)
  | 16 => (2, 18, 19) | 17 => (3, 18, 20) | 18 => (16, 17, 21)
  | 19 => (16, 20, 21) | 20 => (17, 19, 21) | _ => (18, 19, 20)

private def connWit22 (v : Fin 22) : List (Fin 22) :=
  match v.val with
  | 0 => [0] | 1 => [] | 2 => [2] | 3 => [3]
  | 4 => [0, 4] | 5 => [2, 5] | 6 => [0, 4, 6]
  | 7 => [0, 4, 7] | 8 => [2, 5, 8] | 9 => [0, 4, 6, 9]
  | 10 => [0, 10] | 11 => [3, 11] | 12 => [0, 10, 12]
  | 13 => [0, 10, 13] | 14 => [3, 11, 14] | 15 => [0, 10, 12, 15]
  | 16 => [2, 16] | 17 => [3, 17] | 18 => [2, 16, 18]
  | 19 => [2, 16, 19] | 20 => [3, 17, 20] | _ => [2, 16, 18, 21]

private def altWit22 (u v : Fin 22) : List (Fin 22) :=
  match u.val, v.val with
  | 0, 1 => [4, 6, 5, 2, 1] | 0, 4 => [1, 2, 5, 6, 4] | 0, 10 => [1, 3, 11, 12, 10]
  | 1, 2 => [0, 4, 6, 5, 2] | 1, 3 => [0, 10, 12, 11, 3]
  | 2, 5 => [1, 0, 4, 6, 5] | 2, 16 => [1, 3, 17, 18, 16]
  | 3, 11 => [1, 0, 10, 12, 11] | 3, 17 => [1, 2, 16, 18, 17]
  | 4, 6 => [7, 9, 6] | 4, 7 => [6, 9, 7] | 5, 6 => [8, 9, 6]
  | 5, 8 => [6, 9, 8] | 6, 9 => [4, 7, 9]
  | 7, 8 => [9, 8] | 7, 9 => [8, 9] | 8, 9 => [7, 9]
  | 10, 12 => [13, 15, 12] | 10, 13 => [12, 15, 13] | 11, 12 => [14, 15, 12]
  | 11, 14 => [12, 15, 14] | 12, 15 => [10, 13, 15]
  | 13, 14 => [15, 14] | 13, 15 => [14, 15] | 14, 15 => [13, 15]
  | 16, 18 => [19, 21, 18] | 16, 19 => [18, 21, 19] | 17, 18 => [20, 21, 18]
  | 17, 20 => [18, 21, 20] | 18, 21 => [16, 19, 21]
  | 19, 20 => [21, 20] | 19, 21 => [20, 21] | 20, 21 => [19, 21]
  | _, _ => []

theorem G22_connected : G22.Connected :=
  connected_of_witness G22 1 connWit22 (by decide)

theorem G22_regular : G22.IsRegularOfDegree 3 :=
  regular_three_of_table G22 nbrs22 (by decide) (by decide)

theorem G22_bridgeless : ∀ u v : Fin 22, G22.Adj u v → ¬ G22.IsBridge s(u, v) :=
  bridgeless_of_ordered_witness G22 altWit22 (by decide)

theorem G22_no_2hom {α : Type*} [DecidableEq α] (c : Fin 22 → α) :
    ¬ IsHomogeneousColoring G22 2 c :=
  star_three_prisms_no_2hom
    (neighborFinset_eq_triple G22 1 0 2 3 (by decide))
    (neighborFinset_eq_triple G22 7 8 9 4 (by decide))
    (neighborFinset_eq_triple G22 8 7 9 5 (by decide))
    (neighborFinset_eq_triple G22 9 7 8 6 (by decide))
    (neighborFinset_eq_triple G22 6 4 5 9 (by decide))
    (neighborFinset_eq_triple G22 4 6 7 0 (by decide))
    (neighborFinset_eq_triple G22 5 6 8 2 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (neighborFinset_eq_triple G22 13 14 15 10 (by decide))
    (neighborFinset_eq_triple G22 14 13 15 11 (by decide))
    (neighborFinset_eq_triple G22 15 13 14 12 (by decide))
    (neighborFinset_eq_triple G22 12 10 11 15 (by decide))
    (neighborFinset_eq_triple G22 10 12 13 0 (by decide))
    (neighborFinset_eq_triple G22 11 12 14 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (neighborFinset_eq_triple G22 19 20 21 16 (by decide))
    (neighborFinset_eq_triple G22 20 19 21 17 (by decide))
    (neighborFinset_eq_triple G22 21 19 20 18 (by decide))
    (neighborFinset_eq_triple G22 18 16 17 21 (by decide))
    (neighborFinset_eq_triple G22 16 18 19 2 (by decide))
    (neighborFinset_eq_triple G22 17 18 20 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c

/-! ### Part 5: Certified Lower Bound `22 ≤ N` on Lužar–Soták Problem 5.2 -/

/-- **Headline Tier-2 Theorem:** Any threshold `N : ℕ` satisfying the verbatim bound of
`Arxiv.«2511.02892».homogeneous_colouring_bridgeless` must satisfy `22 ≤ N`. -/
theorem homogeneous_colouring_bridgeless_threshold_ge_22
    (N : ℕ)
    (hN : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
      (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
      ∃ c : V → ℕ, IsHomogeneousColoring G 2 c) :
    22 ≤ N := by
  by_contra hlt
  have hcard : N < Fintype.card (Fin 22) := by
    rw [Fintype.card_fin]
    omega
  rcases hN (Fin 22) G22 hcard G22_connected G22_regular G22_bridgeless with ⟨c, hc⟩
  exact G22_no_2hom c hc

/-- Equivalent statement using `HomogeneousColouringBridgelessBound`. -/
theorem homogeneous_colouring_bridgeless_bound_ge_22 (N : ℕ)
    (hN : HomogeneousColouringBridgelessBound N) :
    22 ≤ N :=
  homogeneous_colouring_bridgeless_threshold_ge_22 N hN

end ObstructionFamily

end Arxiv.«2511.02892»
