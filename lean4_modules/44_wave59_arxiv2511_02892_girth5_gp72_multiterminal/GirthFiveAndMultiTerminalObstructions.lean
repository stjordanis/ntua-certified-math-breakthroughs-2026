import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

/-!
# Girth-Five, Diamond-Free, and Multi-Terminal Obstructions for 2-Homogeneous Cubic Colourings

This module investigates Problems 5.1 and 5.2 of Lužar and Soták
(`FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean`,
`Arxiv.«2511.02892».homogeneous_colouring_four` and
`Arxiv.«2511.02892».homogeneous_colouring_bridgeless`).

## Epistemic Status (Tier 2 Structural & Finite-Classification Advance; Problem 5.2 Remains Open)

Both Problems 5.1 and 5.2 remain open in general. Exhaustive cubic graph enumeration up to
order `20` (`556,471` connected cubic graphs; `542,145` bridgeless) together with multi-terminal
propagator searches up to order `66` reveals zero connected bridgeless cubic obstructions at
orders `6, 8, 12, 18, 20` and four new structural phenomena formalized in this module:

1. **Multi-Terminal Anti-Equality & Localized 3-Terminal Propagator Algebra:**
   - `multi_terminal_no_forced_outer_pair_eq`: for any terminal subset `T` of any finite simple
     graph `G` (covering arbitrary `k`-terminal cubic gadgets for all `k ≥ 2`), a degree-1
     terminal stub `u ∈ T` attached to an internal degree-3 vertex `s ∉ T` can always be
     recoloured alone so as to avoid the colour of any other terminal `v ∈ T` while keeping
     every vertex outside `T` 2-homogeneous.
   - `local_prism3_subgadget_neq` and `L21_three_terminal_hubs_pairwise_ne`: in any supergraph
     containing the 21-vertex 3-terminal `L21` core (`3` `Prism3-(tri)` blocks pairwise linking
     three internal hubs `x0, x1, x2`), 2-homogeneity at the `18` internal prism vertices alone
     universally forces `c x0 ≠ c x1 ∧ c x0 ≠ c x2 ∧ c x1 ≠ c x2`, regardless of how
     `x0, x1, x2` connect to the rest of the graph.

2. **Diamond-Free Order-10 Obstructions & Multiplicity (`G10a`, `G10b`, `G10c`):**
   - Formalizes the two diamond-free connected bridgeless cubic obstructions of order `10`,
     `G10b` (two disjoint triangles, zero diamonds) and `G10c` (a single triangle, zero
     diamonds), proving `G10b_no_2hom` and `G10c_no_2hom` over arbitrary colour types `α`.
   - Proves isomorphism invariance of `orderedTriangleCount` (`18`, `12`, `6` on `G10a`,
     `G10b`, `G10c`), establishing `IsEmpty (G10a ≃g G10b)`, `IsEmpty (G10a ≃g G10c)`, and
     `IsEmpty (G10b ≃g G10c)`.

3. **Girth-Five Triangle-Free Connected Bridgeless Cubic Obstruction (`GP72` on `Fin 14`):**
   - Formalizes the Generalized Petersen graph `GP(7, 2)` (`GP72 : SimpleGraph (Fin 14)`),
     proving it is connected, 3-regular, bridgeless, triangle-free (`GP72.CliqueFree 3`),
     and 4-cycle-free (`IsFourCycleFree GP72`, with an explicit 5-cycle certifying exact
     girth `5`), yet has no 2-homogeneous colouring in any colour alphabet `α` (`GP72_no_2hom`).
   - Refutes the natural triangle-free and girth-5 sub-conjectures for connected bridgeless
     cubic graphs (`exists_girthFive_bridgeless_cubic_no_2hom`).
-/

namespace Arxiv.«2511.02892».Track9

open SimpleGraph

section VerbatimAlignment

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- The map `c` is a *`k`-homogeneous colouring* of `G` if it is a proper colouring and exactly
`k` colours appear in the open neighbourhood of every vertex. -/
def IsHomogeneousColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V → α) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, ((G.neighborFinset v).image c).card = k

/-- Statement body of Lužar–Soták Problem 5.1 (`homogeneous_colouring_four`). -/
def HomogeneousColouringFourStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 →
    (∃ c : V → ℕ, IsHomogeneousColoring G 2 c) →
    ∃ c : V → Fin 4, IsHomogeneousColoring G 2 c

/-- Definitional equality (`rfl`) with the verbatim statement of
`Arxiv.«2511.02892».homogeneous_colouring_four` on `formal-conjectures` `main`. -/
theorem homogeneousColouringFour_statement_align :
    HomogeneousColouringFourStatement =
      (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree 3 →
        (∃ c : V → ℕ, IsHomogeneousColoring G 2 c) →
        ∃ c : V → Fin 4, IsHomogeneousColoring G 2 c) := rfl

/-- Parameterized threshold predicate matching the body of Lužar–Soták Problem 5.2
(`Arxiv.«2511.02892».homogeneous_colouring_bridgeless`). -/
def HomogeneousColouringBridgelessBound (N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
    (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
    ∃ c : V → ℕ, IsHomogeneousColoring G 2 c

/-- Definitional equality (`rfl`) with the verbatim statement of
`Arxiv.«2511.02892».homogeneous_colouring_bridgeless` on `formal-conjectures` `main`. -/
theorem homogeneousColouringBridgeless_statement_align :
    (∃ N : ℕ, HomogeneousColouringBridgelessBound N) =
      (∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
        (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
        ∃ c : V → ℕ, IsHomogeneousColoring G 2 c) := rfl

end VerbatimAlignment

/-! ### Part 1: Local Degree-3 Algebra & Multi-Terminal Propagator Theorems -/

section LocalAndMultiTerminalAlgebra

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

private lemma card_triple_eq_three {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  simp [hab, hac, hbc]

private lemma card_triple_eq_one {a : α} :
    ({a, a, a} : Finset α).card = 1 := by
  simp

/-- Three neighbours of a 2-homogeneous degree-3 vertex cannot take pairwise distinct colours. -/
theorem local_nb3_not_all_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hcard : ((G.neighborFinset v).image c).card = 2)
    (hxy : c x ≠ c y) (hxz : c x ≠ c z) (hyz : c y ≠ c z) :
    False := by
  rw [hnb, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at hcard
  rw [card_triple_eq_three hxy hxz hyz] at hcard
  exact absurd hcard (by decide)

/-- Among the three neighbours `{x, y, z}` of a 2-homogeneous vertex `v`, at least two share
the same colour. -/
theorem local_nb3_trichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hcard : ((G.neighborFinset v).image c).card = 2) :
    c x = c y ∨ c x = c z ∨ c y = c z := by
  by_cases hxy : c x = c y
  · exact Or.inl hxy
  · by_cases hxz : c x = c z
    · exact Or.inr (Or.inl hxz)
    · by_cases hyz : c y = c z
      · exact Or.inr (Or.inr hyz)
      · exact False.elim (local_nb3_not_all_ne hnb hcard hxy hxz hyz)

/-- Equal colours on the first two neighbours `{x, y}` force the third neighbour `z` to differ. -/
theorem local_nb3_eq_forces_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hcard : ((G.neighborFinset v).image c).card = 2)
    (hxy : c x = c y) :
    c z ≠ c x := by
  intro hzx
  rw [hnb, Finset.image_insert, Finset.image_insert, Finset.image_singleton, ← hxy, hzx] at hcard
  rw [card_triple_eq_one] at hcard
  exact absurd hcard (by decide)

private lemma nb3_not_all_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hxy : c x ≠ c y) (hxz : c x ≠ c z) (hyz : c y ≠ c z) : False :=
  local_nb3_not_all_ne hnb (hc.2 v) hxy hxz hyz

private lemma nb3_trichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z}) :
    c x = c y ∨ c x = c z ∨ c y = c z :=
  local_nb3_trichotomy hnb (hc.2 v)

private lemma nb3_eq_forces_ne_0 {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z}) (hxy : c x = c y) : c z ≠ c x :=
  local_nb3_eq_forces_ne hnb (hc.2 v) hxy

private lemma nb3_eq_forces_ne_1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z}) (hxz : c x = c z) : c y ≠ c x := by
  have hnb' : G.neighborFinset v = {x, z, y} := by
    rw [hnb]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact local_nb3_eq_forces_ne hnb' (hc.2 v) hxz

private lemma nb3_eq_forces_ne_2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z}) (hyz : c y = c z) : c x ≠ c y := by
  have hnb' : G.neighborFinset v = {y, z, x} := by
    rw [hnb]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact local_nb3_eq_forces_ne hnb' (hc.2 v) hyz

private lemma nb3_two_ne_forces_eq_01 {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hxz : c x ≠ c z) (hyz : c y ≠ c z) : c x = c y := by
  rcases nb3_trichotomy hc hnb with h | h | h
  · exact h
  · exact False.elim (hxz h)
  · exact False.elim (hyz h)

private lemma nb3_two_ne_forces_eq_02 {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hxy : c x ≠ c y) (hyz : c y ≠ c z) : c x = c z := by
  rcases nb3_trichotomy hc hnb with h | h | h
  · exact False.elim (hxy h)
  · exact h
  · exact False.elim (hyz h)

private lemma nb3_two_ne_forces_eq_12 {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hc : IsHomogeneousColoring G 2 c) {v x y z : V}
    (hnb : G.neighborFinset v = {x, y, z})
    (hxy : c x ≠ c y) (hxz : c x ≠ c z) : c y = c z := by
  rcases nb3_trichotomy hc hnb with h | h | h
  · exact False.elim (hxy h)
  · exact False.elim (hxz h)
  · exact h

/-- **Arbitrary-Arity Multi-Terminal Anti-Equality Theorem:**
Let `T : Set V` be any set of outer terminal vertices of `G`, and let `u ∈ T` and `v : V` satisfy
`u ≠ v` such that `u` is a degree-1 stub attached solely to an internal degree-3 vertex `s` with
`G.neighborFinset s = {x1, x2, u}` (`x1 ≠ u`, `x2 ≠ u`). Then any proper colouring `c : V → ℕ`
that is 2-homogeneous at every non-terminal vertex `w ∉ T` can be recoloured at `u` alone
(`∀ w ≠ u, c' w = c w`, leaving all other terminals in `T` fixed!) so as to remain proper,
remain 2-homogeneous at all `w ∉ T`, and satisfy `c' u ≠ c' v`. -/
theorem multi_terminal_no_forced_outer_pair_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Set V} {u v s x1 x2 : V}
    (huT : u ∈ T)
    (huv : u ≠ v) (hx1u : x1 ≠ u) (hx2u : x2 ≠ u)
    (hnb_u : G.neighborFinset u = {s})
    (hnb_s : G.neighborFinset s = {x1, x2, u})
    (c : V → ℕ)
    (hprop : ∀ a b, G.Adj a b → c a ≠ c b)
    (h2hom : ∀ w, w ∉ T → ((G.neighborFinset w).image c).card = 2) :
    ∃ c' : V → ℕ,
      (∀ w, w ≠ u → c' w = c w) ∧
      (∀ w ∈ T, w ≠ u → c' w = c w) ∧
      (∀ a b, G.Adj a b → c' a ≠ c' b) ∧
      (∀ w, w ∉ T → ((G.neighborFinset w).image c').card = 2) ∧
      c' u ≠ c' v := by
  have hsx1 : G.Adj s x1 := by
    rw [← SimpleGraph.mem_neighborFinset, hnb_s]; simp
  have hsx2 : G.Adj s x2 := by
    rw [← SimpleGraph.mem_neighborFinset, hnb_s]; simp
  have hcx1_ne_s : c x1 ≠ c s := (hprop s x1 hsx1).symm
  have hcx2_ne_s : c x2 ≠ c s := (hprop s x2 hsx2).symm
  have hchoice : ∃ k : ℕ, k ≠ c s ∧ k ≠ c v ∧ ({c x1, c x2, k} : Finset ℕ).card = 2 := by
    by_cases h12 : c x1 = c x2
    · refine ⟨max (max (c s) (c x1)) (c v) + 1, by omega, by omega, ?_⟩
      have hkx1 : c x1 ≠ max (max (c s) (c x1)) (c v) + 1 := by omega
      rw [← h12]
      have hset : ({c x1, c x1, max (max (c s) (c x1)) (c v) + 1} : Finset ℕ) =
          {c x1, max (max (c s) (c x1)) (c v) + 1} := by ext y; simp
      rw [hset, Finset.card_pair hkx1]
    · by_cases hv1 : c x1 = c v
      · refine ⟨c x2, hcx2_ne_s, fun h2v => h12 (hv1.trans h2v.symm), ?_⟩
        have hset : ({c x1, c x2, c x2} : Finset ℕ) = {c x1, c x2} := by ext y; simp
        rw [hset, Finset.card_pair h12]
      · refine ⟨c x1, hcx1_ne_s, hv1, ?_⟩
        have hset : ({c x1, c x2, c x1} : Finset ℕ) = {c x1, c x2} := by ext y; simp [or_comm]
        rw [hset, Finset.card_pair h12]
  rcases hchoice with ⟨k, hks, hkv, hcard_k⟩
  refine ⟨Function.update c u k, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; exact Function.update_of_ne hw k c
  · intro w _ hw; exact Function.update_of_ne hw k c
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
  · intro w hwT
    have hwu : w ≠ u := fun h => hwT (h ▸ huT)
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
      exact h2hom w hwT
  · simp [Function.update_self, Function.update_of_ne huv.symm, hkv]

/-- **Localized `Prism3-(tri)` Subgadget Forcing Theorem:**
Requires properness on the edges of the `Prism3-(tri)` block `{a, b, c0, d, e, f}` (and its two
outgoing legs `a ~ u`, `b ~ v`) and 2-homogeneity ONLY at the `6` internal prism vertices
`{a, b, c0, d, e, f}` — placing zero degree or homogeneity constraints on `u`, `v`, or the rest
of `G`. Forces `c u ≠ c v ∧ c a ≠ c b`. -/
theorem local_prism3_subgadget_neq {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α}
    (hprop : ∀ x y, G.Adj x y → c x ≠ c y)
    {a b c0 d e f u v : V}
    (hnb_d : G.neighborFinset d = {e, f, a})
    (hnb_e : G.neighborFinset e = {d, f, b})
    (hnb_f : G.neighborFinset f = {d, e, c0})
    (hnb_c0 : G.neighborFinset c0 = {a, b, f})
    (hnb_a : G.neighborFinset a = {c0, d, u})
    (hnb_b : G.neighborFinset b = {c0, e, v})
    (h2_d : ((G.neighborFinset d).image c).card = 2)
    (h2_e : ((G.neighborFinset e).image c).card = 2)
    (h2_f : ((G.neighborFinset f).image c).card = 2)
    (h2_c0 : ((G.neighborFinset c0).image c).card = 2)
    (h2_a : ((G.neighborFinset a).image c).card = 2)
    (h2_b : ((G.neighborFinset b).image c).card = 2)
    (hde : G.Adj d e) (hdf : G.Adj d f) (hef : G.Adj e f)
    (hac0 : G.Adj a c0) (hbc0 : G.Adj b c0)
    (hau : G.Adj a u) (hbv : G.Adj b v) :
    c u ≠ c v ∧ c a ≠ c b := by
  have hde_ne : c d ≠ c e := hprop d e hde
  have hdf_ne : c d ≠ c f := hprop d f hdf
  have hef_ne : c e ≠ c f := hprop e f hef
  have hac0_ne : c a ≠ c c0 := hprop a c0 hac0
  have hbc0_ne : c b ≠ c c0 := hprop b c0 hbc0
  have hau_ne : c a ≠ c u := hprop a u hau
  have hbv_ne : c b ≠ c v := hprop b v hbv
  have ha_mem : c a = c e ∨ c a = c f := by
    rcases local_nb3_trichotomy hnb_d h2_d with h | h | h
    · exact False.elim (hef_ne h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hb_mem : c b = c d ∨ c b = c f := by
    rcases local_nb3_trichotomy hnb_e h2_e with h | h | h
    · exact False.elim (hdf_ne h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hc0_mem : c c0 = c d ∨ c c0 = c e := by
    rcases local_nb3_trichotomy hnb_f h2_f with h | h | h
    · exact False.elim (hde_ne h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases hc0_mem with hc0d | hc0e
  · have hbf : c b = c f := by
      rcases hb_mem with hbd | hbf
      · exact False.elim (hbc0_ne (hbd.trans hc0d.symm))
      · exact hbf
    have hnb_c0' : G.neighborFinset c0 = {b, f, a} := by
      rw [hnb_c0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have haf_ne : c a ≠ c f := by
      simpa [hbf] using local_nb3_eq_forces_ne hnb_c0' h2_c0 hbf
    have hae : c a = c e := by
      rcases ha_mem with hae | haf
      · exact hae
      · exact False.elim (haf_ne haf)
    have hab_ne : c a ≠ c b := by rw [hae, hbf]; exact hef_ne
    have hud_ne : c u ≠ c d := by
      simpa [hc0d] using local_nb3_eq_forces_ne hnb_a h2_a hc0d
    have hue_ne : c u ≠ c e := by rw [← hae]; exact hau_ne.symm
    have hv_mem : c v = c d ∨ c v = c e := by
      have hc0e_ne : c c0 ≠ c e := by rw [hc0d]; exact hde_ne
      rcases local_nb3_trichotomy hnb_b h2_b with h | h | h
      · exact False.elim (hc0e_ne h)
      · exact Or.inl (h.symm.trans hc0d)
      · exact Or.inr h.symm
    have huv_ne : c u ≠ c v := by
      intro huv
      rcases hv_mem with hvd | hve
      · exact hud_ne (huv.trans hvd)
      · exact hue_ne (huv.trans hve)
    exact ⟨huv_ne, hab_ne⟩
  · have haf : c a = c f := by
      rcases ha_mem with hae | haf
      · exact False.elim (hac0_ne (hae.trans hc0e.symm))
      · exact haf
    have hnb_c0' : G.neighborFinset c0 = {a, f, b} := by
      rw [hnb_c0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hbf_ne : c b ≠ c f := by
      simpa [haf] using local_nb3_eq_forces_ne hnb_c0' h2_c0 haf
    have hbd : c b = c d := by
      rcases hb_mem with hbd | hbf
      · exact hbd
      · exact False.elim (hbf_ne hbf)
    have hab_ne : c a ≠ c b := by rw [haf, hbd]; exact hdf_ne.symm
    have hve_ne : c v ≠ c e := by
      simpa [hc0e] using local_nb3_eq_forces_ne hnb_b h2_b hc0e
    have hvd_ne : c v ≠ c d := by rw [← hbd]; exact hbv_ne.symm
    have hu_mem : c u = c e ∨ c u = c d := by
      have hc0d_ne : c c0 ≠ c d := by rw [hc0e]; exact hde_ne.symm
      rcases local_nb3_trichotomy hnb_a h2_a with h | h | h
      · exact False.elim (hc0d_ne h)
      · exact Or.inl (h.symm.trans hc0e)
      · exact Or.inr h.symm
    have huv_ne : c u ≠ c v := by
      intro huv
      rcases hu_mem with hue | hud
      · exact hve_ne (huv.symm.trans hue)
      · exact hvd_ne (huv.symm.trans hud)
    exact ⟨huv_ne, hab_ne⟩

/-- **Universal 3-Terminal `L21` Pairwise-Distinctness Propagator Theorem:**
In any supergraph `G` containing the 21-vertex 3-terminal subcubic core `L21 = G22 - w` (three
`Prism3-(tri)` blocks pairwise linking three hubs `x0, x1, x2`, where `x0, x1, x2` may carry
arbitrary outer connections into the rest of `G`), every proper colouring `c : V → α` that is
2-homogeneous on the `18` internal prism vertices universally forces
`c x0 ≠ c x1 ∧ c x0 ≠ c x2 ∧ c x1 ≠ c x2`. -/
theorem L21_three_terminal_hubs_pairwise_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → α} (hprop : ∀ x y, G.Adj x y → c x ≠ c y)
    {x0 x1 x2 : V}
    {a0 b0 c0 d0 e0 f0 : V}
    (h0_d : G.neighborFinset d0 = {e0, f0, a0}) (h0_e : G.neighborFinset e0 = {d0, f0, b0})
    (h0_f : G.neighborFinset f0 = {d0, e0, c0}) (h0_c : G.neighborFinset c0 = {a0, b0, f0})
    (h0_a : G.neighborFinset a0 = {c0, d0, x0}) (h0_b : G.neighborFinset b0 = {c0, e0, x1})
    (h2_d0 : ((G.neighborFinset d0).image c).card = 2)
    (h2_e0 : ((G.neighborFinset e0).image c).card = 2)
    (h2_f0 : ((G.neighborFinset f0).image c).card = 2)
    (h2_c0 : ((G.neighborFinset c0).image c).card = 2)
    (h2_a0 : ((G.neighborFinset a0).image c).card = 2)
    (h2_b0 : ((G.neighborFinset b0).image c).card = 2)
    (h0_de : G.Adj d0 e0) (h0_df : G.Adj d0 f0) (h0_ef : G.Adj e0 f0)
    (h0_ac : G.Adj a0 c0) (h0_bc : G.Adj b0 c0) (h0_au : G.Adj a0 x0) (h0_bv : G.Adj b0 x1)
    {a1 b1 c1 d1 e1 f1 : V}
    (h1_d : G.neighborFinset d1 = {e1, f1, a1}) (h1_e : G.neighborFinset e1 = {d1, f1, b1})
    (h1_f : G.neighborFinset f1 = {d1, e1, c1}) (h1_c : G.neighborFinset c1 = {a1, b1, f1})
    (h1_a : G.neighborFinset a1 = {c1, d1, x0}) (h1_b : G.neighborFinset b1 = {c1, e1, x2})
    (h2_d1 : ((G.neighborFinset d1).image c).card = 2)
    (h2_e1 : ((G.neighborFinset e1).image c).card = 2)
    (h2_f1 : ((G.neighborFinset f1).image c).card = 2)
    (h2_c1 : ((G.neighborFinset c1).image c).card = 2)
    (h2_a1 : ((G.neighborFinset a1).image c).card = 2)
    (h2_b1 : ((G.neighborFinset b1).image c).card = 2)
    (h1_de : G.Adj d1 e1) (h1_df : G.Adj d1 f1) (h1_ef : G.Adj e1 f1)
    (h1_ac : G.Adj a1 c1) (h1_bc : G.Adj b1 c1) (h1_au : G.Adj a1 x0) (h1_bv : G.Adj b1 x2)
    {a2 b2 c2 d2 e2 f2 : V}
    (h2_d : G.neighborFinset d2 = {e2, f2, a2}) (h2_e : G.neighborFinset e2 = {d2, f2, b2})
    (h2_f : G.neighborFinset f2 = {d2, e2, c2}) (h2_c : G.neighborFinset c2 = {a2, b2, f2})
    (h2_a : G.neighborFinset a2 = {c2, d2, x1}) (h2_b : G.neighborFinset b2 = {c2, e2, x2})
    (h2_d2 : ((G.neighborFinset d2).image c).card = 2)
    (h2_e2 : ((G.neighborFinset e2).image c).card = 2)
    (h2_f2 : ((G.neighborFinset f2).image c).card = 2)
    (h2_c2 : ((G.neighborFinset c2).image c).card = 2)
    (h2_a2 : ((G.neighborFinset a2).image c).card = 2)
    (h2_b2 : ((G.neighborFinset b2).image c).card = 2)
    (h2_de : G.Adj d2 e2) (h2_df : G.Adj d2 f2) (h2_ef : G.Adj e2 f2)
    (h2_ac : G.Adj a2 c2) (h2_bc : G.Adj b2 c2) (h2_au : G.Adj a2 x1) (h2_bv : G.Adj b2 x2) :
    c x0 ≠ c x1 ∧ c x0 ≠ c x2 ∧ c x1 ≠ c x2 :=
  ⟨(local_prism3_subgadget_neq hprop h0_d h0_e h0_f h0_c h0_a h0_b
      h2_d0 h2_e0 h2_f0 h2_c0 h2_a0 h2_b0
      h0_de h0_df h0_ef h0_ac h0_bc h0_au h0_bv).1,
   (local_prism3_subgadget_neq hprop h1_d h1_e h1_f h1_c h1_a h1_b
      h2_d1 h2_e1 h2_f1 h2_c1 h2_a1 h2_b1
      h1_de h1_df h1_ef h1_ac h1_bc h1_au h1_bv).1,
   (local_prism3_subgadget_neq hprop h2_d h2_e h2_f h2_c h2_a h2_b
      h2_d2 h2_e2 h2_f2 h2_c2 h2_a2 h2_b2
      h2_de h2_df h2_ef h2_ac h2_bc h2_au h2_bv).1⟩

end LocalAndMultiTerminalAlgebra

/-! ### Part 2: Isomorphism-Invariant Subgraph Counters & Girth Predicates -/

section SubgraphInvariants

/-- Number of ordered triangles `(a, b, c)` in a finite simple graph `G`. -/
def orderedTriangleCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ a : V, ∑ b : V, if G.Adj a b then ∑ c : V, if G.Adj b c ∧ G.Adj a c then 1 else 0 else 0

/-- Graph isomorphisms preserve `orderedTriangleCount`. -/
theorem orderedTriangleCount_iso_invariant {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    orderedTriangleCount G = orderedTriangleCount H := by
  unfold orderedTriangleCount
  rw [← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : G.Adj a b
  · have hHab : H.Adj (e.toEquiv a) (e.toEquiv b) := e.map_rel_iff.mpr hab
    rw [if_pos hab, if_pos hHab, ← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro c _
    have hbc : G.Adj b c ↔ H.Adj (e.toEquiv b) (e.toEquiv c) := e.map_rel_iff.symm
    have hac : G.Adj a c ↔ H.Adj (e.toEquiv a) (e.toEquiv c) := e.map_rel_iff.symm
    by_cases h : G.Adj b c ∧ G.Adj a c
    · rw [if_pos h, if_pos ⟨hbc.mp h.1, hac.mp h.2⟩]
    · rw [if_neg h, if_neg (fun hh => h ⟨hbc.mpr hh.1, hac.mpr hh.2⟩)]
  · have hHab : ¬ H.Adj (e.toEquiv a) (e.toEquiv b) := fun hh => hab (e.map_rel_iff.mp hh)
    rw [if_neg hab, if_neg hHab]

/-- `G` is diamond-free (`K₄ - e`-free as a subgraph) if no two distinct vertices `x ≠ y`
simultaneously form triangles on the same base edge `a ~ b`. -/
def IsDiamondFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b : V, G.Adj a b → ∀ x : V, G.Adj a x → G.Adj b x →
    ∀ y : V, x ≠ y → G.Adj a y → ¬ G.Adj b y

/-- `G` is 4-cycle-free if no four vertices `(a, b, c, d)` with `a ≠ c` and `b ≠ d` form a
closed 4-cycle `a ~ b ~ c ~ d ~ a`. -/
def IsFourCycleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b : V, G.Adj a b → ∀ c : V, a ≠ c → G.Adj b c →
    ∀ d : V, b ≠ d → G.Adj c d → ¬ G.Adj d a

/-- Short-circuited triangle-freeness criterion implying `G.CliqueFree 3`. -/
theorem cliqueFree_three_of_no_adj_triangle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (h : ∀ a b : V, G.Adj a b → ∀ c : V, G.Adj b c → ¬ G.Adj a c) :
    G.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
  have h1 : G.Adj a b := ht.1 (by simp) (by simp) hab
  have h2 : G.Adj b c := ht.1 (by simp) (by simp) hbc
  have h3 : G.Adj a c := ht.1 (by simp) (by simp) hac
  exact h a b h1 c h2 h3

end SubgraphInvariants

/-! ### Part 3: Pure-Kernel Graph Builders & Witness Checkers -/

section GraphBuilders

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

end GraphBuilders

/-! ### Part 4: The Three Pairwise Non-Isomorphic Order-10 Obstructions & Girth-5 `GP72` -/

section ConcreteObstructions

/-- Reference copy `G10a` (`Diamond + Prism3`, 3 triangles, non-diamond-free) on `Fin 10`,
used solely to certify pairwise non-isomorphism with the new diamond-free graphs `G10b` and
`G10c`. -/
private def adj_G10a_Ord : ℕ → ℕ → Bool
  | 0, 1 | 1, 2 | 1, 3 | 0, 3 | 2, 3
  | 0, 4 | 2, 5 | 4, 6 | 5, 6 | 4, 7 | 5, 8 | 6, 9 | 7, 8 | 7, 9 | 8, 9 => true
  | _, _ => false

def G10a : SimpleGraph (Fin 10) := graphOfOrdered adj_G10a_Ord

instance : DecidableRel G10a.Adj := instDecidableRelGraphOfOrdered adj_G10a_Ord

private def adj_G10b_Ord : ℕ → ℕ → Bool
  | 0, 4 | 0, 7 | 0, 8 | 1, 5 | 1, 6 | 1, 7 | 2, 5 | 2, 8 | 2, 9 | 3, 6 | 3, 8 | 3, 9 | 4, 7 | 4, 9 | 5, 6 => true
  | _, _ => false

def G10b : SimpleGraph (Fin 10) := graphOfOrdered adj_G10b_Ord

instance : DecidableRel G10b.Adj := instDecidableRelGraphOfOrdered adj_G10b_Ord

private def nbrs_G10b (v : Fin 10) : Fin 10 × Fin 10 × Fin 10 :=
  match v.val with
  | 0 => (4, 7, 8)
  | 1 => (5, 6, 7)
  | 2 => (5, 8, 9)
  | 3 => (6, 8, 9)
  | 4 => (0, 7, 9)
  | 5 => (1, 2, 6)
  | 6 => (1, 3, 5)
  | 7 => (0, 1, 4)
  | 8 => (0, 2, 3)
  | 9 => (2, 3, 4)
  | _ => (0, 0, 0)

private def connWit_G10b (v : Fin 10) : List (Fin 10) :=
  match v.val with
  | 0 => []
  | 1 => [7, 1]
  | 2 => [8, 2]
  | 3 => [8, 3]
  | 4 => [4]
  | 5 => [7, 1, 5]
  | 6 => [7, 1, 6]
  | 7 => [7]
  | 8 => [8]
  | 9 => [4, 9]
  | _ => []

private def altWit_G10b (u v : Fin 10) : List (Fin 10) :=
  match u.val, v.val with
  | 0, 4 => [7, 4]
  | 0, 7 => [4, 7]
  | 0, 8 => [4, 9, 2, 8]
  | 1, 5 => [6, 5]
  | 1, 6 => [5, 6]
  | 1, 7 => [5, 2, 8, 0, 7]
  | 2, 5 => [8, 3, 6, 5]
  | 2, 8 => [9, 3, 8]
  | 2, 9 => [8, 3, 9]
  | 3, 6 => [8, 2, 5, 6]
  | 3, 8 => [9, 2, 8]
  | 3, 9 => [8, 2, 9]
  | 4, 7 => [0, 7]
  | 4, 9 => [0, 8, 2, 9]
  | 5, 6 => [1, 6]
  | _, _ => []

theorem G10b_connected : G10b.Connected :=
  connected_of_witness G10b 0 connWit_G10b (by decide)

theorem G10b_regular : G10b.IsRegularOfDegree 3 :=
  regular_three_of_table G10b nbrs_G10b (by decide) (by decide)

theorem G10b_bridgeless : ∀ u v : Fin 10, G10b.Adj u v → ¬ G10b.IsBridge s(u, v) :=
  bridgeless_of_ordered_witness G10b altWit_G10b (by decide)

private def adj_G10c_Ord : ℕ → ℕ → Bool
  | 0, 4 | 0, 6 | 0, 7 | 1, 5 | 1, 7 | 1, 8 | 2, 5 | 2, 8 | 2, 9 | 3, 7 | 3, 8 | 3, 9 | 4, 6 | 4, 9 | 5, 6 => true
  | _, _ => false

def G10c : SimpleGraph (Fin 10) := graphOfOrdered adj_G10c_Ord

instance : DecidableRel G10c.Adj := instDecidableRelGraphOfOrdered adj_G10c_Ord

private def nbrs_G10c (v : Fin 10) : Fin 10 × Fin 10 × Fin 10 :=
  match v.val with
  | 0 => (4, 6, 7)
  | 1 => (5, 7, 8)
  | 2 => (5, 8, 9)
  | 3 => (7, 8, 9)
  | 4 => (0, 6, 9)
  | 5 => (1, 2, 6)
  | 6 => (0, 4, 5)
  | 7 => (0, 1, 3)
  | 8 => (1, 2, 3)
  | 9 => (2, 3, 4)
  | _ => (0, 0, 0)

private def connWit_G10c (v : Fin 10) : List (Fin 10) :=
  match v.val with
  | 0 => []
  | 1 => [7, 1]
  | 2 => [4, 9, 2]
  | 3 => [7, 3]
  | 4 => [4]
  | 5 => [6, 5]
  | 6 => [6]
  | 7 => [7]
  | 8 => [7, 1, 8]
  | 9 => [4, 9]
  | _ => []

private def altWit_G10c (u v : Fin 10) : List (Fin 10) :=
  match u.val, v.val with
  | 0, 4 => [6, 4]
  | 0, 6 => [4, 6]
  | 0, 7 => [4, 9, 3, 7]
  | 1, 5 => [8, 2, 5]
  | 1, 7 => [8, 3, 7]
  | 1, 8 => [5, 2, 8]
  | 2, 5 => [8, 1, 5]
  | 2, 8 => [5, 1, 8]
  | 2, 9 => [8, 3, 9]
  | 3, 7 => [8, 1, 7]
  | 3, 8 => [7, 1, 8]
  | 3, 9 => [8, 2, 9]
  | 4, 6 => [0, 6]
  | 4, 9 => [0, 7, 3, 9]
  | 5, 6 => [1, 7, 0, 6]
  | _, _ => []

theorem G10c_connected : G10c.Connected :=
  connected_of_witness G10c 0 connWit_G10c (by decide)

theorem G10c_regular : G10c.IsRegularOfDegree 3 :=
  regular_three_of_table G10c nbrs_G10c (by decide) (by decide)

theorem G10c_bridgeless : ∀ u v : Fin 10, G10c.Adj u v → ¬ G10c.IsBridge s(u, v) :=
  bridgeless_of_ordered_witness G10c altWit_G10c (by decide)

private def adj_GP72_Ord : ℕ → ℕ → Bool
  | 0, 1 | 0, 6 | 0, 7 | 1, 2 | 1, 8 | 2, 3 | 2, 9 | 3, 4 | 3, 10 | 4, 5 | 4, 11 | 5, 6 | 5, 12 | 6, 13 | 7, 9 | 7, 12 | 8, 10 | 8, 13 | 9, 11 | 10, 12 | 11, 13 => true
  | _, _ => false

def GP72 : SimpleGraph (Fin 14) := graphOfOrdered adj_GP72_Ord

instance : DecidableRel GP72.Adj := instDecidableRelGraphOfOrdered adj_GP72_Ord

private def nbrs_GP72 (v : Fin 14) : Fin 14 × Fin 14 × Fin 14 :=
  match v.val with
  | 0 => (1, 6, 7)
  | 1 => (0, 2, 8)
  | 2 => (1, 3, 9)
  | 3 => (2, 4, 10)
  | 4 => (3, 5, 11)
  | 5 => (4, 6, 12)
  | 6 => (0, 5, 13)
  | 7 => (0, 9, 12)
  | 8 => (1, 10, 13)
  | 9 => (2, 7, 11)
  | 10 => (3, 8, 12)
  | 11 => (4, 9, 13)
  | 12 => (5, 7, 10)
  | 13 => (6, 8, 11)
  | _ => (0, 0, 0)

private def connWit_GP72 (v : Fin 14) : List (Fin 14) :=
  match v.val with
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [1, 2, 3]
  | 4 => [6, 5, 4]
  | 5 => [6, 5]
  | 6 => [6]
  | 7 => [7]
  | 8 => [1, 8]
  | 9 => [7, 9]
  | 10 => [1, 8, 10]
  | 11 => [6, 13, 11]
  | 12 => [7, 12]
  | 13 => [6, 13]
  | _ => []

private def altWit_GP72 (u v : Fin 14) : List (Fin 14) :=
  match u.val, v.val with
  | 0, 1 => [6, 13, 8, 1]
  | 0, 6 => [1, 8, 13, 6]
  | 0, 7 => [1, 2, 9, 7]
  | 1, 2 => [0, 7, 9, 2]
  | 1, 8 => [0, 6, 13, 8]
  | 2, 3 => [1, 8, 10, 3]
  | 2, 9 => [1, 0, 7, 9]
  | 3, 4 => [2, 9, 11, 4]
  | 3, 10 => [2, 1, 8, 10]
  | 4, 5 => [3, 10, 12, 5]
  | 4, 11 => [3, 2, 9, 11]
  | 5, 6 => [4, 11, 13, 6]
  | 5, 12 => [4, 3, 10, 12]
  | 6, 13 => [0, 1, 8, 13]
  | 7, 9 => [0, 1, 2, 9]
  | 7, 12 => [0, 6, 5, 12]
  | 8, 10 => [1, 2, 3, 10]
  | 8, 13 => [1, 0, 6, 13]
  | 9, 11 => [2, 3, 4, 11]
  | 10, 12 => [3, 4, 5, 12]
  | 11, 13 => [4, 5, 6, 13]
  | _, _ => []

theorem GP72_connected : GP72.Connected :=
  connected_of_witness GP72 0 connWit_GP72 (by decide)

theorem GP72_regular : GP72.IsRegularOfDegree 3 :=
  regular_three_of_table GP72 nbrs_GP72 (by decide) (by decide)

theorem GP72_bridgeless : ∀ u v : Fin 14, GP72.Adj u v → ¬ GP72.IsBridge s(u, v) :=
  bridgeless_of_ordered_witness GP72 altWit_GP72 (by decide)

theorem G10b_no_2hom {α : Type*} [DecidableEq α] (c : Fin 10 → α) :
    ¬ IsHomogeneousColoring G10b 2 c := by
  intro hc
  have hnb_0 : G10b.neighborFinset 0 = {4, 7, 8} := neighborFinset_eq_triple G10b 0 4 7 8 (by decide)
  have hnb_1 : G10b.neighborFinset 1 = {5, 6, 7} := neighborFinset_eq_triple G10b 1 5 6 7 (by decide)
  have hnb_2 : G10b.neighborFinset 2 = {5, 8, 9} := neighborFinset_eq_triple G10b 2 5 8 9 (by decide)
  have hnb_3 : G10b.neighborFinset 3 = {6, 8, 9} := neighborFinset_eq_triple G10b 3 6 8 9 (by decide)
  have hnb_4 : G10b.neighborFinset 4 = {0, 7, 9} := neighborFinset_eq_triple G10b 4 0 7 9 (by decide)
  have hnb_5 : G10b.neighborFinset 5 = {1, 2, 6} := neighborFinset_eq_triple G10b 5 1 2 6 (by decide)
  have hnb_6 : G10b.neighborFinset 6 = {1, 3, 5} := neighborFinset_eq_triple G10b 6 1 3 5 (by decide)
  have hnb_7 : G10b.neighborFinset 7 = {0, 1, 4} := neighborFinset_eq_triple G10b 7 0 1 4 (by decide)
  have hnb_8 : G10b.neighborFinset 8 = {0, 2, 3} := neighborFinset_eq_triple G10b 8 0 2 3 (by decide)
  have hnb_9 : G10b.neighborFinset 9 = {2, 3, 4} := neighborFinset_eq_triple G10b 9 2 3 4 (by decide)
  have hadj_0_4 : c 0 ≠ c 4 := hc.1 0 4 (by decide)
  have hadj_0_7 : c 0 ≠ c 7 := hc.1 0 7 (by decide)
  have hadj_1_5 : c 1 ≠ c 5 := hc.1 1 5 (by decide)
  have hadj_1_6 : c 1 ≠ c 6 := hc.1 1 6 (by decide)
  have hadj_2_8 : c 2 ≠ c 8 := hc.1 2 8 (by decide)
  have hadj_2_9 : c 2 ≠ c 9 := hc.1 2 9 (by decide)
  have hadj_3_6 : c 3 ≠ c 6 := hc.1 3 6 (by decide)
  have hadj_3_8 : c 3 ≠ c 8 := hc.1 3 8 (by decide)
  have hadj_3_9 : c 3 ≠ c 9 := hc.1 3 9 (by decide)
  have hadj_4_7 : c 4 ≠ c 7 := hc.1 4 7 (by decide)
  have hadj_5_6 : c 5 ≠ c 6 := hc.1 5 6 (by decide)
  rcases nb3_trichotomy hc hnb_0 with hbr1 | hbr1 | hbr1
  · have heq2 : c 7 = c 4 := (hbr1).symm
    exact hadj_4_7 heq2.symm
  · have heq3 : c 8 = c 4 := (hbr1).symm
    have hneq4 : c 2 ≠ c 4 := fun h => hadj_2_8 (h.trans heq3.symm)
    have hneq5 : c 3 ≠ c 4 := fun h => hadj_3_8 (h.trans heq3.symm)
    have heq6 : c 3 = c 2 := ((nb3_two_ne_forces_eq_01 hc hnb_9 hneq4 hneq5)).symm
    have hneq7 : c 2 ≠ c 6 := fun h => hadj_3_6 (heq6.trans h)
    have heq8 : c 2 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_5 hadj_1_6 hneq7)).symm
    have heq9 : c 3 = c 1 := heq6.trans heq8
    have hneq10 : c 1 ≠ c 4 := fun h => hneq4 (heq8.trans h)
    have heq12 : c 1 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_7 hadj_0_4 hneq10)).symm
    have heq13 : c 2 = c 0 := heq8.trans heq12
    have heq14 : c 3 = c 0 := heq9.trans heq12
    exact (nb3_eq_forces_ne_0 hc hnb_8 heq13.symm) heq14
  · have heq19 : c 8 = c 7 := (hbr1).symm
    have hneq20 : c 2 ≠ c 7 := fun h => hadj_2_8 (h.trans heq19.symm)
    have hneq21 : c 3 ≠ c 7 := fun h => hadj_3_8 (h.trans heq19.symm)
    rcases nb3_trichotomy hc hnb_1 with hbr22 | hbr22 | hbr22
    · have heq23 : c 6 = c 5 := (hbr22).symm
      exact hadj_5_6 heq23.symm
    · have heq24 : c 7 = c 5 := (hbr22).symm
      have heq25 : c 8 = c 5 := heq19.trans heq24
      have hneq26 : c 0 ≠ c 5 := fun h => hadj_0_7 (h.trans heq24.symm)
      have hneq27 : c 3 ≠ c 5 := fun h => hneq21 (h.trans heq24.symm)
      have hneq29 : c 5 ≠ c 9 := fun h => ((nb3_eq_forces_ne_0 hc hnb_2 heq25.symm)) h.symm
      have heq30 : c 9 = c 6 := ((nb3_two_ne_forces_eq_02 hc hnb_3 (fun h => (Ne.symm hadj_5_6) (h.trans heq25)) (fun h => hneq29 (heq25.symm.trans h)))).symm
      have hneq31 : c 2 ≠ c 6 := fun h => hadj_2_9 (h.trans heq30.symm)
      have heq33 : c 6 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_4 (fun h => hneq26 (h.trans heq24)) (fun h => hadj_5_6 (heq24.symm.trans (h.trans heq30)))).trans heq30)).symm
      have hneq35 : c 0 ≠ c 1 := fun h => hadj_1_6 (h.symm.trans heq33.symm)
      have hneq36 : c 0 ≠ c 2 := fun h => hneq31 (h.symm.trans heq33.symm)
      have heq38 : c 2 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_5 (fun h => (Ne.symm hneq35) (h.trans heq33)) (fun h => (Ne.symm hneq36) (h.trans heq33)))).symm
      have heq39 : c 3 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_6 hadj_1_5 hneq27)).symm
      have heq40 : c 4 = c 1 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq35 hadj_0_4)).symm
      exact (nb3_eq_forces_ne_0 hc hnb_9 (heq38.trans heq39.symm)) (heq40.trans heq38.symm)
    · have heq42 : c 7 = c 6 := (hbr22).symm
      have heq43 : c 8 = c 6 := heq19.trans heq42
      have hneq44 : c 0 ≠ c 6 := fun h => hadj_0_7 (h.trans heq42.symm)
      have hneq45 : c 2 ≠ c 6 := fun h => hneq20 (h.trans heq42.symm)
      have hneq47 : c 6 ≠ c 9 := fun h => ((nb3_eq_forces_ne_0 hc hnb_3 heq43.symm)) h.symm
      have heq48 : c 9 = c 5 := ((nb3_two_ne_forces_eq_02 hc hnb_2 (fun h => hadj_5_6 (h.trans heq43)) (fun h => hneq47 (heq43.symm.trans h)))).symm
      have hneq49 : c 3 ≠ c 5 := fun h => hadj_3_9 (h.trans heq48.symm)
      have heq51 : c 5 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_4 (fun h => hneq44 (h.trans heq42)) (fun h => (Ne.symm hadj_5_6) (heq42.symm.trans (h.trans heq48)))).trans heq48)).symm
      have hneq53 : c 0 ≠ c 1 := fun h => hadj_1_5 (h.symm.trans heq51.symm)
      have hneq55 : c 0 ≠ c 3 := fun h => hneq49 (h.symm.trans heq51.symm)
      have heq56 : c 2 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_5 hadj_1_6 hneq45)).symm
      have heq57 : c 3 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => (Ne.symm hneq53) (h.trans heq51)) (fun h => (Ne.symm hneq55) (h.trans heq51)))).symm
      have heq58 : c 4 = c 1 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq53 hadj_0_4)).symm
      exact (nb3_eq_forces_ne_0 hc hnb_9 (heq56.trans heq57.symm)) (heq58.trans heq56.symm)

theorem G10c_no_2hom {α : Type*} [DecidableEq α] (c : Fin 10 → α) :
    ¬ IsHomogeneousColoring G10c 2 c := by
  intro hc
  have hnb_0 : G10c.neighborFinset 0 = {4, 6, 7} := neighborFinset_eq_triple G10c 0 4 6 7 (by decide)
  have hnb_1 : G10c.neighborFinset 1 = {5, 7, 8} := neighborFinset_eq_triple G10c 1 5 7 8 (by decide)
  have hnb_2 : G10c.neighborFinset 2 = {5, 8, 9} := neighborFinset_eq_triple G10c 2 5 8 9 (by decide)
  have hnb_3 : G10c.neighborFinset 3 = {7, 8, 9} := neighborFinset_eq_triple G10c 3 7 8 9 (by decide)
  have hnb_4 : G10c.neighborFinset 4 = {0, 6, 9} := neighborFinset_eq_triple G10c 4 0 6 9 (by decide)
  have hnb_5 : G10c.neighborFinset 5 = {1, 2, 6} := neighborFinset_eq_triple G10c 5 1 2 6 (by decide)
  have hnb_6 : G10c.neighborFinset 6 = {0, 4, 5} := neighborFinset_eq_triple G10c 6 0 4 5 (by decide)
  have hnb_7 : G10c.neighborFinset 7 = {0, 1, 3} := neighborFinset_eq_triple G10c 7 0 1 3 (by decide)
  have hnb_8 : G10c.neighborFinset 8 = {1, 2, 3} := neighborFinset_eq_triple G10c 8 1 2 3 (by decide)
  have hnb_9 : G10c.neighborFinset 9 = {2, 3, 4} := neighborFinset_eq_triple G10c 9 2 3 4 (by decide)
  have hadj_0_4 : c 0 ≠ c 4 := hc.1 0 4 (by decide)
  have hadj_0_6 : c 0 ≠ c 6 := hc.1 0 6 (by decide)
  have hadj_1_5 : c 1 ≠ c 5 := hc.1 1 5 (by decide)
  have hadj_1_7 : c 1 ≠ c 7 := hc.1 1 7 (by decide)
  have hadj_1_8 : c 1 ≠ c 8 := hc.1 1 8 (by decide)
  have hadj_2_5 : c 2 ≠ c 5 := hc.1 2 5 (by decide)
  have hadj_2_8 : c 2 ≠ c 8 := hc.1 2 8 (by decide)
  have hadj_2_9 : c 2 ≠ c 9 := hc.1 2 9 (by decide)
  have hadj_3_7 : c 3 ≠ c 7 := hc.1 3 7 (by decide)
  have hadj_3_8 : c 3 ≠ c 8 := hc.1 3 8 (by decide)
  have hadj_3_9 : c 3 ≠ c 9 := hc.1 3 9 (by decide)
  have hadj_4_6 : c 4 ≠ c 6 := hc.1 4 6 (by decide)
  have hadj_4_9 : c 4 ≠ c 9 := hc.1 4 9 (by decide)
  have hadj_5_6 : c 5 ≠ c 6 := hc.1 5 6 (by decide)
  rcases nb3_trichotomy hc hnb_0 with hbr1 | hbr1 | hbr1
  · have heq2 : c 6 = c 4 := (hbr1).symm
    exact hadj_4_6 heq2.symm
  · have heq3 : c 7 = c 4 := (hbr1).symm
    have hneq4 : c 1 ≠ c 4 := fun h => hadj_1_7 (h.trans heq3.symm)
    have hneq5 : c 3 ≠ c 4 := fun h => hadj_3_7 (h.trans heq3.symm)
    rcases nb3_trichotomy hc hnb_3 with hbr6 | hbr6 | hbr6
    · have heq7 : c 8 = c 4 := ((heq3.symm.trans hbr6)).symm
      have hneq8 : c 2 ≠ c 4 := fun h => hadj_2_8 (h.trans heq7.symm)
      have hneq9 : c 4 ≠ c 5 := fun h => ((nb3_eq_forces_ne_2 hc hnb_1 (heq3.trans heq7.symm))) (h.symm.trans heq3.symm)
      have heq10 : c 9 = c 5 := ((nb3_two_ne_forces_eq_02 hc hnb_2 (fun h => (Ne.symm hneq9) (h.trans heq7)) (fun h => hadj_4_9 (heq7.symm.trans h)))).symm
      have hneq11 : c 3 ≠ c 5 := fun h => hadj_3_9 (h.trans heq10.symm)
      have heq13 : c 5 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_4 hadj_0_6 (fun h => (Ne.symm hadj_5_6) (h.trans heq10))).trans heq10)).symm
      have hneq15 : c 0 ≠ c 1 := fun h => hadj_1_5 (h.symm.trans heq13.symm)
      have hneq17 : c 0 ≠ c 3 := fun h => hneq11 (h.symm.trans heq13.symm)
      have heq18 : c 3 = c 1 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq15 hneq17)).symm
      have hneq19 : c 1 ≠ c 2 := fun h => ((nb3_eq_forces_ne_1 hc hnb_8 heq18.symm)) h.symm
      exact nb3_not_all_ne hc hnb_9 (fun h => (Ne.symm hneq19) (h.trans heq18)) hneq8 (fun h => hneq4 (heq18.symm.trans h))
    · have heq20 : c 9 = c 4 := ((heq3.symm.trans hbr6)).symm
      exact hadj_4_9 heq20.symm
    · have heq21 : c 9 = c 8 := (hbr6).symm
      have hneq22 : c 4 ≠ c 8 := fun h => hadj_4_9 (h.trans heq21.symm)
      have hneq23 : c 5 ≠ c 8 := fun h => ((nb3_eq_forces_ne_2 hc hnb_2 heq21.symm)) h
      have heq24 : c 5 = c 4 := ((nb3_two_ne_forces_eq_01 hc hnb_1 hneq23 (fun h => hneq22 (heq3.symm.trans h))).trans heq3)
      have hneq26 : c 2 ≠ c 4 := fun h => hadj_2_5 (h.trans heq24.symm)
      have heq27 : c 3 = c 2 := ((nb3_two_ne_forces_eq_01 hc hnb_9 hneq26 hneq5)).symm
      have hneq28 : c 1 ≠ c 2 := fun h => ((nb3_eq_forces_ne_2 hc hnb_8 heq27.symm)) h
      rcases nb3_trichotomy hc hnb_5 with hbr29 | hbr29 | hbr29
      · have heq30 : c 2 = c 1 := (hbr29).symm
        exact hneq28 heq30.symm
      · have heq31 : c 6 = c 1 := (hbr29).symm
        have hneq32 : c 0 ≠ c 1 := fun h => hadj_0_6 (h.trans heq31.symm)
        have heq33 : c 8 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_4 (fun h => hneq32 (h.trans heq31)) (fun h => hadj_1_8 (heq31.symm.trans (h.trans heq21)))).trans heq21)).symm
        have hneq35 : c 0 ≠ c 2 := fun h => hadj_2_8 (h.symm.trans heq33.symm)
        exact nb3_not_all_ne hc hnb_7 hneq32 (fun h => hneq35 (h.trans heq27)) (fun h => hneq28 (h.trans heq27))
      · have heq36 : c 6 = c 2 := (hbr29).symm
        have hneq37 : c 0 ≠ c 2 := fun h => hadj_0_6 (h.trans heq36.symm)
        have heq38 : c 8 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_4 (fun h => hneq37 (h.trans heq36)) (fun h => hadj_2_8 (heq36.symm.trans (h.trans heq21)))).trans heq21)).symm
        have hneq40 : c 0 ≠ c 1 := fun h => hadj_1_8 (h.symm.trans heq38.symm)
        exact nb3_not_all_ne hc hnb_7 hneq40 (fun h => hneq37 (h.trans heq27)) (fun h => hneq28 (h.trans heq27))
  · have heq41 : c 7 = c 6 := (hbr1).symm
    have hneq42 : c 1 ≠ c 6 := fun h => hadj_1_7 (h.trans heq41.symm)
    rcases nb3_trichotomy hc hnb_1 with hbr44 | hbr44 | hbr44
    · have heq45 : c 6 = c 5 := ((hbr44.trans heq41)).symm
      exact hadj_5_6 heq45.symm
    · have heq46 : c 8 = c 5 := (hbr44).symm
      have hneq47 : c 3 ≠ c 5 := fun h => hadj_3_8 (h.trans heq46.symm)
      have hneq48 : c 5 ≠ c 9 := fun h => ((nb3_eq_forces_ne_0 hc hnb_2 heq46.symm)) h.symm
      have heq49 : c 9 = c 6 := ((heq41.symm.trans (nb3_two_ne_forces_eq_02 hc hnb_3 (fun h => (Ne.symm hadj_5_6) (heq41.symm.trans (h.trans heq46))) (fun h => hneq48 (heq46.symm.trans h))))).symm
      have hneq50 : c 2 ≠ c 6 := fun h => hadj_2_9 (h.trans heq49.symm)
      have heq51 : c 2 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_5 hneq42 hneq50)).symm
      have hneq52 : c 1 ≠ c 3 := fun h => ((nb3_eq_forces_ne_0 hc hnb_8 heq51.symm)) h.symm
      rcases nb3_trichotomy hc hnb_7 with hbr53 | hbr53 | hbr53
      · have heq54 : c 1 = c 0 := (hbr53).symm
        have heq55 : c 2 = c 0 := heq51.trans heq54
        have hneq56 : c 0 ≠ c 5 := fun h => hadj_1_5 (heq54.trans h)
        have hneq57 : c 0 ≠ c 3 := fun h => hneq52 (heq54.trans h)
        have heq58 : c 5 = c 4 := ((nb3_two_ne_forces_eq_12 hc hnb_6 hadj_0_4 hneq56)).symm
        have hneq60 : c 3 ≠ c 4 := fun h => hneq47 (h.trans heq58.symm)
        exact nb3_not_all_ne hc hnb_9 (fun h => hneq57 (heq55.symm.trans h)) (fun h => hadj_0_4 (heq55.symm.trans h)) hneq60
      · have heq61 : c 3 = c 0 := (hbr53).symm
        have hneq62 : c 0 ≠ c 5 := fun h => hneq47 (heq61.trans h)
        have hneq63 : c 0 ≠ c 1 := fun h => hneq52 (h.symm.trans heq61.symm)
        have heq64 : c 5 = c 4 := ((nb3_two_ne_forces_eq_12 hc hnb_6 hadj_0_4 hneq62)).symm
        have hneq66 : c 1 ≠ c 4 := fun h => hadj_1_5 (h.trans heq64.symm)
        exact nb3_not_all_ne hc hnb_9 (fun h => (Ne.symm hneq63) (heq51.symm.trans (h.trans heq61))) (fun h => hneq66 (heq51.symm.trans h)) (fun h => hadj_0_4 (heq61.symm.trans h))
      · have heq67 : c 3 = c 1 := (hbr53).symm
        exact hneq52 heq67.symm
    · have heq68 : c 8 = c 6 := ((heq41.symm.trans hbr44)).symm
      have hneq69 : c 2 ≠ c 6 := fun h => hadj_2_8 (h.trans heq68.symm)
      have hneq70 : c 6 ≠ c 9 := fun h => ((nb3_eq_forces_ne_0 hc hnb_3 (heq41.trans heq68.symm))) (h.symm.trans heq41.symm)
      have heq71 : c 9 = c 5 := ((nb3_two_ne_forces_eq_02 hc hnb_2 (fun h => hadj_5_6 (h.trans heq68)) (fun h => hneq70 (heq68.symm.trans h)))).symm
      have hneq72 : c 3 ≠ c 5 := fun h => hadj_3_9 (h.trans heq71.symm)
      have heq74 : c 5 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_4 hadj_0_6 (fun h => (Ne.symm hadj_5_6) (h.trans heq71))).trans heq71)).symm
      have hneq76 : c 0 ≠ c 1 := fun h => hadj_1_5 (h.symm.trans heq74.symm)
      have hneq78 : c 0 ≠ c 3 := fun h => hneq72 (h.symm.trans heq74.symm)
      have heq79 : c 2 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_5 hneq42 hneq69)).symm
      have heq80 : c 3 = c 1 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq76 hneq78)).symm
      exact (nb3_eq_forces_ne_0 hc hnb_8 heq79.symm) heq80

theorem GP72_no_2hom {α : Type*} [DecidableEq α] (c : Fin 14 → α) :
    ¬ IsHomogeneousColoring GP72 2 c := by
  intro hc
  have hnb_0 : GP72.neighborFinset 0 = {1, 6, 7} := neighborFinset_eq_triple GP72 0 1 6 7 (by decide)
  have hnb_1 : GP72.neighborFinset 1 = {0, 2, 8} := neighborFinset_eq_triple GP72 1 0 2 8 (by decide)
  have hnb_2 : GP72.neighborFinset 2 = {1, 3, 9} := neighborFinset_eq_triple GP72 2 1 3 9 (by decide)
  have hnb_3 : GP72.neighborFinset 3 = {2, 4, 10} := neighborFinset_eq_triple GP72 3 2 4 10 (by decide)
  have hnb_4 : GP72.neighborFinset 4 = {3, 5, 11} := neighborFinset_eq_triple GP72 4 3 5 11 (by decide)
  have hnb_5 : GP72.neighborFinset 5 = {4, 6, 12} := neighborFinset_eq_triple GP72 5 4 6 12 (by decide)
  have hnb_6 : GP72.neighborFinset 6 = {0, 5, 13} := neighborFinset_eq_triple GP72 6 0 5 13 (by decide)
  have hnb_7 : GP72.neighborFinset 7 = {0, 9, 12} := neighborFinset_eq_triple GP72 7 0 9 12 (by decide)
  have hnb_8 : GP72.neighborFinset 8 = {1, 10, 13} := neighborFinset_eq_triple GP72 8 1 10 13 (by decide)
  have hnb_9 : GP72.neighborFinset 9 = {2, 7, 11} := neighborFinset_eq_triple GP72 9 2 7 11 (by decide)
  have hnb_10 : GP72.neighborFinset 10 = {3, 8, 12} := neighborFinset_eq_triple GP72 10 3 8 12 (by decide)
  have hnb_11 : GP72.neighborFinset 11 = {4, 9, 13} := neighborFinset_eq_triple GP72 11 4 9 13 (by decide)
  have hnb_12 : GP72.neighborFinset 12 = {5, 7, 10} := neighborFinset_eq_triple GP72 12 5 7 10 (by decide)
  have hnb_13 : GP72.neighborFinset 13 = {6, 8, 11} := neighborFinset_eq_triple GP72 13 6 8 11 (by decide)
  have hadj_0_1 : c 0 ≠ c 1 := hc.1 0 1 (by decide)
  have hadj_0_6 : c 0 ≠ c 6 := hc.1 0 6 (by decide)
  have hadj_0_7 : c 0 ≠ c 7 := hc.1 0 7 (by decide)
  have hadj_1_2 : c 1 ≠ c 2 := hc.1 1 2 (by decide)
  have hadj_1_8 : c 1 ≠ c 8 := hc.1 1 8 (by decide)
  have hadj_2_3 : c 2 ≠ c 3 := hc.1 2 3 (by decide)
  have hadj_2_9 : c 2 ≠ c 9 := hc.1 2 9 (by decide)
  have hadj_3_4 : c 3 ≠ c 4 := hc.1 3 4 (by decide)
  have hadj_3_10 : c 3 ≠ c 10 := hc.1 3 10 (by decide)
  have hadj_4_5 : c 4 ≠ c 5 := hc.1 4 5 (by decide)
  have hadj_4_11 : c 4 ≠ c 11 := hc.1 4 11 (by decide)
  have hadj_5_6 : c 5 ≠ c 6 := hc.1 5 6 (by decide)
  have hadj_5_12 : c 5 ≠ c 12 := hc.1 5 12 (by decide)
  have hadj_6_13 : c 6 ≠ c 13 := hc.1 6 13 (by decide)
  have hadj_7_9 : c 7 ≠ c 9 := hc.1 7 9 (by decide)
  have hadj_7_12 : c 7 ≠ c 12 := hc.1 7 12 (by decide)
  have hadj_8_10 : c 8 ≠ c 10 := hc.1 8 10 (by decide)
  have hadj_8_13 : c 8 ≠ c 13 := hc.1 8 13 (by decide)
  have hadj_9_11 : c 9 ≠ c 11 := hc.1 9 11 (by decide)
  have hadj_10_12 : c 10 ≠ c 12 := hc.1 10 12 (by decide)
  have hadj_11_13 : c 11 ≠ c 13 := hc.1 11 13 (by decide)
  rcases nb3_trichotomy hc hnb_0 with hbr1 | hbr1 | hbr1
  · have heq2 : c 6 = c 1 := (hbr1).symm
    have hneq3 : c 1 ≠ c 5 := fun h => hadj_5_6 (h.symm.trans heq2.symm)
    have hneq4 : c 1 ≠ c 13 := fun h => hadj_6_13 (heq2.trans h)
    have hneq5 : c 1 ≠ c 7 := fun h => ((nb3_eq_forces_ne_0 hc hnb_0 heq2.symm)) h.symm
    rcases nb3_trichotomy hc hnb_8 with hbr6 | hbr6 | hbr6
    · have heq7 : c 10 = c 1 := (hbr6).symm
      have hneq8 : c 1 ≠ c 3 := fun h => hadj_3_10 (h.symm.trans heq7.symm)
      have hneq9 : c 1 ≠ c 12 := fun h => hadj_10_12 (heq7.trans h)
      have heq10 : c 7 = c 5 := ((nb3_two_ne_forces_eq_01 hc hnb_12 (fun h => (Ne.symm hneq3) (h.trans heq7)) (fun h => (Ne.symm hneq5) (h.trans heq7)))).symm
      have hneq11 : c 0 ≠ c 5 := fun h => hadj_0_7 (h.trans heq10.symm)
      have hneq12 : c 5 ≠ c 9 := fun h => hadj_7_9 (heq10.trans h)
      rcases nb3_trichotomy hc hnb_2 with hbr13 | hbr13 | hbr13
      · have heq14 : c 3 = c 1 := (hbr13).symm
        exact hneq8 heq14.symm
      · have heq15 : c 9 = c 1 := (hbr13).symm
        have hneq16 : c 1 ≠ c 11 := fun h => hadj_9_11 (heq15.trans h)
        have heq17 : c 12 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_7 (fun h => hadj_0_1 (h.trans heq15)) (fun h => hneq9 (heq15.symm.trans h)))).symm
        have heq18 : c 11 = c 8 := ((nb3_two_ne_forces_eq_12 hc hnb_13 (fun h => hadj_1_8 (heq2.symm.trans h)) (fun h => hneq16 (heq2.symm.trans h)))).symm
        have hneq19 : c 4 ≠ c 8 := fun h => hadj_4_11 (h.trans heq18.symm)
        rcases nb3_trichotomy hc hnb_3 with hbr20 | hbr20 | hbr20
        · have heq21 : c 4 = c 2 := (hbr20).symm
          have hneq23 : c 2 ≠ c 8 := fun h => hneq19 (heq21.trans h)
          have heq24 : c 2 = c 0 := (heq21.symm.trans ((nb3_two_ne_forces_eq_02 hc hnb_5 (fun h => (Ne.symm hadj_1_2) (heq21.symm.trans (h.trans heq2))) (fun h => (Ne.symm hadj_0_1) (heq2.symm.trans (h.trans heq17)))).trans heq17))
          have hneq26 : c 0 ≠ c 3 := fun h => hadj_2_3 (heq24.trans h)
          have hneq27 : c 0 ≠ c 8 := fun h => hneq23 (heq24.trans h)
          have heq28 : c 8 = c 5 := ((heq10.symm.trans ((nb3_two_ne_forces_eq_12 hc hnb_9 (fun h => hneq11 (heq24.symm.trans (h.trans heq10))) (fun h => hneq27 (heq24.symm.trans (h.trans heq18)))).trans heq18))).symm
          have heq29 : c 11 = c 5 := heq18.trans heq28
          have hneq32 : c 3 ≠ c 5 := fun h => ((nb3_eq_forces_ne_2 hc hnb_4 heq29.symm)) h
          exact nb3_not_all_ne hc hnb_10 (fun h => hneq32 (h.trans heq28)) (fun h => (Ne.symm hneq26) (h.trans heq17)) (fun h => (Ne.symm hneq11) (heq28.symm.trans (h.trans heq17)))
        · have heq34 : c 2 = c 1 := (hbr20.trans heq7)
          exact hadj_1_2 heq34.symm
        · rcases nb3_trichotomy hc hnb_6 with hbr38 | hbr38 | hbr38
          · have heq39 : c 5 = c 0 := (hbr38).symm
            exact hneq11 heq39.symm
          · have heq40 : c 13 = c 0 := (hbr38).symm
            have hneq41 : c 0 ≠ c 8 := fun h => hadj_8_13 (h.symm.trans heq40.symm)
            rcases nb3_trichotomy hc hnb_1 with hbr42 | hbr42 | hbr42
            · have heq43 : c 2 = c 0 := (hbr42).symm
              have hneq44 : c 0 ≠ c 3 := fun h => hadj_2_3 (heq43.trans h)
              have heq45 : c 8 = c 5 := ((heq10.symm.trans ((nb3_two_ne_forces_eq_12 hc hnb_9 (fun h => hneq11 (heq43.symm.trans (h.trans heq10))) (fun h => hneq41 (heq43.symm.trans (h.trans heq18)))).trans heq18))).symm
              have heq46 : c 11 = c 5 := heq18.trans heq45
              have hneq48 : c 3 ≠ c 5 := fun h => ((nb3_eq_forces_ne_2 hc hnb_4 heq46.symm)) h
              exact nb3_not_all_ne hc hnb_10 (fun h => hneq48 (h.trans heq45)) (fun h => (Ne.symm hneq44) (h.trans heq17)) (fun h => (Ne.symm hneq11) (heq45.symm.trans (h.trans heq17)))
            · have heq49 : c 8 = c 0 := (hbr42).symm
              exact hneq41 heq49.symm
            · have heq50 : c 8 = c 2 := (hbr42).symm
              have heq51 : c 11 = c 2 := heq18.trans heq50
              have hneq52 : c 0 ≠ c 2 := fun h => hneq41 (h.trans heq50.symm)
              have hneq53 : c 2 ≠ c 5 := fun h => ((nb3_eq_forces_ne_1 hc hnb_9 heq51.symm)) (heq10.trans h.symm)
              have heq54 : c 5 = c 3 := ((nb3_two_ne_forces_eq_01 hc hnb_4 (fun h => (Ne.symm hadj_2_3) (h.trans heq51)) (fun h => (Ne.symm hneq53) (h.trans heq51)))).symm
              have hneq56 : c 0 ≠ c 3 := fun h => hneq11 (h.trans heq54.symm)
              exact nb3_not_all_ne hc hnb_10 (fun h => (Ne.symm hadj_2_3) (h.trans heq50)) (fun h => (Ne.symm hneq56) (h.trans heq17)) (fun h => (Ne.symm hneq52) (heq50.symm.trans (h.trans heq17)))
          · have heq57 : c 13 = c 5 := (hbr38).symm
            have hneq58 : c 5 ≠ c 8 := fun h => hadj_8_13 (h.symm.trans heq57.symm)
            rcases nb3_trichotomy hc hnb_4 with hbr59 | hbr59 | hbr59
            · have heq60 : c 5 = c 3 := (hbr59).symm
              have heq61 : c 7 = c 3 := heq10.trans heq60
              have hneq63 : c 0 ≠ c 3 := fun h => hneq11 (h.trans heq60.symm)
              have hneq64 : c 3 ≠ c 8 := fun h => hneq58 (heq60.trans h)
              have heq65 : c 8 = c 2 := (((nb3_two_ne_forces_eq_02 hc hnb_9 (fun h => hadj_2_3 (h.trans heq61)) (fun h => hneq64 (heq61.symm.trans (h.trans heq18)))).trans heq18)).symm
              have hneq67 : c 0 ≠ c 2 := fun h => ((nb3_eq_forces_ne_2 hc hnb_1 heq65.symm)) h
              exact nb3_not_all_ne hc hnb_10 (fun h => (Ne.symm hadj_2_3) (h.trans heq65)) (fun h => (Ne.symm hneq63) (h.trans heq17)) (fun h => (Ne.symm hneq67) (heq65.symm.trans (h.trans heq17)))
            · have heq68 : c 8 = c 3 := ((hbr59.trans heq18)).symm
              have heq69 : c 11 = c 3 := heq18.trans heq68
              have hneq71 : c 3 ≠ c 5 := fun h => hneq58 (h.symm.trans heq68.symm)
              have heq72 : c 5 = c 2 := (((nb3_two_ne_forces_eq_01 hc hnb_9 (fun h => hadj_2_3 (h.trans heq69)) (fun h => (Ne.symm hneq71) (heq10.symm.trans (h.trans heq69)))).trans heq10)).symm
              have hneq75 : c 0 ≠ c 2 := fun h => hneq11 (h.trans heq72.symm)
              have heq76 : c 3 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_1 hneq75 (fun h => hadj_2_3 (h.trans heq68))).trans heq68)).symm
              have heq77 : c 8 = c 0 := heq68.trans heq76
              exact (nb3_eq_forces_ne_0 hc hnb_10 (heq76.trans heq77.symm)) (heq17.trans heq76.symm)
            · have heq79 : c 8 = c 5 := ((hbr59.trans heq18)).symm
              exact hneq58 heq79.symm
      · have heq80 : c 9 = c 3 := (hbr13).symm
        have hneq81 : c 3 ≠ c 5 := fun h => hneq12 (h.symm.trans heq80.symm)
        have hneq82 : c 3 ≠ c 11 := fun h => hadj_9_11 (heq80.trans h)
        have heq83 : c 11 = c 5 := ((nb3_two_ne_forces_eq_12 hc hnb_4 hneq81 hneq82)).symm
        have hneq84 : c 5 ≠ c 13 := fun h => hadj_11_13 (heq83.trans h)
        have heq85 : c 13 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_6 hneq11 hneq84)).symm
        have hneq87 : c 2 ≠ c 5 := fun h => ((nb3_eq_forces_ne_2 hc hnb_9 (heq10.trans heq83.symm))) (h.trans heq10.symm)
        have heq88 : c 8 = c 5 := ((nb3_two_ne_forces_eq_12 hc hnb_13 (fun h => hadj_1_8 (heq2.symm.trans h)) (fun h => hneq3 (heq2.symm.trans (h.trans heq83)))).trans heq83)
        have heq90 : c 2 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_1 (fun h => hneq11 (h.trans heq88)) (fun h => hneq87 (h.trans heq88)))).symm
        have hneq91 : c 0 ≠ c 3 := fun h => hadj_2_3 (heq90.trans h)
        have heq92 : c 12 = c 3 := ((nb3_two_ne_forces_eq_02 hc hnb_10 (fun h => hneq81 (h.trans heq88)) (fun h => hadj_5_12 (heq88.symm.trans h)))).symm
        have heq94 : c 4 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_5 (fun h => (Ne.symm hadj_3_4) (h.trans heq92)) (fun h => hneq8 (heq2.symm.trans (h.trans heq92)))).trans heq2)
        have hneq95 : c 1 ≠ c 3 := fun h => hadj_3_4 (h.symm.trans heq94.symm)
        exact nb3_not_all_ne hc hnb_11 (fun h => hneq95 (heq94.symm.trans (h.trans heq80))) (fun h => (Ne.symm hadj_0_1) (heq94.symm.trans (h.trans heq85))) (fun h => (Ne.symm hneq91) (heq80.symm.trans (h.trans heq85)))
    · have heq96 : c 13 = c 1 := (hbr6).symm
      exact hneq4 heq96.symm
    · have heq97 : c 13 = c 10 := (hbr6).symm
      have hneq98 : c 1 ≠ c 10 := fun h => hneq4 (h.trans heq97.symm)
      rcases nb3_trichotomy hc hnb_13 with hbr100 | hbr100 | hbr100
      · have heq101 : c 8 = c 1 := ((heq2.symm.trans hbr100)).symm
        exact hadj_1_8 heq101.symm
      · have heq102 : c 11 = c 1 := ((heq2.symm.trans hbr100)).symm
        have hneq103 : c 1 ≠ c 4 := fun h => hadj_4_11 (h.symm.trans heq102.symm)
        have hneq104 : c 1 ≠ c 9 := fun h => hadj_9_11 (h.symm.trans heq102.symm)
        have heq105 : c 7 = c 2 := ((nb3_two_ne_forces_eq_01 hc hnb_9 (fun h => (Ne.symm hadj_1_2) (h.trans heq102)) (fun h => (Ne.symm hneq5) (h.trans heq102)))).symm
        have hneq106 : c 0 ≠ c 2 := fun h => hadj_0_7 (h.trans heq105.symm)
        have hneq107 : c 2 ≠ c 12 := fun h => hadj_7_12 (heq105.trans h)
        rcases nb3_trichotomy hc hnb_4 with hbr108 | hbr108 | hbr108
        · have heq109 : c 5 = c 3 := (hbr108).symm
          have hneq110 : c 1 ≠ c 3 := fun h => hneq3 (h.trans heq109.symm)
          have heq112 : c 9 = c 3 := ((nb3_two_ne_forces_eq_12 hc hnb_2 hneq110 hneq104)).symm
          have heq113 : c 10 = c 4 := (((nb3_two_ne_forces_eq_02 hc hnb_11 (fun h => (Ne.symm hadj_3_4) (h.trans heq112)) (fun h => hadj_3_10 (heq112.symm.trans (h.trans heq97)))).trans heq97)).symm
          have hneq116 : c 4 ≠ c 12 := fun h => hadj_10_12 (heq113.trans h)
          have hneq117 : c 2 ≠ c 4 := fun h => ((nb3_eq_forces_ne_2 hc hnb_3 heq113.symm)) h
          have heq118 : c 12 = c 1 := ((heq2.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => (Ne.symm hneq103) (h.trans heq2)) hneq116))).symm
          have heq119 : c 3 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_1 (h.trans heq118)) (fun h => (Ne.symm hneq110) (heq112.symm.trans (h.trans heq118)))).trans heq112)).symm
          have heq120 : c 5 = c 0 := heq109.trans heq119
          have hneq122 : c 0 ≠ c 4 := fun h => hadj_3_4 (heq119.trans h)
          exact nb3_not_all_ne hc hnb_12 (fun h => hneq106 (heq120.symm.trans (h.trans heq105))) (fun h => hneq122 (heq120.symm.trans (h.trans heq113))) (fun h => hneq117 (heq105.symm.trans (h.trans heq113)))
        · have heq124 : c 3 = c 1 := (hbr108.trans heq102)
          have hneq125 : c 1 ≠ c 4 := fun h => hadj_3_4 (heq124.trans h)
          rcases nb3_trichotomy hc hnb_5 with hbr127 | hbr127 | hbr127
          · have heq128 : c 4 = c 1 := (hbr127.trans heq2)
            exact hneq125 heq128.symm
          · have heq129 : c 12 = c 4 := (hbr127).symm
            have hneq130 : c 2 ≠ c 4 := fun h => hneq107 (h.trans heq129.symm)
            have hneq131 : c 4 ≠ c 10 := fun h => hadj_10_12 (h.symm.trans heq129.symm)
            have heq132 : c 10 = c 2 := ((nb3_two_ne_forces_eq_02 hc hnb_3 hneq130 hneq131)).symm
            have heq133 : c 13 = c 2 := heq97.trans heq132
            have hneq134 : c 2 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq132.symm)
            have heq135 : c 8 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_1 hneq106 hneq134)).symm
            have heq136 : c 4 = c 0 := ((heq135.symm.trans ((nb3_two_ne_forces_eq_12 hc hnb_10 (fun h => (Ne.symm hadj_0_1) (heq124.symm.trans (h.trans heq135))) (fun h => hneq125 (heq124.symm.trans (h.trans heq129)))).trans heq129))).symm
            have heq137 : c 12 = c 0 := heq129.trans heq136
            have hneq140 : c 0 ≠ c 9 := fun h => ((nb3_eq_forces_ne_1 hc hnb_7 heq137.symm)) h.symm
            exact nb3_not_all_ne hc hnb_11 (fun h => hneq140 (heq136.symm.trans h)) (fun h => hneq106 (heq136.symm.trans (h.trans heq133))) (fun h => (Ne.symm hadj_2_9) (h.trans heq133))
          · have heq141 : c 12 = c 1 := ((heq2.symm.trans hbr127)).symm
            have heq142 : c 9 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_1 (h.trans heq141)) (fun h => (Ne.symm hneq104) (h.trans heq141)))).symm
            rcases nb3_trichotomy hc hnb_1 with hbr143 | hbr143 | hbr143
            · have heq144 : c 2 = c 0 := (hbr143).symm
              exact hneq106 heq144.symm
            · have heq145 : c 8 = c 0 := (hbr143).symm
              have hneq146 : c 0 ≠ c 10 := fun h => hadj_8_10 (heq145.trans h)
              rcases nb3_trichotomy hc hnb_6 with hbr147 | hbr147 | hbr147
              · have heq148 : c 5 = c 0 := (hbr147).symm
                have hneq149 : c 0 ≠ c 4 := fun h => hadj_4_5 (h.symm.trans heq148.symm)
                have heq150 : c 10 = c 4 := (((nb3_two_ne_forces_eq_02 hc hnb_11 (fun h => (Ne.symm hneq149) (h.trans heq142)) (fun h => hneq146 (heq142.symm.trans (h.trans heq97)))).trans heq97)).symm
                have hneq152 : c 2 ≠ c 4 := fun h => ((nb3_eq_forces_ne_2 hc hnb_3 heq150.symm)) h
                exact nb3_not_all_ne hc hnb_12 (fun h => hneq106 (heq148.symm.trans (h.trans heq105))) (fun h => hneq149 (heq148.symm.trans (h.trans heq150))) (fun h => hneq152 (heq105.symm.trans (h.trans heq150)))
              · have heq153 : c 10 = c 0 := ((hbr147.trans heq97)).symm
                exact hneq146 heq153.symm
              · have heq154 : c 10 = c 5 := ((hbr147.trans heq97)).symm
                have heq155 : c 13 = c 5 := heq97.trans heq154
                have hneq157 : c 0 ≠ c 5 := fun h => hneq146 (h.trans heq154.symm)
                have heq158 : c 4 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_11 (fun h => hadj_4_5 (h.trans heq155)) (fun h => hneq157 (heq142.symm.trans (h.trans heq155)))).trans heq142)
                have hneq159 : c 0 ≠ c 5 := fun h => hadj_4_5 (heq158.trans h)
                have heq160 : c 5 = c 2 := (((nb3_two_ne_forces_eq_02 hc hnb_3 (fun h => (Ne.symm hneq106) (h.trans heq158)) (fun h => hneq159 (heq158.symm.trans (h.trans heq154)))).trans heq154)).symm
                have heq161 : c 10 = c 2 := heq154.trans heq160
                exact (nb3_eq_forces_ne_0 hc hnb_12 (heq160.trans heq105.symm)) (heq161.trans heq160.symm)
            · have heq163 : c 8 = c 2 := (hbr143).symm
              have hneq164 : c 2 ≠ c 10 := fun h => hadj_8_10 (heq163.trans h)
              rcases nb3_trichotomy hc hnb_3 with hbr165 | hbr165 | hbr165
              · have heq166 : c 4 = c 2 := (hbr165).symm
                have hneq167 : c 2 ≠ c 5 := fun h => hadj_4_5 (heq166.trans h)
                have heq168 : c 10 = c 0 := ((heq142.symm.trans ((nb3_two_ne_forces_eq_12 hc hnb_11 (fun h => (Ne.symm hneq106) (heq166.symm.trans (h.trans heq142))) (fun h => hneq164 (heq166.symm.trans (h.trans heq97)))).trans heq97))).symm
                have heq169 : c 13 = c 0 := heq97.trans heq168
                have hneq170 : c 0 ≠ c 5 := fun h => ((nb3_eq_forces_ne_1 hc hnb_6 heq169.symm)) h.symm
                exact nb3_not_all_ne hc hnb_12 (fun h => (Ne.symm hneq167) (h.trans heq105)) (fun h => (Ne.symm hneq170) (h.trans heq168)) (fun h => (Ne.symm hneq106) (heq105.symm.trans (h.trans heq168)))
              · have heq171 : c 10 = c 2 := (hbr165).symm
                exact hneq164 heq171.symm
              · have heq172 : c 10 = c 4 := (hbr165).symm
                have heq173 : c 13 = c 4 := heq97.trans heq172
                have hneq174 : c 2 ≠ c 4 := fun h => hneq164 (h.trans heq172.symm)
                have hneq175 : c 0 ≠ c 4 := fun h => ((nb3_eq_forces_ne_1 hc hnb_11 heq173.symm)) (heq142.trans h)
                have heq176 : c 5 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hneq175 (h.trans heq173)) (fun h => (Ne.symm hadj_4_5) (h.trans heq173)))).symm
                have hneq177 : c 0 ≠ c 4 := fun h => hadj_4_5 (h.symm.trans heq176.symm)
                exact nb3_not_all_ne hc hnb_12 (fun h => hneq106 (heq176.symm.trans (h.trans heq105))) (fun h => hneq177 (heq176.symm.trans (h.trans heq172))) (fun h => hneq174 (heq105.symm.trans (h.trans heq172)))
        · have heq178 : c 5 = c 1 := (hbr108.trans heq102)
          exact hneq3 heq178.symm
      · have heq179 : c 11 = c 8 := (hbr100).symm
        have hneq181 : c 8 ≠ c 9 := fun h => hadj_9_11 (h.symm.trans heq179.symm)
        rcases nb3_trichotomy hc hnb_2 with hbr182 | hbr182 | hbr182
        · have heq183 : c 3 = c 1 := (hbr182).symm
          have hneq186 : c 1 ≠ c 9 := fun h => ((nb3_eq_forces_ne_0 hc hnb_2 heq183.symm)) h.symm
          have heq187 : c 8 = c 5 := (((nb3_two_ne_forces_eq_12 hc hnb_4 (fun h => hneq3 (heq183.symm.trans h)) (fun h => hadj_1_8 (heq183.symm.trans (h.trans heq179)))).trans heq179)).symm
          have hneq189 : c 1 ≠ c 5 := fun h => hadj_1_8 (h.trans heq187.symm)
          have hneq190 : c 5 ≠ c 10 := fun h => hadj_8_10 (heq187.trans h)
          have hneq191 : c 5 ≠ c 9 := fun h => hneq181 (heq187.trans h)
          have heq192 : c 12 = c 1 := ((heq183.symm.trans (nb3_two_ne_forces_eq_02 hc hnb_10 (fun h => hneq189 (heq183.symm.trans (h.trans heq187))) (fun h => hadj_5_12 (heq187.symm.trans h))))).symm
          have heq194 : c 9 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_1 (h.trans heq192)) (fun h => (Ne.symm hneq186) (h.trans heq192)))).symm
          have hneq195 : c 0 ≠ c 2 := fun h => hadj_2_9 (h.symm.trans heq194.symm)
          have hneq196 : c 0 ≠ c 5 := fun h => hneq191 (h.symm.trans heq194.symm)
          have heq197 : c 5 = c 2 := (((nb3_two_ne_forces_eq_12 hc hnb_1 hneq195 (fun h => hneq196 (h.trans heq187))).trans heq187)).symm
          have hneq200 : c 2 ≠ c 4 := fun h => hadj_4_5 (h.symm.trans heq197.symm)
          have hneq201 : c 2 ≠ c 10 := fun h => hneq190 (heq197.trans h)
          have heq202 : c 10 = c 4 := ((nb3_two_ne_forces_eq_12 hc hnb_3 hneq200 hneq201)).symm
          have heq203 : c 13 = c 4 := heq97.trans heq202
          have heq204 : c 4 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_6 (fun h => hneq195 (h.trans heq197)) (fun h => hneq200 (heq197.symm.trans (h.trans heq203)))).trans heq203)).symm
          have heq206 : c 13 = c 0 := heq203.trans heq204
          exact (nb3_eq_forces_ne_0 hc hnb_11 (heq204.trans heq194.symm)) (heq206.trans heq204.symm)
        · have heq208 : c 9 = c 1 := (hbr182).symm
          have hneq210 : c 1 ≠ c 3 := fun h => ((nb3_eq_forces_ne_1 hc hnb_2 heq208.symm)) h.symm
          rcases nb3_trichotomy hc hnb_11 with hbr211 | hbr211 | hbr211
          · have heq212 : c 4 = c 1 := (hbr211.trans heq208)
            have heq215 : c 10 = c 2 := ((nb3_two_ne_forces_eq_02 hc hnb_3 (fun h => (Ne.symm hadj_1_2) (h.trans heq212)) (fun h => hneq98 (heq212.symm.trans h)))).symm
            have heq216 : c 13 = c 2 := heq97.trans heq215
            have hneq217 : c 2 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq215.symm)
            have hneq218 : c 2 ≠ c 12 := fun h => hadj_10_12 (heq215.trans h)
            have hneq219 : c 1 ≠ c 12 := fun h => ((nb3_eq_forces_ne_0 hc hnb_5 (heq212.trans heq2.symm))) (h.symm.trans heq212.symm)
            have heq220 : c 12 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_7 (fun h => hadj_0_1 (h.trans heq208)) (fun h => hneq219 (heq208.symm.trans h)))).symm
            have hneq221 : c 0 ≠ c 5 := fun h => hadj_5_12 (h.symm.trans heq220.symm)
            have hneq222 : c 0 ≠ c 2 := fun h => hneq218 (h.symm.trans heq220.symm)
            have heq223 : c 8 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_1 hneq222 hneq217)).symm
            have heq224 : c 11 = c 0 := heq179.trans heq223
            have hneq225 : c 0 ≠ c 2 := fun h => hneq217 (h.symm.trans heq223.symm)
            have heq226 : c 5 = c 2 := ((nb3_two_ne_forces_eq_12 hc hnb_6 hneq221 (fun h => hneq225 (h.trans heq216))).trans heq216)
            have hneq227 : c 0 ≠ c 2 := fun h => hneq221 (h.trans heq226.symm)
            have heq228 : c 3 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_4 (fun h => (Ne.symm hadj_2_3) (h.trans heq226)) (fun h => (Ne.symm hneq227) (heq226.symm.trans (h.trans heq224)))).trans heq224)
            exact (nb3_eq_forces_ne_0 hc hnb_10 (heq228.trans heq223.symm)) (heq220.trans heq228.symm)
          · have heq232 : c 10 = c 4 := ((hbr211.trans heq97)).symm
            have heq233 : c 13 = c 4 := heq97.trans heq232
            have hneq234 : c 1 ≠ c 4 := fun h => hneq98 (h.trans heq232.symm)
            have hneq235 : c 4 ≠ c 12 := fun h => hadj_10_12 (heq232.trans h)
            have hneq236 : c 2 ≠ c 4 := fun h => ((nb3_eq_forces_ne_2 hc hnb_3 heq232.symm)) h
            have heq237 : c 12 = c 1 := ((heq2.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => (Ne.symm hneq234) (h.trans heq2)) hneq235))).symm
            have heq238 : c 8 = c 3 := ((nb3_two_ne_forces_eq_01 hc hnb_10 (fun h => (Ne.symm hneq210) (h.trans heq237)) (fun h => (Ne.symm hadj_1_8) (h.trans heq237)))).symm
            have heq239 : c 11 = c 3 := heq179.trans heq238
            have hneq241 : c 3 ≠ c 5 := fun h => ((nb3_eq_forces_ne_1 hc hnb_4 heq239.symm)) h.symm
            rcases nb3_trichotomy hc hnb_1 with hbr242 | hbr242 | hbr242
            · have heq243 : c 2 = c 0 := (hbr242).symm
              have hneq244 : c 0 ≠ c 3 := fun h => hadj_2_3 (heq243.trans h)
              have hneq245 : c 0 ≠ c 4 := fun h => hneq236 (heq243.trans h)
              have heq246 : c 5 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hneq245 (h.trans heq233)) (fun h => (Ne.symm hadj_4_5) (h.trans heq233)))).symm
              have hneq247 : c 0 ≠ c 4 := fun h => hadj_4_5 (h.symm.trans heq246.symm)
              have heq248 : c 7 = c 3 := ((nb3_two_ne_forces_eq_12 hc hnb_9 (fun h => hadj_0_7 (heq243.symm.trans h)) (fun h => hneq244 (heq243.symm.trans (h.trans heq239)))).trans heq239)
              have hneq249 : c 0 ≠ c 3 := fun h => hadj_0_7 (h.trans heq248.symm)
              exact nb3_not_all_ne hc hnb_12 (fun h => hneq249 (heq246.symm.trans (h.trans heq248))) (fun h => hneq247 (heq246.symm.trans (h.trans heq232))) (fun h => hadj_3_4 (heq248.symm.trans (h.trans heq232)))
            · have heq250 : c 3 = c 0 := ((hbr242.trans heq238)).symm
              have hneq254 : c 0 ≠ c 4 := fun h => hadj_3_4 (heq250.trans h)
              have hneq255 : c 0 ≠ c 5 := fun h => hneq241 (heq250.trans h)
              exact nb3_not_all_ne hc hnb_6 hneq255 (fun h => hneq254 (h.trans heq233)) (fun h => (Ne.symm hadj_4_5) (h.trans heq233))
            · have heq256 : c 3 = c 2 := ((hbr242.trans heq238)).symm
              exact hadj_2_3 heq256.symm
          · have heq257 : c 10 = c 1 := ((heq208.symm.trans (hbr211.trans heq97))).symm
            exact hneq98 heq257.symm
        · have heq258 : c 9 = c 3 := (hbr182).symm
          have hneq260 : c 3 ≠ c 8 := fun h => hneq181 (h.symm.trans heq258.symm)
          have hneq261 : c 1 ≠ c 3 := fun h => ((nb3_eq_forces_ne_2 hc hnb_2 heq258.symm)) h
          have heq262 : c 10 = c 4 := (((nb3_two_ne_forces_eq_02 hc hnb_11 (fun h => (Ne.symm hadj_3_4) (h.trans heq258)) (fun h => hadj_3_10 (heq258.symm.trans (h.trans heq97)))).trans heq97)).symm
          have hneq264 : c 1 ≠ c 4 := fun h => hneq98 (h.trans heq262.symm)
          have hneq265 : c 4 ≠ c 12 := fun h => hadj_10_12 (heq262.trans h)
          have heq267 : c 12 = c 1 := ((heq2.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => (Ne.symm hneq264) (h.trans heq2)) hneq265))).symm
          have heq269 : c 3 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_1 (h.trans heq267)) (fun h => (Ne.symm hneq261) (heq258.symm.trans (h.trans heq267)))).trans heq258)).symm
          have hneq271 : c 0 ≠ c 2 := fun h => hadj_2_3 (h.symm.trans heq269.symm)
          have hneq273 : c 0 ≠ c 8 := fun h => hneq260 (heq269.trans h)
          have heq274 : c 8 = c 2 := ((nb3_two_ne_forces_eq_12 hc hnb_1 hneq271 hneq273)).symm
          exact nb3_not_all_ne hc hnb_10 (fun h => hneq271 (heq269.symm.trans (h.trans heq274))) (fun h => hadj_0_1 (heq269.symm.trans (h.trans heq267))) (fun h => (Ne.symm hadj_1_2) (heq274.symm.trans (h.trans heq267)))
  · have heq279 : c 7 = c 1 := (hbr1).symm
    have hneq280 : c 1 ≠ c 9 := fun h => hadj_7_9 (heq279.trans h)
    have hneq281 : c 1 ≠ c 12 := fun h => hadj_7_12 (heq279.trans h)
    have hneq282 : c 1 ≠ c 6 := fun h => ((nb3_eq_forces_ne_1 hc hnb_0 heq279.symm)) h.symm
    rcases nb3_trichotomy hc hnb_2 with hbr283 | hbr283 | hbr283
    · have heq284 : c 3 = c 1 := (hbr283).symm
      have hneq285 : c 1 ≠ c 4 := fun h => hadj_3_4 (heq284.trans h)
      have hneq286 : c 1 ≠ c 10 := fun h => hadj_3_10 (heq284.trans h)
      have heq287 : c 12 = c 8 := ((nb3_two_ne_forces_eq_12 hc hnb_10 (fun h => hadj_1_8 (heq284.symm.trans h)) (fun h => hneq281 (heq284.symm.trans h)))).symm
      have hneq288 : c 5 ≠ c 8 := fun h => hadj_5_12 (h.trans heq287.symm)
      rcases nb3_trichotomy hc hnb_8 with hbr289 | hbr289 | hbr289
      · have heq290 : c 10 = c 1 := (hbr289).symm
        exact hneq286 heq290.symm
      · have heq291 : c 13 = c 1 := (hbr289).symm
        have hneq293 : c 1 ≠ c 11 := fun h => hadj_11_13 (h.symm.trans heq291.symm)
        have heq294 : c 11 = c 2 := ((nb3_two_ne_forces_eq_02 hc hnb_9 (fun h => (Ne.symm hadj_1_2) (h.trans heq279)) (fun h => hneq293 (heq279.symm.trans h)))).symm
        have heq296 : c 9 = c 4 := ((nb3_two_ne_forces_eq_01 hc hnb_11 (fun h => (Ne.symm hneq285) (h.trans heq291)) (fun h => (Ne.symm hneq280) (h.trans heq291)))).symm
        have hneq297 : c 2 ≠ c 4 := fun h => hadj_2_9 (h.trans heq296.symm)
        rcases nb3_trichotomy hc hnb_4 with hbr298 | hbr298 | hbr298
        · rcases nb3_trichotomy hc hnb_3 with hbr301 | hbr301 | hbr301
          · have heq302 : c 4 = c 2 := (hbr301).symm
            exact hneq297 heq302.symm
          · have heq303 : c 10 = c 2 := (hbr301).symm
            have hneq304 : c 2 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq303.symm)
            rcases nb3_trichotomy hc hnb_1 with hbr305 | hbr305 | hbr305
            · have heq306 : c 2 = c 0 := (hbr305).symm
              have heq308 : c 11 = c 0 := heq294.trans heq306
              have hneq309 : c 0 ≠ c 4 := fun h => hneq297 (heq306.trans h)
              have hneq310 : c 0 ≠ c 8 := fun h => hneq304 (heq306.trans h)
              have heq311 : c 8 = c 4 := ((heq296.symm.trans ((nb3_two_ne_forces_eq_12 hc hnb_7 (fun h => hneq309 (h.trans heq296)) (fun h => hneq310 (h.trans heq287))).trans heq287))).symm
              have heq312 : c 12 = c 4 := heq287.trans heq311
              have hneq314 : c 4 ≠ c 6 := fun h => ((nb3_eq_forces_ne_1 hc hnb_5 heq312.symm)) h.symm
              exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hneq314) (h.trans heq311)) (fun h => (Ne.symm hadj_0_6) (h.trans heq308)) (fun h => (Ne.symm hneq309) (heq311.symm.trans (h.trans heq308)))
            · have heq315 : c 8 = c 0 := (hbr305).symm
              have heq316 : c 12 = c 0 := heq287.trans heq315
              have hneq317 : c 0 ≠ c 2 := fun h => hneq304 (h.symm.trans heq315.symm)
              have hneq318 : c 0 ≠ c 4 := fun h => ((nb3_eq_forces_ne_1 hc hnb_7 heq316.symm)) (heq296.trans h.symm)
              have heq319 : c 6 = c 4 := ((nb3_two_ne_forces_eq_01 hc hnb_5 (fun h => (Ne.symm hneq318) (h.trans heq316)) (fun h => (Ne.symm hadj_0_6) (h.trans heq316)))).symm
              have hneq320 : c 0 ≠ c 4 := fun h => hadj_0_6 (h.trans heq319.symm)
              exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hneq320) (heq319.symm.trans (h.trans heq315))) (fun h => (Ne.symm hneq297) (heq319.symm.trans (h.trans heq294))) (fun h => hneq317 (heq315.symm.trans (h.trans heq294)))
            · have heq321 : c 8 = c 2 := (hbr305).symm
              exact hneq304 heq321.symm
          · have heq322 : c 10 = c 4 := (hbr301).symm
            have hneq323 : c 4 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq322.symm)
            rcases nb3_trichotomy hc hnb_5 with hbr324 | hbr324 | hbr324
            · have heq325 : c 6 = c 4 := (hbr324).symm
              have hneq326 : c 0 ≠ c 4 := fun h => hadj_0_6 (h.trans heq325.symm)
              have heq327 : c 8 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_7 (fun h => hneq326 (h.trans heq296)) (fun h => hneq323 (heq296.symm.trans (h.trans heq287)))).trans heq287)).symm
              have hneq329 : c 0 ≠ c 2 := fun h => ((nb3_eq_forces_ne_1 hc hnb_1 heq327.symm)) h.symm
              exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hneq326) (heq325.symm.trans (h.trans heq327))) (fun h => (Ne.symm hneq297) (heq325.symm.trans (h.trans heq294))) (fun h => hneq329 (heq327.symm.trans (h.trans heq294)))
            · have heq330 : c 8 = c 4 := ((hbr324.trans heq287)).symm
              exact hneq323 heq330.symm
            · have heq331 : c 8 = c 6 := ((hbr324.trans heq287)).symm
              have heq332 : c 12 = c 6 := heq287.trans heq331
              have hneq334 : c 4 ≠ c 6 := fun h => hneq323 (h.trans heq331.symm)
              have heq335 : c 4 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_6 (h.trans heq332)) (fun h => hneq334 (heq296.symm.trans (h.trans heq332)))).trans heq296)).symm
              have hneq338 : c 0 ≠ c 2 := fun h => hneq297 (h.symm.trans heq335.symm)
              have heq339 : c 6 = c 2 := (((nb3_two_ne_forces_eq_12 hc hnb_1 hneq338 (fun h => hadj_0_6 (h.trans heq331))).trans heq331)).symm
              have heq340 : c 8 = c 2 := heq331.trans heq339
              exact (nb3_eq_forces_ne_0 hc hnb_13 (heq339.trans heq340.symm)) (heq294.trans heq339.symm)
        · have heq343 : c 2 = c 1 := ((heq284.symm.trans (hbr298.trans heq294))).symm
          exact hadj_1_2 heq343.symm
        · have heq344 : c 5 = c 2 := (hbr298.trans heq294)
          have hneq346 : c 2 ≠ c 8 := fun h => hneq288 (heq344.trans h)
          have heq347 : c 2 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hadj_0_1 (h.trans heq291)) (fun h => (Ne.symm hadj_1_2) (heq344.symm.trans (h.trans heq291)))).trans heq344)).symm
          have heq349 : c 11 = c 0 := heq294.trans heq347
          have hneq350 : c 0 ≠ c 4 := fun h => hneq297 (heq347.trans h)
          have hneq351 : c 0 ≠ c 8 := fun h => hneq346 (heq347.trans h)
          have heq352 : c 8 = c 4 := ((heq296.symm.trans ((nb3_two_ne_forces_eq_12 hc hnb_7 (fun h => hneq350 (h.trans heq296)) (fun h => hneq351 (h.trans heq287))).trans heq287))).symm
          have heq353 : c 12 = c 4 := heq287.trans heq352
          have hneq357 : c 4 ≠ c 6 := fun h => ((nb3_eq_forces_ne_1 hc hnb_5 heq353.symm)) h.symm
          exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hneq357) (h.trans heq352)) (fun h => (Ne.symm hadj_0_6) (h.trans heq349)) (fun h => (Ne.symm hneq350) (heq352.symm.trans (h.trans heq349)))
      · have heq358 : c 13 = c 10 := (hbr289).symm
        have hneq360 : c 10 ≠ c 11 := fun h => hadj_11_13 (h.symm.trans heq358.symm)
        rcases nb3_trichotomy hc hnb_12 with hbr361 | hbr361 | hbr361
        · have heq362 : c 5 = c 1 := (hbr361.trans heq279)
          have hneq364 : c 1 ≠ c 11 := fun h => ((nb3_eq_forces_ne_0 hc hnb_4 (heq284.trans heq362.symm))) (h.symm.trans heq284.symm)
          have heq365 : c 10 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_6 (fun h => hadj_0_1 (h.trans heq362)) (fun h => hneq286 (heq362.symm.trans (h.trans heq358)))).trans heq358)).symm
          have heq366 : c 13 = c 0 := heq358.trans heq365
          have hneq367 : c 0 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq365.symm)
          have hneq368 : c 0 ≠ c 11 := fun h => hneq360 (heq365.trans h)
          have heq369 : c 11 = c 2 := ((nb3_two_ne_forces_eq_02 hc hnb_9 (fun h => (Ne.symm hadj_1_2) (h.trans heq279)) (fun h => hneq364 (heq279.symm.trans h)))).symm
          have hneq370 : c 2 ≠ c 4 := fun h => hadj_4_11 (h.symm.trans heq369.symm)
          have hneq371 : c 0 ≠ c 2 := fun h => hneq368 (h.trans heq369.symm)
          have heq372 : c 8 = c 2 := ((nb3_two_ne_forces_eq_12 hc hnb_1 hneq371 hneq367)).symm
          have heq373 : c 12 = c 2 := heq287.trans heq372
          have hneq374 : c 0 ≠ c 2 := fun h => hneq367 (h.trans heq372.symm)
          have heq375 : c 4 = c 0 := ((nb3_two_ne_forces_eq_12 hc hnb_3 hneq370 (fun h => (Ne.symm hneq374) (h.trans heq365))).trans heq365)
          have hneq376 : c 0 ≠ c 2 := fun h => hneq370 (h.symm.trans heq375.symm)
          have heq377 : c 6 = c 2 := ((nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => hadj_0_6 (heq375.symm.trans h)) (fun h => hneq376 (heq375.symm.trans (h.trans heq373)))).trans heq373)
          have hneq378 : c 0 ≠ c 2 := fun h => hadj_0_6 (h.trans heq377.symm)
          have heq379 : c 9 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hneq378 (h.trans heq373)) (fun h => (Ne.symm hadj_2_9) (h.trans heq373)))).symm
          exact (nb3_eq_forces_ne_0 hc hnb_11 (heq375.trans heq379.symm)) (heq366.trans heq375.symm)
        · have heq380 : c 10 = c 5 := (hbr361).symm
          have heq381 : c 13 = c 5 := heq358.trans heq380
          have hneq382 : c 1 ≠ c 5 := fun h => hneq286 (h.trans heq380.symm)
          have hneq383 : c 5 ≠ c 11 := fun h => hneq360 (heq380.trans h)
          have heq384 : c 11 = c 1 := ((heq284.symm.trans (nb3_two_ne_forces_eq_02 hc hnb_4 (fun h => hneq382 (heq284.symm.trans h)) hneq383))).symm
          have hneq385 : c 0 ≠ c 5 := fun h => ((nb3_eq_forces_ne_2 hc hnb_6 heq381.symm)) h
          have heq386 : c 8 = c 6 := ((nb3_two_ne_forces_eq_01 hc hnb_13 (fun h => (Ne.symm hneq282) (h.trans heq384)) (fun h => (Ne.symm hadj_1_8) (h.trans heq384)))).symm
          have heq387 : c 12 = c 6 := heq287.trans heq386
          have hneq389 : c 4 ≠ c 6 := fun h => ((nb3_eq_forces_ne_2 hc hnb_5 heq387.symm)) h
          rcases nb3_trichotomy hc hnb_1 with hbr390 | hbr390 | hbr390
          · have heq391 : c 2 = c 0 := (hbr390).symm
            have hneq392 : c 0 ≠ c 9 := fun h => hadj_2_9 (heq391.trans h)
            have heq393 : c 4 = c 0 := ((heq391.symm.trans (nb3_two_ne_forces_eq_01 hc hnb_3 (fun h => hneq385 (heq391.symm.trans (h.trans heq380))) (fun h => hadj_4_5 (h.trans heq380))))).symm
            have hneq394 : c 0 ≠ c 5 := fun h => hadj_4_5 (heq393.trans h)
            have heq395 : c 9 = c 6 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq392 (fun h => hadj_0_6 (h.trans heq387))).trans heq387)
            exact nb3_not_all_ne hc hnb_11 (fun h => hadj_0_6 (heq393.symm.trans (h.trans heq395))) (fun h => hneq394 (heq393.symm.trans (h.trans heq381))) (fun h => (Ne.symm hadj_5_6) (heq395.symm.trans (h.trans heq381)))
          · have heq396 : c 6 = c 0 := ((hbr390.trans heq386)).symm
            exact hadj_0_6 heq396.symm
          · have heq397 : c 6 = c 2 := ((hbr390.trans heq386)).symm
            have hneq401 : c 2 ≠ c 5 := fun h => hadj_5_6 (h.symm.trans heq397.symm)
            have hneq402 : c 2 ≠ c 4 := fun h => hneq389 (h.symm.trans heq397.symm)
            exact nb3_not_all_ne hc hnb_3 hneq402 (fun h => hneq401 (h.trans heq380)) (fun h => hadj_4_5 (h.trans heq380))
        · have heq403 : c 10 = c 1 := ((heq279.symm.trans hbr361)).symm
          exact hneq286 heq403.symm
    · have heq404 : c 9 = c 1 := (hbr283).symm
      exact hneq280 heq404.symm
    · have heq405 : c 9 = c 3 := (hbr283).symm
      have hneq406 : c 1 ≠ c 3 := fun h => hneq280 (h.trans heq405.symm)
      have hneq407 : c 3 ≠ c 11 := fun h => hadj_9_11 (heq405.trans h)
      rcases nb3_trichotomy hc hnb_4 with hbr408 | hbr408 | hbr408
      · have heq409 : c 5 = c 3 := (hbr408).symm
        have hneq410 : c 3 ≠ c 6 := fun h => hadj_5_6 (heq409.trans h)
        have hneq411 : c 3 ≠ c 12 := fun h => hadj_5_12 (heq409.trans h)
        have heq412 : c 10 = c 1 := ((heq279.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_12 (fun h => (Ne.symm hneq406) (heq409.symm.trans (h.trans heq279))) (fun h => hadj_3_10 (heq409.symm.trans h))))).symm
        have hneq414 : c 1 ≠ c 13 := fun h => ((nb3_eq_forces_ne_0 hc hnb_8 heq412.symm)) h.symm
        rcases nb3_trichotomy hc hnb_9 with hbr415 | hbr415 | hbr415
        · have heq416 : c 2 = c 1 := (hbr415.trans heq279)
          exact hadj_1_2 heq416.symm
        · have heq417 : c 11 = c 2 := (hbr415).symm
          have hneq418 : c 2 ≠ c 4 := fun h => hadj_4_11 (h.symm.trans heq417.symm)
          have heq420 : c 4 = c 1 := ((nb3_two_ne_forces_eq_12 hc hnb_3 hneq418 (fun h => (Ne.symm hadj_1_2) (h.trans heq412))).trans heq412)
          have heq422 : c 12 = c 6 := ((nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => hneq282 (heq420.symm.trans h)) (fun h => hneq281 (heq420.symm.trans h)))).symm
          have heq424 : c 3 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_6 (h.trans heq422)) (fun h => hneq410 (heq405.symm.trans (h.trans heq422)))).trans heq405)).symm
          have heq425 : c 5 = c 0 := heq409.trans heq424
          have heq426 : c 9 = c 0 := heq405.trans heq424
          have hneq428 : c 0 ≠ c 13 := fun h => ((nb3_eq_forces_ne_0 hc hnb_6 heq425.symm)) h.symm
          exact nb3_not_all_ne hc hnb_11 (fun h => (Ne.symm hadj_0_1) (heq420.symm.trans (h.trans heq426))) (fun h => hneq414 (heq420.symm.trans h)) (fun h => hneq428 (heq426.symm.trans h))
        · have heq429 : c 11 = c 1 := ((heq279.symm.trans hbr415)).symm
          have hneq430 : c 1 ≠ c 4 := fun h => hadj_4_11 (h.symm.trans heq429.symm)
          have heq432 : c 4 = c 2 := ((nb3_two_ne_forces_eq_01 hc hnb_3 (fun h => (Ne.symm hadj_1_2) (h.trans heq412)) (fun h => (Ne.symm hneq430) (h.trans heq412)))).symm
          have heq433 : c 8 = c 6 := ((nb3_two_ne_forces_eq_01 hc hnb_13 (fun h => (Ne.symm hneq282) (h.trans heq429)) (fun h => (Ne.symm hadj_1_8) (h.trans heq429)))).symm
          have heq435 : c 12 = c 6 := ((heq433.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_10 (fun h => hneq410 (h.trans heq433)) hneq411))).symm
          have hneq436 : c 2 ≠ c 6 := fun h => ((nb3_eq_forces_ne_2 hc hnb_5 heq435.symm)) (heq432.trans h)
          have heq437 : c 2 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_1 (fun h => hadj_0_6 (h.trans heq433)) (fun h => hneq436 (h.trans heq433)))).symm
          have hneq439 : c 0 ≠ c 3 := fun h => hadj_2_3 (heq437.trans h)
          exact nb3_not_all_ne hc hnb_7 (fun h => hneq439 (h.trans heq405)) (fun h => hadj_0_6 (h.trans heq435)) (fun h => hneq410 (heq405.symm.trans (h.trans heq435)))
      · have heq440 : c 11 = c 3 := (hbr408).symm
        exact hneq407 heq440.symm
      · have heq441 : c 11 = c 5 := (hbr408).symm
        have hneq443 : c 5 ≠ c 13 := fun h => hadj_11_13 (heq441.trans h)
        rcases nb3_trichotomy hc hnb_9 with hbr444 | hbr444 | hbr444
        · have heq445 : c 2 = c 1 := (hbr444.trans heq279)
          exact hadj_1_2 heq445.symm
        · have heq446 : c 5 = c 2 := ((hbr444.trans heq441)).symm
          have heq447 : c 11 = c 2 := heq441.trans heq446
          have hneq448 : c 2 ≠ c 4 := fun h => hadj_4_5 (h.symm.trans heq446.symm)
          have hneq449 : c 2 ≠ c 6 := fun h => hadj_5_6 (heq446.trans h)
          have hneq450 : c 2 ≠ c 12 := fun h => hadj_5_12 (heq446.trans h)
          have hneq451 : c 2 ≠ c 13 := fun h => hneq443 (heq446.trans h)
          rcases nb3_trichotomy hc hnb_12 with hbr452 | hbr452 | hbr452
          · have heq453 : c 2 = c 1 := (heq446.symm.trans (hbr452.trans heq279))
            exact hadj_1_2 heq453.symm
          · have heq454 : c 10 = c 2 := ((heq446.symm.trans hbr452)).symm
            have hneq455 : c 2 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq454.symm)
            have heq456 : c 13 = c 1 := ((nb3_two_ne_forces_eq_02 hc hnb_8 (fun h => hadj_1_2 (h.trans heq454)) (fun h => hneq451 (heq454.symm.trans h)))).symm
            have hneq457 : c 1 ≠ c 6 := fun h => hadj_6_13 (h.symm.trans heq456.symm)
            have heq458 : c 2 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hadj_0_1 (h.trans heq456)) (fun h => (Ne.symm hadj_1_2) (heq446.symm.trans (h.trans heq456)))).trans heq446)).symm
            have heq461 : c 11 = c 0 := heq447.trans heq458
            have hneq462 : c 0 ≠ c 3 := fun h => hadj_2_3 (heq458.trans h)
            have hneq464 : c 0 ≠ c 12 := fun h => hneq450 (heq458.trans h)
            have hneq465 : c 0 ≠ c 8 := fun h => hneq455 (heq458.trans h)
            have heq466 : c 12 = c 3 := ((heq405.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_7 (fun h => hneq462 (h.trans heq405)) hneq464))).symm
            have hneq467 : c 3 ≠ c 8 := fun h => ((nb3_eq_forces_ne_1 hc hnb_10 heq466.symm)) h.symm
            have heq468 : c 4 = c 1 := ((nb3_two_ne_forces_eq_02 hc hnb_11 (fun h => (Ne.symm hadj_3_4) (h.trans heq405)) (fun h => (Ne.symm hneq406) (heq405.symm.trans (h.trans heq456)))).trans heq456)
            have hneq469 : c 1 ≠ c 3 := fun h => hadj_3_4 (h.symm.trans heq468.symm)
            have heq470 : c 6 = c 3 := ((nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => hneq457 (heq468.symm.trans h)) (fun h => hneq469 (heq468.symm.trans (h.trans heq466)))).trans heq466)
            have hneq471 : c 0 ≠ c 3 := fun h => hadj_0_6 (h.trans heq470.symm)
            exact nb3_not_all_ne hc hnb_13 (fun h => hneq467 (heq470.symm.trans h)) (fun h => (Ne.symm hneq471) (heq470.symm.trans (h.trans heq461))) (fun h => (Ne.symm hneq465) (h.trans heq461))
          · have heq472 : c 10 = c 1 := ((heq279.symm.trans hbr452)).symm
            have heq474 : c 4 = c 1 := ((nb3_two_ne_forces_eq_12 hc hnb_3 hneq448 (fun h => (Ne.symm hadj_1_2) (h.trans heq472))).trans heq472)
            have hneq475 : c 1 ≠ c 3 := fun h => hadj_3_4 (h.symm.trans heq474.symm)
            have heq476 : c 12 = c 6 := ((nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => hneq282 (heq474.symm.trans h)) (fun h => hneq281 (heq474.symm.trans h)))).symm
            have hneq478 : c 1 ≠ c 13 := fun h => ((nb3_eq_forces_ne_0 hc hnb_8 heq472.symm)) h.symm
            have heq479 : c 13 = c 3 := ((heq405.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_11 (fun h => hneq475 (heq474.symm.trans (h.trans heq405))) (fun h => hneq478 (heq474.symm.trans h))))).symm
            have hneq480 : c 3 ≠ c 6 := fun h => hadj_6_13 (h.symm.trans heq479.symm)
            have hneq481 : c 3 ≠ c 8 := fun h => hadj_8_13 (h.symm.trans heq479.symm)
            have heq482 : c 3 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_6 (h.trans heq476)) (fun h => hneq480 (heq405.symm.trans (h.trans heq476)))).trans heq405)).symm
            have hneq485 : c 0 ≠ c 2 := fun h => hadj_2_3 (h.symm.trans heq482.symm)
            have hneq486 : c 0 ≠ c 8 := fun h => hneq481 (heq482.trans h)
            have heq487 : c 8 = c 2 := ((nb3_two_ne_forces_eq_12 hc hnb_1 hneq485 hneq486)).symm
            exact nb3_not_all_ne hc hnb_10 (fun h => hneq485 (heq482.symm.trans (h.trans heq487))) (fun h => hadj_0_6 (heq482.symm.trans (h.trans heq476))) (fun h => hneq449 (heq487.symm.trans (h.trans heq476)))
        · have heq488 : c 5 = c 1 := ((heq279.symm.trans (hbr444.trans heq441))).symm
          have heq489 : c 11 = c 1 := heq441.trans heq488
          have hneq491 : c 1 ≠ c 6 := fun h => hadj_5_6 (heq488.trans h)
          have hneq493 : c 1 ≠ c 13 := fun h => hneq443 (heq488.trans h)
          have heq494 : c 13 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_6 (fun h => hadj_0_1 (h.trans heq488)) (fun h => hneq493 (heq488.symm.trans h)))).symm
          have hneq496 : c 1 ≠ c 10 := fun h => ((nb3_eq_forces_ne_0 hc hnb_12 (heq488.trans heq279.symm))) (h.symm.trans heq488.symm)
          have heq497 : c 10 = c 0 := ((nb3_two_ne_forces_eq_12 hc hnb_8 hneq496 (fun h => (Ne.symm hadj_0_1) (h.trans heq494))).trans heq494)
          have hneq498 : c 0 ≠ c 3 := fun h => hadj_3_10 (h.symm.trans heq497.symm)
          have hneq499 : c 0 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq497.symm)
          have hneq500 : c 0 ≠ c 12 := fun h => hadj_10_12 (heq497.trans h)
          have heq501 : c 12 = c 3 := ((heq405.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_7 (fun h => hneq498 (h.trans heq405)) hneq500))).symm
          have heq504 : c 4 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_11 (fun h => (Ne.symm hadj_3_4) (h.trans heq405)) (fun h => (Ne.symm hneq498) (heq405.symm.trans (h.trans heq494)))).trans heq494)
          have hneq505 : c 0 ≠ c 3 := fun h => hadj_3_4 (h.symm.trans heq504.symm)
          have hneq506 : c 0 ≠ c 2 := fun h => ((nb3_eq_forces_ne_2 hc hnb_3 (heq504.trans heq497.symm))) (h.symm.trans heq504.symm)
          have heq507 : c 8 = c 2 := ((nb3_two_ne_forces_eq_12 hc hnb_1 hneq506 hneq499)).symm
          have heq509 : c 6 = c 3 := ((nb3_two_ne_forces_eq_12 hc hnb_5 (fun h => hadj_0_6 (heq504.symm.trans h)) (fun h => hneq505 (heq504.symm.trans (h.trans heq501)))).trans heq501)
          have hneq511 : c 1 ≠ c 3 := fun h => hneq491 (h.trans heq509.symm)
          exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hadj_2_3) (heq509.symm.trans (h.trans heq507))) (fun h => (Ne.symm hneq511) (heq509.symm.trans (h.trans heq489))) (fun h => (Ne.symm hadj_1_2) (heq507.symm.trans (h.trans heq489)))
  · have heq512 : c 7 = c 6 := (hbr1).symm
    have hneq513 : c 6 ≠ c 9 := fun h => hadj_7_9 (heq512.trans h)
    have hneq514 : c 6 ≠ c 12 := fun h => hadj_7_12 (heq512.trans h)
    have hneq515 : c 1 ≠ c 6 := fun h => ((nb3_eq_forces_ne_2 hc hnb_0 heq512.symm)) h
    rcases nb3_trichotomy hc hnb_5 with hbr516 | hbr516 | hbr516
    · have heq517 : c 6 = c 4 := (hbr516).symm
      have heq518 : c 7 = c 4 := heq512.trans heq517
      have hneq519 : c 0 ≠ c 4 := fun h => hadj_0_6 (h.trans heq517.symm)
      have hneq520 : c 4 ≠ c 13 := fun h => hadj_6_13 (heq517.trans h)
      have hneq521 : c 4 ≠ c 9 := fun h => hneq513 (heq517.trans h)
      have hneq522 : c 4 ≠ c 12 := fun h => hneq514 (heq517.trans h)
      have hneq523 : c 1 ≠ c 4 := fun h => hneq515 (h.trans heq517.symm)
      have heq524 : c 13 = c 9 := ((nb3_two_ne_forces_eq_12 hc hnb_11 hneq521 hneq520)).symm
      have hneq525 : c 4 ≠ c 9 := fun h => hneq520 (h.trans heq524.symm)
      have hneq526 : c 8 ≠ c 9 := fun h => hadj_8_13 (h.trans heq524.symm)
      rcases nb3_trichotomy hc hnb_9 with hbr527 | hbr527 | hbr527
      · have heq528 : c 4 = c 2 := ((hbr527.trans heq518)).symm
        have heq529 : c 6 = c 2 := heq517.trans heq528
        have heq530 : c 7 = c 2 := heq518.trans heq528
        have hneq531 : c 0 ≠ c 2 := fun h => hneq519 (h.trans heq528.symm)
        have hneq532 : c 2 ≠ c 5 := fun h => hadj_4_5 (heq528.trans h)
        have hneq534 : c 2 ≠ c 12 := fun h => hneq522 (heq528.trans h)
        have hneq535 : c 2 ≠ c 10 := fun h => ((nb3_eq_forces_ne_0 hc hnb_3 heq528.symm)) h.symm
        have heq536 : c 10 = c 5 := ((nb3_two_ne_forces_eq_02 hc hnb_12 (fun h => (Ne.symm hneq532) (h.trans heq530)) (fun h => hneq535 (heq530.symm.trans h)))).symm
        have hneq537 : c 3 ≠ c 5 := fun h => hadj_3_10 (h.trans heq536.symm)
        have hneq538 : c 5 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq536.symm)
        rcases nb3_trichotomy hc hnb_1 with hbr539 | hbr539 | hbr539
        · have heq540 : c 2 = c 0 := (hbr539).symm
          exact hneq531 heq540.symm
        · have heq541 : c 8 = c 0 := (hbr539).symm
          have hneq542 : c 0 ≠ c 5 := fun h => hneq538 (h.symm.trans heq541.symm)
          have hneq543 : c 0 ≠ c 9 := fun h => hneq526 (heq541.trans h)
          have heq544 : c 9 = c 5 := (((nb3_two_ne_forces_eq_12 hc hnb_6 hneq542 (fun h => hneq543 (h.trans heq524))).trans heq524)).symm
          have heq545 : c 13 = c 5 := heq524.trans heq544
          have hneq547 : c 5 ≠ c 11 := fun h => hadj_9_11 (heq544.trans h)
          have heq548 : c 11 = c 3 := ((nb3_two_ne_forces_eq_02 hc hnb_4 hneq537 hneq547)).symm
          have hneq551 : c 1 ≠ c 5 := fun h => ((nb3_eq_forces_ne_2 hc hnb_8 (heq536.trans heq545.symm))) (h.trans heq536.symm)
          have heq552 : c 3 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_2 (fun h => hneq551 (h.trans heq544)) (fun h => hneq537 (h.trans heq544)))).symm
          have heq553 : c 11 = c 1 := heq548.trans heq552
          exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hneq531) (heq529.symm.trans (h.trans heq541))) (fun h => (Ne.symm hadj_1_2) (heq529.symm.trans (h.trans heq553))) (fun h => hadj_0_1 (heq541.symm.trans (h.trans heq553)))
        · have heq555 : c 8 = c 2 := (hbr539).symm
          have heq556 : c 12 = c 3 := ((nb3_two_ne_forces_eq_02 hc hnb_10 (fun h => (Ne.symm hadj_2_3) (h.trans heq555)) (fun h => hneq534 (heq555.symm.trans h)))).symm
          rcases nb3_trichotomy hc hnb_4 with hbr557 | hbr557 | hbr557
          · have heq558 : c 5 = c 3 := (hbr557).symm
            exact hneq537 heq558.symm
          · have heq559 : c 11 = c 3 := (hbr557).symm
            have hneq560 : c 3 ≠ c 9 := fun h => hadj_9_11 (h.symm.trans heq559.symm)
            rcases nb3_trichotomy hc hnb_2 with hbr561 | hbr561 | hbr561
            · have heq562 : c 3 = c 1 := (hbr561).symm
              have heq564 : c 12 = c 1 := heq556.trans heq562
              have hneq565 : c 1 ≠ c 5 := fun h => hneq537 (heq562.trans h)
              have hneq566 : c 1 ≠ c 9 := fun h => hneq560 (heq562.trans h)
              have heq567 : c 9 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hadj_0_1 (h.trans heq564)) (fun h => (Ne.symm hneq566) (h.trans heq564)))).symm
              have heq568 : c 13 = c 0 := heq524.trans heq567
              have hneq569 : c 0 ≠ c 5 := fun h => ((nb3_eq_forces_ne_1 hc hnb_6 heq568.symm)) h.symm
              exact nb3_not_all_ne hc hnb_8 (fun h => hneq565 (h.trans heq536)) (fun h => (Ne.symm hadj_0_1) (h.trans heq568)) (fun h => (Ne.symm hneq569) (heq536.symm.trans (h.trans heq568)))
            · have heq570 : c 9 = c 1 := (hbr561).symm
              have heq571 : c 13 = c 1 := heq524.trans heq570
              have hneq572 : c 1 ≠ c 3 := fun h => hneq560 (h.symm.trans heq570.symm)
              have heq573 : c 3 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_7 (fun h => hadj_0_1 (h.trans heq570)) (fun h => hneq572 (heq570.symm.trans (h.trans heq556)))).trans heq556)).symm
              have hneq576 : c 0 ≠ c 5 := fun h => hneq537 (heq573.trans h)
              have heq577 : c 5 = c 1 := ((nb3_two_ne_forces_eq_12 hc hnb_6 hneq576 (fun h => hadj_0_1 (h.trans heq571))).trans heq571)
              have heq578 : c 10 = c 1 := heq536.trans heq577
              exact (nb3_eq_forces_ne_0 hc hnb_8 heq578.symm) heq571
            · have heq579 : c 9 = c 3 := (hbr561).symm
              exact hneq560 heq579.symm
          · have heq580 : c 11 = c 5 := (hbr557).symm
            have hneq581 : c 5 ≠ c 9 := fun h => hadj_9_11 (h.symm.trans heq580.symm)
            rcases nb3_trichotomy hc hnb_6 with hbr582 | hbr582 | hbr582
            · have heq583 : c 5 = c 0 := (hbr582).symm
              have heq584 : c 10 = c 0 := heq536.trans heq583
              have hneq586 : c 0 ≠ c 3 := fun h => hneq537 (h.symm.trans heq583.symm)
              have hneq587 : c 0 ≠ c 9 := fun h => hneq581 (heq583.trans h)
              have heq588 : c 9 = c 3 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq587 (fun h => hneq586 (h.trans heq556))).trans heq556)
              have heq589 : c 13 = c 3 := heq524.trans heq588
              have hneq590 : c 1 ≠ c 3 := fun h => ((nb3_eq_forces_ne_2 hc hnb_2 heq588.symm)) h
              exact nb3_not_all_ne hc hnb_8 (fun h => (Ne.symm hadj_0_1) (h.trans heq584)) (fun h => hneq590 (h.trans heq589)) (fun h => hneq586 (heq584.symm.trans (h.trans heq589)))
            · have heq591 : c 9 = c 0 := ((hbr582.trans heq524)).symm
              have heq592 : c 13 = c 0 := heq524.trans heq591
              have hneq593 : c 0 ≠ c 5 := fun h => hneq581 (h.symm.trans heq591.symm)
              have hneq594 : c 0 ≠ c 3 := fun h => ((nb3_eq_forces_ne_0 hc hnb_7 heq591.symm)) (heq556.trans h.symm)
              have heq595 : c 3 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_2 (fun h => (Ne.symm hadj_0_1) (h.trans heq591)) (fun h => (Ne.symm hneq594) (h.trans heq591)))).symm
              have hneq597 : c 1 ≠ c 5 := fun h => hneq537 (heq595.trans h)
              exact nb3_not_all_ne hc hnb_8 (fun h => hneq597 (h.trans heq536)) (fun h => (Ne.symm hadj_0_1) (h.trans heq592)) (fun h => (Ne.symm hneq593) (heq536.symm.trans (h.trans heq592)))
            · have heq598 : c 9 = c 5 := ((hbr582.trans heq524)).symm
              exact hneq581 heq598.symm
      · have heq599 : c 11 = c 2 := (hbr527).symm
        have hneq600 : c 2 ≠ c 4 := fun h => hadj_4_11 (h.symm.trans heq599.symm)
        rcases nb3_trichotomy hc hnb_3 with hbr601 | hbr601 | hbr601
        · have heq602 : c 4 = c 2 := (hbr601).symm
          exact hneq600 heq602.symm
        · have heq603 : c 10 = c 2 := (hbr601).symm
          have heq606 : c 9 = c 1 := (((nb3_two_ne_forces_eq_02 hc hnb_8 (fun h => hadj_1_2 (h.trans heq603)) (fun h => hadj_2_9 (heq603.symm.trans (h.trans heq524)))).trans heq524)).symm
          have heq607 : c 13 = c 1 := heq524.trans heq606
          have hneq609 : c 1 ≠ c 3 := fun h => ((nb3_eq_forces_ne_1 hc hnb_2 heq606.symm)) h.symm
          have heq610 : c 5 = c 2 := ((nb3_two_ne_forces_eq_02 hc hnb_12 (fun h => (Ne.symm hadj_4_5) (h.trans heq518)) (fun h => (Ne.symm hneq600) (heq518.symm.trans (h.trans heq603)))).trans heq603)
          have hneq612 : c 2 ≠ c 12 := fun h => hadj_5_12 (heq610.trans h)
          have heq613 : c 2 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hadj_0_1 (h.trans heq607)) (fun h => (Ne.symm hadj_1_2) (heq610.symm.trans (h.trans heq607)))).trans heq610)).symm
          have heq616 : c 11 = c 0 := heq599.trans heq613
          have hneq617 : c 0 ≠ c 3 := fun h => hadj_2_3 (heq613.trans h)
          have hneq618 : c 0 ≠ c 12 := fun h => hneq612 (heq613.trans h)
          have heq620 : c 12 = c 1 := ((heq606.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_7 (fun h => hadj_0_1 (h.trans heq606)) hneq618))).symm
          have heq621 : c 8 = c 3 := ((nb3_two_ne_forces_eq_01 hc hnb_10 (fun h => (Ne.symm hneq609) (h.trans heq620)) (fun h => (Ne.symm hadj_1_8) (h.trans heq620)))).symm
          exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hadj_3_4) (heq517.symm.trans (h.trans heq621))) (fun h => (Ne.symm hneq519) (heq517.symm.trans (h.trans heq616))) (fun h => (Ne.symm hneq617) (heq621.symm.trans (h.trans heq616)))
        · have heq623 : c 10 = c 4 := (hbr601).symm
          have hneq624 : c 4 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq623.symm)
          have heq625 : c 9 = c 1 := (((nb3_two_ne_forces_eq_02 hc hnb_8 (fun h => hneq523 (h.trans heq623)) (fun h => hneq525 (heq623.symm.trans (h.trans heq524)))).trans heq524)).symm
          have heq626 : c 13 = c 1 := heq524.trans heq625
          have hneq628 : c 1 ≠ c 3 := fun h => ((nb3_eq_forces_ne_1 hc hnb_2 heq625.symm)) h.symm
          have heq629 : c 8 = c 2 := ((nb3_two_ne_forces_eq_12 hc hnb_13 (fun h => hneq624 (heq517.symm.trans h)) (fun h => (Ne.symm hneq600) (heq517.symm.trans (h.trans heq599)))).trans heq599)
          have hneq630 : c 0 ≠ c 2 := fun h => ((nb3_eq_forces_ne_2 hc hnb_1 heq629.symm)) h
          rcases nb3_trichotomy hc hnb_4 with hbr631 | hbr631 | hbr631
          · have heq632 : c 5 = c 3 := (hbr631).symm
            have hneq633 : c 3 ≠ c 12 := fun h => hadj_5_12 (heq632.trans h)
            have heq634 : c 3 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hadj_0_1 (h.trans heq626)) (fun h => (Ne.symm hneq628) (heq632.symm.trans (h.trans heq626)))).trans heq632)).symm
            have hneq636 : c 0 ≠ c 2 := fun h => hadj_2_3 (h.symm.trans heq634.symm)
            have hneq637 : c 0 ≠ c 12 := fun h => hneq633 (heq634.trans h)
            have heq638 : c 12 = c 1 := ((heq625.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_7 (fun h => hadj_0_1 (h.trans heq625)) hneq637))).symm
            exact nb3_not_all_ne hc hnb_10 (fun h => hneq636 (heq634.symm.trans (h.trans heq629))) (fun h => hadj_0_1 (heq634.symm.trans (h.trans heq638))) (fun h => (Ne.symm hadj_1_2) (heq629.symm.trans (h.trans heq638)))
          · have heq639 : c 3 = c 2 := (hbr631.trans heq599)
            exact hadj_2_3 heq639.symm
          · have heq640 : c 5 = c 2 := (hbr631.trans heq599)
            exact nb3_not_all_ne hc hnb_6 (fun h => hneq630 (h.trans heq640)) (fun h => hadj_0_1 (h.trans heq626)) (fun h => (Ne.symm hadj_1_2) (heq640.symm.trans (h.trans heq626)))
      · have heq643 : c 11 = c 4 := ((heq518.symm.trans hbr527)).symm
        exact hadj_4_11 heq643.symm
    · have heq644 : c 12 = c 4 := (hbr516).symm
      have hneq645 : c 4 ≠ c 6 := fun h => hneq514 (h.symm.trans heq644.symm)
      have hneq646 : c 4 ≠ c 10 := fun h => hadj_10_12 (h.symm.trans heq644.symm)
      rcases nb3_trichotomy hc hnb_3 with hbr647 | hbr647 | hbr647
      · have heq648 : c 4 = c 2 := (hbr647).symm
        have heq649 : c 12 = c 2 := heq644.trans heq648
        have hneq651 : c 2 ≠ c 11 := fun h => hadj_4_11 (heq648.trans h)
        have hneq652 : c 2 ≠ c 6 := fun h => hneq645 (heq648.trans h)
        have heq654 : c 11 = c 6 := ((heq512.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_9 (fun h => hneq652 (h.trans heq512)) hneq651))).symm
        have hneq656 : c 6 ≠ c 8 := fun h => ((nb3_eq_forces_ne_1 hc hnb_13 heq654.symm)) h.symm
        rcases nb3_trichotomy hc hnb_10 with hbr657 | hbr657 | hbr657
        · have heq658 : c 8 = c 3 := (hbr657).symm
          have hneq659 : c 1 ≠ c 3 := fun h => hadj_1_8 (h.trans heq658.symm)
          have hneq661 : c 3 ≠ c 6 := fun h => hneq656 (h.symm.trans heq658.symm)
          have heq662 : c 5 = c 3 := ((nb3_two_ne_forces_eq_01 hc hnb_4 (fun h => hneq661 (h.trans heq654)) (fun h => hadj_5_6 (h.trans heq654)))).symm
          have hneq663 : c 3 ≠ c 6 := fun h => hadj_5_6 (heq662.trans h)
          have heq664 : c 10 = c 6 := ((heq512.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_12 (fun h => hneq663 (heq662.symm.trans (h.trans heq512))) (fun h => hadj_3_10 (heq662.symm.trans h))))).symm
          have heq666 : c 13 = c 1 := ((nb3_two_ne_forces_eq_02 hc hnb_8 (fun h => hneq515 (h.trans heq664)) (fun h => hadj_6_13 (heq664.symm.trans h)))).symm
          have heq668 : c 3 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hadj_0_1 (h.trans heq666)) (fun h => (Ne.symm hneq659) (heq662.symm.trans (h.trans heq666)))).trans heq662)).symm
          have hneq671 : c 0 ≠ c 2 := fun h => hadj_2_3 (h.symm.trans heq668.symm)
          have heq672 : c 9 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hneq671 (h.trans heq649)) (fun h => (Ne.symm hadj_2_9) (h.trans heq649)))).symm
          exact nb3_not_all_ne hc hnb_11 (fun h => (Ne.symm hneq671) (heq648.symm.trans (h.trans heq672))) (fun h => (Ne.symm hadj_1_2) (heq648.symm.trans (h.trans heq666))) (fun h => hadj_0_1 (heq672.symm.trans (h.trans heq666)))
        · have heq673 : c 3 = c 2 := (hbr657.trans heq649)
          exact hadj_2_3 heq673.symm
        · have heq674 : c 8 = c 2 := (hbr657.trans heq649)
          have hneq676 : c 2 ≠ c 13 := fun h => hadj_8_13 (heq674.trans h)
          have hneq677 : c 0 ≠ c 2 := fun h => ((nb3_eq_forces_ne_2 hc hnb_1 heq674.symm)) h
          have heq678 : c 9 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_7 (fun h => hneq677 (h.trans heq649)) (fun h => (Ne.symm hadj_2_9) (h.trans heq649)))).symm
          have hneq679 : c 0 ≠ c 2 := fun h => hadj_2_9 (h.symm.trans heq678.symm)
          have heq680 : c 13 = c 0 := ((heq678.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_11 (fun h => (Ne.symm hneq679) (heq648.symm.trans (h.trans heq678))) (fun h => hneq676 (heq648.symm.trans h))))).symm
          have hneq681 : c 0 ≠ c 5 := fun h => ((nb3_eq_forces_ne_1 hc hnb_6 heq680.symm)) h.symm
          rcases nb3_trichotomy hc hnb_2 with hbr682 | hbr682 | hbr682
          · have heq683 : c 3 = c 1 := (hbr682).symm
            have hneq684 : c 1 ≠ c 10 := fun h => hadj_3_10 (heq683.trans h)
            have heq685 : c 5 = c 1 := ((heq683.symm.trans (nb3_two_ne_forces_eq_01 hc hnb_4 (fun h => hneq515 (heq683.symm.trans (h.trans heq654))) (fun h => hadj_5_6 (h.trans heq654))))).symm
            have hneq686 : c 1 ≠ c 6 := fun h => hadj_5_6 (heq685.trans h)
            have heq687 : c 10 = c 0 := ((nb3_two_ne_forces_eq_12 hc hnb_8 hneq684 (fun h => (Ne.symm hadj_0_1) (h.trans heq680))).trans heq680)
            exact nb3_not_all_ne hc hnb_12 (fun h => hneq686 (heq685.symm.trans (h.trans heq512))) (fun h => (Ne.symm hadj_0_1) (heq685.symm.trans (h.trans heq687))) (fun h => (Ne.symm hadj_0_6) (heq512.symm.trans (h.trans heq687)))
          · have heq688 : c 1 = c 0 := (hbr682.trans heq678)
            exact hadj_0_1 heq688.symm
          · have heq689 : c 3 = c 0 := (hbr682.trans heq678)
            exact nb3_not_all_ne hc hnb_4 (fun h => hneq681 (heq689.symm.trans h)) (fun h => hadj_0_6 (heq689.symm.trans (h.trans heq654))) (fun h => hadj_5_6 (h.trans heq654))
      · have heq692 : c 10 = c 2 := (hbr647).symm
        have hneq693 : c 2 ≠ c 8 := fun h => hadj_8_10 (h.symm.trans heq692.symm)
        rcases nb3_trichotomy hc hnb_12 with hbr695 | hbr695 | hbr695
        · have heq696 : c 6 = c 5 := ((hbr695.trans heq512)).symm
          exact hadj_5_6 heq696.symm
        · have heq697 : c 5 = c 2 := (hbr695.trans heq692)
          have hneq698 : c 2 ≠ c 4 := fun h => hadj_4_5 (h.symm.trans heq697.symm)
          have hneq699 : c 2 ≠ c 6 := fun h => hadj_5_6 (heq697.trans h)
          rcases nb3_trichotomy hc hnb_9 with hbr700 | hbr700 | hbr700
          · have heq701 : c 6 = c 2 := ((hbr700.trans heq512)).symm
            exact hneq699 heq701.symm
          · have heq702 : c 11 = c 2 := (hbr700).symm
            have hneq703 : c 2 ≠ c 13 := fun h => hadj_11_13 (heq702.trans h)
            have heq704 : c 13 = c 1 := ((nb3_two_ne_forces_eq_02 hc hnb_8 (fun h => hadj_1_2 (h.trans heq692)) (fun h => hneq703 (heq692.symm.trans h)))).symm
            have heq706 : c 2 = c 0 := (((nb3_two_ne_forces_eq_01 hc hnb_6 (fun h => hadj_0_1 (h.trans heq704)) (fun h => (Ne.symm hadj_1_2) (heq697.symm.trans (h.trans heq704)))).trans heq697)).symm
            have heq709 : c 11 = c 0 := heq702.trans heq706
            have hneq711 : c 0 ≠ c 9 := fun h => hadj_2_9 (heq706.trans h)
            have hneq712 : c 0 ≠ c 4 := fun h => hneq698 (heq706.trans h)
            have heq714 : c 9 = c 4 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq711 (fun h => hneq712 (h.trans heq644))).trans heq644)
            have hneq715 : c 0 ≠ c 4 := fun h => hneq711 (h.trans heq714.symm)
            have hneq716 : c 4 ≠ c 6 := fun h => hneq513 (h.symm.trans heq714.symm)
            have hneq717 : c 1 ≠ c 4 := fun h => ((nb3_eq_forces_ne_0 hc hnb_11 heq714.symm)) (heq704.trans h)
            have heq718 : c 3 = c 1 := ((nb3_two_ne_forces_eq_01 hc hnb_2 (fun h => hneq717 (h.trans heq714)) (fun h => hadj_3_4 (h.trans heq714)))).symm
            have hneq719 : c 1 ≠ c 4 := fun h => hadj_3_4 (heq718.trans h)
            have heq720 : c 8 = c 4 := ((nb3_two_ne_forces_eq_12 hc hnb_10 (fun h => hadj_1_8 (heq718.symm.trans h)) (fun h => hneq719 (heq718.symm.trans (h.trans heq644)))).trans heq644)
            exact nb3_not_all_ne hc hnb_13 (fun h => (Ne.symm hneq716) (h.trans heq720)) (fun h => (Ne.symm hadj_0_6) (h.trans heq709)) (fun h => (Ne.symm hneq715) (heq720.symm.trans (h.trans heq709)))
          · have heq722 : c 11 = c 6 := ((heq512.symm.trans hbr700)).symm
            have heq724 : c 6 = c 3 := (((nb3_two_ne_forces_eq_02 hc hnb_4 (fun h => (Ne.symm hadj_2_3) (h.trans heq697)) (fun h => hneq699 (heq697.symm.trans (h.trans heq722)))).trans heq722)).symm
            have heq726 : c 11 = c 3 := heq722.trans heq724
            have hneq729 : c 3 ≠ c 9 := fun h => hneq513 (heq724.trans h)
            have hneq730 : c 1 ≠ c 3 := fun h => hneq515 (h.trans heq724.symm)
            have heq731 : c 9 = c 1 := ((nb3_two_ne_forces_eq_02 hc hnb_2 hneq730 hneq729)).symm
            have hneq733 : c 3 ≠ c 8 := fun h => ((nb3_eq_forces_ne_1 hc hnb_13 (heq724.trans heq726.symm))) (h.symm.trans heq724.symm)
            have heq734 : c 8 = c 4 := ((nb3_two_ne_forces_eq_12 hc hnb_10 hneq733 (fun h => hadj_3_4 (h.trans heq644))).trans heq644)
            have hneq735 : c 1 ≠ c 4 := fun h => hadj_1_8 (h.trans heq734.symm)
            have hneq736 : c 4 ≠ c 13 := fun h => hadj_8_13 (heq734.trans h)
            have heq737 : c 4 = c 0 := (((nb3_two_ne_forces_eq_02 hc hnb_7 (fun h => hadj_0_1 (h.trans heq731)) (fun h => hneq735 (heq731.symm.trans (h.trans heq644)))).trans heq644)).symm
            have hneq740 : c 0 ≠ c 2 := fun h => hneq698 (h.symm.trans heq737.symm)
            have hneq741 : c 0 ≠ c 13 := fun h => hneq736 (heq737.trans h)
            have heq742 : c 13 = c 2 := ((heq697.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_6 (fun h => hneq740 (h.trans heq697)) hneq741))).symm
            exact nb3_not_all_ne hc hnb_11 (fun h => hadj_0_1 (heq737.symm.trans (h.trans heq731))) (fun h => hneq740 (heq737.symm.trans (h.trans heq742))) (fun h => hadj_1_2 (heq731.symm.trans (h.trans heq742)))
        · have heq743 : c 6 = c 2 := (heq512.symm.trans (hbr695.trans heq692))
          have heq744 : c 7 = c 2 := heq512.trans heq743
          have hneq745 : c 0 ≠ c 2 := fun h => hadj_0_6 (h.trans heq743.symm)
          have hneq747 : c 2 ≠ c 13 := fun h => hadj_6_13 (heq743.trans h)
          have heq749 : c 8 = c 0 := ((nb3_two_ne_forces_eq_02 hc hnb_1 hneq745 hneq693)).symm
          have heq751 : c 13 = c 1 := ((nb3_two_ne_forces_eq_02 hc hnb_8 (fun h => hadj_1_2 (h.trans heq692)) (fun h => hneq747 (heq692.symm.trans h)))).symm
          have hneq753 : c 2 ≠ c 11 := fun h => ((nb3_eq_forces_ne_0 hc hnb_9 heq744.symm)) h.symm
          have heq754 : c 11 = c 0 := ((heq749.symm.trans (nb3_two_ne_forces_eq_12 hc hnb_13 (fun h => (Ne.symm hneq745) (heq743.symm.trans (h.trans heq749))) (fun h => hneq753 (heq743.symm.trans h))))).symm
          have hneq755 : c 0 ≠ c 4 := fun h => hadj_4_11 (h.symm.trans heq754.symm)
          have hneq756 : c 0 ≠ c 9 := fun h => hadj_9_11 (h.symm.trans heq754.symm)
          have heq757 : c 9 = c 4 := ((nb3_two_ne_forces_eq_12 hc hnb_7 hneq756 (fun h => hneq755 (h.trans heq644))).trans heq644)
          have heq759 : c 3 = c 0 := ((nb3_two_ne_forces_eq_01 hc hnb_10 (fun h => hadj_3_4 (h.trans heq644)) (fun h => hneq755 (heq749.symm.trans (h.trans heq644)))).trans heq749)
          have hneq760 : c 0 ≠ c 4 := fun h => hadj_3_4 (heq759.trans h)
          have heq761 : c 4 = c 1 := (((nb3_two_ne_forces_eq_02 hc hnb_2 (fun h => (Ne.symm hadj_0_1) (h.trans heq759)) (fun h => hneq760 (heq759.symm.trans (h.trans heq757)))).trans heq757)).symm
          have hneq764 : c 1 ≠ c 5 := fun h => hadj_4_5 (heq761.trans h)
          have hneq765 : c 0 ≠ c 5 := fun h => ((nb3_eq_forces_ne_1 hc hnb_4 (heq759.trans heq754.symm))) (h.symm.trans heq759.symm)
          exact nb3_not_all_ne hc hnb_6 hneq765 (fun h => hadj_0_1 (h.trans heq751)) (fun h => (Ne.symm hneq764) (h.trans heq751))
      · have heq766 : c 10 = c 4 := (hbr647).symm
        exact hneq646 heq766.symm
    · have heq767 : c 12 = c 6 := (hbr516).symm
      exact hneq514 heq767.symm

/-! ### Part 5: Subgraph Invariants, Pairwise Non-Isomorphism at Order 10, & Girth-5 Main Theorem -/

theorem G10a_orderedTriangleCount : orderedTriangleCount G10a = 18 := by decide

theorem G10b_orderedTriangleCount : orderedTriangleCount G10b = 12 := by decide

theorem G10c_orderedTriangleCount : orderedTriangleCount G10c = 6 := by decide

theorem GP72_orderedTriangleCount : orderedTriangleCount GP72 = 0 := by decide

theorem G10a_not_diamondFree : ¬ IsDiamondFree G10a := by
  intro h
  exact h 1 3 (by decide) 0 (by decide) (by decide) 2 (by decide) (by decide) (by decide)

theorem G10b_diamondFree : IsDiamondFree G10b := by
  unfold IsDiamondFree; decide

theorem G10c_diamondFree : IsDiamondFree G10c := by
  unfold IsDiamondFree; decide

/-- `G10a` and `G10b` are non-isomorphic (`18` vs `12` ordered triangles). -/
theorem G10a_not_iso_G10b : IsEmpty (G10a ≃g G10b) := by
  refine ⟨fun e => ?_⟩
  have h := orderedTriangleCount_iso_invariant e
  rw [G10a_orderedTriangleCount, G10b_orderedTriangleCount] at h
  exact absurd h (by decide)

/-- `G10a` and `G10c` are non-isomorphic (`18` vs `6` ordered triangles). -/
theorem G10a_not_iso_G10c : IsEmpty (G10a ≃g G10c) := by
  refine ⟨fun e => ?_⟩
  have h := orderedTriangleCount_iso_invariant e
  rw [G10a_orderedTriangleCount, G10c_orderedTriangleCount] at h
  exact absurd h (by decide)

/-- `G10b` and `G10c` are non-isomorphic (`12` vs `6` ordered triangles). -/
theorem G10b_not_iso_G10c : IsEmpty (G10b ≃g G10c) := by
  refine ⟨fun e => ?_⟩
  have h := orderedTriangleCount_iso_invariant e
  rw [G10b_orderedTriangleCount, G10c_orderedTriangleCount] at h
  exact absurd h (by decide)

/-- `GP(7, 2)` is strictly triangle-free (`CliqueFree 3`). -/
theorem GP72_cliqueFree_three : GP72.CliqueFree 3 :=
  cliqueFree_three_of_no_adj_triangle GP72 (by decide)

/-- `GP(7, 2)` is strictly 4-cycle-free (`IsFourCycleFree GP72`). -/
theorem GP72_fourCycleFree : IsFourCycleFree GP72 := by
  unfold IsFourCycleFree; decide

/-- `GP(7, 2)` is diamond-free. -/
theorem GP72_diamondFree : IsDiamondFree GP72 := by
  unfold IsDiamondFree; decide

/-- Explicit 5-cycle `0 - 1 - 2 - 9 - 7 - 0` in `GP(7, 2)`, establishing exact girth `5`
together with `GP72_cliqueFree_three` and `GP72_fourCycleFree`. -/
theorem GP72_has_five_cycle :
    GP72.Adj 0 1 ∧ GP72.Adj 1 2 ∧ GP72.Adj 2 9 ∧ GP72.Adj 9 7 ∧ GP72.Adj 7 0 := by
  decide

/-- **Main Girth-5 Obstruction Theorem (Refutation of the Triangle-Free & Girth-5 Bridgeless
Cubic 2-Homogeneous Colouring Sub-Conjectures):**
There exists a finite connected, 3-regular, bridgeless, triangle-free (`CliqueFree 3`), and
4-cycle-free (`IsFourCycleFree`) simple graph (namely `GP(7, 2)` on `Fin 14`, of exact girth `5`)
that has no 2-homogeneous colouring for any colour alphabet `α`. -/
theorem exists_girthFive_bridgeless_cubic_no_2hom :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      n = 14 ∧
      G.Connected ∧
      G.IsRegularOfDegree 3 ∧
      (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) ∧
      G.CliqueFree 3 ∧
      IsFourCycleFree G ∧
      ∀ {α : Type} [DecidableEq α] (c : Fin n → α), ¬ IsHomogeneousColoring G 2 c := by
  refine ⟨14, GP72, inferInstance, rfl, GP72_connected, GP72_regular, GP72_bridgeless,
    GP72_cliqueFree_three, GP72_fourCycleFree, ?_⟩
  intro α _ c
  exact GP72_no_2hom c

/-- Triangle-free witness threshold consequence: even restricting Problem 5.2 to girth-5
(triangle-free and 4-cycle-free) connected bridgeless cubic graphs requires `14 ≤ N`. -/
theorem homogeneous_colouring_bridgeless_girthFive_threshold_ge_14
    (N : ℕ) (hN : HomogeneousColouringBridgelessBound N) :
    14 ≤ N := by
  by_contra hlt
  have hcard : N < Fintype.card (Fin 14) := by
    simpa [Fintype.card_fin] using Nat.lt_of_not_ge hlt
  obtain ⟨c, hc⟩ := hN (Fin 14) GP72 hcard GP72_connected GP72_regular GP72_bridgeless
  exact GP72_no_2hom c hc

end ConcreteObstructions

end Arxiv.«2511.02892».Track9
