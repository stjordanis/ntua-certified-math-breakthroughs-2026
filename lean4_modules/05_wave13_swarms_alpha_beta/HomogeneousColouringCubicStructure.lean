/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option linter.style.longLine false

/-!
# Homogeneous Colourings of Graphs and Cubic Graphs

Standalone Lean 4.33.1 formalization for `FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean`
(B. Lužar and R. Soták, *Homogeneous coloring of cubic graphs*, Problems 5.1 & 5.2 in
arXiv:2511.02892 (2025)).

## Main Results

- **Tier 1 (`exists_isHomogeneousColoring_one_iff_twoColorable`):**
  Exact characterization of `1`-homogeneous colorability: a finite simple graph with no isolated
  vertices has a `1`-homogeneous coloring iff it is bipartite (2-colorable).
- **Tier 1 (`not_isHomogeneousColoring_two_of_triangle_in_neighbor`):**
  General `K_4`-obstruction: any graph containing a vertex whose open neighborhood contains a
  triangle (`K_3`) admits no `2`-homogeneous coloring over any color type.
- **Tier 1 (`cubic_twoHomogeneous_majority_minority`, `cubic_twoHomogeneous_double_counting`,
  `cubic_twoHomogeneous_colorClass_parity`, `cubic_threeColor_twoHomogeneous_bounds`):**
  Local majority/minority color decomposition for every vertex of a `2`-homogeneously colored cubic
  graph, global double-counting identity `3 * |V_a| = 2 * |Maj_a| + |Min_a|`, parity law
  `|V_a| ≡ |Min_a| (mod 2)`, and sharp color-class density bounds `|V| / 4 ≤ |V_a| ≤ 2|V| / 5`
  for every `3`-color `2`-homogeneous coloring of a cubic graph.
- **Tier 1 (`prismGraph_homogeneous_colouring_four`, `prismGraph_three_div_three_color`):**
  Complete proof of Problem 5.1 (`homogeneous_colouring_four`) for ALL cubic prism graphs
  `C_n □ K_2` (`n ≥ 3`), covering both bipartite even prisms and the infinite family of
  non-bipartite odd prisms, plus `3`-colorability whenever `3 ∣ n`.
- **Tier 2 (`petersenGraph_twoHomogeneous_four`, `petersenGraph_not_twoHomogeneous_three`):**
  Kernel-verified analysis of the Petersen graph (non-bipartite, connected, cubic): admits a
  `4`-color `2`-homogeneous coloring but NO `3`-color `2`-homogeneous coloring.

Note: Problems 5.1 (`homogeneous_colouring_four` for arbitrary cubic graphs) and 5.2
(`homogeneous_colouring_bridgeless`) remain open in general.
-/

namespace Wave13.HomogeneousColouringCubicStructure

open SimpleGraph

/-! ## Verbatim Definition from `FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean` -/

section CoreDef

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- The map `c` is a *`k`-homogeneous colouring* of `G` if it is a proper colouring and exactly
`k` colours appear in the open neighbourhood of every vertex. -/
def IsHomogeneousColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V → α) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, ((G.neighborFinset v).image c).card = k

instance (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V → α) [DecidableEq V] :
    Decidable (IsHomogeneousColoring G k c) := by
  unfold IsHomogeneousColoring
  infer_instance

/-- Composing a `k`-homogeneous coloring with an injective relabeling preserves `k`-homogeneity. -/
theorem IsHomogeneousColoring.comp_injective {β : Type*} [DecidableEq β]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {c : V → α} {f : α → β}
    (hc : IsHomogeneousColoring G k c) (hf : Function.Injective f) :
    IsHomogeneousColoring G k (f ∘ c) := by
  refine ⟨fun u v huv => fun heq => hc.1 u v huv (hf heq), fun v => ?_⟩
  rw [← Finset.image_image, Finset.card_image_of_injective _ hf]
  exact hc.2 v

end CoreDef

/-! ## Tier 1: Exact `1`-Homogeneous = Bipartite (2-Colorable) Characterization -/

section OneHomogeneous

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- In a `1`-homogeneous coloring, any two neighbors of the same vertex receive the same color. -/
theorem adj_adj_color_eq_of_oneHomogeneous {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → α}
    (hc : IsHomogeneousColoring G 1 c) {u w x : V} (h1 : G.Adj u w) (h2 : G.Adj w x) :
    c u = c x := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hc.2 w)
  have hu_mem : c u ∈ (G.neighborFinset w).image c :=
    Finset.mem_image_of_mem c ((G.mem_neighborFinset w u).mpr h1.symm)
  have hx_mem : c x ∈ (G.neighborFinset w).image c :=
    Finset.mem_image_of_mem c ((G.mem_neighborFinset w x).mpr h2)
  rw [ha, Finset.mem_singleton] at hu_mem hx_mem
  rw [hu_mem, hx_mem]

/-- Along any walk in a `1`-homogeneously colored graph, vertices at even distance share the start
vertex's color, and vertices at odd distance share the color of any neighbor of the start vertex. -/
theorem walk_color_parity_of_oneHomogeneous {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → α}
    (hc : IsHomogeneousColoring G 1 c) {u v : V} (p : G.Walk u v) :
    ∀ a : V, G.Adj a u → (Even p.length → c v = c u) ∧ (Odd p.length → c v = c a) := by
  induction p with
  | nil =>
    intro a _
    refine ⟨fun _ => rfl, fun hodd => ?_⟩
    simp at hodd
  | @cons u w v huw p' ih =>
    intro a hau
    have ih' := ih u huw
    refine ⟨fun heven => ?_, fun hodd => ?_⟩
    · have hp'_odd : Odd p'.length := by
        rw [Walk.length_cons] at heven
        rcases heven with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      exact ih'.2 hp'_odd
    · have hp'_even : Even p'.length := by
        rw [Walk.length_cons] at hodd
        rcases hodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      have hcw : c v = c w := ih'.1 hp'_even
      have hwa : c w = c a := (adj_adj_color_eq_of_oneHomogeneous hc hau huw).symm
      rw [hcw, hwa]

/-- Any proper `2`-coloring of a graph with no isolated vertices is `1`-homogeneous. -/
theorem isHomogeneousColoring_one_of_coloring_fin2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, 0 < G.degree v) (f : G.Coloring (Fin 2)) :
    IsHomogeneousColoring G 1 (fun v => f v) := by
  refine ⟨fun u v huv => f.valid huv, fun v => ?_⟩
  have hne : (G.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
  obtain ⟨w₀, hw₀⟩ := hne
  have hsub : (G.neighborFinset v).image (fun u => f u) = {f w₀} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : f v ≠ f w := f.valid ((G.mem_neighborFinset v w).mp hw)
      have h2 : f v ≠ f w₀ := f.valid ((G.mem_neighborFinset v w₀).mp hw₀)
      have hfv := (f v).isLt
      have hfw := (f w).isLt
      have hfw0 := (f w₀).isLt
      apply Fin.ext
      have h1' : (f v).val ≠ (f w).val := fun h => h1 (Fin.ext h)
      have h2' : (f v).val ≠ (f w₀).val := fun h => h2 (Fin.ext h)
      omega
    · rintro rfl
      exact ⟨w₀, hw₀, rfl⟩
  rw [hsub, Finset.card_singleton]

/-- **Tier 1 Characterization Theorem:**
A finite simple graph without isolated vertices admits a `1`-homogeneous coloring (with any number
of colors in `ℕ`) if and only if it is bipartite (2-colorable). -/
theorem exists_isHomogeneousColoring_one_iff_twoColorable
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) :
    (∃ c : V → ℕ, IsHomogeneousColoring G 1 c) ↔ Nonempty (G.Coloring (Fin 2)) := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let rep : V → V := fun v => Quot.out (G.connectedComponentMk v)
    let f : V → Fin 2 := fun v => if c v = c (rep v) then 0 else 1
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v huv
    have hrep : rep u = rep v := by
      dsimp only [rep]
      congr 1
      exact SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
    have hreach : G.Reachable (rep u) u := by
      have hmk : G.connectedComponentMk (rep u) = G.connectedComponentMk u :=
        Quot.out_eq (G.connectedComponentMk u)
      exact SimpleGraph.ConnectedComponent.exact hmk
    obtain ⟨p⟩ := hreach
    have hne_rep : (G.neighborFinset (rep u)).Nonempty :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg (rep u))
    obtain ⟨a, ha⟩ := hne_rep
    have har : G.Adj a (rep u) := ((G.mem_neighborFinset (rep u) a).mp ha).symm
    have hpar := walk_color_parity_of_oneHomogeneous hc p a har
    by_cases heven : Even p.length
    · have hcu : c u = c (rep u) := hpar.1 heven
      have hcv : c v ≠ c (rep u) := fun h => hc.1 u v huv (by rw [hcu, h])
      dsimp only [f]
      rw [← hrep, if_pos hcu, if_neg hcv]
      decide
    · have hodd : Odd p.length := Nat.not_even_iff_odd.mp heven
      have hcu_a : c u = c a := hpar.2 hodd
      have hcu : c u ≠ c (rep u) := by
        rw [hcu_a]
        exact hc.1 a (rep u) har
      let q : G.Walk (rep u) v := p.concat huv
      have hq_even : Even q.length := by
        rw [Walk.length_concat]
        rcases hodd with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      have hcv : c v = c (rep u) := (walk_color_parity_of_oneHomogeneous hc q a har).1 hq_even
      dsimp only [f]
      rw [← hrep, if_neg hcu, if_pos hcv]
      decide
  · rintro ⟨f⟩
    refine ⟨fun v => (f v).val, ?_⟩
    exact (isHomogeneousColoring_one_of_coloring_fin2 hdeg f).comp_injective Fin.val_injective

/-- Equivalent `Fin 2` formulation of the `1`-homogeneous characterization. -/
theorem exists_isHomogeneousColoring_one_iff_fin2
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) :
    (∃ c : V → ℕ, IsHomogeneousColoring G 1 c) ↔ (∃ c : V → Fin 2, IsHomogeneousColoring G 1 c) := by
  constructor
  · intro h
    obtain ⟨f⟩ := (exists_isHomogeneousColoring_one_iff_twoColorable G hdeg).mp h
    exact ⟨fun v => f v, isHomogeneousColoring_one_of_coloring_fin2 hdeg f⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun v => (c v).val, hc.comp_injective Fin.val_injective⟩

end OneHomogeneous

/-! ## Tier 1: `K_4`-Obstruction & Cubic `2`-Homogeneous Local/Global Structure -/

section CubicStructure

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

omit [DecidableEq V] in
/-- **Tier 1 Obstruction Theorem (`K_4`-free condition):**
If a graph has a vertex `v` with three mutually adjacent neighbors `x, y, z` (forming a `K_4`),
then `G` admits NO `2`-homogeneous coloring over ANY color type `α`. -/
theorem not_isHomogeneousColoring_two_of_triangle_in_neighbor
    (G : SimpleGraph V) [DecidableRel G.Adj] {v x y z : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (c : V → α) :
    ¬ IsHomogeneousColoring G 2 c := by
  rintro ⟨hprop, hhom⟩
  have hcx : c x ∈ (G.neighborFinset v).image c :=
    Finset.mem_image_of_mem c ((G.mem_neighborFinset v x).mpr hvx)
  have hcy : c y ∈ (G.neighborFinset v).image c :=
    Finset.mem_image_of_mem c ((G.mem_neighborFinset v y).mpr hvy)
  have hcz : c z ∈ (G.neighborFinset v).image c :=
    Finset.mem_image_of_mem c ((G.mem_neighborFinset v z).mpr hvz)
  have hsub : ({c x, c y, c z} : Finset α) ⊆ (G.neighborFinset v).image c := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hcard3 : ({c x, c y, c z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hprop y z hyz]
    · simp [hprop x y hxy, hprop x z hxz]
  have hle := Finset.card_le_card hsub
  rw [hcard3, hhom v] at hle
  omega

/-- Corollary: `K_4` has no `2`-homogeneous coloring over any color type `α`. -/
theorem not_isHomogeneousColoring_completeGraph_four_any (c : Fin 4 → α) :
    ¬ IsHomogeneousColoring (⊤ : SimpleGraph (Fin 4)) 2 c :=
  not_isHomogeneousColoring_two_of_triangle_in_neighbor (⊤ : SimpleGraph (Fin 4))
    (v := 0) (x := 1) (y := 2) (z := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c

/-- The number of neighbors of `v` having color `a`. -/
def neighborColorCount (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) (v : V) (a : α) : ℕ :=
  ((G.neighborFinset v).filter fun w => c w = a).card

omit [Fintype V] in
/-- Helper: decomposing a `3`-element finset whose image under `c` has size `2`. -/
private theorem finset_card_three_image_two {s : Finset V} {c : V → α}
    (hs : s.card = 3) (him : (s.image c).card = 2) :
    ∃ a b : α, a ≠ b ∧ s.image c = {a, b} ∧
      (s.filter fun w => c w = a).card = 2 ∧
      (s.filter fun w => c w = b).card = 1 := by
  obtain ⟨x, y, hxy, him_eq⟩ := Finset.card_eq_two.mp him
  have hx_mem : x ∈ s.image c := by rw [him_eq]; simp
  have hy_mem : y ∈ s.image c := by rw [him_eq]; simp
  have hx_pos : 0 < (s.filter fun w => c w = x).card := by
    rw [Finset.card_pos]
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hx_mem
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hcw⟩⟩
  have hy_pos : 0 < (s.filter fun w => c w = y).card := by
    rw [Finset.card_pos]
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hy_mem
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hcw⟩⟩
  have hdisj : Disjoint (s.filter fun w => c w = x) (s.filter fun w => c w = y) := by
    rw [Finset.disjoint_left]
    intro w hwx hwy
    exact hxy ((Finset.mem_filter.mp hwx).2.symm.trans (Finset.mem_filter.mp hwy).2)
  have hunion : (s.filter fun w => c w = x) ∪ (s.filter fun w => c w = y) = s := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have hcw : c w ∈ s.image c := Finset.mem_image_of_mem c hw
      rw [him_eq, Finset.mem_insert, Finset.mem_singleton] at hcw
      rcases hcw with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hsum : (s.filter fun w => c w = x).card + (s.filter fun w => c w = y).card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hs]
  by_cases hx2 : (s.filter fun w => c w = x).card = 2
  · exact ⟨x, y, hxy, him_eq, hx2, by omega⟩
  · have hx1 : (s.filter fun w => c w = x).card = 1 := by omega
    have hy2 : (s.filter fun w => c w = y).card = 2 := by omega
    exact ⟨y, x, hxy.symm, by rw [him_eq, Finset.pair_comm], hy2, hx1⟩

/-- **Tier 1 Local Partition Theorem:**
In any `2`-homogeneous coloring of a cubic graph, every vertex `v` has a UNIQUE majority color `a`
appearing twice in `N(v)` and a UNIQUE minority color `b` appearing once in `N(v)`, both distinct
from `c v`, and every other color appears `0` times in `N(v)`. -/
theorem cubic_twoHomogeneous_majority_minority {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {c : V → α} (hc : IsHomogeneousColoring G 2 c) (v : V) :
    ∃ a b : α, a ≠ b ∧ c v ≠ a ∧ c v ≠ b ∧
      (G.neighborFinset v).image c = {a, b} ∧
      neighborColorCount G c v a = 2 ∧
      neighborColorCount G c v b = 1 ∧
      ∀ d : α, d ≠ a → d ≠ b → neighborColorCount G c v d = 0 := by
  have hs : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree]
    exact hreg v
  obtain ⟨a, b, hab, him, ha2, hb1⟩ := finset_card_three_image_two hs (hc.2 v)
  have hca : c v ≠ a := by
    have ha_mem : a ∈ (G.neighborFinset v).image c := by rw [him]; simp
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp ha_mem
    rw [← hcw]
    exact hc.1 v w ((G.mem_neighborFinset v w).mp hw)
  have hcb : c v ≠ b := by
    have hb_mem : b ∈ (G.neighborFinset v).image c := by rw [him]; simp
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hb_mem
    rw [← hcw]
    exact hc.1 v w ((G.mem_neighborFinset v w).mp hw)
  refine ⟨a, b, hab, hca, hcb, him, ha2, hb1, ?_⟩
  intro d hda hdb
  rw [neighborColorCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcw
  have hmem : d ∈ (G.neighborFinset v).image c := Finset.mem_image.mpr ⟨w, hw, hcw⟩
  rw [him, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact hda rfl
  · exact hdb rfl

/-- In a `2`-homogeneously colored cubic graph, every vertex sees any fixed color `a` either
`0`, `1`, or `2` times in its neighborhood. -/
theorem cubic_twoHomogeneous_count_cases {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {c : V → α} (hc : IsHomogeneousColoring G 2 c) (v : V) (a : α) :
    neighborColorCount G c v a = 0 ∨
      neighborColorCount G c v a = 1 ∨
      neighborColorCount G c v a = 2 := by
  obtain ⟨x, y, _, _, _, _, hx2, hy1, hzero⟩ := cubic_twoHomogeneous_majority_minority hreg hc v
  by_cases hax : a = x
  · subst hax; exact Or.inr (Or.inr hx2)
  · by_cases hay : a = y
    · subst hay; exact Or.inr (Or.inl hy1)
    · exact Or.inl (hzero a hax hay)

/-- **Tier 1 Global Double-Counting Identity:**
In any `2`-homogeneous coloring `c` of a cubic graph `G`, for every color `a`:
`3 * |V_a| = 2 * |Maj_a| + |Min_a|`,
where `V_a = {v | c v = a}`, `Maj_a = {v | neighborColorCount G c v a = 2}`, and
`Min_a = {v | neighborColorCount G c v a = 1}`. -/
theorem cubic_twoHomogeneous_double_counting {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {c : V → α} (hc : IsHomogeneousColoring G 2 c) (a : α) :
    let Va := Finset.univ.filter fun v => c v = a
    let Maja := Finset.univ.filter fun v => neighborColorCount G c v a = 2
    let Mina := Finset.univ.filter fun v => neighborColorCount G c v a = 1
    3 * Va.card = 2 * Maja.card + Mina.card := by
  intro Va Maja Mina
  have hLHS : ∑ u ∈ Va, G.degree u = 3 * Va.card := by
    calc
      ∑ u ∈ Va, G.degree u = ∑ _u ∈ Va, 3 := Finset.sum_congr rfl fun u _ => hreg u
      _ = Va.card * 3 := by simp
      _ = 3 * Va.card := Nat.mul_comm _ _
  have hswap : ∑ u ∈ Va, G.degree u = ∑ v : V, neighborColorCount G c v a := by
    calc
      ∑ u ∈ Va, G.degree u
          = ∑ u ∈ Va, (G.neighborFinset u).card :=
            Finset.sum_congr rfl fun u _ => (G.card_neighborFinset_eq_degree u).symm
      _ = ∑ u : V, if c u = a then (G.neighborFinset u).card else 0 := by
            dsimp only [Va]
            rw [Finset.sum_filter]
      _ = ∑ u : V, ∑ v : V, if c u = a ∧ G.Adj u v then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hcu : c u = a
            · rw [if_pos hcu]
              simp only [hcu, true_and]
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
              have hfilt : Finset.univ.filter (fun v => G.Adj u v) = G.neighborFinset u := by
                ext v
                simp [G.mem_neighborFinset]
              rw [hfilt]
            · simp [hcu]
      _ = ∑ v : V, ∑ u : V, if c u = a ∧ G.Adj u v then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, neighborColorCount G c v a := by
            apply Finset.sum_congr rfl
            intro v _
            rw [neighborColorCount, Finset.card_eq_sum_ones, ← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun u => c u = a ∧ G.Adj u v) =
                (G.neighborFinset v).filter (fun u => c u = a) := by
              ext u
              simp [G.mem_neighborFinset, and_comm, G.adj_comm]
            rw [hfilt]
  have hRHS : ∑ v : V, neighborColorCount G c v a = 2 * Maja.card + Mina.card := by
    have hsplit : ∀ v : V, neighborColorCount G c v a =
        (if neighborColorCount G c v a = 2 then 2 else 0) +
        (if neighborColorCount G c v a = 1 then 1 else 0) := by
      intro v
      rcases cubic_twoHomogeneous_count_cases hreg hc v a with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
    calc
      ∑ v : V, neighborColorCount G c v a
          = ∑ v : V, ((if neighborColorCount G c v a = 2 then 2 else 0) +
              (if neighborColorCount G c v a = 1 then 1 else 0)) :=
            Finset.sum_congr rfl fun v _ => hsplit v
      _ = (∑ v : V, if neighborColorCount G c v a = 2 then 2 else 0) +
          (∑ v : V, if neighborColorCount G c v a = 1 then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ _v ∈ Maja, 2) + (∑ _v ∈ Mina, 1) := by
            dsimp only [Maja, Mina]
            rw [← Finset.sum_filter, ← Finset.sum_filter]
      _ = 2 * Maja.card + Mina.card := by simp [Nat.mul_comm]
  rw [← hLHS, hswap, hRHS]

/-- **Tier 1 Parity Identity:**
For every color `a` in a `2`-homogeneous coloring of a cubic graph, `|V_a|` and `|Min_a|`
have the same parity. -/
theorem cubic_twoHomogeneous_colorClass_parity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {c : V → α} (hc : IsHomogeneousColoring G 2 c) (a : α) :
    (Finset.univ.filter fun v => c v = a).card % 2 =
      (Finset.univ.filter fun v => neighborColorCount G c v a = 1).card % 2 := by
  have h := cubic_twoHomogeneous_double_counting hreg hc a
  dsimp only at h
  omega

/-- **Tier 1 Sharp Density Bounds for `3`-Color `2`-Homogeneous Colorings of Cubic Graphs:**
If a cubic graph on `V` admits a `3`-color `2`-homogeneous coloring `c : V → Fin 3`, then every
color class `V_a` satisfies `|V| ≤ 4 * |V_a|` and `5 * |V_a| ≤ 2 * |V|`. -/
theorem cubic_threeColor_twoHomogeneous_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {c : V → Fin 3} (hc : IsHomogeneousColoring G 2 c) (a : Fin 3) :
    let Va := Finset.univ.filter fun v => c v = a
    Fintype.card V ≤ 4 * Va.card ∧ 5 * Va.card ≤ 2 * Fintype.card V := by
  intro Va
  let Maja := Finset.univ.filter fun v => neighborColorCount G c v a = 2
  let Mina := Finset.univ.filter fun v => neighborColorCount G c v a = 1
  have hdc : 3 * Va.card = 2 * Maja.card + Mina.card :=
    cubic_twoHomogeneous_double_counting hreg hc a
  have hpart : ∀ v : V, (c v = a ∧ neighborColorCount G c v a = 0) ∨
      (c v ≠ a ∧ (neighborColorCount G c v a = 1 ∨ neighborColorCount G c v a = 2)) := by
    intro v
    obtain ⟨x, y, hxy, hvx, hvy, _, hx2, hy1, hzero⟩ :=
      cubic_twoHomogeneous_majority_minority hreg hc v
    by_cases hcv : c v = a
    · refine Or.inl ⟨hcv, hzero a ?_ ?_⟩
      · intro h; exact hvx (hcv.trans h)
      · intro h; exact hvy (hcv.trans h)
    · refine Or.inr ⟨hcv, ?_⟩
      have hax_or_ay : a = x ∨ a = y := by
        have ha_lt := a.isLt
        have hx_lt := x.isLt
        have hy_lt := y.isLt
        have hv_lt := (c v).isLt
        have h1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        have h2 : (c v).val ≠ x.val := fun h => hvx (Fin.ext h)
        have h3 : (c v).val ≠ y.val := fun h => hvy (Fin.ext h)
        have h4 : (c v).val ≠ a.val := fun h => hcv (Fin.ext h)
        by_cases hax : a.val = x.val
        · exact Or.inl (Fin.ext hax)
        · exact Or.inr (Fin.ext (by omega))
      rcases hax_or_ay with rfl | rfl
      · exact Or.inr hx2
      · exact Or.inl hy1
  have hdisj1 : Disjoint Va Maja := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    rcases hpart v with ⟨_, h0⟩ | ⟨hne, _⟩
    · omega
    · exact hne h1
  have hdisj2 : Disjoint (Va ∪ Maja) Mina := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h2 := (Finset.mem_filter.mp hv2).2
    rcases Finset.mem_union.mp hv1 with hv | hm
    · have h1 := (Finset.mem_filter.mp hv).2
      rcases hpart v with ⟨_, h0⟩ | ⟨hne, _⟩
      · omega
      · exact hne h1
    · have hm2 := (Finset.mem_filter.mp hm).2
      omega
  have hunion : (Va ∪ Maja) ∪ Mina = Finset.univ := by
    ext v
    dsimp only [Va, Maja, Mina]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hpart v with ⟨hcv, _⟩ | ⟨_, h1 | h2⟩
    · exact Or.inl (Or.inl hcv)
    · exact Or.inr h1
    · exact Or.inl (Or.inr h2)
  have htotal : Va.card + Maja.card + Mina.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
        hunion, Finset.card_univ]
  omega

end CubicStructure

/-! ## Tier 1 Infinite Family: ALL Cubic Prism Graphs `C_n □ K_2` (`n ≥ 3`) -/

section PrismFamily

/-- Adjacency on the `n`-cycle `C_n` on `Fin n` (`n ≥ 3`). -/
def cycleAdj (n : ℕ) (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

instance (n : ℕ) : DecidableRel (cycleAdj n) := fun i j => by
  unfold cycleAdj
  infer_instance

/-- The cubic prism graph `C_n □ K_2` on `Fin n × Bool` for `n ≥ 3`. -/
def prismGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (Fin n × Bool) where
  Adj u v := (u.2 = v.2 ∧ cycleAdj n u.1 v.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨by
    rintro ⟨i, b⟩ ⟨j, b'⟩ (⟨hb, hc | hc⟩ | ⟨hi, hb⟩)
    · exact Or.inl ⟨hb.symm, Or.inr hc⟩
    · exact Or.inl ⟨hb.symm, Or.inl hc⟩
    · exact Or.inr ⟨hi.symm, hb.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, b⟩ (⟨_, hc | hc⟩ | ⟨_, hb⟩)
    · dsimp only [cycleAdj] at hc
      have hi := i.isLt
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hc; omega
      · have heq : i.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at hc; omega
    · dsimp only [cycleAdj] at hc
      have hi := i.isLt
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hc; omega
      · have heq : i.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at hc; omega
    · exact hb rfl⟩

instance (n : ℕ) (hn : 3 ≤ n) : DecidableRel (prismGraph n hn).Adj := fun u v => by
  unfold prismGraph
  infer_instance

/-- Next vertex on the `n`-cycle. -/
def nextFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Previous vertex on the `n`-cycle. -/
def prevFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

private theorem prevFin_next_mod {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((prevFin hn i).val + 1) % n = i.val := by
  have hi := i.isLt
  dsimp only [prevFin]
  by_cases hi0 : i.val = 0
  · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have hsub : i.val + n - 1 = n + (i.val - 1) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private theorem cycleAdj_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    cycleAdj n i j ↔ j = nextFin hn i ∨ j = prevFin hn i := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h.symm)
    · refine Or.inr (Fin.ext ?_)
      have hi := i.isLt
      have hj := j.isLt
      dsimp only [prevFin]
      by_cases hj1 : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hj1] at h
        have hsub : i.val + n - 1 = n + j.val := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      · have hjeq : j.val + 1 = n := by omega
        rw [hjeq, Nat.mod_self] at h
        rw [← h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (prevFin_next_mod hn i)

private theorem nextFin_ne_prevFin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextFin hn i ≠ prevFin hn i := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [nextFin, prevFin] at hval
  have hi := i.isLt
  by_cases hi0 : i.val = 0
  · rw [hi0] at hval
    simp only [Nat.zero_add] at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hval
    omega
  · by_cases hi1 : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi1] at hval
      have hsub : i.val + n - 1 = n + (i.val - 1) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have hieq : i.val + 1 = n := by omega
      rw [hieq, Nat.mod_self] at hval
      have hsub : i.val + n - 1 = n + (i.val - 1) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
      omega

theorem prismGraph_neighborFinset {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (b : Bool) :
    (prismGraph n hn).neighborFinset (i, b) =
      {(nextFin hn i, b), (prevFin hn i, b), (i, !b)} := by
  ext ⟨j, b'⟩
  rw [SimpleGraph.mem_neighborFinset]
  simp only [prismGraph, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rw [cycleAdj_iff hn i j]
  constructor
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, hne⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      cases b <;> cases b' <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · refine Or.inr ⟨rfl, ?_⟩
      cases b <;> decide

/-- Every prism graph `C_n □ K_2` (`n ≥ 3`) is cubic (`3`-regular). -/
theorem prismGraph_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (prismGraph n hn).IsRegularOfDegree 3 := by
  intro ⟨i, b⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, prismGraph_neighborFinset hn i b]
  have h1 : (nextFin hn i, b) ≠ (prevFin hn i, b) :=
    fun h => nextFin_ne_prevFin hn i (congrArg Prod.fst h)
  have h2 : (nextFin hn i, b) ≠ (i, !b) := by
    intro h
    have hb := congrArg Prod.snd h
    cases b <;> simp at hb
  have h3 : (prevFin hn i, b) ≠ (i, !b) := by
    intro h
    have hb := congrArg Prod.snd h
    cases b <;> simp at hb
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h3]
  · simp [h1, h2]

/-- Every prism graph `C_n □ K_2` (`n ≥ 3`) is connected. -/
theorem prismGraph_connected {n : ℕ} (hn : 3 ≤ n) :
    (prismGraph n hn).Connected := by
  have : Nonempty (Fin n × Bool) := ⟨(⟨0, by omega⟩, false)⟩
  refine Connected.mk ?_
  have hstep : ∀ (k : ℕ) (hk : k < n),
      (prismGraph n hn).Reachable (⟨0, by omega⟩, false) (⟨k, hk⟩, false) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (prismGraph n hn).Adj (⟨k, by omega⟩, false) (⟨k + 1, hk⟩, false) :=
        Or.inl ⟨rfl, Or.inl (Nat.mod_eq_of_lt hk)⟩
      exact (ih (by omega)).trans hadj.reachable
  have hreach0 : ∀ v : Fin n × Bool,
      (prismGraph n hn).Reachable (⟨0, by omega⟩, false) v := by
    rintro ⟨i, b⟩
    cases b with
    | false => exact hstep i.val i.isLt
    | true =>
      have hrung : (prismGraph n hn).Adj (i, false) (i, true) := Or.inr ⟨rfl, by simp⟩
      exact (hstep i.val i.isLt).trans hrung.reachable
  intro u v
  exact (hreach0 u).symm.trans (hreach0 v)

/-- Every odd prism graph `C_n □ K_2` (`Odd n`, `n ≥ 3`) is non-bipartite (not 2-colorable). -/
theorem prismGraph_odd_not_bipartite {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ Nonempty ((prismGraph n hn).Coloring (Fin 2)) := by
  rintro ⟨f⟩
  have hpar : ∀ (k : ℕ) (hk : k < n),
      (f (⟨k, hk⟩, false)).val = ((f (⟨0, by omega⟩, false)).val + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hlt := (f (⟨0, by omega⟩, false)).isLt
      omega
    | succ k ih =>
      intro hk
      have hadj : (prismGraph n hn).Adj (⟨k, by omega⟩, false) (⟨k + 1, hk⟩, false) :=
        Or.inl ⟨rfl, Or.inl (Nat.mod_eq_of_lt hk)⟩
      have hne : (f (⟨k, by omega⟩, false)).val ≠ (f (⟨k + 1, hk⟩, false)).val :=
        fun h => f.valid hadj (Fin.ext h)
      have hk_eq := ih (by omega)
      have hlt1 := (f (⟨k, by omega⟩, false)).isLt
      have hlt2 := (f (⟨k + 1, hk⟩, false)).isLt
      omega
  have hlast : (prismGraph n hn).Adj (⟨n - 1, by omega⟩, false) (⟨0, by omega⟩, false) := by
    refine Or.inl ⟨rfl, Or.inl ?_⟩
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  have hne : (f (⟨n - 1, by omega⟩, false)).val ≠ (f (⟨0, by omega⟩, false)).val :=
    fun h => f.valid hlast (Fin.ext h)
  have hval := hpar (n - 1) (by omega)
  rcases hodd with ⟨m, rfl⟩
  have hlt0 := (f (⟨0, by omega⟩, false)).isLt
  omega

private theorem card_triple_eq_two {α : Type*} [DecidableEq α] {a b c : α}
    (h : (a = b ∧ a ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ b ≠ a)) :
    ({a, b, c} : Finset α).card = 2 := by
  rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩
  · simp [hne]
  · rw [Finset.insert_comm]
    simp [hne.symm]
  · simp [hne.symm]

private theorem prism_isHomogeneous_iff {n : ℕ} (hn : 3 ≤ n) {α : Type*} [DecidableEq α]
    (c : Fin n × Bool → α) :
    IsHomogeneousColoring (prismGraph n hn) 2 c ↔
      ∀ i : Fin n, ∀ b : Bool,
        let c0 := c (i, b)
        let cN := c (nextFin hn i, b)
        let cP := c (prevFin hn i, b)
        let cR := c (i, !b)
        c0 ≠ cN ∧ c0 ≠ cP ∧ c0 ≠ cR ∧
          ((cN = cP ∧ cN ≠ cR) ∨ (cN = cR ∧ cN ≠ cP) ∨ (cP = cR ∧ cP ≠ cN)) := by
  constructor
  · intro hc i b
    have h1 : (prismGraph n hn).Adj (i, b) (nextFin hn i, b) :=
      Or.inl ⟨rfl, Or.inl rfl⟩
    have h2 : (prismGraph n hn).Adj (i, b) (prevFin hn i, b) :=
      Or.inl ⟨rfl, Or.inr (prevFin_next_mod hn i)⟩
    have h3 : (prismGraph n hn).Adj (i, b) (i, !b) :=
      Or.inr ⟨rfl, by cases b <;> simp⟩
    refine ⟨hc.1 _ _ h1, hc.1 _ _ h2, hc.1 _ _ h3, ?_⟩
    have him := hc.2 (i, b)
    rw [prismGraph_neighborFinset hn i b, Finset.image_insert, Finset.image_insert,
        Finset.image_singleton] at him
    by_cases hNP : c (nextFin hn i, b) = c (prevFin hn i, b)
    · by_cases hNR : c (nextFin hn i, b) = c (i, !b)
      · rw [hNP, ← hNP, hNR] at him
        simp at him
      · exact Or.inl ⟨hNP, hNR⟩
    · by_cases hNR : c (nextFin hn i, b) = c (i, !b)
      · exact Or.inr (Or.inl ⟨hNR, hNP⟩)
      · by_cases hPR : c (prevFin hn i, b) = c (i, !b)
        · exact Or.inr (Or.inr ⟨hPR, Ne.symm hNP⟩)
        · exfalso
          have hcard3 : ({c (nextFin hn i, b), c (prevFin hn i, b), c (i, !b)} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hPR]
            · simp [hNP, hNR]
          omega
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i, b⟩ ⟨j, b'⟩ hadj
      have hmem : (j, b') ∈ (prismGraph n hn).neighborFinset (i, b) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [prismGraph_neighborFinset hn i b] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hi := h i b
      rcases hmem with heq | heq | heq <;> rw [heq]
      · exact hi.1
      · exact hi.2.1
      · exact hi.2.2.1
    · rintro ⟨i, b⟩
      rw [prismGraph_neighborFinset hn i b, Finset.image_insert, Finset.image_insert,
          Finset.image_singleton]
      exact card_triple_eq_two (h i b).2.2.2

/-- **Tier 1 Theorem (`3 ∣ n` prisms are `3`-color `2`-homogeneous):**
Whenever `3 ∣ n` and `n ≥ 3`, the prism graph `C_n □ K_2` admits a `3`-color `2`-homogeneous
coloring. -/
theorem prismGraph_three_div_three_color {n : ℕ} (hn : 3 ≤ n) (hdiv : 3 ∣ n) :
    ∃ c : Fin n × Bool → Fin 3, IsHomogeneousColoring (prismGraph n hn) 2 c := by
  let c : Fin n × Bool → Fin 3 := fun p =>
    match p.2 with
    | false => ⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩
    | true => ⟨(p.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, (prism_isHomogeneous_iff hn c).mpr ?_⟩
  rcases hdiv with ⟨q, rfl⟩
  intro i b
  have hi := i.isLt
  have hnext_mod : (nextFin hn i).val % 3 = (i.val + 1) % 3 := by
    dsimp only [nextFin]
    by_cases hlt : i.val + 1 < 3 * q
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = 3 * q := by omega
      rw [heq, Nat.mod_self]
      omega
  have hprev_mod : (prevFin hn i).val % 3 = (i.val + 2) % 3 := by
    dsimp only [prevFin]
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 3 * q - 1 < 3 * q)]
      omega
    · have hsub : i.val + 3 * q - 1 = 3 * q + (i.val - 1) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < 3 * q)]
      omega
  cases b with
  | false =>
    dsimp only [c, Bool.not_false]
    have h1 : i.val % 3 ≠ (nextFin hn i).val % 3 := by omega
    have h2 : i.val % 3 ≠ (prevFin hn i).val % 3 := by omega
    have h3 : i.val % 3 ≠ (i.val + 1) % 3 := by omega
    have h4 : (nextFin hn i).val % 3 = (i.val + 1) % 3 := hnext_mod
    have h5 : (nextFin hn i).val % 3 ≠ (prevFin hn i).val % 3 := by omega
    refine ⟨fun h => h1 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h),
            fun h => h3 (congrArg Fin.val h),
            Or.inr (Or.inl ⟨Fin.ext h4, fun h => h5 (congrArg Fin.val h)⟩)⟩
  | true =>
    dsimp only [c, Bool.not_true]
    have h1 : (i.val + 1) % 3 ≠ ((nextFin hn i).val + 1) % 3 := by omega
    have h2 : (i.val + 1) % 3 ≠ ((prevFin hn i).val + 1) % 3 := by omega
    have h3 : (i.val + 1) % 3 ≠ i.val % 3 := by omega
    have h4 : ((prevFin hn i).val + 1) % 3 = i.val % 3 := by omega
    have h5 : ((prevFin hn i).val + 1) % 3 ≠ ((nextFin hn i).val + 1) % 3 := by omega
    refine ⟨fun h => h1 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h),
            fun h => h3 (congrArg Fin.val h),
            Or.inr (Or.inr ⟨Fin.ext h4, fun h => h5 (congrArg Fin.val h)⟩)⟩

/-- Even prism `4`-coloring: top alternates `0, 1`, bottom alternates `2, 3`. -/
def prismEvenColor4 (n : ℕ) : Fin n × Bool → Fin 4
  | (i, false) => if i.val % 2 = 0 then 0 else 1
  | (i, true) => if i.val % 2 = 0 then 2 else 3

/-- Odd prism `4`-coloring for all odd `n ≥ 5`. -/
def prismOddColor4 (n : ℕ) : Fin n × Bool → Fin 4
  | (i, false) =>
      if i.val + 2 < n then
        if i.val % 2 = 0 then 0 else 1
      else if i.val + 2 = n then 2 else 3
  | (i, true) =>
      if i.val = 0 then 1
      else if i.val + 1 < n then
        if i.val % 2 = 1 then 3 else 2
      else 0

theorem prismGraph_even_four_color {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    IsHomogeneousColoring (prismGraph n hn) 2 (prismEvenColor4 n) := by
  rw [prism_isHomogeneous_iff]
  rcases heven with ⟨m, rfl⟩
  intro i b
  have hi := i.isLt
  have hnext_par : (nextFin hn i).val % 2 = (i.val + 1) % 2 := by
    dsimp only [nextFin]
    by_cases hlt : i.val + 1 < m + m
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = m + m := by omega
      rw [heq, Nat.mod_self]
      omega
  have hprev_par : (prevFin hn i).val % 2 = (i.val + 1) % 2 := by
    dsimp only [prevFin]
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m + m - 1 < m + m)]
      omega
    · have hsub : i.val + (m + m) - 1 = (m + m) + (i.val - 1) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < m + m)]
      omega
  cases b with
  | false =>
    simp only [Bool.not_false, prismEvenColor4]
    by_cases hp : i.val % 2 = 0
    · have hnp : (nextFin hn i).val % 2 ≠ 0 := by omega
      have hpp : (prevFin hn i).val % 2 ≠ 0 := by omega
      simp only [if_pos hp, if_neg hnp, if_neg hpp]
      decide
    · have hnp : (nextFin hn i).val % 2 = 0 := by omega
      have hpp : (prevFin hn i).val % 2 = 0 := by omega
      simp only [if_neg hp, if_pos hnp, if_pos hpp]
      decide
  | true =>
    simp only [Bool.not_true, prismEvenColor4]
    by_cases hp : i.val % 2 = 0
    · have hnp : (nextFin hn i).val % 2 ≠ 0 := by omega
      have hpp : (prevFin hn i).val % 2 ≠ 0 := by omega
      simp only [if_pos hp, if_neg hnp, if_neg hpp]
      decide
    · have hnp : (nextFin hn i).val % 2 = 0 := by omega
      have hpp : (prevFin hn i).val % 2 = 0 := by omega
      simp only [if_neg hp, if_pos hnp, if_pos hpp]
      decide

private theorem nextFin_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (nextFin hn i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  dsimp only [nextFin]
  have hi := i.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

private theorem prevFin_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (prevFin hn i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  dsimp only [prevFin]
  have hi := i.isLt
  split_ifs with h
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · have hsub : i.val + n - 1 = n + (i.val - 1) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Evaluates `prismOddColor4 (2 * m + 1)` cleanly by position `k` and parity. -/
private def oddTopVal (m k : ℕ) : Fin 4 :=
  if k + 2 < 2 * m + 1 then (if k % 2 = 0 then 0 else 1)
  else if k + 2 = 2 * m + 1 then 2 else 3

private def oddBotVal (m k : ℕ) : Fin 4 :=
  if k = 0 then 1
  else if k + 1 < 2 * m + 1 then (if k % 2 = 1 then 3 else 2)
  else 0

private theorem oddTopVal_eq (m : ℕ) (i : Fin (2 * m + 1)) :
    prismOddColor4 (2 * m + 1) (i, false) = oddTopVal m i.val := rfl

private theorem oddBotVal_eq (m : ℕ) (i : Fin (2 * m + 1)) :
    prismOddColor4 (2 * m + 1) (i, true) = oddBotVal m i.val := rfl

private theorem oddTop_check (m k : ℕ) (hm : 2 ≤ m) (hk : k < 2 * m + 1) :
    let kn := if k + 1 < 2 * m + 1 then k + 1 else 0
    let kp := if k = 0 then 2 * m else k - 1
    let c0 := oddTopVal m k
    let cN := oddTopVal m kn
    let cP := oddTopVal m kp
    let cR := oddBotVal m k
    c0 ≠ cN ∧ c0 ≠ cP ∧ c0 ≠ cR ∧
      ((cN = cP ∧ cN ≠ cR) ∨ (cN = cR ∧ cN ≠ cP) ∨ (cP = cR ∧ cP ≠ cN)) := by
  dsimp only
  dsimp only [oddTopVal, oddBotVal]
  by_cases hkn : k + 1 < 2 * m + 1 <;> by_cases hkp : k = 0 <;>
    simp only [hkn, hkp, ite_true, ite_false] <;> split_ifs <;>
    first | contradiction | decide | omega

private theorem oddBot_check (m k : ℕ) (hm : 2 ≤ m) (hk : k < 2 * m + 1) :
    let kn := if k + 1 < 2 * m + 1 then k + 1 else 0
    let kp := if k = 0 then 2 * m else k - 1
    let c0 := oddBotVal m k
    let cN := oddBotVal m kn
    let cP := oddBotVal m kp
    let cR := oddTopVal m k
    c0 ≠ cN ∧ c0 ≠ cP ∧ c0 ≠ cR ∧
      ((cN = cP ∧ cN ≠ cR) ∨ (cN = cR ∧ cN ≠ cP) ∨ (cP = cR ∧ cP ≠ cN)) := by
  dsimp only
  dsimp only [oddTopVal, oddBotVal]
  by_cases hkn : k + 1 < 2 * m + 1 <;> by_cases hkp : k = 0 <;>
    simp only [hkn, hkp, ite_true, ite_false] <;> split_ifs <;>
    first | contradiction | decide | omega

theorem prismGraph_odd_ge5_four_color {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    IsHomogeneousColoring (prismGraph n (by omega)) 2 (prismOddColor4 n) := by
  rw [prism_isHomogeneous_iff]
  rcases hodd with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  intro i b
  have hn_val : (nextFin (by omega : 3 ≤ 2 * m + 1) i).val =
      if i.val + 1 < 2 * m + 1 then i.val + 1 else 0 := nextFin_val (by omega) i
  have hp_val : (prevFin (by omega : 3 ≤ 2 * m + 1) i).val =
      if i.val = 0 then 2 * m else i.val - 1 := by
    have h := prevFin_val (by omega : 3 ≤ 2 * m + 1) i
    simpa only [Nat.add_sub_cancel] using h
  cases b with
  | false =>
    simp only [Bool.not_false, oddTopVal_eq, oddBotVal_eq, hn_val, hp_val]
    exact oddTop_check m i.val hm i.isLt
  | true =>
    simp only [Bool.not_true, oddTopVal_eq, oddBotVal_eq, hn_val, hp_val]
    exact oddBot_check m i.val hm i.isLt

/-- **Tier 1 Complete Proof of Problem 5.1 for ALL Cubic Prism Graphs `C_n □ K_2` (`n ≥ 3`):**
Every prism graph `C_n □ K_2` (`n ≥ 3`) — both bipartite (even `n`) and non-bipartite (odd `n`) —
admits a `2`-homogeneous `4`-coloring. -/
theorem prismGraph_homogeneous_colouring_four (n : ℕ) (hn : 3 ≤ n) :
    ∃ c : Fin n × Bool → Fin 4, IsHomogeneousColoring (prismGraph n hn) 2 c := by
  by_cases heven : Even n
  · exact ⟨prismEvenColor4 n, prismGraph_even_four_color hn heven⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    by_cases h3 : n = 3
    · subst h3
      obtain ⟨c3, hc3⟩ := prismGraph_three_div_three_color (by decide : 3 ≤ 3) (dvd_refl 3)
      let emb : Fin 3 → Fin 4 := fun x => ⟨x.val, by omega⟩
      have hemb : Function.Injective emb := fun a b hab =>
        Fin.ext (by simpa [emb] using congrArg Fin.val hab)
      exact ⟨emb ∘ c3, hc3.comp_injective hemb⟩
    · have h5 : 5 ≤ n := by
        rcases hodd with ⟨m, rfl⟩
        omega
      exact ⟨prismOddColor4 n, prismGraph_odd_ge5_four_color h5 hodd⟩

end PrismFamily

/-! ## Tier 2 Classical Witness: The Petersen Graph (4-Colorable, NOT 3-Colorable) -/

section PetersenWitness

/-- Computable adjacency of the Petersen graph on `Fin 10`:
outer 5-cycle `0-1-2-3-4-0`, spokes `i - (i+5)`, inner 5-star `(i+5) - ((i+2)%5 + 5)`. -/
def petersenAdjBool (u v : Fin 10) : Bool :=
  match u.val with
  | 0 => match v.val with | 1 | 4 | 5 => true | _ => false
  | 1 => match v.val with | 0 | 2 | 6 => true | _ => false
  | 2 => match v.val with | 1 | 3 | 7 => true | _ => false
  | 3 => match v.val with | 2 | 4 | 8 => true | _ => false
  | 4 => match v.val with | 3 | 0 | 9 => true | _ => false
  | 5 => match v.val with | 0 | 7 | 8 => true | _ => false
  | 6 => match v.val with | 1 | 8 | 9 => true | _ => false
  | 7 => match v.val with | 2 | 9 | 5 => true | _ => false
  | 8 => match v.val with | 3 | 5 | 6 => true | _ => false
  | 9 => match v.val with | 4 | 6 | 7 => true | _ => false
  | _ => false

/-- The Petersen graph on 10 vertices. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := petersenAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel petersenGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (petersenAdjBool u v = true))

theorem petersenGraph_isRegularOfDegree : petersenGraph.IsRegularOfDegree 3 := by
  unfold IsRegularOfDegree
  decide

theorem petersenGraph_connected : petersenGraph.Connected := by
  refine Connected.mk ?_
  have h0 : ∀ v : Fin 10, petersenGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact (show petersenGraph.Adj 0 1 by decide).reachable
    · exact (show petersenGraph.Adj 0 1 by decide).reachable.trans
        (show petersenGraph.Adj 1 2 by decide).reachable
    · exact (show petersenGraph.Adj 0 4 by decide).reachable.trans
        (show petersenGraph.Adj 4 3 by decide).reachable
    · exact (show petersenGraph.Adj 0 4 by decide).reachable
    · exact (show petersenGraph.Adj 0 5 by decide).reachable
    · exact (show petersenGraph.Adj 0 1 by decide).reachable.trans
        (show petersenGraph.Adj 1 6 by decide).reachable
    · exact (show petersenGraph.Adj 0 5 by decide).reachable.trans
        (show petersenGraph.Adj 5 7 by decide).reachable
    · exact (show petersenGraph.Adj 0 5 by decide).reachable.trans
        (show petersenGraph.Adj 5 8 by decide).reachable
    · exact (show petersenGraph.Adj 0 4 by decide).reachable.trans
        (show petersenGraph.Adj 4 9 by decide).reachable
  intro u v
  exact (h0 u).symm.trans (h0 v)

/-- The Petersen graph is non-bipartite (contains the 5-cycle `0-1-2-3-4-0`). -/
theorem petersenGraph_not_bipartite : ¬ Nonempty (petersenGraph.Coloring (Fin 2)) := by
  rintro ⟨f⟩
  have h01 : (f 0).val ≠ (f 1).val := fun h => f.valid (by decide) (Fin.ext h)
  have h12 : (f 1).val ≠ (f 2).val := fun h => f.valid (by decide) (Fin.ext h)
  have h23 : (f 2).val ≠ (f 3).val := fun h => f.valid (by decide) (Fin.ext h)
  have h34 : (f 3).val ≠ (f 4).val := fun h => f.valid (by decide) (Fin.ext h)
  have h40 : (f 4).val ≠ (f 0).val := fun h => f.valid (by decide) (Fin.ext h)
  have l0 := (f 0).isLt
  have l1 := (f 1).isLt
  have l2 := (f 2).isLt
  have l3 := (f 3).isLt
  have l4 := (f 4).isLt
  omega

/-- Explicit `4`-color `2`-homogeneous coloring of the Petersen graph:
`[0, 1, 0, 1, 2, 1, 2, 3, 0, 0]`. -/
def petersenColor4 (v : Fin 10) : Fin 4 :=
  match v.val with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2
  | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 0 | 9 => 0
  | _ => 0

theorem petersenGraph_twoHomogeneous_four :
    IsHomogeneousColoring petersenGraph 2 petersenColor4 := by
  decide

/-- Fast boolean predicate for `2`-homogeneity of a `3`-coloring of Petersen (normalized with
`c 0 = 0`, `c 1 = 1`): in a `3`-coloring, a vertex `u` with neighbors `x, y, z` sees `2` distinct
colors distinct from `c u` iff `c x ≠ c u`, `c y ≠ c u`, `c z ≠ c u`, and `¬ (c x = c y ∧ c y = c z)`. -/
private def checkTriple3 (cu cx cy cz : Fin 3) : Bool :=
  (cx != cu) && (cy != cu) && (cz != cu) && !((cx == cy) && (cy == cz))

private def isPetersen2Hom3Bool (c2 c3 c4 c5 c6 c7 c8 c9 : Fin 3) : Bool :=
  checkTriple3 0 1 c4 c5 &&
  checkTriple3 1 0 c2 c6 &&
  checkTriple3 c2 1 c3 c7 &&
  checkTriple3 c3 c2 c4 c8 &&
  checkTriple3 c4 c3 0 c9 &&
  checkTriple3 c5 0 c7 c8 &&
  checkTriple3 c6 1 c8 c9 &&
  checkTriple3 c7 c2 c9 c5 &&
  checkTriple3 c8 c3 c5 c6 &&
  checkTriple3 c9 c4 c6 c7

/-- Exhaustive pruned check that no normalized `3`-coloring of Petersen is `2`-homogeneous
(prunes to `10 * 32 = 320` leaves, verified in the kernel by `rfl`). -/
private def noNormalizedPetersen3 : Bool :=
  (List.finRange 3).all fun c2 =>
    if c2 == 1 then true else
    (List.finRange 3).all fun c3 =>
      if c3 == c2 then true else
      (List.finRange 3).all fun c4 =>
        if c4 == c3 || c4 == 0 then true else
        (List.finRange 3).all fun c5 =>
          if c5 == 0 then true else
          (List.finRange 3).all fun c6 =>
            if c6 == 1 then true else
            (List.finRange 3).all fun c7 =>
              if c7 == c2 then true else
              (List.finRange 3).all fun c8 =>
                if c8 == c3 then true else
                (List.finRange 3).all fun c9 =>
                  if c9 == c4 then true else
                    !isPetersen2Hom3Bool c2 c3 c4 c5 c6 c7 c8 c9

private theorem noNormalizedPetersen3_eq_true : noNormalizedPetersen3 = true := rfl

private theorem checkTriple3_of_twoHom {c : Fin 10 → Fin 3}
    (hc : IsHomogeneousColoring petersenGraph 2 c) {u x y z : Fin 10}
    (hnb : petersenGraph.neighborFinset u = {x, y, z}) :
    checkTriple3 (c u) (c x) (c y) (c z) = true := by
  have hx : petersenGraph.Adj u x := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnb]; simp)
  have hy : petersenGraph.Adj u y := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnb]; simp)
  have hz : petersenGraph.Adj u z := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnb]; simp)
  have hcx : c x ≠ c u := hc.1 x u hx.symm
  have hcy : c y ≠ c u := hc.1 y u hy.symm
  have hcz : c z ≠ c u := hc.1 z u hz.symm
  have hnotall : ¬ (c x = c y ∧ c y = c z) := by
    rintro ⟨h1, h2⟩
    have him := hc.2 u
    rw [hnb, Finset.image_insert, Finset.image_insert, Finset.image_singleton, h1, h2] at him
    simp at him
  simp only [checkTriple3, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨⟨hcx, hcy⟩, hcz⟩, ?_⟩
  by_cases h1 : c x = c y
  · exact Or.inr fun h2 => hnotall ⟨h1, h2⟩
  · exact Or.inl h1

private theorem exists_perm_fin3_map_zero_one {a b : Fin 3} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 3), σ a = 0 ∧ σ b = 1 := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hab
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 2), by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact absurd rfl hab

/-- **Tier 2 Obstruction for Petersen Graph:**
The Petersen graph admits NO `3`-color `2`-homogeneous coloring (so `4` colors are strictly
necessary for this non-bipartite bridgeless cubic graph). -/
theorem petersenGraph_not_twoHomogeneous_three :
    ¬ ∃ c : Fin 10 → Fin 3, IsHomogeneousColoring petersenGraph 2 c := by
  rintro ⟨c₀, hc₀⟩
  have h01 : c₀ 0 ≠ c₀ 1 := hc₀.1 0 1 (by decide)
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_fin3_map_zero_one h01
  let c : Fin 10 → Fin 3 := σ ∘ c₀
  have hc : IsHomogeneousColoring petersenGraph 2 c := hc₀.comp_injective σ.injective
  have hc0 : c 0 = 0 := hσ0
  have hc1 : c 1 = 1 := hσ1
  have hne21 : c 2 ≠ 1 := by rw [← hc1]; exact hc.1 2 1 (by decide)
  have hne32 : c 3 ≠ c 2 := hc.1 3 2 (by decide)
  have hne43 : c 4 ≠ c 3 := hc.1 4 3 (by decide)
  have hne40 : c 4 ≠ 0 := by rw [← hc0]; exact hc.1 4 0 (by decide)
  have hne50 : c 5 ≠ 0 := by rw [← hc0]; exact hc.1 5 0 (by decide)
  have hne61 : c 6 ≠ 1 := by rw [← hc1]; exact hc.1 6 1 (by decide)
  have hne72 : c 7 ≠ c 2 := hc.1 7 2 (by decide)
  have hne83 : c 8 ≠ c 3 := hc.1 8 3 (by decide)
  have hne94 : c 9 ≠ c 4 := hc.1 9 4 (by decide)
  have htrue : isPetersen2Hom3Bool (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) = true := by
    have t0 := checkTriple3_of_twoHom hc (u := 0) (x := 1) (y := 4) (z := 5) (by decide)
    have t1 := checkTriple3_of_twoHom hc (u := 1) (x := 0) (y := 2) (z := 6) (by decide)
    have t2 := checkTriple3_of_twoHom hc (u := 2) (x := 1) (y := 3) (z := 7) (by decide)
    have t3 := checkTriple3_of_twoHom hc (u := 3) (x := 2) (y := 4) (z := 8) (by decide)
    have t4 := checkTriple3_of_twoHom hc (u := 4) (x := 3) (y := 0) (z := 9) (by decide)
    have t5 := checkTriple3_of_twoHom hc (u := 5) (x := 0) (y := 7) (z := 8) (by decide)
    have t6 := checkTriple3_of_twoHom hc (u := 6) (x := 1) (y := 8) (z := 9) (by decide)
    have t7 := checkTriple3_of_twoHom hc (u := 7) (x := 2) (y := 9) (z := 5) (by decide)
    have t8 := checkTriple3_of_twoHom hc (u := 8) (x := 3) (y := 5) (z := 6) (by decide)
    have t9 := checkTriple3_of_twoHom hc (u := 9) (x := 4) (y := 6) (z := 7) (by decide)
    simp only [hc0, hc1] at t0 t1 t2 t4 t5 t6
    simp [isPetersen2Hom3Bool, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
  have hfalse : isPetersen2Hom3Bool (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) = false := by
    have h := noNormalizedPetersen3_eq_true
    unfold noNormalizedPetersen3 at h
    rw [List.all_eq_true] at h
    have h2 := h (c 2) (List.mem_finRange _)
    rw [if_neg (by simp [hne21]), List.all_eq_true] at h2
    have h3 := h2 (c 3) (List.mem_finRange _)
    rw [if_neg (by simp [hne32]), List.all_eq_true] at h3
    have h4 := h3 (c 4) (List.mem_finRange _)
    rw [if_neg (by simp [hne43, hne40]), List.all_eq_true] at h4
    have h5 := h4 (c 5) (List.mem_finRange _)
    rw [if_neg (by simp [hne50]), List.all_eq_true] at h5
    have h6 := h5 (c 6) (List.mem_finRange _)
    rw [if_neg (by simp [hne61]), List.all_eq_true] at h6
    have h7 := h6 (c 7) (List.mem_finRange _)
    rw [if_neg (by simp [hne72]), List.all_eq_true] at h7
    have h8 := h7 (c 8) (List.mem_finRange _)
    rw [if_neg (by simp [hne83]), List.all_eq_true] at h8
    have h9 := h8 (c 9) (List.mem_finRange _)
    rw [if_neg (by simp [hne94]), Bool.not_eq_true'] at h9
    exact h9
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end PetersenWitness

end Wave13.HomogeneousColouringCubicStructure

#print axioms Wave13.HomogeneousColouringCubicStructure.exists_isHomogeneousColoring_one_iff_twoColorable
#print axioms Wave13.HomogeneousColouringCubicStructure.exists_isHomogeneousColoring_one_iff_fin2
#print axioms Wave13.HomogeneousColouringCubicStructure.not_isHomogeneousColoring_two_of_triangle_in_neighbor
#print axioms Wave13.HomogeneousColouringCubicStructure.cubic_twoHomogeneous_majority_minority
#print axioms Wave13.HomogeneousColouringCubicStructure.cubic_twoHomogeneous_double_counting
#print axioms Wave13.HomogeneousColouringCubicStructure.cubic_twoHomogeneous_colorClass_parity
#print axioms Wave13.HomogeneousColouringCubicStructure.cubic_threeColor_twoHomogeneous_bounds
#print axioms Wave13.HomogeneousColouringCubicStructure.prismGraph_three_div_three_color
#print axioms Wave13.HomogeneousColouringCubicStructure.prismGraph_homogeneous_colouring_four
#print axioms Wave13.HomogeneousColouringCubicStructure.petersenGraph_twoHomogeneous_four
#print axioms Wave13.HomogeneousColouringCubicStructure.petersenGraph_not_twoHomogeneous_three
