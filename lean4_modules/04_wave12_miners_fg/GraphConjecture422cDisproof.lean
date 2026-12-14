/-
Copyright 2026 Stylianos Iordanis.
Wave-12 Pure-Lean 4.33.1 Miner F — Written on the Wall II Conjecture 422c Disproof.

Target (`FormalConjectures/WrittenOnTheWallII/GraphConjecture422c.lean`, unformalized `sorry`):
Written on the Wall II Conjecture 422c claims that for every simple connected graph $G$ on
$n > 3$ vertices,
$$i(G) \le \alpha(G[A]) + 2 \left\lfloor \frac{\Delta(G[V - A])}{3} \right\rfloor,$$
where $i(G)$ is the independent domination number, $\alpha(H)$ is the independence number of $H$,
$A = \{v \in V(G) : 2 \deg(v) \le n\}$, and $\Delta(H)$ is the maximum degree of $H$.

Answer: FALSE. Counterexample (Zixuan He, 2026, doi:10.5281/zenodo.24670208):
A 162-vertex graph $G_{422c} = H \vee H$ (complete join of two copies of $H$), where $H$ is
the 81-vertex graph obtained from $K_9$ by attaching 8 pendant leaves to each clique vertex,
encoded cleanly on `V422c := Fin 2 × Fin 9 × Fin 9`:
- `(s, c, 0)` is clique vertex $c \in \mathrm{Fin}\,9$ on side $s \in \mathrm{Fin}\,2$,
- `(s, c, l)` ($l \ne 0$) is one of the 8 leaves attached to `(s, c, 0)` on side $s$.

Every invariant is proved purely structurally with ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms:
1. `G422c.Connected`: opposite sides are completely joined; same-side vertices share common
   neighbors on the opposite side.
2. Exact degrees: every clique vertex has degree $81 + 8 + 8 = 97$ and every leaf has degree
   $81 + 1 = 82$. Since $2 \cdot 82 = 164 > 162$, $A = \emptyset$, so $\alpha(G[A]) = 0$ and
   $\Delta(G[A^c]) \le 97$, giving $\text{RHS} \le 0 + 2 \cdot \lfloor 97/3 \rfloor = 64$.
3. Independent domination lower bound $i(G_{422c}) \ge 65$: any independent dominating set $D$
   is confined to a single side $s_0$ (complete join) and contains at most one clique vertex
   (since the 9 clique vertices form a $K_9$). Every clique vertex not in $D$ forces all 8 of
   its leaves into $D$, yielding $|D| \ge \min(1 + 8 \cdot 8, 9 \cdot 8) = 65 > 64$.
-/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option linter.style.longLine false

namespace GraphConjecture422cDisproof

open SimpleGraph

/-! ### 1. Verbatim Definitions from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination` -/

/-- A set `D` is a dominating set of `G` if every vertex outside `D` has a neighbor in `D`. -/
def IsDominating {α : Type*} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent dominating set is an independent dominating set of cardinality `n`. -/
structure IsNIndepDominatingSet {α : Type*} (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet (D : Set α)
  isDominating : IsDominating G (D : Set α)
  card_eq : D.card = n

/-- The independent domination number `i(G)`. -/
noncomputable def indepDominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-! ### 2. The 162-Vertex Complete-Join Counterexample $G_{422c} = H \vee H$ -/

/-- Vertex type `Fin 2 × Fin 9 × Fin 9` of cardinality `2 * 9 * 9 = 162`:
- `v.1 : Fin 2` selects the copy of `H`,
- `v.2.1 : Fin 9` selects the clique vertex `c`,
- `v.2.2 : Fin 9` is `0` for the clique vertex and `1..8` for its 8 pendant leaves. -/
abbrev V422c := Fin 2 × Fin 9 × Fin 9

/-- Explicit adjacency relation of $G_{422c} = H \vee H$. -/
def adj422c (u v : V422c) : Prop :=
  u.1 ≠ v.1 ∨
  (u.1 = v.1 ∧
    ((u.2.2 = 0 ∧ v.2.2 = 0 ∧ u.2.1 ≠ v.2.1) ∨
     (u.2.2 = 0 ∧ v.2.2 ≠ 0 ∧ u.2.1 = v.2.1) ∨
     (u.2.2 ≠ 0 ∧ v.2.2 = 0 ∧ u.2.1 = v.2.1)))

instance : DecidableRel adj422c := fun u v => by
  unfold adj422c; infer_instance

def G422c : SimpleGraph V422c where
  Adj := adj422c
  symm := ⟨fun u v h => by
    rcases h with hne | ⟨hs, h1 | h2 | h3⟩
    · exact Or.inl hne.symm
    · exact Or.inr ⟨hs.symm, Or.inl ⟨h1.2.1, h1.1, h1.2.2.symm⟩⟩
    · exact Or.inr ⟨hs.symm, Or.inr (Or.inr ⟨h2.2.1, h2.1, h2.2.2.symm⟩)⟩
    · exact Or.inr ⟨hs.symm, Or.inr (Or.inl ⟨h3.2.1, h3.1, h3.2.2.symm⟩)⟩⟩
  loopless := ⟨fun u h => by
    rcases h with hne | ⟨_, h1 | h2 | h3⟩
    · exact hne rfl
    · exact h1.2.2 rfl
    · exact h2.2.1 h2.1
    · exact h3.1 h3.2.1⟩

instance : DecidableRel G422c.Adj := fun u v =>
  inferInstanceAs (Decidable (adj422c u v))

lemma card_V422c : Fintype.card V422c = 162 := by simp [V422c]

/-- Opposite side involution on `Fin 2`. -/
def oppSide (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

lemma oppSide_ne (s : Fin 2) : s ≠ oppSide s := by
  fin_cases s <;> decide

lemma G422c_connected : G422c.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases hs : u.1 = v.1
  · let w : V422c := (oppSide u.1, 0, 0)
    have huw : G422c.Adj u w := Or.inl (oppSide_ne u.1)
    have hvw : G422c.Adj w v := Or.inl (by rw [← hs]; exact (oppSide_ne u.1).symm)
    exact huw.reachable.trans hvw.reachable
  · have h : G422c.Adj u v := Or.inl hs
    exact h.reachable

/-! ### 3. Degree Bounds: $\delta(G_{422c}) = 82$, $\Delta(G_{422c}) = 97$, Hence $A = \emptyset$ -/

lemma card_otherSide (s : Fin 2) :
    (Finset.univ.filter (fun v : V422c => s ≠ v.1)).card = 81 := by
  have h : Finset.univ.filter (fun v : V422c => s ≠ v.1) =
      ({oppSide s} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 9 × Fin 9)) := by
    ext ⟨s', c', l'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
    fin_cases s <;> fin_cases s' <;> decide
  rw [h, Finset.card_product, Finset.card_singleton, one_mul]
  decide

lemma G422c_degree_ge_82 (u : V422c) : 82 ≤ G422c.degree u := by
  rw [SimpleGraph.degree]
  let other : Finset V422c := Finset.univ.filter (fun v : V422c => u.1 ≠ v.1)
  -- Pick one extra same-side neighbor: (u.1, u.2.1, 1) if u.2.2 = 0, else (u.1, u.2.1, 0)!
  let extra : V422c := if u.2.2 = 0 then (u.1, u.2.1, 1) else (u.1, u.2.1, 0)
  have hextra_not : extra ∉ other := by
    simp only [other, extra, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  have hextra_adj : G422c.Adj u extra := by
    unfold extra
    split_ifs with hl
    · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨hl, show (1 : Fin 9) ≠ 0 from by decide, rfl⟩)⟩
    · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨hl, rfl, rfl⟩)⟩
  have hsub : insert extra other ⊆ G422c.neighborFinset u := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hextra_adj
    · exact Or.inl (Finset.mem_filter.mp hv').2
  have hcard : (insert extra other).card = 82 := by
    rw [Finset.card_insert_of_notMem hextra_not, card_otherSide]
  calc 82 = (insert extra other).card := hcard.symm
    _ ≤ (G422c.neighborFinset u).card := Finset.card_le_card hsub

lemma G422c_degree_le_97 (u : V422c) : G422c.degree u ≤ 97 := by
  rw [SimpleGraph.degree]
  let other : Finset V422c := Finset.univ.filter (fun v : V422c => u.1 ≠ v.1)
  let sameClique : Finset V422c :=
    Finset.univ.filter (fun v : V422c => v.1 = u.1 ∧ v.2.2 = 0 ∧ v.2.1 ≠ u.2.1)
  let sameLeaves : Finset V422c :=
    Finset.univ.filter (fun v : V422c => v.1 = u.1 ∧ v.2.1 = u.2.1 ∧ v.2.2 ≠ 0)
  let sameHub : Finset V422c := {(u.1, u.2.1, 0)}
  have hother : other.card = 81 := card_otherSide u.1
  have hclique : sameClique.card = 8 := by
    have heq : sameClique =
        ({u.1} : Finset (Fin 2)) ×ˢ ((Finset.univ.erase u.2.1) ×ˢ ({0} : Finset (Fin 9))) := by
      ext ⟨s', c', l'⟩
      simp only [sameClique, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hleaves : sameLeaves.card = 8 := by
    have heq : sameLeaves =
        ({u.1} : Finset (Fin 2)) ×ˢ (({u.2.1} : Finset (Fin 9)) ×ˢ (Finset.univ.erase 0)) := by
      ext ⟨s', c', l'⟩
      simp only [sameLeaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  by_cases hl : u.2.2 = 0
  · have hsub : G422c.neighborFinset u ⊆ other ∪ (sameClique ∪ sameLeaves) := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with hne | ⟨hs, h1 | h2 | h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm, h1.2.1, h1.2.2.symm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm, h2.2.2.symm, h2.2.1⟩))
      · exact absurd hl h3.1
    calc (G422c.neighborFinset u).card
        ≤ (other ∪ (sameClique ∪ sameLeaves)).card := Finset.card_le_card hsub
      _ ≤ other.card + (sameClique ∪ sameLeaves).card := Finset.card_union_le _ _
      _ ≤ other.card + (sameClique.card + sameLeaves.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = 97 := by rw [hother, hclique, hleaves]
  · have hsub : G422c.neighborFinset u ⊆ other ∪ sameHub := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with hne | ⟨hs, h1 | h2 | h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      · exact absurd h1.1 hl
      · exact absurd h2.1 hl
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by
          rcases v with ⟨sv, cv, lv⟩
          exact Prod.ext hs.symm (Prod.ext h3.2.2.symm h3.2.1)))
    calc (G422c.neighborFinset u).card
        ≤ (other ∪ sameHub).card := Finset.card_le_card hsub
      _ ≤ other.card + sameHub.card := Finset.card_union_le _ _
      _ = 82 := by rw [hother, Finset.card_singleton]
      _ ≤ 97 := by decide

/-- The low-degree set `A = {v | 2 * deg(v) ≤ 162}` is EMPTY! -/
lemma G422c_lowDegSet_empty :
    (Finset.univ.filter fun v : V422c => 2 * G422c.degree v ≤ Fintype.card V422c) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro v _
  have hd := G422c_degree_ge_82 v
  rw [card_V422c]
  omega

/-! ### 4. Structural Proof That $i(G_{422c}) \ge 65$ -/

/-- Witness showing `G422c` admits an independent dominating set of size `65`
(needed so `sInf` is taken over a nonempty set!). -/
lemma G422c_exists_indepDom65 :
    ∃ D : Finset V422c, IsNIndepDominatingSet G422c 65 D := by
  let L : Finset V422c :=
    Finset.univ.filter fun v : V422c => v.1 = 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0
  let D : Finset V422c := insert (0, 0, 0) L
  have hnot : (0, 0, 0) ∉ L := by simp [L]
  have hLcard : L.card = 64 := by
    have heq : L = ({0} : Finset (Fin 2)) ×ˢ
        ((Finset.univ.erase (0 : Fin 9)) ×ˢ (Finset.univ.erase (0 : Fin 9))) := by
      ext ⟨s, c, l⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_product, Finset.card_product, Finset.card_singleton,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 9))]
    decide
  refine ⟨D, ?_, ?_, ?_⟩
  · -- Independent set
    intro u hu v hv huv hadj
    have hu' := Finset.mem_insert.mp (Finset.mem_coe.mp hu)
    have hv' := Finset.mem_insert.mp (Finset.mem_coe.mp hv)
    rcases hu' with rfl | huL <;> rcases hv' with rfl | hvL
    · exact huv rfl
    · rcases (Finset.mem_filter.mp hvL).2 with ⟨hs, hc, hl⟩
      rcases hadj with hne | ⟨_, h1 | h2 | h3⟩
      · exact hne hs.symm
      · exact hl h1.2.1
      · exact hc h2.2.2.symm
      · exact h3.1 rfl
    · rcases (Finset.mem_filter.mp huL).2 with ⟨hs, hc, hl⟩
      rcases hadj with hne | ⟨_, h1 | h2 | h3⟩
      · exact hne hs
      · exact hl h1.1
      · exact hl h2.1
      · exact hc h3.2.2
    · rcases (Finset.mem_filter.mp huL).2 with ⟨hs1, _, hl1⟩
      rcases (Finset.mem_filter.mp hvL).2 with ⟨hs2, _, hl2⟩
      rcases hadj with hne | ⟨_, h1 | h2 | h3⟩
      · exact hne (hs1.trans hs2.symm)
      · exact hl1 h1.1
      · exact hl1 h2.1
      · exact hl2 h3.2.1
  · -- Dominating set
    intro v
    rcases v with ⟨s, c, l⟩
    by_cases hs : s = 0
    · subst hs
      by_cases hc : c = 0
      · subst hc
        by_cases hl : l = 0
        · subst hl; exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        · exact Or.inr ⟨(0, 0, 0), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            Or.inr ⟨rfl, Or.inr (Or.inr ⟨hl, rfl, rfl⟩)⟩⟩
      · by_cases hl : l = 0
        · subst hl
          exact Or.inr ⟨(0, 0, 0), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, hc⟩⟩⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hc, hl⟩)))
    · exact Or.inr ⟨(0, 0, 0), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        Or.inl hs⟩
  · rw [Finset.card_insert_of_notMem hnot, hLcard]

/-- Core structural lower bound: EVERY independent dominating set of $G_{422c}$ has
cardinality at least `65`! -/
lemma G422c_indepDom_card_ge_65 (D : Finset V422c)
    (hI : G422c.IsIndepSet (D : Set V422c)) (hDom : IsDominating G422c (D : Set V422c)) :
    65 ≤ D.card := by
  -- Step 1: D is nonempty (since (0, 0, 0) must be dominated), so pick v₀ ∈ D on side s₀.
  have hDne : D.Nonempty := by
    rcases hDom (0, 0, 0) with hmem | ⟨w, hw, _⟩
    · exact ⟨(0, 0, 0), Finset.mem_coe.mp hmem⟩
    · exact ⟨w, Finset.mem_coe.mp hw⟩
  obtain ⟨v₀, hv₀⟩ := hDne
  set s₀ : Fin 2 := v₀.1
  -- Step 2: Every vertex of D must lie on side s₀ (complete join forbids cross-side pairs in D).
  have hall_side : ∀ v ∈ D, v.1 = s₀ := by
    intro v hv
    by_contra hne
    have hvne : v ≠ v₀ := fun h => hne (by rw [h])
    exact hI (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hv₀) hvne (Or.inl hne)
  -- Step 3: For any c : Fin 9, if (s₀, c, 0) ∉ D, then ALL 8 leaves (s₀, c, l) (l ≠ 0) lie in D!
  have hleaves_forced : ∀ c : Fin 9, (s₀, c, 0) ∉ D →
      ∀ l : Fin 9, l ≠ 0 → (s₀, c, l) ∈ D := by
    intro c hc_not l hl
    rcases hDom (s₀, c, l) with hmem | ⟨w, hw, hadj⟩
    · exact Finset.mem_coe.mp hmem
    · exfalso
      have hwD : w ∈ D := Finset.mem_coe.mp hw
      have hws : w.1 = s₀ := hall_side w hwD
      rcases hadj with hne | ⟨_, h1 | h2 | h3⟩
      · exact hne hws.symm
      · exact hl h1.1
      · exact hl h2.1
      · have hweq : w = (s₀, c, 0) := by
          rcases w with ⟨sw, cw, lw⟩
          exact Prod.ext hws (Prod.ext h3.2.2.symm h3.2.1)
        exact hc_not (hweq ▸ hwD)
  -- Step 4: Split on whether some clique vertex (s₀, c*, 0) belongs to D!
  by_cases hex : ∃ c₀ : Fin 9, (s₀, c₀, 0) ∈ D
  · rcases hex with ⟨c₀, hc₀⟩
    -- Since the clique vertices on side s₀ form K_9, NO other clique vertex c ≠ c₀ lies in D!
    have hother_not : ∀ c : Fin 9, c ≠ c₀ → (s₀, c, 0) ∉ D := by
      intro c hne hcD
      have hvne : (s₀, c, (0 : Fin 9)) ≠ (s₀, c₀, (0 : Fin 9)) :=
        fun h => hne (congrArg (fun x => x.2.1) h)
      exact hI (Finset.mem_coe.mpr hcD) (Finset.mem_coe.mpr hc₀) hvne
        (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, hne⟩⟩)
    let L : Finset V422c :=
      Finset.univ.filter fun v : V422c => v.1 = s₀ ∧ v.2.1 ≠ c₀ ∧ v.2.2 ≠ 0
    have hnot : (s₀, c₀, 0) ∉ L := by simp [L]
    have hsub : insert (s₀, c₀, 0) L ⊆ D := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvL
      · exact hc₀
      · rcases v with ⟨sv, cv, lv⟩
        rcases (Finset.mem_filter.mp hvL).2 with ⟨rfl, hne, hl⟩
        exact hleaves_forced cv (hother_not cv hne) lv hl
    have hLcard : L.card = 64 := by
      have heq : L = ({s₀} : Finset (Fin 2)) ×ˢ
          ((Finset.univ.erase c₀) ×ˢ (Finset.univ.erase (0 : Fin 9))) := by
        ext ⟨s, c, l⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_erase]
        tauto
      rw [heq, Finset.card_product, Finset.card_product, Finset.card_singleton,
          Finset.card_erase_of_mem (Finset.mem_univ c₀),
          Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 9))]
      decide
    calc 65 = (insert (s₀, c₀, 0) L).card := by rw [Finset.card_insert_of_notMem hnot, hLcard]
      _ ≤ D.card := Finset.card_le_card hsub
  · push Not at hex
    -- No clique vertex on side s₀ lies in D, so ALL 9 * 8 = 72 leaves on side s₀ lie in D!
    let L : Finset V422c := Finset.univ.filter fun v : V422c => v.1 = s₀ ∧ v.2.2 ≠ 0
    have hsub : L ⊆ D := by
      intro v hv
      rcases v with ⟨sv, cv, lv⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨rfl, hl⟩
      exact hleaves_forced cv (hex cv) lv hl
    have hLcard : L.card = 72 := by
      have heq : L = ({s₀} : Finset (Fin 2)) ×ˢ
          ((Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ.erase (0 : Fin 9))) := by
        ext ⟨s, c, l⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_erase]
        tauto
      rw [heq, Finset.card_product, Finset.card_product, Finset.card_singleton,
          Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    calc 65 ≤ 72 := by decide
      _ = L.card := hLcard.symm
      _ ≤ D.card := Finset.card_le_card hsub

lemma G422c_indepDom_ge_65 : 65 ≤ indepDominationNumber G422c := by
  unfold indepDominationNumber
  have hne : {n | ∃ D : Finset V422c, IsNIndepDominatingSet G422c n D}.Nonempty :=
    ⟨65, G422c_exists_indepDom65⟩
  exact le_csInf hne fun n ⟨D, hD⟩ => hD.card_eq ▸ G422c_indepDom_card_ge_65 D hD.isIndep hD.isDominating

/-! ### 5. Verbatim Disproof of Written on the Wall II Conjecture 422c -/

open scoped Classical in
/-- **Verbatim Disproof of WOWII Conjecture 422c:**
The 162-vertex connected graph $G_{422c} = H \vee H$ has $A = \emptyset$,
$\alpha(G_{422c}[A]) = 0$, $\Delta(G_{422c}[A^c]) \le 97$, and $i(G_{422c}) \ge 65 > 64$,
refuting $i(G) \le \alpha(G[A]) + 2 \lfloor \Delta(G[V - A]) / 3 \rfloor$. -/
theorem conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      indepDominationNumber G ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) := by
  intro h
  have hspec := h V422c G422c G422c_connected (by rw [card_V422c]; decide)
  dsimp only at hspec
  -- Show (G422c.induce A).indepNum = 0 since A = ∅!
  set A := Finset.univ.filter fun v : V422c => 2 * G422c.degree v ≤ Fintype.card V422c
  have hA_empty : A = ∅ := G422c_lowDegSet_empty
  have hindep_zero : (G422c.induce (↑A : Set V422c)).indepNum = 0 := by
    have hempty : IsEmpty (↑A : Set V422c) :=
      ⟨fun x => Finset.notMem_empty x.1 (hA_empty ▸ Finset.mem_coe.mp x.2)⟩
    rw [SimpleGraph.indepNum]
    have hset : {n : ℕ | ∃ s : Finset (↑A : Set V422c),
        (G422c.induce (↑A : Set V422c)).IsNIndepSet n s} = {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, hs⟩
        have hs0 : s = ∅ := Finset.eq_empty_of_isEmpty s
        rw [← hs.card_eq, hs0, Finset.card_empty]
      · rintro rfl
        exact ⟨∅, ⟨by simp [SimpleGraph.isIndepSet_iff], rfl⟩⟩
    rw [hset, csSup_singleton]
  -- Show (G422c.induce Aᶜ).maxDegree ≤ 97!
  have hmaxdeg_le : (G422c.induce (↑Aᶜ : Set V422c)).maxDegree ≤ 97 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    have hdeg_le : (G422c.induce (↑Aᶜ : Set V422c)).degree v ≤ G422c.degree v.1 := by
      rw [SimpleGraph.degree, SimpleGraph.degree]
      let f : (↑Aᶜ : Set V422c) → V422c := Subtype.val
      have hinj : Function.Injective f := Subtype.val_injective
      have hsub : ((G422c.induce (↑Aᶜ : Set V422c)).neighborFinset v).image f ⊆
          G422c.neighborFinset v.1 := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu
      calc ((G422c.induce (↑Aᶜ : Set V422c)).neighborFinset v).card
          = (((G422c.induce (↑Aᶜ : Set V422c)).neighborFinset v).image f).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (G422c.neighborFinset v.1).card := Finset.card_le_card hsub
    exact hdeg_le.trans (G422c_degree_le_97 v.1)
  have hi65 : 65 ≤ indepDominationNumber G422c := G422c_indepDom_ge_65
  rw [hindep_zero] at hspec
  omega

#print axioms G422c_connected
#print axioms G422c_degree_ge_82
#print axioms G422c_degree_le_97
#print axioms G422c_indepDom_ge_65
#print axioms conjecture422c

end GraphConjecture422cDisproof
