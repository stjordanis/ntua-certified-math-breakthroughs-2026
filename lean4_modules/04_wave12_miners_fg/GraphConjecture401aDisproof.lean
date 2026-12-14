/-
Copyright 2026 Stylianos Iordanis.
Wave-12 Pure-Lean 4.33.1 Miner F — Written on the Wall II Conjecture 401a Disproof.

Target (`FormalConjectures/WrittenOnTheWallII/GraphConjecture401a.lean`, unformalized `sorry`):
Written on the Wall II Conjecture 401a claims that for every simple connected graph $G$ on
$n > 2$ vertices,
$$\gamma_2(G) \le 1 + \left\lfloor \frac{T_{\max}}{\mathrm{disp}_{\mathrm{avg}}} \right\rfloor,$$
where $\gamma_2(G)$ is the $2$-domination number, $T_{\max} = \max_v \sum_w \operatorname{dist}_G(v, w)$,
and $\mathrm{disp}_{\mathrm{avg}} = \frac{1}{n} \sum_v |\{\deg(w) : w \in N(v)\}|$.

Answer: FALSE. Counterexample (Zixuan He, 2026, doi:10.5281/zenodo.24665964):
A 19-vertex graph $G_{401a}$ consisting of:
- a $K_6$ clique on vertices $0, \dots, 5$ ($h_1, \dots, h_6$),
- five vertices $6, \dots, 10$ ($a_2, \dots, a_6$) where $a_j$ (index $j + 4$) is adjacent to
  $0, \dots, j - 1$, and
- eight pendant leaves $11, \dots, 18$ adjacent only to the universal vertex $0$.

Every property is proved with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms:
1. Vertex $0$ is universal (adjacent to all 18 other vertices), giving immediate connectedness
   and the exact closed-form distance $\operatorname{dist}(u, v) = 0, 1, 2$ for $u = v$,
   $u \sim v$, and $u \not\sim v$, whence $T_{\max} = 36 - \delta(G) = 35$.
2. $\sum_v \mathrm{disp}(v) = 74$, so $\mathrm{disp}_{\mathrm{avg}} = 74/19$ and
   $1 + \lfloor 35 / (74/19) \rfloor = 1 + \lfloor 665/74 \rfloor = 9$.
3. Every $2$-dominating set $D$ must contain all $8$ leaves (degree $1 < 2$) and at least $2$
   non-leaf vertices (if at most $1$ non-leaf is in $D$, at least one of $\{6, 7\}$ lies outside
   $D$ and has at most $1$ neighbor in $D$), proving $\gamma_2(G_{401a}) \ge 10 > 9$.
-/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.style.longLine false

namespace GraphConjecture401aDisproof

open SimpleGraph BigOperators

/-! ### 1. Verbatim Definitions from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination` -/

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbors in `D`. -/
def IsKDominating {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

/-! ### 2. Explicit 19-Vertex Counterexample Graph $G_{401a}$ -/

/-- Boolean adjacency predicate for the 19-vertex counterexample:
- `0..5`: $K_6$ clique,
- `6..10`: $a_2..a_6$ (`u` adjacent to `0 .. u - 5`),
- `11..18`: 8 leaves adjacent to `0`. -/
def adj401a (u v : Fin 19) : Bool :=
  u != v &&
  ((u.val < 6 && v.val < 6) ||
   (6 ≤ u.val && u.val ≤ 10 && v.val + 5 ≤ u.val) ||
   (6 ≤ v.val && v.val ≤ 10 && u.val + 5 ≤ v.val) ||
   (u.val == 0 && 11 ≤ v.val) ||
   (v.val == 0 && 11 ≤ u.val))

def G401a : SimpleGraph (Fin 19) where
  Adj u v := adj401a u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel G401a.Adj := fun u v =>
  inferInstanceAs (Decidable (adj401a u v = true))

/-- Vertex `0` is universal: adjacent to every `v ≠ 0`. -/
lemma adj_zero (v : Fin 19) (hv : v ≠ 0) : G401a.Adj 0 v := by
  revert v hv
  decide

lemma G401a_connected : G401a.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; exact SimpleGraph.Reachable.refl 0
    · exact (adj_zero v hv).reachable
  · by_cases hv : v = 0
    · subst hv; exact (adj_zero u hu).symm.reachable
    · exact ((adj_zero u hu).symm.reachable).trans (adj_zero v hv).reachable

/-! ### 3. Closed-Form Distances and $T_{\max} = 35$ -/

lemma G401a_dist_eq (u v : Fin 19) :
    G401a.dist u v = if u = v then 0 else if G401a.Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv]
    by_cases hadj : G401a.Adj u v
    · rw [if_pos hadj]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    · rw [if_neg hadj]
      have hu0 : u ≠ 0 := by intro h; subst h; exact hadj (adj_zero v (Ne.symm huv))
      have hv0 : v ≠ 0 := by intro h; subst h; exact hadj (adj_zero u huv).symm
      have hle : G401a.dist u v ≤ 2 := by
        let w : G401a.Walk u v :=
          SimpleGraph.Walk.cons (adj_zero u hu0).symm
            (SimpleGraph.Walk.cons (adj_zero v hv0) SimpleGraph.Walk.nil)
        exact SimpleGraph.dist_le w
      have hne0 : G401a.dist u v ≠ 0 := by
        intro h0
        exact huv (G401a_connected.dist_eq_zero_iff.mp h0)
      have hne1 : G401a.dist u v ≠ 1 := by
        intro h1
        exact hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      omega

def dist401a (u v : Fin 19) : ℕ :=
  if u = v then 0 else if adj401a u v then 1 else 2

lemma G401a_dist_eq_dist401a (u v : Fin 19) : G401a.dist u v = dist401a u v := by
  rw [G401a_dist_eq]
  rfl

lemma G401a_Tmax :
    (Finset.univ.sup fun v : Fin 19 => ∑ w : Fin 19, G401a.dist v w) = 35 := by
  have hfn : (fun v : Fin 19 => ∑ w : Fin 19, G401a.dist v w) =
      (fun v : Fin 19 => ∑ w : Fin 19, dist401a v w) := by
    funext v
    exact Finset.sum_congr rfl fun w _ => G401a_dist_eq_dist401a v w
  rw [hfn]
  decide

/-! ### 4. Dispersion Sum $\sum_v \mathrm{disp}(v) = 74$ -/

lemma G401a_disp_sum :
    (∑ v : Fin 19, ((G401a.neighborFinset v).image fun w => G401a.degree w).card) = 74 := by
  decide

/-! ### 5. Structural Proof That $\gamma_2(G_{401a}) \ge 10$ -/

lemma G401a_leaf_adj_only_zero (l : Fin 19) (hl : 11 ≤ l.val) (w : Fin 19) :
    G401a.Adj l w → w = 0 := by
  revert l hl w
  decide

lemma G401a_mid_adj_lt_eleven (u : Fin 19) (hu : u = 6 ∨ u = 7) (w : Fin 19) :
    G401a.Adj u w → w.val < 11 := by
  revert u hu w
  decide

lemma G401a_kDom2_card_ge_ten (D : Finset (Fin 19)) (hD : IsKDominating G401a 2 D) :
    10 ≤ D.card := by
  -- Step 1: Every leaf l ∈ {11..18} must belong to D (it has only 1 neighbor, namely 0).
  let leaves : Finset (Fin 19) := Finset.univ.filter fun v => 11 ≤ v.val
  have hleaves_card : leaves.card = 8 := by decide
  have hleaves_sub : leaves ⊆ D := by
    intro l hl
    have hl11 : 11 ≤ l.val := (Finset.mem_filter.mp hl).2
    by_contra hnot
    have hge2 : 2 ≤ (D.filter (G401a.Adj l)).card := hD l hnot
    have hsub : D.filter (G401a.Adj l) ⊆ ({0} : Finset (Fin 19)) := by
      intro w hw
      have hadj : G401a.Adj l w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_singleton.mpr (G401a_leaf_adj_only_zero l hl11 w hadj)
    have hle1 : (D.filter (G401a.Adj l)).card ≤ 1 := Finset.card_le_card hsub
    omega
  -- Step 2: D \ leaves must contain at least 2 vertices!
  let D₀ : Finset (Fin 19) := D \ leaves
  have hsplit : D.card = D₀.card + leaves.card :=
    (Finset.card_sdiff_add_card_eq_card hleaves_sub).symm
  have hD₀_ge2 : 2 ≤ D₀.card := by
    by_contra hlt
    have hD₀_le1 : D₀.card ≤ 1 := by omega
    -- Since 6 ≠ 7 and neither is a leaf, at least one of {6, 7} lies outside D!
    have hexists : ∃ u : Fin 19, (u = 6 ∨ u = 7) ∧ u ∉ D := by
      by_cases h6 : (6 : Fin 19) ∈ D
      · by_cases h7 : (7 : Fin 19) ∈ D
        · exfalso
          have h6D₀ : (6 : Fin 19) ∈ D₀ := Finset.mem_sdiff.mpr ⟨h6, by decide⟩
          have h7D₀ : (7 : Fin 19) ∈ D₀ := Finset.mem_sdiff.mpr ⟨h7, by decide⟩
          have hsub : ({6, 7} : Finset (Fin 19)) ⊆ D₀ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx7
            · exact h6D₀
            · rw [Finset.mem_singleton.mp hx7]; exact h7D₀
          have h2 : 2 ≤ D₀.card := Finset.card_le_card hsub
          omega
        · exact ⟨7, Or.inr rfl, h7⟩
      · exact ⟨6, Or.inl rfl, h6⟩
    rcases hexists with ⟨u, hu, hu_notD⟩
    have hge2 : 2 ≤ (D.filter (G401a.Adj u)).card := hD u hu_notD
    have hsub : D.filter (G401a.Adj u) ⊆ D₀ := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwD, hadj⟩
      have hw11 : w.val < 11 := G401a_mid_adj_lt_eleven u hu w hadj
      exact Finset.mem_sdiff.mpr ⟨hwD, by simp only [leaves, Finset.mem_filter]; omega⟩
    have hle1 : (D.filter (G401a.Adj u)).card ≤ 1 := (Finset.card_le_card hsub).trans hD₀_le1
    omega
  omega

lemma G401a_kDom2_ge_ten : 10 ≤ kDominationNumber G401a 2 := by
  unfold kDominationNumber
  have hne : {n | ∃ D : Finset (Fin 19), IsKDominating G401a 2 D ∧ D.card = n}.Nonempty :=
    ⟨19, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, by simp⟩
  exact le_csInf hne fun n ⟨D, hD, hcard⟩ => hcard ▸ G401a_kDom2_card_ge_ten D hD

/-! ### 6. Verbatim Disproof of Written on the Wall II Conjecture 401a -/

/-- **Verbatim Disproof of WOWII Conjecture 401a:**
The 19-vertex graph $G_{401a}$ is connected with $19 > 2$ vertices, $T_{\max} = 35$,
$\sum_v \mathrm{disp}(v) = 74$, and $\gamma_2(G_{401a}) \ge 10$, violating
$\gamma_2(G) \le 1 + \lfloor T_{\max} / \mathrm{disp}_{\mathrm{avg}} \rfloor = 9$. -/
theorem conjecture401a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Tmax := Finset.univ.sup fun v => ∑ w, G.dist v w
      let disp : α → ℕ := fun v => ((G.neighborFinset v).image fun w => G.degree w).card
      (kDominationNumber G 2 : ℤ) ≤
        1 + ⌊(Tmax : ℝ) / ((∑ v, disp v : ℕ) / (Fintype.card α : ℝ))⌋ := by
  intro h
  have hspec := h (Fin 19) G401a G401a_connected (by decide)
  dsimp only at hspec
  rw [G401a_Tmax, G401a_disp_sum] at hspec
  have hcard19 : (Fintype.card (Fin 19) : ℝ) = 19 := by norm_num
  rw [hcard19] at hspec
  have hfloor : ⌊((35 : ℕ) : ℝ) / (((74 : ℕ) : ℝ) / (19 : ℝ))⌋ ≤ 8 := by
    rw [Int.floor_le_iff]
    norm_num
  have hdom : (10 : ℤ) ≤ (kDominationNumber G401a 2 : ℤ) := by
    exact_mod_cast G401a_kDom2_ge_ten
  linarith

#print axioms G401a_connected
#print axioms G401a_Tmax
#print axioms G401a_disp_sum
#print axioms G401a_kDom2_ge_ten
#print axioms conjecture401a

end GraphConjecture401aDisproof
