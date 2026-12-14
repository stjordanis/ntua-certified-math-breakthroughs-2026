/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
Authors: Wave-12 Pure-Lean 4.33.1 Miner F (Autonomous Formalization)
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

set_option linter.style.longLine false

/-!
# Exact Tier-1 Disproof of Written on the Wall II Conjecture 269

## Statement & Literature Status
Written on the Wall II Conjecture 269 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture269.lean`,
currently unformalized `sorry` in the Dec 12, 2026 Formal Conjectures repository) claims that for
every finite simple connected $C_4$-free graph $G$ on at least two vertices,
$$
  \left\lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C(G)) \right\rceil \le \gamma_t(G),
$$
where $C(G)$ is the center of $G$ (vertices of minimum eccentricity),
$\operatorname{dist}_{\mathrm{avg}}(C(G))$ is the mean distance over all ordered pairs of distinct
vertices in $C(G)$, and $\gamma_t(G)$ is the total domination number of $G$.

**Literature attribution:** Qirui Zhu and Jiayuan Wang (2026,
[doi:10.5281/zenodo.24724578](https://doi.org/10.5281/zenodo.24724578)) constructed infinite families
of counterexamples whose smallest member has $170$ vertices.

## Proof Architecture (Zero `sorry`, Zero `native_decide`)
We formalize Zhu–Wang's $170$-vertex $C_4$-free graph $G_{269}$ on the structured vertex type
`V269` ($6$ fixed vertices $a_1, b_1, a_2, b_2, \ell_1, \ell_2$; four $21$-vertex families
$p_i, q_i, x_i, z_i$; two $40$-vertex families $u_j, v_j$):
1. **Total domination ($\gamma_t(G_{269}) \le 4$):** $D = \{a_1, b_1, a_2, b_2\}$ totally dominates
   every vertex of $G_{269}$.
2. **$C_4$-freeness (`G269_c4_free`):** Purely structural degree/common-neighbor elimination:
   leaves $\ell_1, \ell_2$, degree-2 triangles $x_i, z_i$, degree-2 paths $u_j, v_j$, then $p_i, q_i$,
   finally the matching $\{a_1 b_1, a_2 b_2\}$ contain no $4$-cycle.
3. **Exact all-pairs distance theorem (`G269_dist_eq`):** Using a closed-form $12 \times 12$
   table `dist269`, we prove `dist269 u v ≤ G269.dist u v` via a 1-Lipschitz check across all
   edges (pure finite `Fin 12` checks) and `G269.dist u v ≤ dist269 u v` via an explicit shortest-hop
   function `nextHop269` and strong induction on `dist269 u v`.
4. **Exact center & average distance:** Every vertex in $V_{269} \setminus \{b_1, b_2, \ell_1, \ell_2\}$
   has eccentricity $4$ while $b_1, b_2, \ell_1, \ell_2$ have eccentricity $5$, so
   $|C(G_{269})| = 166$ and the ordered-pair distance sum is
   $$
     2 \cdot 350 + 42 \cdot 487 + 42 \cdot 510 + 80 \cdot 495 = 82174,
   $$
   over $166 \times 165 = 27390$ ordered distinct pairs, giving
   $\operatorname{dist}_{\mathrm{avg}}(C(G_{269})) = 82174 / 27390 = 3 + 2 / 13695 > 3$,
   hence $\lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C(G_{269})) \rceil \ge 5 > 4 \ge \gamma_t(G_{269})$.
-/

namespace GraphConjecture269Disproof

open SimpleGraph

/-! ### 1. Verbatim FormalConjectures Definitions -/

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`.
Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsTotalDominating {α : Type*} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices.
Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsTotalNDominatingSet {α : Type*} (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G (D : Set α)
  card_eq : D.card = n

/-- The total domination number of `G`.
Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def totalDominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

/-- The average distance between distinct vertices of a set `S`.
Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
noncomputable def distAvgSet {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

/-! ### 2. The 170-Vertex $C_4$-Free Counterexample $G_{269}$ -/

/-- Structured 170-vertex type of the Zhu–Wang counterexample. -/
inductive V269 : Type
  | a1 | b1 | a2 | b2 | l1 | l2
  | p (i : Fin 21)
  | q (i : Fin 21)
  | x (i : Fin 21)
  | z (i : Fin 21)
  | u (j : Fin 40)
  | v (j : Fin 40)
  deriving DecidableEq

/-- Canonical equivalence witnessing finiteness (`|V269| = 6 + 4*21 + 2*40 = 170`). -/
def equivV269 : V269 ≃ (Fin 6 ⊕ ((Fin 4 × Fin 21) ⊕ (Fin 2 × Fin 40))) where
  toFun
    | .a1 => Sum.inl 0
    | .b1 => Sum.inl 1
    | .a2 => Sum.inl 2
    | .b2 => Sum.inl 3
    | .l1 => Sum.inl 4
    | .l2 => Sum.inl 5
    | .p i => Sum.inr (Sum.inl (0, i))
    | .q i => Sum.inr (Sum.inl (1, i))
    | .x i => Sum.inr (Sum.inl (2, i))
    | .z i => Sum.inr (Sum.inl (3, i))
    | .u j => Sum.inr (Sum.inr (0, j))
    | .v j => Sum.inr (Sum.inr (1, j))
  invFun
    | Sum.inl ⟨0, _⟩ => .a1
    | Sum.inl ⟨1, _⟩ => .b1
    | Sum.inl ⟨2, _⟩ => .a2
    | Sum.inl ⟨3, _⟩ => .b2
    | Sum.inl ⟨4, _⟩ => .l1
    | Sum.inl ⟨5, _⟩ => .l2
    | Sum.inr (Sum.inl (⟨0, _⟩, i)) => .p i
    | Sum.inr (Sum.inl (⟨1, _⟩, i)) => .q i
    | Sum.inr (Sum.inl (⟨2, _⟩, i)) => .x i
    | Sum.inr (Sum.inl (⟨3, _⟩, i)) => .z i
    | Sum.inr (Sum.inr (⟨0, _⟩, j)) => .u j
    | Sum.inr (Sum.inr (⟨1, _⟩, j)) => .v j
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with k | (⟨k, i⟩ | ⟨k, j⟩)
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl

instance : Fintype V269 := Fintype.ofEquiv _ equivV269.symm

instance : Nontrivial V269 := ⟨⟨.a1, .b1, by decide⟩⟩

/-- Adjacency relation of $G_{269}$ (271 undirected edges). -/
def adj269 : V269 → V269 → Prop
  | .a1, .b1 | .b1, .a1 => True
  | .a2, .b2 | .b2, .a2 => True
  | .a1, .l1 | .l1, .a1 => True
  | .a2, .l2 | .l2, .a2 => True
  | .a1, .p _ | .p _, .a1 => True
  | .a1, .x _ | .x _, .a1 => True
  | .a2, .q _ | .q _, .a2 => True
  | .a2, .z _ | .z _, .a2 => True
  | .p i, .q j | .q j, .p i => i = j
  | .p i, .x j | .x j, .p i => i = j
  | .q i, .z j | .z j, .q i => i = j
  | .b1, .u _ | .u _, .b1 => True
  | .b2, .v _ | .v _, .b2 => True
  | .u i, .v j | .v j, .u i => i = j
  | _, _ => False

/-- The Zhu–Wang 170-vertex counterexample graph $G_{269}$. -/
def G269 : SimpleGraph V269 where
  Adj := adj269
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [adj269]⟩
  loopless := ⟨fun u => by cases u <;> simp [adj269]⟩

lemma sum_V269 {M : Type*} [AddCommMonoid M] (f : V269 → M) :
    ∑ w : V269, f w =
      f .a1 + f .b1 + f .a2 + f .b2 + f .l1 + f .l2 +
      (∑ i : Fin 21, f (.p i)) + (∑ i : Fin 21, f (.q i)) +
      (∑ i : Fin 21, f (.x i)) + (∑ i : Fin 21, f (.z i)) +
      (∑ j : Fin 40, f (.u j)) + (∑ j : Fin 40, f (.v j)) := by
  rw [Fintype.sum_equiv equivV269 f (fun s => f (equivV269.symm s)) (fun w => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [equivV269, Equiv.coe_fn_symm_mk]
  abel

/-! ### 3. Total Domination ($\gamma_t(G_{269}) \le 4$) and $C_4$-Freeness -/

lemma G269_totalDom_le_4 : totalDominationNumber G269 ≤ 4 := by
  unfold totalDominationNumber
  apply Nat.sInf_le
  refine ⟨({.a1, .b1, .a2, .b2} : Finset V269), ?_, by decide⟩
  intro w
  cases w with
  | a1 => exact ⟨.b1, by simp, trivial⟩
  | b1 => exact ⟨.a1, by simp, trivial⟩
  | a2 => exact ⟨.b2, by simp, trivial⟩
  | b2 => exact ⟨.a2, by simp, trivial⟩
  | l1 => exact ⟨.a1, by simp, trivial⟩
  | l2 => exact ⟨.a2, by simp, trivial⟩
  | p i => exact ⟨.a1, by simp, trivial⟩
  | q i => exact ⟨.a2, by simp, trivial⟩
  | x i => exact ⟨.a1, by simp, trivial⟩
  | z i => exact ⟨.a2, by simp, trivial⟩
  | u j => exact ⟨.b1, by simp, trivial⟩
  | v j => exact ⟨.b2, by simp, trivial⟩

/-- Helper: every vertex `v` in a 4-cycle has two distinct neighbors `y₁ ≠ y₂` that share another
common neighbor `w ≠ v`. We refute this for every vertex class of `V269`. -/
lemma G269_no_c4_at (v y₁ y₂ w : V269)
    (hy : y₁ ≠ y₂) (hvw : v ≠ w)
    (h1 : G269.Adj v y₁) (h2 : G269.Adj v y₂)
    (h3 : G269.Adj y₁ w) (h4 : G269.Adj y₂ w) : False := by
  cases v with
  | l1 =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    exact hy rfl
  | l2 =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    exact hy rfl
  | x i =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; exact hy rfl
  | z i =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; exact hy rfl
  | u j =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; exact hy rfl
  | v j =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; exact hy rfl
  | p i =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; exact hy rfl
    · subst h1 h2; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1 h2; exact hy rfl
  | q i =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; exact hy rfl
    · subst h1 h2; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1; cases w <;> simp [G269, adj269] at h3 h4; subst h3; exact hvw rfl
    · subst h1 h2; cases w <;> simp [G269, adj269] at h3 h4; subst h4; exact hvw rfl
    · subst h1 h2; exact hy rfl
  | a1 =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4
      · exact hvw rfl
      · subst h3 h4; exact hy rfl
      · subst h3 h4; exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4
      · exact hvw rfl
      · subst h3 h4; exact hy rfl
  | b1 =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4
      · exact hvw rfl
      · subst h3 h4; exact hy rfl
  | a2 =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4
      · exact hvw rfl
      · subst h3 h4; exact hy rfl
      · subst h3 h4; exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4
      · exact hvw rfl
      · subst h3 h4; exact hy rfl
  | b2 =>
    cases y₁ <;> cases y₂ <;> simp [G269, adj269] at h1 h2
    · exact hy rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4; exact hvw rfl
    · cases w <;> simp [G269, adj269] at h3 h4
      · exact hvw rfl
      · subst h3 h4; exact hy rfl

/-- $G_{269}$ contains no 4-cycle (induced or non-induced). -/
lemma G269_c4_free :
    ¬ ∃ a b c d : V269, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G269.Adj a b ∧ G269.Adj b c ∧ G269.Adj c d ∧ G269.Adj d a := by
  rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
  have h1 : G269.Adj a d := G269.symm.symm _ _ hda
  have h2 : G269.Adj d c := G269.symm.symm _ _ hcd
  exact G269_no_c4_at a b d c hbd hac hab h1 hbc h2

/-! ### 4. Exact All-Pairs Distance Function & Proof -/

/-- Vertex class index in `Fin 12`. -/
def kind269 : V269 → Fin 12
  | .a1 => 0 | .b1 => 1 | .a2 => 2 | .b2 => 3 | .l1 => 4 | .l2 => 5
  | .p _ => 6 | .q _ => 7 | .x _ => 8 | .z _ => 9 | .u _ => 10 | .v _ => 11

/-- Family index (`0` for unindexed singletons). -/
def idx269 : V269 → ℕ
  | .a1 | .b1 | .a2 | .b2 | .l1 | .l2 => 0
  | .p i | .q i | .x i | .z i => i.val
  | .u j | .v j => j.val

/-- Exact distance table when two vertices share the same index (or at least one is a singleton). -/
def sameTbl : Fin 12 → Fin 12 → ℕ
  | 0, k => ![0, 1, 3, 4, 1, 4, 1, 2, 1, 3, 2, 3] k
  | 1, k => ![1, 0, 4, 3, 2, 5, 2, 3, 2, 4, 1, 2] k
  | 2, k => ![3, 4, 0, 1, 4, 1, 2, 1, 3, 1, 3, 2] k
  | 3, k => ![4, 3, 1, 0, 5, 2, 3, 2, 4, 2, 2, 1] k
  | 4, k => ![1, 2, 4, 5, 0, 5, 2, 3, 2, 4, 3, 4] k
  | 5, k => ![4, 5, 1, 2, 5, 0, 3, 2, 4, 2, 4, 3] k
  | 6, k => ![1, 2, 2, 3, 2, 3, 0, 1, 1, 2, 3, 4] k
  | 7, k => ![2, 3, 1, 2, 3, 2, 1, 0, 2, 1, 4, 3] k
  | 8, k => ![1, 2, 3, 4, 2, 4, 1, 2, 0, 3, 3, 4] k
  | 9, k => ![3, 4, 1, 2, 4, 2, 2, 1, 3, 0, 4, 3] k
  | 10, k => ![2, 1, 3, 2, 3, 4, 3, 4, 3, 4, 0, 1] k
  | 11, k => ![3, 2, 2, 1, 4, 3, 4, 3, 4, 3, 1, 0] k

/-- Exact distance table when two vertices have different indices. -/
def diffTbl : Fin 12 → Fin 12 → ℕ
  | 0, k => ![0, 1, 3, 4, 1, 4, 1, 2, 1, 3, 2, 3] k
  | 1, k => ![1, 0, 4, 3, 2, 5, 2, 3, 2, 4, 1, 2] k
  | 2, k => ![3, 4, 0, 1, 4, 1, 2, 1, 3, 1, 3, 2] k
  | 3, k => ![4, 3, 1, 0, 5, 2, 3, 2, 4, 2, 2, 1] k
  | 4, k => ![1, 2, 4, 5, 0, 5, 2, 3, 2, 4, 3, 4] k
  | 5, k => ![4, 5, 1, 2, 5, 0, 3, 2, 4, 2, 4, 3] k
  | 6, k => ![1, 2, 2, 3, 2, 3, 2, 3, 2, 3, 3, 4] k
  | 7, k => ![2, 3, 1, 2, 3, 2, 3, 2, 3, 2, 4, 3] k
  | 8, k => ![1, 2, 3, 4, 2, 4, 2, 3, 2, 4, 3, 4] k
  | 9, k => ![3, 4, 1, 2, 4, 2, 3, 2, 4, 2, 4, 3] k
  | 10, k => ![2, 1, 3, 2, 3, 4, 3, 4, 3, 4, 2, 3] k
  | 11, k => ![3, 2, 2, 1, 4, 3, 4, 3, 4, 3, 3, 2] k

/-- Closed-form distance oracle on $G_{269}$. -/
def dist269 (u v : V269) : ℕ :=
  if idx269 u = idx269 v then sameTbl (kind269 u) (kind269 v)
  else diffTbl (kind269 u) (kind269 v)

lemma sameTbl_eq_diffTbl_of_lt6 :
    ∀ a b : Fin 12, a.val < 6 → sameTbl a b = diffTbl a b := by decide

lemma sameTbl_eq_diffTbl_of_lt6_right :
    ∀ a b : Fin 12, b.val < 6 → sameTbl a b = diffTbl a b := by decide

lemma sameTbl_eq_zero_iff : ∀ a b : Fin 12, sameTbl a b = 0 ↔ a = b := by decide

lemma diffTbl_eq_zero_imp : ∀ a b : Fin 12, diffTbl a b = 0 → a = b ∧ a.val < 6 := by decide

lemma dist269_eq_zero_iff (u v : V269) : dist269 u v = 0 ↔ u = v := by
  constructor
  · intro h
    unfold dist269 at h
    split_ifs at h with hi
    · have hk : kind269 u = kind269 v := (sameTbl_eq_zero_iff _ _).mp h
      cases u <;> cases v <;> simp [kind269, idx269] at hk hi ⊢
      all_goals exact Fin.ext hi
    · obtain ⟨hk, hlt⟩ := diffTbl_eq_zero_imp _ _ h
      cases u <;> cases v <;> simp [kind269, idx269] at hk hlt hi
  · rintro rfl
    unfold dist269
    rw [if_pos rfl, sameTbl_eq_zero_iff]

/-- Finite 1-Lipschitz verification table for hub-adjacent edges (where at least one endpoint has `kind < 6`). -/
lemma lip_cross_table :
    ∀ a b : Fin 12,
      ((a = 0 ∧ (b = 1 ∨ b = 4 ∨ b = 6 ∨ b = 8)) ∨
       (a = 1 ∧ (b = 0 ∨ b = 10)) ∨
       (a = 2 ∧ (b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9)) ∨
       (a = 3 ∧ (b = 2 ∨ b = 11)) ∨
       (a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 2) ∨
       (a = 6 ∧ b = 0) ∨ (a = 8 ∧ b = 0) ∨
       (a = 7 ∧ b = 2) ∨ (a = 9 ∧ b = 2) ∨
       (a = 10 ∧ b = 1) ∨ (a = 11 ∧ b = 3)) →
      ∀ c : Fin 12,
        sameTbl a c ≤ sameTbl b c + 1 ∧ sameTbl a c ≤ diffTbl b c + 1 ∧
        diffTbl a c ≤ sameTbl b c + 1 ∧ diffTbl a c ≤ diffTbl b c + 1 := by
  decide

/-- Finite 1-Lipschitz verification table for same-index edges `(p,q), (p,x), (q,z), (u,v)`. -/
lemma lip_same_table :
    ∀ a b : Fin 12,
      ((a = 6 ∧ (b = 7 ∨ b = 8)) ∨ (a = 7 ∧ (b = 6 ∨ b = 9)) ∨
       (a = 8 ∧ b = 6) ∨ (a = 9 ∧ b = 7) ∨
       (a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 10)) →
      ∀ c : Fin 12,
        sameTbl a c ≤ sameTbl b c + 1 ∧ diffTbl a c ≤ diffTbl b c + 1 := by
  decide

lemma dist269_lip_cross (u v w : V269)
    (h : sameTbl (kind269 u) (kind269 w) ≤ sameTbl (kind269 v) (kind269 w) + 1 ∧
         sameTbl (kind269 u) (kind269 w) ≤ diffTbl (kind269 v) (kind269 w) + 1 ∧
         diffTbl (kind269 u) (kind269 w) ≤ sameTbl (kind269 v) (kind269 w) + 1 ∧
         diffTbl (kind269 u) (kind269 w) ≤ diffTbl (kind269 v) (kind269 w) + 1) :
    dist269 u w ≤ dist269 v w + 1 := by
  unfold dist269
  split_ifs <;> omega

lemma dist269_lip_same (u v w : V269) (hi : idx269 u = idx269 v)
    (h : sameTbl (kind269 u) (kind269 w) ≤ sameTbl (kind269 v) (kind269 w) + 1 ∧
         diffTbl (kind269 u) (kind269 w) ≤ diffTbl (kind269 v) (kind269 w) + 1) :
    dist269 u w ≤ dist269 v w + 1 := by
  unfold dist269
  rw [hi]
  split_ifs <;> omega

/-- Every edge of $G_{269}$ changes `dist269 · w` by at most `1`. -/
lemma dist269_lip (u v w : V269) (h : G269.Adj u v) :
    dist269 u w ≤ dist269 v w + 1 := by
  cases u <;> cases v <;> simp only [G269, adj269] at h
  all_goals first
    | (exact dist269_lip_cross _ _ w
        (lip_cross_table (kind269 _) (kind269 _) (by dsimp only [kind269]; decide) (kind269 w)))
    | (subst h; exact dist269_lip_same _ _ w rfl
        (lip_same_table (kind269 _) (kind269 _) (by dsimp only [kind269]; decide) (kind269 w)))

/-- Lower bound: `dist269 u v ≤ w.length` for every walk `w` from `u` to `v`. -/
lemma dist269_le_walk_length {u v : V269} (w : G269.Walk u v) :
    dist269 u v ≤ w.length := by
  induction w with
  | nil => simp [dist269_eq_zero_iff]
  | @cons a b c hadj tail ih =>
    have hlip := dist269_lip a b c hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Explicit next-hop shortest-path routing function on $G_{269}$. -/
def nextHop269 : V269 → V269 → V269
  | .a1, .l1 => .l1
  | .a1, .b1 | .a1, .u _ | .a1, .v _ | .a1, .b2 => .b1
  | .a1, .x i => .x i
  | .a1, .p i | .a1, .q i | .a1, .z i => .p i
  | .a1, _ => .p 0
  | .b1, .a1 | .b1, .l1 | .b1, .p _ | .b1, .x _ | .b1, .q _ | .b1, .z _ | .b1, .a2 => .a1
  | .b1, .u j | .b1, .v j => .u j
  | .b1, _ => .u 0
  | .a2, .l2 => .l2
  | .a2, .b2 | .a2, .v _ | .a2, .u _ | .a2, .b1 => .b2
  | .a2, .z i => .z i
  | .a2, .q i | .a2, .p i | .a2, .x i => .q i
  | .a2, _ => .q 0
  | .b2, .a2 | .b2, .l2 | .b2, .q _ | .b2, .z _ | .b2, .p _ | .b2, .x _ | .b2, .a1 => .a2
  | .b2, .v j | .b2, .u j => .v j
  | .b2, _ => .v 0
  | .l1, _ => .a1
  | .l2, _ => .a2
  | .p i, .x j => if i = j then .x i else .a1
  | .p i, .q _ | .p i, .z _ | .p i, .a2 | .p i, .b2 | .p i, .l2 => .q i
  | .p _, _ => .a1
  | .q i, .z j => if i = j then .z i else .a2
  | .q i, .p _ | .q i, .x _ | .q i, .a1 | .q i, .b1 | .q i, .l1 => .p i
  | .q _, _ => .a2
  | .x i, .p j | .x i, .q j => if i = j then .p i else .a1
  | .x i, .z _ | .x i, .a2 | .x i, .b2 | .x i, .l2 => .p i
  | .x _, _ => .a1
  | .z i, .q j | .z i, .p j => if i = j then .q i else .a2
  | .z i, .x _ | .z i, .a1 | .z i, .b1 | .z i, .l1 => .q i
  | .z _, _ => .a2
  | .u j, .v _ | .u j, .b2 | .u j, .a2 | .u j, .l2 | .u j, .q _ | .u j, .z _ => .v j
  | .u _, _ => .b1
  | .v j, .u _ | .v j, .b1 | .v j, .a1 | .v j, .l1 | .v j, .p _ | .v j, .x _ => .u j
  | .v _, _ => .b2

lemma nextHop269_adj (u v : V269) : G269.Adj u (nextHop269 u v) := by
  cases u <;> cases v <;> simp [nextHop269, G269, adj269]
  all_goals split_ifs <;> simp

lemma dist269_eq_cond (u v : V269) :
    dist269 u v = cond (idx269 u == idx269 v) (sameTbl (kind269 u) (kind269 v))
      (diffTbl (kind269 u) (kind269 v)) := by
  unfold dist269
  by_cases h : idx269 u = idx269 v
  · simp [h]
  · simp [h, beq_false_of_ne h]

lemma dist269_const_eq (u v : V269) (c : ℕ)
    (hs : sameTbl (kind269 u) (kind269 v) = c) (hd : diffTbl (kind269 u) (kind269 v) = c) :
    dist269 u v = c := by
  rw [dist269_eq_cond]
  cases (idx269 u == idx269 v)
  · exact hd
  · exact hs

lemma dist269_ite_eq (u v : V269) (a b : ℕ)
    (hs : sameTbl (kind269 u) (kind269 v) = a) (hd : diffTbl (kind269 u) (kind269 v) = b) :
    dist269 u v = if idx269 u = idx269 v then a else b := by
  unfold dist269
  rw [hs, hd]

lemma nextHop269_dist (u v : V269) (hne : u ≠ v) :
    dist269 (nextHop269 u v) v + 1 = dist269 u v := by
  cases u with
  | a1 =>
    cases v with
    | a1 => exact absurd rfl hne
    | b1 | a2 | b2 | l1 | l2 => rfl
    | p i | q i | x i | z i =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == i.val) <;> (simp; rfl)
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> rfl
  | b1 =>
    cases v with
    | b1 => exact absurd rfl hne
    | a1 | a2 | b2 | l1 | l2 => rfl
    | p i | q i | x i | z i =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == i.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> (simp; rfl)
  | a2 =>
    cases v with
    | a2 => exact absurd rfl hne
    | a1 | b1 | b2 | l1 | l2 => rfl
    | p i | q i | x i | z i =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == i.val) <;> (simp; rfl)
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> rfl
  | b2 =>
    cases v with
    | b2 => exact absurd rfl hne
    | a1 | b1 | a2 | l1 | l2 => rfl
    | p i | q i | x i | z i =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == i.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> (simp; rfl)
  | l1 =>
    cases v with
    | l1 => exact absurd rfl hne
    | a1 | b1 | a2 | b2 | l2 => rfl
    | p i | q i | x i | z i =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == i.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> rfl
  | l2 =>
    cases v with
    | l2 => exact absurd rfl hne
    | a1 | b1 | a2 | b2 | l1 => rfl
    | p i | q i | x i | z i =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == i.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> rfl
  | p i =>
    cases v with
    | p j =>
      have hij : (i.val == j.val) = false := beq_false_of_ne (fun h => hne (congrArg V269.p (Fin.ext h)))
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]; rw [hij]
      cases (0 == j.val) <;> rfl
    | x j =>
      by_cases hij : i = j
      · subst hij
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_pos rfl]
        dsimp only [idx269, kind269]; simp [sameTbl]
      · have hval : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_neg hij]
        dsimp only [idx269, kind269]; rw [hval]; cases (0 == j.val) <;> rfl
    | a1 | b1 | a2 | b2 | l1 | l2 =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == 0) <;> rfl
    | q j | z j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == j.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> cases (i.val == j.val) <;> rfl
  | q i =>
    cases v with
    | q j =>
      have hij : (i.val == j.val) = false := beq_false_of_ne (fun h => hne (congrArg V269.q (Fin.ext h)))
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]; rw [hij]
      cases (0 == j.val) <;> rfl
    | z j =>
      by_cases hij : i = j
      · subst hij
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_pos rfl]
        dsimp only [idx269, kind269]; simp [sameTbl]
      · have hval : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_neg hij]
        dsimp only [idx269, kind269]; rw [hval]; cases (0 == j.val) <;> rfl
    | a1 | b1 | a2 | b2 | l1 | l2 =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == 0) <;> rfl
    | p j | x j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == j.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> cases (i.val == j.val) <;> rfl
  | x i =>
    cases v with
    | x j =>
      have hij : (i.val == j.val) = false := beq_false_of_ne (fun h => hne (congrArg V269.x (Fin.ext h)))
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]; rw [hij]
      cases (0 == j.val) <;> rfl
    | p j =>
      by_cases hij : i = j
      · subst hij
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_pos rfl]
        dsimp only [idx269, kind269]; simp [sameTbl]
      · have hval : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_neg hij]
        dsimp only [idx269, kind269]; rw [hval]; cases (0 == j.val) <;> rfl
    | q j =>
      by_cases hij : i = j
      · subst hij
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_pos rfl]
        dsimp only [idx269, kind269]; simp [sameTbl]
      · have hval : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_neg hij]
        dsimp only [idx269, kind269]; rw [hval]; cases (0 == j.val) <;> rfl
    | a1 | b1 | a2 | b2 | l1 | l2 =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == 0) <;> rfl
    | z j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == j.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> cases (i.val == j.val) <;> rfl
  | z i =>
    cases v with
    | z j =>
      have hij : (i.val == j.val) = false := beq_false_of_ne (fun h => hne (congrArg V269.z (Fin.ext h)))
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]; rw [hij]
      cases (0 == j.val) <;> rfl
    | q j =>
      by_cases hij : i = j
      · subst hij
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_pos rfl]
        dsimp only [idx269, kind269]; simp [sameTbl]
      · have hval : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_neg hij]
        dsimp only [idx269, kind269]; rw [hval]; cases (0 == j.val) <;> rfl
    | p j =>
      by_cases hij : i = j
      · subst hij
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_pos rfl]
        dsimp only [idx269, kind269]; simp [sameTbl]
      · have hval : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269]; rw [if_neg hij]
        dsimp only [idx269, kind269]; rw [hval]; cases (0 == j.val) <;> rfl
    | a1 | b1 | a2 | b2 | l1 | l2 =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == 0) <;> rfl
    | x j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == j.val) <;> rfl
    | u j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> cases (i.val == j.val) <;> rfl
  | u i =>
    cases v with
    | u j =>
      have hij : (i.val == j.val) = false := beq_false_of_ne (fun h => hne (congrArg V269.u (Fin.ext h)))
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]; rw [hij]
      cases (0 == j.val) <;> rfl
    | a1 | b1 | a2 | b2 | l1 | l2 =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == 0) <;> rfl
    | p j | x j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> cases (i.val == j.val) <;> rfl
    | q j | z j | v j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == j.val) <;> rfl
  | v i =>
    cases v with
    | v j =>
      have hij : (i.val == j.val) = false := beq_false_of_ne (fun h => hne (congrArg V269.v (Fin.ext h)))
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]; rw [hij]
      cases (0 == j.val) <;> rfl
    | a1 | b1 | a2 | b2 | l1 | l2 =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == 0) <;> rfl
    | q j | z j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (0 == j.val) <;> cases (i.val == j.val) <;> rfl
    | p j | x j | u j =>
      rw [dist269_eq_cond, dist269_eq_cond]; dsimp only [nextHop269, idx269, kind269]
      cases (i.val == j.val) <;> rfl

/-- Constructive shortest walk of exact length `dist269 u v`. -/
lemma exists_walk_dist269 (u v : V269) :
    ∃ w : G269.Walk u v, w.length = dist269 u v := by
  suffices ∀ d : ℕ, ∀ u v : V269, dist269 u v = d → ∃ w : G269.Walk u v, w.length = d from
    this (dist269 u v) u v rfl
  intro d
  induction d with
  | zero =>
    intro u v h0
    have heq : u = v := (dist269_eq_zero_iff u v).mp h0
    subst heq
    exact ⟨.nil, rfl⟩
  | succ d ih =>
    intro u v hd
    have hne : u ≠ v := fun h => by
      have h0 : dist269 u v = 0 := (dist269_eq_zero_iff u v).mpr h
      omega
    have hstep := nextHop269_dist u v hne
    have hdw : dist269 (nextHop269 u v) v = d := by omega
    obtain ⟨tail, hlen⟩ := ih (nextHop269 u v) v hdw
    exact ⟨.cons (nextHop269_adj u v) tail, by simp [hlen]⟩

lemma G269_connected : G269.Connected :=
  ⟨fun u v => let ⟨w, _⟩ := exists_walk_dist269 u v; ⟨w⟩⟩

/-- Exact all-pairs distance theorem: `G269.dist u v = dist269 u v` for all `u, v : V269`. -/
theorem G269_dist_eq (u v : V269) : G269.dist u v = dist269 u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_dist269 u v
    exact hw ▸ G269.dist_le w
  · obtain ⟨w, hw⟩ := (G269_connected u v).exists_walk_length_eq_dist
    exact hw ▸ dist269_le_walk_length w

lemma G269_edist_eq (u v : V269) : G269.edist u v = (dist269 u v : ℕ∞) := by
  rw [← G269_dist_eq u v, SimpleGraph.dist]
  exact (ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr (G269_connected u v))).symm

/-! ### 5. Exact Center Characterization: `G269.center = V269 \ {b1, b2, l1, l2}` (Size 166) -/

/-- Decidable predicate for membership in the center of $G_{269}$. -/
def isCenter269 : V269 → Bool
  | .b1 | .b2 | .l1 | .l2 => false
  | _ => true

lemma dist269_le_4_of_center (u v : V269) (hu : isCenter269 u = true) :
    dist269 u v ≤ 4 := by
  have htbl : ∀ a b : Fin 12,
      a ≠ 1 → a ≠ 3 → a ≠ 4 → a ≠ 5 → sameTbl a b ≤ 4 ∧ diffTbl a b ≤ 4 := by decide
  have ha : kind269 u ≠ 1 ∧ kind269 u ≠ 3 ∧ kind269 u ≠ 4 ∧ kind269 u ≠ 5 := by
    cases u <;> simp [isCenter269, kind269] at hu ⊢
  have hb := htbl (kind269 u) (kind269 v) ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  unfold dist269
  split_ifs <;> omega

lemma exists_dist269_eq_4_of_center (u : V269) (hu : isCenter269 u = true) :
    ∃ v : V269, dist269 u v = 4 := by
  cases u with
  | a1 => exact ⟨.b2, rfl⟩
  | a2 => exact ⟨.b1, rfl⟩
  | p _ => exact ⟨.v 0, dist269_const_eq _ _ 4 rfl rfl⟩
  | q _ => exact ⟨.u 0, dist269_const_eq _ _ 4 rfl rfl⟩
  | x _ => exact ⟨.b2, dist269_const_eq _ _ 4 rfl rfl⟩
  | z _ => exact ⟨.b1, dist269_const_eq _ _ 4 rfl rfl⟩
  | u _ => exact ⟨.l2, dist269_const_eq _ _ 4 rfl rfl⟩
  | v _ => exact ⟨.l1, dist269_const_eq _ _ 4 rfl rfl⟩
  | b1 | b2 | l1 | l2 => simp [isCenter269] at hu

lemma exists_dist269_eq_5_of_not_center (u : V269) (hu : isCenter269 u = false) :
    ∃ v : V269, dist269 u v = 5 := by
  cases u with
  | b1 => exact ⟨.l2, by decide⟩
  | b2 => exact ⟨.l1, by decide⟩
  | l1 => exact ⟨.b2, by decide⟩
  | l2 => exact ⟨.b1, by decide⟩
  | a1 | a2 | p _ | q _ | x _ | z _ | u _ | v _ => simp [isCenter269] at hu

lemma G269_eccent_eq_4_of_center (u : V269) (hu : isCenter269 u = true) :
    G269.eccent u = 4 := by
  apply le_antisymm
  · exact iSup_le fun v => by
      rw [G269_edist_eq]
      exact Nat.cast_le.mpr (dist269_le_4_of_center u v hu)
  · obtain ⟨v, hv⟩ := exists_dist269_eq_4_of_center u hu
    calc (4 : ℕ∞) = (dist269 u v : ℕ∞) := by rw [hv]; rfl
      _ = G269.edist u v := (G269_edist_eq u v).symm
      _ ≤ G269.eccent u := le_iSup (G269.edist u) v

lemma G269_eccent_ge_5_of_not_center (u : V269) (hu : isCenter269 u = false) :
    5 ≤ G269.eccent u := by
  obtain ⟨v, hv⟩ := exists_dist269_eq_5_of_not_center u hu
  calc (5 : ℕ∞) = (dist269 u v : ℕ∞) := by rw [hv]; rfl
    _ = G269.edist u v := (G269_edist_eq u v).symm
    _ ≤ G269.eccent u := le_iSup (G269.edist u) v

lemma G269_radius_eq_4 : G269.radius = 4 := by
  apply le_antisymm
  · calc G269.radius ≤ G269.eccent .a1 := G269.radius_le_eccent
      _ = 4 := G269_eccent_eq_4_of_center .a1 rfl
  · refine le_iInf fun u => ?_
    cases h : isCenter269 u
    · exact le_trans (by decide : (4 : ℕ∞) ≤ 5) (G269_eccent_ge_5_of_not_center u h)
    · rw [G269_eccent_eq_4_of_center u h]

lemma mem_center_G269_iff (u : V269) : u ∈ G269.center ↔ isCenter269 u = true := by
  rw [SimpleGraph.mem_center_iff, G269_radius_eq_4]
  cases h : isCenter269 u
  · simp only [Bool.false_eq_true, iff_false]
    intro heq
    have h5 := G269_eccent_ge_5_of_not_center u h
    rw [heq] at h5
    exact absurd h5 (by decide)
  · simp [G269_eccent_eq_4_of_center u h]

/-! ### 6. Exact Center Distance Sum: $82174 / 27390 = 3 + 2 / 13695 > 3$ -/

/-- Explicit center `Finset` of $G_{269}$. -/
def C269 : Finset V269 := Finset.univ.filter fun u => isCenter269 u = true

lemma sum_C269 {M : Type*} [AddCommMonoid M] (f : V269 → M) :
    ∑ w ∈ C269, f w =
      f .a1 + f .a2 +
      (∑ i : Fin 21, f (.p i)) + (∑ i : Fin 21, f (.q i)) +
      (∑ i : Fin 21, f (.x i)) + (∑ i : Fin 21, f (.z i)) +
      (∑ j : Fin 40, f (.u j)) + (∑ j : Fin 40, f (.v j)) := by
  rw [C269, Finset.sum_filter, sum_V269]
  simp only [isCenter269, ↓reduceIte, Bool.false_eq_true, add_zero]

lemma card_C269 : C269.card = 166 := by
  rw [Finset.card_eq_sum_ones, sum_C269]
  simp

lemma sum_ite_fin {n : ℕ} (i : Fin n) (a b : ℕ) :
    (∑ j : Fin n, if i.val = j.val then a else b) = a + (n - 1) * b := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : (∑ j ∈ Finset.univ.erase i, if i.val = j.val then a else b) =
      ∑ _j ∈ Finset.univ.erase i, b := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i.val ≠ j.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
    simp [hne]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

lemma dist269_center_row_sum (u : V269) (hu : isCenter269 u = true) :
    (∑ w ∈ C269, dist269 u w) =
      match u with
      | .a1 | .a2 => 350
      | .p _ | .q _ => 487
      | .x _ | .z _ => 510
      | .u _ | .v _ => 495
      | _ => 0 := by
  rw [sum_C269]
  cases u with
  | b1 | b2 | l1 | l2 => simp [isCenter269] at hu
  | a1 =>
    have h1 : ∀ w, dist269 .a1 w = sameTbl 0 (kind269 w) := fun w => by
      unfold dist269; simp only [kind269]; split_ifs
      · rfl
      · exact (sameTbl_eq_diffTbl_of_lt6 0 (kind269 w) (by decide)).symm
    simp only [h1, kind269, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    decide
  | a2 =>
    have h1 : ∀ w, dist269 .a2 w = sameTbl 2 (kind269 w) := fun w => by
      unfold dist269; simp only [kind269]; split_ifs
      · rfl
      · exact (sameTbl_eq_diffTbl_of_lt6 2 (kind269 w) (by decide)).symm
    simp only [h1, kind269, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    decide
  | p i =>
    have ha1 : dist269 (.p i) .a1 = 1 := dist269_const_eq _ _ 1 rfl rfl
    have ha2 : dist269 (.p i) .a2 = 2 := dist269_const_eq _ _ 2 rfl rfl
    have hp : ∀ j : Fin 21, dist269 (.p i) (.p j) = if i.val = j.val then 0 else 2 := fun j =>
      dist269_ite_eq (.p i) (.p j) 0 2 rfl rfl
    have hq : ∀ j : Fin 21, dist269 (.p i) (.q j) = if i.val = j.val then 1 else 3 := fun j =>
      dist269_ite_eq (.p i) (.q j) 1 3 rfl rfl
    have hx : ∀ j : Fin 21, dist269 (.p i) (.x j) = if i.val = j.val then 1 else 2 := fun j =>
      dist269_ite_eq (.p i) (.x j) 1 2 rfl rfl
    have hz : ∀ j : Fin 21, dist269 (.p i) (.z j) = if i.val = j.val then 2 else 3 := fun j =>
      dist269_ite_eq (.p i) (.z j) 2 3 rfl rfl
    have hu' : ∀ j : Fin 40, dist269 (.p i) (.u j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    have hv' : ∀ j : Fin 40, dist269 (.p i) (.v j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    simp only [ha1, ha2, hp, hq, hx, hz, hu', hv', sum_ite_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  | q i =>
    have ha1 : dist269 (.q i) .a1 = 2 := dist269_const_eq _ _ 2 rfl rfl
    have ha2 : dist269 (.q i) .a2 = 1 := dist269_const_eq _ _ 1 rfl rfl
    have hp : ∀ j : Fin 21, dist269 (.q i) (.p j) = if i.val = j.val then 1 else 3 := fun j =>
      dist269_ite_eq (.q i) (.p j) 1 3 rfl rfl
    have hq : ∀ j : Fin 21, dist269 (.q i) (.q j) = if i.val = j.val then 0 else 2 := fun j =>
      dist269_ite_eq (.q i) (.q j) 0 2 rfl rfl
    have hx : ∀ j : Fin 21, dist269 (.q i) (.x j) = if i.val = j.val then 2 else 3 := fun j =>
      dist269_ite_eq (.q i) (.x j) 2 3 rfl rfl
    have hz : ∀ j : Fin 21, dist269 (.q i) (.z j) = if i.val = j.val then 1 else 2 := fun j =>
      dist269_ite_eq (.q i) (.z j) 1 2 rfl rfl
    have hu' : ∀ j : Fin 40, dist269 (.q i) (.u j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    have hv' : ∀ j : Fin 40, dist269 (.q i) (.v j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    simp only [ha1, ha2, hp, hq, hx, hz, hu', hv', sum_ite_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  | x i =>
    have ha1 : dist269 (.x i) .a1 = 1 := dist269_const_eq _ _ 1 rfl rfl
    have ha2 : dist269 (.x i) .a2 = 3 := dist269_const_eq _ _ 3 rfl rfl
    have hp : ∀ j : Fin 21, dist269 (.x i) (.p j) = if i.val = j.val then 1 else 2 := fun j =>
      dist269_ite_eq (.x i) (.p j) 1 2 rfl rfl
    have hq : ∀ j : Fin 21, dist269 (.x i) (.q j) = if i.val = j.val then 2 else 3 := fun j =>
      dist269_ite_eq (.x i) (.q j) 2 3 rfl rfl
    have hx : ∀ j : Fin 21, dist269 (.x i) (.x j) = if i.val = j.val then 0 else 2 := fun j =>
      dist269_ite_eq (.x i) (.x j) 0 2 rfl rfl
    have hz : ∀ j : Fin 21, dist269 (.x i) (.z j) = if i.val = j.val then 3 else 4 := fun j =>
      dist269_ite_eq (.x i) (.z j) 3 4 rfl rfl
    have hu' : ∀ j : Fin 40, dist269 (.x i) (.u j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    have hv' : ∀ j : Fin 40, dist269 (.x i) (.v j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    simp only [ha1, ha2, hp, hq, hx, hz, hu', hv', sum_ite_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  | z i =>
    have ha1 : dist269 (.z i) .a1 = 3 := dist269_const_eq _ _ 3 rfl rfl
    have ha2 : dist269 (.z i) .a2 = 1 := dist269_const_eq _ _ 1 rfl rfl
    have hp : ∀ j : Fin 21, dist269 (.z i) (.p j) = if i.val = j.val then 2 else 3 := fun j =>
      dist269_ite_eq (.z i) (.p j) 2 3 rfl rfl
    have hq : ∀ j : Fin 21, dist269 (.z i) (.q j) = if i.val = j.val then 1 else 2 := fun j =>
      dist269_ite_eq (.z i) (.q j) 1 2 rfl rfl
    have hx : ∀ j : Fin 21, dist269 (.z i) (.x j) = if i.val = j.val then 3 else 4 := fun j =>
      dist269_ite_eq (.z i) (.x j) 3 4 rfl rfl
    have hz : ∀ j : Fin 21, dist269 (.z i) (.z j) = if i.val = j.val then 0 else 2 := fun j =>
      dist269_ite_eq (.z i) (.z j) 0 2 rfl rfl
    have hu' : ∀ j : Fin 40, dist269 (.z i) (.u j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    have hv' : ∀ j : Fin 40, dist269 (.z i) (.v j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    simp only [ha1, ha2, hp, hq, hx, hz, hu', hv', sum_ite_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  | u i =>
    have ha1 : dist269 (.u i) .a1 = 2 := dist269_const_eq _ _ 2 rfl rfl
    have ha2 : dist269 (.u i) .a2 = 3 := dist269_const_eq _ _ 3 rfl rfl
    have hp : ∀ j : Fin 21, dist269 (.u i) (.p j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    have hq : ∀ j : Fin 21, dist269 (.u i) (.q j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    have hx : ∀ j : Fin 21, dist269 (.u i) (.x j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    have hz : ∀ j : Fin 21, dist269 (.u i) (.z j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    have hu' : ∀ j : Fin 40, dist269 (.u i) (.u j) = if i.val = j.val then 0 else 2 := fun j =>
      dist269_ite_eq (.u i) (.u j) 0 2 rfl rfl
    have hv' : ∀ j : Fin 40, dist269 (.u i) (.v j) = if i.val = j.val then 1 else 3 := fun j =>
      dist269_ite_eq (.u i) (.v j) 1 3 rfl rfl
    simp only [ha1, ha2, hp, hq, hx, hz, hu', hv', sum_ite_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  | v i =>
    have ha1 : dist269 (.v i) .a1 = 3 := dist269_const_eq _ _ 3 rfl rfl
    have ha2 : dist269 (.v i) .a2 = 2 := dist269_const_eq _ _ 2 rfl rfl
    have hp : ∀ j : Fin 21, dist269 (.v i) (.p j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    have hq : ∀ j : Fin 21, dist269 (.v i) (.q j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    have hx : ∀ j : Fin 21, dist269 (.v i) (.x j) = 4 := fun j => dist269_const_eq _ _ 4 rfl rfl
    have hz : ∀ j : Fin 21, dist269 (.v i) (.z j) = 3 := fun j => dist269_const_eq _ _ 3 rfl rfl
    have hu' : ∀ j : Fin 40, dist269 (.v i) (.u j) = if i.val = j.val then 1 else 3 := fun j =>
      dist269_ite_eq (.v i) (.u j) 1 3 rfl rfl
    have hv' : ∀ j : Fin 40, dist269 (.v i) (.v j) = if i.val = j.val then 0 else 2 := fun j =>
      dist269_ite_eq (.v i) (.v j) 0 2 rfl rfl
    simp only [ha1, ha2, hp, hq, hx, hz, hu', hv', sum_ite_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma G269_center_total_dist :
    (∑ u ∈ C269, ∑ w ∈ C269, dist269 u w) = 82174 := by
  rw [sum_C269]
  simp only [dist269_center_row_sum .a1 rfl, dist269_center_row_sum .a2 rfl,
    dist269_center_row_sum (.p _) rfl, dist269_center_row_sum (.q _) rfl,
    dist269_center_row_sum (.x _) rfl, dist269_center_row_sum (.z _) rfl,
    dist269_center_row_sum (.u _) rfl, dist269_center_row_sum (.v _) rfl,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma G269_distAvg_center :
    distAvgSet G269 G269.center = (82174 : ℝ) / 27390 := by
  classical
  unfold distAvgSet
  have htoFin : G269.center.toFinset = C269 := by
    ext u
    simp only [Set.mem_toFinset, mem_center_G269_iff, C269, Finset.mem_filter, Finset.mem_univ,
      true_and]
  rw [htoFin]
  set pairs := (C269 ×ˢ C269).filter fun p => p.1 ≠ p.2
  have hpairs_card : pairs.card = 27390 := by
    have hdiag : (C269 ×ˢ C269).filter (fun p => p.1 = p.2) = C269.image (fun u => (u, u)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
      · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
    have hdisj : Disjoint pairs ((C269 ×ˢ C269).filter (fun p => p.1 = p.2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : pairs ∪ (C269 ×ˢ C269).filter (fun p => p.1 = p.2) = C269 ×ˢ C269 := by
      ext p
      by_cases h : p.1 = p.2 <;> simp [pairs, h]
    have hsum : pairs.card + ((C269 ×ˢ C269).filter (fun p => p.1 = p.2)).card =
        (C269 ×ˢ C269).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hdiag_card : ((C269 ×ˢ C269).filter (fun p => p.1 = p.2)).card = 166 := by
      rw [hdiag, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_C269]
    rw [Finset.card_product, card_C269] at hsum
    omega
  have hpairs_ne : pairs.Nonempty := Finset.card_pos.mp (by omega)
  rw [if_pos hpairs_ne]
  have hsum_eq : (∑ p ∈ pairs, (G269.dist p.1 p.2 : ℝ)) = (82174 : ℝ) := by
    have h1 : (∑ p ∈ pairs, (G269.dist p.1 p.2 : ℝ)) =
        ∑ p ∈ C269 ×ˢ C269, (dist269 p.1 p.2 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [G269_dist_eq]
      by_cases hne : p.1 ≠ p.2
      · simp [hne]
      · push Not at hne
        have h0 : dist269 p.1 p.2 = 0 := (dist269_eq_zero_iff p.1 p.2).mpr hne
        rw [if_neg (not_not.mpr hne), h0]
        simp
    rw [h1, Finset.sum_product]
    simp_rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℝ) G269_center_total_dist
  rw [hsum_eq, hpairs_card]
  norm_num

/-! ### 7. Verbatim Disproof of Written on the Wall II Conjecture 269 -/

/-- **Verbatim Disproof of WOWII Conjecture 269:**
The 170-vertex connected $C_4$-free graph $G_{269}$ satisfies $\gamma_t(G_{269}) \le 4$ while
$\operatorname{dist}_{\mathrm{avg}}(C(G_{269})) = 82174 / 27390 = 3 + 2/13695 > 3$, whence
$\lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C(G_{269})) \rceil \ge 5 > 4 \ge \gamma_t(G_{269})$. -/
theorem conjecture269 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected →
      (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ⌈1 + distAvgSet G G.center⌉ ≤ (totalDominationNumber G : ℤ) := by
  intro h
  have hspec := h V269 G269 G269_connected G269_c4_free
  rw [G269_distAvg_center] at hspec
  have hdom : (totalDominationNumber G269 : ℤ) ≤ 4 := Int.ofNat_le.mpr G269_totalDom_le_4
  have hceil : (5 : ℤ) ≤ ⌈(1 : ℝ) + (82174 : ℝ) / 27390⌉ := by
    have hgt : (4 : ℝ) < (1 : ℝ) + (82174 : ℝ) / 27390 := by norm_num
    have hlt : (4 : ℤ) < ⌈(1 : ℝ) + (82174 : ℝ) / 27390⌉ := Int.lt_ceil.mpr (by exact_mod_cast hgt)
    omega
  omega

#print axioms G269_connected
#print axioms G269_c4_free
#print axioms G269_totalDom_le_4
#print axioms G269_dist_eq
#print axioms G269_distAvg_center
#print axioms conjecture269

end GraphConjecture269Disproof
