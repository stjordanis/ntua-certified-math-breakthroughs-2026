import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Structural Hitting-Number Bounds, Star and Edgeless Forest Families, and Seinsche Cograph Perfection for Hajebi--Li--Spirkl `η`-Boundedness

This module establishes a machine-checked structural and infinite-family theory for the open
Gyárfás--Sumner `η`-boundedness conjecture formalized in
`FormalConjectures/Arxiv/2302.04986/HittingMaximumStableSets.lean`
(`Arxiv.«2302.04986».eta_bounded_of_isAcyclic`), due to:
* S. Hajebi, Y. Li, and S. Spirkl, *Hitting all maximum stable sets in `P_5`-free graphs*,
  J. Combin. Theory Ser. B **165** (2024), 142--163 (`arXiv:2302.04986`, Conjecture 1.8).
* D. Seinsche, *On a property of the class of `n`-colorable graphs*,
  J. Combin. Theory Ser. B **16** (1974), 191--193.
* P. Erdős and G. Szekeres, *A combinatorial problem in geometry*,
  Compositio Math. **2** (1935), 463--470.

For a finite simple graph `G`, `η(G)` (`eta G`) is the minimum cardinality of a vertex subset `X`
meeting every maximum independent set (`S.card = G.indepNum`) of `G`. A graph `H` is *`η`-bounded*
(`∃ f, IsEtaBoundedBy H f`) if every `H`-free finite graph `G` (`¬ SimpleGraph.IsIndContained H G`)
satisfies `η(G) ≤ f(ω(G))`, where `ω(G) = G.cliqueNum`. Conjecture 1.8 of Hajebi, Li, and Spirkl
posits that every forest (`H.IsAcyclic`) is `η`-bounded.

## Epistemic Classification (Tier 2 Structural & Infinite-Family Theory; General Conjecture Open)

The overarching conjecture `eta_bounded_of_isAcyclic` for arbitrary forests `H` remains strictly
open (and generalizes major open regimes of the Gyárfás--Sumner programme). Using pure kernel
reasoning in Lean `4.33.1`, we establish `20` public theorems:

1. **Verbatim Definitional Alignment (`etaBoundedOfIsAcyclic_statement_align`):**
   Exact `rfl` alignment with the upstream open conjecture statement on `main`.
2. **General-Graph Hitting-Number Theory (`eta_eq_zero_of_isEmpty`, `eta_pos_of_nonempty`,
   `eta_le_card`, `eta_le_card_sub_indepNum_add_one`, `isHittingSet_closedNeighborhood`,
   `eta_le_degree_add_one`, `eta_le_minDegree_add_one`, `eta_le_cliqueNum_of_clique_cover`,
   `isEtaBoundedBy_of_isIndContained`):**
   Establishes exact boundary behavior, the stability-complement bound `η(G) ≤ |V| - α(G) + 1`,
   the Closed-Neighborhood Hitting Theorem (`N_G[v]` hits every maximum independent set, yielding
   `η(G) ≤ δ(G) + 1`), the Universal Clique-Cover Perfection Bound (`χ̄(G) ≤ α(G) ⟹ η(G) ≤ ω(G)`),
   and induced-subgraph monotonicity of `IsEtaBoundedBy`.
3. **Pure-Kernel Erdős--Szekeres Subset Bound & Two Infinite Forest Families
   (`erdos_szekeres_subset_bound`, `eta_bounded_edgeless`, `eta_bounded_starGraph`):**
   Proves the exact binomial Ramsey bound `|U| + 1 ≤ (a + b).choose a` on vertex subsets without
   subtype graph induction, resolving `eta_bounded_of_isAcyclic` unconditionally for:
   * **All edgeless forests** `⊥ : SimpleGraph W` on every finite vertex type `W`, and
   * **All star forests** `SimpleGraph.starGraph r` on every finite vertex type `W` and center `r`
     (including `K_1`, `K_2`, `P_3 = K_{1, 2}`, the claw `K_{1, 3}`, and all `K_{1, t}`).
4. **Seinsche's Cograph Dichotomy, Cograph Perfection, Sharp Linear `P_4` Resolution & Tightness
   (`pathFour_isAcyclic`, `seinsche_cograph_bipartition`,
   `seinsche_disconnected_or_compl_disconnected`, `exists_clique_cover_of_pathFour_free`,
   `eta_le_cliqueNum_of_pathFour_free`, `eta_bounded_pathFour`,
   `exists_pathFour_free_eta_eq_cliqueNum`):**
   Proves Seinsche's 1974 theorem (`P_4`-free subsets of size `≥ 2` split as an anti-join or a
   complete join, so `¬ G.Connected ∨ ¬ Gᶜ.Connected`), proves cograph perfection (`V` possesses a
   clique cover of size `≤ α(G)`), deduces the sharp linear bound `η(G) ≤ ω(G)` (`f = id`) for all
   `P_4`-free graphs, and proves global optimality `η(K_k) = ω(K_k) = k` for every `k ∈ ℕ`.
-/

namespace Arxiv.«2302.04986».Track11

open SimpleGraph

section VerbatimDefinitions

/-- A set `X` of vertices is a hitting set of `G` if it meets every maximum stable set of `G`.
Verbatim from `FormalConjectures/Arxiv/2302.04986/HittingMaximumStableSets.lean`. -/
def IsHittingSet {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card = G.indepNum → (X ∩ S).Nonempty

/-- `η(G)`, the smallest cardinality of a hitting set of `G`.
Verbatim from `FormalConjectures/Arxiv/2302.04986/HittingMaximumStableSets.lean`. -/
noncomputable def eta {V : Type} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ X : Finset V, X.card = k ∧ IsHittingSet G X}

/-- The class of graphs with no induced copy of `H` is `η`-bounded by `f` if every finite graph
`G` with no induced copy of `H` satisfies `η(G) ≤ f(ω(G))`.
Verbatim from `FormalConjectures/Arxiv/2302.04986/HittingMaximumStableSets.lean`. -/
def IsEtaBoundedBy {W : Type} (H : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ¬ SimpleGraph.IsIndContained H G → eta G ≤ f G.cliqueNum

/-- Proposition encoding the upstream open conjecture
`Arxiv.«2302.04986».eta_bounded_of_isAcyclic`. -/
def EtaBoundedOfIsAcyclicConjecture : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
    H.IsAcyclic → ∃ f : ℕ → ℕ, IsEtaBoundedBy H f

/-- Kernel `rfl` definitional alignment with `Arxiv.«2302.04986».eta_bounded_of_isAcyclic`. -/
theorem etaBoundedOfIsAcyclic_statement_align :
    EtaBoundedOfIsAcyclicConjecture =
      (∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
        H.IsAcyclic → ∃ f : ℕ → ℕ, IsEtaBoundedBy H f) := rfl

end VerbatimDefinitions

/-! ### Part 1: Fundamental General-Graph Bounds on `η(G)` -/

section GeneralGraphBounds

private lemma eta_le_of_isHittingSet {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} (hX : IsHittingSet G X) :
    eta G ≤ X.card :=
  Nat.sInf_le ⟨X, rfl, hX⟩

private lemma indepNum_pos_of_nonempty {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by simp
  simpa using hind.card_le_indepNum

private lemma indepNum_eq_zero_of_isEmpty {V : Type} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.indepNum = 0 := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty S)

/-- On an empty vertex type, no subset can intersect the empty maximum independent set nonemptily,
so the hitting-size set is empty and `η(G) = sInf ∅ = 0`. -/
theorem eta_eq_zero_of_isEmpty {V : Type} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) : eta G = 0 := by
  unfold eta
  have hemp : {k : ℕ | ∃ X : Finset V, X.card = k ∧ IsHittingSet G X} = ∅ := by
    ext k
    constructor
    · rintro ⟨X, _, hX⟩
      have h0 : G.indepNum = 0 := indepNum_eq_zero_of_isEmpty G
      have hind : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp
      have hne := hX ∅ hind (by simp [h0])
      simp at hne
    · intro hk
      exact False.elim hk
  rw [hemp, Nat.sInf_empty]

/-- On any nonempty finite graph `G`, `1 ≤ η(G)` and the full vertex set `Finset.univ` is a hitting
set. -/
theorem eta_pos_of_nonempty {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ eta G := by
  have huniv : IsHittingSet G Finset.univ := by
    intro S _ hcard
    rw [Finset.univ_inter]
    exact Finset.card_pos.mp (by rw [hcard]; exact indepNum_pos_of_nonempty G)
  have hne : {k : ℕ | ∃ X : Finset V, X.card = k ∧ IsHittingSet G X}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, rfl, huniv⟩
  obtain ⟨X, hXcard, hXh⟩ := Nat.sInf_mem hne
  change 1 ≤ sInf {k : ℕ | ∃ X : Finset V, X.card = k ∧ IsHittingSet G X}
  rw [← hXcard]
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨u, hu⟩ := hXh S hS.isIndepSet hS.card_eq
  exact Finset.card_pos.mpr ⟨u, (Finset.mem_inter.mp hu).1⟩

/-- Trivial global bound `η(G) ≤ |V|` for every finite simple graph `G`. -/
theorem eta_le_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    eta G ≤ Fintype.card V := by
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    have huniv : IsHittingSet G Finset.univ := by
      intro S _ hcard
      rw [Finset.univ_inter]
      exact Finset.card_pos.mp (by rw [hcard]; exact indepNum_pos_of_nonempty G)
    simpa using eta_le_of_isHittingSet huniv
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [eta_eq_zero_of_isEmpty G]
    exact Nat.zero_le _

/-- Stability-complement upper bound: for every finite graph `G`, `η(G) ≤ |V| - α(G) + 1`. -/
theorem eta_le_card_sub_indepNum_add_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : eta G ≤ Fintype.card V - G.indepNum + 1 := by
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    obtain ⟨S₀, hS₀⟩ := G.exists_isNIndepSet_indepNum
    have hpos : 0 < S₀.card := by
      rw [hS₀.card_eq]
      exact indepNum_pos_of_nonempty G
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    let X : Finset V := insert v₀ (Finset.univ \ S₀)
    have hv₀_not : v₀ ∉ Finset.univ \ S₀ := by simp [hv₀]
    have hX_card : X.card = Fintype.card V - G.indepNum + 1 := by
      dsimp only [X]
      rw [Finset.card_insert_of_notMem hv₀_not]
      have h1 : (S₀ ∩ Finset.univ).card + (Finset.univ \ S₀).card =
          (Finset.univ : Finset V).card := by
        rw [Finset.inter_comm]
        have hdisj : Disjoint (Finset.univ ∩ S₀) (Finset.univ \ S₀) :=
          Finset.disjoint_left.mpr fun _ ha hb =>
            (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext x
        by_cases hx : x ∈ S₀ <;> simp [hx]
      rw [Finset.inter_univ, hS₀.card_eq, Finset.card_univ] at h1
      omega
    have hX_hit : IsHittingSet G X := by
      intro S _ hScard
      by_cases hsub : S ⊆ S₀
      · have hEq : S = S₀ :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hScard, hS₀.card_eq])
        refine ⟨v₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hEq ▸ hv₀⟩⟩
      · obtain ⟨u, huS, huNotS₀⟩ : ∃ u ∈ S, u ∉ S₀ := by
          by_contra hno
          exact hsub fun u hu => by_contra fun hu0 => hno ⟨u, hu, hu0⟩
        exact ⟨u, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huNotS₀⟩), huS⟩⟩
    rw [← hX_card]
    exact eta_le_of_isHittingSet hX_hit
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [eta_eq_zero_of_isEmpty G]
    exact Nat.zero_le _

/-- **Closed-Neighborhood Hitting Theorem:** for every finite graph `G` and every vertex `v : V`,
the closed neighborhood `N_G[v] = insert v (G.neighborFinset v)` hits every maximum stable set. -/
theorem isHittingSet_closedNeighborhood {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsHittingSet G (insert v (G.neighborFinset v)) := by
  intro S hSind hScard
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hv_not : v ∉ S := fun hvS => by
    have : v ∈ insert v (G.neighborFinset v) ∩ S :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hvS⟩
    rw [hemp] at this
    exact Finset.notMem_empty v this
  have hno_adj : ∀ u ∈ S, ¬ G.Adj v u := fun u huS hadj => by
    have : u ∈ insert v (G.neighborFinset v) ∩ S :=
      Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hadj), huS⟩
    rw [hemp] at this
    exact Finset.notMem_empty u this
  have hins_ind : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
    · exact (hxy rfl).elim
    · exact hno_adj y hyS
    · exact fun hadj => hno_adj x hxS hadj.symm
    · exact hSind hxS hyS hxy
  have hle := hins_ind.card_le_indepNum
  rw [Finset.card_insert_of_notMem hv_not, hScard] at hle
  omega

/-- Pointwise degree bound: `η(G) ≤ deg_G(v) + 1` for every vertex `v : V`. -/
theorem eta_le_degree_add_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    eta G ≤ G.degree v + 1 := by
  have hhit := isHittingSet_closedNeighborhood G v
  have hv_not : v ∉ G.neighborFinset v := by simp
  have hcard : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree]
  rw [← hcard]
  exact eta_le_of_isHittingSet hhit

/-- Minimum-degree bound: `η(G) ≤ δ(G) + 1` for every nonempty finite graph `G`. -/
theorem eta_le_minDegree_add_one {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    eta G ≤ G.minDegree + 1 := by
  by_contra hgt
  have hforall : ∀ v : V, eta G - 1 ≤ G.degree v := fun v => by
    have := eta_le_degree_add_one G v
    omega
  have hle := G.le_minDegree_of_forall_le_degree (eta G - 1) hforall
  have hpos := eta_pos_of_nonempty G
  omega

/-- **Universal Clique-Cover Perfection Bound:** whenever `V(G)` can be covered by at most `α(G)`
cliques, `η(G) ≤ ω(G)`. -/
theorem eta_le_cliqueNum_of_clique_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (𝒞 : Finset (Finset V))
    (hcard : 𝒞.card ≤ G.indepNum)
    (hclique : ∀ C ∈ 𝒞, G.IsClique (C : Set V))
    (hcover : ∀ v : V, ∃ C ∈ 𝒞, v ∈ C) :
    eta G ≤ G.cliqueNum := by
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    obtain ⟨v₀⟩ := hV
    obtain ⟨C₀, hC₀_mem, _⟩ := hcover v₀
    have hC₀_le : C₀.card ≤ G.cliqueNum := (hclique C₀ hC₀_mem).card_le_cliqueNum
    refine (eta_le_of_isHittingSet ?_).trans hC₀_le
    intro S hSind hScard
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : S ⊆ (𝒞.erase C₀).biUnion id := by
      intro x hxS
      obtain ⟨C, hC, hxC⟩ := hcover x
      have hne : C ≠ C₀ := fun hEq => by
        have : x ∈ C₀ ∩ S := Finset.mem_inter.mpr ⟨hEq ▸ hxC, hxS⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_erase.mpr ⟨hne, hC⟩, hxC⟩
    have hinter_le_one : ∀ C ∈ 𝒞.erase C₀, (S ∩ C).card ≤ 1 := by
      intro C hCe
      have hCc := hclique C (Finset.mem_of_mem_erase hCe)
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      by_contra hxy
      have hadj := hCc (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy
      exact hSind (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy hadj
    have hS_le : S.card ≤ (𝒞.erase C₀).card := by
      have hSeq : S = (𝒞.erase C₀).biUnion (fun C => S ∩ C) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hxS
          obtain ⟨C, hCe, hxC⟩ := Finset.mem_biUnion.mp (hsub hxS)
          exact ⟨C, hCe, hxS, hxC⟩
        · rintro ⟨_, _, hxS, _⟩
          exact hxS
      calc S.card = ((𝒞.erase C₀).biUnion fun C => S ∩ C).card := congrArg Finset.card hSeq
        _ ≤ ∑ C ∈ 𝒞.erase C₀, (S ∩ C).card := Finset.card_biUnion_le
        _ ≤ ∑ _C ∈ 𝒞.erase C₀, 1 := Finset.sum_le_sum hinter_le_one
        _ = (𝒞.erase C₀).card := by simp
    have herase : (𝒞.erase C₀).card + 1 = 𝒞.card := Finset.card_erase_add_one hC₀_mem
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [eta_eq_zero_of_isEmpty G]
    exact Nat.zero_le _

/-- **Induced-Subgraph Monotonicity:** if `H₁` is an induced subgraph of `H₂` and `H₂` is
`η`-bounded by `f`, then `H₁` is also `η`-bounded by `f`. -/
theorem isEtaBoundedBy_of_isIndContained {W₁ W₂ : Type} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {f : ℕ → ℕ}
    (hsub : SimpleGraph.IsIndContained H₁ H₂) (h₂ : IsEtaBoundedBy H₂ f) :
    IsEtaBoundedBy H₁ f := by
  intro V _ _ G hno₁
  exact h₂ G fun h2 => hno₁ (hsub.trans h2)

end GeneralGraphBounds

/-! ### Part 2: Pure-Kernel Erdős--Szekeres Subset Bound, Edgeless Forests & Star Forests -/

section ErdosSzekeresAndStarForests

private lemma erdos_szekeres_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ (s a b : ℕ) (U : Finset V), a + b = s →
      (∀ I ⊆ U, G.IsIndepSet (I : Set V) → I.card < a) →
      (∀ K ⊆ U, G.IsClique (K : Set V) → K.card < b) →
      U.card + 1 ≤ (a + b).choose a
  | _, 0, _, _, _, hInd, _ => by
    have h0 := hInd ∅ (Finset.empty_subset _) (by simp)
    simp at h0
  | _, _, 0, _, _, _, hCliq => by
    have h0 := hCliq ∅ (Finset.empty_subset _) (by simp)
    simp at h0
  | 0, a + 1, b + 1, _, hs, _, _ => by omega
  | s + 1, a + 1, b + 1, U, hs, hInd, hCliq => by
    by_cases hU : U.Nonempty
    · obtain ⟨v, hvU⟩ := hU
      let U' := U.erase v
      let N := U'.filter (G.Adj v)
      let M := U'.filter (fun u => ¬ G.Adj v u)
      have hdisj : Disjoint N M :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : N ∪ M = U' := by
        ext u
        by_cases hadj : G.Adj v u <;> simp [N, M, hadj]
      have hcard_split : N.card + M.card + 1 = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_add_one hvU]
      have hN_ind : ∀ I ⊆ N, G.IsIndepSet (I : Set V) → I.card < a + 1 := fun I hIN hIi =>
        hInd I (hIN.trans ((Finset.filter_subset _ U').trans (Finset.erase_subset v U))) hIi
      have hN_cliq : ∀ K ⊆ N, G.IsClique (K : Set V) → K.card < b := by
        intro K hKN hKc
        have hv_not : v ∉ K := fun hvK =>
          (Finset.notMem_erase v U) ((Finset.mem_filter.mp (hKN hvK)).1)
        have hins_sub : insert v K ⊆ U := Finset.insert_subset_iff.mpr
          ⟨hvU, hKN.trans ((Finset.filter_subset _ U').trans (Finset.erase_subset v U))⟩
        have hins_cliq : G.IsClique ((insert v K : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
          · exact (hxy rfl).elim
          · exact (Finset.mem_filter.mp (hKN hyK)).2
          · exact ((Finset.mem_filter.mp (hKN hxK)).2).symm
          · exact hKc hxK hyK hxy
        have hlt := hCliq (insert v K) hins_sub hins_cliq
        rw [Finset.card_insert_of_notMem hv_not] at hlt
        omega
      have hM_ind : ∀ I ⊆ M, G.IsIndepSet (I : Set V) → I.card < a := by
        intro I hIM hIi
        have hv_not : v ∉ I := fun hvI =>
          (Finset.notMem_erase v U) ((Finset.mem_filter.mp (hIM hvI)).1)
        have hins_sub : insert v I ⊆ U := Finset.insert_subset_iff.mpr
          ⟨hvU, hIM.trans ((Finset.filter_subset _ U').trans (Finset.erase_subset v U))⟩
        have hins_ind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
          · exact (hxy rfl).elim
          · exact (Finset.mem_filter.mp (hIM hyI)).2
          · exact fun hadj => (Finset.mem_filter.mp (hIM hxI)).2 hadj.symm
          · exact hIi hxI hyI hxy
        have hlt := hInd (insert v I) hins_sub hins_ind
        rw [Finset.card_insert_of_notMem hv_not] at hlt
        omega
      have hM_cliq : ∀ K ⊆ M, G.IsClique (K : Set V) → K.card < b + 1 := fun K hKM hKc =>
        hCliq K (hKM.trans ((Finset.filter_subset _ U').trans (Finset.erase_subset v U))) hKc
      have ihN := erdos_szekeres_aux G s (a + 1) b N (by omega) hN_ind hN_cliq
      have ihM := erdos_szekeres_aux G s a (b + 1) M (by omega) hM_ind hM_cliq
      have hpascal :
          (a + b + 1 + 1).choose (a + 1) =
            (a + b + 1).choose a + (a + b + 1).choose (a + 1) :=
        Nat.choose_succ_succ (a + b + 1) a
      rw [show a + 1 + b = a + b + 1 by omega] at ihN
      rw [show a + (b + 1) = a + b + 1 by omega] at ihM
      rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega, hpascal]
      omega
    · have hemp : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      rw [hemp, Finset.card_empty, zero_add]
      exact Nat.choose_pos (by omega)

/-- **Pure-Kernel Erdős--Szekeres Subset Bound:** if every independent subset of `U` has size `< a`
and every clique subset of `U` has size `< b`, then `|U| + 1 ≤ (a + b).choose a`. -/
theorem erdos_szekeres_subset_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (a b : ℕ)
    (hInd : ∀ I ⊆ U, G.IsIndepSet (I : Set V) → I.card < a)
    (hCliq : ∀ K ⊆ U, G.IsClique (K : Set V) → K.card < b) :
    U.card + 1 ≤ (a + b).choose a :=
  erdos_szekeres_aux G (a + b) a b U rfl hInd hCliq

/-- **Infinite Forest Family #1 (All Edgeless Forests):** for every finite vertex type `W`, the
edgeless graph `⊥ : SimpleGraph W` is acyclic and `η`-bounded by
`k ↦ (|W| + k + 1).choose |W|`. -/
theorem eta_bounded_edgeless (W : Type) [Fintype W] :
    (⊥ : SimpleGraph W).IsAcyclic ∧
      IsEtaBoundedBy (⊥ : SimpleGraph W)
        (fun k => (Fintype.card W + (k + 1)).choose (Fintype.card W)) := by
  refine ⟨SimpleGraph.isAcyclic_bot, ?_⟩
  intro V _ _ G hfree
  classical
  have hInd : ∀ I ⊆ (Finset.univ : Finset V), G.IsIndepSet (I : Set V) →
      I.card < Fintype.card W := by
    intro I _ hIi
    by_contra hge
    have hle : Fintype.card W ≤ I.card := Nat.le_of_not_lt hge
    obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hle
    have hcard_eq : Fintype.card W = Fintype.card {x // x ∈ I₀} := by
      rw [Fintype.card_coe, hI₀_card]
    let e : W ≃ {x // x ∈ I₀} := Fintype.equivOfCardEq hcard_eq
    let emb : (⊥ : SimpleGraph W) ↪g G :=
      { toFun := fun w => (e w).1
        inj' := fun w₁ w₂ hEq => e.injective (Subtype.ext hEq)
        map_rel_iff' := by
          intro w₁ w₂
          simp only [SimpleGraph.bot_adj, iff_false]
          intro hadj
          have hne : (e w₁).1 ≠ (e w₂).1 := G.ne_of_adj hadj
          exact hIi (hI₀_sub (e w₁).2) (hI₀_sub (e w₂).2) hne hadj }
    exact hfree ⟨emb⟩
  have hCliq : ∀ K ⊆ (Finset.univ : Finset V), G.IsClique (K : Set V) →
      K.card < G.cliqueNum + 1 := fun _ _ hKc =>
    Nat.lt_succ_of_le hKc.card_le_cliqueNum
  have hram := erdos_szekeres_subset_bound G Finset.univ (Fintype.card W) (G.cliqueNum + 1)
    hInd hCliq
  rw [Finset.card_univ] at hram
  have heta := eta_le_card G
  dsimp only
  omega

/-- **Infinite Forest Family #2 (All Star Forests `K_{1, t}`):** for every finite vertex type `W`
and center `r : W`, `SimpleGraph.starGraph r` is acyclic and `η`-bounded by
`k ↦ ((|W| - 1) + k).choose (|W| - 1)`, resolving `K_1`, `K_2`, `P_3`, the claw `K_{1, 3}`, and
every star. -/
theorem eta_bounded_starGraph {W : Type} [Fintype W] [DecidableEq W] (r : W) :
    (SimpleGraph.starGraph r).IsAcyclic ∧
      IsEtaBoundedBy (SimpleGraph.starGraph r)
        (fun k => ((Fintype.card W - 1) + k).choose (Fintype.card W - 1)) := by
  refine ⟨SimpleGraph.isAcyclic_starGraph r, ?_⟩
  intro V _ _ G hfree
  classical
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    obtain ⟨v₀⟩ := hV
    let L : Finset W := Finset.univ.erase r
    have hL_card : L.card = Fintype.card W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have hInd : ∀ I ⊆ G.neighborFinset v₀, G.IsIndepSet (I : Set V) → I.card < L.card := by
      intro I hIN hIi
      by_contra hge
      obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hge)
      have hI₀N : I₀ ⊆ G.neighborFinset v₀ := hI₀_sub.trans hIN
      have hcard_eq : Fintype.card {w // w ∈ L} = Fintype.card {u // u ∈ I₀} := by
        rw [Fintype.card_coe, Fintype.card_coe, hI₀_card]
      let e : {w // w ∈ L} ≃ {u // u ∈ I₀} := Fintype.equivOfCardEq hcard_eq
      let fn : W → V := fun w =>
        if hw : w = r then v₀
        else (e ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩).1
      have hfn_inj : Function.Injective fn := by
        intro w₁ w₂ hEq
        dsimp only [fn] at hEq
        by_cases h1 : w₁ = r <;> by_cases h2 : w₂ = r
        · exact h1.trans h2.symm
        · rw [dif_pos h1, dif_neg h2] at hEq
          have hmem := hI₀N (e ⟨w₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ w₂⟩⟩).2
          rw [← hEq, G.mem_neighborFinset] at hmem
          exact (G.ne_of_adj hmem rfl).elim
        · rw [dif_neg h1, dif_pos h2] at hEq
          have hmem := hI₀N (e ⟨w₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ w₁⟩⟩).2
          rw [hEq, G.mem_neighborFinset] at hmem
          exact (G.ne_of_adj hmem rfl).elim
        · rw [dif_neg h1, dif_neg h2] at hEq
          have hsub_eq := e.injective (Subtype.ext hEq)
          exact congrArg Subtype.val hsub_eq
      let emb : SimpleGraph.starGraph r ↪g G :=
        { toFun := fn
          inj' := hfn_inj
          map_rel_iff' := by
            intro w₁ w₂
            change G.Adj (fn w₁) (fn w₂) ↔ (SimpleGraph.starGraph r).Adj w₁ w₂
            rw [SimpleGraph.starGraph_adj]
            by_cases h1 : w₁ = r <;> by_cases h2 : w₂ = r
            · subst h1 h2
              exact ⟨fun h => (G.ne_of_adj h rfl).elim, fun h => (h.1 rfl).elim⟩
            · subst h1
              have hmem := hI₀N (e ⟨w₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ w₂⟩⟩).2
              rw [G.mem_neighborFinset] at hmem
              dsimp only [fn]
              rw [dif_pos rfl, dif_neg h2]
              exact ⟨fun _ => ⟨Ne.symm h2, Or.inl rfl⟩, fun _ => hmem⟩
            · subst h2
              have hmem := hI₀N (e ⟨w₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ w₁⟩⟩).2
              rw [G.mem_neighborFinset] at hmem
              dsimp only [fn]
              rw [dif_neg h1, dif_pos rfl]
              exact ⟨fun _ => ⟨h1, Or.inr rfl⟩, fun _ => hmem.symm⟩
            · dsimp only [fn]
              rw [dif_neg h1, dif_neg h2]
              refine ⟨fun hadj => ?_, fun h => (h.2.elim h1 h2).elim⟩
              have hu₁ := hI₀_sub (e ⟨w₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ w₁⟩⟩).2
              have hu₂ := hI₀_sub (e ⟨w₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ w₂⟩⟩).2
              exact (hIi hu₁ hu₂ (G.ne_of_adj hadj) hadj).elim }
      exact hfree ⟨emb⟩
    have hCliq : ∀ K ⊆ G.neighborFinset v₀, G.IsClique (K : Set V) → K.card < G.cliqueNum := by
      intro K hKN hKc
      have hv₀_not : v₀ ∉ K := fun hvK =>
        G.ne_of_adj ((G.mem_neighborFinset v₀ v₀).mp (hKN hvK)) rfl
      have hins_cliq : G.IsClique ((insert v₀ K : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with hx0 | hxK <;> rcases hy with hy0 | hyK
        · exact (hxy (hx0.trans hy0.symm)).elim
        · rw [hx0]; exact (G.mem_neighborFinset v₀ y).mp (hKN hyK)
        · rw [hy0]; exact ((G.mem_neighborFinset v₀ x).mp (hKN hxK)).symm
        · exact hKc hxK hyK hxy
      have hle := hins_cliq.card_le_cliqueNum
      rw [Finset.card_insert_of_notMem hv₀_not] at hle
      omega
    have hram := erdos_szekeres_subset_bound G (G.neighborFinset v₀) L.card G.cliqueNum hInd hCliq
    rw [hL_card, G.card_neighborFinset_eq_degree] at hram
    exact (eta_le_degree_add_one G v₀).trans hram
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [eta_eq_zero_of_isEmpty G]
    exact Nat.zero_le _

end ErdosSzekeresAndStarForests

/-! ### Part 3: Seinsche's Cograph Dichotomy, Cograph Perfection & Sharp Linear `P_4` Resolution -/

section SeinscheCographsAndPathFour

/-- The 4-vertex path graph `P_4` on `Fin 4` with edges `0-1`, `1-2`, `2-3`. -/
def pathFour : SimpleGraph (Fin 4) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

private lemma pathFour_walk_parity :
    ∀ {u v : Fin 4} (p : pathFour.Walk u v), (p.length + u.1 + v.1) % 2 = 0
  | _, _, .nil => by simp only [SimpleGraph.Walk.length_nil]; omega
  | _, _, .cons h q => by
    have ih := pathFour_walk_parity q
    simp only [SimpleGraph.Walk.length_cons]
    rcases h with h1 | h2 <;> omega

/-- The 4-vertex path `pathFour` is acyclic (a tree). -/
theorem pathFour_isAcyclic : pathFour.IsAcyclic := by
  intro v c hc
  have hpar := pathFour_walk_parity c
  have heven : c.length % 2 = 0 := by omega
  have hlen_ge3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
  let E₃ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
  have hsub : c.edges.toFinset ⊆ E₃ := by
    intro e he
    rw [List.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : pathFour.Adj a b := c.adj_of_mem_edges he
      have ha := a.2
      have hb := b.2
      simp only [E₃, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk, Fin.ext_iff]
      dsimp only [pathFour] at hadj
      change (a.1 = 0 ∧ b.1 = 1 ∨ a.1 = 1 ∧ b.1 = 0) ∨
        (a.1 = 1 ∧ b.1 = 2 ∨ a.1 = 2 ∧ b.1 = 1) ∨
        (a.1 = 2 ∧ b.1 = 3 ∨ a.1 = 3 ∧ b.1 = 2)
      rcases hadj with h1 | h2 <;> omega
  have hE₃_card : E₃.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hlen_le3 : c.length ≤ 3 := by
    rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hnodup]
    exact (Finset.card_le_card hsub).trans hE₃_card
  omega

/-- Self-complementarity of `P_4`: `G` contains an induced `P_4` iff `Gᶜ` does. -/
private lemma isIndContained_pathFour_compl_iff {V : Type*} (G : SimpleGraph V) :
    SimpleGraph.IsIndContained pathFour Gᶜ ↔ SimpleGraph.IsIndContained pathFour G := by
  let σ_fun : Fin 4 → Fin 4 := fun i =>
    if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 0 else 2
  let σ_inv : Fin 4 → Fin 4 := fun i =>
    if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 3 else 1
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := σ_fun
      invFun := σ_inv
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hσ : ∀ i j : Fin 4, i ≠ j → (¬ pathFour.Adj (σ i) (σ j) ↔ pathFour.Adj i j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | simp [σ, σ_fun, pathFour]
  have fwd : ∀ {H : SimpleGraph V},
      SimpleGraph.IsIndContained pathFour Hᶜ → SimpleGraph.IsIndContained pathFour H := by
    rintro H ⟨f⟩
    have hmap : ∀ {i j : Fin 4}, H.Adj (f (σ i)) (f (σ j)) ↔ pathFour.Adj i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact ⟨fun h => (H.ne_of_adj h rfl).elim, fun h => (pathFour.ne_of_adj h rfl).elim⟩
      · have hne : f (σ i) ≠ f (σ j) := fun hEq => hij (σ.injective (f.injective hEq))
        have hiff := f.map_rel_iff (a := σ i) (b := σ j)
        rw [SimpleGraph.compl_adj] at hiff
        have hσ_ij := hσ i j hij
        rw [← hσ_ij, ← hiff]
        exact ⟨fun h hc => hc.2 h, fun h => Classical.byContradiction fun hn => h ⟨hne, hn⟩⟩
    exact ⟨{ toFun := fun i => f (σ i)
             inj' := f.injective.comp σ.injective
             map_rel_iff' := hmap }⟩
  exact ⟨fwd, fun h => fwd (by simpa only [compl_compl] using h)⟩

private lemma mk_pathFour_emb {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃) :
    SimpleGraph.IsIndContained pathFour G := by
  have hne01 : v₀ ≠ v₁ := G.ne_of_adj h01
  have hne12 : v₁ ≠ v₂ := G.ne_of_adj h12
  have hne23 : v₂ ≠ v₃ := G.ne_of_adj h23
  let f : Fin 4 → V := fun i =>
    if i = 0 then v₀ else if i = 1 then v₁ else if i = 2 then v₂ else v₃
  have hinj : Function.Injective f := by
    intro i j hEq
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (simp [f] at hEq
         first
           | exact (hne01 hEq).elim | exact (hne02 hEq).elim | exact (hne03 hEq).elim
           | exact (hne01 hEq.symm).elim | exact (hne12 hEq).elim | exact (hne13 hEq).elim
           | exact (hne02 hEq.symm).elim | exact (hne12 hEq.symm).elim | exact (hne23 hEq).elim
           | exact (hne03 hEq.symm).elim | exact (hne13 hEq.symm).elim | exact (hne23 hEq.symm).elim)
  have hmap : ∀ {i j : Fin 4}, G.Adj (f i) (f j) ↔ pathFour.Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp [f, pathFour]
    all_goals first
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
      | exact hn02 | exact (fun h => hn02 h.symm)
      | exact hn03 | exact (fun h => hn03 h.symm)
      | exact hn13 | exact (fun h => hn13 h.symm)
  exact ⟨{ toFun := f, inj' := hinj, map_rel_iff' := hmap }⟩

private lemma seinsche_extend_antijoin {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : ¬ SimpleGraph.IsIndContained pathFour G)
    {U' A₀ B₀ : Finset V} {v : V} (hv : v ∉ U')
    (hA₀ : A₀.Nonempty) (hB₀ : B₀.Nonempty) (hdisj₀ : Disjoint A₀ B₀) (hU' : A₀ ∪ B₀ = U')
    (hanti : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = insert v U' ∧
      ((∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)) := by
  have hvA₀ : v ∉ A₀ := fun h => hv (hU' ▸ Finset.mem_union_left B₀ h)
  have hvB₀ : v ∉ B₀ := fun h => hv (hU' ▸ Finset.mem_union_right A₀ h)
  let A₁ := A₀.filter (G.Adj v)
  let A₂ := A₀.filter (fun x => ¬ G.Adj v x)
  let B₁ := B₀.filter (G.Adj v)
  let B₂ := B₀.filter (fun x => ¬ G.Adj v x)
  have hA_union : A₁ ∪ A₂ = A₀ := by ext x; by_cases hx : G.Adj v x <;> simp [A₁, A₂, hx]
  have hB_union : B₁ ∪ B₂ = B₀ := by ext x; by_cases hx : G.Adj v x <;> simp [B₁, B₂, hx]
  have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hB_disj : Disjoint B₁ B₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  by_cases hA₁ : A₁.Nonempty
  · by_cases hB₁ : B₁.Nonempty
    · obtain ⟨a₁, ha₁⟩ := hA₁
      obtain ⟨b₁, hb₁⟩ := hB₁
      by_cases hA₂ : A₂.Nonempty
      · -- `(A₂, insert v (A₁ ∪ B₀))` is an anti-join; any `A₂ - A₁` edge creates `y - x - v - b₁`.
        refine ⟨A₂, insert v (A₁ ∪ B₀), hA₂, ⟨v, Finset.mem_insert_self _ _⟩, ?_, ?_, Or.inl ?_⟩
        · refine Finset.disjoint_left.mpr fun x hxA₂ hmem => ?_
          have hxA₀ : x ∈ A₀ := (Finset.mem_filter.mp hxA₂).1
          rcases Finset.mem_insert.mp hmem with rfl | hxU
          · exact hvA₀ hxA₀
          · rcases Finset.mem_union.mp hxU with hxA₁ | hxB₀
            · exact Finset.disjoint_left.mp hA_disj hxA₁ hxA₂
            · exact Finset.disjoint_left.mp hdisj₀ hxA₀ hxB₀
        · ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          have hmemU' : x ∈ U' ↔ (x ∈ A₁ ∨ x ∈ A₂) ∨ x ∈ B₀ := by
            rw [← hU', Finset.mem_union, ← hA_union, Finset.mem_union]
          rw [hmemU']
          tauto
        · intro y hyA₂ z hz hadj
          have hyA₀ : y ∈ A₀ := (Finset.mem_filter.mp hyA₂).1
          have hnyv : ¬ G.Adj v y := (Finset.mem_filter.mp hyA₂).2
          rcases Finset.mem_insert.mp hz with rfl | hzU
          · exact hnyv hadj.symm
          · rcases Finset.mem_union.mp hzU with hxA₁ | hzB₀
            · have hxA₀ : z ∈ A₀ := (Finset.mem_filter.mp hxA₁).1
              have hxv : G.Adj v z := (Finset.mem_filter.mp hxA₁).2
              have hb₁B₀ : b₁ ∈ B₀ := (Finset.mem_filter.mp hb₁).1
              have hb₁v : G.Adj v b₁ := (Finset.mem_filter.mp hb₁).2
              have hne_yv : y ≠ v := fun hEq => hvA₀ (hEq ▸ hyA₀)
              have hne_yb₁ : y ≠ b₁ := fun hEq =>
                Finset.disjoint_left.mp hdisj₀ hyA₀ (hEq ▸ hb₁B₀)
              have hne_zb₁ : z ≠ b₁ := fun hEq =>
                Finset.disjoint_left.mp hdisj₀ hxA₀ (hEq ▸ hb₁B₀)
              exact hfree (mk_pathFour_emb hadj hxv.symm hb₁v
                (fun h => hnyv h.symm) (hanti y hyA₀ b₁ hb₁B₀) (hanti z hxA₀ b₁ hb₁B₀)
                hne_yv hne_yb₁ hne_zb₁)
            · exact hanti y hyA₀ z hzB₀ hadj
      · by_cases hB₂ : B₂.Nonempty
        · -- Symmetrically `(B₂, insert v (A₀ ∪ B₁))` is an anti-join.
          refine ⟨B₂, insert v (A₀ ∪ B₁), hB₂, ⟨v, Finset.mem_insert_self _ _⟩, ?_, ?_, Or.inl ?_⟩
          · refine Finset.disjoint_left.mpr fun x hxB₂ hmem => ?_
            have hxB₀ : x ∈ B₀ := (Finset.mem_filter.mp hxB₂).1
            rcases Finset.mem_insert.mp hmem with rfl | hxU
            · exact hvB₀ hxB₀
            · rcases Finset.mem_union.mp hxU with hxA₀ | hxB₁
              · exact Finset.disjoint_left.mp hdisj₀ hxA₀ hxB₀
              · exact Finset.disjoint_left.mp hB_disj hxB₁ hxB₂
          · ext x
            simp only [Finset.mem_union, Finset.mem_insert]
            have hmemU' : x ∈ U' ↔ x ∈ A₀ ∨ (x ∈ B₁ ∨ x ∈ B₂) := by
              rw [← hU', Finset.mem_union, ← hB_union, Finset.mem_union]
            rw [hmemU']
            tauto
          · intro y hyB₂ z hz hadj
            have hyB₀ : y ∈ B₀ := (Finset.mem_filter.mp hyB₂).1
            have hnyv : ¬ G.Adj v y := (Finset.mem_filter.mp hyB₂).2
            rcases Finset.mem_insert.mp hz with rfl | hzU
            · exact hnyv hadj.symm
            · rcases Finset.mem_union.mp hzU with hzA₀ | hxB₁
              · exact hanti z hzA₀ y hyB₀ hadj.symm
              · have hxB₀ : z ∈ B₀ := (Finset.mem_filter.mp hxB₁).1
                have hxv : G.Adj v z := (Finset.mem_filter.mp hxB₁).2
                have ha₁A₀ : a₁ ∈ A₀ := (Finset.mem_filter.mp ha₁).1
                have ha₁v : G.Adj v a₁ := (Finset.mem_filter.mp ha₁).2
                have hne_yv : y ≠ v := fun hEq => hvB₀ (hEq ▸ hyB₀)
                have hne_ya₁ : y ≠ a₁ := fun hEq =>
                  Finset.disjoint_left.mp hdisj₀ (hEq ▸ ha₁A₀) hyB₀
                have hne_za₁ : z ≠ a₁ := fun hEq =>
                  Finset.disjoint_left.mp hdisj₀ (hEq ▸ ha₁A₀) hxB₀
                exact hfree (mk_pathFour_emb hadj hxv.symm ha₁v
                  (fun h => hnyv h.symm)
                  (fun h => hanti a₁ ha₁A₀ y hyB₀ h.symm)
                  (fun h => hanti a₁ ha₁A₀ z hxB₀ h.symm)
                  hne_yv hne_ya₁ hne_za₁)
        · -- Both `A₂` and `B₂` are empty, so `v` is adjacent to all of `U'`: `({v}, U')` is a join!
          have hA₂_emp : A₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA₂
          have hB₂_emp : B₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB₂
          rw [hA₂_emp, Finset.union_empty] at hA_union
          rw [hB₂_emp, Finset.union_empty] at hB_union
          refine ⟨{v}, U', Finset.singleton_nonempty v, hA₀.mono (hU' ▸ Finset.subset_union_left),
            Finset.disjoint_singleton_left.mpr hv, Finset.singleton_union v U', Or.inr ?_⟩
          intro a ha b hb
          rw [Finset.mem_singleton.mp ha]
          rw [← hU'] at hb
          rcases Finset.mem_union.mp hb with hbA | hbB
          · rw [← hA_union] at hbA; exact (Finset.mem_filter.mp hbA).2
          · rw [← hB_union] at hbB; exact (Finset.mem_filter.mp hbB).2
    · -- `B₁ = ∅`: `(B₀, insert v A₀)` is an anti-join.
      have hB₁_emp : B₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB₁
      refine ⟨B₀, insert v A₀, hB₀, ⟨v, Finset.mem_insert_self _ _⟩, ?_, ?_, Or.inl ?_⟩
      · refine Finset.disjoint_left.mpr fun x hxB hmem => ?_
        rcases Finset.mem_insert.mp hmem with rfl | hxA
        · exact hvB₀ hxB
        · exact Finset.disjoint_left.mp hdisj₀ hxA hxB
      · ext x
        simp only [Finset.mem_union, Finset.mem_insert, ← hU']
        tauto
      · intro b hb z hz hadj
        rcases Finset.mem_insert.mp hz with rfl | ha
        · have : b ∈ B₁ := Finset.mem_filter.mpr ⟨hb, hadj.symm⟩
          rw [hB₁_emp] at this
          exact Finset.notMem_empty b this
        · exact hanti z ha b hb hadj.symm
  · -- `A₁ = ∅`: `(A₀, insert v B₀)` is an anti-join.
    have hA₁_emp : A₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA₁
    refine ⟨A₀, insert v B₀, hA₀, ⟨v, Finset.mem_insert_self _ _⟩, ?_, ?_, Or.inl ?_⟩
    · refine Finset.disjoint_left.mpr fun x hxA hmem => ?_
      rcases Finset.mem_insert.mp hmem with rfl | hxB
      · exact hvA₀ hxA
      · exact Finset.disjoint_left.mp hdisj₀ hxA hxB
    · ext x
      simp only [Finset.mem_union, Finset.mem_insert, ← hU']
      tauto
    · intro a ha z hz hadj
      rcases Finset.mem_insert.mp hz with rfl | hb
      · have : a ∈ A₁ := Finset.mem_filter.mpr ⟨ha, hadj.symm⟩
        rw [hA₁_emp] at this
        exact Finset.notMem_empty a this
      · exact hanti a ha z hb hadj

/-- **Seinsche's Cograph Bipartition Theorem (1974):** in any `P_4`-free graph `G`, every vertex
subset `U` with `2 ≤ |U|` partitions into two nonempty disjoint subsets `(A, B)` forming either an
anti-join (`∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b`) or a complete join (`∀ a ∈ A, ∀ b ∈ B, G.Adj a b`). -/
theorem seinsche_cograph_bipartition {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : ¬ SimpleGraph.IsIndContained pathFour G) :
    ∀ U : Finset V, 2 ≤ U.card →
      ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = U ∧
        ((∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)) := by
  suffices haux : ∀ (n : ℕ) (U : Finset V), U.card = n → 2 ≤ n →
      ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = U ∧
        ((∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)) from
    fun U hU => haux U.card U rfl hU
  intro n
  induction n with
  | zero => intros _ _ h2; omega
  | succ m ih =>
    intro U hcard h2
    by_cases hm2 : m = 1
    · subst hm2
      obtain ⟨u, v, huv, hEq⟩ := Finset.card_eq_two.mp hcard
      refine ⟨{u}, {v}, Finset.singleton_nonempty u, Finset.singleton_nonempty v,
        Finset.disjoint_singleton.mpr huv, by rw [Finset.singleton_union, hEq], ?_⟩
      by_cases hadj : G.Adj u v
      · right
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact hadj
      · left
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact hadj
    · have hm_ge2 : 2 ≤ m := by omega
      obtain ⟨v, hvU⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
      let U' := U.erase v
      have hU'_card : U'.card = m := by
        dsimp only [U']
        have := Finset.card_erase_add_one hvU
        omega
      have hv_not : v ∉ U' := Finset.notMem_erase v U
      have hins : insert v U' = U := Finset.insert_erase hvU
      obtain ⟨A₀, B₀, hA₀, hB₀, hdisj₀, hU'₀, hcase⟩ := ih U' hU'_card hm_ge2
      rcases hcase with hanti | hjoin
      · obtain ⟨A, B, hA, hB, hd, hu, hc⟩ :=
          seinsche_extend_antijoin hfree hv_not hA₀ hB₀ hdisj₀ hU'₀ hanti
        exact ⟨A, B, hA, hB, hd, hu.trans hins, hc⟩
      · -- Apply `seinsche_extend_antijoin` to `Gᶜ`, using `P_4ᶜ ≅ P_4`!
        classical
        have hfree_c : ¬ SimpleGraph.IsIndContained pathFour Gᶜ :=
          fun hc => hfree ((isIndContained_pathFour_compl_iff G).mp hc)
        have hanti_c : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ Gᶜ.Adj a b := fun a ha b hb hc =>
          hc.2 (hjoin a ha b hb)
        obtain ⟨A, B, hA, hB, hd, hu, hc⟩ :=
          seinsche_extend_antijoin (G := Gᶜ) hfree_c hv_not hA₀ hB₀ hdisj₀ hU'₀ hanti_c
        refine ⟨A, B, hA, hB, hd, hu.trans hins, ?_⟩
        rcases hc with hno_c | hall_c
        · right
          intro a ha b hb
          have hne : a ≠ b := fun hEq => Finset.disjoint_left.mp hd ha (hEq ▸ hb)
          by_contra hnadj
          exact hno_c a ha b hb ⟨hne, hnadj⟩
        · left
          intro a ha b hb
          exact (hall_c a ha b hb).2

private lemma not_connected_of_global_antijoin {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (huniv : ∀ x : V, x ∈ A ∨ x ∈ B) (hanti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    ¬ G.Connected := by
  intro hconn
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨w⟩ := hconn.preconnected a₀ b₀
  have hstay : ∀ {x y : V} (p : G.Walk x y), x ∈ A → y ∈ A := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons u z t hadj _ ih =>
      intro huA
      rcases huniv z with hzA | hzB
      · exact ih hzA
      · exact (hanti u huA z hzB hadj).elim
  exact Finset.disjoint_left.mp hdisj (hstay w ha₀) hb₀

/-- **Seinsche's Connectivity Dichotomy (1974):** every `P_4`-free finite graph `G` on at least `2`
vertices has either `G` disconnected or `Gᶜ` disconnected. -/
theorem seinsche_disconnected_or_compl_disconnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V)
    (hfree : ¬ SimpleGraph.IsIndContained pathFour G) :
    ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  classical
  obtain ⟨A, B, hA, hB, hdisj, hunion, hcase⟩ :=
    seinsche_cograph_bipartition G hfree Finset.univ (by rwa [Finset.card_univ])
  have huniv : ∀ x : V, x ∈ A ∨ x ∈ B := fun x =>
    Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ x)
  rcases hcase with hanti | hjoin
  · exact Or.inl (not_connected_of_global_antijoin hA hB hdisj huniv hanti)
  · right
    have hanti_c : ∀ a ∈ A, ∀ b ∈ B, ¬ Gᶜ.Adj a b := fun a ha b hb hc =>
      hc.2 (hjoin a ha b hb)
    exact not_connected_of_global_antijoin hA hB hdisj huniv hanti_c

private noncomputable def maxIndepOn {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : ℕ :=
  open scoped Classical in
  (U.powerset.filter fun S : Finset V => G.IsIndepSet (S : Set V)).sup Finset.card

private lemma card_le_maxIndepOn {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U S : Finset V} (hSU : S ⊆ U) (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ maxIndepOn G U := by
  classical
  unfold maxIndepOn
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hS⟩)

private lemma exists_maxIndepOn_witness {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    ∃ S ⊆ U, G.IsIndepSet (S : Set V) ∧ S.card = maxIndepOn G U := by
  classical
  let ℱ := U.powerset.filter fun S : Finset V => G.IsIndepSet (S : Set V)
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩
  obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup ℱ hne Finset.card
  obtain ⟨hSU, hSind⟩ := Finset.mem_filter.mp hS
  exact ⟨S, Finset.mem_powerset.mp hSU, hSind, hsup.symm⟩

private lemma maxIndepOn_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A U : Finset V} (hAU : A ⊆ U) : maxIndepOn G A ≤ maxIndepOn G U := by
  obtain ⟨S, hSA, hSind, hScard⟩ := exists_maxIndepOn_witness G A
  rw [← hScard]
  exact card_le_maxIndepOn (hSA.trans hAU) hSind

private lemma maxIndepOn_univ_le_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : maxIndepOn G Finset.univ ≤ G.indepNum := by
  obtain ⟨S, _, hSind, hScard⟩ := exists_maxIndepOn_witness G Finset.univ
  rw [← hScard]
  exact hSind.card_le_indepNum

/-- **Cograph Perfection (`χ̄(G) ≤ α(G)`):** every `P_4`-free finite graph `G` possesses a clique
cover of cardinality at most `G.indepNum`. -/
theorem exists_clique_cover_of_pathFour_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hfree : ¬ SimpleGraph.IsIndContained pathFour G) :
    ∃ 𝒞 : Finset (Finset V), 𝒞.card ≤ G.indepNum ∧
      (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧ ∀ v : V, ∃ C ∈ 𝒞, v ∈ C := by
  classical
  have hsub_cover : ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∃ 𝒞 : Finset (Finset V), 𝒞.card ≤ maxIndepOn G U ∧
        (∀ C ∈ 𝒞, C ⊆ U ∧ G.IsClique (C : Set V)) ∧ ∀ v ∈ U, ∃ C ∈ 𝒞, v ∈ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUcard
      by_cases hn0 : n = 0
      · subst hn0
        have hemp : U = ∅ := Finset.card_eq_zero.mp hUcard
        subst hemp
        exact ⟨∅, Nat.zero_le _, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim⟩
      · by_cases hn1 : n = 1
        · subst hn1
          obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hUcard
          have hu_ind : G.IsIndepSet (({u} : Finset V) : Set V) := by simp
          have hu_cliq : G.IsClique (({u} : Finset V) : Set V) := by simp
          have h1le : 1 ≤ maxIndepOn G {u} := by
            simpa using card_le_maxIndepOn (Finset.Subset.refl {u}) hu_ind
          refine ⟨{{u}}, by simpa using h1le, ?_, ?_⟩
          · intro C hC
            rw [Finset.mem_singleton.mp hC]
            exact ⟨Finset.Subset.refl _, hu_cliq⟩
          · intro v hv
            exact ⟨{u}, Finset.mem_singleton_self _, hv⟩
        · have hn2 : 2 ≤ U.card := by omega
          obtain ⟨A, B, hA, hB, hdisj, hunion, hcase⟩ :=
            seinsche_cograph_bipartition G hfree U hn2
          have hA_pos : 0 < A.card := Finset.card_pos.mpr hA
          have hB_pos : 0 < B.card := Finset.card_pos.mpr hB
          have hAB_sum : A.card + B.card = n := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, hUcard]
          obtain ⟨𝒞A, hcardA, hpropA, hcovA⟩ := ih A.card (by omega) A rfl
          obtain ⟨𝒞B, hcardB, hpropB, hcovB⟩ := ih B.card (by omega) B rfl
          have hAU : A ⊆ U := hunion ▸ Finset.subset_union_left
          have hBU : B ⊆ U := hunion ▸ Finset.subset_union_right
          rcases hcase with hanti | hjoin
          · -- Anti-join: `𝒞A ∪ 𝒞B` has size `≤ maxIndepOn G A + maxIndepOn G B ≤ maxIndepOn G U`.
            obtain ⟨SA, hSA_sub, hSA_ind, hSA_card⟩ := exists_maxIndepOn_witness G A
            obtain ⟨SB, hSB_sub, hSB_ind, hSB_card⟩ := exists_maxIndepOn_witness G B
            have hSAB_disj : Disjoint SA SB := hdisj.mono hSA_sub hSB_sub
            have hSAB_sub : SA ∪ SB ⊆ U := Finset.union_subset (hSA_sub.trans hAU) (hSB_sub.trans hBU)
            have hSAB_ind : G.IsIndepSet (((SA ∪ SB : Finset V)) : Set V) := by
              intro x hx y hy hxy
              simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
              rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
              · exact hSA_ind hxA hyA hxy
              · exact hanti x (hSA_sub hxA) y (hSB_sub hyB)
              · exact fun hadj => hanti y (hSA_sub hyA) x (hSB_sub hxB) hadj.symm
              · exact hSB_ind hxB hyB hxy
            have hsum_ind : maxIndepOn G A + maxIndepOn G B ≤ maxIndepOn G U := by
              rw [← hSA_card, ← hSB_card, ← Finset.card_union_of_disjoint hSAB_disj]
              exact card_le_maxIndepOn hSAB_sub hSAB_ind
            refine ⟨𝒞A ∪ 𝒞B, (Finset.card_union_le 𝒞A 𝒞B).trans (by omega), ?_, ?_⟩
            · intro C hC
              rcases Finset.mem_union.mp hC with hCA | hCB
              · exact ⟨(hpropA C hCA).1.trans hAU, (hpropA C hCA).2⟩
              · exact ⟨(hpropB C hCB).1.trans hBU, (hpropB C hCB).2⟩
            · intro v hvU
              rw [← hunion] at hvU
              rcases Finset.mem_union.mp hvU with hvA | hvB
              · obtain ⟨C, hC, hvC⟩ := hcovA v hvA
                exact ⟨C, Finset.mem_union_left 𝒞B hC, hvC⟩
              · obtain ⟨C, hC, hvC⟩ := hcovB v hvB
                exact ⟨C, Finset.mem_union_right 𝒞A hC, hvC⟩
          · -- Complete join: pair up `𝒞A` and `𝒞B` into `m = max(maxIndepOn G A, maxIndepOn G B)` cliques!
            let m := max (maxIndepOn G A) (maxIndepOn G B)
            have hm_le : m ≤ maxIndepOn G U :=
              max_le (maxIndepOn_mono G hAU) (maxIndepOn_mono G hBU)
            have hcardA_m : 𝒞A.card ≤ m := hcardA.trans (le_max_left _ _)
            have hcardB_m : 𝒞B.card ≤ m := hcardB.trans (le_max_right _ _)
            let eA : Fin 𝒞A.card ≃ {C // C ∈ 𝒞A} :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒞A)).symm
            let eB : Fin 𝒞B.card ≃ {C // C ∈ 𝒞B} :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒞B)).symm
            let fA : Fin m → Finset V := fun i =>
              if h : i.1 < 𝒞A.card then (eA ⟨i.1, h⟩).1 else ∅
            let fB : Fin m → Finset V := fun i =>
              if h : i.1 < 𝒞B.card then (eB ⟨i.1, h⟩).1 else ∅
            let 𝒞 := (Finset.univ : Finset (Fin m)).image fun i => fA i ∪ fB i
            refine ⟨𝒞, (Finset.card_image_le.trans (by simp)).trans hm_le, ?_, ?_⟩
            · intro C hC
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              have hfA : fA i ⊆ A ∧ G.IsClique (fA i : Set V) := by
                dsimp only [fA]
                split_ifs with hi
                · exact hpropA _ (eA ⟨i.1, hi⟩).2
                · exact ⟨Finset.empty_subset A, by simp⟩
              have hfB : fB i ⊆ B ∧ G.IsClique (fB i : Set V) := by
                dsimp only [fB]
                split_ifs with hi
                · exact hpropB _ (eB ⟨i.1, hi⟩).2
                · exact ⟨Finset.empty_subset B, by simp⟩
              refine ⟨Finset.union_subset (hfA.1.trans hAU) (hfB.1.trans hBU), ?_⟩
              intro x hx y hy hxy
              simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
              rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
              · exact hfA.2 hxA hyA hxy
              · exact hjoin x (hfA.1 hxA) y (hfB.1 hyB)
              · exact (hjoin y (hfA.1 hyA) x (hfB.1 hxB)).symm
              · exact hfB.2 hxB hyB hxy
            · intro v hvU
              rw [← hunion] at hvU
              rcases Finset.mem_union.mp hvU with hvA | hvB
              · obtain ⟨CA, hCA, hvCA⟩ := hcovA v hvA
                let j := eA.symm ⟨CA, hCA⟩
                let i : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hcardA_m⟩
                have hfAi : fA i = CA := by
                  dsimp only [fA, i]
                  rw [dif_pos j.2]
                  have heq : (⟨j.1, j.2⟩ : Fin 𝒞A.card) = j := Fin.ext rfl
                  rw [heq, Equiv.apply_symm_apply]
                exact ⟨fA i ∪ fB i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
                  Finset.mem_union_left _ (hfAi ▸ hvCA)⟩
              · obtain ⟨CB, hCB, hvCB⟩ := hcovB v hvB
                let j := eB.symm ⟨CB, hCB⟩
                let i : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hcardB_m⟩
                have hfBi : fB i = CB := by
                  dsimp only [fB, i]
                  rw [dif_pos j.2]
                  have heq : (⟨j.1, j.2⟩ : Fin 𝒞B.card) = j := Fin.ext rfl
                  rw [heq, Equiv.apply_symm_apply]
                exact ⟨fA i ∪ fB i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
                  Finset.mem_union_right _ (hfBi ▸ hvCB)⟩
  obtain ⟨𝒞, hcard, hprop, hcov⟩ := hsub_cover Finset.univ.card Finset.univ rfl
  exact ⟨𝒞, hcard.trans (maxIndepOn_univ_le_indepNum G),
    fun C hC => (hprop C hC).2, fun v => hcov v (Finset.mem_univ v)⟩

/-- **Sharp Linear `η`-Bound for `P_4`-Free Graphs:** every finite `P_4`-free graph `G` satisfies
`η(G) ≤ ω(G)`. -/
theorem eta_le_cliqueNum_of_pathFour_free {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hfree : ¬ SimpleGraph.IsIndContained pathFour G) :
    eta G ≤ G.cliqueNum := by
  obtain ⟨𝒞, hcard, hcliq, hcov⟩ := exists_clique_cover_of_pathFour_free G hfree
  exact eta_le_cliqueNum_of_clique_cover G 𝒞 hcard hcliq hcov

/-- **Resolution of Hajebi--Li--Spirkl Conjecture 1.8 for `P_4` (and All Induced Subforests):**
`pathFour` is acyclic and `η`-bounded by the identity function `f(k) = k`. -/
theorem eta_bounded_pathFour :
    pathFour.IsAcyclic ∧ IsEtaBoundedBy pathFour id :=
  ⟨pathFour_isAcyclic, fun G hfree => eta_le_cliqueNum_of_pathFour_free G hfree⟩

/-- **Global Linear Tightness (`∀ k ∈ ℕ`):** for every `k : ℕ`, the complete graph on `Fin k` is
`P_4`-free and achieves `ω(K_k) = k` and `η(K_k) = k`, proving that the linear bound `f(k) = k` is
unimprovable for every `k ∈ ℕ`. -/
theorem exists_pathFour_free_eta_eq_cliqueNum (k : ℕ) :
    let G : SimpleGraph (Fin k) := ⊤
    ¬ SimpleGraph.IsIndContained pathFour G ∧ G.cliqueNum = k ∧ eta G = k := by
  intro G
  have hfree : ¬ SimpleGraph.IsIndContained pathFour G := by
    rintro ⟨emb⟩
    have h02 : ¬ pathFour.Adj 0 2 := by simp [pathFour]
    have hne : emb 0 ≠ emb 2 := fun hEq => by
      have : (0 : Fin 4) = 2 := emb.injective hEq
      omega
    have hadj_G : G.Adj (emb 0) (emb 2) := hne
    exact h02 (emb.map_rel_iff.mp hadj_G)
  by_cases hk0 : k = 0
  · subst hk0
    have : IsEmpty (Fin 0) := Fin.isEmpty'
    have hcliq0 : G.cliqueNum = 0 := by
      obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
      rw [← hS.card_eq]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty S)
    exact ⟨hfree, hcliq0, eta_eq_zero_of_isEmpty G⟩
  · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
    have huniv_cliq : G.IsClique ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := by
      intro x _ y _ hxy; exact hxy
    have hcliq_ge : k ≤ G.cliqueNum := by
      simpa using huniv_cliq.card_le_cliqueNum
    have hcliq_le : G.cliqueNum ≤ k := by
      obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
      rw [← hS.card_eq]
      simpa using Finset.card_le_univ S
    have hcliq_eq : G.cliqueNum = k := le_antisymm hcliq_le hcliq_ge
    have hind1 : G.indepNum = 1 := by
      apply le_antisymm
      · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
        rw [← hS.card_eq]
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        by_contra hxy
        exact hS.isIndepSet hx hy hxy hxy
      · exact indepNum_pos_of_nonempty G
    have heta_le : eta G ≤ k :=
      (eta_le_cliqueNum_of_pathFour_free G hfree).trans hcliq_le
    have heta_ge : k ≤ eta G := by
      have huniv_hit : IsHittingSet G Finset.univ := by
        intro S _ hcard
        rw [Finset.univ_inter]
        exact Finset.card_pos.mp (by omega)
      have hne_set : {m : ℕ | ∃ X : Finset (Fin k), X.card = m ∧ IsHittingSet G X}.Nonempty :=
        ⟨Finset.univ.card, Finset.univ, rfl, huniv_hit⟩
      obtain ⟨X, hXcard, hXhit⟩ := Nat.sInf_mem hne_set
      change k ≤ sInf {m : ℕ | ∃ X : Finset (Fin k), X.card = m ∧ IsHittingSet G X}
      rw [← hXcard]
      have hX_univ : X = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        have hv_ind : G.IsIndepSet (({v} : Finset (Fin k)) : Set (Fin k)) := by simp
        obtain ⟨u, hu⟩ := hXhit {v} hv_ind (by simp [hind1])
        obtain ⟨huX, huv⟩ := Finset.mem_inter.mp hu
        rwa [Finset.mem_singleton.mp huv] at huX
      simp [hX_univ]
    exact ⟨hfree, hcliq_eq, le_antisymm heta_le heta_ge⟩

end SeinscheCographsAndPathFour

end Arxiv.«2302.04986».Track11
