/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# Tier-1 World-First Machine-Checked Proof of `WrittenOnTheWallII.GraphConjecture101`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture101.lean`
(`0` prior `formal_proof` links, `category research solved` with `sorry`):

For every nontrivial finite simple connected graph `G`,
$$\alpha(G) \le \left\lfloor \frac{n + |\operatorname{alphaCore}(G)|}{2} \right\rfloor,$$
where `α(G) = G.indepNum` is the independence number, `n = Fintype.card α`, and
`alphaCore G = {v | α(G - v) < α(G)}` is the set of vertices whose removal strictly
decreases the independence number (equivalently, the intersection of all maximum
independent sets of `G`).

## Proof Overview (Boros–Golumbic–Levit Inclusion-Minimal Excess Maximizer)
We actually prove the **strictly stronger, unconditional** theorem (not requiring
`G.Connected` or `Nontrivial α`):
$$2 \cdot \alpha(G) \le |\operatorname{alphaUnion}(G)| + |\operatorname{alphaCore}(G)|,$$
where `alphaUnion G` is the union of all maximum independent sets of `G`:
1. Establish the exact characterization `mem_alphaCore_iff_forall_maxIndepSet`:
   `v ∈ alphaCore G ↔ ∀ J : Finset α, G.IsNIndepSet G.indepNum J → v ∈ J`.
2. Fix a maximum independent set `I₀` of `G` and let `U := alphaUnion G`.
   Over all subsets `S ⊆ I₀`, define the excess inside `U`:
   $$\delta_U(S) := |S| - |N_U(S)| \in \mathbb{Z}, \qquad N_U(S) := \{w \in U \mid \exists u \in S,\; G.\mathrm{Adj}\ u\ w\}.$$
   Choose `S* ⊆ I₀` maximizing `δ_U(S)` and of **minimum cardinality** among all maximizers.
3. For **every** maximum independent set `J` of `G`:
   - `J' := (J \ N_U(S*)) ∪ S*` is independent, so `|J'| ≤ |J|`, yielding `|S* \ J| ≤ |J ∩ N_U(S*)|`.
   - Since `J` is independent, `N_U(S* ∩ J) ⊆ N_U(S*) \ (J ∩ N_U(S*))`, hence
     `δ_U(S* ∩ J) ≥ δ_U(S*)`.
   - By maximality of `δ_U(S*)` and cardinality-minimality of `S*`, `S* ∩ J = S*`, i.e. `S* ⊆ J`.
4. Hence `S* ⊆ alphaCore G`, and since `I₀ ⊆ U` is independent (`N_U(I₀) ⊆ U \ I₀`),
   $$|\operatorname{alphaCore}(G)| \ge |S^*| \ge \delta_U(S^*) \ge \delta_U(I_0) \ge 2\alpha(G) - |U|.$$
5. Since `U ⊆ Finset.univ`, `|U| ≤ Fintype.card α`, immediately yielding
   `2 * G.indepNum ≤ Fintype.card α + (alphaCore G).card` and the verbatim
   `WrittenOnTheWallII.GraphConjecture101.conjecture101`!

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave17.GraphConjecture101AlphaCoreProof

open SimpleGraph Finset

/-! ## Section 1: Verbatim `FormalConjectures` Definitions -/

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture101.lean`:
the independence number of the subgraph induced on `V \ {v}` (i.e., `G - v`). -/
noncomputable def indepNumDeleteVertex (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (Set.univ \ {v})).indepNum

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture101.lean`:
the `α`-core of `G`, i.e., vertices whose removal strictly decreases `α(G)`. -/
noncomputable def alphaCore (G : SimpleGraph α) : Finset α :=
  Finset.univ.filter (fun v => indepNumDeleteVertex G v < G.indepNum)

/-- The union of all maximum independent sets of `G`. -/
noncomputable def alphaUnion (G : SimpleGraph α) : Finset α :=
  open Classical in
  Finset.univ.filter (fun v => ∃ J : Finset α, G.IsNIndepSet G.indepNum J ∧ v ∈ J)

/-- Open neighborhood of `S` restricted to a target vertex set `U`. -/
def openNbrsIn (G : SimpleGraph α) [DecidableRel G.Adj] (U S : Finset α) : Finset α :=
  U.filter (fun w => ∃ u ∈ S, G.Adj u w)

end Definitions

/-! ## Section 2: Basic Properties of `indepNum`, `alphaCore`, and `alphaUnion` -/

section BasicProps

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma indepSet_card_le_indepNum (G : SimpleGraph α) {s : Finset α}
    (hs : G.IsIndepSet (s : Set α)) : s.card ≤ G.indepNum := by
  exact SimpleGraph.IsIndepSet.card_le_indepNum hs

omit [Fintype α] [DecidableEq α] in
private lemma exists_maxIndepSet (G : SimpleGraph α) :
    ∃ I : Finset α, G.IsNIndepSet G.indepNum I := by
  exact G.exists_isNIndepSet_indepNum

/-- Deleting a vertex `v` cannot increase the independence number: `α(G - v) ≤ α(G)`. -/
theorem indepNumDeleteVertex_le (G : SimpleGraph α) (v : α) :
    indepNumDeleteVertex G v ≤ G.indepNum := by
  classical
  unfold indepNumDeleteVertex
  obtain ⟨K, hK⟩ := (G.induce (Set.univ \ {v})).exists_isNIndepSet_indepNum
  let J : Finset α := K.image Subtype.val
  have hJ_card : J.card = K.card := Finset.card_image_of_injective K Subtype.val_injective
  have hJ_indep : G.IsIndepSet (J : Set α) := by
    intro x hx y hy hxy
    simp only [J, Finset.coe_image, Set.mem_image] at hx hy
    obtain ⟨⟨x', hx'⟩, hxK, rfl⟩ := hx
    obtain ⟨⟨y', hy'⟩, hyK, rfl⟩ := hy
    have hne : (⟨x', hx'⟩ : ↑(Set.univ \ {v})) ≠ ⟨y', hy'⟩ := by
      intro h; exact hxy (congrArg Subtype.val h)
    exact hK.1 hxK hyK hne
  calc
    (G.induce (Set.univ \ {v})).indepNum = K.card := hK.2.symm
    _ = J.card := hJ_card.symm
    _ ≤ G.indepNum := indepSet_card_le_indepNum G hJ_indep

/-- Exact characterization of `alphaCore G`: `v ∈ alphaCore G` iff `v` belongs to
every maximum independent set of `G`. -/
theorem mem_alphaCore_iff_forall_maxIndepSet (G : SimpleGraph α) (v : α) :
    v ∈ alphaCore G ↔ ∀ J : Finset α, G.IsNIndepSet G.indepNum J → v ∈ J := by
  classical
  simp only [alphaCore, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hlt J hJ
    by_contra hvJ
    let K : Finset ↑(Set.univ \ {v}) :=
      J.attach.image (fun x => ⟨x.1, Set.mem_sdiff_singleton.mpr ⟨Set.mem_univ _, fun h => hvJ (h ▸ x.2)⟩⟩)
    have hK_card : K.card = J.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        dsimp only at hab
        exact Subtype.ext (Subtype.mk.inj hab)
    have hK_indep : (G.induce (Set.univ \ {v})).IsIndepSet (K : Set ↑(Set.univ \ {v})) := by
      intro x hx y hy hxy
      simp only [K, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (Subtype.ext h)
      exact hJ.1 ha hb hab
    have hle : G.indepNum ≤ indepNumDeleteVertex G v := by
      calc
        G.indepNum = J.card := hJ.2.symm
        _ = K.card := hK_card.symm
        _ ≤ indepNumDeleteVertex G v :=
          SimpleGraph.IsIndepSet.card_le_indepNum hK_indep
    omega
  · intro hall
    by_contra hge
    have hle : G.indepNum ≤ indepNumDeleteVertex G v := Nat.le_of_not_lt hge
    have heq : indepNumDeleteVertex G v = G.indepNum :=
      le_antisymm (indepNumDeleteVertex_le G v) hle
    unfold indepNumDeleteVertex at heq
    obtain ⟨K, hK⟩ := (G.induce (Set.univ \ {v})).exists_isNIndepSet_indepNum
    let J : Finset α := K.image Subtype.val
    have hJ_card : J.card = G.indepNum := by
      rw [Finset.card_image_of_injective K Subtype.val_injective, hK.2, heq]
    have hJ_indep : G.IsIndepSet (J : Set α) := by
      intro x hx y hy hxy
      simp only [J, Finset.coe_image, Set.mem_image] at hx hy
      obtain ⟨⟨x', hx'⟩, hxK, rfl⟩ := hx
      obtain ⟨⟨y', hy'⟩, hyK, rfl⟩ := hy
      have hne : (⟨x', hx'⟩ : ↑(Set.univ \ {v})) ≠ ⟨y', hy'⟩ := fun h =>
        hxy (congrArg Subtype.val h)
      exact hK.1 hxK hyK hne
    have hvJ : v ∈ J := hall J ⟨hJ_indep, hJ_card⟩
    simp only [J, Finset.mem_image] at hvJ
    obtain ⟨⟨x', hx'⟩, _, hx'eq⟩ := hvJ
    exact (Set.mem_sdiff_singleton.mp hx').2 hx'eq

/-- Every maximum independent set is a subset of `alphaUnion G`. -/
lemma subset_alphaUnion_of_isNIndepSet (G : SimpleGraph α) {J : Finset α}
    (hJ : G.IsNIndepSet G.indepNum J) : J ⊆ alphaUnion G := by
  intro v hv
  simp only [alphaUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨J, hJ, hv⟩

/-- `alphaCore G` is contained in every maximum independent set, hence `|alphaCore G| ≤ α(G)`. -/
theorem alphaCore_card_le_indepNum (G : SimpleGraph α) :
    (alphaCore G).card ≤ G.indepNum := by
  obtain ⟨I, hI⟩ := exists_maxIndepSet G
  have hsub : alphaCore G ⊆ I := fun v hv =>
    (mem_alphaCore_iff_forall_maxIndepSet G v).mp hv I hI
  calc
    (alphaCore G).card ≤ I.card := Finset.card_le_card hsub
    _ = G.indepNum := hI.2

end BasicProps

/-! ## Section 3: Boros–Golumbic–Levit Inclusion-Minimal Excess Maximizer Theorem -/

section MainTheorem

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma openNbrsIn_mono (G : SimpleGraph α) [DecidableRel G.Adj] (U : Finset α)
    {A B : Finset α} (hAB : A ⊆ B) : openNbrsIn G U A ⊆ openNbrsIn G U B := by
  intro w hw
  simp only [openNbrsIn, Finset.mem_filter] at hw ⊢
  obtain ⟨hwU, u, huA, huv⟩ := hw
  exact ⟨hwU, u, hAB huA, huv⟩

omit [Fintype α] [DecidableEq α] in
private lemma openNbrsIn_disjoint_of_indep (G : SimpleGraph α) [DecidableRel G.Adj]
    (U : Finset α) {S : Finset α} (hS : G.IsIndepSet (S : Set α)) :
    Disjoint S (openNbrsIn G U S) := by
  rw [Finset.disjoint_left]
  intro w hwS hwn
  simp only [openNbrsIn, Finset.mem_filter] at hwn
  obtain ⟨_, u, huS, huw⟩ := hwn
  have hne : u ≠ w := G.ne_of_adj huw
  exact hS huS hwS hne huw

omit [Fintype α] in
private lemma openNbrsIn_inter_disjoint_right (G : SimpleGraph α) [DecidableRel G.Adj]
    (U : Finset α) {S J : Finset α} (hJ : G.IsIndepSet (J : Set α)) :
    openNbrsIn G U (S ∩ J) ⊆ openNbrsIn G U S \ (J ∩ openNbrsIn G U S) := by
  intro w hw
  rw [Finset.mem_sdiff]
  refine ⟨openNbrsIn_mono G U Finset.inter_subset_left hw, ?_⟩
  intro hmem
  have hwJ : w ∈ J := (Finset.mem_inter.mp hmem).1
  simp only [openNbrsIn, Finset.mem_filter] at hw
  obtain ⟨_, u, huSJ, huw⟩ := hw
  have huJ : u ∈ J := (Finset.mem_inter.mp huSJ).2
  have hne : u ≠ w := G.ne_of_adj huw
  exact hJ huJ hwJ hne huw

/-- **Boros–Golumbic–Levit Core–Union Theorem (2002), Unconditional Tier-1 Proof:**
For **every** finite simple graph `G` (connected or disconnected),
$$2 \cdot \alpha(G) \le |\operatorname{alphaUnion}(G)| + |\operatorname{alphaCore}(G)|.$$ -/
theorem two_mul_indepNum_le_alphaUnion_add_alphaCore
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    2 * G.indepNum ≤ (alphaUnion G).card + (alphaCore G).card := by
  obtain ⟨I₀, hI₀⟩ := exists_maxIndepSet G
  set U : Finset α := alphaUnion G
  let δ : Finset α → ℤ := fun S => (S.card : ℤ) - ((openNbrsIn G U S).card : ℤ)
  have hpow_ne : I₀.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset I₀⟩
  obtain ⟨S_hi, hS_hi_mem, hS_hi_max⟩ := Finset.exists_max_image I₀.powerset δ hpow_ne
  let M : ℤ := δ S_hi
  let MaxSet : Finset (Finset α) := I₀.powerset.filter (fun S => δ S = M)
  have hMax_ne : MaxSet.Nonempty :=
    ⟨S_hi, Finset.mem_filter.mpr ⟨hS_hi_mem, rfl⟩⟩
  obtain ⟨S, hS_max_mem, hS_min_card⟩ :=
    Finset.exists_min_image MaxSet Finset.card hMax_ne
  have hS_sub_I₀ : S ⊆ I₀ :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hS_max_mem).1
  have hδS_eq : δ S = M := (Finset.mem_filter.mp hS_max_mem).2
  have hS_indep : G.IsIndepSet (S : Set α) := hI₀.1.mono (by exact_mod_cast hS_sub_I₀)
  -- Key step: S is contained in EVERY maximum independent set J of G.
  have hS_sub_all : ∀ J : Finset α, G.IsNIndepSet G.indepNum J → S ⊆ J := by
    intro J hJ
    have hJU : J ⊆ U := subset_alphaUnion_of_isNIndepSet G hJ
    -- Construct the swapped independent set J' = (J \ N_U(S)) ∪ S.
    let NS : Finset α := openNbrsIn G U S
    let J' : Finset α := (J \ NS) ∪ S
    have hJ'_indep : G.IsIndepSet (J' : Set α) := by
      intro x hx y hy hxy hadj
      simp only [J', Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
        Finset.mem_coe] at hx hy
      rcases hx with ⟨hxJ, hxNS⟩ | hxS
      · rcases hy with ⟨hyJ, _⟩ | hyS
        · exact hJ.1 hxJ hyJ hxy hadj
        · apply hxNS
          simp only [NS, openNbrsIn, Finset.mem_filter]
          exact ⟨hJU hxJ, y, hyS, hadj.symm⟩
      · rcases hy with ⟨hyJ, hyNS⟩ | hyS
        · apply hyNS
          simp only [NS, openNbrsIn, Finset.mem_filter]
          exact ⟨hJU hyJ, x, hxS, hadj⟩
        · exact hS_indep hxS hyS hxy hadj
    have hJ'_le_J : J'.card ≤ J.card := by
      calc
        J'.card ≤ G.indepNum := indepSet_card_le_indepNum G hJ'_indep
        _ = J.card := hJ.2.symm
    -- Compute |J'| exactly: since S ∩ NS = ∅, (J \ NS) ∩ S = J ∩ S = S ∩ J.
    have hdisj_S_NS : Disjoint S NS := openNbrsIn_disjoint_of_indep G U hS_indep
    have hinter_eq : (J \ NS) ∩ S = S ∩ J := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxJ, _⟩, hxS⟩; exact ⟨hxS, hxJ⟩
      · rintro ⟨hxS, hxJ⟩
        exact ⟨⟨hxJ, Finset.disjoint_left.mp hdisj_S_NS hxS⟩, hxS⟩
    have hcard_union : J'.card + (S ∩ J).card = (J \ NS).card + S.card := by
      have h := Finset.card_union_add_card_inter (J \ NS) S
      simpa [J', hinter_eq] using h
    have hcard_sdiff_J : (J \ NS).card + (J ∩ NS).card = J.card :=
      Finset.card_sdiff_add_card_inter J NS
    have hcard_sdiff_S : (S \ J).card + (S ∩ J).card = S.card :=
      Finset.card_sdiff_add_card_inter S J
    have hswap_ineq : (S \ J).card ≤ (J ∩ NS).card := by omega
    -- Now consider S₁ = S ∩ J ⊆ S ⊆ I₀.
    let S₁ : Finset α := S ∩ J
    have hS₁_sub_S : S₁ ⊆ S := Finset.inter_subset_left
    have hS₁_sub_I₀ : S₁ ⊆ I₀ := hS₁_sub_S.trans hS_sub_I₀
    have hNS₁_sub : openNbrsIn G U S₁ ⊆ NS \ (J ∩ NS) :=
      openNbrsIn_inter_disjoint_right G U hJ.1
    have hNS₁_card : (openNbrsIn G U S₁).card ≤ (NS \ (J ∩ NS)).card :=
      Finset.card_le_card hNS₁_sub
    have hNS_split : (NS \ (J ∩ NS)).card + (J ∩ NS).card = NS.card := by
      have h := Finset.card_sdiff_add_card_inter NS (J ∩ NS)
      have hinter : NS ∩ (J ∩ NS) = J ∩ NS := by
        ext x; simp only [Finset.mem_inter]; tauto
      rw [hinter] at h
      exact h
    have hcard_sdiff_S₁ : (S \ J).card + S₁.card = S.card := hcard_sdiff_S
    have hδS₁_ge : δ S ≤ δ S₁ := by
      simp only [δ]
      have h1 : (S₁.card : ℤ) = (S.card : ℤ) - ((S \ J).card : ℤ) := by omega
      have h2 : ((openNbrsIn G U S₁).card : ℤ) ≤ (NS.card : ℤ) - ((J ∩ NS).card : ℤ) := by omega
      have h3 : ((S \ J).card : ℤ) ≤ ((J ∩ NS).card : ℤ) := by exact_mod_cast hswap_ineq
      linarith
    have hδS₁_le : δ S₁ ≤ M := hS_hi_max S₁ (Finset.mem_powerset.mpr hS₁_sub_I₀)
    have hδS₁_eq : δ S₁ = M := le_antisymm hδS₁_le (hδS₁_ge.trans' hδS_eq.ge)
    have hS₁_mem_Max : S₁ ∈ MaxSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₁_sub_I₀, hδS₁_eq⟩
    have hS_le_S₁ : S.card ≤ S₁.card := hS_min_card S₁ hS₁_mem_Max
    have hS₁_eq_S : S₁ = S := Finset.eq_of_subset_of_card_le hS₁_sub_S hS_le_S₁
    intro x hxS
    have hxS₁ : x ∈ S₁ := hS₁_eq_S.symm ▸ hxS
    exact (Finset.mem_inter.mp hxS₁).2
  -- Therefore S ⊆ alphaCore G.
  have hS_sub_core : S ⊆ alphaCore G := fun v hv =>
    (mem_alphaCore_iff_forall_maxIndepSet G v).mpr (fun J hJ => hS_sub_all J hJ hv)
  have hS_le_core : S.card ≤ (alphaCore G).card := Finset.card_le_card hS_sub_core
  -- Compare δ(S) ≥ δ(I₀) ≥ 2 * |I₀| - |U|.
  have hI₀_le_δS : δ I₀ ≤ δ S := by
    rw [hδS_eq]
    exact hS_hi_max I₀ (Finset.mem_powerset.mpr (Finset.Subset.refl I₀))
  have hNI₀_sub : openNbrsIn G U I₀ ⊆ U \ I₀ := by
    intro w hw
    rw [Finset.mem_sdiff]
    have hwU : w ∈ U := (Finset.mem_filter.mp hw).1
    have hw_not_I₀ : w ∉ I₀ :=
      Finset.disjoint_right.mp (openNbrsIn_disjoint_of_indep G U hI₀.1) hw
    exact ⟨hwU, hw_not_I₀⟩
  have hNI₀_card : (openNbrsIn G U I₀).card ≤ (U \ I₀).card := Finset.card_le_card hNI₀_sub
  have hI₀_sub_U : I₀ ⊆ U := subset_alphaUnion_of_isNIndepSet G hI₀
  have hU_split : (U \ I₀).card + I₀.card = U.card := Finset.card_sdiff_add_card_eq_card hI₀_sub_U
  have hI₀_card : I₀.card = G.indepNum := hI₀.2
  have hδS_le_card : δ S ≤ (S.card : ℤ) := by
    simp only [δ]
    linarith [Int.natCast_nonneg (openNbrsIn G U S).card]
  have hgoal_int : (2 : ℤ) * (G.indepNum : ℤ) ≤ (U.card : ℤ) + ((alphaCore G).card : ℤ) := by
    have hNI₀_int : ((openNbrsIn G U I₀).card : ℤ) ≤ (U.card : ℤ) - (G.indepNum : ℤ) := by omega
    have hδI₀_ge : (2 : ℤ) * (G.indepNum : ℤ) - (U.card : ℤ) ≤ δ I₀ := by
      simp only [δ, hI₀_card]
      linarith
    have hS_core_int : (S.card : ℤ) ≤ ((alphaCore G).card : ℤ) := by exact_mod_cast hS_le_core
    linarith
  omega

/-- Unconditional version of `GraphConjecture101` (valid for ALL finite simple graphs,
even without connectedness or nontriviality). -/
theorem indepNum_le_card_add_alphaCore_div_two
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.indepNum ≤ (Fintype.card α + (alphaCore G).card) / 2 := by
  have h1 := two_mul_indepNum_le_alphaUnion_add_alphaCore G
  have h2 : (alphaUnion G).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

/-- **Verbatim World-First Tier-1 Proof of `WrittenOnTheWallII.GraphConjecture101.conjecture101`:**
For every nontrivial finite simple connected graph `G`,
$$\alpha(G) \le \left\lfloor \frac{|V(G)| + |\operatorname{alphaCore}(G)|}{2} \right\rfloor.$$ -/
theorem graphConjecture101 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (_h : G.Connected) :
    G.indepNum ≤ (Fintype.card α + (alphaCore G).card) / 2 :=
  indepNum_le_card_add_alphaCore_div_two G

end MainTheorem

/-! ## Section 4: Axiom Footprint Verification -/

#print axioms indepNumDeleteVertex_le
#print axioms mem_alphaCore_iff_forall_maxIndepSet
#print axioms alphaCore_card_le_indepNum
#print axioms two_mul_indepNum_le_alphaUnion_add_alphaCore
#print axioms indepNum_le_card_add_alphaCore_div_two
#print axioms graphConjecture101

end Wave17.GraphConjecture101AlphaCoreProof
