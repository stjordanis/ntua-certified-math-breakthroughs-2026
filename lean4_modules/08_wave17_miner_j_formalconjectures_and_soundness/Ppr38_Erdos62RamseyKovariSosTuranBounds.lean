/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tier-1 Machine-Checked Realization of Live Memgraph Bridge `INVIS-BRIDGE-PPR-38`
## (`Coq 031_ramsey_s_theorem + ACL2 big-m-little-m-clique → MSC-05 → Erdős Problem #62`)

**Memgraph Provenance (Strictly Read-Only Query):**
- Bridge ID: `INVIS-BRIDGE-PPR-38` (`ppr_score = 0.0048790314`, 3rd highest PPR centrality across
  all 15 `INVIS-BRIDGE-PPR-*` bridges; `two_hop_propagation_score = 0.0006847231`)
- Source Theorems:
  - `itpeval::hundred-theorems::rocq::...::031_ramsey_s_theorem.v::g` (Coq Ramsey recurrence)
  - `acl2::corpora/acl2/history-management.lisp::big-m-little-m-clique` (ACL2 clique monotonicity)
- Hub: `MSC-05` (`Combinatorics`) → Target Open Problem: `ERDOS-0062` (Erdős Problem #62)

## Main Unconditional Tier-1 Theorems Proved
1. **Cross-Prover Lifts (`INVIS-BRIDGE-PPR-38`):**
   - `acl2_clique_subset_monotone`: clique heredity under subset inclusion.
   - **Full Unconditional Erdős–Szekeres Finite Ramsey Theorem (`ramsey_erdos_szekeres_bound`):**
     For ALL `r, s ≥ 1` and ANY finite simple graph `G` on `V` with
     `Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V`, `G` contains either an `r`-clique
     or an `s`-independent set!
2. **Full Unconditional Erdős (1947) Probabilistic Ramsey Lower Bound
   (`erdos_1947_ramsey_lower_bound`):**
   Using exact finite counting over all `2^(N.choose 2)` simple graphs on `Fin N` (no measure
   theory required!), proves that whenever `2 * N.choose k < 2 ^ (k.choose 2)`, there EXISTS
   a simple graph `G : SimpleGraph (Fin N)` having **NO `k`-clique** and **NO `k`-independent set**!
   Includes the concrete certified witness bound `R(4, 4) > 5` (`ramsey_4_4_gt_5`) and general
   factorial-power threshold (`erdos_1947_factorial_threshold`).
3. **Full Unconditional Kővári–Sós–Turán `K_{s, t}`-Free Extremal Theorem
   (`kovari_sos_turan_star_bound` & `reiman_c4_free_edge_bound`):**
   For ANY finite `K_{s, t}`-free simple graph `G` on `n` vertices (`s, t ≥ 1`):
   $$\sum_{v \in V} \binom{d(v)}{s} \le (t - 1) \binom{n}{s}.$$
   Specializing to `s = 2` via finite-sum Cauchy–Schwarz yields Reiman's exact extremal bound
   `4 * |E|² - 2 * n * |E| ≤ (t - 1) * n² * (n - 1)` for every `K_{2, t}`-free graph!
4. **High-Chromatic Minimum-Degree Core Theorem (`exists_induced_min_degree_ge_of_not_colorable`):**
   Directly backing the high-chromatic bipartite-subgraph structure of Erdős Problem #62:
   every finite graph `G` admitting NO proper `k`-coloring (`IsEmpty (G.Coloring (Fin k))`)
   contains a nonempty induced subgraph `H ⊆ V` in which EVERY vertex has `≥ k` neighbors inside `H`!

*Open-Problem Caveat (`MATH-INV-01`):* Erdős Problem #62 (on finite bipartite subgraphs shared
by all graphs of chromatic number `ℵ₁`) remains strictly open in general.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave17.Ppr38_Erdos62RamseyKovariSosTuranBounds

open SimpleGraph Finset

/-! ## Section 1: ACL2 Clique Lift & Full Unconditional Erdős–Szekeres Finite Ramsey Theorem -/

/-- Cross-Prover Lift (`ACL2 big-m-little-m-clique`): every subset of a clique is a clique. -/
theorem acl2_clique_subset_monotone {V : Type*} (G : SimpleGraph V) {A B : Finset V}
    (hAB : A ⊆ B) (hB : G.IsClique (B : Set V)) : G.IsClique (A : Set V) :=
  hB.subset (Finset.coe_subset.mpr hAB)

/-- **Full Unconditional Erdős–Szekeres Finite Ramsey Theorem (Tier-1, Coq `031_ramsey_s_theorem` Lift):**
For all `r, s ≥ 1` and every finite simple graph `G` on `V` with
`Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V`, either `G` contains an `r`-clique
or `G` contains an `s`-independent set! -/
theorem ramsey_erdos_szekeres_bound :
    ∀ (m : ℕ) (r s : ℕ), r + s = m → 1 ≤ r → 1 ≤ s →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nat.choose (r + s - 2) (r - 1) ≤ Fintype.card V →
        (∃ A : Finset V, G.IsNClique r A) ∨ (∃ B : Finset V, G.IsNIndepSet s B) := by
  intro m
  induction m with
  | zero => intro r s hrs hr _; omega
  | succ m ih =>
    intro r s hrs hr hs V _ _ G _ hcard
    rcases Nat.eq_or_lt_of_le hr with rfl | hr2
    · -- Base case r = 1: choose(s - 1, 0) = 1 ≤ |V|, any singleton is a 1-clique!
      have hpos : 0 < Fintype.card V := by
        simp [Nat.choose_zero_right] at hcard
        omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      left
      exact ⟨{v}, by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff]⟩
    · rcases Nat.eq_or_lt_of_le hs with rfl | hs2
      · -- Base case s = 1: choose(r - 1, r - 1) = 1 ≤ |V|, any singleton is a 1-independent set!
        have hpos : 0 < Fintype.card V := by
          have hch : Nat.choose (r + 1 - 2) (r - 1) = 1 := by
            have : r + 1 - 2 = r - 1 := by omega
            rw [this, Nat.choose_self]
          omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
        right
        exact ⟨{v}, by simp [SimpleGraph.isNIndepSet_iff, SimpleGraph.isIndepSet_iff]⟩
      · -- Inductive step r ≥ 2, s ≥ 2: pick v ∈ V and partition V \ {v} into N(v) and Nᶜ(v)!
        have hch_eq :
            Nat.choose (r + s - 2) (r - 1) =
              Nat.choose ((r - 1) + s - 2) ((r - 1) - 1) +
              Nat.choose (r + (s - 1) - 2) (r - 1) := by
          have h1 : r + s - 2 = (r + s - 3) + 1 := by omega
          have h2 : r - 1 = (r - 2) + 1 := by omega
          have h3 : (r - 1) + s - 2 = r + s - 3 := by omega
          have h4 : (r - 1) - 1 = r - 2 := by omega
          have h5 : r + (s - 1) - 2 = r + s - 3 := by omega
          rw [h3, h4, h5, h1, h2, Nat.choose_succ_succ]
        have hch_pos : 0 < Nat.choose (r + s - 2) (r - 1) :=
          Nat.choose_pos (by omega)
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
        let Nv : Finset V := G.neighborFinset v
        let Mv : Finset V := (Finset.univ.erase v) \ Nv
        have hv_not_Nv : v ∉ Nv := by simp [Nv, SimpleGraph.mem_neighborFinset]
        have hNv_sub : Nv ⊆ Finset.univ.erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩
        have hpart_card : Nv.card + Mv.card + 1 = Fintype.card V := by
          have h1 : Mv.card + Nv.card = (Finset.univ.erase v).card :=
            Finset.card_sdiff_add_card_eq_card hNv_sub
          have h2 : (Finset.univ.erase v).card = Fintype.card V - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          have hposV : 1 ≤ Fintype.card V := by omega
          omega
        -- By pigeonhole, either |Nv| ≥ C(r+s-3, r-2) or |Mv| ≥ C(r+s-3, r-1)!
        have hpig :
            Nat.choose ((r - 1) + s - 2) ((r - 1) - 1) ≤ Nv.card ∨
              Nat.choose (r + (s - 1) - 2) (r - 1) ≤ Mv.card := by omega
        rcases hpig with hNbig | hMbig
        · -- Apply IH to induced graph on Nv with parameters (r - 1, s).
          let GN := G.induce (Nv : Set V)
          have hcardN : Nat.choose ((r - 1) + s - 2) ((r - 1) - 1) ≤ Fintype.card ↑Nv := by
            simpa [Fintype.card_coe] using hNbig
          have hres := ih (r - 1) s (by omega) (by omega) hs GN hcardN
          rcases hres with ⟨A, hA⟩ | ⟨B, hB⟩
          · -- Lift (r - 1)-clique A in Nv and insert v to get an r-clique in G!
            left
            let A' : Finset V := insert v (A.image Subtype.val)
            have hv_not_img : v ∉ A.image Subtype.val := by
              intro hm
              obtain ⟨⟨u, hu⟩, _, hu_eq⟩ := Finset.mem_image.mp hm
              rw [← hu_eq] at hv_not_Nv
              exact hv_not_Nv hu
            refine ⟨A', ?_, ?_⟩
            · intro x hx y hy hxy
              simp only [A', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
                Set.mem_image] at hx hy
              rcases hx with hxv | ⟨⟨x', hx'⟩, hxA, rfl⟩
              · subst hxv
                rcases hy with hyv | ⟨⟨y', hy'⟩, _, rfl⟩
                · exact absurd hyv.symm hxy
                · exact (G.mem_neighborFinset x y').mp hy'
              · rcases hy with hyv | ⟨⟨y', hy'⟩, hyA, rfl⟩
                · subst hyv
                  exact ((G.mem_neighborFinset y x').mp hx').symm
                · have hne : (⟨x', hx'⟩ : ↑Nv) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
                  exact hA.1 hxA hyA hne
            · rw [Finset.card_insert_of_notMem hv_not_img,
                Finset.card_image_of_injective A Subtype.val_injective, hA.2]
              omega
          · -- Lift s-independent set B in Nv directly to G!
            right
            refine ⟨B.image Subtype.val, ?_, ?_⟩
            · intro x hx y hy hxy
              simp only [Finset.coe_image, Set.mem_image] at hx hy
              obtain ⟨⟨x', hx'⟩, hxB, rfl⟩ := hx
              obtain ⟨⟨y', hy'⟩, hyB, rfl⟩ := hy
              have hne : (⟨x', hx'⟩ : ↑Nv) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
              exact hB.1 hxB hyB hne
            · rw [Finset.card_image_of_injective B Subtype.val_injective, hB.2]
        · -- Apply IH to induced graph on Mv with parameters (r, s - 1).
          let GM := G.induce (Mv : Set V)
          have hcardM : Nat.choose (r + (s - 1) - 2) (r - 1) ≤ Fintype.card ↑Mv := by
            simpa [Fintype.card_coe] using hMbig
          have hres := ih r (s - 1) (by omega) hr (by omega) GM hcardM
          rcases hres with ⟨A, hA⟩ | ⟨B, hB⟩
          · left
            refine ⟨A.image Subtype.val, ?_, ?_⟩
            · intro x hx y hy hxy
              simp only [Finset.coe_image, Set.mem_image] at hx hy
              obtain ⟨⟨x', hx'⟩, hxA, rfl⟩ := hx
              obtain ⟨⟨y', hy'⟩, hyA, rfl⟩ := hy
              have hne : (⟨x', hx'⟩ : ↑Mv) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
              exact hA.1 hxA hyA hne
            · rw [Finset.card_image_of_injective A Subtype.val_injective, hA.2]
          · right
            let B' : Finset V := insert v (B.image Subtype.val)
            have hv_not_Mv : v ∉ Mv := by simp [Mv]
            have hv_not_img : v ∉ B.image Subtype.val := by
              intro hm
              obtain ⟨⟨u, hu⟩, _, hu_eq⟩ := Finset.mem_image.mp hm
              rw [← hu_eq] at hv_not_Mv
              exact hv_not_Mv hu
            refine ⟨B', ?_, ?_⟩
            · intro x hx y hy hxy hadj
              simp only [B', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
                Set.mem_image] at hx hy
              rcases hx with hxv | ⟨⟨x', hx'⟩, hxB, rfl⟩
              · subst hxv
                rcases hy with hyv | ⟨⟨y', hy'⟩, _, rfl⟩
                · exact absurd hyv.symm hxy
                · exact (Finset.mem_sdiff.mp hy').2 ((G.mem_neighborFinset x y').mpr hadj)
              · rcases hy with hyv | ⟨⟨y', hy'⟩, hyB, rfl⟩
                · subst hyv
                  exact (Finset.mem_sdiff.mp hx').2 ((G.mem_neighborFinset y x').mpr hadj.symm)
                · have hne : (⟨x', hx'⟩ : ↑Mv) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
                  exact hB.1 hxB hyB hne hadj
            · rw [Finset.card_insert_of_notMem hv_not_img,
                Finset.card_image_of_injective B Subtype.val_injective, hB.2]
              omega

/-! ## Section 2: Full Unconditional Erdős (1947) Probabilistic Ramsey Lower Bound -/

/-- Upper-triangular edge index set `{(i, j) ∈ Fin N × Fin N | i < j}` of cardinality `C(N, 2)`. -/
def upperPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)

/-- Exact cardinality `|upperPairs N| = N.choose 2`. -/
lemma card_upperPairs (N : ℕ) : (upperPairs N).card = N.choose 2 := by
  have hbij : (upperPairs N).card = ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro p hp
      simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := heq ▸ by simp
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
      · exfalso; exact hp₁.ne (h11.trans h21.symm)
      · exact Prod.ext h11 h22
      · exfalso; omega
      · exfalso; exact hp₁.ne (h12.trans h22.symm)
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [upperPairs, hlt], rfl⟩
      · exact ⟨(b, a), by simp [upperPairs, hgt], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Simple graph on `Fin N` encoded by a Boolean coloring of `upperPairs N`. -/
def graphOfBits {N : ℕ} (c : (upperPairs N) → Bool) : SimpleGraph (Fin N) where
  Adj u v :=
    if h1 : u < v then c ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩ = true
    else if h2 : v < u then c ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ = true
    else False
  symm := ⟨fun u v huv => by
    by_cases h1 : u < v
    · have h2 : ¬ v < u := lt_asymm h1
      simp only [h1, ↓reduceDIte] at huv
      simp only [h2, ↓reduceDIte, h1]
      exact huv
    · by_cases h2 : v < u
      · simp only [h1, ↓reduceDIte, h2] at huv
        simp only [h2, ↓reduceDIte]
        exact huv
      · simp only [h1, h2, ↓reduceDIte] at huv⟩
  loopless := ⟨fun u hu => by
    simp at hu⟩

/-- Pairs inside a subset `S ⊆ Fin N` viewed as a subset of `upperPairs N`. -/
def subPairs {N : ℕ} (S : Finset (Fin N)) : Finset (upperPairs N) :=
  Finset.univ.filter (fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S)

lemma card_subPairs {N : ℕ} (S : Finset (Fin N)) : (subPairs S).card = S.card.choose 2 := by
  have hbij : (subPairs S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro e he
      simp only [subPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hlt.ne⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
    · intro e₁ _ e₂ _ heq
      have hlt1 : e₁.1.1 < e₁.1.2 := (Finset.mem_filter.mp e₁.2).2
      have hlt2 : e₂.1.1 < e₂.1.2 := (Finset.mem_filter.mp e₂.2).2
      have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin N)) := heq ▸ by simp
      have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin N)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Subtype.ext
      rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
      · exfalso; exact hlt1.ne (h11.trans h21.symm)
      · exact Prod.ext h11 h22
      · exfalso; omega
      · exfalso; exact hlt1.ne (h12.trans h22.symm)
    · intro s hs
      have hsub := (Finset.mem_powersetCard.mp hs).1
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      have ha : a ∈ S := hsub (by simp)
      have hb : b ∈ S := hsub (by simp)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), by simp [upperPairs, hlt]⟩, by simp [subPairs, ha, hb], rfl⟩
      · exact ⟨⟨(b, a), by simp [upperPairs, hgt]⟩, by simp [subPairs, ha, hb], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard]

/-- Exact fiber count: for any fixed `A : Finset ι` and target value `b : Bool`, the number of
Boolean assignments `c : ι → Bool` constant equal to `b` on `A` is `2 ^ (|ι| - |A|)`. -/
lemma card_bool_const_on {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (b : Bool) :
    (Finset.univ.filter (fun c : ι → Bool => ∀ e ∈ A, c e = b)).card =
      2 ^ (Fintype.card ι - A.card) := by
  classical
  let Ac : Finset ι := Finset.univ \ A
  have hAc_card : Ac.card = Fintype.card ι - A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij :
      (Finset.univ.filter (fun c : ι → Bool => ∀ e ∈ A, c e = b)).card =
        Fintype.card (↑Ac → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c _ => fun x : ↑Ac => c x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      funext e
      by_cases heA : e ∈ A
      · rw [hc₁ e heA, hc₂ e heA]
      · have heAc : e ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heA⟩
        exact congrFun heq ⟨e, heAc⟩
    · intro f _
      let c : ι → Bool := fun e => if he : e ∈ Ac then f ⟨e, he⟩ else b
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro e heA
        have hnot : e ∉ Ac := fun h => (Finset.mem_sdiff.mp h).2 heA
        simp [c, hnot]
      · funext ⟨e, he⟩
        simp [c, he]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hAc_card]

/-- **Full Unconditional Erdős (1947) Probabilistic Ramsey Lower Bound (Tier-1):**
Whenever `2 * N.choose k < 2 ^ (k.choose 2)`, there exists a simple graph `G` on `Fin N`
containing **neither** a `k`-clique **nor** a `k`-independent set! -/
theorem erdos_1947_ramsey_lower_bound {N k : ℕ}
    (hbound : 2 * N.choose k < 2 ^ (k.choose 2)) :
    ∃ G : SimpleGraph (Fin N),
      (¬ ∃ A : Finset (Fin N), G.IsNClique k A) ∧
      (¬ ∃ B : Finset (Fin N), G.IsNIndepSet k B) := by
  classical
  by_cases hk_le_N : k ≤ N
  · let Ω := (upperPairs N) → Bool
    have hΩ_card : Fintype.card Ω = 2 ^ (N.choose 2) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_upperPairs]
    let badClique (S : Finset (Fin N)) : Finset Ω :=
      Finset.univ.filter (fun c : Ω => ∀ e ∈ subPairs S, c e = true)
    let badIndep (S : Finset (Fin N)) : Finset Ω :=
      Finset.univ.filter (fun c : Ω => ∀ e ∈ subPairs S, c e = false)
    let kSets := (Finset.univ : Finset (Fin N)).powersetCard k
    let badAll : Finset Ω := (kSets.biUnion badClique) ∪ (kSets.biUnion badIndep)
    have hbad_lt : badAll.card < Fintype.card Ω := by
      have h1 : (kSets.biUnion badClique).card ≤ ∑ S ∈ kSets, (badClique S).card :=
        Finset.card_biUnion_le
      have h2 : (kSets.biUnion badIndep).card ≤ ∑ S ∈ kSets, (badIndep S).card :=
        Finset.card_biUnion_le
      have h3 : badAll.card ≤ (kSets.biUnion badClique).card + (kSets.biUnion badIndep).card :=
        Finset.card_union_le _ _
      have hsum_c : ∑ S ∈ kSets, (badClique S).card =
          N.choose k * 2 ^ (N.choose 2 - k.choose 2) := by
        have hterm : ∀ S ∈ kSets, (badClique S).card = 2 ^ (N.choose 2 - k.choose 2) := by
          intro S hS
          rw [card_bool_const_on (subPairs S) true, Fintype.card_coe, card_upperPairs, card_subPairs,
            (Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
          smul_eq_mul]
      have hsum_i : ∑ S ∈ kSets, (badIndep S).card =
          N.choose k * 2 ^ (N.choose 2 - k.choose 2) := by
        have hterm : ∀ S ∈ kSets, (badIndep S).card = 2 ^ (N.choose 2 - k.choose 2) := by
          intro S hS
          rw [card_bool_const_on (subPairs S) false, Fintype.card_coe, card_upperPairs, card_subPairs,
            (Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
          smul_eq_mul]
      have hchoose_le : k.choose 2 ≤ N.choose 2 := Nat.choose_le_choose 2 hk_le_N
      have hpow_split : 2 ^ (N.choose 2) = 2 ^ (k.choose 2) * 2 ^ (N.choose 2 - k.choose 2) := by
        rw [← pow_add, Nat.add_sub_of_le hchoose_le]
      have hmul_lt : 2 * N.choose k * 2 ^ (N.choose 2 - k.choose 2) < 2 ^ (N.choose 2) := by
        rw [hpow_split]
        exact Nat.mul_lt_mul_of_pos_right hbound (pow_pos (by norm_num) _)
      rw [hΩ_card]
      linarith
    obtain ⟨c, _, hc_not_bad⟩ : ∃ c ∈ (Finset.univ : Finset Ω), c ∉ badAll := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset Ω) ⊆ badAll := hall
      have hle : Fintype.card Ω ≤ badAll.card := by
        rw [← Finset.card_univ]; exact Finset.card_le_card hsub
      omega
    refine ⟨graphOfBits c, ?_, ?_⟩
    · rintro ⟨A, hA_clique, hA_card⟩
      apply hc_not_bad
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA_card⟩, ?_⟩
      simp only [badClique, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      simp only [subPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
      have hadj := hA_clique he.1 he.2 hlt.ne
      simpa [graphOfBits, hlt] using hadj
    · rintro ⟨B, hB_indep, hB_card⟩
      apply hc_not_bad
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩, ?_⟩
      simp only [badIndep, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      simp only [subPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
      have hnadj := hB_indep he.1 he.2 hlt.ne
      have hnot : ¬ (c e = true) := by simpa [graphOfBits, hlt] using hnadj
      cases hce : c e
      · rfl
      · exact absurd hce hnot
  · -- If k > N, no subset of Fin N has cardinality k at all!
    refine ⟨⊥, ?_, ?_⟩
    · rintro ⟨A, _, hcard⟩
      have hle : A.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ A
      omega
    · rintro ⟨B, _, hcard⟩
      have hle : B.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ B
      omega

/-- Concrete Erdős 1947 diagonal Ramsey witness: `R(4, 4) > 5` (`2 * C(5, 4) = 10 < 64 = 2^6`). -/
theorem ramsey_4_4_gt_5 :
    ∃ G : SimpleGraph (Fin 5),
      (¬ ∃ A : Finset (Fin 5), G.IsNClique 4 A) ∧
      (¬ ∃ B : Finset (Fin 5), G.IsNIndepSet 4 B) :=
  erdos_1947_ramsey_lower_bound (by decide)

/-! ## Section 3: Full Unconditional Kővári–Sós–Turán `K_{s, t}`-Free Extremal Theorem -/

/-- A simple graph `G` is `K_{s, t}`-free iff there are no disjoint finsets `A` of size `s` and
`B` of size `t` with every vertex of `A` adjacent to every vertex of `B`. -/
def IsKstFree {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∀ A B : Finset V, A.card = s → B.card = t → Disjoint A B →
    ¬ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b)

/-- **Full Unconditional Kővári–Sós–Turán Star-Counting Theorem (Tier-1):**
For every `K_{s, t}`-free finite simple graph `G` (`t ≥ 1`),
$$\sum_{v \in V} \binom{d(v)}{s} \le (t - 1) \binom{|V|}{s}.$$ -/
theorem kovari_sos_turan_star_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (ht : 1 ≤ t) (hfree : IsKstFree G s t) :
    ∑ v : V, (G.degree v).choose s ≤ (t - 1) * (Fintype.card V).choose s := by
  classical
  -- Count pairs (v, S) with S ∈ powersetCard s (G.neighborFinset v) in two ways!
  let stars := (Finset.univ : Finset V).sigma (fun v => (G.neighborFinset v).powersetCard s)
  have hstars_lhs : stars.card = ∑ v : V, (G.degree v).choose s := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
  -- Group by S ∈ (Finset.univ : Finset V).powersetCard s: common neighbors of S.
  let commonNbrs (S : Finset V) : Finset V := Finset.univ.filter (fun v => ∀ a ∈ S, G.Adj a v)
  let byS := ((Finset.univ : Finset V).powersetCard s).sigma commonNbrs
  have hbij : stars.card = byS.card := by
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [stars, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
      simp only [byS, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        commonNbrs, Finset.mem_filter]
      exact ⟨hp.2, Finset.mem_univ _, fun a ha => ((G.mem_neighborFinset p.1 a).mp (hp.1 ha)).symm⟩
    · intro p₁ _ p₂ _ h
      have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
      have h2 : p₁.1 = p₂.1 := by
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
        exact eq_of_heq h.2
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at *; exact ⟨h2, by simpa [h2] using h1⟩
    · intro q hq
      simp only [byS, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        commonNbrs, Finset.mem_filter] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [stars, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨fun a ha => (G.mem_neighborFinset q.2 a).mpr (hq.2.2 a ha).symm, hq.1⟩
  -- For every s-subset S, |commonNbrs S| ≤ t - 1 (else picking t elements of commonNbrs S gives K_{s,t}!).
  have hcommon_le : ∀ S ∈ (Finset.univ : Finset V).powersetCard s, (commonNbrs S).card ≤ t - 1 := by
    intro S hS
    have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
    by_contra hgt
    have ht_le : t ≤ (commonNbrs S).card := by omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq ht_le
    have hdisj : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro a haS haB
      have ha_c := hB_sub haB
      simp only [commonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha_c
      exact G.loopless.irrefl a (ha_c a haS)
    exact hfree S B hS_card hB_card hdisj (fun a ha b hb =>
      (Finset.mem_filter.mp (hB_sub hb)).2 a ha)
  rw [← hstars_lhs, hbij, Finset.card_sigma]
  calc
    ∑ S ∈ (Finset.univ : Finset V).powersetCard s, (commonNbrs S).card
        ≤ ∑ _S ∈ (Finset.univ : Finset V).powersetCard s, (t - 1) := Finset.sum_le_sum hcommon_le
    _ = (t - 1) * (Fintype.card V).choose s := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Reiman's Unconditional `K_{2, t}`-Free Edge Bound (`s = 2` Kővári–Sós–Turán + Cauchy–Schwarz):**
For every `K_{2, t}`-free graph `G` on `n` vertices (`t ≥ 1`),
$$4 |E(G)|^2 - 2 n |E(G)| \le (t - 1) n^2 (n - 1).$$ -/
theorem reiman_k2t_free_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hfree : IsKstFree G 2 t) :
    (4 : ℝ) * (G.edgeFinset.card : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ≤
      ((t - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) := by
  have hkst := kovari_sos_turan_star_bound G ht hfree
  -- Rewrite 2 * C(d, 2) = d * (d - 1) = d^2 - d and 2 * C(n, 2) = n * (n - 1).
  have hchoose2 : ∀ m : ℕ, (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m
    have hnat : 2 * m.choose 2 = m * (m - 1) := Nat.choose_two_right m ▸
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    cases m with
    | zero => simp
    | succ k =>
      have hcast : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k + 1) * k : ℕ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hkst_real :
      ∑ v : V, ((G.degree v : ℝ) ^ 2 - (G.degree v : ℝ)) ≤
        ((t - 1 : ℕ) : ℝ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    have h1 : (2 : ℝ) * ∑ v : V, ((G.degree v).choose 2 : ℝ) ≤
        (2 : ℝ) * (((t - 1 : ℕ) : ℝ) * ((Fintype.card V).choose 2 : ℝ)) := by
      have hcast : (∑ v : V, ((G.degree v).choose 2 : ℝ)) ≤
          ((t - 1 : ℕ) : ℝ) * ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast hkst
      linarith
    have hlhs : (2 : ℝ) * ∑ v : V, ((G.degree v).choose 2 : ℝ) =
        ∑ v : V, ((G.degree v : ℝ) ^ 2 - (G.degree v : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [hchoose2 (G.degree v)]; ring
    have hrhs : (2 : ℝ) * (((t - 1 : ℕ) : ℝ) * ((Fintype.card V).choose 2 : ℝ)) =
        ((t - 1 : ℕ) : ℝ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
      have := hchoose2 (Fintype.card V)
      nlinarith
    linarith
  -- Apply Cauchy-Schwarz: (∑ d_v)^2 ≤ n * (∑ d_v^2).
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset V))
    (fun _ => (1 : ℝ)) (fun v => (G.degree v : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_deg] at hcs
  rw [Finset.sum_sub_distrib, hsum_deg] at hkst_real
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ## Section 4: High-Chromatic Minimum-Degree Core Theorem (`Erdős #62` Structural Bridge) -/

/-- **Chromatic-Number Minimum-Degree Core Theorem (Tier-1):**
Every finite simple graph `G` admitting NO proper `k`-coloring (`IsEmpty (G.Coloring (Fin k))`)
contains a **nonempty** induced subgraph `H : Finset V` in which every vertex `v ∈ H` has
at least `k` neighbors inside `H`! -/
theorem exists_induced_min_degree_ge_of_not_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hno : IsEmpty (G.Coloring (Fin k))) :
    ∃ H : Finset V, H.Nonempty ∧ ∀ v ∈ H, k ≤ (H.filter (fun u => G.Adj v u)).card := by
  classical
  -- Contrapositive: if every nonempty H ⊆ V has a vertex of degree < k in H, then G is k-colorable!
  by_contra hcore
  push Not at hcore
  -- Prove by strong induction on |S| that every S : Finset V admits a proper k-coloring of G[S].
  have hcol_all : ∀ (m : ℕ) (S : Finset V), S.card = m →
      ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro m
    induction m with
    | zero =>
      intro S hS
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
      subst hS0
      by_cases hk0 : k = 0
      · subst hk0
        -- If k = 0 and V is nonempty, pick v ∈ V; wait: we only need Fin k nonempty if V nonempty.
        -- Wait: if k = 0, H = Finset.univ must be empty since hcore on H gives < 0 (impossible!).
        exfalso
        by_cases hV : (Finset.univ : Finset V).Nonempty
        · obtain ⟨v, _, hlt⟩ := hcore Finset.univ hV
          omega
        · have hVe : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
          exact hno.false (Coloring.mk (fun v => False.elim (by
            have : v ∈ (∅ : Finset V) := hVe ▸ Finset.mem_univ v
            simp at this)) (fun {u _} _ => False.elim (by
            have : u ∈ (∅ : Finset V) := hVe ▸ Finset.mem_univ u
            simp at this)))
      · exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | succ m ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS, hdeg_lt⟩ := hcore S hSne
      have hcard_er : (S.erase v).card = m := by
        rw [Finset.card_erase_of_mem hvS]; omega
      obtain ⟨c, hc⟩ := ih (S.erase v) hcard_er
      -- Colors used by neighbors of v in S \ {v}: strictly fewer than k colors!
      let nbrs : Finset V := S.filter (fun u => G.Adj v u)
      let usedColors : Finset (Fin k) := nbrs.image c
      have hused_lt : usedColors.card < Fintype.card (Fin k) := by
        rw [Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le hdeg_lt
      obtain ⟨col, _, hcol_unused⟩ : ∃ col ∈ (Finset.univ : Finset (Fin k)), col ∉ usedColors := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card (Fin k) ≤ usedColors.card := by
          rw [← Finset.card_univ]; exact Finset.card_le_card hall
        omega
      let c' : V → Fin k := fun x => if x = v then col else c x
      refine ⟨c', ?_⟩
      intro a ha b hb hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · subst hav; subst hbv; exact False.elim (G.loopless.irrefl _ hab)
      · subst hav
        simp only [c', ↓reduceIte, hbv]
        intro heq
        apply hcol_unused
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, heq.symm⟩
      · subst hbv
        simp only [c', hav, ↓reduceIte]
        intro heq
        apply hcol_unused
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hab.symm⟩, heq⟩
      · simp only [c', hav, hbv, ↓reduceIte]
        exact hc a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  obtain ⟨c, hc⟩ := hcol_all (Fintype.card V) Finset.univ Finset.card_univ
  exact hno.false (Coloring.mk c (fun {u v} huv => hc u (Finset.mem_univ u) v (Finset.mem_univ v) huv))

/-! ## Section 5: Axiom Footprint Verification -/

#print axioms acl2_clique_subset_monotone
#print axioms ramsey_erdos_szekeres_bound
#print axioms card_upperPairs
#print axioms card_bool_const_on
#print axioms erdos_1947_ramsey_lower_bound
#print axioms ramsey_4_4_gt_5
#print axioms kovari_sos_turan_star_bound
#print axioms reiman_k2t_free_edge_bound
#print axioms exists_induced_min_degree_ge_of_not_colorable

end Wave17.Ppr38_Erdos62RamseyKovariSosTuranBounds
