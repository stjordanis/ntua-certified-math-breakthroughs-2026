import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Spectral Invariants, Four Infinite Spectrum-Determined Families, Complete Small-Order Classification (`n ≤ 4`), and Sharp `n ≥ 5` Non-DS Threshold for the van Dam--Haemers Conjecture

This module develops a machine-checked structural, spectral, and infinite-family theory for the open
van Dam--Haemers conjecture formalized in
`FormalConjectures/Arxiv/2309.09788/VanDamHaemersConjecture.lean`
(`Arxiv.«2309.09788».van_dam_haemers_conjecture`), originating in:
* E. R. van Dam and W. H. Haemers, *Which graphs are determined by their spectrum?*, Linear Algebra
  Appl. **373** (2003), 241--272.
* E. R. van Dam and W. H. Haemers, *Developments on spectral characterizations of graphs*, Discrete
  Math. **309** (2009), 576--586.
* L. Collatz and U. Sinogowitz, *Spektren endlicher Grafen*, Abh. Math. Sem. Univ. Hamburg **21**
  (1957), 63--77 (introducing the `n = 5` cospectral pair `K₁,₄` and `C₄ ⊔ K₁`).
* W. Wang and C.-X. Xu, *A sufficient condition for a family of graphs being determined by their
  generalized spectra*, J. Combin. Theory Ser. B **96** (2006), 632--643 (and `arXiv:2108.01888`).
* I. Koval and M. Kwan, *Exponentially many graphs are determined by their spectrum*, Invent. Math.
  (2024 / `arXiv:2309.09788`), Conjecture 1.2.

*Ecosystem & Prior-Art Context (`R70-F1`):* While `FormalConjectures/Arxiv/2309.09788`
(`van_dam_haemers_conjecture` and `determinedSpectra`) has zero prior third-party Lean 4
formalizations, general spectral-determination and cospectrality theory on `SimpleGraph V` has been
independently developed in `TauCetiProject/TauCeti` (`SpectralDetermination.lean`),
`google-deepmind/formal-papers` (`GeneralizedCospectral.lean`, including `⊥`, `⊤`, and the
`Fin 1 ⊕ Fin 4` Saltire pair `K₁,₄` vs `C₄ ⊕g K₁`; `CollatzSinogowitz.lean`; `arxiv_2506_06934`;
`arxiv_2609_25957`), `AxiomMath/CFSG-applications` (`VanDamHaemersGD12.lean`), and
`lefttosolve2/open-math-agents` (`arxiv-2108.01888`, labeled Haemers conjecture & Wang--Xu
controllability reduction). Here we work directly on the verbatim `FormalConjectures` `Fin n`
integer definitions with Mathlib-only imports and establish the `(n - 3)`-rd triangle-count minor
formula, the `singleEdgeGraph` and `(singleEdgeGraph)ᶜ` infinite families, the complete `n ≤ 4`
classification (`Fin 4` separated by `(|E|, |K₃|, det A)`), the exact `determinedSpectra` sequence
`1, 1, 2, 4, 11`, and the sharp universal order threshold `(∃ G : SimpleGraph (Fin n),
¬ IsDeterminedBySpectrum G) ↔ 5 ≤ n`.

A finite simple graph `G` on `Fin n` is *determined by its adjacency spectrum*
(`IsDeterminedBySpectrum G`) if every graph `H` on `Fin n` having the same integer characteristic
polynomial `adjacencyPolynomial G = (G.adjMatrix ℤ).charpoly` is isomorphic to `G`. The van
Dam--Haemers conjecture asserts that the ratio of `(determinedSpectra n).ncard` to the asymptotic
unlabeled graph count `2^(n.choose 2) / n!` tends to `1` as `n → ∞`.

## Epistemic Classification (Tier 2 Structural & Infinite-Family Theory; General Conjecture Open)

The asymptotic van Dam--Haemers conjecture `van_dam_haemers_conjecture` as `n → ∞` remains strictly
open. Using pure kernel deductions in Lean `4.33.1`, we establish `19` public theorems:

1. **Verbatim Definitional Alignment (`vanDamHaemersConjecture_statement_align`):**
   Exact `rfl` alignment with the upstream open conjecture statement on `main`.
2. **Degree, Monicity & Graph-Isomorphism Invariance (`adjacencyPolynomial_monic_and_natDegree`,
   `adjacencyPolynomial_eq_of_iso`, `isDeterminedBySpectrum_of_iso`):**
   Proves monicity, degree `n`, and invariance of both `adjacencyPolynomial` and
   `IsDeterminedBySpectrum` under `SimpleGraph.Iso`.
3. **Exact Top-Four Spectral Coefficient Formulas & Cospectral Invariants
   (`adjacencyPolynomial_coeff_sub_one`, `adjacencyPolynomial_coeff_sub_two`,
   `edgeFinset_card_eq_of_adjacencyPolynomial_eq`, `adjacencyPolynomial_coeff_sub_three`,
   `cliqueFinset_three_card_eq_of_adjacencyPolynomial_eq`):**
   Proves `c_{n-1} = 0`, `c_{n-2} = -|E(G)|` (`n ≥ 2`), and `c_{n-3} = -2 · |K₃(G)|` (`n ≥ 3`) via
   principal minor expansions of `G.adjMatrix ℤ`, deducing universal edge-count and triangle-count
   invariance for cospectral graphs across all `n ∈ ℕ`.
4. **Four Infinite Families of Spectrum-Determined Graphs (`isDeterminedBySpectrum_bot`,
   `isDeterminedBySpectrum_top`, `isDeterminedBySpectrum_singleEdge`,
   `isDeterminedBySpectrum_compl_singleEdge`):**
   Proves that all edgeless graphs `⊥`, all complete graphs `⊤`, all single-edge graphs
   `K₂ ⊔ K̄_{n-2}`, and all co-single-edge graphs `K_n - e` are determined by their spectrum for
   every `n ∈ ℕ`.
5. **Complete Small-Order Resolution (`n ≤ 4`), Exact `determinedSpectra` Counts (`1, 1, 2, 4, 11`),
   and Uniform Lower Bound (`isDeterminedBySpectrum_of_le_three`,
   `isDeterminedBySpectrum_fin_four`, `determinedSpectra_ncard_small`,
   `determinedSpectra_finite_and_four_le_ncard`):**
   Proves that *every* simple graph on `n ≤ 4` vertices is determined by its adjacency spectrum,
   computes `(determinedSpectra n).ncard` for `n = 0, 1, 2, 3, 4` as `1, 1, 2, 4, 11`, and proves
   finiteness and `4 ≤ (determinedSpectra n).ncard` for every `n ≥ 3`.
6. **Collatz--Sinogowitz Saltire Counterexample at `n = 5` & Universal Sharp Threshold `5 ≤ n`
   (`saltire_cospectral_nonisomorphic_fin_five`, `exists_not_isDeterminedBySpectrum_iff`):**
   Proves `adjacencyPolynomial K₁,₄ = X⁵ - 4 X³ = adjacencyPolynomial (C₄ ⊔ K₁)` and
   `¬ Nonempty (K₁,₄ ≃g C₄ ⊔ K₁)` without determinant blowup via repeated-row and zero-row
   principal minor annihilation, then lifts the pair via block-diagonal isolated-vertex padding to
   prove the exact universal equivalence `(∃ G : SimpleGraph (Fin n), ¬ IsDeterminedBySpectrum G) ↔
   5 ≤ n` for all `n ∈ ℕ`.
-/

namespace Arxiv.«2309.09788».Track12

section VerbatimDefinitions

open scoped Classical in
/-- The characteristic polynomial of the adjacency matrix over the integers.
Verbatim from `FormalConjectures/Arxiv/2309.09788/VanDamHaemersConjecture.lean`. -/
noncomputable def adjacencyPolynomial {n : Nat} (G : SimpleGraph (Fin n)) : Polynomial Int :=
  (G.adjMatrix Int).charpoly

/-- Every graph on the same vertex type with the same adjacency spectrum is isomorphic to
the given graph.
Verbatim from `FormalConjectures/Arxiv/2309.09788/VanDamHaemersConjecture.lean`. -/
def IsDeterminedBySpectrum {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ H : SimpleGraph (Fin n),
    adjacencyPolynomial G = adjacencyPolynomial H → Nonempty (SimpleGraph.Iso G H)

/-- The adjacency spectra of graphs on `n` vertices that are determined by their spectra.
Verbatim from `FormalConjectures/Arxiv/2309.09788/VanDamHaemersConjecture.lean`. -/
noncomputable def determinedSpectra (n : Nat) : Set (Polynomial Int) :=
  Set.image adjacencyPolynomial {G : SimpleGraph (Fin n) | IsDeterminedBySpectrum G}

/-- Exact statement of the van Dam--Haemers conjecture from
`FormalConjectures/Arxiv/2309.09788/VanDamHaemersConjecture.lean`. -/
def VanDamHaemersConjecture : Prop :=
  Filter.Tendsto (fun n : ℕ =>
    ((determinedSpectra n).ncard : ℝ) / ((2 : ℝ) ^ (Nat.choose n 2) / (Nat.factorial n : ℝ)))
    Filter.atTop (nhds (1 : ℝ))

/-- Exact definitional alignment with the upstream open conjecture statement in
`FormalConjectures/Arxiv/2309.09788/VanDamHaemersConjecture.lean`. -/
theorem vanDamHaemersConjecture_statement_align :
    VanDamHaemersConjecture ↔
      Filter.Tendsto (fun n : ℕ =>
        ((determinedSpectra n).ncard : ℝ) / ((2 : ℝ) ^ (Nat.choose n 2) / (Nat.factorial n : ℝ)))
        Filter.atTop (nhds (1 : ℝ)) :=
  Iff.rfl

end VerbatimDefinitions

section BasicInvarianceAndSpectralCoefficients

private def adjMatrixWith {n : ℕ} (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj) :
    Matrix (Fin n) (Fin n) ℤ :=
  letI : DecidableRel G.Adj := d
  G.adjMatrix ℤ

private lemma adjMatrixWith_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (d₁ d₂ : DecidableRel G.Adj) :
    adjMatrixWith G d₁ = adjMatrixWith G d₂ := by
  ext i j
  dsimp [adjMatrixWith]
  by_cases h : G.Adj i j <;> simp [h]

private def cliqueFinset3With {n : ℕ} (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj) :
    Finset (Finset (Fin n)) :=
  letI : DecidableRel G.Adj := d
  G.cliqueFinset 3

private lemma cliqueFinset3With_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (d₁ d₂ : DecidableRel G.Adj) :
    cliqueFinset3With G d₁ = cliqueFinset3With G d₂ := by
  ext s
  have h1 : s ∈ cliqueFinset3With G d₁ ↔ G.IsNClique 3 s :=
    @SimpleGraph.mem_cliqueFinset_iff (Fin n) G _ _ d₁ 3 s
  have h2 : s ∈ cliqueFinset3With G d₂ ↔ G.IsNClique 3 s :=
    @SimpleGraph.mem_cliqueFinset_iff (Fin n) G _ _ d₂ 3 s
  exact h1.trans h2.symm

private lemma edgeFinset_card_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private lemma ne_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : s(a, b) ∈ G.edgeSet) : a ≠ b := by
  have hadj : G.Adj a b := h
  exact hadj.ne

/-- For every `n : ℕ` and `G : SimpleGraph (Fin n)`, `adjacencyPolynomial G` is monic of degree `n`. -/
theorem adjacencyPolynomial_monic_and_natDegree {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjacencyPolynomial G).Monic ∧ (adjacencyPolynomial G).natDegree = n := by
  classical
  unfold adjacencyPolynomial
  exact ⟨Matrix.charpoly_monic _, by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]⟩

/-- Isomorphic graphs on `Fin n` have identical integer adjacency characteristic polynomials. -/
theorem adjacencyPolynomial_eq_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Nonempty (SimpleGraph.Iso G H)) :
    adjacencyPolynomial G = adjacencyPolynomial H := by
  classical
  rcases h with ⟨f⟩
  unfold adjacencyPolynomial
  have hre : (G.adjMatrix ℤ).reindex f.toEquiv f.toEquiv = H.adjMatrix ℤ :=
    f.reindex_adjMatrix ℤ
  rw [← hre, Matrix.charpoly_reindex]

/-- Being determined by the adjacency spectrum is invariant under graph isomorphism. -/
theorem isDeterminedBySpectrum_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Nonempty (SimpleGraph.Iso G H)) (hG : IsDeterminedBySpectrum G) :
    IsDeterminedBySpectrum H := by
  rcases h with ⟨f⟩
  intro K hHK
  have hGK : adjacencyPolynomial G = adjacencyPolynomial K :=
    (adjacencyPolynomial_eq_of_iso ⟨f⟩).trans hHK
  rcases hG K hGK with ⟨g⟩
  exact ⟨f.symm.trans g⟩

/-- The `(n - 1)`-st coefficient of `adjacencyPolynomial G` vanishes for every `n ≥ 1` (zero trace). -/
theorem adjacencyPolynomial_coeff_sub_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (adjacencyPolynomial G).coeff (n - 1) = 0 := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  unfold adjacencyPolynomial
  have htr := Matrix.trace_eq_neg_charpoly_coeff (G.adjMatrix ℤ)
  rw [SimpleGraph.trace_adjMatrix, Fintype.card_fin] at htr
  omega

private noncomputable def pairFinEquiv {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Fin 2 ≃ ({u, v} : Finset (Fin n)) :=
  Equiv.ofBijective
    (fun i : Fin 2 =>
      if i = 0 then ⟨u, Finset.mem_insert_self u {v}⟩
      else ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (huv (congr_arg Subtype.val hij)).elim
        · exact (huv (congr_arg Subtype.val hij).symm).elim
        · rfl
      · rw [Fintype.card_fin, Fintype.card_coe, Finset.card_pair huv])

private noncomputable def tripleFinEquiv {n : ℕ} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Fin 3 ≃ ({u, v, w} : Finset (Fin n)) :=
  Equiv.ofBijective
    (fun i : Fin 3 =>
      if i = 0 then ⟨u, by simp⟩
      else if i = 1 then ⟨v, by simp⟩
      else ⟨w, by simp⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · have hu_not : u ∉ ({v, w} : Finset (Fin n)) := by simp [huv, huw]
        rw [Fintype.card_fin, Fintype.card_coe, Finset.card_insert_of_notMem hu_not,
          Finset.card_pair hvw])

open scoped Classical in
/-- Exact `(n - 2)`-nd spectral coefficient theorem: for every `n ≥ 2` and every simple graph `G`
on `Fin n`, `(adjacencyPolynomial G).coeff (n - 2) = - (G.edgeFinset.card : ℤ)`. -/
theorem adjacencyPolynomial_coeff_sub_two {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    (adjacencyPolynomial G).coeff (n - 2) = - (G.edgeFinset.card : ℤ) := by
  unfold adjacencyPolynomial
  let A : Matrix (Fin n) (Fin n) ℤ := G.adjMatrix ℤ
  have hk : 2 ≤ Fintype.card (Fin n) := by simpa [Fintype.card_fin] using hn
  have hmin := Matrix.charpoly_coeff_eq_sum_minors A 2 hk
  rw [Fintype.card_fin] at hmin
  rw [hmin]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det =
        if G.IsClique (s : Set (Fin n)) then (-1 : ℤ) else 0 := by
    intro s hs
    have hscard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hscard
    let e := pairFinEquiv huv
    rw [← Matrix.det_submatrix_equiv_self e]
    rw [Matrix.det_fin_two]
    have he0 : ((e 0 : ({u, v} : Finset (Fin n))) : Fin n) = u := rfl
    have he1 : ((e 1 : ({u, v} : Finset (Fin n))) : Fin n) = v := rfl
    simp only [Matrix.submatrix_apply, he0, he1, A,
      SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, mul_zero, zero_sub]
    have hcomm : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
    have hcliq : G.IsClique (({u, v} : Finset (Fin n)) : Set (Fin n)) ↔ G.Adj u v := by
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
      exact ⟨fun h => h huv, fun h _ => h⟩
    by_cases hadj : G.Adj u v
    · have hvu : G.Adj v u := hcomm.mpr hadj
      rw [if_pos hadj, if_pos hvu, if_pos (hcliq.mpr hadj)]
      norm_num
    · have hvu : ¬ G.Adj v u := fun h => hadj (hcomm.mp h)
      have hncliq : ¬ G.IsClique (({u, v} : Finset (Fin n)) : Set (Fin n)) :=
        fun h => hadj (hcliq.mp h)
      rw [if_neg hadj, if_neg hvu, if_neg hncliq]
      norm_num
  rw [Finset.sum_congr rfl hterm]
  let S₂ : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun s : Finset (Fin n) => G.IsClique (s : Set (Fin n)))
  have hsum_eq :
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        if G.IsClique (s : Set (Fin n)) then (-1 : ℤ) else 0) = - (S₂.card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hbij : G.edgeFinset.card = S₂.card := by
    refine Finset.card_bij (fun (e : Sym2 (Fin n)) _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
        rw [Sym2.toFinset_mk_eq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · exact Finset.card_pair hab.ne
        · rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
          exact fun _ => hab
    · intro e₁ he₁ e₂ he₂ hEq
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have hab : a ≠ b := ne_of_mem_edgeSet (G.mem_edgeFinset.mp he₁)
          have _hcd : c ≠ d := ne_of_mem_edgeSet (G.mem_edgeFinset.mp he₂)
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
          have ha : a ∈ ({c, d} : Finset (Fin n)) := by
            rw [← hEq]
            exact Finset.mem_insert_self a {b}
          have hb : b ∈ ({c, d} : Finset (Fin n)) := by
            rw [← hEq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rw [Sym2.eq_iff]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab rfl).elim
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hspow, hscliq⟩
      obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hspow).2
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at hscliq
      have hab : G.Adj a b := hscliq hab_ne
      exact ⟨s(a, b), G.mem_edgeFinset.mpr hab, Sym2.toFinset_mk_eq⟩
  rw [hsum_eq, ← hbij]
  ring

open scoped Classical in
/-- Cospectral graphs on `Fin n` have equal edge counts for every `n : ℕ`. -/
theorem edgeFinset_card_eq_of_adjacencyPolynomial_eq {n : ℕ}
    {G H : SimpleGraph (Fin n)} (h : adjacencyPolynomial G = adjacencyPolynomial H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  by_cases hn : 2 ≤ n
  · have hG := adjacencyPolynomial_coeff_sub_two hn G
    have hH := adjacencyPolynomial_coeff_sub_two hn H
    rw [h] at hG
    omega
  · have hGH : G = H := by
      ext i j
      have hij : i = j := by omega
      subst hij
      simp
    rw [hGH]

open scoped Classical in
/-- Exact `(n - 3)`-rd spectral coefficient theorem: for every `n ≥ 3` and every simple graph `G`
on `Fin n`, `(adjacencyPolynomial G).coeff (n - 3) = - 2 * ((G.cliqueFinset 3).card : ℤ)`. -/
theorem adjacencyPolynomial_coeff_sub_three {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) :
    (adjacencyPolynomial G).coeff (n - 3) = - 2 * ((G.cliqueFinset 3).card : ℤ) := by
  unfold adjacencyPolynomial
  let A : Matrix (Fin n) (Fin n) ℤ := G.adjMatrix ℤ
  have hk : 3 ≤ Fintype.card (Fin n) := by simpa [Fintype.card_fin] using hn
  have hmin := Matrix.charpoly_coeff_eq_sum_minors A 3 hk
  rw [Fintype.card_fin] at hmin
  rw [hmin]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
      (A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det =
        if s ∈ G.cliqueFinset 3 then (2 : ℤ) else 0 := by
    intro s hs
    have hscard : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hscard
    let e := tripleFinEquiv huv huw hvw
    rw [← Matrix.det_submatrix_equiv_self e]
    rw [Matrix.det_fin_three]
    have he0 : ((e 0 : ({u, v, w} : Finset (Fin n))) : Fin n) = u := rfl
    have he1 : ((e 1 : ({u, v, w} : Finset (Fin n))) : Fin n) = v := rfl
    have he2 : ((e 2 : ({u, v, w} : Finset (Fin n))) : Fin n) = w := rfl
    simp only [Matrix.submatrix_apply, he0, he1, he2, A,
      SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, zero_mul, mul_zero, sub_zero,
      zero_add]
    have hmem_iff : ({u, v, w} : Finset (Fin n)) ∈ G.cliqueFinset 3 ↔
        G.Adj u v ∧ G.Adj u w ∧ G.Adj v w :=
      SimpleGraph.mem_cliqueFinset_iff.trans SimpleGraph.is3Clique_triple_iff
    have hvu : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
    have hwu : G.Adj w u ↔ G.Adj u w := G.adj_comm w u
    have hwv : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u w <;> by_cases h3 : G.Adj v w
    · rw [if_pos (hmem_iff.mpr ⟨h1, h2, h3⟩)]
      simp [h1, h2, h3, hvu, hwu, hwv]
    all_goals
      have hnmem : ({u, v, w} : Finset (Fin n)) ∉ G.cliqueFinset 3 := by
        rw [hmem_iff]
        tauto
      rw [if_neg hnmem]
      simp [h1, h2, h3, hvu, hwu, hwv]
  rw [Finset.sum_congr rfl hterm]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun s => s ∈ G.cliqueFinset 3) =
        G.cliqueFinset 3 := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      SimpleGraph.mem_cliqueFinset_iff]
    exact ⟨fun h => h.2, fun h => ⟨h.card_eq, h⟩⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  ring

open scoped Classical in
/-- Cospectral graphs on `Fin n` have equal triangle counts `(cliqueFinset 3).card` for all `n : ℕ`. -/
theorem cliqueFinset_three_card_eq_of_adjacencyPolynomial_eq {n : ℕ}
    {G H : SimpleGraph (Fin n)} (h : adjacencyPolynomial G = adjacencyPolynomial H) :
    (G.cliqueFinset 3).card = (H.cliqueFinset 3).card := by
  by_cases hn : 3 ≤ n
  · have hG := adjacencyPolynomial_coeff_sub_three hn G
    have hH := adjacencyPolynomial_coeff_sub_three hn H
    rw [h] at hG
    omega
  · have hG0 : G.cliqueFinset 3 = ∅ := by
      rw [SimpleGraph.cliqueFinset_eq_empty_iff]
      exact SimpleGraph.cliqueFree_of_card_lt (by simpa [Fintype.card_fin] using Nat.lt_of_not_ge hn)
    have hH0 : H.cliqueFinset 3 = ∅ := by
      rw [SimpleGraph.cliqueFinset_eq_empty_iff]
      exact SimpleGraph.cliqueFree_of_card_lt (by simpa [Fintype.card_fin] using Nat.lt_of_not_ge hn)
    rw [hG0, hH0]

end BasicInvarianceAndSpectralCoefficients

section FourInfiniteDSFamilies

private lemma edgeSet_ncard_eq_of_adjacencyPolynomial_eq {n : ℕ}
    {G H : SimpleGraph (Fin n)} (h : adjacencyPolynomial G = adjacencyPolynomial H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  rw [← edgeFinset_card_eq_ncard G, ← edgeFinset_card_eq_ncard H]
  exact edgeFinset_card_eq_of_adjacencyPolynomial_eq h

private lemma edgeSet_ncard_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [← edgeFinset_card_eq_ncard (⊤ : SimpleGraph (Fin n)),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma edgeSet_ncard_bot (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).edgeSet.ncard = 0 := by
  rw [SimpleGraph.edgeSet_bot, Set.ncard_empty]

private lemma edgeSet_ncard_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  rw [← edgeSet_ncard_top n]
  exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le_top)

private lemma edgeSet_add_compl_ncard {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = n.choose 2 := by
  have hdisj : Disjoint G.edgeSet Gᶜ.edgeSet :=
    SimpleGraph.disjoint_edgeSet.mpr disjoint_compl_right
  have hunion : G.edgeSet ∪ Gᶜ.edgeSet = (⊤ : SimpleGraph (Fin n)).edgeSet := by
    rw [← SimpleGraph.edgeSet_sup, sup_compl_eq_top]
  rw [← Set.ncard_union_eq hdisj, hunion, edgeSet_ncard_top]

/-- Infinite spectrum-determined family 1: for every `n : ℕ`, the edgeless graph `⊥` on `Fin n`
has `adjacencyPolynomial ⊥ = X ^ n` and satisfies `IsDeterminedBySpectrum ⊥`. -/
theorem isDeterminedBySpectrum_bot (n : ℕ) :
    adjacencyPolynomial (⊥ : SimpleGraph (Fin n)) = Polynomial.X ^ n ∧
      IsDeterminedBySpectrum (⊥ : SimpleGraph (Fin n)) := by
  have hpoly : adjacencyPolynomial (⊥ : SimpleGraph (Fin n)) = Polynomial.X ^ n := by
    unfold adjacencyPolynomial
    have h0 : adjMatrixWith (⊥ : SimpleGraph (Fin n)) (Classical.decRel _) = 0 := by
      ext i j
      simp [adjMatrixWith]
    change (adjMatrixWith (⊥ : SimpleGraph (Fin n)) (Classical.decRel _)).charpoly =
      Polynomial.X ^ n
    rw [h0, Matrix.charpoly_zero, Fintype.card_fin]
  refine ⟨hpoly, ?_⟩
  intro H hEq
  have hcard := edgeSet_ncard_eq_of_adjacencyPolynomial_eq hEq
  rw [edgeSet_ncard_bot] at hcard
  have hH_empty : H.edgeSet = ∅ := (Set.ncard_eq_zero).mp hcard.symm
  have hH_bot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp hH_empty
  subst hH_bot
  exact ⟨SimpleGraph.Iso.refl⟩

/-- Infinite spectrum-determined family 2: for every `n : ℕ`, the complete graph `⊤` (`K_n`) on
`Fin n` satisfies `IsDeterminedBySpectrum ⊤`. -/
theorem isDeterminedBySpectrum_top (n : ℕ) :
    IsDeterminedBySpectrum (⊤ : SimpleGraph (Fin n)) := by
  intro H hEq
  have hcard := edgeSet_ncard_eq_of_adjacencyPolynomial_eq hEq
  have hsub : H.edgeSet ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet :=
    SimpleGraph.edgeSet_mono le_top
  have hsetEq : H.edgeSet = (⊤ : SimpleGraph (Fin n)).edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by omega)
  have hH_top : H = ⊤ := SimpleGraph.edgeSet_inj.mp hsetEq
  subst hH_top
  exact ⟨SimpleGraph.Iso.refl⟩

/-- The single-edge simple graph on `Fin n` having unique undirected edge `{u, v}` (edgeless when
`u = v`). -/
def singleEdgeGraph {n : ℕ} (u v : Fin n) : SimpleGraph (Fin n) where
  Adj x y := ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.1.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩), h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private lemma singleEdgeGraph_edgeSet {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (singleEdgeGraph u v).edgeSet = {s(u, v)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    change (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y) ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    constructor
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩

private lemma exists_eq_singleEdgeGraph_of_ncard_eq_one {n : ℕ} {H : SimpleGraph (Fin n)}
    (h1 : H.edgeSet.ncard = 1) :
    ∃ a b : Fin n, a ≠ b ∧ H = singleEdgeGraph a b := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
  induction e using Sym2.ind with
  | _ a b =>
    have hmem : s(a, b) ∈ H.edgeSet := by rw [he]; exact Set.mem_singleton _
    have hab : a ≠ b := ne_of_mem_edgeSet hmem
    refine ⟨a, b, hab, ?_⟩
    apply SimpleGraph.edgeSet_inj.mp
    rw [he, singleEdgeGraph_edgeSet hab]

private def pairAlignPerm {n : ℕ} (u v a b : Fin n) :
    Equiv.Perm (Fin n) :=
  (Equiv.swap u a).trans (Equiv.swap (Equiv.swap u a v) b)

private lemma pairAlignPerm_apply_first {n : ℕ} {u v a b : Fin n}
    (huv : u ≠ v) (hab : a ≠ b) :
    pairAlignPerm u v a b u = a := by
  dsimp [pairAlignPerm]
  rw [Equiv.swap_apply_left]
  have hva : Equiv.swap u a v ≠ a := by
    intro hEq
    have hvu : v = u := (Equiv.swap u a).injective (hEq.trans (Equiv.swap_apply_left u a).symm)
    exact huv hvu.symm
  exact Equiv.swap_apply_of_ne_of_ne hva.symm hab

private lemma pairAlignPerm_apply_second {n : ℕ} (u v a b : Fin n) :
    pairAlignPerm u v a b v = b := by
  dsimp [pairAlignPerm]
  exact Equiv.swap_apply_left _ b

private def singleEdgeGraphIso {n : ℕ} {u v a b : Fin n} (huv : u ≠ v) (hab : a ≠ b) :
    SimpleGraph.Iso (singleEdgeGraph u v) (singleEdgeGraph a b) where
  toEquiv := pairAlignPerm u v a b
  map_rel_iff' := by
    intro x y
    let π := pairAlignPerm u v a b
    have hπu : π u = a := pairAlignPerm_apply_first huv hab
    have hπv : π v = b := pairAlignPerm_apply_second u v a b
    change (((π x = a ∧ π y = b) ∨ (π x = b ∧ π y = a)) ∧ π x ≠ π y) ↔
      (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y)
    rw [← hπu, ← hπv]
    simp only [π.injective.eq_iff, ne_eq]

private def complIso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : SimpleGraph.Iso G₁ G₂) :
    SimpleGraph.Iso G₁ᶜ G₂ᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro x y
    change G₂ᶜ.Adj (φ x) (φ y) ↔ G₁ᶜ.Adj x y
    simp only [SimpleGraph.compl_adj, ne_eq, φ.injective.eq_iff]
    exact and_congr_right fun _ => not_congr φ.map_rel_iff

/-- Infinite spectrum-determined family 3: for every `n : ℕ` and every pair of distinct vertices
`u ≠ v` in `Fin n`, `singleEdgeGraph u v` (`K₂ ⊔ K̄_{n-2}`) satisfies `IsDeterminedBySpectrum`. -/
theorem isDeterminedBySpectrum_singleEdge {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    IsDeterminedBySpectrum (singleEdgeGraph u v) := by
  intro H hEq
  have hcard := edgeSet_ncard_eq_of_adjacencyPolynomial_eq hEq
  rw [singleEdgeGraph_edgeSet huv, Set.ncard_singleton] at hcard
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_singleEdgeGraph_of_ncard_eq_one hcard.symm
  exact ⟨singleEdgeGraphIso huv hab⟩

/-- Infinite spectrum-determined family 4: for every `n : ℕ` and every pair of distinct vertices
`u ≠ v` in `Fin n`, the co-single-edge graph `(singleEdgeGraph u v)ᶜ` (`K_n - e`) satisfies
`IsDeterminedBySpectrum`. -/
theorem isDeterminedBySpectrum_compl_singleEdge {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    IsDeterminedBySpectrum (singleEdgeGraph u v)ᶜ := by
  intro H hEq
  have hcard := edgeSet_ncard_eq_of_adjacencyPolynomial_eq hEq
  have hsumG := edgeSet_add_compl_ncard (singleEdgeGraph u v)
  have hsumH := edgeSet_add_compl_ncard H
  rw [singleEdgeGraph_edgeSet huv, Set.ncard_singleton] at hsumG
  have hHc1 : Hᶜ.edgeSet.ncard = 1 := by omega
  obtain ⟨a, b, hab, hHc⟩ := exists_eq_singleEdgeGraph_of_ncard_eq_one hHc1
  have hH : H = (singleEdgeGraph a b)ᶜ := by rw [← compl_compl H, hHc]
  subst hH
  exact ⟨complIso (singleEdgeGraphIso huv hab)⟩

end FourInfiniteDSFamilies

section SmallOrderClassificationUpToFour

/-- Every simple graph on `n ≤ 3` vertices falls into one of the four infinite spectrum-determined
families and hence satisfies `IsDeterminedBySpectrum`. -/
theorem isDeterminedBySpectrum_of_le_three {n : ℕ} (hn : n ≤ 3) (G : SimpleGraph (Fin n)) :
    IsDeterminedBySpectrum G := by
  have hle : G.edgeSet.ncard ≤ n.choose 2 := edgeSet_ncard_le_choose_two G
  have hchoose_le : n.choose 2 ≤ 3 := by
    rcases ( by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ) with rfl | rfl | rfl | rfl <;> decide
  rcases ( by omega : G.edgeSet.ncard = 0 ∨ G.edgeSet.ncard = 1 ∨
      G.edgeSet.ncard = 2 ∨ G.edgeSet.ncard = 3 ) with h0 | h1 | h2 | h3
  · have hbot : G = ⊥ := SimpleGraph.edgeSet_eq_empty.mp ((Set.ncard_eq_zero).mp h0)
    subst hbot
    exact (isDeterminedBySpectrum_bot n).2
  · obtain ⟨u, v, huv, rfl⟩ := exists_eq_singleEdgeGraph_of_ncard_eq_one h1
    exact isDeterminedBySpectrum_singleEdge u v huv
  · have hn3 : n.choose 2 = 3 := by
      rcases ( by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ) with rfl | rfl | rfl | rfl <;>
        simp_all [Nat.choose]
    have hsum := edgeSet_add_compl_ncard G
    have hGc1 : Gᶜ.edgeSet.ncard = 1 := by omega
    obtain ⟨u, v, huv, hGc⟩ := exists_eq_singleEdgeGraph_of_ncard_eq_one hGc1
    rw [← compl_compl G, hGc]
    exact isDeterminedBySpectrum_compl_singleEdge u v huv
  · have hsub : G.edgeSet ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet :=
      SimpleGraph.edgeSet_mono le_top
    have htop_le : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ≤ G.edgeSet.ncard := by
      rw [edgeSet_ncard_top]
      omega
    rw [SimpleGraph.edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub htop_le)]
    exact isDeterminedBySpectrum_top n

private def bitIndex4 (i j : Fin 4) : ℕ :=
  match i, j with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 6

private def graphOfCode4 (c : Fin 64) : SimpleGraph (Fin 4) where
  Adj i j := Nat.testBit c.val (bitIndex4 i j) = true
  symm := ⟨fun i j h => by
    have hEq : bitIndex4 i j = bitIndex4 j i := by
      fin_cases i <;> fin_cases j <;> rfl
    rwa [← hEq]⟩
  loopless := ⟨fun i => by revert i c; decide⟩

private instance graphOfCode4DecidableRel (c : Fin 64) : DecidableRel (graphOfCode4 c).Adj :=
  fun i j => inferInstanceAs (Decidable (Nat.testBit c.val (bitIndex4 i j) = true))

private def packBits6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0),
   by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

private lemma testBit_packBits6 (b0 b1 b2 b3 b4 b5 : Bool) :
    let c := (packBits6 b0 b1 b2 b3 b4 b5).val
    Nat.testBit c 0 = b0 ∧ Nat.testBit c 1 = b1 ∧ Nat.testBit c 2 = b2 ∧
    Nat.testBit c 3 = b3 ∧ Nat.testBit c 4 = b4 ∧ Nat.testBit c 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

open scoped Classical in
private noncomputable def codeOfGraph4 (G : SimpleGraph (Fin 4)) : Fin 64 :=
  packBits6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))

private lemma graphOfCode4_codeOfGraph4 (G : SimpleGraph (Fin 4)) :
    open scoped Classical in
    graphOfCode4 (codeOfGraph4 G) = G := by
  classical
  have hbits := testBit_packBits6
    (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  rcases hbits with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [SimpleGraph.irrefl]
  · change Nat.testBit (codeOfGraph4 G).val 0 = true ↔ G.Adj 0 1
    rw [codeOfGraph4, hb0, decide_eq_true_iff]
  · change Nat.testBit (codeOfGraph4 G).val 1 = true ↔ G.Adj 0 2
    rw [codeOfGraph4, hb1, decide_eq_true_iff]
  · change Nat.testBit (codeOfGraph4 G).val 2 = true ↔ G.Adj 0 3
    rw [codeOfGraph4, hb2, decide_eq_true_iff]
  · change Nat.testBit (codeOfGraph4 G).val 0 = true ↔ G.Adj 1 0
    rw [codeOfGraph4, hb0, decide_eq_true_iff, G.adj_comm]
  · simp [SimpleGraph.irrefl]
  · change Nat.testBit (codeOfGraph4 G).val 3 = true ↔ G.Adj 1 2
    rw [codeOfGraph4, hb3, decide_eq_true_iff]
  · change Nat.testBit (codeOfGraph4 G).val 4 = true ↔ G.Adj 1 3
    rw [codeOfGraph4, hb4, decide_eq_true_iff]
  · change Nat.testBit (codeOfGraph4 G).val 1 = true ↔ G.Adj 2 0
    rw [codeOfGraph4, hb1, decide_eq_true_iff, G.adj_comm]
  · change Nat.testBit (codeOfGraph4 G).val 3 = true ↔ G.Adj 2 1
    rw [codeOfGraph4, hb3, decide_eq_true_iff, G.adj_comm]
  · simp [SimpleGraph.irrefl]
  · change Nat.testBit (codeOfGraph4 G).val 5 = true ↔ G.Adj 2 3
    rw [codeOfGraph4, hb5, decide_eq_true_iff]
  · change Nat.testBit (codeOfGraph4 G).val 2 = true ↔ G.Adj 3 0
    rw [codeOfGraph4, hb2, decide_eq_true_iff, G.adj_comm]
  · change Nat.testBit (codeOfGraph4 G).val 4 = true ↔ G.Adj 3 1
    rw [codeOfGraph4, hb4, decide_eq_true_iff, G.adj_comm]
  · change Nat.testBit (codeOfGraph4 G).val 5 = true ↔ G.Adj 3 2
    rw [codeOfGraph4, hb5, decide_eq_true_iff, G.adj_comm]
  · simp [SimpleGraph.irrefl]

private def canonCode4 (k : Fin 11) : Fin 64 :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 33
  | 3 => 3
  | 4 => 11
  | 5 => 7
  | 6 => 41
  | 7 => 45
  | 8 => 15
  | 9 => 31
  | _ => 63

private def canonGraph4 (k : Fin 11) : SimpleGraph (Fin 4) :=
  graphOfCode4 (canonCode4 k)

private instance canonGraph4DecidableRel (k : Fin 11) : DecidableRel (canonGraph4 k).Adj :=
  graphOfCode4DecidableRel (canonCode4 k)

private def witness4 (c : Fin 64) : Fin 11 × (Fin 4 → Fin 4) :=
  match c.val with
  | 0 => (0, ![0, 1, 2, 3])
  | 1 => (1, ![0, 1, 2, 3])
  | 2 => (1, ![0, 2, 1, 3])
  | 3 => (3, ![0, 1, 2, 3])
  | 4 => (1, ![0, 2, 3, 1])
  | 5 => (3, ![0, 1, 3, 2])
  | 6 => (3, ![0, 3, 1, 2])
  | 7 => (5, ![0, 1, 2, 3])
  | 8 => (1, ![2, 0, 1, 3])
  | 9 => (3, ![1, 0, 2, 3])
  | 10 => (3, ![1, 2, 0, 3])
  | 11 => (4, ![0, 1, 2, 3])
  | 12 => (2, ![0, 2, 3, 1])
  | 13 => (6, ![1, 2, 3, 0])
  | 14 => (6, ![1, 3, 2, 0])
  | 15 => (8, ![0, 1, 2, 3])
  | 16 => (1, ![2, 0, 3, 1])
  | 17 => (3, ![1, 0, 3, 2])
  | 18 => (2, ![0, 2, 1, 3])
  | 19 => (6, ![1, 2, 0, 3])
  | 20 => (3, ![1, 2, 3, 0])
  | 21 => (4, ![0, 1, 3, 2])
  | 22 => (6, ![1, 3, 0, 2])
  | 23 => (8, ![0, 1, 3, 2])
  | 24 => (3, ![3, 0, 1, 2])
  | 25 => (5, ![1, 0, 2, 3])
  | 26 => (6, ![0, 2, 1, 3])
  | 27 => (8, ![1, 0, 2, 3])
  | 28 => (6, ![0, 2, 3, 1])
  | 29 => (8, ![1, 0, 3, 2])
  | 30 => (7, ![0, 2, 1, 3])
  | 31 => (9, ![0, 1, 2, 3])
  | 32 => (1, ![2, 3, 0, 1])
  | 33 => (2, ![0, 1, 2, 3])
  | 34 => (3, ![1, 3, 0, 2])
  | 35 => (6, ![1, 0, 2, 3])
  | 36 => (3, ![1, 3, 2, 0])
  | 37 => (6, ![1, 0, 3, 2])
  | 38 => (4, ![0, 3, 1, 2])
  | 39 => (8, ![0, 3, 1, 2])
  | 40 => (3, ![3, 1, 0, 2])
  | 41 => (6, ![0, 1, 2, 3])
  | 42 => (5, ![1, 2, 0, 3])
  | 43 => (8, ![1, 2, 0, 3])
  | 44 => (6, ![0, 3, 2, 1])
  | 45 => (7, ![0, 1, 2, 3])
  | 46 => (8, ![1, 3, 0, 2])
  | 47 => (9, ![0, 2, 1, 3])
  | 48 => (3, ![3, 1, 2, 0])
  | 49 => (6, ![0, 1, 3, 2])
  | 50 => (6, ![0, 3, 1, 2])
  | 51 => (7, ![0, 1, 3, 2])
  | 52 => (5, ![1, 2, 3, 0])
  | 53 => (8, ![1, 2, 3, 0])
  | 54 => (8, ![1, 3, 2, 0])
  | 55 => (9, ![0, 2, 3, 1])
  | 56 => (4, ![3, 0, 1, 2])
  | 57 => (8, ![3, 0, 1, 2])
  | 58 => (8, ![3, 1, 0, 2])
  | 59 => (9, ![2, 0, 1, 3])
  | 60 => (8, ![3, 1, 2, 0])
  | 61 => (9, ![2, 0, 3, 1])
  | 62 => (9, ![2, 3, 0, 1])
  | _ => (10, ![0, 1, 2, 3])

private lemma witness4_valid :
    ∀ c : Fin 64,
      Function.Injective (witness4 c).2 ∧
        ∀ i j : Fin 4,
          (graphOfCode4 c).Adj i j ↔
            (canonGraph4 (witness4 c).1).Adj ((witness4 c).2 i) ((witness4 c).2 j) := by
  intro c
  fin_cases c <;> decide

private lemma exists_iso_canonGraph4 (G : SimpleGraph (Fin 4)) :
    ∃ k : Fin 11, Nonempty (SimpleGraph.Iso G (canonGraph4 k)) := by
  classical
  let c := codeOfGraph4 G
  have hvalid := witness4_valid c
  have hbij : Function.Bijective (witness4 c).2 :=
    (Fintype.bijective_iff_injective_and_card (witness4 c).2).mpr ⟨hvalid.1, rfl⟩
  let e : Equiv.Perm (Fin 4) := Equiv.ofBijective (witness4 c).2 hbij
  have hiso_c : SimpleGraph.Iso (graphOfCode4 c) (canonGraph4 (witness4 c).1) :=
    { toEquiv := e
      map_rel_iff' := fun {i j} => (hvalid.2 i j).symm }
  have hEq : graphOfCode4 c = G := graphOfCode4_codeOfGraph4 G
  refine ⟨(witness4 c).1, ?_⟩
  rw [← hEq]
  exact ⟨hiso_c⟩

private def edgeFinsetCardWith {n : ℕ} (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj) : ℕ :=
  letI : DecidableRel G.Adj := d
  G.edgeFinset.card

private lemma edgeFinsetCardWith_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    (d : DecidableRel G.Adj) :
    edgeFinsetCardWith G d = G.edgeSet.ncard :=
  @edgeFinset_card_eq_ncard n G (@SimpleGraph.fintypeEdgeSet (Fin n) G Sym2.instFintype d)

private def computableInv4 (c : Fin 64) : ℕ × ℕ × ℤ :=
  let G := graphOfCode4 c
  let d : DecidableRel G.Adj := graphOfCode4DecidableRel c
  (edgeFinsetCardWith G d, (cliqueFinset3With G d).card, (adjMatrixWith G d).det)

private lemma computableInv4_canon_injective :
    Function.Injective (fun k : Fin 11 => computableInv4 (canonCode4 k)) := by
  intro k₁ k₂ hEq
  revert hEq
  fin_cases k₁ <;> fin_cases k₂ <;> decide

private lemma computableInv4_eq_of_adjacencyPolynomial_eq {c₁ c₂ : Fin 64}
    (h : adjacencyPolynomial (graphOfCode4 c₁) = adjacencyPolynomial (graphOfCode4 c₂)) :
    computableInv4 c₁ = computableInv4 c₂ := by
  let G₁ := graphOfCode4 c₁
  let G₂ := graphOfCode4 c₂
  let d₁ : DecidableRel G₁.Adj := graphOfCode4DecidableRel c₁
  let d₂ : DecidableRel G₂.Adj := graphOfCode4DecidableRel c₂
  have hedge' : edgeFinsetCardWith G₁ d₁ = edgeFinsetCardWith G₂ d₂ := by
    rw [edgeFinsetCardWith_eq_ncard G₁ d₁, edgeFinsetCardWith_eq_ncard G₂ d₂]
    exact edgeSet_ncard_eq_of_adjacencyPolynomial_eq h
  have htri :
      (cliqueFinset3With G₁ (Classical.decRel G₁.Adj)).card =
        (cliqueFinset3With G₂ (Classical.decRel G₂.Adj)).card :=
    cliqueFinset_three_card_eq_of_adjacencyPolynomial_eq h
  have htri' : (cliqueFinset3With G₁ d₁).card = (cliqueFinset3With G₂ d₂).card := by
    rw [cliqueFinset3With_eq G₁ d₁ (Classical.decRel G₁.Adj),
      cliqueFinset3With_eq G₂ d₂ (Classical.decRel G₂.Adj), htri]
  have hdet : (adjMatrixWith G₁ d₁).det = (adjMatrixWith G₂ d₂).det := by
    have hd1 := Matrix.det_eq_sign_charpoly_coeff (adjMatrixWith G₁ d₁)
    have hd2 := Matrix.det_eq_sign_charpoly_coeff (adjMatrixWith G₂ d₂)
    have hm1 : (adjMatrixWith G₁ d₁).charpoly = adjacencyPolynomial G₁ := by
      unfold adjacencyPolynomial
      rw [adjMatrixWith_eq G₁ d₁ (Classical.decRel G₁.Adj)]
      rfl
    have hm2 : (adjMatrixWith G₂ d₂).charpoly = adjacencyPolynomial G₂ := by
      unfold adjacencyPolynomial
      rw [adjMatrixWith_eq G₂ d₂ (Classical.decRel G₂.Adj)]
      rfl
    rw [hd1, hd2, hm1, hm2, h]
  unfold computableInv4
  exact Prod.ext hedge' (Prod.ext htri' hdet)

/-- Complete order-`4` resolution: *every* simple graph on `Fin 4` is determined by its integer
adjacency characteristic polynomial (`(|E|, |K₃|, det A)` separates all `11` isomorphism classes). -/
theorem isDeterminedBySpectrum_fin_four (G : SimpleGraph (Fin 4)) :
    IsDeterminedBySpectrum G := by
  intro H hGH
  obtain ⟨k₁, ⟨φ₁⟩⟩ := exists_iso_canonGraph4 G
  obtain ⟨k₂, ⟨φ₂⟩⟩ := exists_iso_canonGraph4 H
  have hpoly : adjacencyPolynomial (canonGraph4 k₁) = adjacencyPolynomial (canonGraph4 k₂) :=
    (adjacencyPolynomial_eq_of_iso ⟨φ₁.symm⟩).trans
      (hGH.trans (adjacencyPolynomial_eq_of_iso ⟨φ₂⟩))
  have hinv := computableInv4_eq_of_adjacencyPolynomial_eq hpoly
  have hk : k₁ = k₂ := computableInv4_canon_injective hinv
  subst hk
  exact ⟨φ₁.trans φ₂.symm⟩

/-- Exact values of `(determinedSpectra n).ncard` for `n = 0, 1, 2, 3, 4`: matching the full
unlabeled graph counts `1, 1, 2, 4, 11`. -/
theorem determinedSpectra_ncard_small :
    (determinedSpectra 0).ncard = 1 ∧
      (determinedSpectra 1).ncard = 1 ∧
      (determinedSpectra 2).ncard = 2 ∧
      (determinedSpectra 3).ncard = 4 ∧
      (determinedSpectra 4).ncard = 11 := by
  classical
  have hrange_of_all : ∀ {m : ℕ}, (∀ G : SimpleGraph (Fin m), IsDeterminedBySpectrum G) →
      determinedSpectra m = Set.range (adjacencyPolynomial (n := m)) := by
    intro m hall
    ext p
    simp only [determinedSpectra, Set.mem_image, Set.mem_ofPred, Set.mem_range]
    exact ⟨fun ⟨G, _, hG⟩ => ⟨G, hG⟩, fun ⟨G, hG⟩ => ⟨G, hall G, hG⟩⟩
  have h0 : (determinedSpectra 0).ncard = 1 := by
    rw [hrange_of_all (isDeterminedBySpectrum_of_le_three (by decide))]
    have hEq : Set.range (adjacencyPolynomial (n := 0)) =
        {adjacencyPolynomial (⊥ : SimpleGraph (Fin 0))} := by
      ext p
      simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun h => ⟨⊥, h.symm⟩⟩
      rintro ⟨G, rfl⟩
      have hG : G = ⊥ := by ext i; exact Fin.elim0 i
      rw [hG]
    rw [hEq, Set.ncard_singleton]
  have h1 : (determinedSpectra 1).ncard = 1 := by
    rw [hrange_of_all (isDeterminedBySpectrum_of_le_three (by decide))]
    have hEq : Set.range (adjacencyPolynomial (n := 1)) =
        {adjacencyPolynomial (⊥ : SimpleGraph (Fin 1))} := by
      ext p
      simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun h => ⟨⊥, h.symm⟩⟩
      rintro ⟨G, rfl⟩
      have hG : G = ⊥ := by
        ext i j
        have hij : i = j := Subsingleton.elim i j
        subst hij
        simp
      rw [hG]
    rw [hEq, Set.ncard_singleton]
  have h2 : (determinedSpectra 2).ncard = 2 := by
    rw [hrange_of_all (isDeterminedBySpectrum_of_le_three (by decide))]
    let p₀ := adjacencyPolynomial (⊥ : SimpleGraph (Fin 2))
    let p₁ := adjacencyPolynomial (⊤ : SimpleGraph (Fin 2))
    have hEq : Set.range (adjacencyPolynomial (n := 2)) = {p₀, p₁} := by
      ext p
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨G, rfl⟩
        by_cases hadj : G.Adj 0 1
        · right
          have hG : G = ⊤ := by
            ext i j
            fin_cases i <;> fin_cases j
            · simp
            · simpa using hadj
            · simpa [G.adj_comm] using hadj
            · simp
          rw [hG]
        · left
          have hG : G = ⊥ := by
            ext i j
            fin_cases i <;> fin_cases j
            · simp
            · simpa using hadj
            · simpa [G.adj_comm] using hadj
            · simp
          rw [hG]
      · rintro (rfl | rfl)
        · exact ⟨⊥, rfl⟩
        · exact ⟨⊤, rfl⟩
    have hne : p₀ ≠ p₁ := by
      intro hEqPoly
      have hc := edgeSet_ncard_eq_of_adjacencyPolynomial_eq hEqPoly
      rw [edgeSet_ncard_bot, edgeSet_ncard_top] at hc
      norm_num at hc
    rw [hEq, Set.ncard_pair hne]
  have h3 : (determinedSpectra 3).ncard = 4 := by
    rw [hrange_of_all (isDeterminedBySpectrum_of_le_three (by decide))]
    let rep3 : Fin 4 → SimpleGraph (Fin 3)
      | 0 => ⊥
      | 1 => singleEdgeGraph 0 1
      | 2 => (singleEdgeGraph 0 1)ᶜ
      | 3 => ⊤
    have hEq : Set.range (adjacencyPolynomial (n := 3)) =
        Set.range (fun k : Fin 4 => adjacencyPolynomial (rep3 k)) := by
      ext p
      simp only [Set.mem_range]
      refine ⟨?_, fun ⟨k, hk⟩ => ⟨rep3 k, hk⟩⟩
      rintro ⟨G, rfl⟩
      have hle : G.edgeSet.ncard ≤ 3 := by
        calc
          G.edgeSet.ncard ≤ (3 : ℕ).choose 2 := edgeSet_ncard_le_choose_two G
          _ = 3 := by decide
      rcases ( by omega : G.edgeSet.ncard = 0 ∨ G.edgeSet.ncard = 1 ∨
          G.edgeSet.ncard = 2 ∨ G.edgeSet.ncard = 3 ) with hc0 | hc1 | hc2 | hc3
      · have hG : G = ⊥ := SimpleGraph.edgeSet_eq_empty.mp ((Set.ncard_eq_zero).mp hc0)
        exact ⟨0, by rw [hG]⟩
      · obtain ⟨u, v, huv, rfl⟩ := exists_eq_singleEdgeGraph_of_ncard_eq_one hc1
        exact ⟨1, adjacencyPolynomial_eq_of_iso ⟨singleEdgeGraphIso (by decide) huv⟩⟩
      · have hsum := edgeSet_add_compl_ncard G
        have hch3 : (3 : ℕ).choose 2 = 3 := by decide
        have hGc1 : Gᶜ.edgeSet.ncard = 1 := by omega
        obtain ⟨u, v, huv, hGc⟩ := exists_eq_singleEdgeGraph_of_ncard_eq_one hGc1
        have hG : G = (singleEdgeGraph u v)ᶜ := by rw [← compl_compl G, hGc]
        rw [hG]
        exact ⟨2, adjacencyPolynomial_eq_of_iso
          ⟨complIso (singleEdgeGraphIso (u := (0 : Fin 3)) (v := 1) (by decide) huv)⟩⟩
      · have hsub : G.edgeSet ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
          SimpleGraph.edgeSet_mono le_top
        have htop_le : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard ≤ G.edgeSet.ncard := by
          rw [edgeSet_ncard_top]
          have hch3 : (3 : ℕ).choose 2 = 3 := by decide
          omega
        exact ⟨3, by rw [SimpleGraph.edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub htop_le)]⟩
    have hcard_rep : ∀ k : Fin 4, (rep3 k).edgeSet.ncard = k.val := by
      intro k
      fin_cases k
      · exact edgeSet_ncard_bot 3
      · dsimp [rep3]
        rw [singleEdgeGraph_edgeSet (by decide : (0 : Fin 3) ≠ 1), Set.ncard_singleton]
      · have hsum := edgeSet_add_compl_ncard (singleEdgeGraph (0 : Fin 3) 1)
        rw [singleEdgeGraph_edgeSet (by decide : (0 : Fin 3) ≠ 1), Set.ncard_singleton] at hsum
        have hch3 : (3 : ℕ).choose 2 = 3 := by decide
        dsimp [rep3]
        omega
      · dsimp [rep3]
        rw [edgeSet_ncard_top]
        decide
    have hinj3 : Function.Injective (fun k : Fin 4 => adjacencyPolynomial (rep3 k)) := by
      intro k₁ k₂ hEqP
      have hc := edgeSet_ncard_eq_of_adjacencyPolynomial_eq hEqP
      rw [hcard_rep k₁, hcard_rep k₂] at hc
      exact Fin.ext hc
    rw [hEq, Set.ncard_range_of_injective hinj3, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h4 : (determinedSpectra 4).ncard = 11 := by
    rw [hrange_of_all isDeterminedBySpectrum_fin_four]
    have hEq : Set.range (adjacencyPolynomial (n := 4)) =
        Set.range (fun k : Fin 11 => adjacencyPolynomial (canonGraph4 k)) := by
      ext p
      simp only [Set.mem_range]
      refine ⟨?_, fun ⟨k, hk⟩ => ⟨canonGraph4 k, hk⟩⟩
      rintro ⟨G, rfl⟩
      obtain ⟨k, hIso⟩ := exists_iso_canonGraph4 G
      exact ⟨k, adjacencyPolynomial_eq_of_iso ⟨hIso.some.symm⟩⟩
    have hinj4 : Function.Injective (fun k : Fin 11 => adjacencyPolynomial (canonGraph4 k)) := by
      intro k₁ k₂ hEqP
      exact computableInv4_canon_injective (computableInv4_eq_of_adjacencyPolynomial_eq hEqP)
    rw [hEq, Set.ncard_range_of_injective hinj4, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨h0, h1, h2, h3, h4⟩

/-- For every `n : ℕ`, `determinedSpectra n` is finite; moreover, for every `n ≥ 3`, our four
infinite spectrum-determined families have strictly distinct edge counts `0 < 1 < n.choose 2 - 1 <
n.choose 2`, proving `4 ≤ (determinedSpectra n).ncard`. -/
theorem determinedSpectra_finite_and_four_le_ncard (n : ℕ) :
    (determinedSpectra n).Finite ∧ (3 ≤ n → 4 ≤ (determinedSpectra n).ncard) := by
  have hfin : (determinedSpectra n).Finite :=
    (Set.toFinite {G : SimpleGraph (Fin n) | IsDeterminedBySpectrum G}).image adjacencyPolynomial
  refine ⟨hfin, fun hn => ?_⟩
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by
    intro hEq
    have hv : (0 : ℕ) = 1 := congr_arg Fin.val hEq
    omega
  let fam : Fin 4 → SimpleGraph (Fin n)
    | 0 => ⊥
    | 1 => singleEdgeGraph u v
    | 2 => (singleEdgeGraph u v)ᶜ
    | 3 => ⊤
  have hDS : ∀ k : Fin 4, IsDeterminedBySpectrum (fam k) := by
    intro k
    fin_cases k
    · exact (isDeterminedBySpectrum_bot n).2
    · exact isDeterminedBySpectrum_singleEdge u v huv
    · exact isDeterminedBySpectrum_compl_singleEdge u v huv
    · exact isDeterminedBySpectrum_top n
  have hchoose_ge : 3 ≤ n.choose 2 := by
    have hmono : (3 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
    have h32 : (3 : ℕ).choose 2 = 3 := by decide
    omega
  have hc0 : (fam 0).edgeSet.ncard = 0 := edgeSet_ncard_bot n
  have hc1 : (fam 1).edgeSet.ncard = 1 := by
    dsimp [fam]
    rw [singleEdgeGraph_edgeSet huv, Set.ncard_singleton]
  have hc2 : (fam 2).edgeSet.ncard = n.choose 2 - 1 := by
    have hsum := edgeSet_add_compl_ncard (singleEdgeGraph u v)
    rw [singleEdgeGraph_edgeSet huv, Set.ncard_singleton] at hsum
    dsimp [fam]
    omega
  have hc3 : (fam 3).edgeSet.ncard = n.choose 2 := edgeSet_ncard_top n
  have hinj : Function.Injective (fun k : Fin 4 => adjacencyPolynomial (fam k)) := by
    intro k₁ k₂ hEq
    have hc := edgeSet_ncard_eq_of_adjacencyPolynomial_eq hEq
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · rw [hc0, hc1] at hc; omega
    · rw [hc0, hc2] at hc; omega
    · rw [hc0, hc3] at hc; omega
    · rw [hc1, hc0] at hc; omega
    · rfl
    · rw [hc1, hc2] at hc; omega
    · rw [hc1, hc3] at hc; omega
    · rw [hc2, hc0] at hc; omega
    · rw [hc2, hc1] at hc; omega
    · rfl
    · rw [hc2, hc3] at hc; omega
    · rw [hc3, hc0] at hc; omega
    · rw [hc3, hc1] at hc; omega
    · rw [hc3, hc2] at hc; omega
    · rfl
  have hsub : Set.range (fun k : Fin 4 => adjacencyPolynomial (fam k)) ⊆ determinedSpectra n := by
    rintro _ ⟨k, rfl⟩
    exact ⟨fam k, hDS k, rfl⟩
  calc
    4 = Nat.card (Fin 4) := by simp
    _ = (Set.range (fun k : Fin 4 => adjacencyPolynomial (fam k))).ncard :=
      (Set.ncard_range_of_injective hinj).symm
    _ ≤ (determinedSpectra n).ncard := Set.ncard_le_ncard hsub hfin

end SmallOrderClassificationUpToFour

section SaltireCounterexampleAndSharpThreshold

/-- The `5`-vertex star graph `K₁,₄` with center `0` and leaves `1, 2, 3, 4`. -/
def starFive : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

instance : DecidableRel starFive.Adj :=
  fun i j => inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

/-- The `5`-vertex disjoint union `C₄ ⊔ K₁` consisting of the `4`-cycle `0 - 1 - 2 - 3 - 0` and
isolated vertex `4`. -/
def cycleFourIsolated : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 3)) ∨
    (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 2 ∧ (j = 1 ∨ j = 3)) ∨
    (i = 3 ∧ (j = 0 ∨ j = 2))
  symm := ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

instance : DecidableRel cycleFourIsolated.Adj :=
  fun i j => inferInstanceAs (Decidable (
    (i = 0 ∧ (j = 1 ∨ j = 3)) ∨
    (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 2 ∧ (j = 1 ∨ j = 3)) ∨
    (i = 3 ∧ (j = 0 ∨ j = 2))))

private lemma card_four_fin5_not_both_notMem {s : Finset (Fin 5)} (hs : s.card = 4)
    {x y : Fin 5} (hxy : x ≠ y) (hx : x ∉ s) : y ∈ s := by
  by_contra hy
  have hsub : s ⊆ ((Finset.univ : Finset (Fin 5)).erase x).erase y := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨fun hzy => hy (hzy ▸ hz), ?_⟩
    exact Finset.mem_erase.mpr ⟨fun hzx => hx (hzx ▸ hz), Finset.mem_univ z⟩
  have hle := Finset.card_le_card hsub
  have hx_mem : y ∈ (Finset.univ : Finset (Fin 5)).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  rw [Finset.card_erase_of_mem hx_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma adjacencyPolynomial_eq_X5_sub_4X3_of_invariants (G : SimpleGraph (Fin 5))
    [dG : DecidableRel G.Adj]
    (hedges : G.edgeFinset.card = 4)
    (htri : (cliqueFinset3With G dG).card = 0)
    (hdet0 : (adjMatrixWith G dG).det = 0)
    (hmin4 : ∀ s : Finset (Fin 5), s.card = 4 →
      ((adjMatrixWith G dG).submatrix
        (Subtype.val : s → Fin 5) (Subtype.val : s → Fin 5)).det = 0) :
    adjacencyPolynomial G = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 := by
  have ⟨hmon, hdeg⟩ := adjacencyPolynomial_monic_and_natDegree G
  let P := adjacencyPolynomial G
  let Q : Polynomial ℤ := Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3
  have hA_eq : adjMatrixWith G (Classical.decRel G.Adj) = adjMatrixWith G dG :=
    adjMatrixWith_eq G (Classical.decRel G.Adj) dG
  have hc5 : P.coeff 5 = 1 := by
    have hlead : P.leadingCoeff = 1 := hmon.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hlead
  have hc4 : P.coeff 4 = 0 := adjacencyPolynomial_coeff_sub_one (by decide) G
  have hc3 : P.coeff 3 = -4 := by
    have h3 := adjacencyPolynomial_coeff_sub_two (by decide) G
    have hncard4 : G.edgeSet.ncard = 4 := by
      rw [← edgeFinset_card_eq_ncard G]
      exact hedges
    have hEqCard : ∀ (f : Fintype G.edgeSet), (@SimpleGraph.edgeFinset _ G f).card = 4 := by
      intro f
      rw [@edgeFinset_card_eq_ncard 5 G f, hncard4]
    change P.coeff (5 - 2) = -4
    dsimp [P]
    rw [h3, hEqCard]
    norm_num
  have hc2 : P.coeff 2 = 0 := by
    have h2 := adjacencyPolynomial_coeff_sub_three (by decide) G
    have htri_cl : (cliqueFinset3With G (Classical.decRel G.Adj)).card = 0 := by
      rw [cliqueFinset3With_eq G (Classical.decRel G.Adj) dG, htri]
    change P.coeff (5 - 3) = 0
    rw [h2]
    change -2 * ((cliqueFinset3With G (Classical.decRel G.Adj)).card : ℤ) = 0
    rw [htri_cl]
    norm_num
  have hc1 : P.coeff 1 = 0 := by
    change (adjMatrixWith G (Classical.decRel G.Adj)).charpoly.coeff 1 = 0
    rw [hA_eq]
    have hm := Matrix.charpoly_coeff_eq_sum_minors (adjMatrixWith G dG) 4 (by simp)
    rw [Fintype.card_fin] at hm
    change (adjMatrixWith G dG).charpoly.coeff (5 - 4) = 0
    rw [hm, Finset.sum_eq_zero]
    · simp
    · intro s hs
      exact hmin4 s (Finset.mem_powersetCard.mp hs).2
  have hc0 : P.coeff 0 = 0 := by
    have hd := Matrix.det_eq_sign_charpoly_coeff (adjMatrixWith G dG)
    have hch : (adjMatrixWith G dG).charpoly = P := by
      change (adjMatrixWith G dG).charpoly = (adjMatrixWith G (Classical.decRel G.Adj)).charpoly
      rw [hA_eq]
    rw [Fintype.card_fin, hch, hdet0] at hd
    omega
  dsimp only [P] at hc0 hc1 hc2 hc3 hc4 hc5
  ext k
  by_cases hk : k ≤ 5
  · rcases ( by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc0]; simp
    · rw [hc1]; simp
    · rw [hc2]; simp
    · rw [hc3]; simp
    · rw [hc4]; simp
    · rw [hc5]; simp
  · have hP0 : (adjacencyPolynomial G).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQdeg : Q.natDegree ≤ 5 := by
      dsimp [Q]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans (Polynomial.natDegree_mul_le) ?_
        have h4deg : (4 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_intCast 4
        rw [h4deg]
        simp
    have hQ0 : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    dsimp only [Q] at hQ0
    rw [hP0, hQ0]

/-- The Collatz--Sinogowitz Saltire cospectral pair on `Fin 5`: `starFive` (`K₁,₄`) and
`cycleFourIsolated` (`C₄ ⊔ K₁`) share the identical characteristic polynomial `X⁵ - 4 X³`, are
non-isomorphic, and consequently both fail `IsDeterminedBySpectrum`. -/
theorem saltire_cospectral_nonisomorphic_fin_five :
    adjacencyPolynomial starFive = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 ∧
      adjacencyPolynomial cycleFourIsolated = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 ∧
      ¬ Nonempty (SimpleGraph.Iso starFive cycleFourIsolated) ∧
      ¬ IsDeterminedBySpectrum starFive ∧
      ¬ IsDeterminedBySpectrum cycleFourIsolated := by
  have hstar_poly : adjacencyPolynomial starFive = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 := by
    refine adjacencyPolynomial_eq_X5_sub_4X3_of_invariants starFive (by decide) (by decide) ?_ ?_
    · refine Matrix.det_zero_of_row_eq (i := (1 : Fin 5)) (j := 2) (by decide) ?_
      ext k; fin_cases k <;> decide
    · intro s hs
      have hrow_leaf : ∀ {a b : Fin 5}, a ≠ 0 → b ≠ 0 →
          (starFive.adjMatrix ℤ) a = (starFive.adjMatrix ℤ) b := by
        intro a b ha hb
        ext k
        revert ha hb
        fin_cases a <;> fin_cases b <;> fin_cases k <;> decide
      by_cases h1 : (1 : Fin 5) ∈ s
      · by_cases h2 : (2 : Fin 5) ∈ s
        · refine Matrix.det_zero_of_row_eq (i := ⟨1, h1⟩) (j := ⟨2, h2⟩)
            (fun h => (by decide : (1 : Fin 5) ≠ 2) (congr_arg Subtype.val h)) ?_
          ext ⟨k, _⟩
          exact congr_fun (hrow_leaf (a := 1) (b := 2) (by decide) (by decide)) k
        · have h3 : (3 : Fin 5) ∈ s := card_four_fin5_not_both_notMem hs (by decide) h2
          refine Matrix.det_zero_of_row_eq (i := ⟨1, h1⟩) (j := ⟨3, h3⟩)
            (fun h => (by decide : (1 : Fin 5) ≠ 3) (congr_arg Subtype.val h)) ?_
          ext ⟨k, _⟩
          exact congr_fun (hrow_leaf (a := 1) (b := 3) (by decide) (by decide)) k
      · have h2 : (2 : Fin 5) ∈ s := card_four_fin5_not_both_notMem hs (by decide) h1
        have h3 : (3 : Fin 5) ∈ s := card_four_fin5_not_both_notMem hs (by decide) h1
        refine Matrix.det_zero_of_row_eq (i := ⟨2, h2⟩) (j := ⟨3, h3⟩)
          (fun h => (by decide : (2 : Fin 5) ≠ 3) (congr_arg Subtype.val h)) ?_
        ext ⟨k, _⟩
        exact congr_fun (hrow_leaf (a := 2) (b := 3) (by decide) (by decide)) k
  have hcyc_poly : adjacencyPolynomial cycleFourIsolated = Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 := by
    refine adjacencyPolynomial_eq_X5_sub_4X3_of_invariants cycleFourIsolated (by decide) (by decide) ?_ ?_
    · refine Matrix.det_eq_zero_of_row_eq_zero (4 : Fin 5) ?_
      intro k; fin_cases k <;> decide
    · intro s hs
      by_cases h4 : (4 : Fin 5) ∈ s
      · refine Matrix.det_eq_zero_of_row_eq_zero ⟨4, h4⟩ ?_
        rintro ⟨k, _⟩
        change (cycleFourIsolated.adjMatrix ℤ) 4 k = 0
        fin_cases k <;> decide
      · have h0 : (0 : Fin 5) ∈ s := card_four_fin5_not_both_notMem hs (by decide) h4
        have h2 : (2 : Fin 5) ∈ s := card_four_fin5_not_both_notMem hs (by decide) h4
        refine Matrix.det_zero_of_row_eq (i := ⟨0, h0⟩) (j := ⟨2, h2⟩)
          (fun h => (by decide : (0 : Fin 5) ≠ 2) (congr_arg Subtype.val h)) ?_
        ext ⟨k, _⟩
        change (cycleFourIsolated.adjMatrix ℤ) 0 k = (cycleFourIsolated.adjMatrix ℤ) 2 k
        fin_cases k <;> decide
  have hno_iso : ¬ Nonempty (SimpleGraph.Iso starFive cycleFourIsolated) := by
    rintro ⟨φ⟩
    have hno3 : ∀ a b₁ b₂ b₃ : Fin 5, b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
        ¬ (cycleFourIsolated.Adj a b₁ ∧ cycleFourIsolated.Adj a b₂ ∧ cycleFourIsolated.Adj a b₃) := by
      decide
    have ha1 : cycleFourIsolated.Adj (φ 0) (φ 1) := φ.map_rel_iff.mpr (by decide)
    have ha2 : cycleFourIsolated.Adj (φ 0) (φ 2) := φ.map_rel_iff.mpr (by decide)
    have ha3 : cycleFourIsolated.Adj (φ 0) (φ 3) := φ.map_rel_iff.mpr (by decide)
    exact hno3 (φ 0) (φ 1) (φ 2) (φ 3)
      (fun h => (by decide : (1 : Fin 5) ≠ 2) (φ.injective h))
      (fun h => (by decide : (1 : Fin 5) ≠ 3) (φ.injective h))
      (fun h => (by decide : (2 : Fin 5) ≠ 3) (φ.injective h))
      ⟨ha1, ha2, ha3⟩
  have hnot_star : ¬ IsDeterminedBySpectrum starFive := fun h =>
    hno_iso (h cycleFourIsolated (hstar_poly.trans hcyc_poly.symm))
  have hnot_cyc : ¬ IsDeterminedBySpectrum cycleFourIsolated := by
    intro h
    rcases h starFive (hcyc_poly.trans hstar_poly.symm) with ⟨ψ⟩
    exact hno_iso ⟨ψ.symm⟩
  exact ⟨hstar_poly, hcyc_poly, hno_iso, hnot_star, hnot_cyc⟩

private def padIsolated5 {n : ℕ} (G₀ : SimpleGraph (Fin 5)) : SimpleGraph (Fin n) where
  Adj i j := ∃ (hi : i.val < 5) (hj : j.val < 5), G₀.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
  symm := ⟨fun _ _ ⟨hi, hj, hadj⟩ => ⟨hj, hi, (G₀.adj_comm _ _).mp hadj⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ => G₀.irrefl hadj⟩

private lemma adjacencyPolynomial_padIsolated5 {n : ℕ} (hn : 5 ≤ n) (G₀ : SimpleGraph (Fin 5)) :
    adjacencyPolynomial (padIsolated5 (n := n) G₀) =
      adjacencyPolynomial G₀ * Polynomial.X ^ (n - 5) := by
  classical
  let e : Fin 5 ⊕ Fin (n - 5) ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hn)).toEquiv
  have hblock :
      Matrix.reindex e.symm e.symm ((padIsolated5 (n := n) G₀).adjMatrix ℤ) =
        Matrix.fromBlocks (G₀.adjMatrix ℤ) 0 0 (0 : Matrix (Fin (n - 5)) (Fin (n - 5)) ℤ) := by
    ext (i | i) (j | j)
    · change (padIsolated5 (n := n) G₀).adjMatrix ℤ (e (Sum.inl i)) (e (Sum.inl j)) =
        G₀.adjMatrix ℤ i j
      have hi : (e (Sum.inl i)).val = i.val := by simp [e]
      have hj : (e (Sum.inl j)).val = j.val := by simp [e]
      rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
      by_cases hadj : G₀.Adj i j
      · have hex : (padIsolated5 (n := n) G₀).Adj (e (Sum.inl i)) (e (Sum.inl j)) := by
          have hi' : (e (Sum.inl i)).val < 5 := by rw [hi]; exact i.isLt
          have hj' : (e (Sum.inl j)).val < 5 := by rw [hj]; exact j.isLt
          have hi_eq : (⟨(e (Sum.inl i)).val, hi'⟩ : Fin 5) = i := Fin.ext hi
          have hj_eq : (⟨(e (Sum.inl j)).val, hj'⟩ : Fin 5) = j := Fin.ext hj
          refine ⟨hi', hj', ?_⟩
          rwa [hi_eq, hj_eq]
        rw [if_pos hex, if_pos hadj]
      · have hnex : ¬ (padIsolated5 (n := n) G₀).Adj (e (Sum.inl i)) (e (Sum.inl j)) := by
          rintro ⟨hi', hj', h'⟩
          have hi_eq : (⟨(e (Sum.inl i)).val, hi'⟩ : Fin 5) = i := Fin.ext hi
          have hj_eq : (⟨(e (Sum.inl j)).val, hj'⟩ : Fin 5) = j := Fin.ext hj
          rw [hi_eq, hj_eq] at h'
          exact hadj h'
        rw [if_neg hnex, if_neg hadj]
    · change (padIsolated5 (n := n) G₀).adjMatrix ℤ (e (Sum.inl i)) (e (Sum.inr j)) = 0
      have hj : (e (Sum.inr j)).val = 5 + j.val := by simp [e]
      rw [SimpleGraph.adjMatrix_apply, if_neg]
      rintro ⟨_, hj', _⟩
      omega
    · change (padIsolated5 (n := n) G₀).adjMatrix ℤ (e (Sum.inr i)) (e (Sum.inl j)) = 0
      have hi : (e (Sum.inr i)).val = 5 + i.val := by simp [e]
      rw [SimpleGraph.adjMatrix_apply, if_neg]
      rintro ⟨hi', _, _⟩
      omega
    · change (padIsolated5 (n := n) G₀).adjMatrix ℤ (e (Sum.inr i)) (e (Sum.inr j)) = 0
      have hi : (e (Sum.inr i)).val = 5 + i.val := by simp [e]
      rw [SimpleGraph.adjMatrix_apply, if_neg]
      rintro ⟨hi', _, _⟩
      omega
  unfold adjacencyPolynomial
  rw [← Matrix.charpoly_reindex e.symm ((padIsolated5 (n := n) G₀).adjMatrix ℤ),
    hblock, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_fin]

/-- Exact universal order threshold for non-spectrum-determined graphs: there exists a simple graph
on `Fin n` that is *not* determined by its adjacency spectrum if and only if `5 ≤ n`. -/
theorem exists_not_isDeterminedBySpectrum_iff (n : ℕ) :
    (∃ G : SimpleGraph (Fin n), ¬ IsDeterminedBySpectrum G) ↔ 5 ≤ n := by
  constructor
  · rintro ⟨G, hG⟩
    by_contra hlt
    have hle : n ≤ 4 := by omega
    by_cases hn3 : n ≤ 3
    · exact hG (isDeterminedBySpectrum_of_le_three hn3 G)
    · have hn4 : n = 4 := by omega
      subst hn4
      exact hG (isDeterminedBySpectrum_fin_four G)
  · intro hn
    rcases saltire_cospectral_nonisomorphic_fin_five with ⟨hstarP, hcycP, _, _, _⟩
    let Gs := padIsolated5 (n := n) starFive
    let Gc := padIsolated5 (n := n) cycleFourIsolated
    refine ⟨Gs, fun hDS => ?_⟩
    have hEqP : adjacencyPolynomial Gs = adjacencyPolynomial Gc := by
      dsimp [Gs, Gc]
      rw [adjacencyPolynomial_padIsolated5 hn starFive,
        adjacencyPolynomial_padIsolated5 hn cycleFourIsolated, hstarP, hcycP]
    rcases hDS Gc hEqP with ⟨φ⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let v3 : Fin n := ⟨3, by omega⟩
    have ha1 : Gc.Adj (φ v0) (φ v1) :=
      φ.map_rel_iff.mpr ⟨by dsimp [v0]; omega, by dsimp [v1]; omega,
        Or.inl ⟨rfl, fun h => (by decide : (1 : ℕ) ≠ 0) (congr_arg (fun z : Fin 5 => z.val) h)⟩⟩
    have ha2 : Gc.Adj (φ v0) (φ v2) :=
      φ.map_rel_iff.mpr ⟨by dsimp [v0]; omega, by dsimp [v2]; omega,
        Or.inl ⟨rfl, fun h => (by decide : (2 : ℕ) ≠ 0) (congr_arg (fun z : Fin 5 => z.val) h)⟩⟩
    have ha3 : Gc.Adj (φ v0) (φ v3) :=
      φ.map_rel_iff.mpr ⟨by dsimp [v0]; omega, by dsimp [v3]; omega,
        Or.inl ⟨rfl, fun h => (by decide : (3 : ℕ) ≠ 0) (congr_arg (fun z : Fin 5 => z.val) h)⟩⟩
    rcases ha1 with ⟨hw0, hw1, hc1⟩
    rcases ha2 with ⟨_, hw2, hc2⟩
    rcases ha3 with ⟨_, hw3, hc3⟩
    let a : Fin 5 := ⟨(φ v0).val, hw0⟩
    let b1 : Fin 5 := ⟨(φ v1).val, hw1⟩
    let b2 : Fin 5 := ⟨(φ v2).val, hw2⟩
    let b3 : Fin 5 := ⟨(φ v3).val, hw3⟩
    have hno3 : ∀ x y₁ y₂ y₃ : Fin 5, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ¬ (cycleFourIsolated.Adj x y₁ ∧ cycleFourIsolated.Adj x y₂ ∧ cycleFourIsolated.Adj x y₃) := by
      decide
    have hne12 : b1 ≠ b2 := by
      intro hEq
      have hval : (φ v1).val = (φ v2).val := congr_arg (fun z : Fin 5 => z.val) hEq
      have hv : v1 = v2 := φ.injective (Fin.ext hval)
      exact (by decide : (1 : ℕ) ≠ 2) (congr_arg (fun z : Fin n => z.val) hv)
    have hne13 : b1 ≠ b3 := by
      intro hEq
      have hval : (φ v1).val = (φ v3).val := congr_arg (fun z : Fin 5 => z.val) hEq
      have hv : v1 = v3 := φ.injective (Fin.ext hval)
      exact (by decide : (1 : ℕ) ≠ 3) (congr_arg (fun z : Fin n => z.val) hv)
    have hne23 : b2 ≠ b3 := by
      intro hEq
      have hval : (φ v2).val = (φ v3).val := congr_arg (fun z : Fin 5 => z.val) hEq
      have hv : v2 = v3 := φ.injective (Fin.ext hval)
      exact (by decide : (2 : ℕ) ≠ 3) (congr_arg (fun z : Fin n => z.val) hv)
    exact hno3 a b1 b2 b3 hne12 hne13 hne23 ⟨hc1, hc2, hc3⟩

end SaltireCounterexampleAndSharpThreshold

end Arxiv.«2309.09788».Track12
