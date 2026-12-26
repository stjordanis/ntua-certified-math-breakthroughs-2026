import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

/-!
# Erdos Problem 811 — Axenovich–Clemen Cliques Conjecture

Complete, self-contained formalization of `Erdos811.erdos_811.variants.cliques_conjecture`
from `FormalConjectures/ErdosProblems/811.lean`:

  For every integer `q ≥ 4`, the complete graph `K_q` does not have the rainbow property.

## Proof Architecture

1. **Binary Lexicographic Product Blow-Up (`lexProd`):**
   Given a balanced `m`-coloring `C` of `K_N` (`N ≥ 2`, `N ≡ 1 [MOD m]`) containing no rainbow
   copy of `K_q`, iterated lexicographic products produce balanced `m`-colorings of `K_{N^k}`
   (`N^k ≡ 1 [MOD m]`, arbitrarily large) with no rainbow copy of `K_q`, refuting
   `HasRainbowProperty (⊤ : SimpleGraph (Fin q))`.

2. **Universal Quadratic Coloring `sqColor` on `ZMod (m - 1) × ZMod (m - 1)` (all `q ≥ 6`):**
   For `m = q.choose 2` and `p = m - 1`, color `V = ZMod p × ZMod p` (`N = p^2 ≡ 1 [MOD m]`)
   with `K = ZMod p ⊕ Unit` (`|K| = m`) by:
   - `Sum.inl (2 * a.1)` if `a.1 = b.1`,
   - `Sum.inr ()` if `a.1 ≠ b.1 ∧ a.2 = b.2`,
   - `Sum.inl (a.1 + b.1)` if `a.1 ≠ b.1 ∧ a.2 ≠ b.2`.
   Every vertex has exact degree `p - 1 = m - 2` in every color.
   Any rainbow `K_q` projects injectively to `ZMod p` with at most one `Sum.inr ()` edge.
   - For all `q ≥ 8`, deleting one endpoint of the `Sum.inr ()` edge leaves a `(q - 1)`-element
     subset `B ⊆ ZMod p` with all unordered pairwise sums distinct. Difference counting yields
     `B.card * (B.card - 1) ≤ p + 2 * B.card`, giving `q^2 - 9q + 10 ≤ 0`, impossible for `q ≥ 8`.
   - For `q = 6` (`p = 14`) and `q = 7` (`p = 20`), translating the special vertex to `0` and
     unit-scaling in `ZMod p` reduces avoidance to tiny certified skip-bounded sublist DFS checks.

3. **Explicit Finite Base Colorings for `q = 4` (`K_13`) and `q = 5` (`K_21`):**
   - `q = 4`: a balanced `6`-coloring of `K_13` (degree `2`) avoiding rainbow `K_4`.
   - `q = 5`: a `Z_7`-invariant 3-partite balanced `10`-coloring of `K_21` (degree `2`) avoiding
     rainbow `K_5`.

## Prior Art & Scholarly Attribution

- **Erdos & Tuza** (*Ann. Discrete Math.* 55 (1993), 81–88) formulated the balanced rainbow
  subgraph problem (Erdos Problem 811).
- **Axenovich & Clemen** (*J. Graph Theory* 106 (2024), 57–66, `arXiv:2209.13867`) posed the
  all-cliques conjecture (`q ≥ 4`, Conjecture 1.3) and proved it for `q ≥ 10` with
  `q ≡ 2, 3 (mod 4)` (odd `m = q.choose 2`), as well as for almost all clique orders.
- **Clemen & Wagner** (*Electron. J. Combin.* 30 (2023), P3.17, `arXiv:2303.15476`) resolved
  `q = 4` (`K_{13^k}`), formalized in Lean 4 by **Gonzalo Olivares Velazquez**
  (`GurdjieffTrader/lean-aportes`, `PALOMAR-2026-12-19-000293`, Dec 2026).
- **Kenta Kitamura** (`KitaKen1/erdos-811-lean`, Sept 15, 2026) gave an earlier public Lean 4
  proof of the all-cliques conjecture using custom pre-`formal-conjectures` definitions,
  multi-file staged LRAT certificates for `q = 9` (`K_73`), and first-moment probabilistic
  pairing of cyclic distance classes on `K_{4m+1}` for `q ≥ 12`; **Ansatz / Junyi Zhang et al.**
  (`arXiv:2610.02945`, Oct 2026, Appendix B) reported the same 3-regime `R_q ∈ {m+1, 2m+1, 4m+1}`
  construction; **`6l5uar`** (`6l5uar/erdos-811`, Dec 2026) and **Samson Fraser**
  (`samsonmaximus/c6-proof`, Dec 2026) gave Lean proofs for `q ≥ 10` and `q ∈ {5, 6}`.
- **Present Module:** Provides an independent, deterministic, single-file pure-kernel proof of
  the verbatim `FormalConjectures/ErdosProblems/811.lean` target
  `Erdos811.erdos_811.variants.cliques_conjecture` via the new parity-uniform quadratic coloring
  `sqColor` on `(ZMod (m - 1))^2` covering every `q ≥ 6` uniformly (closing all `q ≥ 8` by
  elementary difference counting without probabilistic pairing or LRAT files).
-/

open Filter SimpleGraph

namespace SimpleGraph

/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

end SimpleGraph

namespace Erdos811

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`. -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

end Erdos811

namespace Erdos811Proof

open Finset Erdos811

/-! ## Section 1: Abstract Balancedness, Rainbow Avoidance, and Lexicographic Blow-Up -/

/-- Abstract balancedness of a `TopEdgeLabeling` on an arbitrary vertex and color type. -/
def IsBalancedOn {V K : Type*} (C : TopEdgeLabeling V K) (d : ℕ) : Prop :=
  ∀ (c : K) (v : V), ((C.labelGraph c).neighborSet v).ncard = d

/-- Avoidance of rainbow copies of `K_q`. -/
def AvoidsRainbowClique {V K : Type*} (C : TopEdgeLabeling V K) (q : ℕ) : Prop :=
  ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C

private lemma ncard_neighborSet_eq_card_filter {V K : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq K] (C : TopEdgeLabeling V K) (c : K) (v : V) :
    ((C.labelGraph c).neighborSet v).ncard =
      (Finset.univ.filter (fun u : V => ∃ h : v ≠ u, C.get v u h = c)).card := by
  have hset : (C.labelGraph c).neighborSet v =
      ↑(Finset.univ.filter (fun u : V => ∃ h : v ≠ u, C.get v u h = c)) := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hset, Set.ncard_coe_finset]

private lemma card_edgeSet_top_fin (q : ℕ) :
    ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard = q.choose 2 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma isRainbow_get_ne {V K : Type*} {q : ℕ} {C : TopEdgeLabeling V K}
    {f : (⊤ : SimpleGraph (Fin q)).Copy ⊤} (hR : IsRainbow f.toHom C)
    {i₁ j₁ i₂ j₂ : Fin q} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (heq : C.get (f i₁) (f j₁) (f.injective.ne h₁) = C.get (f i₂) (f j₂) (f.injective.ne h₂)) :
    s(i₁, j₁) = s(i₂, j₂) := by
  have h1' : s(i₁, j₁) ∈ (⊤ : SimpleGraph (Fin q)).edgeSet := by
    simpa [SimpleGraph.mem_edgeSet] using h₁
  have h2' : s(i₂, j₂) ∈ (⊤ : SimpleGraph (Fin q)).edgeSet := by
    simpa [SimpleGraph.mem_edgeSet] using h₂
  have hpb : EdgeLabeling.pullback C f.toHom ⟨s(i₁, j₁), h1'⟩ =
      EdgeLabeling.pullback C f.toHom ⟨s(i₂, j₂), h2'⟩ := by
    change C ⟨s(f i₁, f j₁), _⟩ = C ⟨s(f i₂, f j₂), _⟩
    exact heq
  exact congrArg Subtype.val (hR hpb)

private def relabelColoring {V V' K K' : Type*} (C : TopEdgeLabeling V K)
    (eV : V' ≃ V) (eK : K ≃ K') : TopEdgeLabeling V' K' :=
  EdgeLabeling.mk
    (fun x y h => eK (C.get (eV x) (eV y) (eV.injective.ne h)))
    (fun x y h => congrArg eK (EdgeLabeling.get_comm (eV x) (eV y) (eV.injective.ne h.symm)))

private lemma relabelColoring_balanced {V V' K K' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] [DecidableEq K] [DecidableEq K']
    {C : TopEdgeLabeling V K} {d : ℕ} (hB : IsBalancedOn C d)
    (eV : V' ≃ V) (eK : K ≃ K') :
    IsBalancedOn (relabelColoring C eV eK) d := by
  intro c' v'
  rw [ncard_neighborSet_eq_card_filter]
  have hbal := hB (eK.symm c') (eV v')
  rw [ncard_neighborSet_eq_card_filter] at hbal
  rw [← hbal]
  refine Finset.card_bij (fun u' _ => eV u') ?_ ?_ ?_
  · intro u' hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
    rcases hu' with ⟨hne, hcol⟩
    refine ⟨eV.injective.ne hne, ?_⟩
    simp only [relabelColoring, EdgeLabeling.get_mk] at hcol
    exact (eK.eq_symm_apply).2 hcol
  · intro u₁ _ u₂ _ h
    exact eV.injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hne, hcol⟩
    refine ⟨eV.symm u, ?_, eV.apply_symm_apply u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne' : v' ≠ eV.symm u := by
      intro heq
      apply hne
      rw [heq, eV.apply_symm_apply]
    refine ⟨hne', ?_⟩
    simp only [relabelColoring, EdgeLabeling.get_mk]
    have heq2 : C.get (eV v') (eV (eV.symm u)) (eV.injective.ne hne') =
        C.get (eV v') u hne := by
      simp [EdgeLabeling.get]
    rw [heq2, hcol, eK.apply_symm_apply]

private lemma relabelColoring_avoids {V V' K K' : Type*} {q : ℕ}
    {C : TopEdgeLabeling V K} (hA : AvoidsRainbowClique C q)
    (eV : V' ≃ V) (eK : K ≃ K') :
    AvoidsRainbowClique (relabelColoring C eV eK) q := by
  intro f hR
  let g : (⊤ : SimpleGraph (Fin q)).Copy ⊤ :=
    { toHom := ⟨fun i => eV (f i), fun {_ _} h => eV.injective.ne (f.injective.ne h)⟩
      injective' := eV.injective.comp f.injective }
  apply hA g
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
  induction e₁ using Sym2.inductionOn with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.inductionOn with
    | _ a₂ b₂ =>
      have ha₁ : a₁ ≠ b₁ := by simpa [SimpleGraph.mem_edgeSet] using he₁
      have ha₂ : a₂ ≠ b₂ := by simpa [SimpleGraph.mem_edgeSet] using he₂
      have h1 : C.get (eV (f a₁)) (eV (f b₁)) (eV.injective.ne (f.injective.ne ha₁)) =
          C.get (eV (f a₂)) (eV (f b₂)) (eV.injective.ne (f.injective.ne ha₂)) := hEq
      have h2 : (relabelColoring C eV eK).get (f a₁) (f b₁) (f.injective.ne ha₁) =
          (relabelColoring C eV eK).get (f a₂) (f b₂) (f.injective.ne ha₂) := by
        simp only [relabelColoring, EdgeLabeling.get_mk]
        exact congrArg eK h1
      exact Subtype.ext (isRainbow_get_ne hR ha₁ ha₂ h2)

/-- Binary lexicographic product of two edge labelings on `V₁ × V₂`. -/
def lexProd {V₁ V₂ K : Type*} [DecidableEq V₁]
    (C₁ : TopEdgeLabeling V₁ K) (C₂ : TopEdgeLabeling V₂ K) :
    TopEdgeLabeling (V₁ × V₂) K :=
  EdgeLabeling.mk
    (fun a b hab =>
      if h : a.1 = b.1 then C₂.get a.2 b.2 (fun h2 => hab (Prod.ext h h2))
      else C₁.get a.1 b.1 h)
    (fun a b _ => by
      by_cases h : a.1 = b.1
      · rw [dif_pos h, dif_pos h.symm]
        exact EdgeLabeling.get_comm a.2 b.2 _
      · have h' : ¬ b.1 = a.1 := fun hba => h hba.symm
        rw [dif_neg h, dif_neg h']
        exact EdgeLabeling.get_comm a.1 b.1 h')

private lemma lexProd_balanced {V₁ V₂ K : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq K]
    {C₁ : TopEdgeLabeling V₁ K} {C₂ : TopEdgeLabeling V₂ K} {d₁ d₂ : ℕ}
    (hB₁ : IsBalancedOn C₁ d₁) (hB₂ : IsBalancedOn C₂ d₂) :
    IsBalancedOn (lexProd C₁ C₂) (d₁ * Fintype.card V₂ + d₂) := by
  intro c v
  rw [ncard_neighborSet_eq_card_filter]
  let S := Finset.univ.filter (fun u : V₁ × V₂ => ∃ h : v ≠ u, (lexProd C₁ C₂).get v u h = c)
  let S₁ := Finset.univ.filter (fun u : V₁ => ∃ h : v.1 ≠ u, C₁.get v.1 u h = c)
  let S₂ := Finset.univ.filter (fun u : V₂ => ∃ h : v.2 ≠ u, C₂.get v.2 u h = c)
  have hS₁ : S₁.card = d₁ := by
    have h := hB₁ c v.1
    rwa [ncard_neighborSet_eq_card_filter] at h
  have hS₂ : S₂.card = d₂ := by
    have h := hB₂ c v.2
    rwa [ncard_neighborSet_eq_card_filter] at h
  let A := S₁ ×ˢ (Finset.univ : Finset V₂)
  let B := ({v.1} : Finset V₁) ×ˢ S₂
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    simp only [A, B, S₁, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at huA huB
    exact huA.1.1 huB.1.symm
  have hEq : S = A ∪ B := by
    ext u
    simp only [S, A, B, S₁, S₂, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, and_true]
    constructor
    · rintro ⟨hne, hcol⟩
      simp only [lexProd, EdgeLabeling.get_mk] at hcol
      by_cases h1 : v.1 = u.1
      · right
        rw [dif_pos h1] at hcol
        have h2 : v.2 ≠ u.2 := fun h2 => hne (Prod.ext h1 h2)
        exact ⟨h1.symm, h2, hcol⟩
      · left
        rw [dif_neg h1] at hcol
        exact ⟨h1, hcol⟩
    · rintro (⟨h1, hcol⟩ | ⟨heq1, h2, hcol⟩)
      · have hne : v ≠ u := fun h => h1 (congrArg Prod.fst h)
        refine ⟨hne, ?_⟩
        simp only [lexProd, EdgeLabeling.get_mk]
        rw [dif_neg h1]
        exact hcol
      · have hne : v ≠ u := fun h => h2 (congrArg Prod.snd h)
        have h1 : v.1 = u.1 := heq1.symm
        refine ⟨hne, ?_⟩
        simp only [lexProd, EdgeLabeling.get_mk]
        rw [dif_pos h1]
        exact hcol
  change S.card = d₁ * Fintype.card V₂ + d₂
  rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_singleton, one_mul, Finset.card_univ, hS₁, hS₂]

private lemma lexProd_avoids {V₁ V₂ K : Type*} [DecidableEq V₁] {q : ℕ}
    {C₁ : TopEdgeLabeling V₁ K} {C₂ : TopEdgeLabeling V₂ K}
    (hA₁ : AvoidsRainbowClique C₁ q) (hA₂ : AvoidsRainbowClique C₂ q) :
    AvoidsRainbowClique (lexProd C₁ C₂) q := by
  intro f hR
  by_cases hconst : ∀ i j : Fin q, (f i).1 = (f j).1
  · have hinj2 : Function.Injective (fun i : Fin q => (f i).2) := by
      intro i j hij
      exact f.injective (Prod.ext (hconst i j) hij)
    let g : (⊤ : SimpleGraph (Fin q)).Copy ⊤ :=
      { toHom := ⟨fun i => (f i).2, fun {_ _} h => hinj2.ne h⟩
        injective' := hinj2 }
    apply hA₂ g
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    induction e₁ using Sym2.inductionOn with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        have ha₁ : a₁ ≠ b₁ := by simpa [SimpleGraph.mem_edgeSet] using he₁
        have ha₂ : a₂ ≠ b₂ := by simpa [SimpleGraph.mem_edgeSet] using he₂
        have hEq' : C₂.get (f a₁).2 (f b₁).2 (hinj2.ne ha₁) =
            C₂.get (f a₂).2 (f b₂).2 (hinj2.ne ha₂) := hEq
        have h1 : (lexProd C₁ C₂).get (f a₁) (f b₁) (f.injective.ne ha₁) =
            (lexProd C₁ C₂).get (f a₂) (f b₂) (f.injective.ne ha₂) := by
          simp only [lexProd, EdgeLabeling.get_mk]
          rw [dif_pos (hconst a₁ b₁), dif_pos (hconst a₂ b₂)]
          exact hEq'
        exact Subtype.ext (isRainbow_get_ne hR ha₁ ha₂ h1)
  · by_cases hinj1 : Function.Injective (fun i : Fin q => (f i).1)
    · let g : (⊤ : SimpleGraph (Fin q)).Copy ⊤ :=
        { toHom := ⟨fun i => (f i).1, fun {_ _} h => hinj1.ne h⟩
          injective' := hinj1 }
      apply hA₁ g
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      induction e₁ using Sym2.inductionOn with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with
        | _ a₂ b₂ =>
          have ha₁ : a₁ ≠ b₁ := by simpa [SimpleGraph.mem_edgeSet] using he₁
          have ha₂ : a₂ ≠ b₂ := by simpa [SimpleGraph.mem_edgeSet] using he₂
          have hEq' : C₁.get (f a₁).1 (f b₁).1 (hinj1.ne ha₁) =
              C₁.get (f a₂).1 (f b₂).1 (hinj1.ne ha₂) := hEq
          have h1 : (lexProd C₁ C₂).get (f a₁) (f b₁) (f.injective.ne ha₁) =
              (lexProd C₁ C₂).get (f a₂) (f b₂) (f.injective.ne ha₂) := by
            simp only [lexProd, EdgeLabeling.get_mk]
            rw [dif_neg (hinj1.ne ha₁), dif_neg (hinj1.ne ha₂)]
            exact hEq'
          exact Subtype.ext (isRainbow_get_ne hR ha₁ ha₂ h1)
    · simp only [Function.Injective, not_forall] at hinj1
      rcases hinj1 with ⟨i₁, i₂, h12eq, h12ne⟩
      push Not at hconst
      rcases hconst with ⟨j₁, j₂, hjne⟩
      have hex : ∃ i₃ : Fin q, (f i₃).1 ≠ (f i₁).1 := by
        by_cases h : (f j₁).1 = (f i₁).1
        · exact ⟨j₂, fun hj2 => hjne (h.trans hj2.symm)⟩
        · exact ⟨j₁, h⟩
      rcases hex with ⟨i₃, hi₃⟩
      have h13 : i₁ ≠ i₃ := fun h => hi₃ (congrArg (fun t => (f t).1) h.symm)
      have h23 : i₂ ≠ i₃ := fun h => hi₃ ((congrArg (fun t => (f t).1) h.symm).trans h12eq.symm)
      have hcol : (lexProd C₁ C₂).get (f i₁) (f i₃) (f.injective.ne h13) =
          (lexProd C₁ C₂).get (f i₂) (f i₃) (f.injective.ne h23) := by
        have hne1 : (f i₁).1 ≠ (f i₃).1 := hi₃.symm
        have hne2 : (f i₂).1 ≠ (f i₃).1 := by rw [← h12eq]; exact hi₃.symm
        simp only [lexProd, EdgeLabeling.get_mk]
        rw [dif_neg hne1, dif_neg hne2]
        simp [EdgeLabeling.get, h12eq]
      have hsym := isRainbow_get_ne hR h13 h23 hcol
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
      · exact h12ne h
      · exact h13 h

private lemma dvd_pred_of_modEq_one {N m : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hmod : N ≡ 1 [MOD m]) :
    m ∣ N - 1 := by
  by_cases hm1 : m = 1
  · subst hm1; exact one_dvd _
  · have h1 : N % m = 1 := by
      have h : N % m = 1 % m := hmod
      rwa [Nat.mod_eq_of_lt (by omega : 1 < m)] at h
    have h2 : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
    exact ⟨N / m, by omega⟩

private lemma exists_balanced_avoid_pow {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {q N m : ℕ}
    (hV : Fintype.card V = N) (hK : Fintype.card K = m)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hmod : N ≡ 1 [MOD m])
    (C : TopEdgeLabeling V K)
    (hB : IsBalancedOn C ((N - 1) / m)) (hA : AvoidsRainbowClique C q) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ Ck : TopEdgeLabeling (Fin (N ^ k)) (Fin m),
        IsBalanced Ck ∧ AvoidsRainbowClique Ck q := by
  have hdvdN : m ∣ N - 1 := dvd_pred_of_modEq_one hm hN hmod
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hN1 : N ^ 1 = N := pow_one N
      let eV : Fin (N ^ 1) ≃ V := (finCongr hN1).trans (Fintype.equivFinOfCardEq hV).symm
      let eK : K ≃ Fin m := Fintype.equivFinOfCardEq hK
      refine ⟨relabelColoring C eV eK, ?_, relabelColoring_avoids hA eV eK⟩
      intro i v
      rw [relabelColoring_balanced hB eV eK i v, pow_one]
    | succ k' =>
      rcases ih (by omega) with ⟨Ck, hBk, hAk⟩
      have hmodk : N ^ (k' + 1) ≡ 1 [MOD m] := by
        simpa [one_pow] using hmod.pow (k' + 1)
      have hNk : 1 ≤ N ^ (k' + 1) := Nat.one_le_pow _ _ hN
      have hdvdNk : m ∣ N ^ (k' + 1) - 1 := dvd_pred_of_modEq_one hm hNk hmodk
      let eK : K ≃ Fin m := Fintype.equivFinOfCardEq hK
      let C₁ : TopEdgeLabeling V (Fin m) := relabelColoring C (Equiv.refl V) eK
      have hB₁ : IsBalancedOn C₁ ((N - 1) / m) := relabelColoring_balanced hB (Equiv.refl V) eK
      have hA₁ : AvoidsRainbowClique C₁ q := relabelColoring_avoids hA (Equiv.refl V) eK
      let Cprod := lexProd C₁ Ck
      have hBprod : IsBalancedOn Cprod (((N - 1) / m) * (N ^ (k' + 1)) + (N ^ (k' + 1) - 1) / m) := by
        have := lexProd_balanced hB₁ hBk
        simpa [Fintype.card_fin] using this
      have hAprod : AvoidsRainbowClique Cprod q := lexProd_avoids hA₁ hAk
      have hdeg : ((N - 1) / m) * (N ^ (k' + 1)) + (N ^ (k' + 1) - 1) / m =
          (N ^ (k' + 2) - 1) / m := by
        rcases hdvdN with ⟨a, ha⟩
        rcases hdvdNk with ⟨b, hb⟩
        have hm0 : 0 < m := by omega
        have h1 : (N - 1) / m = a := by rw [ha, Nat.mul_div_cancel_left _ hm0]
        have h2 : (N ^ (k' + 1) - 1) / m = b := by rw [hb, Nat.mul_div_cancel_left _ hm0]
        rw [h1, h2]
        have hnum : N ^ (k' + 2) - 1 = m * (a * N ^ (k' + 1) + b) := by
          have hpow : N ^ (k' + 2) = N * N ^ (k' + 1) := pow_succ' N (k' + 1)
          have hN1 : N = m * a + 1 := by omega
          have hNk1 : N ^ (k' + 1) = m * b + 1 := by omega
          have hprod1 : 1 ≤ N * N ^ (k' + 1) := by rw [← hpow]; exact Nat.one_le_pow _ _ hN
          rw [hpow]
          zify [hprod1]
          have hN1z : (N : ℤ) = m * a + 1 := by exact_mod_cast hN1
          have hNk1z : (N ^ (k' + 1) : ℤ) = m * b + 1 := by exact_mod_cast hNk1
          nlinarith
        rw [hnum, Nat.mul_div_cancel_left _ hm0]
      rw [hdeg] at hBprod
      have hcardProd : Fintype.card (V × Fin (N ^ (k' + 1))) = N ^ (k' + 2) := by
        rw [Fintype.card_prod, hV, Fintype.card_fin, ← pow_succ']
      let eV : Fin (N ^ (k' + 2)) ≃ V × Fin (N ^ (k' + 1)) :=
        (Fintype.equivFinOfCardEq hcardProd).symm
      refine ⟨relabelColoring Cprod eV (Equiv.refl (Fin m)), ?_,
        relabelColoring_avoids hAprod eV (Equiv.refl (Fin m))⟩
      exact relabelColoring_balanced hBprod eV (Equiv.refl (Fin m))

/-- Master reduction: a single balanced rainbow-`K_q`-free base coloring of `K_N` (`N ≥ 2`,
`N ≡ 1 [MOD q.choose 2]`) refutes `HasRainbowProperty (⊤ : SimpleGraph (Fin q))`. -/
theorem not_hasRainbowProperty_of_base {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {q N : ℕ}
    (hq : 2 ≤ q) (hV : Fintype.card V = N) (hK : Fintype.card K = q.choose 2)
    (hN2 : 2 ≤ N) (hmod : N ≡ 1 [MOD q.choose 2])
    (C : TopEdgeLabeling V K)
    (hB : IsBalancedOn C ((N - 1) / q.choose 2)) (hA : AvoidsRainbowClique C q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  intro hRP
  rw [HasRainbowProperty, Filter.eventually_atTop] at hRP
  rcases hRP with ⟨N₀, hN₀⟩
  have hm : 1 ≤ q.choose 2 := by
    have : (2 : ℕ).choose 2 ≤ q.choose 2 := Nat.choose_le_choose 2 hq
    simpa using this
  let k := N₀ + 1
  have hk : 1 ≤ k := by omega
  rcases exists_balanced_avoid_pow hV hK hm (by omega) hmod C hB hA k hk with ⟨Ck, hBk, hAk⟩
  have hge : N₀ ≤ N ^ k := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ N ^ k := Nat.pow_le_pow_left hN2 k
    omega
  have hmodk : N ^ k ≡ 1 [MOD ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard] := by
    rw [card_edgeSet_top_fin]
    simpa [one_pow] using hmod.pow k
  have hcardE : ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard = q.choose 2 := card_edgeSet_top_fin q
  let eE : Fin (q.choose 2) ≃ Fin ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard :=
    finCongr hcardE.symm
  let Ck' : TopEdgeLabeling (Fin (N ^ k)) (Fin ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard) :=
    relabelColoring Ck (Equiv.refl (Fin (N ^ k))) eE
  have hBk' : IsBalanced Ck' := by
    have h1 := relabelColoring_balanced hBk (Equiv.refl (Fin (N ^ k))) eE
    intro i v
    rw [h1 i v, hcardE]
  have hAk' : AvoidsRainbowClique Ck' q :=
    relabelColoring_avoids hAk (Equiv.refl (Fin (N ^ k))) eE
  rcases hN₀ (N ^ k) hge hmodk Ck' hBk' with ⟨f, hf⟩
  exact hAk' f hf

/-! ## Section 2: Universal Quadratic Coloring `sqColor` on `ZMod p × ZMod p` -/

/-- Universal balanced `(p + 1)`-coloring of `K_{p^2}` on `ZMod p × ZMod p`. -/
def sqColor (p : ℕ) [NeZero p] : TopEdgeLabeling (ZMod p × ZMod p) (ZMod p ⊕ Unit) :=
  EdgeLabeling.mk
    (fun a b _ =>
      if a.1 = b.1 then Sum.inl (2 * a.1)
      else if a.2 = b.2 then Sum.inr ()
      else Sum.inl (a.1 + b.1))
    (fun a b _ => by
      by_cases h1 : a.1 = b.1
      · simp [h1]
      · have h1' : b.1 ≠ a.1 := Ne.symm h1
        by_cases h2 : a.2 = b.2
        · simp [h1, h1', h2]
        · have h2' : b.2 ≠ a.2 := Ne.symm h2
          simp [h1, h1', h2, h2', add_comm])

private lemma sqColor_balanced (p : ℕ) [NeZero p] :
    IsBalancedOn (sqColor p) (p - 1) := by
  intro c a
  rw [ncard_neighborSet_eq_card_filter]
  have hp : Fintype.card (ZMod p) = p := ZMod.card p
  cases c with
  | inr u =>
    cases u
    have hcard : (Finset.univ.filter (fun x : ZMod p => x ≠ a.1)).card = p - 1 := by
      have : (Finset.univ.filter (fun x : ZMod p => x ≠ a.1)) = Finset.univ.erase a.1 := by
        ext x; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hp]
    rw [← hcard]
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rcases hb with ⟨_, hcol⟩
      simp only [sqColor, EdgeLabeling.get_mk] at hcol
      by_cases h1 : a.1 = b.1
      · simp [h1] at hcol
      · exact Ne.symm h1
    · intro b₁ hb₁ b₂ hb₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      rcases hb₁ with ⟨_, hc₁⟩; rcases hb₂ with ⟨_, hc₂⟩
      simp only [sqColor, EdgeLabeling.get_mk] at hc₁ hc₂
      have hy₁ : a.2 = b₁.2 := by
        by_cases h1 : a.1 = b₁.1
        · simp [h1] at hc₁
        · by_cases h2 : a.2 = b₁.2
          · exact h2
          · simp [h1, h2] at hc₁
      have hy₂ : a.2 = b₂.2 := by
        by_cases h1 : a.1 = b₂.1
        · simp [h1] at hc₂
        · by_cases h2 : a.2 = b₂.2
          · exact h2
          · simp [h1, h2] at hc₂
      exact Prod.ext hEq (hy₁.symm.trans hy₂)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x, a.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : a ≠ (x, a.2) := fun h => hx (congrArg Prod.fst h).symm
      refine ⟨hne, ?_⟩
      simp [sqColor, EdgeLabeling.get_mk, Ne.symm hx]
  | inl z =>
    have hcard : (Finset.univ.filter (fun y : ZMod p => y ≠ a.2)).card = p - 1 := by
      have : (Finset.univ.filter (fun y : ZMod p => y ≠ a.2)) = Finset.univ.erase a.2 := by
        ext y; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hp]
    rw [← hcard]
    by_cases hz : z = 2 * a.1
    · subst hz
      refine Finset.card_bij (fun b _ => b.2) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rcases hb with ⟨hne, hcol⟩
        simp only [sqColor, EdgeLabeling.get_mk] at hcol
        by_cases h1 : a.1 = b.1
        · intro hy
          exact hne (Prod.ext h1 hy.symm)
        · by_cases h2 : a.2 = b.2
          · simp [h1, h2] at hcol
          · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at hcol
            have : b.1 = a.1 := by
              rw [two_mul] at hcol
              exact add_left_cancel hcol
            exact False.elim (h1 this.symm)
      · intro b₁ hb₁ b₂ hb₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        rcases hb₁ with ⟨_, hc₁⟩; rcases hb₂ with ⟨_, hc₂⟩
        simp only [sqColor, EdgeLabeling.get_mk] at hc₁ hc₂
        have hx₁ : b₁.1 = a.1 := by
          by_cases h1 : a.1 = b₁.1
          · exact h1.symm
          · by_cases h2 : a.2 = b₁.2
            · simp [h1, h2] at hc₁
            · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at hc₁
              rw [two_mul] at hc₁
              exact add_left_cancel hc₁
        have hx₂ : b₂.1 = a.1 := by
          by_cases h1 : a.1 = b₂.1
          · exact h1.symm
          · by_cases h2 : a.2 = b₂.2
            · simp [h1, h2] at hc₂
            · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at hc₂
              rw [two_mul] at hc₂
              exact add_left_cancel hc₂
        exact Prod.ext (hx₁.trans hx₂.symm) hEq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(a.1, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : a ≠ (a.1, y) := fun h => hy (congrArg Prod.snd h).symm
        exact ⟨hne, by simp [sqColor, EdgeLabeling.get_mk]⟩
    · refine Finset.card_bij (fun b _ => b.2) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rcases hb with ⟨_, hcol⟩
        simp only [sqColor, EdgeLabeling.get_mk] at hcol
        by_cases h1 : a.1 = b.1
        · rw [if_pos h1] at hcol
          exact False.elim (hz (Sum.inl.inj hcol).symm)
        · by_cases h2 : a.2 = b.2
          · simp [h1, h2] at hcol
          · exact Ne.symm h2
      · intro b₁ hb₁ b₂ hb₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        rcases hb₁ with ⟨_, hc₁⟩; rcases hb₂ with ⟨_, hc₂⟩
        simp only [sqColor, EdgeLabeling.get_mk] at hc₁ hc₂
        have hx₁ : b₁.1 = z - a.1 := by
          by_cases h1 : a.1 = b₁.1
          · rw [if_pos h1] at hc₁
            exact False.elim (hz (Sum.inl.inj hc₁).symm)
          · by_cases h2 : a.2 = b₁.2
            · simp [h1, h2] at hc₁
            · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at hc₁
              linear_combination hc₁
        have hx₂ : b₂.1 = z - a.1 := by
          by_cases h1 : a.1 = b₂.1
          · rw [if_pos h1] at hc₂
            exact False.elim (hz (Sum.inl.inj hc₂).symm)
          · by_cases h2 : a.2 = b₂.2
            · simp [h1, h2] at hc₂
            · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at hc₂
              linear_combination hc₂
        exact Prod.ext (hx₁.trans hx₂.symm) hEq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hxa : a.1 ≠ z - a.1 := by
          intro heq
          apply hz
          linear_combination -heq
        refine ⟨(z - a.1, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : a ≠ (z - a.1, y) := fun h => hxa (congrArg Prod.fst h)
        refine ⟨hne, ?_⟩
        simp only [sqColor, EdgeLabeling.get_mk, hxa, Ne.symm hy, ↓reduceIte, Sum.inl.injEq]
        exact add_sub_cancel a.1 z

/-- Any rainbow `K_q` (`q ≥ 4`) in `sqColor p` has injective first coordinate and at most one
`Sum.inr ()` edge. -/
private lemma sqColor_rainbow_proj_inj {p q : ℕ} [NeZero p] (hq : 4 ≤ q)
    {f : (⊤ : SimpleGraph (Fin q)).Copy ⊤} (hR : IsRainbow f.toHom (sqColor p)) :
    Function.Injective (fun i : Fin q => (f i).1) ∧
    (∀ i₁ j₁ i₂ j₂ : Fin q, i₁ ≠ j₁ → i₂ ≠ j₂ →
      (f i₁).2 = (f j₁).2 → (f i₂).2 = (f j₂).2 → s(i₁, j₁) = s(i₂, j₂)) := by
  have hstar_uniq : ∀ i₁ j₁ i₂ j₂ : Fin q, i₁ ≠ j₁ → i₂ ≠ j₂ →
      (f i₁).1 ≠ (f j₁).1 → (f i₂).1 ≠ (f j₂).1 →
      (f i₁).2 = (f j₁).2 → (f i₂).2 = (f j₂).2 → s(i₁, j₁) = s(i₂, j₂) := by
    intro i₁ j₁ i₂ j₂ h1 h2 hx1 hx2 hy1 hy2
    have hcol : (sqColor p).get (f i₁) (f j₁) (f.injective.ne h1) =
        (sqColor p).get (f i₂) (f j₂) (f.injective.ne h2) := by
      simp [sqColor, EdgeLabeling.get_mk, hx1, hx2, hy1, hy2]
    exact isRainbow_get_ne hR h1 h2 hcol
  have hinj : Function.Injective (fun i : Fin q => (f i).1) := by
    intro i₁ i₂ hx12
    dsimp only at hx12
    by_contra h12
    have hother_x : ∀ i₃ : Fin q, i₃ ≠ i₁ → i₃ ≠ i₂ → (f i₃).1 ≠ (f i₁).1 := by
      intro i₃ h31 h32 hx31
      have hcol : (sqColor p).get (f i₁) (f i₂) (f.injective.ne h12) =
          (sqColor p).get (f i₁) (f i₃) (f.injective.ne h31.symm) := by
        simp only [sqColor, EdgeLabeling.get_mk]
        rw [if_pos hx12, if_pos hx31.symm]
      have hsym := isRainbow_get_ne hR h12 h31.symm hcol
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact h32 h.symm
      · exact h31 h.symm
    have hother_y : ∀ i₃ : Fin q, i₃ ≠ i₁ → i₃ ≠ i₂ →
        (f i₃).2 = (f i₁).2 ∨ (f i₃).2 = (f i₂).2 := by
      intro i₃ h31 h32
      by_contra hny
      push Not at hny
      have hx31 := hother_x i₃ h31 h32
      have hx32 : (f i₃).1 ≠ (f i₂).1 := by rw [← hx12]; exact hx31
      have hcol : (sqColor p).get (f i₁) (f i₃) (f.injective.ne h31.symm) =
          (sqColor p).get (f i₂) (f i₃) (f.injective.ne h32.symm) := by
        simp only [sqColor, EdgeLabeling.get_mk]
        rw [if_neg hx31.symm, if_neg hny.1.symm, if_neg hx32.symm, if_neg hny.2.symm, hx12]
      have hsym := isRainbow_get_ne hR h31.symm h32.symm hcol
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
      · exact h12 h
      · exact h31 h.symm
    have hcard_rest : 2 ≤ ((Finset.univ.erase i₁).erase i₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    obtain ⟨i₃, hi₃, i₄, hi₄, h34⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ.erase i₁).erase i₂).card)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi₃ hi₄
    have hex_star : ∀ k : Fin q, k ≠ i₁ → k ≠ i₂ →
        ∃ a ∈ ({i₁, i₂} : Finset (Fin q)), k ≠ a ∧ (f k).1 ≠ (f a).1 ∧ (f k).2 = (f a).2 := by
      intro k hk1 hk2
      rcases hother_y k hk1 hk2 with hy | hy
      · exact ⟨i₁, by simp, hk1, hother_x k hk1 hk2, hy⟩
      · refine ⟨i₂, by simp, hk2, ?_, hy⟩
        rw [← hx12]; exact hother_x k hk1 hk2
    rcases hex_star i₃ hi₃.2 hi₃.1 with ⟨a₃, ha₃, hne₃, hx₃, hy₃⟩
    rcases hex_star i₄ hi₄.2 hi₄.1 with ⟨a₄, ha₄, hne₄, hx₄, hy₄⟩
    have hsym := hstar_uniq i₃ a₃ i₄ a₄ hne₃ hne₄ hx₃ hx₄ hy₃ hy₄
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
    · exact h34 h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha₄
      rcases ha₄ with rfl | rfl
      · exact hi₃.2 h
      · exact hi₃.1 h
  refine ⟨hinj, ?_⟩
  intro i₁ j₁ i₂ j₂ h1 h2 hy1 hy2
  exact hstar_uniq i₁ j₁ i₂ j₂ h1 h2 (hinj.ne h1) (hinj.ne h2) hy1 hy2

/-! ## Section 3: Sidon-Sum Cardinality Bound (All `q ≥ 8`) -/

/-- A subset `B ⊆ ZMod p` has distinct unordered pairwise sums. -/
def IsSidonSum {p : ℕ} (B : Finset (ZMod p)) : Prop :=
  ∀ x₁ ∈ B, ∀ y₁ ∈ B, ∀ x₂ ∈ B, ∀ y₂ ∈ B,
    x₁ ≠ y₁ → x₂ ≠ y₂ → x₁ + y₁ = x₂ + y₂ →
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂)

private lemma zmod_two_mul_eq_zero_unique {p : ℕ} [NeZero p] {δ₁ δ₂ : ZMod p}
    (h1 : δ₁ ≠ 0) (h2 : δ₂ ≠ 0) (h21 : 2 * δ₁ = 0) (h22 : 2 * δ₂ = 0) : δ₁ = δ₂ := by
  have hp : 0 < p := NeZero.pos p
  have hv1 : δ₁.val < p := δ₁.val_lt
  have hv2 : δ₂.val < p := δ₂.val_lt
  have hne1 : δ₁.val ≠ 0 := fun h => h1 ((ZMod.val_eq_zero δ₁).mp h)
  have hne2 : δ₂.val ≠ 0 := fun h => h2 ((ZMod.val_eq_zero δ₂).mp h)
  have hd1 : p ∣ 2 * δ₁.val := by
    have : ((2 * δ₁.val : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_mul, Nat.cast_ofNat] using h21
    exact (ZMod.natCast_eq_zero_iff (2 * δ₁.val) p).mp this
  have hd2 : p ∣ 2 * δ₂.val := by
    have : ((2 * δ₂.val : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_mul, Nat.cast_ofNat] using h22
    exact (ZMod.natCast_eq_zero_iff (2 * δ₂.val) p).mp this
  rcases hd1 with ⟨k₁, hk₁⟩
  rcases hd2 with ⟨k₂, hk₂⟩
  have hk₁0 : k₁ ≠ 0 := by rintro rfl; simp at hk₁; exact h1 hk₁
  have hk₂0 : k₂ ≠ 0 := by rintro rfl; simp at hk₂; exact h2 hk₂
  have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁0
  have hk₂_pos : 1 ≤ k₂ := Nat.pos_of_ne_zero hk₂0
  have hk₁1 : k₁ = 1 := by nlinarith
  have hk₂1 : k₂ = 1 := by nlinarith
  have hval : δ₁.val = δ₂.val := by
    rw [hk₁1, mul_one] at hk₁
    rw [hk₂1, mul_one] at hk₂
    omega
  exact (ZMod.val_injective p) hval

/-- Core Sidon-sum difference-counting inequality:
if `B ⊆ ZMod p` has all unordered pairwise sums distinct, then
`B.card * (B.card - 1) ≤ p + 2 * B.card`. -/
private lemma sidon_sum_card_bound {p : ℕ} [NeZero p] {B : Finset (ZMod p)}
    (hS : IsSidonSum B) :
    B.card * (B.card - 1) ≤ p + 2 * B.card := by
  let P := B.offDiag
  let D := (Finset.univ : Finset (ZMod p)).erase 0
  let F : ZMod p → Finset (ZMod p × ZMod p) := fun δ => P.filter (fun e => e.1 - e.2 = δ)
  let M : ZMod p → Finset (ZMod p) := fun δ => B.filter (fun x => x + δ ∈ B ∧ x - δ ∈ B)
  have hP_card : P.card = B.card * (B.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : B.card with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
  have hP_sum : P.card = ∑ δ ∈ D, (F δ).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, F, D, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter]
      constructor
      · intro he
        refine ⟨e.1 - e.2, ?_, he, rfl⟩
        have hne : e.1 ≠ e.2 := (Finset.mem_offDiag.mp he).2.2
        exact sub_ne_zero.mpr hne
      · rintro ⟨_, _, he, _⟩
        exact he
    · intro δ₁ _ δ₂ _ hne
      change Disjoint (F δ₁) (F δ₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [F, Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
  have h_order2 : ∀ δ ∈ D, 2 * δ = 0 → (F δ).card - 1 ≤ 1 := by
    intro δ _ h2δ
    suffices hle : (F δ).card ≤ 2 by omega
    by_contra hgt
    push Not at hgt
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < (F δ).card)
    have hcard1 : 1 < ((F δ).erase e₁).card := by
      rw [Finset.card_erase_of_mem he₁]; omega
    obtain ⟨e₂, he₂, e₃, he₃, h23⟩ := Finset.one_lt_card.mp hcard1
    have he₂' : e₂ ∈ F δ := Finset.mem_of_mem_erase he₂
    have he₃' : e₃ ∈ F δ := Finset.mem_of_mem_erase he₃
    have h21 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂).1
    have h31 : e₃ ≠ e₁ := (Finset.mem_erase.mp he₃).1
    simp only [F, P, Finset.mem_filter, Finset.mem_offDiag] at he₁ he₂' he₃'
    have hf_inj : ∀ a b : ZMod p × ZMod p, a.1 - a.2 = δ → b.1 - b.2 = δ → a.1 = b.1 → a = b := by
      intro a b ha hb h1
      exact Prod.ext h1 (by linear_combination h1 - ha + hb)
    have hx21 : e₂.1 ≠ e₁.1 := fun h => h21 (hf_inj e₂ e₁ he₂'.2 he₁.2 h)
    have hx31 : e₃.1 ≠ e₁.1 := fun h => h31 (hf_inj e₃ e₁ he₃'.2 he₁.2 h)
    have hx23 : e₂.1 ≠ e₃.1 := fun h => h23 (hf_inj e₂ e₃ he₂'.2 he₃'.2 h)
    have hpick : ∃ e : ZMod p × ZMod p,
        e.1 ∈ B ∧ e.2 ∈ B ∧ e.1 - e.2 = δ ∧ e.1 ≠ e₁.1 ∧ e.1 ≠ e₁.2 := by
      by_cases h : e₂.1 = e₁.2
      · exact ⟨e₃, he₃'.1.1, he₃'.1.2.1, he₃'.2, hx31, fun h3 => hx23 (h.trans h3.symm)⟩
      · exact ⟨e₂, he₂'.1.1, he₂'.1.2.1, he₂'.2, hx21, h⟩
    rcases hpick with ⟨e, heB1, heB2, hed, hne1, hne2⟩
    have hsum : e₁.1 + e.2 = e.1 + e₁.2 := by linear_combination he₁.2 - hed
    have hne_l : e₁.1 ≠ e.2 := by
      intro heq
      apply hne2
      linear_combination hed + he₁.2 + h2δ - heq
    rcases hS e₁.1 he₁.1.1 e.2 heB2 e.1 heB1 e₁.2 he₁.1.2.1 hne_l hne2 hsum with
      ⟨h, _⟩ | ⟨h, _⟩
    · exact hne1 h.symm
    · exact he₁.1.2.2 h
  have h_gen : ∀ δ ∈ D, 2 * δ ≠ 0 → (F δ).card - 1 ≤ (M δ).card := by
    intro δ _ _
    have hpair_touch : ∀ e₁ ∈ F δ, ∀ e₂ ∈ F δ, e₁ ≠ e₂ → e₁.1 = e₂.2 ∨ e₂.1 = e₁.2 := by
      intro e₁ he₁ e₂ he₂ hne
      simp only [F, P, Finset.mem_filter, Finset.mem_offDiag] at he₁ he₂
      have hxne : e₁.1 ≠ e₂.1 := by
        intro hx
        apply hne
        exact Prod.ext hx (by linear_combination hx - he₁.2 + he₂.2)
      by_contra hnt
      push Not at hnt
      have hsum : e₁.1 + e₂.2 = e₂.1 + e₁.2 := by linear_combination he₁.2 - he₂.2
      rcases hS e₁.1 he₁.1.1 e₂.2 he₂.1.2.1 e₂.1 he₂.1.1 e₁.2 he₁.1.2.1 hnt.1 hnt.2 hsum with
        ⟨h, _⟩ | ⟨h, _⟩
      · exact hxne h
      · exact he₁.1.2.2 h
    by_cases hle1 : (F δ).card ≤ 1
    · omega
    · push Not at hle1
      obtain ⟨e₁, he₁, e₂, he₂, h12⟩ := Finset.one_lt_card.mp hle1
      have hsub3 : F δ ⊆ {e₁, (e₁.1 + δ, e₁.1), (e₁.2, e₁.2 - δ)} := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases heq : e = e₁
        · exact Or.inl heq
        · rcases hpair_touch e₁ he₁ e he (Ne.symm heq) with h | h
          · right; left
            have hed : e.1 - e.2 = δ := (Finset.mem_filter.mp he).2
            exact Prod.ext (by linear_combination hed - h) h.symm
          · right; right
            have hed : e.1 - e.2 = δ := (Finset.mem_filter.mp he).2
            exact Prod.ext h (by linear_combination h - hed)
      have hcard_le3 : (F δ).card ≤ 3 := by
        calc (F δ).card ≤ ({e₁, (e₁.1 + δ, e₁.1), (e₁.2, e₁.2 - δ)} : Finset _).card :=
              Finset.card_le_card hsub3
          _ ≤ 3 := by
              calc _ ≤ ({(e₁.1 + δ, e₁.1), (e₁.2, e₁.2 - δ)} : Finset _).card + 1 :=
                    Finset.card_insert_le _ _
                _ ≤ ({(e₁.2, e₁.2 - δ)} : Finset _).card + 1 + 1 := by
                    gcongr; exact Finset.card_insert_le _ _
                _ = 3 := by simp
      have hmemM_of_touch : ∀ a b : ZMod p × ZMod p, a ∈ F δ → b ∈ F δ →
          a.1 = b.2 → a.1 ∈ M δ := by
        intro a b ha hb hab
        simp only [F, P, Finset.mem_filter, Finset.mem_offDiag] at ha hb
        simp only [M, Finset.mem_filter]
        refine ⟨ha.1.1, ?_, ?_⟩
        · have : a.1 + δ = b.1 := by linear_combination hab - hb.2
          rw [this]; exact hb.1.1
        · have : a.1 - δ = a.2 := by linear_combination ha.2
          rw [this]; exact ha.1.2.1
      by_cases hcard2 : (F δ).card = 2
      · rw [hcard2]
        have hpos : 0 < (M δ).card := by
          rcases hpair_touch e₁ he₁ e₂ he₂ h12 with h | h
          · exact Finset.card_pos.mpr ⟨e₁.1, hmemM_of_touch e₁ e₂ he₁ he₂ h⟩
          · exact Finset.card_pos.mpr ⟨e₂.1, hmemM_of_touch e₂ e₁ he₂ he₁ h⟩
        omega
      · have hcard3 : (F δ).card = 3 := by omega
        have hset3 : F δ = {e₁, (e₁.1 + δ, e₁.1), (e₁.2, e₁.2 - δ)} := by
          apply Finset.eq_of_subset_of_card_le hsub3
          rw [hcard3]
          calc ({e₁, (e₁.1 + δ, e₁.1), (e₁.2, e₁.2 - δ)} : Finset _).card
              ≤ ({(e₁.1 + δ, e₁.1), (e₁.2, e₁.2 - δ)} : Finset _).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({(e₁.2, e₁.2 - δ)} : Finset _).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp
        have hpA : (e₁.1 + δ, e₁.1) ∈ F δ := by rw [hset3]; simp
        have hpB : (e₁.2, e₁.2 - δ) ∈ F δ := by rw [hset3]; simp
        have hm1 : e₁.1 ∈ M δ := hmemM_of_touch e₁ (e₁.1 + δ, e₁.1) he₁ hpA rfl
        have hm2 : e₁.2 ∈ M δ := hmemM_of_touch (e₁.2, e₁.2 - δ) e₁ hpB he₁ rfl
        have hne12 : e₁.1 ≠ e₁.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp he₁).1).2.2
        have hcardM : 2 ≤ (M δ).card := by
          calc 2 = ({e₁.1, e₁.2} : Finset (ZMod p)).card := (Finset.card_pair hne12).symm
            _ ≤ (M δ).card := Finset.card_le_card (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption)
        omega
  let D₂ := D.filter (fun δ => 2 * δ = 0)
  let D' := D.filter (fun δ => 2 * δ ≠ 0)
  have hD₂_card : D₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro δ₁ h₁ δ₂ h₂
    simp only [D₂, D, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at h₁ h₂
    exact zmod_two_mul_eq_zero_unique h₁.1 h₂.1 h₁.2 h₂.2
  have hM_sum : ∑ δ ∈ D', (M δ).card ≤ 2 * B.card := by
    have hswap : ∑ δ ∈ D', (M δ).card =
        ∑ x ∈ B, (D'.filter (fun δ => x + δ ∈ B ∧ x - δ ∈ B)).card := by
      simp only [M, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ x ∈ B, (D'.filter (fun δ => x + δ ∈ B ∧ x - δ ∈ B)).card
        ≤ ∑ _x ∈ B, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          let Sx := D'.filter (fun δ => x + δ ∈ B ∧ x - δ ∈ B)
          change Sx.card ≤ 2
          by_cases hne : Sx.Nonempty
          · rcases hne with ⟨δ₀, hδ₀⟩
            have hsub : Sx ⊆ {δ₀, -δ₀} := by
              intro δ hδ
              simp only [Finset.mem_insert, Finset.mem_singleton]
              simp only [Sx, D', D, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true] at hδ₀ hδ
              have hne₀ : x + δ₀ ≠ x - δ₀ := by
                intro h
                apply hδ₀.1.2
                linear_combination h
              have hne1 : x + δ ≠ x - δ := by
                intro h
                apply hδ.1.2
                linear_combination h
              have hsum : (x + δ₀) + (x - δ₀) = (x + δ) + (x - δ) := by ring
              rcases hS (x + δ₀) hδ₀.2.1 (x - δ₀) hδ₀.2.2 (x + δ) hδ.2.1 (x - δ) hδ.2.2
                  hne₀ hne1 hsum with ⟨h, _⟩ | ⟨h, _⟩
              · left; linear_combination -h
              · right; linear_combination h
            calc Sx.card ≤ ({δ₀, -δ₀} : Finset (ZMod p)).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = 2 * B.card := by simp [mul_comm]
  have hD_card : D.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hD_split : ∑ δ ∈ D, ((F δ).card - 1) =
      ∑ δ ∈ D₂, ((F δ).card - 1) + ∑ δ ∈ D', ((F δ).card - 1) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not D (fun δ => 2 * δ = 0)
      (fun δ => (F δ).card - 1)).symm
    simpa [D₂, D'] using h1
  have hD₂_sum : ∑ δ ∈ D₂, ((F δ).card - 1) ≤ 1 := by
    calc ∑ δ ∈ D₂, ((F δ).card - 1)
        ≤ ∑ _δ ∈ D₂, 1 := Finset.sum_le_sum fun δ hδ =>
            h_order2 δ (Finset.mem_filter.mp hδ).1 (Finset.mem_filter.mp hδ).2
      _ = D₂.card := by simp
      _ ≤ 1 := hD₂_card
  have hD'_sum : ∑ δ ∈ D', ((F δ).card - 1) ≤ 2 * B.card := by
    calc ∑ δ ∈ D', ((F δ).card - 1)
        ≤ ∑ δ ∈ D', (M δ).card := Finset.sum_le_sum fun δ hδ =>
            h_gen δ (Finset.mem_filter.mp hδ).1 (Finset.mem_filter.mp hδ).2
      _ ≤ 2 * B.card := hM_sum
  have hp1 : 1 ≤ p := NeZero.pos p
  calc B.card * (B.card - 1) = ∑ δ ∈ D, (F δ).card := by rw [← hP_card, hP_sum]
    _ ≤ ∑ δ ∈ D, (1 + ((F δ).card - 1)) := Finset.sum_le_sum fun δ _ => by omega
    _ = D.card + ∑ δ ∈ D, ((F δ).card - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ = (p - 1) + (∑ δ ∈ D₂, ((F δ).card - 1) + ∑ δ ∈ D', ((F δ).card - 1)) := by
        rw [hD_card, hD_split]
    _ ≤ (p - 1) + (1 + 2 * B.card) := by omega
    _ = p + 2 * B.card := by omega

private lemma two_mul_choose_two (q : ℕ) : 2 * q.choose 2 = q * (q - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd

/-- Shared `sqColor` base reduction for any `q ≥ 4` and `p` with `p + 1 = q.choose 2`. -/
private lemma sqColor_base_reduction {q p : ℕ} [NeZero p] (hq : 4 ≤ q)
    (hp : p + 1 = q.choose 2) (hAvoid : AvoidsRainbowClique (sqColor p) q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  have hm2 : 2 * q.choose 2 = q * (q - 1) := two_mul_choose_two q
  have hmul : 4 * 3 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
  have hm_ge : 6 ≤ q.choose 2 := by omega
  have hp_ge : 5 ≤ p := by omega
  have hcardV : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card p]
  have hcardK : Fintype.card (ZMod p ⊕ Unit) = q.choose 2 := by
    rw [Fintype.card_sum, ZMod.card p, Fintype.card_unit]; exact hp
  have hp_sq_sub : p * p - 1 = q.choose 2 * (p - 1) := by
    zify [show 1 ≤ p * p by nlinarith, show 1 ≤ p by omega]
    have hpz : (q.choose 2 : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hp.symm
    rw [hpz]; ring
  have hmod : p * p ≡ 1 [MOD q.choose 2] := by
    have h1 : p * p = q.choose 2 * (p - 1) + 1 := by
      have : 1 ≤ p * p := by nlinarith
      omega
    rw [h1, Nat.ModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q.choose 2)]
  have hdiv : (p * p - 1) / q.choose 2 = p - 1 := by
    rw [hp_sq_sub, Nat.mul_div_cancel_left _ (by omega)]
  exact not_hasRainbowProperty_of_base (V := ZMod p × ZMod p) (K := ZMod p ⊕ Unit)
    (N := p * p) (by omega) hcardV hcardK (by nlinarith) hmod (sqColor p)
    (by rw [hdiv]; exact sqColor_balanced p) hAvoid

/-- Complete analytical proof of `¬ HasRainbowProperty K_q` for ALL `q ≥ 8`. -/
theorem not_hasRainbowProperty_ge_eight (q : ℕ) (hq : 8 ≤ q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  have hm2 : 2 * q.choose 2 = q * (q - 1) := two_mul_choose_two q
  have hmul : 8 * 7 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
  have hm_ge : 28 ≤ q.choose 2 := by omega
  let p := q.choose 2 - 1
  have hp_eq : p + 1 = q.choose 2 := by omega
  have : NeZero p := ⟨by omega⟩
  apply sqColor_base_reduction (p := p) (by omega) hp_eq
  intro f hR
  obtain ⟨hinj, hstar⟩ := sqColor_rainbow_proj_inj (by omega) hR
  have hex_i0 : ∃ i₀ : Fin q, ∀ i j : Fin q, i ≠ j → i ≠ i₀ → j ≠ i₀ → (f i).2 ≠ (f j).2 := by
    by_cases h : ∃ a b : Fin q, a ≠ b ∧ (f a).2 = (f b).2
    · rcases h with ⟨a, b, hab, hyab⟩
      refine ⟨a, fun i j hij hia hja hyij => ?_⟩
      have hsym := hstar i j a b hij hab hyij hyab
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hia h1
      · exact hja h2
    · push Not at h
      exact ⟨⟨0, by omega⟩, fun i j hij _ _ => h i j hij⟩
  rcases hex_i0 with ⟨i₀, hi₀⟩
  let S : Finset (Fin q) := Finset.univ.erase i₀
  let B : Finset (ZMod p) := S.image (fun i => (f i).1)
  have hB_card : B.card = q - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  have hB_sidon : IsSidonSum B := by
    intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hne1 hne2 hsum
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hy₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b₂, hb₂, rfl⟩
    have ha₁0 : a₁ ≠ i₀ := (Finset.mem_erase.mp ha₁).1
    have hb₁0 : b₁ ≠ i₀ := (Finset.mem_erase.mp hb₁).1
    have ha₂0 : a₂ ≠ i₀ := (Finset.mem_erase.mp ha₂).1
    have hb₂0 : b₂ ≠ i₀ := (Finset.mem_erase.mp hb₂).1
    have hab1 : a₁ ≠ b₁ := fun h => hne1 (congrArg (fun t => (f t).1) h)
    have hab2 : a₂ ≠ b₂ := fun h => hne2 (congrArg (fun t => (f t).1) h)
    have hy1 : (f a₁).2 ≠ (f b₁).2 := hi₀ a₁ b₁ hab1 ha₁0 hb₁0
    have hy2 : (f a₂).2 ≠ (f b₂).2 := hi₀ a₂ b₂ hab2 ha₂0 hb₂0
    have hcol : (sqColor p).get (f a₁) (f b₁) (f.injective.ne hab1) =
        (sqColor p).get (f a₂) (f b₂) (f.injective.ne hab2) := by
      simp [sqColor, EdgeLabeling.get_mk, hne1, hne2, hy1, hy2, hsum]
    have hsym := isRainbow_get_ne hR hab1 hab2 hcol
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hbd := sidon_sum_card_bound hB_sidon
  rw [hB_card] at hbd
  have hq2 : (q - 1) - 1 = q - 2 := by omega
  rw [hq2] at hbd
  zify [show 1 ≤ q by omega, show 2 ≤ q by omega] at hbd hm2 hp_eq
  nlinarith

/-! ## Section 4: Certified Skip-Bounded Sublist DFS for `q = 6` and `q = 7` on `sqColor` -/

/-- Fast primitive membership test on `List ℕ` using `Nat.beq`. -/
def natMem (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => Nat.beq a x || natMem a xs

private lemma natMem_eq_true_iff (a : ℕ) (xs : List ℕ) : natMem a xs = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [natMem]
  | cons x xs ih => simp [natMem, Nat.beq_eq, ih]

/-- Fast primitive count of elements of `xs` that appear in `ys`. -/
def countIn (ys : List ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if natMem x ys then 1 else 0) + countIn ys xs

private lemma countIn_eq_filter_length (ys xs : List ℕ) :
    countIn ys xs = (xs.filter (fun a => natMem a ys)).length := by
  induction xs with
  | nil => simp [countIn]
  | cons x xs ih =>
    simp only [countIn, List.filter_cons]
    cases natMem x ys <;> simp [ih, Nat.add_comm]

/-- Fast primitive test that all elements `(x + y) % p` (`y ∈ chosen`) avoid `used`. -/
def sumsDisjoint (p x : ℕ) (used : List ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys => !natMem ((x + y) % p) used && sumsDisjoint p x used ys

private lemma sumsDisjoint_eq_true_iff (p x : ℕ) (used chosen : List ℕ) :
    sumsDisjoint p x used chosen = true ↔ ∀ y ∈ chosen, (x + y) % p ∉ used := by
  induction chosen with
  | nil => simp [sumsDisjoint]
  | cons y ys ih =>
    simp [sumsDisjoint, Bool.eq_false_iff, natMem_eq_true_iff, ih]

/-- Fast primitive prepend of `(x + y) % p` (`y ∈ chosen`) onto `used`. -/
def addSums (p x : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | y :: ys, acc => addSums p x ys (((x + y) % p) :: acc)

private lemma mem_addSums_iff (p x : ℕ) (chosen acc : List ℕ) (s : ℕ) :
    s ∈ addSums p x chosen acc ↔ (∃ y ∈ chosen, (x + y) % p = s) ∨ s ∈ acc := by
  induction chosen generalizing acc with
  | nil => simp [addSums]
  | cons y ys ih =>
    simp only [addSums, ih, List.mem_cons]
    constructor
    · rintro (⟨z, hz, rfl⟩ | rfl | hacc)
      · exact Or.inl ⟨z, Or.inr hz, rfl⟩
      · exact Or.inl ⟨y, Or.inl rfl, rfl⟩
      · exact Or.inr hacc
    · rintro (⟨z, rfl | hz, rfl⟩ | hacc)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inr hacc)

/-- Skip-bounded structural sublist DFS checking that no length-`rem` sublist of `cands`
(`cands.length ≤ rem + skip`) extends `chosen` (with pairwise sums `used`) to an almost-Sidon
subset of `ZMod p`. -/
def noAlmostSidonSkip (p : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | .succ _, _, [], _, _ => true
  | rem + 1, skip, x :: xs, chosen, used =>
    let branchOk :=
      if sumsDisjoint p x used chosen then
        let chosen' := x :: chosen
        let used' := addSums p x chosen used
        if Nat.ble (countIn used' chosen') 1 then
          noAlmostSidonSkip p rem skip xs chosen' used'
        else true
      else true
    match skip with
    | 0 => branchOk
    | skip' + 1 => branchOk && noAlmostSidonSkip p (rem + 1) skip' xs chosen used

private lemma list_filter_length_le_card_zmod {p : ℕ} [NeZero p]
    {xs : List ℕ} {T : Finset (ZMod p)} (hnodup : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < p) (hmem : ∀ x ∈ xs, (x : ZMod p) ∈ T) :
    xs.length ≤ T.card := by
  have hcard : (xs.toFinset.image (fun x : ℕ => (x : ZMod p))).card ≤ T.card := by
    refine Finset.card_le_card ?_
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact hmem x (List.mem_toFinset.mp hx)
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (↑xs.toFinset : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < p := hlt a (List.mem_toFinset.mp ha)
    have hb' : b < p := hlt b (List.mem_toFinset.mp hb)
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
    exact hval
  rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard

private lemma noAlmostSidonSkip_sound {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (hS : IsSidonSum A)
    (hOv : (A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z)).card ≤ 1) :
    ∀ (cands : List ℕ) (rem skip : ℕ) (chosen used : List ℕ),
      noAlmostSidonSkip p rem skip cands chosen used = true →
      cands.length ≤ rem + skip →
      cands.Nodup →
      chosen.Nodup →
      (∀ c ∈ chosen, c < p ∧ (c : ZMod p) ∈ A) →
      (∀ x ∈ cands, x ∉ chosen) →
      (∀ s ∈ used, ∃ c₁ ∈ chosen, ∃ c₂ ∈ chosen, c₁ ≠ c₂ ∧ (c₁ + c₂) % p = s) →
      ∀ L : List ℕ,
        List.Sublist L cands →
        L.length = rem →
        (∀ x ∈ L, x < p ∧ (x : ZMod p) ∈ A) →
        False := by
  intro cands
  induction cands with
  | nil =>
    intro rem skip chosen used h _ _ _ _ _ _ L hsub hlen _
    cases rem with
    | zero => simp [noAlmostSidonSkip] at h
    | succ rem' =>
      have : L = [] := List.sublist_nil.mp hsub
      subst this; simp at hlen
  | cons x xs ih =>
    intro rem skip chosen used h hlen_le hcands_nd hch_nd hch_prop hdisj_ch hused_prop L hsub hlen hL_prop
    rw [List.nodup_cons] at hcands_nd
    simp only [List.length_cons] at hlen_le
    cases rem with
    | zero => simp [noAlmostSidonSkip] at h
    | succ rem' =>
      match L, hsub, hlen, hL_prop with
      | L, List.Sublist.cons _ hsub', hlen, hL_prop =>
        have hL_le : L.length ≤ xs.length := hsub'.length_le
        cases skip with
        | zero => omega
        | succ skip' =>
          simp only [noAlmostSidonSkip, Bool.and_eq_true] at h
          exact ih (rem' + 1) skip' chosen used h.2 (by omega) hcands_nd.2 hch_nd hch_prop
            (fun y hy => hdisj_ch y (List.mem_cons_of_mem _ hy)) hused_prop L hsub' hlen hL_prop
      | _ :: rest, List.Sublist.cons_cons _ hsub', hlen, hL_prop =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hx_prop := hL_prop x (List.mem_cons_self ..)
        have hx_not_in_ch : x ∉ chosen := hdisj_ch x (List.mem_cons_self ..)
        have hch'_nd : (x :: chosen).Nodup := List.nodup_cons.mpr ⟨hx_not_in_ch, hch_nd⟩
        have hdisj_x : ∀ y ∈ chosen, (x + y) % p ∉ used := by
          intro y hy hu
          rcases hused_prop ((x + y) % p) hu with ⟨c₁, hc₁, c₂, hc₂, hc12, hmodEq⟩
          have hy_p := hch_prop y hy
          have hc₁_p := hch_prop c₁ hc₁
          have hc₂_p := hch_prop c₂ hc₂
          have hz_eq : ((x : ZMod p) + (y : ZMod p)) = ((c₁ : ZMod p) + (c₂ : ZMod p)) := by
            have h1 : (((x + y) % p : ℕ) : ZMod p) = ((x + y : ℕ) : ZMod p) := ZMod.natCast_mod _ _
            have h2 : (((c₁ + c₂) % p : ℕ) : ZMod p) = ((c₁ + c₂ : ℕ) : ZMod p) := ZMod.natCast_mod _ _
            have h3 : (((x + y) % p : ℕ) : ZMod p) = (((c₁ + c₂) % p : ℕ) : ZMod p) :=
              congrArg (fun n : ℕ => (n : ZMod p)) hmodEq.symm
            rw [h1, h2] at h3
            simpa [Nat.cast_add] using h3
          have hxy_ne : (x : ZMod p) ≠ (y : ZMod p) := by
            intro hEq
            have hv := congrArg ZMod.val hEq
            rw [ZMod.val_natCast_of_lt hx_prop.1, ZMod.val_natCast_of_lt hy_p.1] at hv
            exact hx_not_in_ch (hv ▸ hy)
          have hc12_ne : (c₁ : ZMod p) ≠ (c₂ : ZMod p) := by
            intro hEq
            have hv := congrArg ZMod.val hEq
            rw [ZMod.val_natCast_of_lt hc₁_p.1, ZMod.val_natCast_of_lt hc₂_p.1] at hv
            exact hc12 hv
          rcases hS (x : ZMod p) hx_prop.2 (y : ZMod p) hy_p.2
              (c₁ : ZMod p) hc₁_p.2 (c₂ : ZMod p) hc₂_p.2 hxy_ne hc12_ne hz_eq with
            ⟨hxc, _⟩ | ⟨hxc, _⟩
          · have hv := congrArg ZMod.val hxc
            rw [ZMod.val_natCast_of_lt hx_prop.1, ZMod.val_natCast_of_lt hc₁_p.1] at hv
            exact hx_not_in_ch (hv ▸ hc₁)
          · have hv := congrArg ZMod.val hxc
            rw [ZMod.val_natCast_of_lt hx_prop.1, ZMod.val_natCast_of_lt hc₂_p.1] at hv
            exact hx_not_in_ch (hv ▸ hc₂)
        have hch'_prop : ∀ c ∈ x :: chosen, c < p ∧ (c : ZMod p) ∈ A := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmc
          · exact hx_prop
          · exact hch_prop c hmc
        let used' := addSums p x chosen used
        have hused'_prop : ∀ s ∈ used',
            ∃ c₁ ∈ x :: chosen, ∃ c₂ ∈ x :: chosen, c₁ ≠ c₂ ∧ (c₁ + c₂) % p = s := by
          intro s hs
          rcases (mem_addSums_iff p x chosen used s).mp hs with ⟨y, hy, rfl⟩ | hu
          · exact ⟨x, List.mem_cons_self .., y, List.mem_cons_of_mem _ hy,
              fun hxy => hx_not_in_ch (hxy ▸ hy), rfl⟩
          · rcases hused_prop s hu with ⟨c₁, hc₁, c₂, hc₂, hc12, hm⟩
            exact ⟨c₁, List.mem_cons_of_mem _ hc₁, c₂, List.mem_cons_of_mem _ hc₂, hc12, hm⟩
        have hov_x : countIn used' (x :: chosen) ≤ 1 := by
          rw [countIn_eq_filter_length]
          let T := A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z)
          have hfl_nd := hch'_nd.filter (fun a => natMem a used')
          have hle := list_filter_length_le_card_zmod (p := p) (T := T) hfl_nd
            (fun a ha => (hch'_prop a (List.mem_filter.mp ha).1).1)
            (fun a ha => by
              have ha' := List.mem_filter.mp ha
              have ha_p := hch'_prop a ha'.1
              have ha_in : a ∈ used' := (natMem_eq_true_iff a used').mp ha'.2
              rcases hused'_prop a ha_in with ⟨c₁, hc₁, c₂, hc₂, hc12, hm⟩
              have hc₁_p := hch'_prop c₁ hc₁
              have hc₂_p := hch'_prop c₂ hc₂
              simp only [T, Finset.mem_filter]
              refine ⟨ha_p.2, (c₁ : ZMod p), hc₁_p.2, (c₂ : ZMod p), hc₂_p.2, ?_, ?_⟩
              · intro hEq
                have hv := congrArg ZMod.val hEq
                rw [ZMod.val_natCast_of_lt hc₁_p.1, ZMod.val_natCast_of_lt hc₂_p.1] at hv
                exact hc12 hv
              · have h1 : (((c₁ + c₂) % p : ℕ) : ZMod p) = ((c₁ + c₂ : ℕ) : ZMod p) := ZMod.natCast_mod _ _
                have h2 : (((c₁ + c₂) % p : ℕ) : ZMod p) = (a : ZMod p) :=
                  congrArg (fun n : ℕ => (n : ZMod p)) hm
                rw [h1] at h2
                simpa [Nat.cast_add] using h2)
          exact le_trans hle hOv
        have hbr : noAlmostSidonSkip p rem' skip xs (x :: chosen) used' = true := by
          have hdisj_b : sumsDisjoint p x used chosen = true :=
            (sumsDisjoint_eq_true_iff p x used chosen).mpr hdisj_x
          have hov_b : Nat.ble (countIn used' (x :: chosen)) 1 = true := Nat.ble_eq.mpr hov_x
          have hbranch : (if sumsDisjoint p x used chosen = true then
              if Nat.ble (countIn used' (x :: chosen)) 1 = true then
                noAlmostSidonSkip p rem' skip xs (x :: chosen) used'
              else true else true) = true := by
            cases skip with
            | zero => simpa [noAlmostSidonSkip, used'] using h
            | succ skip' =>
              simp only [noAlmostSidonSkip, Bool.and_eq_true] at h
              exact h.1
          simpa [hdisj_b, hov_b] using hbranch
        exact ih rem' skip (x :: chosen) used' hbr (by omega) hcands_nd.2 hch'_nd hch'_prop
          (fun y hy => by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmc
            · exact hcands_nd.1 hy
            · exact hdisj_ch y (List.mem_cons_of_mem _ hy) hmc)
          hused'_prop rest hsub' hlen
          (fun z hz => hL_prop z (List.mem_cons_of_mem _ hz))

private lemma filter_sublist_length_eq_card {cands : List ℕ} {S : Finset ℕ}
    (hnd : cands.Nodup) (hsub : ∀ x ∈ S, x ∈ cands) :
    (cands.filter (fun x => decide (x ∈ S))).length = S.card := by
  have hnd' : (cands.filter (fun x => decide (x ∈ S))).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd']
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩

/-- Reduction of `AvoidsRainbowClique (sqColor p) q` to two tiny skip-bounded unit-scaled checks. -/
private lemma sqColor_avoids_of_unit_split {q p : ℕ} [NeZero p]
    (hq : 4 ≤ q) (hp2 : 2 ≤ p) (nonUnits : List ℕ)
    (hnu_nd : nonUnits.Nodup)
    (hnu_cov : ∀ n < p, n ≠ 0 → ¬ Nat.Coprime n p → n ∈ nonUnits)
    (skipU skipNU : ℕ)
    (hskipU : p - 2 ≤ (q - 2) + skipU)
    (hskipNU : nonUnits.length ≤ (q - 1) + skipNU)
    (hCheckUnit : noAlmostSidonSkip p (q - 2) skipU (List.range' 2 (p - 2)) [1] [] = true)
    (hCheckNonUnit : noAlmostSidonSkip p (q - 1) skipNU nonUnits [] [] = true) :
    AvoidsRainbowClique (sqColor p) q := by
  intro f hR
  obtain ⟨hinj, hstar⟩ := sqColor_rainbow_proj_inj hq hR
  have hex_i0 : ∃ i₀ : Fin q,
      (∀ i j : Fin q, i ≠ j → i ≠ i₀ → j ≠ i₀ → (f i).2 ≠ (f j).2) ∧
      ((Finset.univ.erase i₀).filter (fun i => (f i).2 = (f i₀).2)).card ≤ 1 := by
    by_cases h : ∃ a b : Fin q, a ≠ b ∧ (f a).2 = (f b).2
    · rcases h with ⟨a, b, hab, hyab⟩
      refine ⟨a, fun i j hij hia hja hyij => ?_, ?_⟩
      · have hsym := hstar i j a b hij hab hyij hyab
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hia h1
        · exact hja h2
      · rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj₁ hj₂
        have hsym := hstar j₁ a j₂ a hj₁.1 hj₂.1 hj₁.2 hj₂.2
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (hj₁.1 h)
    · push Not at h
      refine ⟨⟨0, by omega⟩, fun i j hij _ _ => h i j hij, ?_⟩
      have hemp : ((Finset.univ.erase (⟨0, by omega⟩ : Fin q)).filter
          (fun i => (f i).2 = (f ⟨0, by omega⟩).2)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
        exact h i ⟨0, by omega⟩ hi.1 hi.2
      rw [hemp]; simp
  rcases hex_i0 with ⟨i₀, hi₀, hstar_i0⟩
  let x₀ : ZMod p := (f i₀).1
  let S : Finset (Fin q) := Finset.univ.erase i₀
  let A : Finset (ZMod p) := S.image (fun i => (f i).1 - x₀)
  have hshift_inj : Function.Injective (fun i : Fin q => (f i).1 - x₀) := fun a b hab =>
    hinj (sub_left_inj.mp hab)
  have hA_card : A.card = q - 1 := by
    rw [Finset.card_image_of_injective _ hshift_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  have hA_ne0 : ∀ z ∈ A, z ≠ 0 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1)
  have hA_sidon : IsSidonSum A := by
    intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hne1 hne2 hsum
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hy₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b₂, hb₂, rfl⟩
    have ha₁0 : a₁ ≠ i₀ := (Finset.mem_erase.mp ha₁).1
    have hb₁0 : b₁ ≠ i₀ := (Finset.mem_erase.mp hb₁).1
    have ha₂0 : a₂ ≠ i₀ := (Finset.mem_erase.mp ha₂).1
    have hb₂0 : b₂ ≠ i₀ := (Finset.mem_erase.mp hb₂).1
    have hab1 : a₁ ≠ b₁ := fun h => hne1 (congrArg (fun t => (f t).1 - x₀) h)
    have hab2 : a₂ ≠ b₂ := fun h => hne2 (congrArg (fun t => (f t).1 - x₀) h)
    have hsum0 : (f a₁).1 + (f b₁).1 = (f a₂).1 + (f b₂).1 := by
      have : ((f a₁).1 - x₀) + ((f b₁).1 - x₀) + (x₀ + x₀) =
          ((f a₂).1 - x₀) + ((f b₂).1 - x₀) + (x₀ + x₀) := congrArg (· + (x₀ + x₀)) hsum
      linear_combination this
    have hcol : (sqColor p).get (f a₁) (f b₁) (f.injective.ne hab1) =
        (sqColor p).get (f a₂) (f b₂) (f.injective.ne hab2) := by
      simp [sqColor, EdgeLabeling.get_mk, hinj.ne hab1, hinj.ne hab2,
        hi₀ a₁ b₁ hab1 ha₁0 hb₁0, hi₀ a₂ b₂ hab2 ha₂0 hb₂0, hsum0]
    have hsym := isRainbow_get_ne hR hab1 hab2 hcol
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hA_ov : (A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z)).card ≤ 1 := by
    let StarS := S.filter (fun i => (f i).2 = (f i₀).2)
    have hsub : A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z) ⊆
        StarS.image (fun i => (f i).1 - x₀) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rcases hz with ⟨hzA, ⟨a, haA, b, hbA, hab_z, hsum_z⟩⟩
      rcases Finset.mem_image.mp hzA with ⟨k, hkS, rfl⟩
      rcases Finset.mem_image.mp haA with ⟨i, hiS, rfl⟩
      rcases Finset.mem_image.mp hbA with ⟨j, hjS, rfl⟩
      have hk0 : k ≠ i₀ := (Finset.mem_erase.mp hkS).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp hiS).1
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hjS).1
      have hij : i ≠ j := fun h => hab_z (congrArg (fun t => (f t).1 - x₀) h)
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkS, ?_⟩, rfl⟩
      by_contra hyk
      have hsum0 : (f i).1 + (f j).1 = (f k).1 + (f i₀).1 := by
        have : ((f i).1 - x₀) + ((f j).1 - x₀) + (x₀ + x₀) =
            ((f k).1 - x₀) + (x₀ + x₀) := congrArg (· + (x₀ + x₀)) hsum_z
        dsimp only [x₀] at this ⊢
        linear_combination this
      have hcol : (sqColor p).get (f i) (f j) (f.injective.ne hij) =
          (sqColor p).get (f k) (f i₀) (f.injective.ne hk0) := by
        simp [sqColor, EdgeLabeling.get_mk, hinj.ne hij, hinj.ne hk0,
          hi₀ i j hij hi0 hj0, hyk, hsum0]
      have hsym := isRainbow_get_ne hR hij hk0 hcol
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact hj0 h
      · exact hi0 h
    calc (A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z)).card
        ≤ (StarS.image (fun i => (f i).1 - x₀)).card := Finset.card_le_card hsub
      _ ≤ StarS.card := Finset.card_image_le
      _ ≤ 1 := hstar_i0
  by_cases hunit : ∃ z ∈ A, Nat.Coprime z.val p
  · rcases hunit with ⟨z₀, hz₀A, hcop⟩
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime z₀.val hcop
    have hu_val : (u : ZMod p) = z₀ := by
      change ((z₀.val : ℕ) : ZMod p) = z₀
      exact ZMod.natCast_zmod_val z₀
    let inv : ZMod p := (u⁻¹ : (ZMod p)ˣ)
    have hinv_inj : Function.Injective (fun x : ZMod p => inv * x) := by
      intro a b hab
      dsimp only at hab
      have h1 := congrArg ((u : ZMod p) * ·) hab
      simpa [inv, ← mul_assoc] using h1
    let A' : Finset (ZMod p) := A.image (fun x => inv * x)
    have h1_mem : (1 : ZMod p) ∈ A' := by
      refine Finset.mem_image.mpr ⟨z₀, hz₀A, ?_⟩
      rw [← hu_val]
      exact Units.inv_mul u
    have hA'_card : A'.card = q - 1 := by
      rw [Finset.card_image_of_injective _ hinv_inj, hA_card]
    have hA'_ne0 : ∀ z ∈ A', z ≠ 0 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hwA, rfl⟩
      intro h0
      apply hA_ne0 w hwA
      exact hinv_inj (by simpa using h0)
    have hA'_sidon : IsSidonSum A' := by
      intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hne1 hne2 hsum
      rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hy₁ with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨b₂, hb₂, rfl⟩
      have hne1' : a₁ ≠ b₁ := fun h => hne1 (congrArg (inv * ·) h)
      have hne2' : a₂ ≠ b₂ := fun h => hne2 (congrArg (inv * ·) h)
      have hsum' : a₁ + b₁ = a₂ + b₂ := hinv_inj (by dsimp only; rw [mul_add, mul_add]; exact hsum)
      rcases hA_sidon a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne1' hne2' hsum' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hA'_ov : (A'.filter (fun z => ∃ a ∈ A', ∃ b ∈ A', a ≠ b ∧ a + b = z)).card ≤ 1 := by
      have hsub : A'.filter (fun z => ∃ a ∈ A', ∃ b ∈ A', a ≠ b ∧ a + b = z) ⊆
          (A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z)).image (fun x => inv * x) := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rcases hz with ⟨hzA', a, haA', b, hbA', hab, hsum⟩
        rcases Finset.mem_image.mp hzA' with ⟨w, hwA, rfl⟩
        rcases Finset.mem_image.mp haA' with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_image.mp hbA' with ⟨b₀, hb₀, rfl⟩
        refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, a₀, ha₀, b₀, hb₀, ?_, ?_⟩, rfl⟩
        · exact fun h => hab (congrArg (inv * ·) h)
        · exact hinv_inj (by dsimp only; rw [mul_add]; exact hsum)
      calc (A'.filter (fun z => ∃ a ∈ A', ∃ b ∈ A', a ≠ b ∧ a + b = z)).card
          ≤ ((A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z)).image (fun x => inv * x)).card :=
            Finset.card_le_card hsub
        _ ≤ (A.filter (fun z => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = z)).card := Finset.card_image_le
        _ ≤ 1 := hA_ov
    let vals : Finset ℕ := (A'.erase 1).image ZMod.val
    have hvals_card : vals.card = q - 2 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective p),
        Finset.card_erase_of_mem h1_mem, hA'_card]
      omega
    have hvals_sub : ∀ x ∈ vals, x ∈ List.range' 2 (p - 2) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      have hz1 : z ≠ 1 := (Finset.mem_erase.mp hz).1
      have hzA' : z ∈ A' := (Finset.mem_erase.mp hz).2
      have hz0 : z.val ≠ 0 := fun h => hA'_ne0 z hzA' ((ZMod.val_eq_zero z).mp h)
      have hzv1 : z.val ≠ 1 := by
        intro h1
        apply hz1
        have : ((z.val : ℕ) : ZMod p) = (1 : ZMod p) := by rw [h1]; simp
        rwa [ZMod.natCast_zmod_val] at this
      rw [List.mem_range']
      exact ⟨z.val - 2, by have := z.val_lt; omega, by omega⟩
    let L := (List.range' 2 (p - 2)).filter (fun x => decide (x ∈ vals))
    have hL_len : L.length = q - 2 := by
      rw [filter_sublist_length_eq_card List.nodup_range' hvals_sub, hvals_card]
    exact noAlmostSidonSkip_sound hA'_sidon hA'_ov (List.range' 2 (p - 2)) (q - 2) skipU [1] []
      hCheckUnit (by rw [List.length_range']; exact hskipU) List.nodup_range' (List.nodup_singleton 1)
      (fun c hc => by
        rw [List.mem_singleton] at hc; subst hc
        exact ⟨by omega, by simpa using h1_mem⟩)
      (fun x hx => by
        rw [List.mem_range'] at hx
        rcases hx with ⟨i, _, rfl⟩
        simp only [List.mem_singleton]; omega)
      (by simp) L List.filter_sublist hL_len
      (fun x hx => by
        have hx' : x ∈ vals := by simpa [L] using (List.mem_filter.mp hx).2
        rcases Finset.mem_image.mp hx' with ⟨z, hz, rfl⟩
        exact ⟨z.val_lt, by simpa [ZMod.natCast_zmod_val] using (Finset.mem_erase.mp hz).2⟩)
  · push Not at hunit
    let vals : Finset ℕ := A.image ZMod.val
    have hvals_card : vals.card = q - 1 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective p), hA_card]
    have hvals_sub : ∀ x ∈ vals, x ∈ nonUnits := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hzA, rfl⟩
      have hz0 : z.val ≠ 0 := fun h => hA_ne0 z hzA ((ZMod.val_eq_zero z).mp h)
      exact hnu_cov z.val z.val_lt hz0 (hunit z hzA)
    let L := nonUnits.filter (fun x => decide (x ∈ vals))
    have hL_len : L.length = q - 1 := by
      rw [filter_sublist_length_eq_card hnu_nd hvals_sub, hvals_card]
    exact noAlmostSidonSkip_sound hA_sidon hA_ov nonUnits (q - 1) skipNU [] []
      hCheckNonUnit hskipNU hnu_nd List.nodup_nil (by simp) (by simp) (by simp) L
      List.filter_sublist hL_len
      (fun x hx => by
        have hx' : x ∈ vals := by simpa [L] using (List.mem_filter.mp hx).2
        rcases Finset.mem_image.mp hx' with ⟨z, hz, rfl⟩
        exact ⟨z.val_lt, by simpa [ZMod.natCast_zmod_val] using hz⟩)

private def nonUnits14 : List ℕ := [2, 4, 6, 7, 8, 10, 12]
private def nonUnits20 : List ℕ := [2, 4, 5, 6, 8, 10, 12, 14, 15, 16, 18]

private lemma nonUnits14_cov :
    ∀ n < 14, n ≠ 0 → ¬ Nat.Coprime n 14 → n ∈ nonUnits14 := by decide

private lemma nonUnits20_cov :
    ∀ n < 20, n ≠ 0 → ¬ Nat.Coprime n 20 → n ∈ nonUnits20 := by decide

private lemma noAlmostSidon_14_unit :
    noAlmostSidonSkip 14 4 8 (List.range' 2 12) [1] [] = true := by decide

private lemma noAlmostSidon_14_nonUnit :
    noAlmostSidonSkip 14 5 2 nonUnits14 [] [] = true := by decide

private lemma noAlmostSidon_20_unit :
    noAlmostSidonSkip 20 5 13 (List.range' 2 18) [1] [] = true := by decide

private lemma noAlmostSidon_20_nonUnit :
    noAlmostSidonSkip 20 6 5 nonUnits20 [] [] = true := by decide

theorem not_hasRainbowProperty_six :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 6)) :=
  sqColor_base_reduction (q := 6) (p := 14) (by decide) (by decide)
    (sqColor_avoids_of_unit_split (q := 6) (p := 14) (by decide) (by decide) nonUnits14
      (by decide) nonUnits14_cov 8 2 (by decide) (by decide)
      noAlmostSidon_14_unit noAlmostSidon_14_nonUnit)

theorem not_hasRainbowProperty_seven :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 7)) :=
  sqColor_base_reduction (q := 7) (p := 20) (by decide) (by decide)
    (sqColor_avoids_of_unit_split (q := 7) (p := 20) (by decide) (by decide) nonUnits20
      (by decide) nonUnits20_cov 13 5 (by decide) (by decide)
      noAlmostSidon_20_unit noAlmostSidon_20_nonUnit)

/-! ## Section 5: Certified Finite Base Colorings for `q = 4` (`K_13`) and `q = 5` (`K_21`) -/

/-- Fast primitive check that `col x y` (`y ∈ chosen`) are pairwise distinct and disjoint from `used`,
returning `some (newCols ++ used)` on success and `none` on collision. -/
def addColsCheck (col : ℕ → ℕ → ℕ) (x : ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], acc => some acc
  | y :: ys, acc =>
    let c := col x y
    if natMem c acc then none
    else addColsCheck col x ys (c :: acc)

private lemma addColsCheck_eq_some (col : ℕ → ℕ → ℕ) (x : ℕ) (chosen acc : List ℕ)
    (hnd : (chosen.map (fun y => col x y)).Nodup)
    (hdisj : ∀ y ∈ chosen, col x y ∉ acc) :
    ∃ acc', addColsCheck col x chosen acc = some acc' ∧
      ∀ v, v ∈ acc' ↔ (∃ y ∈ chosen, col x y = v) ∨ v ∈ acc := by
  induction chosen generalizing acc with
  | nil =>
    exact ⟨acc, rfl, fun v => by simp⟩
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hnotacc : natMem (col x y) acc = false :=
      Bool.eq_false_iff.mpr (fun h => hdisj y (List.mem_cons_self ..) ((natMem_eq_true_iff _ _).mp h))
    have hdisj' : ∀ z ∈ ys, col x z ∉ (col x y :: acc) := by
      intro z hz hmem
      rcases List.mem_cons.mp hmem with hEq | hacc
      · exact hnd.1 ⟨z, hz, hEq⟩
      · exact hdisj z (List.mem_cons_of_mem _ hz) hacc
    rcases ih (col x y :: acc) hnd.2 hdisj' with ⟨acc', hres, hmem⟩
    refine ⟨acc', ?_, ?_⟩
    · simp only [addColsCheck, hnotacc, Bool.false_eq_true, ↓reduceIte]
      exact hres
    · intro v
      rw [hmem v]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨z, hz, rfl⟩ | rfl | hacc)
        · exact Or.inl ⟨z, Or.inr hz, rfl⟩
        · exact Or.inl ⟨y, Or.inl rfl, rfl⟩
        · exact Or.inr hacc
      · rintro (⟨z, rfl | hz, rfl⟩ | hacc)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr (Or.inr hacc)

/-- Skip-bounded structural sublist DFS verifying no length-`rem` sublist of `cands` extends
`chosen` (with edge colors `used`) to a rainbow clique under `col`. -/
def noRainbowCliqueSkip (col : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | .succ _, _, [], _, _ => true
  | rem + 1, skip, x :: xs, chosen, used =>
    let branchOk :=
      match addColsCheck col x chosen used with
      | none => true
      | some used' => noRainbowCliqueSkip col rem skip xs (x :: chosen) used'
    match skip with
    | 0 => branchOk
    | skip' + 1 => branchOk && noRainbowCliqueSkip col (rem + 1) skip' xs chosen used

private lemma noRainbowCliqueSkip_sound {col : ℕ → ℕ → ℕ} {S : Finset ℕ}
    (hS_rainbow : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → c ≠ d → col a b = col c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    ∀ (cands : List ℕ) (rem skip : ℕ) (chosen used : List ℕ),
      noRainbowCliqueSkip col rem skip cands chosen used = true →
      cands.length ≤ rem + skip →
      cands.Nodup →
      chosen.Nodup →
      (∀ c ∈ chosen, c ∈ S) →
      (∀ x ∈ cands, x ∉ chosen) →
      (∀ v ∈ used, ∃ c₁ ∈ chosen, ∃ c₂ ∈ chosen, c₁ ≠ c₂ ∧ col c₁ c₂ = v) →
      ∀ L : List ℕ,
        List.Sublist L cands →
        L.length = rem →
        (∀ x ∈ L, x ∈ S) →
        False := by
  intro cands
  induction cands with
  | nil =>
    intro rem skip chosen used h _ _ _ _ _ _ L hsub hlen _
    cases rem with
    | zero => simp [noRainbowCliqueSkip] at h
    | succ rem' =>
      have : L = [] := List.sublist_nil.mp hsub
      subst this; simp at hlen
  | cons x xs ih =>
    intro rem skip chosen used h hlen_le hcands_nd hch_nd hch_prop hdisj_ch hused_prop L hsub hlen hL_prop
    rw [List.nodup_cons] at hcands_nd
    simp only [List.length_cons] at hlen_le
    cases rem with
    | zero => simp [noRainbowCliqueSkip] at h
    | succ rem' =>
      match L, hsub, hlen, hL_prop with
      | L, List.Sublist.cons _ hsub', hlen, hL_prop =>
        have hL_le : L.length ≤ xs.length := hsub'.length_le
        cases skip with
        | zero => omega
        | succ skip' =>
          simp only [noRainbowCliqueSkip, Bool.and_eq_true] at h
          exact ih (rem' + 1) skip' chosen used h.2 (by omega) hcands_nd.2 hch_nd hch_prop
            (fun y hy => hdisj_ch y (List.mem_cons_of_mem _ hy)) hused_prop L hsub' hlen hL_prop
      | _ :: rest, List.Sublist.cons_cons _ hsub', hlen, hL_prop =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hxS : x ∈ S := hL_prop x (List.mem_cons_self ..)
        have hx_notin : x ∉ chosen := hdisj_ch x (List.mem_cons_self ..)
        have hnd_new : (chosen.map (fun y => col x y)).Nodup := by
          rw [List.nodup_map_iff_inj_on hch_nd]
          intro y₁ hy₁ y₂ hy₂ heq
          have hxy1 : x ≠ y₁ := fun h => hx_notin (h ▸ hy₁)
          have hxy2 : x ≠ y₂ := fun h => hx_notin (h ▸ hy₂)
          rcases hS_rainbow x hxS y₁ (hch_prop y₁ hy₁) x hxS y₂ (hch_prop y₂ hy₂)
              hxy1 hxy2 heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact False.elim (hxy2 h)
        have hdisj_new : ∀ y ∈ chosen, col x y ∉ used := by
          intro y hy hu
          rcases hused_prop (col x y) hu with ⟨c₁, hc₁, c₂, hc₂, hc12, hce⟩
          have hxy : x ≠ y := fun h => hx_notin (h ▸ hy)
          rcases hS_rainbow x hxS y (hch_prop y hy) c₁ (hch_prop c₁ hc₁) c₂ (hch_prop c₂ hc₂)
              hxy hc12 hce.symm with ⟨h, _⟩ | ⟨h, _⟩
          · exact hx_notin (h ▸ hc₁)
          · exact hx_notin (h ▸ hc₂)
        rcases addColsCheck_eq_some col x chosen used hnd_new hdisj_new with ⟨used', hadd, hmem'⟩
        have hbr : noRainbowCliqueSkip col rem' skip xs (x :: chosen) used' = true := by
          have hbranch : (match addColsCheck col x chosen used with
              | none => true
              | some u' => noRainbowCliqueSkip col rem' skip xs (x :: chosen) u') = true := by
            cases skip with
            | zero => simpa [noRainbowCliqueSkip] using h
            | succ skip' =>
              simp only [noRainbowCliqueSkip, Bool.and_eq_true] at h
              exact h.1
          simpa [hadd] using hbranch
        exact ih rem' skip (x :: chosen) used' hbr (by omega) hcands_nd.2
          (List.nodup_cons.mpr ⟨hx_notin, hch_nd⟩)
          (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hmc
            · exact hxS
            · exact hch_prop c hmc)
          (fun y hy => by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmc
            · exact hcands_nd.1 hy
            · exact hdisj_ch y (List.mem_cons_of_mem _ hy) hmc)
          (fun v hv => by
            rcases (hmem' v).mp hv with ⟨y, hy, rfl⟩ | hu
            · exact ⟨x, List.mem_cons_self .., y, List.mem_cons_of_mem _ hy,
                fun h => hx_notin (h ▸ hy), rfl⟩
            · rcases hused_prop v hu with ⟨c₁, hc₁, c₂, hc₂, hc12, hm⟩
              exact ⟨c₁, List.mem_cons_of_mem _ hc₁, c₂, List.mem_cons_of_mem _ hc₂, hc12, hm⟩)
          rest hsub' hlen (fun z hz => hL_prop z (List.mem_cons_of_mem _ hz))

/-- Fast bridge from `List.countP` over `List.range n` to `Finset.univ.filter` card on `Fin n`. -/
private lemma card_filter_fin_eq_countP_range {n : ℕ} (P : ℕ → Bool) :
    (Finset.univ.filter (fun u : Fin n => P u.val = true)).card =
      (List.range n).countP P := by
  rw [List.countP_eq_length_filter]
  let S : Finset ℕ := (Finset.univ.filter (fun u : Fin n => P u.val = true)).image Fin.val
  have hS_card : S.card = (Finset.univ.filter (fun u : Fin n => P u.val = true)).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  rw [← hS_card]
  have hfl : (List.range n).filter P = (List.range n).filter (fun x => decide (x ∈ S)) := by
    refine List.filter_congr fun x hx => ?_
    rw [List.mem_range] at hx
    by_cases hP : P x = true
    · rw [hP]
      have hxS : x ∈ S := Finset.mem_image.mpr
        ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩
      simp [hxS]
    · have hPf : P x = false := Bool.eq_false_iff.mpr hP
      rw [hPf]
      have hxS : x ∉ S := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨u, hu, hval⟩
        subst hval
        exact hP (Finset.mem_filter.mp hu).2
      simp [hxS]
  rw [hfl, filter_sublist_length_eq_card List.nodup_range]
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  exact List.mem_range.mpr u.isLt

/-! ### Case `q = 4`: Balanced `6`-coloring of `K_13` avoiding rainbow `K_4` -/

private def k13Row : ℕ → List ℕ
  | 0 => [0, 5, 3, 4, 5, 3, 4, 0, 1, 2, 0, 1, 2]
  | 1 => [5, 0, 5, 4, 1, 2, 1, 4, 2, 0, 3, 0, 3]
  | 2 => [3, 5, 0, 3, 2, 2, 0, 1, 5, 0, 4, 4, 1]
  | 3 => [4, 4, 3, 0, 1, 0, 0, 1, 2, 3, 2, 5, 5]
  | 4 => [5, 1, 2, 1, 0, 5, 4, 3, 0, 3, 4, 2, 0]
  | 5 => [3, 2, 2, 0, 5, 0, 3, 4, 4, 1, 1, 5, 0]
  | 6 => [4, 1, 0, 0, 4, 3, 0, 2, 5, 5, 1, 2, 3]
  | 7 => [0, 4, 1, 1, 3, 4, 2, 0, 0, 2, 5, 3, 5]
  | 8 => [1, 2, 5, 2, 0, 4, 5, 0, 0, 1, 3, 3, 4]
  | 9 => [2, 0, 0, 3, 3, 1, 5, 2, 1, 0, 5, 4, 4]
  | 10 => [0, 3, 4, 2, 4, 1, 1, 5, 3, 5, 0, 0, 2]
  | 11 => [1, 0, 4, 5, 2, 5, 2, 3, 3, 4, 0, 0, 1]
  | _ => [2, 3, 1, 5, 0, 0, 3, 5, 4, 4, 2, 1, 0]

private def k13ColNat (i j : ℕ) : ℕ := (k13Row i).getD j 0

private lemma k13ColNat_lt_check :
    (List.range 13).all (fun i => (List.range 13).all (fun j => decide (k13ColNat i j < 6))) = true := by
  decide

private lemma k13ColNat_symm_check :
    (List.range 13).all (fun i => (List.range 13).all (fun j => k13ColNat i j == k13ColNat j i)) = true := by
  decide

private lemma k13_bal_check :
    (List.range 6).all (fun c =>
      (List.range 13).all (fun v =>
        (List.range 13).countP (fun u => v != u && k13ColNat v u == c) == 2)) = true := by
  decide

private lemma k13ColNat_lt (i j : Fin 13) : k13ColNat i.val j.val < 6 := by
  have h1 := List.all_eq_true.mp k13ColNat_lt_check i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  exact of_decide_eq_true h2

private lemma k13ColNat_symm (i j : Fin 13) : k13ColNat i.val j.val = k13ColNat j.val i.val := by
  have h1 := List.all_eq_true.mp k13ColNat_symm_check i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  exact beq_iff_eq.mp h2

private def k13Color : TopEdgeLabeling (Fin 13) (Fin 6) :=
  EdgeLabeling.mk
    (fun i j _ => ⟨k13ColNat i.val j.val, k13ColNat_lt i j⟩)
    (fun i j _ => Fin.ext (k13ColNat_symm j i))

private lemma k13Color_balanced : IsBalancedOn k13Color 2 := by
  intro c v
  rw [ncard_neighborSet_eq_card_filter]
  have h1 := List.all_eq_true.mp k13_bal_check c.val (List.mem_range.mpr c.isLt)
  have h2 := List.all_eq_true.mp h1 v.val (List.mem_range.mpr v.isLt)
  have hcnt : (List.range 13).countP (fun u => v.val != u && k13ColNat v.val u == c.val) = 2 :=
    beq_iff_eq.mp h2
  rw [← hcnt, ← card_filter_fin_eq_countP_range]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, k13Color, EdgeLabeling.get_mk,
    Fin.ext_iff, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨fun ⟨h, hc⟩ => ⟨Fin.val_ne_of_ne h, hc⟩, fun ⟨h, hc⟩ => ⟨fun hEq => h (congrArg Fin.val hEq), hc⟩⟩

private lemma k13_no_rk4_check :
    noRainbowCliqueSkip k13ColNat 4 9 (List.range 13) [] [] = true := by decide

theorem not_hasRainbowProperty_four :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) := by
  apply not_hasRainbowProperty_of_base (V := Fin 13) (K := Fin 6) (q := 4) (N := 13)
    (by decide) (Fintype.card_fin 13) (by decide) (by decide) (by decide)
    k13Color k13Color_balanced
  intro f hR
  let S : Finset ℕ := Finset.univ.image (fun i : Fin 4 => (f i).val)
  have hS_card : S.card = 4 := by
    have hinj_f : Function.Injective (fun i : Fin 4 => (f i).val) :=
      fun i j hij => f.injective (Fin.ext hij)
    exact (Finset.card_image_of_injective Finset.univ hinj_f).trans (Finset.card_fin 4)
  have hS_rainbow : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → c ≠ d → k13ColNat a b = k13ColNat c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a ha b hb c hc d hd hab hcd hcol
    rcases Finset.mem_image.mp ha with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨i₂, _, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨j₂, _, rfl⟩
    have h1 : i₁ ≠ j₁ := fun h => hab (congrArg (fun t => (f t).val) h)
    have h2 : i₂ ≠ j₂ := fun h => hcd (congrArg (fun t => (f t).val) h)
    have hget : k13Color.get (f i₁) (f j₁) (f.injective.ne h1) =
        k13Color.get (f i₂) (f j₂) (f.injective.ne h2) := Fin.ext hcol
    have hsym := isRainbow_get_ne hR h1 h2 hget
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hS_sub : ∀ x ∈ S, x ∈ List.range 13 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact List.mem_range.mpr (f i).isLt
  let L := (List.range 13).filter (fun x => decide (x ∈ S))
  have hL_len : L.length = 4 := by
    rw [filter_sublist_length_eq_card List.nodup_range hS_sub, hS_card]
  exact noRainbowCliqueSkip_sound hS_rainbow (List.range 13) 4 9 [] [] k13_no_rk4_check
    (by decide) List.nodup_range List.nodup_nil (by simp) (by simp) (by simp) L List.filter_sublist hL_len
    (fun x hx => by simpa [L] using (List.mem_filter.mp hx).2)

/-! ### Case `q = 5`: `Z_7`-invariant 3-partite balanced `10`-coloring of `K_21` avoiding `K_5` -/

private def k21Intra (r d : ℕ) : ℕ :=
  match r, d with
  | 0, 1 => 0 | 0, 2 => 8 | 0, _ => 7
  | 1, 1 => 6 | 1, 2 => 5 | 1, _ => 9
  | _, 1 => 3 | _, 2 => 4 | _, _ => 2

private def k21Inter (r1 r2 d : ℕ) : ℕ :=
  match r1, r2, d with
  | 0, 1, 0 => 1 | 0, 1, 1 => 4 | 0, 1, 2 => 3 | 0, 1, 3 => 3
  | 0, 1, 4 => 2 | 0, 1, 5 => 2 | 0, 1, _ => 4
  | 0, 2, 0 => 6 | 0, 2, 1 => 9 | 0, 2, 2 => 6 | 0, 2, 3 => 5
  | 0, 2, 4 => 9 | 0, 2, 5 => 5 | 0, 2, _ => 1
  | _, _, 0 => 1 | _, _, 1 => 8 | _, _, 2 => 7 | _, _, 3 => 8
  | _, _, 4 => 0 | _, _, 5 => 7 | _, _, _ => 0

private def k21ColNat (u v : ℕ) : ℕ :=
  if u / 7 = v / 7 then
    k21Intra (u / 7) (min ((v % 7 + 7 - u % 7) % 7) (7 - (v % 7 + 7 - u % 7) % 7))
  else if u / 7 < v / 7 then
    k21Inter (u / 7) (v / 7) ((v % 7 + 7 - u % 7) % 7)
  else
    k21Inter (v / 7) (u / 7) ((u % 7 + 7 - v % 7) % 7)

private lemma k21Intra_lt (r d : ℕ) : k21Intra r d < 10 := by
  unfold k21Intra
  split <;> omega

private lemma k21Inter_lt (r1 r2 d : ℕ) : k21Inter r1 r2 d < 10 := by
  unfold k21Inter
  split <;> omega

private lemma k21ColNat_lt (i j : Fin 21) : k21ColNat i.val j.val < 10 := by
  unfold k21ColNat
  split_ifs
  · exact k21Intra_lt _ _
  · exact k21Inter_lt _ _ _
  · exact k21Inter_lt _ _ _

private lemma k21ColNat_symm (u v : ℕ) : k21ColNat u v = k21ColNat v u := by
  unfold k21ColNat
  by_cases h1 : u / 7 = v / 7
  · rw [if_pos h1, if_pos h1.symm, h1]
    congr 1
    omega
  · have h1' : ¬ v / 7 = u / 7 := fun h => h1 h.symm
    rw [if_neg h1, if_neg h1']
    by_cases h2 : u / 7 < v / 7
    · have h2' : ¬ v / 7 < u / 7 := by omega
      rw [if_pos h2, if_neg h2']
    · have h2' : v / 7 < u / 7 := by omega
      rw [if_neg h2, if_pos h2']

private def k21Shift (k u : ℕ) : ℕ :=
  7 * (u / 7) + (u % 7 + k) % 7

private lemma k21Shift_lt (k : Fin 7) (u : Fin 21) : k21Shift k.val u.val < 21 := by
  unfold k21Shift
  have hu : u.val < 21 := u.isLt
  omega

private lemma k21Shift_inj (k : Fin 7) (u v : Fin 21)
    (h : k21Shift k.val u.val = k21Shift k.val v.val) : u = v := by
  unfold k21Shift at h
  have hk : k.val < 7 := k.isLt
  apply Fin.ext
  omega

private lemma k21Shift_col (k : Fin 7) (u v : Fin 21) :
    k21ColNat (k21Shift k.val u.val) (k21Shift k.val v.val) = k21ColNat u.val v.val := by
  have hdiv : ∀ w : ℕ, k21Shift k.val w / 7 = w / 7 := by
    intro w; unfold k21Shift; omega
  have hmod : ∀ w : ℕ, k21Shift k.val w % 7 = (w % 7 + k.val) % 7 := by
    intro w; unfold k21Shift; omega
  have hdiff : ∀ a b : ℕ,
      ((b % 7 + k.val) % 7 + 7 - (a % 7 + k.val) % 7) % 7 = (b % 7 + 7 - a % 7) % 7 := by
    intro a b; have := k.isLt; omega
  unfold k21ColNat
  rw [hdiv u.val, hdiv v.val, hmod u.val, hmod v.val, hdiff u.val v.val, hdiff v.val u.val]

private def k21Color : TopEdgeLabeling (Fin 21) (Fin 10) :=
  EdgeLabeling.mk
    (fun i j _ => ⟨k21ColNat i.val j.val, k21ColNat_lt i j⟩)
    (fun i j _ => Fin.ext (k21ColNat_symm j.val i.val))

private lemma k21_bal_check :
    (List.range 10).all (fun c =>
      (List.range 21).all (fun v =>
        (List.range 21).countP (fun u => v != u && k21ColNat v u == c) == 2)) = true := by
  decide

private lemma k21Color_balanced : IsBalancedOn k21Color 2 := by
  intro c v
  rw [ncard_neighborSet_eq_card_filter]
  have h1 := List.all_eq_true.mp k21_bal_check c.val (List.mem_range.mpr c.isLt)
  have h2 := List.all_eq_true.mp h1 v.val (List.mem_range.mpr v.isLt)
  have hcnt : (List.range 21).countP (fun u => v.val != u && k21ColNat v.val u == c.val) = 2 :=
    beq_iff_eq.mp h2
  rw [← hcnt, ← card_filter_fin_eq_countP_range]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, k21Color, EdgeLabeling.get_mk,
    Fin.ext_iff, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨fun ⟨h, hc⟩ => ⟨Fin.val_ne_of_ne h, hc⟩, fun ⟨h, hc⟩ => ⟨fun hEq => h (congrArg Fin.val hEq), hc⟩⟩

private lemma k21_no_rk5_0 :
    noRainbowCliqueSkip k21ColNat 4 16 (List.range' 1 20) [0] [] = true := by decide

private lemma k21_no_rk5_7 :
    noRainbowCliqueSkip k21ColNat 4 9 (List.range' 8 13) [7] [] = true := by decide

private lemma k21_no_rk5_14 :
    noRainbowCliqueSkip k21ColNat 4 2 (List.range' 15 6) [14] [] = true := by decide

theorem not_hasRainbowProperty_five :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 5)) := by
  apply not_hasRainbowProperty_of_base (V := Fin 21) (K := Fin 10) (q := 5) (N := 21)
    (by decide) (Fintype.card_fin 21) (by decide) (by decide) (by decide)
    k21Color k21Color_balanced
  intro f hR
  let S₀ : Finset (Fin 21) := Finset.univ.image (fun i : Fin 5 => f i)
  have hS₀_ne : S₀.Nonempty :=
    ⟨f ⟨0, by decide⟩, Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩⟩
  let v₀ : Fin 21 := S₀.min' hS₀_ne
  have hv₀_mem : v₀ ∈ S₀ := Finset.min'_mem S₀ hS₀_ne
  have hv₀_le : ∀ u ∈ S₀, v₀.val ≤ u.val := fun u hu => Finset.min'_le S₀ u hu
  let k : Fin 7 := ⟨(7 - v₀.val % 7) % 7, Nat.mod_lt _ (by decide)⟩
  let sh : Fin 21 → Fin 21 := fun u => ⟨k21Shift k.val u.val, k21Shift_lt k u⟩
  have hsh_inj : Function.Injective sh := fun u v huv =>
    k21Shift_inj k u v (congrArg Fin.val huv)
  let S : Finset ℕ := Finset.univ.image (fun i : Fin 5 => (sh (f i)).val)
  have hS_card : S.card = 5 := by
    have hinj_sf : Function.Injective (fun i : Fin 5 => (sh (f i)).val) :=
      fun i j hij => f.injective (hsh_inj (Fin.ext hij))
    exact (Finset.card_image_of_injective Finset.univ hinj_sf).trans (Finset.card_fin 5)
  have hS_rainbow : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → c ≠ d → k21ColNat a b = k21ColNat c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a ha b hb c hc d hd hab hcd hcol
    rcases Finset.mem_image.mp ha with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨i₂, _, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨j₂, _, rfl⟩
    have h1 : i₁ ≠ j₁ := fun h => hab (congrArg (fun t => (sh (f t)).val) h)
    have h2 : i₂ ≠ j₂ := fun h => hcd (congrArg (fun t => (sh (f t)).val) h)
    have hcol' : k21ColNat (f i₁).val (f j₁).val = k21ColNat (f i₂).val (f j₂).val := by
      rw [← k21Shift_col k (f i₁) (f j₁), ← k21Shift_col k (f i₂) (f j₂)]
      exact hcol
    have hget : k21Color.get (f i₁) (f j₁) (f.injective.ne h1) =
        k21Color.get (f i₂) (f j₂) (f.injective.ne h2) := Fin.ext hcol'
    have hsym := isRainbow_get_ne hR h1 h2 hget
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  let w₀ : ℕ := 7 * (v₀.val / 7)
  have hw₀_eq : (sh v₀).val = w₀ := by
    simp only [sh, k21Shift, k, w₀]
    omega
  have hw₀_mem : w₀ ∈ S := by
    rcases Finset.mem_image.mp hv₀_mem with ⟨i₀, _, hi₀⟩
    exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, by rw [hi₀, hw₀_eq]⟩
  have hw₀_le : ∀ z ∈ S, w₀ ≤ z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    have hle := hv₀_le (f i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp only [sh, k21Shift, w₀]
    omega
  let S' : Finset ℕ := S.erase w₀
  have hS'_card : S'.card = 4 := by
    rw [Finset.card_erase_of_mem hw₀_mem, hS_card]
  have hS'_range : ∀ x ∈ S', w₀ + 1 ≤ x ∧ x < 21 := by
    intro x hx
    have hne : x ≠ w₀ := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have hle := hw₀_le x hxS
    rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
    exact ⟨by omega, (sh (f i)).isLt⟩
  have hw₀_cases : w₀ = 0 ∨ w₀ = 7 ∨ w₀ = 14 := by
    have : v₀.val < 21 := v₀.isLt
    dsimp only [w₀]
    omega
  rcases hw₀_cases with h0 | h7 | h14
  · rw [h0] at hw₀_mem hS'_range
    have hsub : ∀ x ∈ S', x ∈ List.range' 1 20 := by
      intro x hx
      have ⟨h1, h2⟩ := hS'_range x hx
      rw [List.mem_range']; exact ⟨x - 1, by omega, by omega⟩
    let L := (List.range' 1 20).filter (fun x => decide (x ∈ S'))
    have hL_len : L.length = 4 := by
      rw [filter_sublist_length_eq_card List.nodup_range' hsub, hS'_card]
    exact noRainbowCliqueSkip_sound hS_rainbow (List.range' 1 20) 4 16 [0] [] k21_no_rk5_0
      (by decide) List.nodup_range' (List.nodup_singleton 0) (by simp [hw₀_mem])
      (fun x hx => by rw [List.mem_range'] at hx; rcases hx with ⟨i, _, rfl⟩; simp only [List.mem_singleton]; omega)
      (by simp) L List.filter_sublist hL_len
      (fun x hx => by
        have hx' : x ∈ S' := by simpa [L] using (List.mem_filter.mp hx).2
        exact Finset.mem_of_mem_erase hx')
  · rw [h7] at hw₀_mem hS'_range
    have hsub : ∀ x ∈ S', x ∈ List.range' 8 13 := by
      intro x hx
      have ⟨h1, h2⟩ := hS'_range x hx
      rw [List.mem_range']; exact ⟨x - 8, by omega, by omega⟩
    let L := (List.range' 8 13).filter (fun x => decide (x ∈ S'))
    have hL_len : L.length = 4 := by
      rw [filter_sublist_length_eq_card List.nodup_range' hsub, hS'_card]
    exact noRainbowCliqueSkip_sound hS_rainbow (List.range' 8 13) 4 9 [7] [] k21_no_rk5_7
      (by decide) List.nodup_range' (List.nodup_singleton 7) (by simp [hw₀_mem])
      (fun x hx => by rw [List.mem_range'] at hx; rcases hx with ⟨i, _, rfl⟩; simp only [List.mem_singleton]; omega)
      (by simp) L List.filter_sublist hL_len
      (fun x hx => by
        have hx' : x ∈ S' := by simpa [L] using (List.mem_filter.mp hx).2
        exact Finset.mem_of_mem_erase hx')
  · rw [h14] at hw₀_mem hS'_range
    have hsub : ∀ x ∈ S', x ∈ List.range' 15 6 := by
      intro x hx
      have ⟨h1, h2⟩ := hS'_range x hx
      rw [List.mem_range']; exact ⟨x - 15, by omega, by omega⟩
    let L := (List.range' 15 6).filter (fun x => decide (x ∈ S'))
    have hL_len : L.length = 4 := by
      rw [filter_sublist_length_eq_card List.nodup_range' hsub, hS'_card]
    exact noRainbowCliqueSkip_sound hS_rainbow (List.range' 15 6) 4 2 [14] [] k21_no_rk5_14
      (by decide) List.nodup_range' (List.nodup_singleton 14) (by simp [hw₀_mem])
      (fun x hx => by rw [List.mem_range'] at hx; rcases hx with ⟨i, _, rfl⟩; simp only [List.mem_singleton]; omega)
      (by simp) L List.filter_sublist hL_len
      (fun x hx => by
        have hx' : x ∈ S' := by simpa [L] using (List.mem_filter.mp hx).2
        exact Finset.mem_of_mem_erase hx')

end Erdos811Proof

namespace Erdos811

/-- Axenovich and Clemen [AxCl24] conjecture that no complete graph $K_q$ with $q \ge 4$ has the
rainbow property. -/
theorem erdos_811.variants.cliques_conjecture (q : ℕ) (hq : 4 ≤ q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  by_cases h8 : 8 ≤ q
  · exact Erdos811Proof.not_hasRainbowProperty_ge_eight q h8
  · interval_cases q
    · exact Erdos811Proof.not_hasRainbowProperty_four
    · exact Erdos811Proof.not_hasRainbowProperty_five
    · exact Erdos811Proof.not_hasRainbowProperty_six
    · exact Erdos811Proof.not_hasRainbowProperty_seven

end Erdos811
