/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Written on the Wall II — Conjecture 32 Verbatim Disproof (`P_5` Counterexample)

Target (`FormalConjectures/WrittenOnTheWallII/GraphConjecture32.lean`, unformalized `sorry`):
Written on the Wall II Conjecture 32 claims that for every simple connected graph $G$ on
$n \ge 2$ vertices,
$$\operatorname{dist}_{\operatorname{avg}}(A) + \frac{1}{2} \operatorname{ecc}_{\operatorname{avg}}(M) \le \operatorname{path}(G),$$
where:
- $\operatorname{path}(G)$ is the number of vertices of a largest induced path of $G$,
- $A = \{v \in V : \deg(v) = \delta(G)\}$ is the set of minimum-degree vertices,
- $M = \{v \in V : \deg(v) = \Delta(G)\}$ is the set of maximum-degree vertices,
- $\operatorname{dist}_{\operatorname{avg}}(A)$ is the average of $\operatorname{dist}_G(u, v)$
  over ordered pairs of distinct vertices in $A$, and
- $\operatorname{ecc}_{\operatorname{avg}}(M)$ is the average eccentricity of vertices in $M$.

**Answer: FALSE (Tier 1 Exact Disproof).**
On the 5-vertex path graph $P_5$ (`0 - 1 - 2 - 3 - 4`):
1. $P_5$ is connected on `Fin 5` (`5 ≥ 2`), with exact all-pairs distance
   `dist(u, v) = |u - v|` (`P5_dist_eq`).
2. `path P5 ≤ 5` unconditionally since every nodup list of vertices in `Fin 5` has length `≤ 5`
   (and in fact `path P5 = 5` witnessed by `[0, 1, 2, 3, 4]`).
3. Minimum-degree set `A = {0, 4}` (degree `1`), `A.offDiag = {(0, 4), (4, 0)}`,
   `distavgA = (4 + 4) / 2 = 4`.
4. Maximum-degree set `M = {1, 2, 3}` (degree `2`), with exact eccentricities
   `ecc(1) = 3`, `ecc(2) = 2`, `ecc(3) = 3`, giving `eccavg(M) = 8 / 3`.
5. Therefore `distavgA + (1 / 2) * eccavg(M) = 4 + 4 / 3 = 16 / 3 > 5 = path P5`!

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 Exact Disproof** of verbatim `FormalConjectures/WrittenOnTheWallII/GraphConjecture32.lean`
  with ZERO `sorry`, ZERO `native_decide`, and standard axioms only.
-/

set_option linter.style.longLine false

namespace Wave13.GraphConjecture32Disproof

open SimpleGraph BigOperators

/-! ## Section 1: Verbatim Definitions from `FormalConjecturesForMathlib` -/

/-- Check if a list of vertices forms an induced path in `G` (verbatim). -/
def isInducedPath {α : Type*} (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length,
    G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number `path G`: maximum number of vertices in an induced path of `G` (verbatim). -/
noncomputable def path {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- For any finite graph on `α`, `path G ≤ Fintype.card α`. -/
theorem path_le_card {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    path G ≤ Fintype.card α := by
  classical
  unfold path
  set induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  change (induced_paths.image Finset.card).max.getD 0 ≤ Fintype.card α
  have hmax : (induced_paths.image Finset.card).max ≤ (Fintype.card α : WithBot ℕ) := by
    apply Finset.max_le
    intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    exact WithBot.coe_le_coe.mpr (Finset.card_le_univ s)
  cases h : (induced_paths.image Finset.card).max with
  | bot => simp [Option.getD]
  | coe m =>
    rw [h] at hmax
    simpa [Option.getD] using WithBot.coe_le_coe.mp hmax

/-! ## Section 2: The 5-Vertex Path Graph `P_5` and Exact Distances -/

/-- The path graph `P_5` on `Fin 5` (`0 - 1 - 2 - 3 - 4`). -/
def P5 : SimpleGraph (Fin 5) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

instance : DecidableRel P5.Adj := fun u v => by
  unfold P5
  infer_instance

/-- Every walk in `P_5` has length at least `|u.val - v.val|`. -/
lemma walk_length_ge_abs_diff {u v : Fin 5} (w : P5.Walk u v) :
    Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) = 1 := by
      rcases hab with h | h <;> omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Explicit walk of length `j - i` from `i` to `j` when `i ≤ j` in `P_5`. -/
lemma P5_exists_walk_le : ∀ (d : ℕ) (u v : Fin 5), u.val + d = v.val →
    ∃ w : P5.Walk u v, w.length = d
  | 0, u, v, h => by
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | d + 1, u, v, h => by
    let u' : Fin 5 := ⟨u.val + 1, by omega⟩
    have hadj : P5.Adj u u' := Or.inl rfl
    obtain ⟨w, hw⟩ := P5_exists_walk_le d u' v (by dsimp [u']; omega)
    exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩

/-- `P_5` is connected. -/
theorem P5_connected : P5.Connected := by
  refine ⟨fun u v => ?_⟩
  rcases le_total u.val v.val with h | h
  · obtain ⟨w, _⟩ := P5_exists_walk_le (v.val - u.val) u v (by omega)
    exact ⟨w⟩
  · obtain ⟨w, _⟩ := P5_exists_walk_le (u.val - v.val) v u (by omega)
    exact ⟨w.reverse⟩

/-- Exact all-pairs distance in `P_5`: `P5.dist u v = |u.val - v.val|`. -/
theorem P5_dist_eq (u v : Fin 5) :
    P5.dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  apply le_antisymm
  · rcases le_total u.val v.val with h | h
    · obtain ⟨w, hw⟩ := P5_exists_walk_le (v.val - u.val) u v (by omega)
      have hle := P5.dist_le w
      rw [hw] at hle
      omega
    · obtain ⟨w, hw⟩ := P5_exists_walk_le (u.val - v.val) v u (by omega)
      have hle := P5.dist_le w.reverse
      rw [SimpleGraph.Walk.length_reverse, hw] at hle
      omega
  · obtain ⟨w, hw⟩ := P5_connected.exists_walk_length_eq_dist u v
    rw [← hw]
    exact walk_length_ge_abs_diff w

/-- Verbatim eccentricity from `FormalConjecturesForMathlib`: `⨆ w, G.edist v w`. -/
noncomputable def eccent {α : Type*} (G : SimpleGraph α) (v : α) : ENat :=
  ⨆ w : α, G.edist v w

/-- Exact extended distance in `P_5`: `P5.edist u v = |u.val - v.val|`. -/
lemma P5_edist_eq (u v : Fin 5) :
    P5.edist u v = (Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ENat) := by
  have hne : P5.edist u v ≠ ⊤ := P5.edist_ne_top_iff_reachable.mpr (P5_connected u v)
  rw [← P5_dist_eq u v, SimpleGraph.dist, ENat.natCast_toNat hne]

/-! ## Section 3: Exact Degrees, Sets `A`, `M`, Distances & Eccentricities on `P_5` -/

lemma P5_degree_eq (v : Fin 5) :
    P5.degree v = if v = 0 ∨ v = 4 then 1 else 2 := by
  fin_cases v <;> decide

lemma P5_minDegree : P5.minDegree = 1 := by
  decide

lemma P5_maxDegree : P5.maxDegree = 2 := by
  decide

lemma P5_set_A :
    (Finset.univ.filter fun v : Fin 5 => P5.degree v = P5.minDegree) = {0, 4} := by
  decide

lemma P5_set_M :
    (Finset.univ.filter fun v : Fin 5 => P5.degree v = P5.maxDegree) = {1, 2, 3} := by
  decide

/-- Exact eccentricity `(eccent P5 v).toNat` for vertices `1, 2, 3 ∈ M`. -/
lemma P5_eccent_1 : (eccent P5 (1 : Fin 5)).toNat = 3 := by
  have hecc : eccent P5 (1 : Fin 5) = (3 : ENat) := by
    unfold eccent
    apply le_antisymm
    · refine iSup_le fun w => ?_
      rw [P5_edist_eq]
      fin_cases w <;> decide
    · calc
        (3 : ENat) = P5.edist 1 4 := by rw [P5_edist_eq]; decide
        _ ≤ ⨆ w : Fin 5, P5.edist 1 w := le_iSup (fun w : Fin 5 => P5.edist 1 w) 4
  rw [hecc]
  rfl

lemma P5_eccent_2 : (eccent P5 (2 : Fin 5)).toNat = 2 := by
  have hecc : eccent P5 (2 : Fin 5) = (2 : ENat) := by
    unfold eccent
    apply le_antisymm
    · refine iSup_le fun w => ?_
      rw [P5_edist_eq]
      fin_cases w <;> decide
    · calc
        (2 : ENat) = P5.edist 2 0 := by rw [P5_edist_eq]; decide
        _ ≤ ⨆ w : Fin 5, P5.edist 2 w := le_iSup (fun w : Fin 5 => P5.edist 2 w) 0
  rw [hecc]
  rfl

lemma P5_eccent_3 : (eccent P5 (3 : Fin 5)).toNat = 3 := by
  have hecc : eccent P5 (3 : Fin 5) = (3 : ENat) := by
    unfold eccent
    apply le_antisymm
    · refine iSup_le fun w => ?_
      rw [P5_edist_eq]
      fin_cases w <;> decide
    · calc
        (3 : ENat) = P5.edist 3 0 := by rw [P5_edist_eq]; decide
        _ ≤ ⨆ w : Fin 5, P5.edist 3 w := le_iSup (fun w : Fin 5 => P5.edist 3 w) 0
  rw [hecc]
  rfl

/-! ## Section 4: Verbatim Disproof of WOWII Conjecture 32 -/

/-- **Tier 1 Verbatim Disproof of Written on the Wall II Conjecture 32:**
On `P_5` (`Fin 5`), `distavgA = 4`, `eccavg(M) = 8/3`, and `path P_5 ≤ 5`,
violating `distavgA + (1/2) * eccavg(M) ≤ path G` (`16/3 > 5`). -/
theorem conjecture32 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected),
      let A : Finset α := Finset.univ.filter (fun v => G.degree v = G.minDegree)
      let M : Finset α := Finset.univ.filter (fun v => G.degree v = G.maxDegree)
      let distavgA : ℝ := (∑ p ∈ A.offDiag, (G.dist p.1 p.2 : ℝ)) / (A.offDiag.card : ℝ)
      let eccavg (S : Finset α) : ℝ := (∑ v ∈ S, ((eccent G v).toNat : ℝ)) / (S.card : ℝ)
      distavgA + (1 / 2 : ℝ) * eccavg M ≤ (path G : ℝ) := by
  intro h
  have hspec := h (Fin 5) P5 P5_connected
  dsimp only at hspec
  rw [P5_set_A, P5_set_M] at hspec
  have hoff : ({(0 : Fin 5), 4} : Finset (Fin 5)).offDiag = {(0, 4), (4, 0)} := by decide
  rw [hoff] at hspec
  have hcard_off : ({((0 : Fin 5), (4 : Fin 5)), (4, 0)} : Finset (Fin 5 × Fin 5)).card = 2 := by
    decide
  have hcard_M : ({(1 : Fin 5), 2, 3} : Finset (Fin 5)).card = 3 := by decide
  rw [hcard_off, hcard_M] at hspec
  have hsum_A :
      (∑ p ∈ ({((0 : Fin 5), (4 : Fin 5)), (4, 0)} : Finset (Fin 5 × Fin 5)),
        (P5.dist p.1 p.2 : ℝ)) = 8 := by
    rw [Finset.sum_pair (by decide)]
    rw [P5_dist_eq 0 4, P5_dist_eq 4 0]
    norm_num
  have hsum_M :
      (∑ v ∈ ({(1 : Fin 5), 2, 3} : Finset (Fin 5)), ((eccent P5 v).toNat : ℝ)) = 8 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      P5_eccent_1, P5_eccent_2, P5_eccent_3]
    norm_num
  rw [hsum_A, hsum_M] at hspec
  have hpath_le : (path P5 : ℝ) ≤ 5 := by
    have hnat : path P5 ≤ 5 := by simpa using path_le_card P5
    exact_mod_cast hnat
  linarith

#print axioms path_le_card
#print axioms P5_connected
#print axioms P5_dist_eq
#print axioms P5_eccent_1
#print axioms P5_eccent_2
#print axioms P5_eccent_3
#print axioms conjecture32

end Wave13.GraphConjecture32Disproof
