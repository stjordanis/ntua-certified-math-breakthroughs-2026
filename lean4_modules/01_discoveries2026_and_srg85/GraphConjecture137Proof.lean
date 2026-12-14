/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture137`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture137.lean`
(tagged `@[category research open, AMS 5]`):

For any nontrivial finite simple connected graph `G`,
$$\frac{4}{p(\overline{G})} \le \mathrm{path}(G),$$
where `path(G)` is the number of vertices of a largest induced path of `G`, and
`p(Gᶜ)` is the path covering number of the complement `Gᶜ`.

## Proof Outline
1. **Seinsche's Theorem (1974)** (`seinsche_theorem`): By strong induction on `Fintype.card α`,
   every finite `P_4`-free simple graph on `≥ 2` vertices has either `G` or `Gᶜ` disconnected.
2. **Component Lower Bound on Path Cover Number** (`card_connectedComponent_le_pathCoverNumber`):
   Every path in `Gᶜ` lies within a single connected component of `Gᶜ`, so
   `Fintype.card Gᶜ.ConnectedComponent ≤ pathCoverNumber Gᶜ`.
3. **Two-Case Closure**:
   - If `G` contains an induced `P_4`, then `path G ≥ 4` and `pathCoverNumber Gᶜ ≥ 1`, so
     `4 / pathCoverNumber Gᶜ ≤ 4 / (card CC(Gᶜ)) ≤ 4 ≤ path G`.
   - If `G` is `P_4`-free, since `G` is connected and `Nontrivial α`, Seinsche's Theorem yields
     `¬ Gᶜ.Connected`, hence `2 ≤ Fintype.card Gᶜ.ConnectedComponent ≤ pathCoverNumber Gᶜ`,
     while connectivity of `G` on `≥ 2` vertices yields an edge (induced `P_2`), giving `2 ≤ path G`.
     Hence `4 / pathCoverNumber Gᶜ ≤ 4 / (card CC(Gᶜ)) ≤ 2 ≤ path G`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms.
-/

namespace Discoveries2026.GraphConjecture137Proof

open SimpleGraph

/-! ## Verbatim Definitions from `FormalConjecturesForMathlib` -/

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length,
    G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- An explicit induced path witnesses a lower bound for `path G`. -/
theorem length_le_path_of_isInducedPath (G : SimpleGraph α) (l : List α)
    (hl : isInducedPath G l) : l.length ≤ path G := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α ↦
    ∃ vertices : List α, vertices.toFinset = s ∧ isInducedPath G vertices)
  have hmem : l.toFinset ∈ inducedPaths := by
    simp only [inducedPaths, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => simp [hmaximum] at hle
  | coe maximum =>
    rw [hmaximum] at hle
    have hleNat : l.toFinset.card ≤ maximum := WithBot.coe_le_coe.mp hle
    simpa [hmaximum, Option.getD] using hleNat

end Definitions

/-! ## Part 1: Seinsche's Theorem (1974) -/

/-- Explicit predicate for containing an induced 4-vertex path `P_4`. -/
def HasInducedP4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ v₀ v₁ v₂ v₃ : V,
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧
    ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₃

/-- `P_4` is self-complementary: `v₀ - v₁ - v₂ - v₃` in `G` yields `v₂ - v₀ - v₃ - v₁` in `Gᶜ`. -/
theorem hasInducedP4_compl {V : Type*} {G : SimpleGraph V} (h : HasInducedP4 G) :
    HasInducedP4 Gᶜ := by
  obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, a01, a12, a23, na02, na03, na13⟩ := h
  refine ⟨v₂, v₀, v₃, v₁, h02.symm, h23, h12.symm, h03, h01, h13.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨h02.symm, fun hadj => na02 hadj.symm⟩
  · exact ⟨h03, na03⟩
  · exact ⟨h13.symm, fun hadj => na13 hadj.symm⟩
  · intro ⟨_, hna⟩; exact hna a23
  · intro ⟨_, hna⟩; exact hna a12.symm
  · intro ⟨_, hna⟩; exact hna a01

/-- An induced `P_4` in an induced subgraph lifts to an induced `P_4` in `G`. -/
theorem hasInducedP4_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : HasInducedP4 (G.induce S)) : HasInducedP4 G := by
  obtain ⟨⟨v₀, _⟩, ⟨v₁, _⟩, ⟨v₂, _⟩, ⟨v₃, _⟩,
    h01, h02, h03, h12, h13, h23, a01, a12, a23, na02, na03, na13⟩ := h
  refine ⟨v₀, v₁, v₂, v₃,
    fun heq => h01 (Subtype.ext heq),
    fun heq => h02 (Subtype.ext heq),
    fun heq => h03 (Subtype.ext heq),
    fun heq => h12 (Subtype.ext heq),
    fun heq => h13 (Subtype.ext heq),
    fun heq => h23 (Subtype.ext heq),
    a01, a12, a23, na02, na03, na13⟩

/-- Complement commutes with taking an induced subgraph. -/
private theorem induce_compl_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp [SimpleGraph.compl_adj, Subtype.mk.injEq]

/-- Walking from any vertex `u ≠ x` to `x` first hits a neighbor of `x` reachable in `G - x`. -/
private theorem walk_hits_neighbor_of_x {V : Type*} {G : SimpleGraph V} {x : V} :
    ∀ {u v : V}, (hu : u ≠ x) → v = x → G.Walk u v →
      ∃ a : {y : V // y ≠ x}, (G.induce {y | y ≠ x}).Reachable ⟨u, hu⟩ a ∧ G.Adj a.1 x
  | u, _, hu, hv, .nil => (hu hv).elim
  | u, _, hu, hv, .cons (v := y) huy p' => by
    by_cases hy : y = x
    · subst hy
      exact ⟨⟨u, hu⟩, Reachable.refl _, huy⟩
    · obtain ⟨a, hreach, hadj⟩ := walk_hits_neighbor_of_x hy hv p'
      have hstep : (G.induce {y | y ≠ x}).Adj ⟨u, hu⟩ ⟨y, hy⟩ := huy
      exact ⟨a, hstep.reachable.trans hreach, hadj⟩

/-- Along a walk from a vertex satisfying `P` to one failing `P`, some edge crosses from `P` to `¬ P`. -/
private theorem walk_crossing {W : Type*} {H : SimpleGraph W} (P : W → Prop) :
    ∀ {u v : W}, H.Walk u v → P u → ¬ P v →
      ∃ w₁ w₂ : W, H.Reachable u w₁ ∧ H.Adj w₁ w₂ ∧ P w₁ ∧ ¬ P w₂
  | u, _, .nil, hPu, hnPu => (hnPu hPu).elim
  | u, _, .cons (v := y) huy q', hPu, hnPv => by
    by_cases hPy : P y
    · obtain ⟨w₁, w₂, hreach, hadj, hP1, hnP2⟩ := walk_crossing P q' hPy hnPv
      exact ⟨w₁, w₂, huy.reachable.trans hreach, hadj, hP1, hnP2⟩
    · exact ⟨u, y, Reachable.refl u, huy, hPu, hPy⟩

/-- Core structural step of Seinsche's Theorem: if `G` and `Gᶜ` are connected and deleting `x`
disconnects `G`, then `G` contains an induced `P_4`. -/
private theorem hasInducedP4_of_delete_disconnected {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hGc : Gᶜ.Connected) (x : V)
    (hdisc : ¬ (G.induce {y : V | y ≠ x}).Connected) : HasInducedP4 G := by
  let S : Set V := {y | y ≠ x}
  let H : SimpleGraph S := G.induce S
  -- Because `Gᶜ` is connected and `V` is nontrivial, `x` has a non-neighbor `b ≠ x` in `G`.
  obtain ⟨w, hwx⟩ := exists_ne x
  obtain ⟨pw⟩ := hGc.preconnected x w
  have hb_ex : ∃ b : V, b ≠ x ∧ ¬ G.Adj x b := by
    cases pw with
    | nil => exact (hwx rfl).elim
    | @cons _ b _ hxb _ =>
      exact ⟨b, hxb.1.symm, hxb.2⟩
  obtain ⟨b, hbx, hnxb⟩ := hb_ex
  let b' : S := ⟨b, hbx⟩
  have : Nonempty S := ⟨b'⟩
  -- Because `H` is disconnected, some `c' : S` is not reachable from `b'` in `H`.
  have hc_ex : ∃ c' : S, ¬ H.Reachable b' c' := by
    by_contra hall
    push Not at hall
    apply hdisc
    exact Connected.mk fun u' v' => (hall u').symm.trans (hall v')
  obtain ⟨c', hnbc⟩ := hc_ex
  -- Walk from `b` to `x` and from `c` to `x` in `G` to find neighbors `a₁'` (in `b'`'s component)
  -- and `a₂'` (in `c'`'s component).
  obtain ⟨pbx⟩ := hG.preconnected b x
  obtain ⟨a₁', hba₁, ha₁x⟩ := walk_hits_neighbor_of_x hbx rfl pbx
  obtain ⟨pcx⟩ := hG.preconnected c'.1 x
  obtain ⟨a₂', hca₂, ha₂x⟩ := walk_hits_neighbor_of_x c'.2 rfl pcx
  have hnba₂ : ¬ H.Reachable b' a₂' := fun h => hnbc (h.trans hca₂.symm)
  -- Along a walk in `H` from `a₁'` (adjacent to `x`) to `b'` (non-adjacent to `x`),
  -- find an edge `u' - v'` where `x` is adjacent to `u'` and not to `v'`.
  obtain ⟨q⟩ := hba₁.symm
  obtain ⟨u', v', ha₁u, huv, hxu, hnxv⟩ :=
    walk_crossing (fun z' : S => G.Adj x z'.1) q ha₁x.symm hnxb
  have hbu : H.Reachable b' u' := hba₁.trans ha₁u
  have hbv : H.Reachable b' v' := hbu.trans huv.reachable
  -- Now `[a₂'.1, x, u'.1, v'.1]` is an induced `P_4` in `G`.
  have ha₂_ne_u : a₂'.1 ≠ u'.1 := fun heq =>
    hnba₂ (by have : a₂' = u' := Subtype.ext heq; rw [this]; exact hbu)
  have ha₂_ne_v : a₂'.1 ≠ v'.1 := fun heq =>
    hnba₂ (by have : a₂' = v' := Subtype.ext heq; rw [this]; exact hbv)
  have hu_ne_v : u'.1 ≠ v'.1 := G.ne_of_adj huv
  have hna₂u : ¬ G.Adj a₂'.1 u'.1 := fun hadj =>
    hnba₂ (hbu.trans (show H.Adj u' a₂' from hadj.symm).reachable)
  have hna₂v : ¬ G.Adj a₂'.1 v'.1 := fun hadj =>
    hnba₂ (hbv.trans (show H.Adj v' a₂' from hadj.symm).reachable)
  exact ⟨a₂'.1, x, u'.1, v'.1,
    a₂'.2, ha₂_ne_u, ha₂_ne_v, u'.2.symm, v'.2.symm, hu_ne_v,
    ha₂x, hxu, huv, hna₂u, hna₂v, hnxv⟩

/-- Strong-induction engine for Seinsche's Theorem (fixed universe to avoid universe bumps). -/
private theorem seinsche_aux.{u} :
    ∀ n : ℕ, 2 ≤ n →
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        Fintype.card V = n → ¬ HasInducedP4 G → G.Connected → ¬ Gᶜ.Connected := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ G hcard hnoP4 hG hGc
    classical
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rcases eq_or_lt_of_le hn with rfl | hn3
    · -- Base case `|V| = 2`: any two distinct vertices must be adjacent in both `G` and `Gᶜ`, absurd.
      obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      obtain ⟨p⟩ := hG.preconnected x y
      have hadj : G.Adj x y := by
        cases p with
        | nil => exact (hxy rfl).elim
        | @cons _ z _ hxz _ =>
          have hzy : z = y := by
            by_contra hne
            have h3 : ({x, y, z} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Ne.symm hne]
              · simp [hxy, G.ne_of_adj hxz]
            have hle := Finset.card_le_univ ({x, y, z} : Finset V)
            rw [h3, hcard] at hle
            omega
          subst hzy
          exact hxz
      obtain ⟨q⟩ := hGc.preconnected x y
      cases q with
      | nil => exact hxy rfl
      | @cons _ z _ hxzc _ =>
        have hzy : z = y := by
          by_contra hne
          have h3 : ({x, y, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hne]
            · simp [hxy, Gᶜ.ne_of_adj hxzc]
          have hle := Finset.card_le_univ ({x, y, z} : Finset V)
          rw [h3, hcard] at hle
          omega
        subst hzy
        exact hxzc.2 hadj
    · -- Inductive step `|V| ≥ 3`: delete any vertex `x` and apply IH to `H = G - x`.
      obtain ⟨x⟩ := (inferInstance : Nonempty V)
      let S : Set V := {y | y ≠ x}
      let H : SimpleGraph S := G.induce S
      have hcardS : Fintype.card S = n - 1 := by
        have hfilt : (Finset.univ.filter fun y : V => y ∈ S) = Finset.univ.erase x := by
          ext y
          simp [S]
        rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, hcard]
      have hnoP4_H : ¬ HasInducedP4 H := fun h => hnoP4 (hasInducedP4_of_induce h)
      by_cases hH : H.Connected
      · have hHc_disc : ¬ Hᶜ.Connected :=
          ih (n - 1) (by omega) (by omega) S H hcardS hnoP4_H hH
        rw [induce_compl_eq] at hHc_disc
        have hP4_Gc : HasInducedP4 Gᶜ :=
          hasInducedP4_of_delete_disconnected hGc (by rwa [compl_compl]) x hHc_disc
        have hP4_G : HasInducedP4 G := by
          have := hasInducedP4_compl hP4_Gc
          rwa [compl_compl] at this
        exact hnoP4 hP4_G
      · exact hnoP4 (hasInducedP4_of_delete_disconnected hG hGc x hH)

/--
**Seinsche's Theorem (1974):** Every finite connected `P_4`-free simple graph on at least
2 vertices has a disconnected complement.
-/
theorem seinsche_theorem {α : Type*} [Fintype α] [Nontrivial α]
    (G : SimpleGraph α) (hG : G.Connected) (hnoP4 : ¬ HasInducedP4 G) :
    ¬ Gᶜ.Connected :=
  seinsche_aux (Fintype.card α) (Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial α›)
    α G rfl hnoP4 hG

/-! ## Part 2: Path Cover, Connected Components, and Induced Path Bounds -/

/-- An induced `P_4` yields an `isInducedPath` of length 4. -/
theorem exists_isInducedPath_four_of_hasInducedP4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h : HasInducedP4 G) :
    ∃ l : List α, l.length = 4 ∧ isInducedPath G l := by
  obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, a01, a12, a23, na02, na03, na13⟩ := h
  refine ⟨[v₀, v₁, v₂, v₃], rfl, ?_, ?_⟩
  · simp [h01, h02, h03, h12, h13, h23]
  · intro i j
    have na20 : ¬ G.Adj v₂ v₀ := fun h' => na02 h'.symm
    have na30 : ¬ G.Adj v₃ v₀ := fun h' => na03 h'.symm
    have na31 : ¬ G.Adj v₃ v₁ := fun h' => na13 h'.symm
    fin_cases i <;> fin_cases j <;>
      simp [a01, a01.symm, a12, a12.symm, a23, a23.symm, na02, na20, na03, na30, na13, na31]

/-- Any connected graph on `≥ 2` vertices contains an induced path of length `≥ 2`. -/
theorem two_le_path_of_connected {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} (hG : G.Connected) : 2 ≤ path G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ huw _ =>
    have hl : isInducedPath G [u, w] := by
      refine ⟨?_, ?_⟩
      · simp [G.ne_of_adj huw]
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [huw, huw.symm]
    exact length_le_path_of_isInducedPath G [u, w] hl

/-- The singleton path cover `{ {v} | v : α }` shows the set in `pathCoverNumber` is nonempty. -/
private theorem pathCover_nonempty {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }.Nonempty := by
  let P : Finset (Finset α) := Finset.univ.image (fun v : α => ({v} : Finset α))
  refine ⟨P.card, P, rfl, ?_, ?_, ?_⟩
  · intro s1 hs1 s2 hs2 hne
    obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨v2, _, rfl⟩ := Finset.mem_image.mp hs2
    have hv : v1 ≠ v2 := fun h => hne (congrArg singleton h)
    exact Finset.disjoint_singleton.mpr hv
  · intro v _
    exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩,
      Finset.mem_singleton_self v⟩
  · intro s hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩

/-- Every vertex in a walk's support is reachable from the walk's start vertex. -/
private theorem reachable_of_mem_support {α : Type*} {G : SimpleGraph α} :
    ∀ {u v w : α} (p : G.Walk u v), w ∈ p.support → G.Reachable u w
  | _, _, _, .nil, hw => by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact Reachable.refl _
  | _, _, _, .cons huv p', hw => by
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Reachable.refl _
    · exact huv.reachable.trans (reachable_of_mem_support p' hw')

/-- Every vertex in a walk's support lies in the same connected component as the walk's start vertex. -/
private theorem connectedComponentMk_eq_of_mem_support {α : Type*} {G : SimpleGraph α}
    {u v w : α} (p : G.Walk u v) (hw : w ∈ p.support) :
    G.connectedComponentMk w = G.connectedComponentMk u :=
  (ConnectedComponent.eq).mpr (reachable_of_mem_support p hw).symm

/--
**Component-to-Path-Cover Lower Bound:** Every path in a path cover lies inside a single
connected component, so `Fintype.card G.ConnectedComponent ≤ pathCoverNumber G`.
-/
theorem card_connectedComponent_le_pathCoverNumber {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [Fintype G.ConnectedComponent] :
    Fintype.card G.ConnectedComponent ≤ pathCoverNumber G := by
  classical
  apply le_csInf (pathCover_nonempty G)
  rintro k ⟨P, rfl, _, hcov, hpaths⟩
  -- Define a surjection from `P` onto `G.ConnectedComponent` via any representative vertex of each path.
  have hrep : ∀ s : P, ∃ c : G.ConnectedComponent, ∀ v ∈ s.1, G.connectedComponentMk v = c := by
    rintro ⟨s, hs⟩
    obtain ⟨u, v, p, _, rfl⟩ := hpaths s hs
    refine ⟨G.connectedComponentMk u, ?_⟩
    intro w hw
    rw [List.mem_toFinset] at hw
    exact connectedComponentMk_eq_of_mem_support p hw
  choose f hf using hrep
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    have hv : v ∈ P.biUnion id := hcov (Finset.mem_univ v)
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hv
    exact ⟨⟨s, hs⟩, (hf ⟨s, hs⟩ v hvs).symm⟩
  calc
    Fintype.card G.ConnectedComponent ≤ Fintype.card P := Fintype.card_le_of_surjective f hsurj
    _ = P.card := Fintype.card_coe P

/-- A disconnected nonempty graph has at least 2 connected components. -/
theorem two_le_card_connectedComponent_of_not_connected {α : Type*} [Fintype α] [Nonempty α]
    (G : SimpleGraph α) [Fintype G.ConnectedComponent] (hdisc : ¬ G.Connected) :
    2 ≤ Fintype.card G.ConnectedComponent := by
  have hnot_pre : ¬ G.Preconnected := fun h => hdisc ⟨h⟩
  unfold Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u, v, hnuv⟩ := hnot_pre
  have hne : G.connectedComponentMk u ≠ G.connectedComponentMk v := by
    intro heq
    exact hnuv (ConnectedComponent.eq.mp heq)
  have : Nontrivial G.ConnectedComponent := ⟨⟨_, _, hne⟩⟩
  exact Fintype.one_lt_card_iff_nontrivial.mpr this

/-! ## Part 3: Tier 1 Machine-Checked Proofs of `GraphConjecture137` -/

/--
**Strengthened Component Form of `GraphConjecture137`:**
For any nontrivial finite simple connected graph `G`,
`4 / (Fintype.card Gᶜ.ConnectedComponent) ≤ path G`.
-/
theorem conjecture137_connectedComponent {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [Fintype Gᶜ.ConnectedComponent] (h : G.Connected) :
    (4 : ℝ) / (Fintype.card Gᶜ.ConnectedComponent : ℝ) ≤ (path G : ℝ) := by
  by_cases hP4 : HasInducedP4 G
  · obtain ⟨l, hlen, hind⟩ := exists_isInducedPath_four_of_hasInducedP4 hP4
    have h4 : (4 : ℕ) ≤ path G := by
      have := length_le_path_of_isInducedPath G l hind
      omega
    have hcc1 : 1 ≤ Fintype.card Gᶜ.ConnectedComponent := by
      obtain ⟨v⟩ := (inferInstance : Nonempty α)
      have : Nonempty Gᶜ.ConnectedComponent := ⟨Gᶜ.connectedComponentMk v⟩
      exact Fintype.card_pos
    have hcc1R : (1 : ℝ) ≤ (Fintype.card Gᶜ.ConnectedComponent : ℝ) := by exact_mod_cast hcc1
    have h4R : (4 : ℝ) ≤ (path G : ℝ) := by exact_mod_cast h4
    have hdiv : (4 : ℝ) / (Fintype.card Gᶜ.ConnectedComponent : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · have hdisc : ¬ Gᶜ.Connected := seinsche_theorem G h hP4
    have hcc2 : 2 ≤ Fintype.card Gᶜ.ConnectedComponent :=
      two_le_card_connectedComponent_of_not_connected Gᶜ hdisc
    have hpath2 : 2 ≤ path G := two_le_path_of_connected h
    have hcc2R : (2 : ℝ) ≤ (Fintype.card Gᶜ.ConnectedComponent : ℝ) := by exact_mod_cast hcc2
    have hpath2R : (2 : ℝ) ≤ (path G : ℝ) := by exact_mod_cast hpath2
    have hdiv : (4 : ℝ) / (Fintype.card Gᶜ.ConnectedComponent : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

/--
**Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture137.conjecture137`:**
For any nontrivial finite simple connected graph `G`,
$$\frac{4}{p(\overline{G})} \le \mathrm{path}(G).$$
-/
theorem conjecture137 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected) :
    (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ (path G : ℝ) := by
  classical
  let : Fintype Gᶜ.ConnectedComponent :=
    Fintype.ofSurjective Gᶜ.connectedComponentMk (fun c => c.exists_rep)
  have hcc_le_pc : Fintype.card Gᶜ.ConnectedComponent ≤ pathCoverNumber Gᶜ :=
    card_connectedComponent_le_pathCoverNumber Gᶜ
  have hcc_pos : 0 < Fintype.card Gᶜ.ConnectedComponent := by
    obtain ⟨v⟩ := (inferInstance : Nonempty α)
    have : Nonempty Gᶜ.ConnectedComponent := ⟨Gᶜ.connectedComponentMk v⟩
    exact Fintype.card_pos
  have hcc_posR : (0 : ℝ) < (Fintype.card Gᶜ.ConnectedComponent : ℝ) := by
    exact_mod_cast hcc_pos
  have hcc_le_pcR : (Fintype.card Gᶜ.ConnectedComponent : ℝ) ≤ (pathCoverNumber Gᶜ : ℝ) := by
    exact_mod_cast hcc_le_pc
  have hdiv_le :
      (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ (4 : ℝ) / (Fintype.card Gᶜ.ConnectedComponent : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) hcc_posR hcc_le_pcR
  exact hdiv_le.trans (conjecture137_connectedComponent G h)

#print axioms seinsche_theorem
#print axioms card_connectedComponent_le_pathCoverNumber
#print axioms conjecture137_connectedComponent
#print axioms conjecture137

end Discoveries2026.GraphConjecture137Proof
