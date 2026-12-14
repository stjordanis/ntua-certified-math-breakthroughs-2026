/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture356`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture356.lean`
(tagged `@[category research open, AMS 5]`):

For every finite tree `T` on `n > 2` vertices,
$$|C(T)| \cdot \frac{\sum_{v \in P} \mathrm{dist}(v, L)}{|P|} \le \gamma_t(T),$$
where `L = {v | T.degree v = 1}` is the set of leaves, `P = {v | 0 < distToSet T v L}` is the set
of non-leaf vertices, `C(T) = T.center`, and `γ_t(T) = T.totalDominationNumber`.

## Proof Outline
Let `D = T.diam` (`D ≥ 2` since `T` is a tree on `n > 2` vertices), let `q : T.Walk u₀ v₀` be a
diametral path of length `D`, and let `Q = q.support.toFinset` (`|Q| = D + 1`).

1. **Tree Path-Projection Identity (`tree_dist_via_path_proj`):**
   For every vertex `x`, the closest vertex `y ∈ Q` to `x` satisfies
   `T.dist x z = T.dist x y + T.dist y z` for all `z ∈ Q`.
2. **Jordan Tree Center Theorem (`tree_center_even` / `tree_center_odd`):**
   Using (1), every `w ∈ Q` has `T.eccent w = max (T.dist u₀ w) (D - T.dist u₀ w)`, while every
   `x ∉ Q` has `T.eccent x ≥ (D + 1) / 2 + 1`. Hence `T.radius = (D + 1) / 2`, and:
   - If `D = 2r` is even, `T.center = {q.getVert r}`, so `T.center.ncard = 1`.
   - If `D = 2r - 1` is odd (`r ≥ 2`), `T.center = {q.getVert (r - 1), q.getVert r}` (adjacent),
     so `T.center.ncard = 2`.
3. **Diametral Total Domination Bound (`diam_add_one_le_two_mul_totalDom`):**
   Every vertex `s` of `T` has at most `2` neighbors in `Q` (since `z ↦ T.dist u₀ z` is injective
   on `Q` and tree adjacency shifts `T.dist u₀` by `±1`). Because any total dominating set `S`
   dominates all of `Q`, double counting yields `D + 1 = |Q| ≤ 2 * |S|`, hence `D + 1 ≤ 2 * γ_t(T)`.
4. **Leaf-Distance Bound & Downward-Height Chebyshev:**
   - **Even `D = 2r`:** Extending any `v` downward away from the unique center `c` to a farthest
     vertex hits a leaf `ℓ ∈ L` with `T.dist v ℓ ≤ T.dist c ℓ ≤ r`, giving
     `1 * avg(distToSet T · L) ≤ r = D / 2 ≤ γ_t(T)`.
   - **Odd `D = 2r - 1` (`r ≥ 2`):** Splitting `T` across the unique central edge `c₁ - c₂`
     partitions `α` into two rooted subtrees `V₁ = {v | dist c₁ v < dist c₂ v}` and
     `V₂ = {v | dist c₂ v < dist c₁ v}` of depth `≤ r - 1`. On `P₁ = P ∩ V₁`, define downward leaf
     height `h₁(v) = min { T.dist v ℓ | ℓ ∈ L ∩ sub₁(v) } ∈ [1, r - 1]`. Stepping one edge toward a
     closest downward leaf gives an INJECTIVE map `{v ∈ P₁ | h₁(v) = k + 1} ↪ {w ∈ P₁ | h₁(w) = k}`
     (unique parents in a tree!), so level counts `a_k = #{v ∈ P₁ | h₁(v) = k}` are antitone on
     `[1, r - 1]`. By integer pair-cancellation Chebyshev (`chebyshev_antitone`),
     `2 * ∑_{v ∈ P₁} distToSet T v L ≤ 2 * ∑_{v ∈ P₁} h₁(v) ≤ r * |P₁|`. Summing both halves gives
     `2 * ∑_{v ∈ P} distToSet T v L ≤ r * |P|`, hence `2 * avg ≤ r = (D + 1) / 2 ≤ γ_t(T)`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture356Proof

open SimpleGraph Finset

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
noncomputable def distToSet (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsTotalNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G D
  card_eq : D.card = n

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

end Definitions

/-! ## Part 1: Pure Integer Chebyshev Lemma for Antitone Sequences -/

/-- For any antitone sequence `f : ℕ → ℕ` on `[lo, hi]`,
`2 * ∑ k ∈ Icc lo hi, k * f k ≤ (lo + hi) * ∑ k ∈ Icc lo hi, f k`. -/
private theorem chebyshev_antitone (f : ℕ → ℕ) :
    ∀ d lo hi : ℕ, hi - lo = d →
      (∀ a b, lo ≤ a → a ≤ b → b ≤ hi → f b ≤ f a) →
      2 * ∑ k ∈ Finset.Icc lo hi, k * f k ≤ (lo + hi) * ∑ k ∈ Finset.Icc lo hi, f k := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro lo hi hd hanti
    by_cases hgt : hi < lo
    · have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty]; simp
    · by_cases heq : lo = hi
      · subst heq
        simp only [Finset.Icc_self, Finset.sum_singleton]
        nlinarith
      · have hlt : lo < hi := by omega
        -- Split Icc lo hi = insert lo (insert hi (Icc (lo + 1) (hi - 1)))
        have hlo_not_hi : lo ≠ hi := ne_of_lt hlt
        have hlo_not_mid : lo ∉ Finset.Icc (lo + 1) (hi - 1) := by
          simp only [Finset.mem_Icc]; omega
        have hhi_not_mid : hi ∉ Finset.Icc (lo + 1) (hi - 1) := by
          simp only [Finset.mem_Icc]; omega
        have hset : Finset.Icc lo hi = insert lo (insert hi (Finset.Icc (lo + 1) (hi - 1))) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hsum_k : ∑ k ∈ Finset.Icc lo hi, k * f k =
            lo * f lo + hi * f hi + ∑ k ∈ Finset.Icc (lo + 1) (hi - 1), k * f k := by
          rw [hset, Finset.sum_insert (by simp [hlo_not_hi, hlo_not_mid]),
            Finset.sum_insert hhi_not_mid]
          omega
        have hsum_f : ∑ k ∈ Finset.Icc lo hi, f k =
            f lo + f hi + ∑ k ∈ Finset.Icc (lo + 1) (hi - 1), f k := by
          rw [hset, Finset.sum_insert (by simp [hlo_not_hi, hlo_not_mid]),
            Finset.sum_insert hhi_not_mid]
          omega
        have hmid : 2 * ∑ k ∈ Finset.Icc (lo + 1) (hi - 1), k * f k ≤
            (lo + hi) * ∑ k ∈ Finset.Icc (lo + 1) (hi - 1), f k := by
          by_cases hstep : lo + 1 ≤ hi - 1
          · have hsub_d : (hi - 1) - (lo + 1) < d := by omega
            have hih := ih ((hi - 1) - (lo + 1)) hsub_d (lo + 1) (hi - 1) rfl
              (fun a b ha hab hb => hanti a b (by omega) hab (by omega))
            have hmid_eq : (lo + 1) + (hi - 1) = lo + hi := by omega
            rwa [hmid_eq] at hih
          · have hempty : Finset.Icc (lo + 1) (hi - 1) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hempty]; simp
        have hpair : 2 * (lo * f lo + hi * f hi) ≤ (lo + hi) * (f lo + f hi) := by
          have hfl : f hi ≤ f lo := hanti lo hi (le_refl _) (le_of_lt hlt) (le_refl _)
          nlinarith
        rw [hsum_k, hsum_f]
        nlinarith

/-! ## Part 2: Core Tree Path & Distance Lemmas -/

section TreeHelpers

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem tree_dist_triangle {T : SimpleGraph α} (hT : T.IsTree) (u v w : α) :
    T.dist u w ≤ T.dist u v + T.dist v w := by
  obtain ⟨p1, hp1⟩ := (hT.connected u v).exists_walk_length_eq_dist
  obtain ⟨p2, hp2⟩ := (hT.connected v w).exists_walk_length_eq_dist
  have hle := T.dist_le (p1.append p2)
  rw [Walk.length_append, hp1, hp2] at hle
  exact hle

omit [Fintype α] [DecidableEq α] in
private theorem tree_dist_eq_path_length {T : SimpleGraph α} (hT : T.IsTree)
    {u v : α} {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hqlen⟩ := (hT.connected u v).exists_path_of_dist
  have := hT.isAcyclic.subsingleton_path u v
  have hpeq : (⟨p, hp⟩ : T.Path u v) = ⟨q, hq⟩ := Subsingleton.elim _ _
  have : p = q := congrArg Subtype.val hpeq
  rw [this, hqlen]

omit [Fintype α] [DecidableEq α] in
private theorem tree_dist_add_of_mem_path {T : SimpleGraph α} (hT : T.IsTree)
    {u v w : α} {p : T.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support) :
    T.dist u w + T.dist w v = T.dist u v := by
  have h1 : (p.takeUntil w hw).length = T.dist u w :=
    tree_dist_eq_path_length hT (hp.takeUntil hw)
  have h2 : (p.dropUntil w hw).length = T.dist w v :=
    tree_dist_eq_path_length hT (hp.dropUntil hw)
  have h3 : p.length = T.dist u v := tree_dist_eq_path_length hT hp
  have happ : (p.takeUntil w hw).append (p.dropUntil w hw) = p := Walk.take_spec p hw
  have hlen := congrArg Walk.length happ
  rw [Walk.length_append] at hlen
  omega

omit [Fintype α] [DecidableEq α] in
private theorem tree_unique_parent {T : SimpleGraph α} (hT : T.IsTree) (r v w₁ w₂ : α)
    (h1 : T.Adj v w₁) (h2 : T.Adj v w₂)
    (hd1 : T.dist r w₁ + 1 = T.dist r v) (hd2 : T.dist r w₂ + 1 = T.dist r v) :
    w₁ = w₂ := by
  obtain ⟨p₁, hp₁, _⟩ := (hT.connected w₁ r).exists_path_of_dist
  obtain ⟨p₂, hp₂, _⟩ := (hT.connected w₂ r).exists_path_of_dist
  have hv1 : v ∉ p₁.support := by
    intro hmem
    have hadd := tree_dist_add_of_mem_path hT hp₁ hmem
    rw [SimpleGraph.dist_comm (u := v) (v := r), SimpleGraph.dist_comm (u := w₁) (v := r)] at hadd
    omega
  have hv2 : v ∉ p₂.support := by
    intro hmem
    have hadd := tree_dist_add_of_mem_path hT hp₂ hmem
    rw [SimpleGraph.dist_comm (u := v) (v := r), SimpleGraph.dist_comm (u := w₂) (v := r)] at hadd
    omega
  have hq1 : (Walk.cons h1 p₁).IsPath := Walk.IsPath.cons hp₁ hv1
  have hq2 : (Walk.cons h2 p₂).IsPath := Walk.IsPath.cons hp₂ hv2
  have := hT.isAcyclic.subsingleton_path v r
  have heq : (⟨Walk.cons h1 p₁, hq1⟩ : T.Path v r) = ⟨Walk.cons h2 p₂, hq2⟩ := Subsingleton.elim _ _
  have hwalk : Walk.cons h1 p₁ = Walk.cons h2 p₂ := congrArg Subtype.val heq
  injection hwalk

omit [Fintype α] [DecidableEq α] in
private theorem tree_path_append_isPath_of_inter {T : SimpleGraph α}
    {x y z : α} {p₁ : T.Walk x y} {p₂ : T.Walk y z}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = y) :
    (p₁.append p₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hnd1 : p₁.support.Nodup := hp₁.support_nodup
  have hnd2 : p₂.support.Nodup := hp₂.support_nodup
  have hsup2 : p₂.support = y :: p₂.support.tail := by
    cases p₂ <;> simp [Walk.support_nil, Walk.support_cons]
  rw [hsup2] at hnd2
  obtain ⟨hy_not_tail, hnd2_tail⟩ := List.nodup_cons.mp hnd2
  refine List.nodup_append.mpr ⟨hnd1, hnd2_tail, ?_⟩
  intro a ha1 b hb2 hab
  subst hab
  have ha2 : a ∈ p₂.support := by rw [hsup2]; exact List.mem_cons_of_mem y hb2
  have hay : a = y := hinter a ha1 ha2
  subst hay
  exact hy_not_tail hb2

private theorem tree_subpath_subset_support {T : SimpleGraph α} (hT : T.IsTree)
    {u₀ v₀ y z : α} {q : T.Walk u₀ v₀} (hq : q.IsPath)
    (hy : y ∈ q.support) (hz : z ∈ q.support)
    {p : T.Walk y z} (hp : p.IsPath) :
    ∀ w ∈ p.support, w ∈ q.support := by
  have happ : (q.takeUntil y hy).append (q.dropUntil y hy) = q := Walk.take_spec q hy
  have hz_or : z ∈ (q.takeUntil y hy).support ∨ z ∈ (q.dropUntil y hy).support := by
    rw [← happ, Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hz_or with hz1 | hz2
  · let p' : T.Walk y z := ((q.takeUntil y hy).dropUntil z hz1).reverse
    have hp' : p'.IsPath := ((hq.takeUntil hy).dropUntil hz1).reverse
    have := hT.isAcyclic.subsingleton_path y z
    have heq : p = p' := congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : T.Path y z) ⟨p', hp'⟩)
    intro w hw
    rw [heq, Walk.support_reverse, List.mem_reverse] at hw
    exact Walk.support_takeUntil_subset_support q hy
      (Walk.support_dropUntil_subset_support (q.takeUntil y hy) hz1 hw)
  · let p' : T.Walk y z := (q.dropUntil y hy).takeUntil z hz2
    have hp' : p'.IsPath := (hq.dropUntil hy).takeUntil hz2
    have := hT.isAcyclic.subsingleton_path y z
    have heq : p = p' := congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : T.Path y z) ⟨p', hp'⟩)
    intro w hw
    rw [heq] at hw
    exact Walk.support_dropUntil_subset_support q hy
      (Walk.support_takeUntil_subset_support (q.dropUntil y hy) hz2 hw)

/-- **Tree Path-Projection Identity:** For any path `q` in a tree `T` and any vertex `x`,
there exists `y ∈ q.support` such that `T.dist x z = T.dist x y + T.dist y z` for all `z ∈ q.support`. -/
private theorem tree_dist_via_path_proj {T : SimpleGraph α} (hT : T.IsTree)
    {u₀ v₀ : α} {q : T.Walk u₀ v₀} (hq : q.IsPath) (x : α) :
    ∃ y ∈ q.support.toFinset, ∀ z ∈ q.support.toFinset, T.dist x z = T.dist x y + T.dist y z := by
  have hQne : q.support.toFinset.Nonempty := ⟨u₀, List.mem_toFinset.mpr (Walk.start_mem_support q)⟩
  obtain ⟨y, hyQ, hymin⟩ := Finset.exists_min_image q.support.toFinset (fun w => T.dist x w) hQne
  refine ⟨y, hyQ, fun z hzQ => ?_⟩
  obtain ⟨p₁, hp₁, _⟩ := (hT.connected x y).exists_path_of_dist
  obtain ⟨p₂, hp₂, _⟩ := (hT.connected y z).exists_path_of_dist
  have hinter : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = y := by
    intro w hw1 hw2
    have hwQ : w ∈ q.support.toFinset :=
      List.mem_toFinset.mpr (tree_subpath_subset_support hT hq
        (List.mem_toFinset.mp hyQ) (List.mem_toFinset.mp hzQ) hp₂ w hw2)
    have hmin : T.dist x y ≤ T.dist x w := hymin w hwQ
    have hadd := tree_dist_add_of_mem_path hT hp₁ hw1
    have h0 : T.dist w y = 0 := by omega
    exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (fun hnr => hnr (hT.connected w y))
  have happ : (p₁.append p₂).IsPath := tree_path_append_isPath_of_inter hp₁ hp₂ hinter
  have hlen := tree_dist_eq_path_length hT happ
  rw [Walk.length_append, tree_dist_eq_path_length hT hp₁, tree_dist_eq_path_length hT hp₂] at hlen
  exact hlen.symm

/-- Distance formula between any two vertices on a path `q` in a tree `T`. -/
private theorem tree_dist_on_path {T : SimpleGraph α} (hT : T.IsTree)
    {u₀ v₀ : α} {q : T.Walk u₀ v₀} (hq : q.IsPath)
    {w z : α} (hw : w ∈ q.support) (hz : z ∈ q.support) :
    (T.dist u₀ w ≤ T.dist u₀ z ∧ T.dist u₀ w + T.dist w z = T.dist u₀ z) ∨
    (T.dist u₀ z ≤ T.dist u₀ w ∧ T.dist u₀ z + T.dist z w = T.dist u₀ w) := by
  have happ : (q.takeUntil w hw).append (q.dropUntil w hw) = q := Walk.take_spec q hw
  have hz_or : z ∈ (q.takeUntil w hw).support ∨ z ∈ (q.dropUntil w hw).support := by
    rw [← happ, Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hz_or with hz1 | hz2
  · right
    have hadd := tree_dist_add_of_mem_path hT (hq.takeUntil hw) hz1
    exact ⟨by omega, hadd⟩
  · left
    have h1 := tree_dist_add_of_mem_path hT hq hw
    have h2 := tree_dist_add_of_mem_path hT hq hz
    have h3 := tree_dist_add_of_mem_path hT (hq.dropUntil hw) hz2
    omega

/-- Along any path `q`, `q.getVert i` has distance `i` from `u₀` for `i ≤ q.length`. -/
private theorem tree_dist_getVert {T : SimpleGraph α} (hT : T.IsTree)
    {u₀ v₀ : α} {q : T.Walk u₀ v₀} (hq : q.IsPath) {i : ℕ} (hi : i ≤ q.length) :
    T.dist u₀ (q.getVert i) = i := by
  have hex : ∀ {a b : α} (w : T.Walk a b), w.IsPath → ∀ k ≤ w.length,
      ∃ p : T.Walk a (w.getVert k), p.IsPath ∧ p.length = k ∧ ∀ x ∈ p.support, x ∈ w.support := by
    intro a b w hw
    induction w with
    | nil =>
      intro k hk
      simp only [Walk.length_nil] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun x hx => hx⟩
    | @cons a b c hab w' ih =>
      intro k hk
      cases k with
      | zero =>
        change ∃ p : T.Walk a a, p.IsPath ∧ p.length = 0 ∧ ∀ x ∈ p.support, x ∈ (Walk.cons hab w').support
        exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun x hx => by
          rw [Walk.support_nil, List.mem_singleton] at hx
          subst hx; exact Walk.start_mem_support _⟩
      | succ j =>
        simp only [Walk.length_cons] at hk
        simp only [Walk.getVert_cons_succ]
        obtain ⟨p, hp, hplen, hpsub⟩ := ih hw.of_cons j (by omega)
        have ha_not_in_w' : a ∉ w'.support := (List.nodup_cons.mp hw.support_nodup).1
        have ha_not_in_p : a ∉ p.support := fun h => ha_not_in_w' (hpsub a h)
        refine ⟨Walk.cons hab p, Walk.IsPath.cons hp ha_not_in_p, by simp [hplen], fun x hx => ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (hpsub x hx')
  obtain ⟨p, hp, hplen, _⟩ := hex q hq i hi
  rw [← tree_dist_eq_path_length hT hp, hplen]

/-- Consecutive vertices `q.getVert i` and `q.getVert (i + 1)` are adjacent when `i < q.length`. -/
private theorem walk_adj_getVert_succ {T : SimpleGraph α}
    {u₀ v₀ : α} (q : T.Walk u₀ v₀) {i : ℕ} (hi : i < q.length) :
    T.Adj (q.getVert i) (q.getVert (i + 1)) := by
  induction q generalizing i with
  | nil => simp at hi
  | @cons a b c hab p ih =>
    cases i with
    | zero => simpa using hab
    | succ k =>
      simp only [Walk.length_cons] at hi
      exact ih (by omega)

/-- Any finite tree on `n > 2` vertices has diameter `T.diam ≥ 2`. -/
private theorem tree_two_le_diam {T : SimpleGraph α} (hT : T.IsTree) (hn : 2 < Fintype.card α) :
    2 ≤ T.diam := by
  have hne : Nonempty α := hT.connected.nonempty
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hne : Nonempty α := hT.connected.nonempty
  have hediam_ne_top : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  by_contra hlt
  have hle1 : T.diam ≤ 1 := by omega
  -- Pick 3 distinct vertices a, b, c
  have hcard3 : 2 < (Finset.univ : Finset α).card := by simpa using hn
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ : Finset α).card)
  have hcard2 : 1 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hcard2
  have hab_ne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hac_ne : a ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hadj_of_ne : ∀ x y : α, x ≠ y → T.Adj x y := by
    intro x y hxy
    have hdle : T.dist x y ≤ 1 := (T.dist_le_diam hediam_ne_top).trans hle1
    have hdne : T.dist x y ≠ 0 := by
      intro h0
      exact hxy ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (hT.connected x y)))
    exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hab : T.Adj a b := hadj_of_ne a b hab_ne
  have hbc' : T.Adj b c := hadj_of_ne b c hbc
  have hca : T.Adj c a := hadj_of_ne c a hac_ne.symm
  let cyc : T.Walk a a := Walk.cons hab (Walk.cons hbc' (Walk.cons hca Walk.nil))
  have hcyc : cyc.IsCycle := by
    refine Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk ?_) (by simp [cyc])) ?_
    · simp [cyc, hab_ne, hab_ne.symm, hac_ne, hac_ne.symm, hbc]
    · simp [cyc, hab_ne.symm, hac_ne.symm, hbc]
  exact hT.isAcyclic cyc hcyc

/-- Every vertex `x` has `T.eccent x = ((Finset.univ.sup (T.dist x)) : ℕ∞)`. -/
private theorem eccent_eq_coe_sup_dist {T : SimpleGraph α} (hT : T.IsTree) (x : α) :
    T.eccent x = ((Finset.univ.sup fun y => T.dist x y : ℕ) : ℕ∞) := by
  have hne : Nonempty α := hT.connected.nonempty
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro y
    rw [← (hT.connected x y).coe_dist_eq_edist]
    exact_mod_cast Finset.le_sup (f := fun y => T.dist x y) (Finset.mem_univ y)
  · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
      (fun y => T.dist x y)
    have hy' : (Finset.univ.sup fun y => T.dist x y) = T.dist x y := hy
    rw [hy', (hT.connected x y).coe_dist_eq_edist]
    exact SimpleGraph.edist_le_eccent

/-! ## Part 3: Diametral Total Domination Bound `D + 1 ≤ 2 * totalDominationNumber T` -/

private theorem diam_add_one_le_two_mul_totalDom {T : SimpleGraph α} (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    T.diam + 1 ≤ 2 * totalDominationNumber T := by
  have hne : Nonempty α := hT.connected.nonempty
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Pick diametral path q : u₀ → v₀ of length D = T.diam
  obtain ⟨u₀, v₀, hdist_eq⟩ := T.exists_dist_eq_diam
  obtain ⟨q, hq, hqlen⟩ := (hT.connected u₀ v₀).exists_path_of_dist
  have hD : q.length = T.diam := hqlen.trans hdist_eq
  let Q : Finset α := q.support.toFinset
  have hQcard : Q.card = T.diam + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, hD]
  -- Existence of a minimum total dominating set (since Finset.univ is total dominating)
  have huniv_td : IsTotalDominating T (Finset.univ : Finset α) := by
    intro v
    obtain ⟨w, hwv⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact (hwv rfl).elim
    | @cons _ z _ hvz _ => exact ⟨z, Finset.mem_univ z, hvz⟩
  have hset_ne : {n | ∃ S : Finset α, IsTotalNDominatingSet T n S}.Nonempty :=
    ⟨Fintype.card α, Finset.univ, huniv_td, Finset.card_univ⟩
  obtain ⟨S, hS_td, hS_card⟩ := Nat.sInf_mem hset_ne
  change S.card = totalDominationNumber T at hS_card
  -- Every vertex s has at most 2 neighbors in Q!
  have hdegQ_le2 : ∀ s : α, (Q.filter (T.Adj s)).card ≤ 2 := by
    intro s
    have hinj : Set.InjOn (fun z => T.dist u₀ z) ((Q.filter (T.Adj s) : Finset α) : Set α) := by
      intro z₁ hz₁ z₂ hz₂ hdeq
      dsimp only at hdeq
      have h1 : z₁ ∈ q.support := List.mem_toFinset.mp (Finset.mem_filter.mp hz₁).1
      have h2 : z₂ ∈ q.support := List.mem_toFinset.mp (Finset.mem_filter.mp hz₂).1
      rcases tree_dist_on_path hT hq h1 h2 with ⟨_, hadd⟩ | ⟨_, hadd⟩
      · have h0 : T.dist z₁ z₂ = 0 := by omega
        exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (fun hnr => hnr (hT.connected z₁ z₂))
      · have h0 : T.dist z₂ z₁ = 0 := by omega
        exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (fun hnr => hnr (hT.connected z₂ z₁))).symm
    have himg_sub : (Q.filter (T.Adj s)).image (fun z => T.dist u₀ z) ⊆
        ({T.dist u₀ s - 1, T.dist u₀ s + 1} : Finset ℕ) := by
      intro d hd
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
      have hadj : T.Adj s z := (Finset.mem_filter.mp hz).2
      rcases hT.dist_eq_dist_add_one_of_adj u₀ hadj with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2))
    calc (Q.filter (T.Adj s)).card
        = ((Q.filter (T.Adj s)).image (fun z => T.dist u₀ z)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({T.dist u₀ s - 1, T.dist u₀ s + 1} : Finset ℕ).card := Finset.card_le_card himg_sub
      _ ≤ 2 := Finset.card_le_two
  -- Q ⊆ S.biUnion (fun s => Q.filter (T.Adj s))
  have hQ_sub : Q ⊆ S.biUnion (fun s => Q.filter (T.Adj s)) := by
    intro z hzQ
    obtain ⟨s, hsS, hzs⟩ := hS_td z
    exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr ⟨hzQ, hzs.symm⟩⟩
  have hbound : Q.card ≤ 2 * S.card := by
    calc Q.card ≤ (S.biUnion fun s => Q.filter (T.Adj s)).card := Finset.card_le_card hQ_sub
      _ ≤ ∑ s ∈ S, (Q.filter (T.Adj s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, 2 := Finset.sum_le_sum fun s _ => hdegQ_le2 s
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hQcard, hS_card] at hbound
  exact hbound

/-! ## Part 4: Jordan Tree Center Structure -/

/-- Exact eccentricity of every vertex on a diametral path `q`, and lower bound outside `q`. -/
private theorem tree_eccent_formula {T : SimpleGraph α} (hT : T.IsTree)
    {u₀ v₀ : α} {q : T.Walk u₀ v₀} (hq : q.IsPath) (hD : q.length = T.diam) :
    (∀ w ∈ q.support.toFinset,
      T.eccent w = ((max (T.dist u₀ w) (T.diam - T.dist u₀ w) : ℕ) : ℕ∞)) ∧
    (∀ x ∉ q.support.toFinset,
      (((T.diam + 1) / 2 + 1 : ℕ) : ℕ∞) ≤ T.eccent x) := by
  have hne : Nonempty α := hT.connected.nonempty
  have hediam_ne_top : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have hu₀Q : u₀ ∈ q.support.toFinset := List.mem_toFinset.mpr (Walk.start_mem_support q)
  have hv₀Q : v₀ ∈ q.support.toFinset := List.mem_toFinset.mpr (Walk.end_mem_support q)
  have hduv : T.dist u₀ v₀ = T.diam := (tree_dist_eq_path_length hT hq).symm.trans hD
  constructor
  · intro w hwQ
    have hw : w ∈ q.support := List.mem_toFinset.mp hwQ
    have hadd_w := tree_dist_add_of_mem_path hT hq hw
    rw [hduv] at hadd_w
    rw [eccent_eq_coe_sup_dist hT w]
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro y _
      obtain ⟨py, hpyQ, hproj⟩ := tree_dist_via_path_proj hT hq y
      have hpy : py ∈ q.support := List.mem_toFinset.mp hpyQ
      have hadd_py := tree_dist_add_of_mem_path hT hq hpy
      rw [hduv] at hadd_py
      have hdyu : T.dist y u₀ = T.dist y py + T.dist py u₀ := hproj u₀ hu₀Q
      have hdyv : T.dist y v₀ = T.dist y py + T.dist py v₀ := hproj v₀ hv₀Q
      have hdyw : T.dist y w = T.dist y py + T.dist py w := hproj w hwQ
      have hle_u : T.dist y u₀ ≤ T.diam := T.dist_le_diam hediam_ne_top
      have hle_v : T.dist y v₀ ≤ T.diam := T.dist_le_diam hediam_ne_top
      rw [SimpleGraph.dist_comm (u := py) (v := u₀)] at hdyu
      rw [SimpleGraph.dist_comm (u := w) (v := y), hdyw, SimpleGraph.dist_comm (u := py) (v := w)]
      rcases tree_dist_on_path hT hq hw hpy with ⟨_, hwp⟩ | ⟨_, hpw⟩
      · have h1 : T.dist y py ≤ T.dist py v₀ := by omega
        have h2 : T.dist u₀ w + T.dist w py + T.dist py v₀ = T.diam := by omega
        omega
      · have h1 : T.dist y py ≤ T.dist u₀ py := by omega
        rw [SimpleGraph.dist_comm (u := w) (v := py)]
        omega
    · have h1 : T.dist u₀ w ≤ Finset.univ.sup (fun y => T.dist w y) := by
        rw [SimpleGraph.dist_comm]
        exact Finset.le_sup (f := fun y => T.dist w y) (Finset.mem_univ u₀)
      have h2 : T.diam - T.dist u₀ w ≤ Finset.univ.sup (fun y => T.dist w y) := by
        have hdv : T.dist w v₀ = T.diam - T.dist u₀ w := by omega
        rw [← hdv]
        exact Finset.le_sup (f := fun y => T.dist w y) (Finset.mem_univ v₀)
      exact max_le h1 h2
  · intro x hxQ
    obtain ⟨px, hpxQ, hproj⟩ := tree_dist_via_path_proj hT hq x
    have hpx : px ∈ q.support := List.mem_toFinset.mp hpxQ
    have hadd_px := tree_dist_add_of_mem_path hT hq hpx
    rw [hduv] at hadd_px
    have hdxp_pos : 1 ≤ T.dist x px := by
      by_contra hlt
      have h0 : T.dist x px = 0 := by omega
      have hxeq : x = px := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (hT.connected x px))
      exact hxQ (hxeq ▸ hpxQ)
    have hdxu : T.dist x u₀ = T.dist x px + T.dist px u₀ := hproj u₀ hu₀Q
    have hdxv : T.dist x v₀ = T.dist x px + T.dist px v₀ := hproj v₀ hv₀Q
    rw [SimpleGraph.dist_comm (u := px) (v := u₀)] at hdxu
    rw [eccent_eq_coe_sup_dist hT x]
    have h1 : T.dist x u₀ ≤ Finset.univ.sup (fun y => T.dist x y) :=
      Finset.le_sup (f := fun y => T.dist x y) (Finset.mem_univ u₀)
    have h2 : T.dist x v₀ ≤ Finset.univ.sup (fun y => T.dist x y) :=
      Finset.le_sup (f := fun y => T.dist x y) (Finset.mem_univ v₀)
    exact_mod_cast (show (T.diam + 1) / 2 + 1 ≤ Finset.univ.sup (fun y => T.dist x y) by omega)

/-- Jordan Center characterization for even and odd diameters. -/
private theorem tree_center_structure {T : SimpleGraph α} (hT : T.IsTree)
    {u₀ v₀ : α} {q : T.Walk u₀ v₀} (hq : q.IsPath) (hD : q.length = T.diam) :
    (T.diam % 2 = 0 →
      let c := q.getVert (T.diam / 2)
      T.center = {c} ∧ ∀ v, T.dist c v ≤ T.diam / 2) ∧
    (T.diam % 2 = 1 →
      let c₁ := q.getVert (T.diam / 2)
      let c₂ := q.getVert (T.diam / 2 + 1)
      T.center = {c₁, c₂} ∧ T.Adj c₁ c₂ ∧
      ∀ v, T.dist c₁ v ≤ (T.diam + 1) / 2 ∧ T.dist c₂ v ≤ (T.diam + 1) / 2) := by
  obtain ⟨hecc_in, hecc_out⟩ := tree_eccent_formula hT hq hD
  have hne : Nonempty α := hT.connected.nonempty
  set D := T.diam
  set r := (D + 1) / 2
  -- Show T.radius = (r : ℕ∞)
  have hc_mem : q.getVert (D / 2) ∈ q.support.toFinset :=
    List.mem_toFinset.mpr (Walk.getVert_mem_support q (D / 2))
  have hc_dist : T.dist u₀ (q.getVert (D / 2)) = D / 2 :=
    tree_dist_getVert hT hq (by omega)
  have hc_ecc : T.eccent (q.getVert (D / 2)) = (r : ℕ∞) := by
    rw [hecc_in _ hc_mem, hc_dist]
    congr 1; omega
  have hrad_eq : T.radius = (r : ℕ∞) := by
    apply le_antisymm
    · exact hc_ecc ▸ SimpleGraph.radius_le_eccent
    · apply le_iInf
      intro x
      by_cases hxQ : x ∈ q.support.toFinset
      · rw [hecc_in x hxQ]
        exact_mod_cast (show r ≤ max (T.dist u₀ x) (D - T.dist u₀ x) by omega)
      · exact le_trans (by exact_mod_cast (show r ≤ r + 1 by omega)) (hecc_out x hxQ)
  -- Helper: vertices on Q with the same dist from u₀ are equal
  have huniq_Q : ∀ w₁ w₂, w₁ ∈ q.support.toFinset → w₂ ∈ q.support.toFinset →
      T.dist u₀ w₁ = T.dist u₀ w₂ → w₁ = w₂ := by
    intro w₁ w₂ hw1 hw2 hdeq
    rcases tree_dist_on_path hT hq (List.mem_toFinset.mp hw1) (List.mem_toFinset.mp hw2) with
      ⟨_, hadd⟩ | ⟨_, hadd⟩
    · have h0 : T.dist w₁ w₂ = 0 := by omega
      exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (hT.connected w₁ w₂))
    · have h0 : T.dist w₂ w₁ = 0 := by omega
      exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (hT.connected w₂ w₁))).symm
  constructor
  · intro heven
    dsimp only
    set c := q.getVert (D / 2)
    have hcenter : T.center = {c} := by
      ext x
      rw [SimpleGraph.mem_center_iff, Set.mem_singleton_iff, hrad_eq]
      constructor
      · intro hecc
        by_cases hxQ : x ∈ q.support.toFinset
        · rw [hecc_in x hxQ] at hecc
          have hnat : max (T.dist u₀ x) (D - T.dist u₀ x) = r := by exact_mod_cast hecc
          have hdx : T.dist u₀ x = D / 2 := by omega
          exact huniq_Q x c hxQ hc_mem (hdx.trans hc_dist.symm)
        · exfalso
          have hge := hecc_out x hxQ
          rw [hecc] at hge
          have : r + 1 ≤ r := by exact_mod_cast hge
          omega
      · rintro rfl; exact hc_ecc
    refine ⟨hcenter, fun v => ?_⟩
    have h1 : T.edist c v ≤ (r : ℕ∞) := hc_ecc ▸ SimpleGraph.edist_le_eccent
    rw [← (hT.connected c v).coe_dist_eq_edist] at h1
    have h2 : T.dist c v ≤ r := by exact_mod_cast h1
    omega
  · intro hodd
    dsimp only
    set c₁ := q.getVert (D / 2)
    set c₂ := q.getVert (D / 2 + 1)
    have hc₂_mem : c₂ ∈ q.support.toFinset :=
      List.mem_toFinset.mpr (Walk.getVert_mem_support q (D / 2 + 1))
    have hc₂_dist : T.dist u₀ c₂ = D / 2 + 1 :=
      tree_dist_getVert hT hq (by omega)
    have hc₂_ecc : T.eccent c₂ = (r : ℕ∞) := by
      rw [hecc_in c₂ hc₂_mem, hc₂_dist]
      congr 1; omega
    have hadj12 : T.Adj c₁ c₂ := walk_adj_getVert_succ q (by omega)
    have hcenter : T.center = {c₁, c₂} := by
      ext x
      rw [SimpleGraph.mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hrad_eq]
      constructor
      · intro hecc
        by_cases hxQ : x ∈ q.support.toFinset
        · rw [hecc_in x hxQ] at hecc
          have hnat : max (T.dist u₀ x) (D - T.dist u₀ x) = r := by exact_mod_cast hecc
          have hdx : T.dist u₀ x = D / 2 ∨ T.dist u₀ x = D / 2 + 1 := by omega
          rcases hdx with h1 | h2
          · exact Or.inl (huniq_Q x c₁ hxQ hc_mem (h1.trans hc_dist.symm))
          · exact Or.inr (huniq_Q x c₂ hxQ hc₂_mem (h2.trans hc₂_dist.symm))
        · exfalso
          have hge := hecc_out x hxQ
          rw [hecc] at hge
          have : r + 1 ≤ r := by exact_mod_cast hge
          omega
      · rintro (rfl | rfl)
        · exact hc_ecc
        · exact hc₂_ecc
    refine ⟨hcenter, hadj12, fun v => ⟨?_, ?_⟩⟩
    · have h1 : T.edist c₁ v ≤ (r : ℕ∞) := hc_ecc ▸ SimpleGraph.edist_le_eccent
      rw [← (hT.connected c₁ v).coe_dist_eq_edist] at h1
      exact_mod_cast h1
    · have h2 : T.edist c₂ v ≤ (r : ℕ∞) := hc₂_ecc ▸ SimpleGraph.edist_le_eccent
      rw [← (hT.connected c₂ v).coe_dist_eq_edist] at h2
      exact_mod_cast h2

/-! ## Part 5: Downward Leaf Distance & Half-Tree Chebyshev Inequality -/

/-- Helper: `distToSet T v L ≤ T.dist v ℓ` whenever `ℓ ∈ L`. -/
private theorem distToSet_le_of_mem {T : SimpleGraph α} (v ℓ : α) {L : Set α} (hℓ : ℓ ∈ L) :
    distToSet T v L ≤ T.dist v ℓ := by
  unfold distToSet
  have hne : L.toFinset.Nonempty := ⟨ℓ, Set.mem_toFinset.mpr hℓ⟩
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨ℓ, Set.mem_toFinset.mpr hℓ, rfl⟩)

/-- Helper: if `L` is nonempty and `w ∉ L` in a connected tree, then `0 < distToSet T w L`. -/
private theorem distToSet_pos_of_not_mem {T : SimpleGraph α} (hT : T.IsTree)
    {L : Set α} (hLne : L.Nonempty) {w : α} (hw : w ∉ L) :
    0 < distToSet T w L := by
  unfold distToSet
  have hfin : L.toFinset.Nonempty := by
    obtain ⟨ℓ, hℓ⟩ := hLne
    exact ⟨ℓ, Set.mem_toFinset.mpr hℓ⟩
  rw [dif_pos hfin]
  have hmem := Finset.min'_mem (L.toFinset.image fun s => T.dist w s)
    (Finset.Nonempty.image hfin _)
  obtain ⟨s, hsL, hds⟩ := Finset.mem_image.mp hmem
  rw [← hds]
  have hws : w ≠ s := fun heq => hw (heq ▸ Set.mem_toFinset.mp hsL)
  by_contra h0
  have hd0 : T.dist w s = 0 := by omega
  exact hws ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
    (fun hnr => hnr (hT.connected w s)))

/-- Helper: if `ℓ ∈ L` then `distToSet T ℓ L = 0`. -/
private theorem distToSet_eq_zero_of_mem {T : SimpleGraph α} {ℓ : α} {L : Set α} (hℓ : ℓ ∈ L) :
    distToSet T ℓ L = 0 := by
  have hle := distToSet_le_of_mem (T := T) ℓ ℓ hℓ
  rw [SimpleGraph.dist_self] at hle
  omega

/-- **Even-case leaf bound:** In a tree `T` on `n > 2` vertices, if `T.dist c x ≤ r` for all `x`,
then every vertex `v` has `distToSet T v L ≤ r`. -/
private theorem even_distToSet_le_radius {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) (c : α) (r : ℕ) (hbound : ∀ x, T.dist c x ≤ r) (v : α) :
    distToSet T v {u | T.degree u = 1} ≤ r := by
  let sub : Finset α := Finset.univ.filter fun w => T.dist c w = T.dist c v + T.dist v w
  have hv_mem : v ∈ sub := by
    simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self, add_zero]
  -- Pick ℓ ∈ sub maximizing T.dist c ℓ
  obtain ⟨ℓ, hℓ_sub, hℓ_max⟩ := Finset.exists_max_image sub (fun w => T.dist c w) ⟨v, hv_mem⟩
  have hℓ_eq : T.dist c ℓ = T.dist c v + T.dist v ℓ := (Finset.mem_filter.mp hℓ_sub).2
  -- Show ℓ has degree 1 (unless ℓ = c, which we handle by picking any x ≠ c first!)
  have hℓ_ne_c : ℓ ≠ c → T.degree ℓ = 1 := by
    intro hne_c
    have hpos : 0 < T.dist c ℓ := by
      by_contra h0
      have hd0 : T.dist c ℓ = 0 := by omega
      exact hne_c ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (fun hnr => hnr (hT.connected c ℓ))).symm
    -- Pick a parent p of ℓ on shortest path from c to ℓ
    obtain ⟨q, hq, hqlen⟩ := (hT.connected c ℓ).exists_path_of_dist
    cases hrev : q.reverse with
    | nil => exact (hne_c rfl).elim
    | @cons _ p _ hℓp q' =>
      have hp_dist : T.dist c p + 1 = T.dist c ℓ := by
        have h1 := congrArg Walk.length hrev
        rw [Walk.length_reverse, Walk.length_cons, hqlen] at h1
        have h2 : T.dist c p ≤ q'.length := by
          simpa [Walk.length_reverse] using T.dist_le q'.reverse
        rcases hT.dist_eq_dist_add_one_of_adj c hℓp with ha | hb <;> omega
      -- Every neighbor w of ℓ must satisfy T.dist c w + 1 = T.dist c ℓ, hence w = p!
      have hnbr_eq : T.neighborFinset ℓ = {p} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hℓw
          rcases hT.dist_eq_dist_add_one_of_adj c hℓw with hup | hdn
          · exact tree_unique_parent hT c ℓ w p hℓw hℓp (by omega) hp_dist
          · -- Contradiction: w ∈ sub with strictly larger T.dist c w!
            exfalso
            have htri1 : T.dist c w ≤ T.dist c v + T.dist v w := tree_dist_triangle hT c v w
            have htri2 : T.dist v w ≤ T.dist v ℓ + 1 := by
              have := tree_dist_triangle hT v ℓ w
              have h1 : T.dist ℓ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hℓw
              omega
            have hw_sub : w ∈ sub :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
            have hle := hℓ_max w hw_sub
            omega
        · rintro rfl; exact hℓp
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_eq, Finset.card_singleton]
  by_cases hℓc : ℓ = c
  · -- If ℓ = c, then v = c and sub = {c}, impossible since n > 2!
    subst hℓc
    have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwc⟩ := exists_ne ℓ
    have hv_eq : v = ℓ := by
      have : T.dist ℓ v = 0 := by rw [SimpleGraph.dist_self] at hℓ_eq; omega
      exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp this).resolve_right
        (fun hnr => hnr (hT.connected ℓ v))).symm
    subst hv_eq
    have hw_sub : w ∈ sub := by
      simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self, zero_add]
    have hle := hℓ_max w hw_sub
    rw [SimpleGraph.dist_self] at hle
    have h0 : T.dist v w = 0 := by omega
    exact (hwc ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (fun hnr => hnr (hT.connected v w))).symm).elim
  · have hdeg : T.degree ℓ = 1 := hℓ_ne_c hℓc
    have hle1 : distToSet T v {u | T.degree u = 1} ≤ T.dist v ℓ :=
      distToSet_le_of_mem v ℓ hdeg
    have hle2 : T.dist c ℓ ≤ r := hbound ℓ
    omega

/-- Crossing-edge uniqueness across an edge `c₁ - c₂` of a tree: the ONLY edge between
`V₁ = {v | dist c₁ v < dist c₂ v}` and `V₂ = {v | dist c₂ v < dist c₁ v}` is `(c₁, c₂)`. -/
private theorem tree_bridge_unique_crossing {T : SimpleGraph α} (hT : T.IsTree)
    {c₁ c₂ : α} (hadj : T.Adj c₁ c₂)
    {w w' : α} (hww' : T.Adj w w')
    (hw1 : T.dist c₁ w < T.dist c₂ w) (hw2 : T.dist c₂ w' < T.dist c₁ w') :
    w = c₁ ∧ w' = c₂ := by
  obtain ⟨p₁, hp₁, hp₁len⟩ := (hT.connected c₁ w).exists_path_of_dist
  obtain ⟨p₂, hp₂, hp₂len⟩ := (hT.connected w' c₂).exists_path_of_dist
  -- Every x ∈ p₁.support satisfies T.dist c₁ x < T.dist c₂ x (otherwise dist c₂ w < dist c₁ w!)
  have hp1_V1 : ∀ x ∈ p₁.support, T.dist c₁ x < T.dist c₂ x := by
    intro x hx
    have hadd := tree_dist_add_of_mem_path hT hp₁ hx
    -- Triangle inequality: T.dist c₂ w ≤ T.dist c₂ x + T.dist x w
    have htri := tree_dist_triangle hT c₂ x w
    have hne := hT.dist_ne_of_adj x hadj
    rw [SimpleGraph.dist_comm (u := x) (v := c₁), SimpleGraph.dist_comm (u := x) (v := c₂)] at hne
    omega
  -- Every y ∈ p₂.support satisfies T.dist c₂ y < T.dist c₁ y
  have hp2_V2 : ∀ y ∈ p₂.support, T.dist c₂ y < T.dist c₁ y := by
    intro y hy
    have hadd := tree_dist_add_of_mem_path hT hp₂ hy
    have htri := tree_dist_triangle hT c₁ y w'
    have hne := hT.dist_ne_of_adj y hadj
    rw [SimpleGraph.dist_comm (u := y) (v := c₁), SimpleGraph.dist_comm (u := y) (v := c₂)] at hne
    rw [SimpleGraph.dist_comm (u := w') (v := y), SimpleGraph.dist_comm (u := y) (v := c₂),
      SimpleGraph.dist_comm (u := w') (v := c₂)] at hadd
    omega
  -- Hence p₁.support and p₂.support are disjoint!
  have hdisj : ∀ x, x ∈ p₁.support → x ∈ p₂.support → False := by
    intro x hx1 hx2
    have := hp1_V1 x hx1
    have := hp2_V2 x hx2
    omega
  have hq_path : (p₁.append (Walk.cons hww' p₂)).IsPath := by
    have hcons_path : (Walk.cons hww' p₂).IsPath :=
      Walk.IsPath.cons hp₂ (fun hw_in => hdisj w (Walk.end_mem_support p₁) hw_in)
    refine tree_path_append_isPath_of_inter hp₁ hcons_path ?_
    intro x hx1 hx2
    rw [Walk.support_cons, List.mem_cons] at hx2
    rcases hx2 with rfl | hx2'
    · rfl
    · exact (hdisj x hx1 hx2').elim
  have hbase_path : (Walk.cons hadj Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [T.ne_of_adj hadj])
  have := hT.isAcyclic.subsingleton_path c₁ c₂
  have heq : p₁.append (Walk.cons hww' p₂) = Walk.cons hadj Walk.nil :=
    congrArg Subtype.val (Subsingleton.elim (⟨_, hq_path⟩ : T.Path c₁ c₂) ⟨_, hbase_path⟩)
  have hlen := congrArg Walk.length heq
  rw [Walk.length_append, Walk.length_cons, Walk.length_cons, Walk.length_nil, hp₁len, hp₂len] at hlen
  have h1 : T.dist c₁ w = 0 := by omega
  have h2 : T.dist w' c₂ = 0 := by omega
  exact ⟨((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h1).resolve_right
      (fun hnr => hnr (hT.connected c₁ w))).symm,
    (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h2).resolve_right
      (fun hnr => hnr (hT.connected w' c₂))⟩

/-- **Half-tree downward-height Chebyshev bound:**
Given adjacent vertices `c₁, c₂` in a tree `T` with `∀ x, T.dist c₁ x ≤ r ∧ T.dist c₂ x ≤ r` and `2 ≤ r`,
letting `L = {v | T.degree v = 1}`, `V₁ = {v | T.dist c₁ v < T.dist c₂ v}`, and
`P₁ = V₁.filter fun v => 0 < distToSet T v L`, we have:
`2 * ∑ v ∈ P₁, distToSet T v L ≤ r * P₁.card`. -/
private theorem half_tree_chebyshev {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsTree)
    (c₁ c₂ : α) (hadj : T.Adj c₁ c₂) (r : ℕ) (hr : 2 ≤ r)
    (hb2 : ∀ x, T.dist c₂ x ≤ r) :
    let L : Set α := {v | T.degree v = 1}
    let V₁ : Finset α := Finset.univ.filter fun v => T.dist c₁ v < T.dist c₂ v
    let P₁ : Finset α := V₁.filter fun v => 0 < distToSet T v L
    2 * ∑ v ∈ P₁, distToSet T v L ≤ r * P₁.card := by
  intro L V₁ P₁
  -- Every v ∈ V₁ has T.dist c₁ v + 1 = T.dist c₂ v ≤ r, hence T.dist c₁ v ≤ r - 1!
  have hV1_dist : ∀ v ∈ V₁, T.dist c₁ v + 1 = T.dist c₂ v ∧ T.dist c₁ v ≤ r - 1 := by
    intro v hv
    have hlt : T.dist c₁ v < T.dist c₂ v := (Finset.mem_filter.mp hv).2
    have hpm := hT.dist_eq_dist_add_one_of_adj v hadj
    rw [SimpleGraph.dist_comm (u := v) (v := c₁), SimpleGraph.dist_comm (u := v) (v := c₂)] at hpm
    have hle := hb2 v
    omega
  -- Downward subtree of v inside V₁:
  let sub₁ (v : α) : Finset α := V₁.filter fun w => T.dist c₁ w = T.dist c₁ v + T.dist v w
  -- Downward leaves of v inside V₁:
  let leafSub₁ (v : α) : Finset α := (sub₁ v).filter fun ℓ => T.degree ℓ = 1
  -- Claim 1: For every v ∈ V₁, leafSub₁ v is nonempty!
  have hleaf_ne : ∀ v ∈ V₁, (leafSub₁ v).Nonempty := by
    intro v hv
    have hv_sub : v ∈ sub₁ v :=
      Finset.mem_filter.mpr ⟨hv, by simp [SimpleGraph.dist_self]⟩
    obtain ⟨ℓ, hℓ_sub, hℓ_max⟩ := Finset.exists_max_image (sub₁ v) (fun w => T.dist c₁ w) ⟨v, hv_sub⟩
    have hℓ_V1 : ℓ ∈ V₁ := (Finset.mem_filter.mp hℓ_sub).1
    have hℓ_eq : T.dist c₁ ℓ = T.dist c₁ v + T.dist v ℓ := (Finset.mem_filter.mp hℓ_sub).2
    -- Prove T.degree ℓ = 1!
    have hℓ_deg : T.degree ℓ = 1 := by
      by_cases hℓc : ℓ = c₁
      · -- Only possible neighbor of c₁ is c₂ (any other neighbor w ∈ V₁ would lie in sub₁ v with dist 1!)
        subst hℓc
        have hnbr : T.neighborFinset ℓ = {c₂} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hℓw
            by_contra hne
            -- Can w ∈ V₂? If T.dist c₂ w < T.dist ℓ w = 1, then T.dist c₂ w = 0, so w = c₂!
            have hdw1 : T.dist ℓ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hℓw
            have hwV1 : w ∈ V₁ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
              have hne_d := hT.dist_ne_of_adj w hadj
              rw [SimpleGraph.dist_comm (u := w) (v := ℓ), SimpleGraph.dist_comm (u := w) (v := c₂)] at hne_d
              have hdw2_ne0 : T.dist c₂ w ≠ 0 := by
                intro h0
                exact hne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
                  (fun hnr => hnr (hT.connected c₂ w))).symm
              omega
            have hv_eq : v = ℓ := by
              have : T.dist ℓ v = 0 := by rw [SimpleGraph.dist_self] at hℓ_eq; omega
              exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp this).resolve_right
                (fun hnr => hnr (hT.connected ℓ v))).symm
            have hw_sub : w ∈ sub₁ v := by
              subst hv_eq
              exact Finset.mem_filter.mpr ⟨hwV1, by simp [SimpleGraph.dist_self]⟩
            have hle := hℓ_max w hw_sub
            rw [SimpleGraph.dist_self, hdw1] at hle
            omega
          · rintro rfl; exact hadj
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]
      · -- ℓ ≠ c₁: every neighbor w of ℓ lies in V₁ (by bridge uniqueness), so must be unique parent!
        obtain ⟨q, hq, hqlen⟩ := (hT.connected c₁ ℓ).exists_path_of_dist
        cases hrev : q.reverse with
        | nil => exact (hℓc rfl).elim
        | @cons _ p _ hℓp q' =>
          have hp_dist : T.dist c₁ p + 1 = T.dist c₁ ℓ := by
            have h1 := congrArg Walk.length hrev
            rw [Walk.length_reverse, Walk.length_cons, hqlen] at h1
            have h2 : T.dist c₁ p ≤ q'.length := by
              simpa [Walk.length_reverse] using T.dist_le q'.reverse
            rcases hT.dist_eq_dist_add_one_of_adj c₁ hℓp with ha | hb <;> omega
          have hnbr : T.neighborFinset ℓ = {p} := by
            ext w
            rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hℓw
              have hwV1 : w ∈ V₁ := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
                by_contra hnot
                have hne_d := hT.dist_ne_of_adj w hadj
                rw [SimpleGraph.dist_comm (u := w) (v := c₁), SimpleGraph.dist_comm (u := w) (v := c₂)] at hne_d
                have hw2 : T.dist c₂ w < T.dist c₁ w := by omega
                have hcross := tree_bridge_unique_crossing hT hadj hℓw
                  (Finset.mem_filter.mp hℓ_V1).2 hw2
                exact hℓc hcross.1
              rcases hT.dist_eq_dist_add_one_of_adj c₁ hℓw with hup | hdn
              · exact tree_unique_parent hT c₁ ℓ w p hℓw hℓp (by omega) hp_dist
              · exfalso
                have htri1 : T.dist c₁ w ≤ T.dist c₁ v + T.dist v w := tree_dist_triangle hT c₁ v w
                have htri2 : T.dist v w ≤ T.dist v ℓ + 1 := by
                  have := tree_dist_triangle hT v ℓ w
                  have h1 : T.dist ℓ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hℓw
                  omega
                have hw_sub : w ∈ sub₁ v := Finset.mem_filter.mpr ⟨hwV1, by omega⟩
                have hle := hℓ_max w hw_sub
                omega
            · rintro rfl; exact hℓp
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ_sub, hℓ_deg⟩⟩
  -- Define downward height h(v) = min { T.dist v ℓ | ℓ ∈ leafSub₁ v }
  let h (v : α) : ℕ :=
    if hv : (leafSub₁ v).Nonempty then
      ((leafSub₁ v).image fun ℓ => T.dist v ℓ).min' (Finset.Nonempty.image hv _)
    else 0
  -- Key properties of h(v) for v ∈ V₁:
  have hh_exists : ∀ v ∈ V₁, ∃ ℓ ∈ leafSub₁ v, T.dist v ℓ = h v := by
    intro v hv
    have hne := hleaf_ne v hv
    have hmin_mem : h v ∈ (leafSub₁ v).image (fun ℓ => T.dist v ℓ) := by
      dsimp only [h]; rw [dif_pos hne]; exact Finset.min'_mem _ _
    obtain ⟨ℓ, hℓ, hdeq⟩ := Finset.mem_image.mp hmin_mem
    exact ⟨ℓ, hℓ, hdeq⟩
  have hh_le : ∀ v ∈ V₁, ∀ ℓ ∈ leafSub₁ v, h v ≤ T.dist v ℓ := by
    intro v hv ℓ hℓ
    have hne := hleaf_ne v hv
    dsimp only [h]; rw [dif_pos hne]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩)
  -- For v ∈ P₁: distToSet T v L ≤ h v and 1 ≤ h v ≤ r - 1!
  have hh_bounds : ∀ v ∈ P₁, distToSet T v L ≤ h v ∧ 1 ≤ h v ∧ h v ≤ r - 1 := by
    intro v hvP
    have hvV1 : v ∈ V₁ := (Finset.mem_filter.mp hvP).1
    have hvpos : 0 < distToSet T v L := (Finset.mem_filter.mp hvP).2
    obtain ⟨ℓ, hℓ, hdeq⟩ := hh_exists v hvV1
    have hℓ_sub : ℓ ∈ sub₁ v := (Finset.mem_filter.mp hℓ).1
    have hℓ_deg : T.degree ℓ = 1 := (Finset.mem_filter.mp hℓ).2
    have hℓ_V1 : ℓ ∈ V₁ := (Finset.mem_filter.mp hℓ_sub).1
    have hℓ_add : T.dist c₁ ℓ = T.dist c₁ v + T.dist v ℓ := (Finset.mem_filter.mp hℓ_sub).2
    have hdist_le : distToSet T v L ≤ h v := hdeq ▸ distToSet_le_of_mem v ℓ hℓ_deg
    have hℓ_r : T.dist c₁ ℓ ≤ r - 1 := (hV1_dist ℓ hℓ_V1).2
    exact ⟨hdist_le, by omega, by omega⟩
  -- Key downward step: every v ∈ P₁ with h v ≥ 2 has a child w ∈ P₁ with T.Adj v w,
  -- T.dist c₁ v + 1 = T.dist c₁ w, and h w + 1 = h v!
  have hex_child : ∀ v ∈ P₁, 2 ≤ h v →
      ∃ w ∈ P₁, T.Adj v w ∧ T.dist c₁ v + 1 = T.dist c₁ w ∧ h w + 1 = h v := by
    intro v hvP hh2
    have hvV1 : v ∈ V₁ := (Finset.mem_filter.mp hvP).1
    obtain ⟨ℓ, hℓ, hdeq⟩ := hh_exists v hvV1
    have hℓ_sub : ℓ ∈ sub₁ v := (Finset.mem_filter.mp hℓ).1
    have hℓ_deg : T.degree ℓ = 1 := (Finset.mem_filter.mp hℓ).2
    have hℓ_V1 : ℓ ∈ V₁ := (Finset.mem_filter.mp hℓ_sub).1
    have hℓ_add : T.dist c₁ ℓ = T.dist c₁ v + T.dist v ℓ := (Finset.mem_filter.mp hℓ_sub).2
    obtain ⟨p, hp, hplen⟩ := (hT.connected v ℓ).exists_path_of_dist
    cases p with
    | nil => simp at hplen; omega
    | @cons _ w _ hvw p' =>
      simp only [Walk.length_cons] at hplen
      have hp' : p'.IsPath := hp.of_cons
      have hdwℓ : T.dist w ℓ = h v - 1 := by
        have := tree_dist_eq_path_length hT hp'
        omega
      -- Show T.dist c₁ v + 1 = T.dist c₁ w!
      have hdw_c1 : T.dist c₁ v + 1 = T.dist c₁ w := by
        have htri1 := tree_dist_triangle hT c₁ w ℓ
        rcases hT.dist_eq_dist_add_one_of_adj c₁ hvw with hdn | hup
        · omega
        · exact hup.symm
      -- Show w ∈ V₁!
      have hwV1 : w ∈ V₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        by_contra hnot
        have hne_d := hT.dist_ne_of_adj w hadj
        rw [SimpleGraph.dist_comm (u := w) (v := c₁), SimpleGraph.dist_comm (u := w) (v := c₂)] at hne_d
        have hw2 : T.dist c₂ w < T.dist c₁ w := by omega
        have hcross := tree_bridge_unique_crossing hT hadj hvw (Finset.mem_filter.mp hvV1).2 hw2
        have hℓ_lt : T.dist c₁ ℓ < T.dist c₂ ℓ := (Finset.mem_filter.mp hℓ_V1).2
        have h1 : T.dist c₁ ℓ = h v := hcross.1 ▸ hdeq
        have h2 : T.dist c₂ ℓ = h v - 1 := hcross.2 ▸ hdwℓ
        omega
      -- Show ℓ ∈ leafSub₁ w (so h w ≤ h v - 1)
      have hℓ_in_w : ℓ ∈ leafSub₁ w := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓ_V1, ?_⟩, hℓ_deg⟩
        omega
      have hhw_le : h w ≤ h v - 1 := by
        have := hh_le w hwV1 ℓ hℓ_in_w
        omega
      -- Show h v ≤ h w + 1 (every ℓ' ∈ leafSub₁ w also lies in leafSub₁ v!)
      have hhv_le : h v ≤ h w + 1 := by
        obtain ⟨ℓ', hℓ', hdeq'⟩ := hh_exists w hwV1
        have hℓ'_sub : ℓ' ∈ sub₁ w := (Finset.mem_filter.mp hℓ').1
        have hℓ'_deg : T.degree ℓ' = 1 := (Finset.mem_filter.mp hℓ').2
        have hℓ'_V1 : ℓ' ∈ V₁ := (Finset.mem_filter.mp hℓ'_sub).1
        have hℓ'_add : T.dist c₁ ℓ' = T.dist c₁ w + T.dist w ℓ' := (Finset.mem_filter.mp hℓ'_sub).2
        have htri1 := tree_dist_triangle hT c₁ v ℓ'
        have htri2 := tree_dist_triangle hT v w ℓ'
        have hdvw : T.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvw
        have hℓ'_in_v : ℓ' ∈ leafSub₁ v :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓ'_V1, by omega⟩, hℓ'_deg⟩
        have hle := hh_le v hvV1 ℓ' hℓ'_in_v
        omega
      have hhw_eq : h w + 1 = h v := by omega
      -- Show w ∈ P₁ (since h w = h v - 1 ≥ 1, w cannot be a leaf!)
      have hw_not_L : w ∉ L := by
        intro hwL
        have hw_leaf : w ∈ leafSub₁ w :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwV1, by simp [SimpleGraph.dist_self]⟩, hwL⟩
        have h0 := hh_le w hwV1 w hw_leaf
        rw [SimpleGraph.dist_self] at h0
        omega
      have hwP1 : w ∈ P₁ :=
        Finset.mem_filter.mpr ⟨hwV1, distToSet_pos_of_not_mem hT ⟨ℓ, hℓ_deg⟩ hw_not_L⟩
      exact ⟨w, hwP1, hvw, hdw_c1, hhw_eq⟩
  -- Define level counts a(k) = (P₁.filter fun v => h v = k).card and prove antitone on [1, r - 1]!
  let level (k : ℕ) : Finset α := P₁.filter fun v => h v = k
  have hstep_le : ∀ k : ℕ, 1 ≤ k → (level (k + 1)).card ≤ (level k).card := by
    intro k hk
    let child (v : α) : α :=
      if hv : v ∈ P₁ ∧ 2 ≤ h v then Classical.choose (hex_child v hv.1 hv.2) else v
    refine Finset.card_le_card_of_injOn child ?_ ?_
    · intro v hv
      have hvP : v ∈ P₁ := (Finset.mem_filter.mp hv).1
      have hhv : h v = k + 1 := (Finset.mem_filter.mp hv).2
      have hcond : v ∈ P₁ ∧ 2 ≤ h v := ⟨hvP, by omega⟩
      have hspec := Classical.choose_spec (hex_child v hvP (by omega))
      have hceq : child v = Classical.choose (hex_child v hvP (by omega)) := by
        dsimp only [child]; rw [dif_pos hcond]
      rw [hceq]
      exact Finset.mem_filter.mpr ⟨hspec.1, by omega⟩
    · intro v₁ hv₁ v₂ hv₂ hceq
      have hv1P : v₁ ∈ P₁ := (Finset.mem_filter.mp hv₁).1
      have hv2P : v₂ ∈ P₁ := (Finset.mem_filter.mp hv₂).1
      have hh1 : h v₁ = k + 1 := (Finset.mem_filter.mp hv₁).2
      have hh2 : h v₂ = k + 1 := (Finset.mem_filter.mp hv₂).2
      have hcond1 : v₁ ∈ P₁ ∧ 2 ≤ h v₁ := ⟨hv1P, by omega⟩
      have hcond2 : v₂ ∈ P₁ ∧ 2 ≤ h v₂ := ⟨hv2P, by omega⟩
      have hspec1 := Classical.choose_spec (hex_child v₁ hv1P (by omega))
      have hspec2 := Classical.choose_spec (hex_child v₂ hv2P (by omega))
      have h1eq : child v₁ = Classical.choose (hex_child v₁ hv1P (by omega)) := by
        dsimp only [child]; rw [dif_pos hcond1]
      have h2eq : child v₂ = Classical.choose (hex_child v₂ hv2P (by omega)) := by
        dsimp only [child]; rw [dif_pos hcond2]
      set w := child v₁
      have hw1 : T.Adj w v₁ := (h1eq ▸ hspec1.2.1).symm
      have hw2 : T.Adj w v₂ := (hceq ▸ h2eq ▸ hspec2.2.1).symm
      have hd1 : T.dist c₁ v₁ + 1 = T.dist c₁ w := h1eq ▸ hspec1.2.2.1
      have hd2 : T.dist c₁ v₂ + 1 = T.dist c₁ w := hceq ▸ h2eq ▸ hspec2.2.2.1
      exact tree_unique_parent hT c₁ w v₁ v₂ hw1 hw2 hd1 hd2
  have hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ r - 1 → (level b).card ≤ (level a).card := by
    intro a b ha hab _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction m with
    | zero => simp
    | succ t ih =>
      exact (hstep_le (a + t) (by omega)).trans (ih (by omega) (by omega))
  -- Apply chebyshev_antitone on Icc 1 (r - 1)!
  have hcheb := chebyshev_antitone (fun k => (level k).card) (r - 1 - 1) 1 (r - 1) rfl hanti
  have h1r : 1 + (r - 1) = r := by omega
  rw [h1r] at hcheb
  -- Relate ∑ v ∈ P₁, h v and P₁.card to sums over k ∈ Icc 1 (r - 1)!
  have hmaps : ∀ v ∈ P₁, h v ∈ Finset.Icc 1 (r - 1) := by
    intro v hv
    have hb := hh_bounds v hv
    exact Finset.mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩
  have hsum_h : ∑ v ∈ P₁, h v = ∑ k ∈ Finset.Icc 1 (r - 1), k * (level k).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro k _
    have hcongr : ∑ v ∈ level k, h v = ∑ _v ∈ level k, k :=
      Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_P1 : P₁.card = ∑ k ∈ Finset.Icc 1 (r - 1), (level k).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    exact h1
  have hsum_dist_le : ∑ v ∈ P₁, distToSet T v L ≤ ∑ v ∈ P₁, h v :=
    Finset.sum_le_sum fun v hv => (hh_bounds v hv).1
  rw [← hsum_h, ← hcard_P1] at hcheb
  omega

end TreeHelpers

/-! ## Part 6: Tier 1 Main Proof of `WrittenOnTheWallII.GraphConjecture356` -/

/--
**Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture356.conjecture356`:**
For every finite tree `T` on `n > 2` vertices,
`(T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤ totalDominationNumber T`.
-/
theorem conjecture356 {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      totalDominationNumber T := by
  classical
  dsimp only
  set L : Set α := {v | T.degree v = 1}
  set P : Finset α := Finset.univ.filter fun v => 0 < distToSet T v L
  -- Handle P.card = 0 trivially
  by_cases hP0 : P.card = 0
  · rw [hP0, Nat.cast_zero, div_zero]
    exact Nat.cast_nonneg _
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
  have hne : Nonempty α := hT.connected.nonempty
  have hD2 : 2 ≤ T.diam := tree_two_le_diam hT hn
  have htd : T.diam + 1 ≤ 2 * totalDominationNumber T := diam_add_one_le_two_mul_totalDom hT hn
  obtain ⟨u₀, v₀, hdist_eq⟩ := T.exists_dist_eq_diam
  obtain ⟨q, hq, hqlen⟩ := (hT.connected u₀ v₀).exists_path_of_dist
  have hD : q.length = T.diam := hqlen.trans hdist_eq
  obtain ⟨heven_str, hodd_str⟩ := tree_center_structure hT hq hD
  -- Goal reduces to showing (T.center.ncard * ∑ v ∈ P, distToSet T v L) ≤ totalDominationNumber T * P.card!
  rw [div_le_iff₀ hPpos]
  suffices hnat : T.center.ncard * (∑ v ∈ P, distToSet T v L) ≤ totalDominationNumber T * P.card by
    have hR : ((T.center.ncard * ∑ v ∈ P, distToSet T v L : ℕ) : ℝ) ≤
        ((totalDominationNumber T * P.card : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul] using hR
  -- Split on parity of T.diam
  rcases Nat.mod_two_eq_zero_or_one T.diam with heven | hodd
  · -- Even diameter D = 2r: |center| = 1, every distToSet T v L ≤ r = D/2 ≤ totalDominationNumber T
    obtain ⟨hcenter, hbound⟩ := heven_str heven
    have hncard : T.center.ncard = 1 := by rw [hcenter, Set.ncard_singleton]
    rw [hncard, one_mul]
    set r := T.diam / 2
    have hsum_le : ∑ v ∈ P, distToSet T v L ≤ P.card * r := by
      calc ∑ v ∈ P, distToSet T v L
          ≤ ∑ _v ∈ P, r := Finset.sum_le_sum fun v _ =>
            even_distToSet_le_radius hT hn _ r hbound v
        _ = P.card * r := by rw [Finset.sum_const, smul_eq_mul]
    have hr_le : r ≤ totalDominationNumber T := by omega
    calc ∑ v ∈ P, distToSet T v L ≤ P.card * r := hsum_le
      _ = r * P.card := mul_comm _ _
      _ ≤ totalDominationNumber T * P.card := Nat.mul_le_mul_right P.card hr_le
  · -- Odd diameter D = 2r - 1 (r ≥ 2): |center| = 2, split across central edge c₁ - c₂!
    obtain ⟨hcenter, hadj12, hbound⟩ := hodd_str hodd
    set c₁ := q.getVert (T.diam / 2)
    set c₂ := q.getVert (T.diam / 2 + 1)
    set r := (T.diam + 1) / 2
    have hr2 : 2 ≤ r := by omega
    have hncard : T.center.ncard = 2 := by
      rw [hcenter, Set.ncard_pair (T.ne_of_adj hadj12)]
    rw [hncard]
    let V₁ : Finset α := Finset.univ.filter fun v => T.dist c₁ v < T.dist c₂ v
    let V₂ : Finset α := Finset.univ.filter fun v => T.dist c₂ v < T.dist c₁ v
    let P₁ : Finset α := V₁.filter fun v => 0 < distToSet T v L
    let P₂ : Finset α := V₂.filter fun v => 0 < distToSet T v L
    have hdisj : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : T.dist c₁ v < T.dist c₂ v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
      have h2 : T.dist c₂ v < T.dist c₁ v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2
      omega
    have hunion : P₁ ∪ P₂ = P := by
      ext v
      simp only [P₁, P₂, V₁, V₂, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, hpos⟩ | ⟨_, hpos⟩) <;> exact hpos
      · intro hpos
        have hne_d := hT.dist_ne_of_adj v hadj12
        rw [SimpleGraph.dist_comm (u := v) (v := c₁), SimpleGraph.dist_comm (u := v) (v := c₂)] at hne_d
        rcases lt_or_gt_of_ne hne_d with h1 | h2
        · exact Or.inl ⟨h1, hpos⟩
        · exact Or.inr ⟨h2, hpos⟩
    have hcheb1 := half_tree_chebyshev hT c₁ c₂ hadj12 r hr2 (fun x => (hbound x).2)
    have hcheb2 := half_tree_chebyshev hT c₂ c₁ hadj12.symm r hr2 (fun x => (hbound x).1)
    have hsum_split : ∑ v ∈ P, distToSet T v L =
        (∑ v ∈ P₁, distToSet T v L) + (∑ v ∈ P₂, distToSet T v L) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hcard_split : P.card = P₁.card + P₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have h2sum : 2 * ∑ v ∈ P, distToSet T v L ≤ r * P.card := by
      rw [hsum_split, hcard_split]
      change 2 * ∑ v ∈ P₁, distToSet T v L ≤ r * P₁.card at hcheb1
      change 2 * ∑ v ∈ P₂, distToSet T v L ≤ r * P₂.card at hcheb2
      nlinarith
    have hr_le : r ≤ totalDominationNumber T := by omega
    exact h2sum.trans (Nat.mul_le_mul_right P.card hr_le)

#print axioms conjecture356

end Discoveries2026.GraphConjecture356Proof
