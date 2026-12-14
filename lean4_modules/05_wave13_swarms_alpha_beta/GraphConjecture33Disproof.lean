/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Written on the Wall II — Conjecture 33 Verbatim Disproof (20-Vertex Tree Counterexample)

Target (`FormalConjectures/WrittenOnTheWallII/GraphConjecture33.lean`, unformalized `sorry`):
Written on the Wall II Conjecture 33 claims that for every simple connected graph $G$ on
$n \ge 2$ vertices,
$$\lceil 2 \cdot \operatorname{dist}_{\operatorname{avg}}(M, V) \rceil \le \operatorname{path}(G),$$
where $\operatorname{path}(G)$ is the number of vertices of a largest induced path of $G$,
$M = \{v \in V : \deg(v) = \Delta(G)\}$ is the set of maximum-degree vertices, and
$\operatorname{dist}_{\operatorname{avg}}(M, V)$ is the average of all nonzero distances
$\operatorname{dist}_G(m, v)$ with $m \in M, v \in V$.

**Answer: FALSE (Tier 1 Exact Disproof).**
We construct an explicit 20-vertex rooted tree $T_{33}$ on `Fin 20`:
- Root `0` (depth `0`, degree `4`): attached to 3 leaves `1, 2, 3` (depth `1`) and stem `4` (depth `1`).
- Stem `4` (degree `2`) attached to `5` (depth `2`).
- Complete binary tree of depth `3` rooted at `5`:
  - depth `3`: `6, 7` (children of `5`),
  - depth `4`: `8, 9` (children of `6`), `10, 11` (children of `7`),
  - depth `5`: `12..19` (two children each of `8, 9, 10, 11`).
Every vertex other than `0` has degree `≤ 3`, so `M = {0}` is a singleton!
- Exact distances from `0`: `dist(0, v) = depth33(v)` (1-Lipschitz lower bound + parent walk),
  giving `∑_{v ≠ 0} dist(0, v) = 4·1 + 1·2 + 2·3 + 4·4 + 8·5 = 68` over `19` pairs,
  so `2 * distAvg = 136 / 19 > 7`, whence **`⌈2 * distAvg⌉ ≥ 8`**!
- Exact path upper bound **`path T33 ≤ 7`**: proved cleanly via our **unimodal-depth theorem**
  on rooted trees — along any nodup path `l`, once `depth33` steps up (from parent to child),
  it can NEVER step down again without repeating the parent vertex! Hence `l` descends to a
  unique minimum-depth vertex `v_m` and ascends from `v_m`:
  - if `v_m = 0`, at most one branch enters `{4..19}` (depth `≤ 5`) while the other hits a leaf
    `∈ {1, 2, 3}` (depth `1`), so `l.length ≤ 1 + 5 + 1 = 7`;
  - if `v_m = 4`, `4` has a unique child `5`, so one side is empty and `l.length ≤ 5`;
  - if `depth33(v_m) ≥ 2`, each ascending leg has length `≤ 5 - 2 = 3`, so `l.length ≤ 3 + 3 + 1 = 7`!
Thus `8 ≤ ⌈2 * distAvg⌉` while `path T33 ≤ 7` — contradiction!

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 Exact Disproof** of verbatim `FormalConjectures/WrittenOnTheWallII/GraphConjecture33.lean`
  with ZERO `sorry`, ZERO `native_decide`, and standard axioms only.
-/

set_option linter.style.longLine false

namespace Wave13.GraphConjecture33Disproof

open SimpleGraph BigOperators

/-! ## Section 1: Verbatim `path` Definition from `FormalConjecturesForMathlib` -/

/-- Check if a list of vertices forms an induced path in `G` (verbatim). -/
def isInducedPath {α : Type*} (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length,
    G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number `path G` (verbatim). -/
noncomputable def path {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- A uniform upper bound on lengths of induced paths bounds `path G`. -/
theorem path_le_of_isInducedPath_length_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (k : ℕ)
    (h : ∀ l : List α, isInducedPath G l → l.length ≤ k) : path G ≤ k := by
  classical
  unfold path
  set induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  change (induced_paths.image Finset.card).max.getD 0 ≤ k
  have hmax : (induced_paths.image Finset.card).max ≤ (k : WithBot ℕ) := by
    apply Finset.max_le
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_, l, rfl, hl⟩ := Finset.mem_filter.mp hs
    rw [List.toFinset_card_of_nodup hl.1]
    exact WithBot.coe_le_coe.mpr (h l hl)
  cases hm : (induced_paths.image Finset.card).max with
  | bot => simp [Option.getD]
  | coe m =>
    rw [hm] at hmax
    simpa [Option.getD] using WithBot.coe_le_coe.mp hmax

/-! ## Section 2: The 20-Vertex Tree `T33` (`parent33`, `depth33`, Exact Distances) -/

/-- Parent map for the 20-vertex rooted tree `T33` (root `0` maps to `0`). -/
def parent33 (v : Fin 20) : Fin 20 :=
  match v.val with
  | 0 => 0
  | 1 | 2 | 3 | 4 => 0
  | 5 => 4
  | 6 | 7 => 5
  | 8 | 9 => 6
  | 10 | 11 => 7
  | 12 | 13 => 8
  | 14 | 15 => 9
  | 16 | 17 => 10
  | _ => 11

/-- Depth from the root `0` in `T33`. -/
def depth33 (v : Fin 20) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 | 2 | 3 | 4 => 1
  | 5 => 2
  | 6 | 7 => 3
  | 8 | 9 | 10 | 11 => 4
  | _ => 5

/-- The 20-vertex tree `T33`: `u ~ v` iff one is the parent of the other (with `u ≠ v`). -/
def T33 : SimpleGraph (Fin 20) where
  Adj u v := (u ≠ 0 ∧ parent33 u = v) ∨ (v ≠ 0 ∧ parent33 v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro u hu
    fin_cases u <;> simp [parent33] at hu⟩

instance : DecidableRel T33.Adj := fun u v => by
  unfold T33
  infer_instance

lemma depth33_le_five (v : Fin 20) : depth33 v ≤ 5 := by
  fin_cases v <;> decide

lemma depth33_parent_succ (v : Fin 20) (hv : v ≠ 0) :
    depth33 (parent33 v) + 1 = depth33 v := by
  revert v hv
  decide

lemma parent33_lt (v : Fin 20) (hv : v ≠ 0) : (parent33 v).val < v.val := by
  revert v hv
  decide

lemma T33_adj_depth_diff {u v : Fin 20} (h : T33.Adj u v) :
    (depth33 u = depth33 v + 1 ∧ parent33 u = v) ∨
    (depth33 v = depth33 u + 1 ∧ parent33 v = u) := by
  rcases h with ⟨hu, hp⟩ | ⟨hv, hp⟩
  · left
    have hd := depth33_parent_succ u hu
    rw [hp] at hd
    exact ⟨hd.symm, hp⟩
  · right
    have hd := depth33_parent_succ v hv
    rw [hp] at hd
    exact ⟨hd.symm, hp⟩

/-- Every walk from `u` to `v` in `T33` has length at least `|depth33 u - depth33 v|`. -/
lemma walk_length_ge_depth_diff {u v : Fin 20} (w : T33.Walk u v) :
    Int.natAbs ((depth33 u : ℤ) - (depth33 v : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : Int.natAbs ((depth33 a : ℤ) - (depth33 b : ℤ)) = 1 := by
      rcases T33_adj_depth_diff hab with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Explicit walk from `v` up to `0` of length `depth33 v` by iterating `parent33`. -/
lemma T33_exists_walk_to_zero : ∀ (v : Fin 20), ∃ w : T33.Walk v 0, w.length = depth33 v := by
  intro v
  suffices ∀ n : ℕ, ∀ u : Fin 20, u.val = n → ∃ w : T33.Walk u 0, w.length = depth33 u from
    this v.val v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    by_cases h0 : u = 0
    · subst h0
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · have hlt : (parent33 u).val < n := hu ▸ parent33_lt u h0
      obtain ⟨w, hw⟩ := ih (parent33 u).val hlt (parent33 u) rfl
      have hadj : T33.Adj u (parent33 u) := Or.inl ⟨h0, rfl⟩
      refine ⟨SimpleGraph.Walk.cons hadj w, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hw]
      exact depth33_parent_succ u h0

/-- `T33` is connected. -/
theorem T33_connected : T33.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨wu, _⟩ := T33_exists_walk_to_zero u
  obtain ⟨wv, _⟩ := T33_exists_walk_to_zero v
  exact ⟨wu.append wv.reverse⟩

/-- Exact distance from `0` in `T33`: `T33.dist 0 v = depth33 v`. -/
theorem T33_dist_zero (v : Fin 20) : T33.dist 0 v = depth33 v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := T33_exists_walk_to_zero v
    have hle := T33.dist_le w.reverse
    rw [SimpleGraph.Walk.length_reverse, hw] at hle
    exact hle
  · obtain ⟨w, hw⟩ := T33_connected.exists_walk_length_eq_dist 0 v
    have hdiff := walk_length_ge_depth_diff w
    have h0 : depth33 0 = 0 := rfl
    rw [hw, h0] at hdiff
    omega

/-! ## Section 3: Unimodal-Depth Structural Proof of `path T33 ≤ 7` -/

/-- Along any nodup path `l` in `T33`, once `depth33` increases at step `i → i + 1`,
it MUST continue strictly increasing at EVERY subsequent step `j → j + 1` (`i ≤ j`). -/
lemma path_strictly_increasing_after_up (l : List (Fin 20)) (hl : isInducedPath T33 l)
    {i : ℕ} (hi : i + 1 < l.length)
    (hup : depth33 (l.get ⟨i + 1, hi⟩) = depth33 (l.get ⟨i, by omega⟩) + 1) :
    ∀ j : ℕ, i ≤ j → (hj : j + 1 < l.length) →
      depth33 (l.get ⟨j + 1, hj⟩) = depth33 (l.get ⟨j, by omega⟩) + 1 := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact hup
  | succ k hik ih =>
    intro hk
    have hk_prev : k + 1 < l.length := by omega
    have hup_k := ih hk_prev
    have hadj_prev : T33.Adj (l.get ⟨k, by omega⟩) (l.get ⟨k + 1, hk_prev⟩) :=
      (hl.2 ⟨k, by omega⟩ ⟨k + 1, hk_prev⟩).mpr (Or.inl rfl)
    have hadj_next : T33.Adj (l.get ⟨k + 1, hk_prev⟩) (l.get ⟨k + 2, hk⟩) :=
      (hl.2 ⟨k + 1, hk_prev⟩ ⟨k + 2, hk⟩).mpr (Or.inl rfl)
    have hp_prev : parent33 (l.get ⟨k + 1, hk_prev⟩) = l.get ⟨k, by omega⟩ := by
      rcases T33_adj_depth_diff hadj_prev with ⟨hd, _⟩ | ⟨_, hp⟩
      · omega
      · exact hp
    rcases T33_adj_depth_diff hadj_next with ⟨_, hp_next⟩ | ⟨hd_next, _⟩
    · -- Contradiction: both l[k] and l[k+2] equal parent33 l[k+1], violating l.Nodup!
      exfalso
      have heq : l.get ⟨k, by omega⟩ = l.get ⟨k + 2, hk⟩ := hp_prev.symm.trans hp_next
      have hidx := List.Nodup.get_inj_iff hl.1 |>.mp heq
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      omega
    · exact hd_next

/-- Consequently, from any index `i` where `depth33` goes up, `depth33 l[j] = depth33 l[i] + (j - i)`
for all `j ≥ i`! -/
lemma path_depth_linear_after_up (l : List (Fin 20)) (hl : isInducedPath T33 l)
    {i : ℕ} (hi : i + 1 < l.length)
    (hup : depth33 (l.get ⟨i + 1, hi⟩) = depth33 (l.get ⟨i, by omega⟩) + 1) :
    ∀ j : ℕ, i ≤ j → (hj : j < l.length) →
      depth33 (l.get ⟨j, hj⟩) = depth33 (l.get ⟨i, by omega⟩) + (j - i) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; simp
  | succ k hik ih =>
    intro hk
    have hstep := path_strictly_increasing_after_up l hl hi hup k hik hk
    have ihk := ih (by omega)
    omega

lemma depth33_le_one_cases (x : Fin 20) (hx : ¬ 2 ≤ depth33 x) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x hx
  decide

/-- Every induced path in `T33` has length at most `7`! -/
theorem T33_inducedPath_length_le_seven (l : List (Fin 20)) (hl : isInducedPath T33 l) :
    l.length ≤ 7 := by
  by_cases hlen : l.length ≤ 1
  · omega
  -- Consider whether there exists ANY upward step in l
  by_cases hex : ∃ i : ℕ, ∃ hi : i + 1 < l.length,
      depth33 (l.get ⟨i + 1, hi⟩) = depth33 (l.get ⟨i, by omega⟩) + 1
  · -- Pick the FIRST upward index `m` (so `l` strictly descends on `0..m` and strictly ascends on `m..len-1`)
    classical
    set m : ℕ := Nat.find hex
    obtain ⟨hm_lt, hm_up⟩ := Nat.find_spec hex
    have hdown : ∀ j : ℕ, (hj : j < m) →
        depth33 (l.get ⟨j, by omega⟩) = depth33 (l.get ⟨j + 1, by omega⟩) + 1 := by
      intro j hj
      have hnot := Nat.find_min hex hj
      have hadj : T33.Adj (l.get ⟨j, by omega⟩) (l.get ⟨j + 1, by omega⟩) :=
        (hl.2 ⟨j, by omega⟩ ⟨j + 1, by omega⟩).mpr (Or.inl rfl)
      rcases T33_adj_depth_diff hadj with ⟨hd, _⟩ | ⟨hd, _⟩
      · exact hd
      · exact absurd ⟨by omega, hd⟩ hnot
    -- Therefore depth(l[0]) = depth(l[m]) + m
    have hleft_depth : depth33 (l.get ⟨0, by omega⟩) = depth33 (l.get ⟨m, by omega⟩) + m := by
      suffices ∀ t : ℕ, t ≤ m →
          depth33 (l.get ⟨m - t, by omega⟩) = depth33 (l.get ⟨m, by omega⟩) + t by
        simpa using this m le_rfl
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hdown (m - (t + 1)) (by omega)
        have hidx : (⟨m - (t + 1) + 1, by omega⟩ : Fin l.length) = ⟨m - t, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hstep
        have iht := ih (by omega)
        omega
    -- And depth(l[len-1]) = depth(l[m]) + (len - 1 - m)
    have hright_depth :
        depth33 (l.get ⟨l.length - 1, by omega⟩) =
        depth33 (l.get ⟨m, by omega⟩) + (l.length - 1 - m) :=
      path_depth_linear_after_up l hl hm_lt hm_up (l.length - 1) (by omega) (by omega)
    have h0_le5 : depth33 (l.get ⟨0, by omega⟩) ≤ 5 := depth33_le_five _
    have hr_le5 : depth33 (l.get ⟨l.length - 1, by omega⟩) ≤ 5 := depth33_le_five _
    -- Case analysis on the valley vertex `v_m = l[m]`:
    set vm : Fin 20 := l.get ⟨m, by omega⟩
    by_cases hm0 : m = 0
    · -- Purely ascending from l[0]: length - 1 ≤ 5 => length ≤ 6 ≤ 7!
      omega
    · -- Both m - 1 and m + 1 are children of vm (strictly higher depth than vm)!
      have hleft_step : depth33 (l.get ⟨m - 1, by omega⟩) = depth33 vm + 1 := by
        have := hdown (m - 1) (by omega)
        have hidx : (⟨m - 1 + 1, by omega⟩ : Fin l.length) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        exact this
      have hadj_L : T33.Adj (l.get ⟨m - 1, by omega⟩) vm :=
        (hl.2 ⟨m - 1, by omega⟩ ⟨m, by omega⟩).mpr (Or.inl (by dsimp only; omega))
      have hadj_R : T33.Adj vm (l.get ⟨m + 1, hm_lt⟩) :=
        (hl.2 ⟨m, by omega⟩ ⟨m + 1, hm_lt⟩).mpr (Or.inl rfl)
      have hpL : parent33 (l.get ⟨m - 1, by omega⟩) = vm := by
        rcases T33_adj_depth_diff hadj_L with ⟨_, hp⟩ | ⟨hd, _⟩
        · exact hp
        · omega
      have hpR : parent33 (l.get ⟨m + 1, hm_lt⟩) = vm := by
        rcases T33_adj_depth_diff hadj_R with ⟨hd, _⟩ | ⟨_, hp⟩
        · have hup' : depth33 (l.get ⟨m + 1, hm_lt⟩) = depth33 vm + 1 := hm_up
          omega
        · exact hp
      have hneLR : l.get ⟨m - 1, by omega⟩ ≠ l.get ⟨m + 1, hm_lt⟩ := by
        intro heq
        have hidx := (List.Nodup.get_inj_iff hl.1).mp heq
        have hval := congrArg Fin.val hidx
        dsimp only at hval
        omega
      by_cases hd2 : 2 ≤ depth33 vm
      · -- depth(vm) ≥ 2 => m ≤ 3 and (len - 1 - m) ≤ 3 => len ≤ 7!
        omega
      · -- depth(vm) ≤ 1 => vm ∈ {0, 1, 2, 3, 4}
        have hvm_cases : vm = 0 ∨ vm = 1 ∨ vm = 2 ∨ vm = 3 ∨ vm = 4 :=
          depth33_le_one_cases vm hd2
        rcases hvm_cases with hvm0 | hvm1 | hvm2 | hvm3 | hvm4
        · -- vm = 0: two distinct children cL, cR of 0; at least one is in {1, 2, 3} (a leaf!)
          have hc_of_p0 : ∀ x : Fin 20, parent33 x = 0 → x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
            intro x hx hx0; fin_cases x <;> simp [parent33] at hx hx0 ⊢
          have hcL_ne0 : l.get ⟨m - 1, by omega⟩ ≠ 0 := by
            intro h; rw [h] at hleft_step; simp [depth33] at hleft_step
          have hcR_ne0 : l.get ⟨m + 1, hm_lt⟩ ≠ 0 := by
            intro h; rw [h] at hm_up; simp [depth33] at hm_up
          have hL4 := hc_of_p0 _ (hpL.trans hvm0) hcL_ne0
          have hR4 := hc_of_p0 _ (hpR.trans hvm0) hcR_ne0
          -- At least one of cL, cR is ≠ 4 (so it is a leaf with NO children!)
          have hno_child : ∀ leaf : Fin 20, (leaf = 1 ∨ leaf = 2 ∨ leaf = 3) →
              ∀ y : Fin 20, parent33 y ≠ leaf := by
            intro leaf hleaf y
            rcases hleaf with rfl | rfl | rfl <;> fin_cases y <;> decide
          by_cases hL_is_4 : l.get ⟨m - 1, by omega⟩ = 4
          · -- Then cR ∈ {1, 2, 3} is a leaf => m + 1 must be the LAST vertex (l.length - 1)!
            have hR_leaf : l.get ⟨m + 1, hm_lt⟩ = 1 ∨ l.get ⟨m + 1, hm_lt⟩ = 2 ∨
                l.get ⟨m + 1, hm_lt⟩ = 3 := by
              rcases hR4 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact absurd (hL_is_4.trans h.symm) hneLR
            have hstop : m + 1 = l.length - 1 := by
              by_contra hlt2
              have hm2 : m + 2 < l.length := by omega
              have hup2 := path_strictly_increasing_after_up l hl hm_lt hm_up (m + 1) (by omega) hm2
              have hadj2 : T33.Adj (l.get ⟨m + 1, hm_lt⟩) (l.get ⟨m + 2, hm2⟩) :=
                (hl.2 ⟨m + 1, hm_lt⟩ ⟨m + 2, hm2⟩).mpr (Or.inl rfl)
              rcases T33_adj_depth_diff hadj2 with ⟨hd, _⟩ | ⟨_, hp2⟩
              · have hup2' : depth33 (l.get ⟨m + 2, hm2⟩) = depth33 (l.get ⟨m + 1, hm_lt⟩) + 1 := hup2
                omega
              · exact hno_child _ hR_leaf _ hp2
            omega
          · -- cL ∈ {1, 2, 3} is a leaf => m - 1 = 0 (i.e. m = 1)!
            have hL_leaf : l.get ⟨m - 1, by omega⟩ = 1 ∨ l.get ⟨m - 1, by omega⟩ = 2 ∨
                l.get ⟨m - 1, by omega⟩ = 3 := by
              rcases hL4 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact absurd h hL_is_4
            have hm1 : m = 1 := by
              by_contra hm_ge2
              have hdown2 := hdown (m - 2) (by omega)
              have hadj2 : T33.Adj (l.get ⟨m - 2, by omega⟩) (l.get ⟨m - 1, by omega⟩) :=
                (hl.2 ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
              have hidx : (⟨m - 2 + 1, by omega⟩ : Fin l.length) = ⟨m - 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx] at hdown2
              rcases T33_adj_depth_diff hadj2 with ⟨_, hp2⟩ | ⟨hd, _⟩
              · exact hno_child _ hL_leaf _ hp2
              · omega
            omega
        · -- vm = 1, 2, 3 have NO children at all!
          exfalso
          have hnc : ∀ y : Fin 20, parent33 y ≠ 1 := by intro y; fin_cases y <;> decide
          exact hnc _ (hpL.trans hvm1)
        · exfalso
          have hnc : ∀ y : Fin 20, parent33 y ≠ 2 := by intro y; fin_cases y <;> decide
          exact hnc _ (hpL.trans hvm2)
        · exfalso
          have hnc : ∀ y : Fin 20, parent33 y ≠ 3 := by intro y; fin_cases y <;> decide
          exact hnc _ (hpL.trans hvm3)
        · -- vm = 4 has a UNIQUE child `5`, contradicting cL ≠ cR!
          exfalso
          have huniq4 : ∀ y : Fin 20, parent33 y = 4 → y = 5 := by
            intro y hy; fin_cases y <;> simp [parent33] at hy ⊢
          exact hneLR ((huniq4 _ (hpL.trans hvm4)).trans (huniq4 _ (hpR.trans hvm4)).symm)
  · -- No upward step at all => l strictly descends everywhere => l.length - 1 ≤ 5 => l.length ≤ 6!
    have hdown_all : ∀ j : ℕ, (hj : j + 1 < l.length) →
        depth33 (l.get ⟨j, by omega⟩) = depth33 (l.get ⟨j + 1, hj⟩) + 1 := by
      intro j hj
      have hadj : T33.Adj (l.get ⟨j, by omega⟩) (l.get ⟨j + 1, hj⟩) :=
        (hl.2 ⟨j, by omega⟩ ⟨j + 1, hj⟩).mpr (Or.inl rfl)
      rcases T33_adj_depth_diff hadj with ⟨hd, _⟩ | ⟨hd, _⟩
      · exact hd
      · exact absurd ⟨j, hj, hd⟩ hex
    have hlin : ∀ t : ℕ, (ht : t < l.length) →
        depth33 (l.get ⟨0, by omega⟩) = depth33 (l.get ⟨t, ht⟩) + t := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hdown_all t ht
        omega
    have hlast := hlin (l.length - 1) (by omega)
    have h0_le5 := depth33_le_five (l.get ⟨0, by omega⟩)
    omega

/-- **Exact Upper Bound `path T33 ≤ 7`:** -/
theorem T33_path_le_seven : path T33 ≤ 7 :=
  path_le_of_isInducedPath_length_le T33 7 T33_inducedPath_length_le_seven

/-! ## Section 4: Exact Degrees, Singleton `M = {0}`, Distance Sum `68` & Verbatim Disproof -/

lemma T33_maxDegree : T33.maxDegree = 4 := by
  decide

lemma T33_set_M :
    (Finset.univ.filter fun v : Fin 20 => T33.degree v = T33.maxDegree) = {0} := by
  decide

lemma T33_depth_sum : (∑ v : Fin 20, depth33 v) = 68 := by
  decide

/-- **Tier 1 Verbatim Disproof of Written on the Wall II Conjecture 33:**
On the 20-vertex rooted tree `T33`, `M = {0}`, `distAvg(M, V) = 68 / 19`,
so `⌈2 * distAvg⌉ = ⌈136 / 19⌉ = 8 > 7 ≥ path T33`! -/
theorem conjecture33 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected),
      let M : Set α := {v | G.degree v = G.maxDegree}
      let distAvg : ℝ :=
        open scoped Classical in
        let pairs := (M.toFinset ×ˢ Finset.univ).filter (fun p => G.dist p.1 p.2 ≠ 0)
        (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / pairs.card
      Int.ceil (2 * distAvg) ≤ (path G : ℤ) := by
  intro h
  have hspec := h (Fin 20) T33 T33_connected
  dsimp only at hspec
  classical
  have hM_fin : ({v : Fin 20 | T33.degree v = T33.maxDegree} : Set (Fin 20)).toFinset = {0} := by
    ext v
    have hv := congrArg (fun S : Finset (Fin 20) => v ∈ S) T33_set_M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact hv.to_iff
  let S : Finset (Fin 20 × Fin 20) :=
    ({(0 : Fin 20)} : Finset (Fin 20)) ×ˢ ((Finset.univ : Finset (Fin 20)).erase 0)
  have hpairs :
      (({v : Fin 20 | T33.degree v = T33.maxDegree} : Set (Fin 20)).toFinset ×ˢ
          (Finset.univ : Finset (Fin 20))).filter (fun p => T33.dist p.1 p.2 ≠ 0) = S := by
    rw [hM_fin]
    ext ⟨u, v⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      and_true, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨rfl, hd⟩
      refine ⟨rfl, ?_⟩
      intro hv0
      subst hv0
      exact hd (by simp)
    · rintro ⟨rfl, hv0⟩
      refine ⟨rfl, ?_⟩
      rw [T33_dist_zero v]
      revert v hv0
      decide
  rw [hpairs] at hspec
  have hcard : S.card = 19 := by
    decide
  have hsum : (∑ p ∈ S, (T33.dist p.1 p.2 : ℝ)) = 68 := by
    have himg : S = ((Finset.univ : Finset (Fin 20)).erase 0).image
        (fun v : Fin 20 => ((0 : Fin 20), v)) := by
      ext ⟨u, v⟩
      simp only [S, Finset.mem_product, Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hv⟩; exact ⟨v, hv, rfl, rfl⟩
      · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨rfl, hw⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    have hsum_all : (∑ v : Fin 20, (T33.dist 0 v : ℝ)) =
        (T33.dist 0 0 : ℝ) + ∑ v ∈ (Finset.univ : Finset (Fin 20)).erase 0, (T33.dist 0 v : ℝ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    have hsum_nat : (∑ v : Fin 20, (T33.dist 0 v : ℝ)) = 68 := by
      have hrew : (∑ v : Fin 20, (T33.dist 0 v : ℝ)) = ∑ v : Fin 20, (depth33 v : ℝ) :=
        Finset.sum_congr rfl fun v _ => by rw [T33_dist_zero v]
      have hcast : ∀ s : Finset (Fin 20),
          (∑ v ∈ s, (depth33 v : ℝ)) = ((∑ v ∈ s, depth33 v : ℕ) : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
          push_cast
          rfl
      rw [hrew, hcast Finset.univ, T33_depth_sum]
      norm_num
    have h00 : (T33.dist 0 0 : ℝ) = 0 := by simp
    linarith
  rw [hcard, hsum] at hspec
  have hceil : (8 : ℤ) ≤ Int.ceil (2 * ((68 : ℝ) / (19 : ℕ))) := by
    have hgt : (7 : ℤ) < Int.ceil (2 * ((68 : ℝ) / (19 : ℕ))) := by
      rw [Int.lt_ceil]
      norm_num
    omega
  have hpath : (path T33 : ℤ) ≤ 7 := by exact_mod_cast T33_path_le_seven
  linarith

#print axioms path_le_of_isInducedPath_length_le
#print axioms T33_connected
#print axioms T33_dist_zero
#print axioms T33_inducedPath_length_le_seven
#print axioms T33_path_le_seven
#print axioms conjecture33

end Wave13.GraphConjecture33Disproof
