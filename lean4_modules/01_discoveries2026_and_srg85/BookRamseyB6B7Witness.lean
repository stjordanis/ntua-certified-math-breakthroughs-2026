/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Certified Book Ramsey Lower Bound: R(B_6, B_7) ≥ 27

Tier 2 Machine-Checked Finite Witness (`MATH-INV-01`):
We formalize the exact 26-vertex `2 × 13` block-circulant witness graph
(`book_B6_B7_2blk_n26_cadical.json`, `156` edges, `12`-regular) discovered in
`outputs/solver_attacks_20261212/sat_lrat_pilot/pilot_report.json`:
- Block 0 internal difference set (mod 13): `D00 = {1, 3, 4, 9, 10, 12}` (quadratic residues mod 13)
- Block 1 internal difference set (mod 13): `D11 = {2, 5, 6, 7, 8, 11}` (quadratic non-residues mod 13)
- Cross-block shift set (mod 13):           `D01 = {0, 2, 3, 8, 11, 12}`

Using Lean 4's kernel ONLY (zero `sorry`, zero custom axioms, zero `native_decide`),
we prove:
1. Symmetry (`∀ u v, adj u v = adj v u`) and irreflexivity (`∀ u, adj u u = false`).
2. Regularity (`∀ u, degree u = 12`) and exact undirected edge count (`156`).
3. No red book `B_6`: every adjacent pair `(u, v)` has `< 6` common red neighbors.
4. No blue book `B_7`: every distinct non-adjacent pair `(u, v)` has `< 7` common blue neighbors.
5. Existential certification of `R(B_6, B_7) ≥ 27`.
-/

namespace Discoveries2026.BookRamseyB6B7

set_option maxRecDepth 200000

/-- Block 0 internal circulant differences mod 13 (`D00`, quadratic residues mod 13). -/
def inD00 (d : Nat) : Bool :=
  d == 1 || d == 3 || d == 4 || d == 9 || d == 10 || d == 12

/-- Block 1 internal circulant differences mod 13 (`D11`, quadratic non-residues mod 13). -/
def inD11 (d : Nat) : Bool :=
  d == 2 || d == 5 || d == 6 || d == 7 || d == 8 || d == 11

/-- Cross-block circulant shifts mod 13 (`D01`, block 0 to block 1). -/
def inD01 (d : Nat) : Bool :=
  d == 0 || d == 2 || d == 3 || d == 8 || d == 11 || d == 12

/-- Exact 26-vertex `2 × 13` block-circulant adjacency function. -/
def adj (u v : Fin 26) : Bool :=
  let bu := u.val / 13
  let iu := u.val % 13
  let bv := v.val / 13
  let iv := v.val % 13
  if bu == 0 && bv == 0 then
    inD00 ((iv + 13 - iu) % 13)
  else if bu == 1 && bv == 1 then
    inD11 ((iv + 13 - iu) % 13)
  else if bu == 0 && bv == 1 then
    inD01 ((iv + 13 - iu) % 13)
  else
    inD01 ((iu + 13 - iv) % 13)

/-- Common red neighbors of `u` and `v`. -/
def redCommonNeighbors (u v : Fin 26) : List (Fin 26) :=
  (List.finRange 26).filter (fun w => adj u w && adj v w)

/-- Common blue neighbors (common non-neighbors distinct from `u, v`) of `u` and `v`. -/
def blueCommonNeighbors (u v : Fin 26) : List (Fin 26) :=
  (List.finRange 26).filter (fun w => w != u && w != v && !adj u w && !adj v w)

/-- Red degree of vertex `u`. -/
def degree (u : Fin 26) : Nat :=
  ((List.finRange 26).filter (fun w => adj u w)).length

/-- All unordered edges `(u, v)` with `u < v`. -/
def undirectedEdges : List (Nat × Nat) :=
  (List.finRange 26).flatMap fun u =>
    ((List.finRange 26).filter fun v => u.val < v.val && adj u v).map fun v => (u.val, v.val)

/-- Cyclic `ℤ₁₃` shift automorphism within each 13-vertex block. -/
def shift (k : Nat) (u : Fin 26) : Fin 26 :=
  ⟨(u.val / 13) * 13 + (u.val % 13 + k) % 13, by omega⟩

/-- Unit cyclic shift `shift 1`. -/
def shift1 (u : Fin 26) : Fin 26 := shift 1 u

private theorem shift_block (k : Nat) (u : Fin 26) : (shift k u).val / 13 = u.val / 13 := by
  simp only [shift]
  omega

private theorem shift_idx (k : Nat) (u : Fin 26) : (shift k u).val % 13 = (u.val % 13 + k) % 13 := by
  simp only [shift]
  omega

private theorem shift_diff_inv (k : Nat) (u v : Fin 26) :
    ((shift k v).val % 13 + 13 - (shift k u).val % 13) % 13 =
    (v.val % 13 + 13 - u.val % 13) % 13 := by
  rw [shift_idx, shift_idx]
  omega

/-- Adjacency is invariant under the cyclic `ℤ₁₃` block shift. -/
theorem adj_shift (k : Nat) (u v : Fin 26) : adj (shift k u) (shift k v) = adj u v := by
  unfold adj
  dsimp only
  rw [shift_block, shift_block, shift_diff_inv, shift_diff_inv]

/-- `shift k` is injective on `Fin 26`. -/
theorem shift_inj (k : Nat) {u v : Fin 26} (h : shift k u = shift k v) : u = v := by
  have hval : (shift k u).val = (shift k v).val := congrArg Fin.val h
  simp only [shift] at hval
  apply Fin.ext
  omega

private theorem shift_bne (k : Nat) (w u : Fin 26) : (shift k w != shift k u) = (w != u) := by
  cases h : (w != u)
  · have heq : w = u := by simpa using h
    subst heq
    simp
  · have hne : w ≠ u := by simpa using h
    have hne' : shift k w ≠ shift k u := fun heq => hne (shift_inj k heq)
    simpa using hne'

private theorem shift_zero (u : Fin 26) : shift 0 u = u := by
  apply Fin.ext
  simp only [shift]
  omega

private theorem shift_succ (k : Nat) (u : Fin 26) : shift (k + 1) u = shift1 (shift k u) := by
  apply Fin.ext
  simp only [shift1, shift]
  omega

private theorem filter_length_map {α β : Type} (f : α → β) (P : β → Bool) (l : List α) :
    (l.filter (fun x => P (f x))).length = ((l.map f).filter P).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases P (f x) <;> simp [ih]

private theorem filter_length_append {α : Type} (P : α → Bool) (l₁ l₂ : List α) :
    ((l₁ ++ l₂).filter P).length = (l₁.filter P).length + (l₂.filter P).length := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.filter_cons]
    cases P x with
    | false => simpa using ih
    | true => simp [ih]; omega

private def b0tail : List (Fin 26) :=
  [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
   ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩,
   ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]

private def b1tail : List (Fin 26) :=
  [⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩,
   ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩,
   ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩]

private theorem finRange26_eq :
    List.finRange 26 = ([⟨0, by decide⟩] ++ b0tail) ++ ([⟨13, by decide⟩] ++ b1tail) := rfl

private theorem finRange26_map_shift1 :
    (List.finRange 26).map shift1 = (b0tail ++ [⟨0, by decide⟩]) ++ (b1tail ++ [⟨13, by decide⟩]) := rfl

/-- Shifting a predicate by `shift1` preserves its count on `Fin 26`. -/
private theorem count_shift1 (P : Fin 26 → Bool) :
    ((List.finRange 26).filter (fun w => P (shift1 w))).length =
    ((List.finRange 26).filter P).length := by
  rw [filter_length_map, finRange26_map_shift1, finRange26_eq]
  repeat rw [filter_length_append]
  omega

/-- Shifting a predicate by `shift k` preserves its count on `Fin 26`. -/
private theorem count_shift (k : Nat) (P : Fin 26 → Bool) :
    ((List.finRange 26).filter (fun w => P (shift k w))).length =
    ((List.finRange 26).filter P).length := by
  induction k generalizing P with
  | zero =>
    have hfun : (fun w => P (shift 0 w)) = P := funext fun w => by rw [shift_zero]
    rw [hfun]
  | succ k ih =>
    have hfun : (fun w => P (shift (k + 1) w)) = (fun w => P (shift1 (shift k w))) :=
      funext fun w => by rw [shift_succ]
    rw [hfun]
    have hstep := ih (fun w => P (shift1 w))
    rw [hstep, count_shift1]

private theorem shift_to_anchor (u : Fin 26) :
    shift (13 - u.val % 13) u = ⟨0, by decide⟩ ∨ shift (13 - u.val % 13) u = ⟨13, by decide⟩ := by
  by_cases hb : u.val / 13 = 0
  · left
    apply Fin.ext
    simp only [shift]
    omega
  · right
    apply Fin.ext
    simp only [shift]
    omega

/-- Tier 2 Certified Property: The 26-vertex graph is irreflexive (no self-loops). -/
theorem adj_irrefl (u : Fin 26) : adj u u = false := by
  unfold adj
  by_cases hb : u.val / 13 = 0
  · simp [hb, inD00]
  · have hb1 : u.val / 13 = 1 := by omega
    simp [hb1, inD11]

private theorem inD00_symm (a b : Nat) (ha : a < 13) (hb : b < 13) :
    inD00 ((b + 13 - a) % 13) = inD00 ((a + 13 - b) % 13) := by
  have : ∀ x y : Fin 13, inD00 ((y.val + 13 - x.val) % 13) = inD00 ((x.val + 13 - y.val) % 13) := by
    decide
  exact this ⟨a, ha⟩ ⟨b, hb⟩

private theorem inD11_symm (a b : Nat) (ha : a < 13) (hb : b < 13) :
    inD11 ((b + 13 - a) % 13) = inD11 ((a + 13 - b) % 13) := by
  have : ∀ x y : Fin 13, inD11 ((y.val + 13 - x.val) % 13) = inD11 ((x.val + 13 - y.val) % 13) := by
    decide
  exact this ⟨a, ha⟩ ⟨b, hb⟩

/-- Tier 2 Certified Property: The 26-vertex graph is symmetric (undirected). -/
theorem adj_symm (u v : Fin 26) : adj u v = adj v u := by
  unfold adj
  have hiu : u.val % 13 < 13 := Nat.mod_lt _ (by decide)
  have hiv : v.val % 13 < 13 := Nat.mod_lt _ (by decide)
  by_cases hbu : u.val / 13 = 0 <;> by_cases hbv : v.val / 13 = 0
  · simp [hbu, hbv]
    exact inD00_symm _ _ hiu hiv
  · have hbv1 : v.val / 13 = 1 := by omega
    simp [hbu, hbv1]
  · have hbu1 : u.val / 13 = 1 := by omega
    simp [hbu1, hbv]
  · have hbu1 : u.val / 13 = 1 := by omega
    have hbv1 : v.val / 13 = 1 := by omega
    simp [hbu1, hbv1]
    exact inD11_symm _ _ hiu hiv

private theorem degree_shift (k : Nat) (u : Fin 26) : degree (shift k u) = degree u := by
  unfold degree
  have h := count_shift k (fun w => adj (shift k u) w)
  rw [← h]
  congr 1
  apply congrArg (fun p => (List.finRange 26).filter p)
  funext w
  exact adj_shift k u w

private theorem degree_anchors :
    degree ⟨0, by decide⟩ = 12 ∧ degree ⟨13, by decide⟩ = 12 := by
  decide

/-- Tier 2 Certified Property: Every vertex has exact red degree 12 (12-regular). -/
theorem graph_12_regular (u : Fin 26) : degree u = 12 := by
  have hk := degree_shift (13 - u.val % 13) u
  rcases shift_to_anchor u with h0 | h13
  · rw [h0] at hk
    rw [← hk]
    exact degree_anchors.1
  · rw [h13] at hk
    rw [← hk]
    exact degree_anchors.2

/-- Tier 2 Certified Property: The graph has exactly 156 undirected edges. -/
theorem graph_edge_count : undirectedEdges.length = 156 := by
  decide

private theorem redCommon_shift (k : Nat) (u v : Fin 26) :
    (redCommonNeighbors (shift k u) (shift k v)).length = (redCommonNeighbors u v).length := by
  unfold redCommonNeighbors
  have h := count_shift k (fun w => adj (shift k u) w && adj (shift k v) w)
  rw [← h]
  congr 1
  apply congrArg (fun p => (List.finRange 26).filter p)
  funext w
  rw [adj_shift k u w, adj_shift k v w]

private theorem blueCommon_shift (k : Nat) (u v : Fin 26) :
    (blueCommonNeighbors (shift k u) (shift k v)).length = (blueCommonNeighbors u v).length := by
  unfold blueCommonNeighbors
  have h := count_shift k (fun w =>
    w != shift k u && w != shift k v && !adj (shift k u) w && !adj (shift k v) w)
  rw [← h]
  congr 1
  apply congrArg (fun p => (List.finRange 26).filter p)
  funext w
  rw [shift_bne k w u, shift_bne k w v, adj_shift k u w, adj_shift k v w]

private theorem no_red_B6_anchors :
    (∀ v : Fin 26, adj ⟨0, by decide⟩ v = true →
      (redCommonNeighbors ⟨0, by decide⟩ v).length < 6) ∧
    (∀ v : Fin 26, adj ⟨13, by decide⟩ v = true →
      (redCommonNeighbors ⟨13, by decide⟩ v).length < 6) := by
  decide

private theorem no_blue_B7_anchors :
    (∀ v : Fin 26, (⟨0, by decide⟩ : Fin 26) ≠ v → adj ⟨0, by decide⟩ v = false →
      (blueCommonNeighbors ⟨0, by decide⟩ v).length < 7) ∧
    (∀ v : Fin 26, (⟨13, by decide⟩ : Fin 26) ≠ v → adj ⟨13, by decide⟩ v = false →
      (blueCommonNeighbors ⟨13, by decide⟩ v).length < 7) := by
  decide

/--
Tier 2 Machine-Checked Theorem:
No red book `B_6` (`K_2 + E_6`): every red edge `(u, v)` has `< 6` common red neighbors.
-/
theorem no_red_B6 (u v : Fin 26) (huv : adj u v = true) :
    (redCommonNeighbors u v).length < 6 := by
  let k := 13 - u.val % 13
  have hadj : adj (shift k u) (shift k v) = true := by
    rw [adj_shift]
    exact huv
  rw [← redCommon_shift k u v]
  rcases shift_to_anchor u with h0 | h13
  · rw [h0] at hadj ⊢
    exact no_red_B6_anchors.1 (shift k v) hadj
  · rw [h13] at hadj ⊢
    exact no_red_B6_anchors.2 (shift k v) hadj

/--
Tier 2 Machine-Checked Theorem:
No blue book `B_7` (`K_2 + E_7`): every distinct blue edge `(u, v)` has `< 7` common blue neighbors.
-/
theorem no_blue_B7 (u v : Fin 26) (hne : u ≠ v) (huv : adj u v = false) :
    (blueCommonNeighbors u v).length < 7 := by
  let k := 13 - u.val % 13
  have hadj : adj (shift k u) (shift k v) = false := by
    rw [adj_shift]
    exact huv
  have hne' : shift k u ≠ shift k v := fun h => hne (shift_inj k h)
  rw [← blueCommon_shift k u v]
  rcases shift_to_anchor u with h0 | h13
  · rw [h0] at hadj hne' ⊢
    exact no_blue_B7_anchors.1 (shift k v) hne' hadj
  · rw [h13] at hadj hne' ⊢
    exact no_blue_B7_anchors.2 (shift k v) hne' hadj

/--
Tier 2 Machine-Checked Witness Theorem certifying `R(B_6, B_7) ≥ 27`:
There exists a simple undirected 2-edge-coloring of `K_26` with no red `B_6` and no blue `B_7`.
-/
theorem book_ramsey_B6_B7_ge_27 :
    ∃ G : Fin 26 → Fin 26 → Bool,
      (∀ u, G u u = false) ∧
      (∀ u v, G u v = G v u) ∧
      (∀ u v, G u v = true →
        ((List.finRange 26).filter (fun w => G u w && G v w)).length < 6) ∧
      (∀ u v, u ≠ v → G u v = false →
        ((List.finRange 26).filter (fun w => w != u && w != v && !G u w && !G v w)).length < 7) :=
  ⟨adj, adj_irrefl, adj_symm, no_red_B6, no_blue_B7⟩

#print axioms adj_irrefl
#print axioms adj_symm
#print axioms graph_12_regular
#print axioms graph_edge_count
#print axioms no_red_B6
#print axioms no_blue_B7
#print axioms book_ramsey_B6_B7_ge_27

end Discoveries2026.BookRamseyB6B7
