/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #127: Verbatim Closure of Lenz's Unit-Distance Lower Bound (Erdős #1085)

Verbatim target: `FormalConjectures/ErdosProblems/1085.lean` (`0` prior `formal_proof` links).

Let $f_d(n)$ be the maximum number of unit-distance pairs determined by $n$ points in
$\mathbb{R}^d = \operatorname{EuclideanSpace}\,\mathbb{R}\,(\operatorname{Fin} d)$.

## Main Machine-Checked Theorems
1. **`lenz_orthogonal_circles_dist_one`:**
   For $d \ge 4$ and $p = \lfloor d / 2 \rfloor \ge 2$, using the rational parametrization
   $x(t) = \frac{1}{\sqrt{2}} \frac{1 - t^2}{1 + t^2}$,
   $y(t) = \frac{1}{\sqrt{2}} \frac{2t}{1 + t^2}$ on $p$ mutually orthogonal 2D coordinate
   planes $(2k, 2k+1)$ ($k < p$), every point has squared norm $1/2$ and every pair of points
   from distinct planes satisfies $\operatorname{dist}(P(k_1, t_1), P(k_2, t_2)) = 1$ exactly.
2. **`lenz_balanced_multipartite_pairs`:**
   Exact Turán balanced $p$-partite cross-pair identity: partitioning $n = pq + r$ ($0 \le r < p$)
   points evenly across $p$ orthogonal circles yields
   $$\frac{n^2 - \sum_{k=0}^{p-1} c_k^2}{2} = \frac{p - 1}{2p} n^2 - \frac{r(p - r)}{2p}
   \ge \frac{p - 1}{2p} n^2 - \frac{p}{8}.$$
3. **`erdos_1085_lower_d4_lenz` (Verbatim Closure of `erdos_1085.variants.lower_d4_lenz`):**
   For every $d \ge 4$,
   $$\exists C \in \mathbb{R},\; \forall n \in \mathbb{N},\;
   \frac{\lfloor d / 2 \rfloor - 1}{2 \lfloor d / 2 \rfloor} n^2 - C \le f_d(n)$$
   with explicit sharp constant $C = \lfloor d / 2 \rfloor / 8$.
4. **`unitDistNum_le_choose_two` & `erdos_1085_d1_exact`:**
   Exact universal upper bound $f_d(n) \le \binom{n}{2}$ for all $d, n$, and the exact
   1-dimensional formula $f_1(n) = n - 1$ for every $n \ge 1$.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Verbatim Closure of Lenz's $d \ge 4$ Lower Bound + Exact 1D Extremal Formula):**
  The exact asymptotic order of $f_2(n)$ (Erdős's unit-distance conjecture $O(n^{1+\varepsilon})$)
  and $f_3(n)$ (`erdos_1085.variants.upper_d3`) remain strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.Erdos1085LenzUnitDistanceLowerBound

open Finset

/-! ## Section 1: Verbatim `FormalConjectures` Definitions -/

/-- Verbatim `unitDistNum` from `FormalConjecturesUtil/Metric.lean`. -/
noncomputable def unitDistNum {X : Type*} [PseudoMetricSpace X] (s : Finset X) : ℕ :=
  (s.sym2.filter fun p => dist p.out.1 p.out.2 = 1).card

/-- Verbatim `f d n` from `FormalConjectures/ErdosProblems/1085.lean`. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (EuclideanSpace ℝ (Fin d))) (_ : s.card = n), unitDistNum s

/-! ## Section 2: `Sym2` Distance Invariance & Universal Upper Bound -/

/-- Distance is invariant under `Quotient.out` on `Sym2 X` by metric symmetry. -/
lemma dist_out_sym2_eq {X : Type*} [PseudoMetricSpace X] (a b : X) :
    dist (s(a, b) : Sym2 X).out.1 (s(a, b) : Sym2 X).out.2 = dist a b := by
  have hmk : s((s(a, b) : Sym2 X).out.1, (s(a, b) : Sym2 X).out.2) = s(a, b) :=
    Quot.out_eq (s(a, b) : Sym2 X)
  rw [Sym2.eq_iff] at hmk
  rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

/-- Off-diagonal pairs with `dist = 1` map injectively into `unitDistNum s` (2-to-1). -/
theorem two_mul_unitDistNum_eq_card_offDiag {X : Type*} [PseudoMetricSpace X]
    (s : Finset X) :
    2 * unitDistNum s = (s.offDiag.filter fun p => dist p.1 p.2 = 1).card := by
  classical
  let U := s.sym2.filter fun p => dist p.out.1 p.out.2 = 1
  let O := s.offDiag.filter fun p => dist p.1 p.2 = 1
  let toSym : X × X → Sym2 X := fun x => s(x.1, x.2)
  have hmap : ∀ x ∈ O, toSym x ∈ U := by
    intro ⟨a, b⟩ hab
    simp only [O, mem_filter, mem_offDiag] at hab
    simp only [U, toSym, mem_filter, Finset.mem_sym2_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> [exact hab.1.1; exact hab.1.2.1]
    · rw [dist_out_sym2_eq]
      exact hab.2
  have hfiber : ∀ u ∈ U, (O.filter fun x => toSym x = u).card = 2 := by
    intro u hu
    induction u using Sym2.ind with
    | _ a b =>
      simp only [U, mem_filter, Finset.mem_sym2_iff, dist_out_sym2_eq] at hu
      have ha : a ∈ s := hu.1 a (by simp)
      have hb : b ∈ s := hu.1 b (by simp)
      have hab : a ≠ b := by
        intro h
        subst h
        simp only [dist_self] at hu
        norm_num at hu
      have hset : O.filter (fun x => toSym x = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [O, toSym, mem_filter, mem_offDiag, Sym2.eq_iff, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨ha, hb, hab⟩, hu.2⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hb, ha, hab.symm⟩, by rw [dist_comm]; exact hu.2⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro heq
      exact hab (congrArg Prod.fst heq)
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  have hcalc : ∑ u ∈ U, (O.filter fun x => toSym x = u).card = ∑ _u ∈ U, 2 :=
    Finset.sum_congr rfl hfiber
  rw [hsum, hcalc, Finset.sum_const, smul_eq_mul]
  change 2 * U.card = U.card * 2
  ring

/-- Universal upper bound: `unitDistNum s ≤ s.card.choose 2`. -/
theorem unitDistNum_le_choose_two {X : Type*} [PseudoMetricSpace X] (s : Finset X) :
    unitDistNum s ≤ s.card.choose 2 := by
  classical
  have h2 := two_mul_unitDistNum_eq_card_offDiag s
  have hle : (s.offDiag.filter fun p => dist p.1 p.2 = 1).card ≤ s.offDiag.card :=
    Finset.card_filter_le _ _
  have hoff : s.offDiag.card = s.card * s.card - s.card := Finset.offDiag_card s
  have hchoose : 2 * s.card.choose 2 = s.card * (s.card - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ s.card * (s.card - 1) := Nat.even_mul_pred_self s.card |>.two_dvd
    exact Nat.mul_div_cancel' heven
  have hsub : s.card * (s.card - 1) = s.card * s.card - s.card := by
    cases h : s.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_one_sub_one]
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  omega

/-- For every fixed `d, n`, the set of attained unit-distance counts is bounded above by `n.choose 2`. -/
lemma bddAbove_unitDistNum (d n : ℕ) :
    BddAbove (Set.range fun s : Finset (EuclideanSpace ℝ (Fin d)) =>
      ⨆ (_ : s.card = n), unitDistNum s) := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  dsimp only
  by_cases hs : s.card = n
  · rw [ciSup_pos hs]
    simpa [hs] using unitDistNum_le_choose_two s
  · rw [ciSup_neg hs]
    simp

/-- Any concrete `n`-point configuration `s` in `ℝ^d` witnesses `unitDistNum s ≤ f d n`. -/
theorem unitDistNum_le_f {d n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : s.card = n) :
    unitDistNum s ≤ f d n := by
  unfold f
  have h1 : unitDistNum s = ⨆ (_ : s.card = n), unitDistNum s :=
    (ciSup_pos (f := fun _ : s.card = n => unitDistNum s) hs).symm
  rw [h1]
  exact le_ciSup (bddAbove_unitDistNum d n) s

/-- Universal upper bound on `f d n`: `f d n ≤ n.choose 2`. -/
theorem f_le_choose_two (d n : ℕ) : f d n ≤ n.choose 2 := by
  unfold f
  refine ciSup_le fun s => ?_
  by_cases hs : s.card = n
  · rw [ciSup_pos hs]
    simpa [hs] using unitDistNum_le_choose_two s
  · rw [ciSup_neg hs]
    simp

/-! ## Section 3: Rational-Parametrized Orthogonal Circles & Lenz Construction (`d ≥ 4`) -/

/-- First rational coordinate on the circle of radius `1 / √2`: `(1 / √2) * (1 - t^2) / (1 + t^2)`. -/
noncomputable def circleX (t : ℕ) : ℝ :=
  (1 - (t : ℝ) ^ 2) / (Real.sqrt 2 * (1 + (t : ℝ) ^ 2))

/-- Second rational coordinate on the circle of radius `1 / √2`: `(1 / √2) * (2t) / (1 + t^2)`. -/
noncomputable def circleY (t : ℕ) : ℝ :=
  (2 * (t : ℝ)) / (Real.sqrt 2 * (1 + (t : ℝ) ^ 2))

/-- Exact squared-radius identity: `circleX t ^ 2 + circleY t ^ 2 = 1 / 2`. -/
lemma circleX_sq_add_circleY_sq (t : ℕ) :
    circleX t ^ 2 + circleY t ^ 2 = 1 / 2 := by
  unfold circleX circleY
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hden : 1 + (t : ℝ) ^ 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hsq2]
  ring

/-- `circleX` is strictly injective on `ℕ`. -/
lemma circleX_injective : Function.Injective circleX := by
  intro t1 t2 h
  unfold circleX at h
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hden1 : 1 + (t1 : ℝ) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (t2 : ℝ) ^ 2 ≠ 0 := by positivity
  have hcross : (1 - (t1 : ℝ) ^ 2) * (Real.sqrt 2 * (1 + (t2 : ℝ) ^ 2)) =
      (1 - (t2 : ℝ) ^ 2) * (Real.sqrt 2 * (1 + (t1 : ℝ) ^ 2)) := by
    have := (div_eq_div_iff (mul_ne_zero hsqrt hden1) (mul_ne_zero hsqrt hden2)).mp h
    exact this
  have hsq : (t1 : ℝ) ^ 2 = (t2 : ℝ) ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hreal : (t1 : ℝ) = (t2 : ℝ) := by
    have h1 : (0 : ℝ) ≤ t1 := Nat.cast_nonneg t1
    have h2 : (0 : ℝ) ≤ t2 := Nat.cast_nonneg t2
    nlinarith
  exact Nat.cast_injective hreal

/-- Point placed on the `k`-th orthogonal circle (`2k, 2k+1` coordinates) at rational parameter `t`. -/
noncomputable def lenzPoint (d : ℕ) (k : Fin (d / 2)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d =>
    if i.val = 2 * k.val then circleX t
    else if i.val = 2 * k.val + 1 then circleY t
    else 0

/-- Exact squared norm of a single `lenzPoint` equals `1 / 2`. -/
lemma lenzPoint_sum_sq (d : ℕ) (k : Fin (d / 2)) (t : ℕ) :
    ∑ i : Fin d, (lenzPoint d k t i) ^ 2 = 1 / 2 := by
  have h2k : 2 * k.val < d := by omega
  have h2k1 : 2 * k.val + 1 < d := by omega
  let i0 : Fin d := ⟨2 * k.val, h2k⟩
  let i1 : Fin d := ⟨2 * k.val + 1, h2k1⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp only [i0, i1] at this
    omega
  have hzero : ∀ i : Fin d, i ∉ ({i0, i1} : Finset (Fin d)) → (lenzPoint d k t i) ^ 2 = 0 := by
    intro i hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    have h1 : i.val ≠ 2 * k.val := fun hv => hi.1 (Fin.ext hv)
    have h2 : i.val ≠ 2 * k.val + 1 := fun hv => hi.2 (Fin.ext hv)
    simp [lenzPoint, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) (fun i _ hi => hzero i hi)]
  rw [Finset.sum_pair hne]
  have hv0 : lenzPoint d k t i0 = circleX t := by simp [lenzPoint, i0]
  have hv1 : lenzPoint d k t i1 = circleY t := by
    simp [lenzPoint, i1]
  rw [hv0, hv1]
  exact circleX_sq_add_circleY_sq t

/-- Points from distinct orthogonal circles have disjoint coordinate supports, hence inner product `0`
and exact Euclidean distance `1`. -/
theorem lenz_orthogonal_circles_dist_one {d : ℕ} {k1 k2 : Fin (d / 2)} (hk : k1 ≠ k2) (t1 t2 : ℕ) :
    dist (lenzPoint d k1 t1) (lenzPoint d k2 t2) = 1 := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (lenzPoint d k1 t1 i) (lenzPoint d k2 t2 i) ^ 2 = 1 := by
    have hterm : ∀ i : Fin d,
        dist (lenzPoint d k1 t1 i) (lenzPoint d k2 t2 i) ^ 2 =
          (lenzPoint d k1 t1 i) ^ 2 + (lenzPoint d k2 t2 i) ^ 2 := by
      intro i
      rw [Real.dist_eq, sq_abs]
      have hprod : lenzPoint d k1 t1 i * lenzPoint d k2 t2 i = 0 := by
        have hne_val : k1.val ≠ k2.val := fun hv => hk (Fin.ext hv)
        by_cases h1 : i.val = 2 * k1.val
        · have h2a : i.val ≠ 2 * k2.val := by omega
          have h2b : i.val ≠ 2 * k2.val + 1 := by omega
          simp [lenzPoint, h2a, h2b]
        · by_cases h1b : i.val = 2 * k1.val + 1
          · have h2a : i.val ≠ 2 * k2.val := by omega
            have h2b : i.val ≠ 2 * k2.val + 1 := by omega
            simp [lenzPoint, h2a, h2b]
          · simp [lenzPoint, h1, h1b]
      nlinarith
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, lenzPoint_sum_sq, lenzPoint_sum_sq]
    norm_num
  rw [hsum, Real.sqrt_one]

/-- `(k, t) ↦ lenzPoint d k t` is globally injective across all orthogonal circles and parameters. -/
lemma lenzPoint_injective (d : ℕ) :
    Function.Injective (fun p : Fin (d / 2) × ℕ => lenzPoint d p.1 p.2) := by
  rintro ⟨k1, t1⟩ ⟨k2, t2⟩ heq
  by_cases hk : k1 = k2
  · subst hk
    have h2k : 2 * k1.val < d := by omega
    have hcoord : lenzPoint d k1 t1 ⟨2 * k1.val, h2k⟩ = lenzPoint d k1 t2 ⟨2 * k1.val, h2k⟩ :=
      congrFun (congrArg WithLp.ofLp heq) ⟨2 * k1.val, h2k⟩
    simp only [lenzPoint, WithLp.ofLp_toLp, ↓reduceIte] at hcoord
    exact Prod.ext rfl (circleX_injective hcoord)
  · exfalso
    dsimp only at heq
    have hdist := lenz_orthogonal_circles_dist_one hk t1 t2
    rw [heq, dist_self] at hdist
    norm_num at hdist

/-! ## Section 4: Balanced `p`-Partite Turán Identity & Verbatim Closure of Lenz's Bound -/

/-- Exact Turán identity for distributing `n` points evenly across `p ≥ 1` parts (`i ↦ i % p`):
the number of ordered cross-part pairs `(i, j) ∈ Fin n × Fin n` with `i % p ≠ j % p` is
`n^2 - ∑ k : Fin p, c_k^2 ≥ ((p - 1) / p) * n^2 - p / 4`. -/
theorem lenz_balanced_multipartite_pairs (p n : ℕ) (hp : 0 < p) :
    let crossPairs : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n)).offDiag.filter fun ij => ij.1.val % p ≠ ij.2.val % p
    ((p : ℝ) - 1) / p * (n : ℝ) ^ 2 - (p : ℝ) / 4 ≤ (crossPairs.card : ℝ) := by
  intro crossPairs
  let part (k : Fin p) : Finset (Fin n) := Finset.univ.filter fun i => i.val % p = k.val
  -- Step 1: Total ordered pairs `n^2 = crossPairs.card + ∑ k, (part k).card ^ 2`
  have hpart_same :
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun ij => ij.1.val % p = ij.2.val % p) =
      (Finset.univ : Finset (Fin p)).biUnion (fun k => part k ×ˢ part k) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_biUnion, part]
    constructor
    · intro h
      exact ⟨⟨i.val % p, Nat.mod_lt _ hp⟩, rfl, h.symm⟩
    · rintro ⟨k, hk1, hk2⟩
      omega
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin p)) : Set (Fin p))
      (fun k => part k ×ˢ part k) := by
    intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_product, mem_filter, mem_univ, true_and, part] at h1 h2
    exact hne (Fin.ext (by omega))
  have hsame_card :
      (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun ij => ij.1.val % p = ij.2.val % p)).card =
      ∑ k : Fin p, (part k).card ^ 2 := by
    rw [hpart_same, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_product, sq]
  have hcross_eq :
      crossPairs =
        ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          (fun ij => ij.1.val % p ≠ ij.2.val % p) := by
    ext ⟨i, j⟩
    simp only [crossPairs, mem_filter, mem_offDiag, mem_product, mem_univ, true_and]
    constructor
    · rintro ⟨_, hne⟩; exact hne
    · intro hne
      exact ⟨fun heq => hne (by rw [heq]), hne⟩
  have hsplit : crossPairs.card + ∑ k : Fin p, (part k).card ^ 2 = n ^ 2 := by
    rw [hcross_eq, ← hsame_card]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))
      (p := fun ij : Fin n × Fin n => ij.1.val % p = ij.2.val % p)
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at htot
    simp only [ne_eq]
    rw [sq]
    omega
  -- Step 2: Exact size of each part `part k`: `q + 1` if `k < r`, else `q` (where `n = p * q + r`).
  set q := n / p
  set r := n % p
  have hr_lt : r < p := Nat.mod_lt n hp
  have hdiv_mod : p * q + r = n := Nat.div_add_mod n p
  have hpart_card : ∀ k : Fin p, (part k).card = if k.val < r then q + 1 else q := by
    intro k
    let m := if k.val < r then q + 1 else q
    let emb : Fin m ↪ Fin n :=
      ⟨fun j => ⟨j.val * p + k.val, by
          have hj : j.val < m := j.isLt
          have hkl : k.val < p := k.isLt
          by_cases hk : k.val < r
          · simp only [m, if_pos hk] at hj
            have : j.val ≤ q := by omega
            nlinarith [hdiv_mod]
          · simp only [m, if_neg hk] at hj
            have : j.val + 1 ≤ q := by omega
            nlinarith [hdiv_mod]⟩,
        fun j1 j2 heq => by
          have hv : j1.val * p + k.val = j2.val * p + k.val := congrArg Fin.val heq
          have : j1.val * p = j2.val * p := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp this)⟩
    have himg : (Finset.univ : Finset (Fin m)).map emb = part k := by
      ext i
      simp only [mem_map, mem_univ, true_and, part, mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        change (j.val * p + k.val) % p = k.val
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      · intro hi
        have hlt_m : i.val / p < m := by
          have hi_eq : p * (i.val / p) + k.val = i.val := by
            have := Nat.div_add_mod i.val p
            omega
          have hi_lt : i.val < n := i.isLt
          by_cases hk : k.val < r
          · simp only [m, if_pos hk]
            by_contra hge
            have : q + 1 ≤ i.val / p := by omega
            nlinarith
          · simp only [m, if_neg hk]
            by_contra hge
            have : q ≤ i.val / p := by omega
            nlinarith
        refine ⟨⟨i.val / p, hlt_m⟩, Fin.ext ?_⟩
        change (i.val / p) * p + k.val = i.val
        have := Nat.div_add_mod i.val p
        linarith
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  -- Step 3: Exact sum of squares `∑ k, (part k)^2 = r * (q + 1)^2 + (p - r) * q^2`
  have hsum_sq : ∑ k : Fin p, (part k).card ^ 2 = r * (q + 1) ^ 2 + (p - r) * q ^ 2 := by
    have hrewrite : ∑ k : Fin p, (part k).card ^ 2 =
        ∑ k : Fin p, (if k.val < r then (q + 1) ^ 2 else q ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpart_card k]
      split_ifs <;> rfl
    rw [hrewrite, Finset.sum_ite]
    have hlt_card : (Finset.univ.filter fun k : Fin p => k.val < r).card = r := by
      let emb : Fin r ↪ Fin p := ⟨fun j => ⟨j.val, lt_trans j.isLt hr_lt⟩,
        fun j1 j2 h => Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)⟩
      have heq : (Finset.univ : Finset (Fin r)).map emb =
          Finset.univ.filter fun k : Fin p => k.val < r := by
        ext k
        simp only [mem_map, mem_univ, true_and, mem_filter]
        constructor
        · rintro ⟨j, rfl⟩; exact j.isLt
        · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
      rw [← heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hge_card : (Finset.univ.filter fun k : Fin p => ¬ k.val < r).card = p - r := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin p))) (p := fun k : Fin p => k.val < r)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      omega
    simp only [Finset.sum_const, smul_eq_mul, hlt_card, hge_card]
  -- Step 4: Exact algebraic identity & AM-GM `4 * r * (p - r) ≤ p^2`
  have hp_rpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hsplit_r : (crossPairs.card : ℝ) + ((∑ k : Fin p, (part k).card ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast hsplit
  have hsum_sq_r : ((∑ k : Fin p, (part k).card ^ 2 : ℕ) : ℝ) =
      (r : ℝ) * ((q : ℝ) + 1) ^ 2 + ((p : ℝ) - (r : ℝ)) * (q : ℝ) ^ 2 := by
    rw [hsum_sq]
    have hr_le : r ≤ p := le_of_lt hr_lt
    push_cast [Nat.cast_sub hr_le]
    ring
  have hdiv_r : (p : ℝ) * (q : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv_mod
  have hident : (p : ℝ) * ((r : ℝ) * ((q : ℝ) + 1) ^ 2 + ((p : ℝ) - (r : ℝ)) * (q : ℝ) ^ 2) =
      (n : ℝ) ^ 2 + (r : ℝ) * ((p : ℝ) - (r : ℝ)) := by
    rw [← hdiv_r]
    ring
  have hamgm : 4 * ((r : ℝ) * ((p : ℝ) - (r : ℝ))) ≤ (p : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - 2 * (r : ℝ))]
  -- Combine: `p * crossPairs = (p - 1) * n^2 - r * (p - r) ≥ (p - 1) * n^2 - p^2 / 4`
  have hmul : ((p : ℝ) - 1) * (n : ℝ) ^ 2 - (p : ℝ) ^ 2 / 4 ≤ (p : ℝ) * (crossPairs.card : ℝ) := by
    nlinarith
  have hdiv_ineq : (((p : ℝ) - 1) * (n : ℝ) ^ 2 - (p : ℝ) ^ 2 / 4) / (p : ℝ) ≤ (crossPairs.card : ℝ) :=
    (div_le_iff₀ hp_rpos).mpr (by linarith)
  have hsimp : (((p : ℝ) - 1) * (n : ℝ) ^ 2 - (p : ℝ) ^ 2 / 4) / (p : ℝ) =
      ((p : ℝ) - 1) / (p : ℝ) * (n : ℝ) ^ 2 - (p : ℝ) / 4 := by
    field_simp
  linarith

/-- Concrete Lenz `n`-point configuration in `ℝ^d` (`d ≥ 4`). -/
noncomputable def lenzConfig (d n : ℕ) (hd : 4 ≤ d) : Finset (EuclideanSpace ℝ (Fin d)) :=
  have hp : 0 < d / 2 := by omega
  let emb : Fin n ↪ EuclideanSpace ℝ (Fin d) :=
    ⟨fun i => lenzPoint d ⟨i.val % (d / 2), Nat.mod_lt _ hp⟩ (i.val / (d / 2)),
      fun i1 i2 heq => by
        dsimp only at heq
        have hp_eq := lenzPoint_injective d
          (a₁ := (⟨i1.val % (d / 2), Nat.mod_lt _ hp⟩, i1.val / (d / 2)))
          (a₂ := (⟨i2.val % (d / 2), Nat.mod_lt _ hp⟩, i2.val / (d / 2))) heq
        have hmod : i1.val % (d / 2) = i2.val % (d / 2) := congrArg (fun x => x.1.val) hp_eq
        have hdiv : i1.val / (d / 2) = i2.val / (d / 2) := congrArg Prod.snd hp_eq
        have h1 := Nat.div_add_mod i1.val (d / 2)
        have h2 := Nat.div_add_mod i2.val (d / 2)
        rw [hmod, hdiv] at h1
        exact Fin.ext (by linarith)⟩
  (Finset.univ : Finset (Fin n)).map emb

/-- Exact explicit Lenz bound: for every `d ≥ 4` and every `n : ℕ`,
`((d/2 - 1) / (2 * (d/2))) * n^2 - (d/2) / 8 ≤ f d n`. -/
theorem erdos_1085_lower_d4_lenz_explicit {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    ((d / 2 - 1 : ℕ) : ℝ) / (2 * ((d / 2 : ℕ) : ℝ)) * (n : ℝ) ^ 2 - ((d / 2 : ℕ) : ℝ) / 8 ≤
      (f d n : ℝ) := by
  set p := d / 2
  have hp : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  let emb : Fin n ↪ EuclideanSpace ℝ (Fin d) :=
    ⟨fun i => lenzPoint d ⟨i.val % p, Nat.mod_lt _ hp⟩ (i.val / p),
      fun i1 i2 heq => by
        dsimp only at heq
        have hp_eq := lenzPoint_injective d
          (a₁ := (⟨i1.val % p, Nat.mod_lt _ hp⟩, i1.val / p))
          (a₂ := (⟨i2.val % p, Nat.mod_lt _ hp⟩, i2.val / p)) heq
        have hmod : i1.val % p = i2.val % p := congrArg (fun x => x.1.val) hp_eq
        have hdiv : i1.val / p = i2.val / p := congrArg Prod.snd hp_eq
        have h1 := Nat.div_add_mod i1.val p
        have h2 := Nat.div_add_mod i2.val p
        rw [hmod, hdiv] at h1
        exact Fin.ext (by linarith)⟩
  let s : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.univ : Finset (Fin n)).map emb
  have hscard : s.card = n := by simp [s]
  -- Every cross-part ordered pair maps injectively into unit-distance ordered pairs of `s`
  let crossPairs : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n)).offDiag.filter fun ij => ij.1.val % p ≠ ij.2.val % p
  let mapPair : Fin n × Fin n ↪ EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    ⟨fun ij => (emb ij.1, emb ij.2),
      fun a b h => Prod.ext (emb.injective (congrArg Prod.fst h))
        (emb.injective (congrArg Prod.snd h))⟩
  have hsub : crossPairs.map mapPair ⊆ s.offDiag.filter fun xy => dist xy.1 xy.2 = 1 := by
    intro xy hxy
    rcases mem_map.mp hxy with ⟨⟨i, j⟩, hij, rfl⟩
    simp only [crossPairs, mem_filter, mem_offDiag, mem_univ, true_and] at hij
    simp only [mem_filter, mem_offDiag, mapPair]
    refine ⟨⟨Finset.mem_map_of_mem emb (mem_univ i), Finset.mem_map_of_mem emb (mem_univ j),
      fun h => hij.1 (emb.injective h)⟩, ?_⟩
    have hkne : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ≠ ⟨j.val % p, Nat.mod_lt _ hp⟩ :=
      fun h => hij.2 (congrArg Fin.val h)
    exact lenz_orthogonal_circles_dist_one hkne (i.val / p) (j.val / p)
  have hcard_le : crossPairs.card ≤ 2 * unitDistNum s := by
    rw [two_mul_unitDistNum_eq_card_offDiag s]
    calc
      crossPairs.card = (crossPairs.map mapPair).card := (Finset.card_map _).symm
      _ ≤ (s.offDiag.filter fun xy => dist xy.1 xy.2 = 1).card := Finset.card_le_card hsub
  have hf_ge : unitDistNum s ≤ f d n := unitDistNum_le_f s hscard
  have hpairs := lenz_balanced_multipartite_pairs p n hp
  have h2f : (crossPairs.card : ℝ) ≤ 2 * (f d n : ℝ) := by
    have : crossPairs.card ≤ 2 * f d n := le_trans hcard_le (Nat.mul_le_mul_left 2 hf_ge)
    exact_mod_cast this
  have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hp_cast]
  have hdiv2 : ((p : ℝ) - 1) / (2 * (p : ℝ)) * (n : ℝ) ^ 2 - (p : ℝ) / 8 =
      (((p : ℝ) - 1) / (p : ℝ) * (n : ℝ) ^ 2 - (p : ℝ) / 4) / 2 := by ring
  linarith

/-- **Verbatim Closure (`erdos_1085.variants.lower_d4_lenz`):**
Lenz showed that for $d \ge 4$, $f_d(n) \ge \frac{p - 1}{2p} n^2 - C$ where $p = \lfloor d / 2 \rfloor$. -/
theorem erdos_1085_lower_d4_lenz {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, ((d / 2 - 1 : ℕ) : ℝ) / (2 * ((d / 2 : ℕ) : ℝ)) * (n : ℝ) ^ 2 - C ≤
      (f d n : ℝ) :=
  ⟨((d / 2 : ℕ) : ℝ) / 8, fun n => erdos_1085_lower_d4_lenz_explicit hd n⟩

/-! ## Section 5: Exact 1-Dimensional Formula `f 1 n = n - 1` (`n ≥ 1`) -/

/-- Exact 1D upper bound: any `n`-point subset of `ℝ^1` determines at most `n - 1` unit-distance
pairs (for `n ≥ 1`), because for each point `x`, at most one strictly larger point equals `x + 1`
and the maximum point has none. -/
theorem unitDistNum_d1_le (s : Finset (EuclideanSpace ℝ (Fin 1))) (hs : s.Nonempty) :
    unitDistNum s ≤ s.card - 1 := by
  classical
  -- Map each point to its real coordinate `x 0`; unit distance in `ℝ^1` is `|x 0 - y 0| = 1`.
  have hdist1 : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y = |x 0 - y 0| := by
    intro x y
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  -- Count ordered pairs `(x, y)` with `x 0 + 1 = y 0`: each `x ∈ s` has at most 1 partner,
  -- and the maximum element `x_max` of `s` has no partner in `s`.
  let ltPairs := s.offDiag.filter fun p => p.1 0 + 1 = p.2 0
  let gtPairs := s.offDiag.filter fun p => p.2 0 + 1 = p.1 0
  have hunit_eq : (s.offDiag.filter fun p => dist p.1 p.2 = 1) = ltPairs ∪ gtPairs := by
    ext ⟨x, y⟩
    simp only [ltPairs, gtPairs, mem_filter, mem_union, mem_offDiag, hdist1]
    constructor
    · rintro ⟨hxy, habs⟩
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h | h
      · exact Or.inr ⟨hxy, by linarith⟩
      · exact Or.inl ⟨hxy, by linarith⟩
    · rintro (⟨hxy, h⟩ | ⟨hxy, h⟩)
      · refine ⟨hxy, ?_⟩
        have h1 : x 0 - y 0 = -1 := by linarith
        rw [h1]; norm_num
      · refine ⟨hxy, ?_⟩
        have h1 : x 0 - y 0 = 1 := by linarith
        rw [h1]; norm_num
  have hdisj : Disjoint ltPairs gtPairs := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [ltPairs, gtPairs, mem_filter] at h1 h2
    linarith
  have hswap : gtPairs.card = ltPairs.card := by
    let sw : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↪
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      ⟨Prod.swap, Prod.swap_injective⟩
    have himg : ltPairs.map sw = gtPairs := by
      ext ⟨x, y⟩
      simp only [mem_map, ltPairs, gtPairs, mem_filter, mem_offDiag, sw]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb, hne⟩, heq⟩, hsw⟩
        rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
        exact ⟨⟨hb, ha, hne.symm⟩, heq⟩
      · rintro ⟨⟨hx, hy, hne⟩, heq⟩
        exact ⟨(y, x), ⟨⟨hy, hx, hne.symm⟩, heq⟩, rfl⟩
    rw [← himg, Finset.card_map]
  -- Pick `xmax ∈ s` maximizing `x 0`
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := Finset.exists_max_image s (fun x => x 0) hs
  have hfst_inj : Set.InjOn Prod.fst
      (ltPairs : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    simp only [mem_coe, ltPairs, mem_filter] at h1 h2
    simp only at heq
    subst heq
    have hy : y1 = y2 := by
      ext i
      fin_cases i
      change y1 0 = y2 0
      linarith [h1.2, h2.2]
    rw [hy]
  have hfst_sub : ltPairs.image Prod.fst ⊆ s.erase xmax := by
    intro x hx
    rcases mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [ltPairs, mem_filter, mem_offDiag] at hab
    refine Finset.mem_erase.mpr ⟨?_, hab.1.1⟩
    intro heq
    subst heq
    have hle := hxmax_max b hab.1.2.1
    linarith [hab.2]
  have hlt_le : ltPairs.card ≤ s.card - 1 := by
    calc
      ltPairs.card = (ltPairs.image Prod.fst).card := (Finset.card_image_of_injOn hfst_inj).symm
      _ ≤ (s.erase xmax).card := Finset.card_le_card hfst_sub
      _ = s.card - 1 := Finset.card_erase_of_mem hxmax_mem
  have h2 := two_mul_unitDistNum_eq_card_offDiag s
  rw [hunit_eq, Finset.card_union_of_disjoint hdisj, hswap] at h2
  omega

/-- Exact 1D formula: `f 1 n = n - 1` for every `n ≥ 1`. -/
theorem erdos_1085_d1_exact {n : ℕ} (hn : 1 ≤ n) : f 1 n = n - 1 := by
  apply le_antisymm
  · unfold f
    refine ciSup_le fun s => ?_
    by_cases hs : s.card = n
    · rw [ciSup_pos hs]
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      simpa [hs] using unitDistNum_d1_le s hne
    · rw [ciSup_neg hs]
      simp
  · -- Lower bound: integers `{0, 1, ..., n - 1}` in `ℝ^1` have `n - 1` consecutive unit pairs
    let pt : Fin n ↪ EuclideanSpace ℝ (Fin 1) :=
      ⟨fun i => WithLp.toLp 2 (fun _ => (i.val : ℝ)),
        fun i j heq => by
          have h := congrFun (congrArg WithLp.ofLp heq) 0
          exact Fin.ext (Nat.cast_injective h)⟩
    let s : Finset (EuclideanSpace ℝ (Fin 1)) := Finset.univ.map pt
    have hscard : s.card = n := by simp [s]
    have hdist1 : ∀ i j : Fin n, dist (pt i) (pt j) = |(i.val : ℝ) - (j.val : ℝ)| := by
      intro i j
      rw [EuclideanSpace.dist_eq]
      have h0 : dist ((pt i) 0) ((pt j) 0) = |(i.val : ℝ) - (j.val : ℝ)| := by
        rw [Real.dist_eq]; rfl
      simp [h0, Real.sqrt_sq_eq_abs]
    let step : Fin (n - 1) ↪ Sym2 (EuclideanSpace ℝ (Fin 1)) :=
      ⟨fun k => s(pt ⟨k.val, by omega⟩, pt ⟨k.val + 1, by omega⟩),
        fun k1 k2 heq => by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hv := congrArg Fin.val (pt.injective h1)
            exact Fin.ext hv
          · have ha := congrArg Fin.val (pt.injective h1)
            have hb := congrArg Fin.val (pt.injective h2)
            simp only at ha hb
            omega⟩
    have hsub : (Finset.univ : Finset (Fin (n - 1))).map step ⊆
        s.sym2.filter fun p => dist p.out.1 p.out.2 = 1 := by
      intro p hp
      rcases mem_map.mp hp with ⟨k, _, rfl⟩
      simp only [mem_filter, Finset.mem_sym2_iff]
      refine ⟨?_, ?_⟩
      · intro z hz
        change z ∈ s(pt ⟨k.val, by omega⟩, pt ⟨k.val + 1, by omega⟩) at hz
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_map_of_mem pt (mem_univ _)
        · exact Finset.mem_map_of_mem pt (mem_univ _)
      · change dist (s(pt ⟨k.val, by omega⟩, pt ⟨k.val + 1, by omega⟩)).out.1
            (s(pt ⟨k.val, by omega⟩, pt ⟨k.val + 1, by omega⟩)).out.2 = 1
        rw [dist_out_sym2_eq, hdist1]
        push_cast
        have h1 : (k.val : ℝ) - ((k.val : ℝ) + 1) = -1 := by ring
        rw [h1]
        norm_num
    have hge : n - 1 ≤ unitDistNum s := by
      calc
        n - 1 = ((Finset.univ : Finset (Fin (n - 1))).map step).card := by simp
        _ ≤ unitDistNum s := Finset.card_le_card hsub
    exact le_trans hge (unitDistNum_le_f s hscard)

/-! ## Section 6: Kernel Axiom Audit -/

#print axioms two_mul_unitDistNum_eq_card_offDiag
#print axioms unitDistNum_le_choose_two
#print axioms unitDistNum_le_f
#print axioms f_le_choose_two
#print axioms lenz_orthogonal_circles_dist_one
#print axioms lenz_balanced_multipartite_pairs
#print axioms erdos_1085_lower_d4_lenz_explicit
#print axioms erdos_1085_lower_d4_lenz
#print axioms unitDistNum_d1_le
#print axioms erdos_1085_d1_exact

end Wave18.Erdos1085LenzUnitDistanceLowerBound
