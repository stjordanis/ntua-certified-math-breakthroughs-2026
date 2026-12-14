/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
Authors: Wave-12 Pure-Lean 4.33.1 Miner F (Autonomous Formalization)
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option linter.style.longLine false

/-!
# Uniqueness of Minimum-Surface Integral Boxes (`arXiv:2602.02349`)

## Statement & Literature Status
Formalizes verbatim the definitions and structural uniqueness results for the open problem in
`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean` (Dec 12, 2026 Formal Conjectures
delta; posed by J. Rotgé and G. Tenenbaum, *On integral boxes of minimal surface*,
[arXiv:2602.02349](https://arxiv.org/abs/2602.02349)):

> For every positive integer volume $n \ge 1$ and dimension $k \ge 2$, is the sorted tuple of
> positive integer edge lengths $(d_1 \le \dots \le d_k)$ with $\prod_{i=1}^k d_i = n$ minimizing
> the half-surface area $\sum_{i=1}^k \prod_{j \ne i} d_j$ unique?

The general conjecture for all $(n, k)$ with $k \ge 3$ remains **open** (Rotgé & Tenenbaum proved
dimension $k = 2$ and verified $3 \le k \le 5, n \le 10^8$ numerically).

## Main Machine-Checked Results (Zero `sorry`, Zero `native_decide`)
1. **`exists_minimizer`:** Existence of a minimum-surface integral box for all $n \ge 1, k \ge 1$.
2. **`minimizer_pair_sum_le`:** Master pairwise divisor-transfer optimality theorem: for ANY
   minimizer $d$ in ANY dimension $k$, any pair $i \ne j$, and any positive factorization
   $a \cdot b = d_i \cdot d_j$, we have $d_i + d_j \le a + b$.
3. **`minimum_surface_box_unique_dim2`:** Complete uniqueness for ALL $n \ge 1$ in dimension
   $k = 2$ (Rotgé–Tenenbaum Theorem 1).
4. **`minimum_surface_box_unique_prime_pow`:** Complete uniqueness for ALL prime powers
   $n = p^m$ ($p$ prime, $m \ge 0$) in EVERY dimension $k \ge 2$ (arbitrary $m$, including
   $m > k$, proved via discrete convexity of $p^e$ forcing balanced exponents $|e_i - e_j| \le 1$).
5. **`minimum_surface_box_unique_of_bigOmega_le_dim`:** Complete uniqueness for ALL $n \ge 1$
   and ALL dimensions $k \ge \Omega(n)$ (the total number of prime factors of $n$ counted with
   multiplicity) — proving every minimizer has all entries equal to $1$ or prime, uniquely fixed
   by the Fundamental Theorem of Arithmetic.
6. **`minimum_surface_box_unique_semiprime` & `minimum_surface_box_unique_of_lt_two_pow`:**
   Immediate unconditional corollaries covering ALL semiprimes $n = p q$ in every dimension
   $k \ge 2$ and ALL volumes $1 \le n < 2^{k+1}$ in every dimension $k \ge 2$.
-/

namespace Arxiv2602_02349IntegralBoxUniqueness

/-! ### 1. Verbatim `FormalConjectures/Arxiv/2602.02349` Definitions -/

/-- A finite domain containing every positive integer edge tuple of volume $n$. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface of a box is the sum of the products of all but one of its edges. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- Admissible edge tuples are positive, sorted, and have product exactly the given volume. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

/-- An admissible tuple minimizes the surface among every admissible tuple of the same volume. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

/-! ### 2. Permutation Invariance, Existence, and Pairwise Divisor-Swap Optimality -/

lemma edge_le_volume {n k : ℕ} (d : Fin k → ℕ)
    (hpos : ∀ i, 0 < d i) (hvol : ∏ i, d i = n) (i : Fin k) : d i ≤ n := by
  calc d i ≤ ∏ j, d j := Finset.single_le_prod' (fun j _ => hpos j) (Finset.mem_univ i)
    _ = n := hvol

/-- `halfSurfaceArea` is invariant under arbitrary coordinate permutations. -/
lemma halfSurfaceArea_comp_equiv {n k : ℕ} (d : SideTuple n k) (σ : Equiv.Perm (Fin k)) :
    halfSurfaceArea (d ∘ σ) = halfSurfaceArea d := by
  unfold halfSurfaceArea
  refine Fintype.sum_equiv σ (fun i => ∏ j ∈ Finset.univ.erase i, (d (σ j) : ℕ))
    (fun i => ∏ j ∈ Finset.univ.erase i, (d j : ℕ)) fun i => ?_
  refine Finset.prod_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, σ.apply_symm_apply j⟩
    exact (Finset.mem_erase.mp hj).1 (by rw [← h, σ.apply_symm_apply])
  · intro _ _; rfl

/-- Existence of an admissible tuple `(1, ..., 1, n)` for every `n ≥ 1, k ≥ 1`. -/
lemma exists_admissible {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ d : SideTuple n k, IsAdmissible d := by
  let last : Fin k := ⟨k - 1, by omega⟩
  let d : SideTuple n k := fun i =>
    if i = last then ⟨n, Nat.lt_succ_self n⟩ else ⟨1, by omega⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i
    dsimp only [d]
    split_ifs
    · exact hn
    · exact Nat.zero_lt_one
  · intro i j hij
    dsimp only [d]
    split_ifs with hi hj hj
    · exact le_rfl
    · exfalso
      have h1 : j.val ≤ k - 1 := by omega
      have h2 : i.val = k - 1 := congrArg Fin.val hi
      have h3 : j.val = k - 1 := le_antisymm h1 (h2 ▸ hij)
      exact hj (Fin.ext h3)
    · exact Fin.mk_le_mk.mpr hn
    · exact le_rfl
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast : (d last : ℕ) = n := by simp [d]
    have hrest : ∏ x ∈ Finset.univ.erase last, (d x : ℕ) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hne : x ≠ last := (Finset.mem_erase.mp hx).1
      simp [d, hne]
    rw [hlast, hrest, mul_one]

/-- Existence of a minimum-surface integral box for all `n ≥ 1, k ≥ 1`. -/
theorem exists_minimizer {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ d : SideTuple n k, IsMinimizer d := by
  classical
  let S : Finset (SideTuple n k) := Finset.univ.filter IsAdmissible
  obtain ⟨d₀, hd₀⟩ := exists_admissible hn hk
  have hSne : S.Nonempty := ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩⟩
  obtain ⟨d, hdS, hmin⟩ := S.exists_min_image halfSurfaceArea hSne
  exact ⟨d, (Finset.mem_filter.mp hdS).2, fun e he =>
    hmin e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩

/-- Exact algebraic identity comparing two tuples that agree outside `{i, j}` and have the same
product on `{i, j}`. -/
lemma halfSurfaceArea_pair_swap {n k : ℕ} (d d' : SideTuple n k) {i j : Fin k} (hij : i ≠ j)
    (hagree : ∀ r, r ≠ i → r ≠ j → d' r = d r)
    (hprod : (d' i : ℕ) * (d' j : ℕ) = (d i : ℕ) * (d j : ℕ)) :
    let P := ∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)
    halfSurfaceArea d' + ((d i : ℕ) + (d j : ℕ)) * P =
      halfSurfaceArea d + ((d' i : ℕ) + (d' j : ℕ)) * P := by
  intro P
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have herase_comm : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
    ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hP_eq : ∏ r ∈ (Finset.univ.erase i).erase j, (d' r : ℕ) = P := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [hagree r hri hrj]
  -- Split both sums over Finset.univ into i, j, and R = (univ.erase i).erase j.
  set R := (Finset.univ.erase i).erase j
  have hsplit : ∀ f : Fin k → ℕ, (∑ r : Fin k, f r) = f i + f j + ∑ r ∈ R, f r := fun f => by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, add_assoc]
  -- Evaluate the i-term and j-term for d and d'.
  have hdi : (∏ r ∈ Finset.univ.erase i, (d r : ℕ)) = (d j : ℕ) * P := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hdj : (∏ r ∈ Finset.univ.erase j, (d r : ℕ)) = (d i : ℕ) * P := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem, herase_comm]
  have hd'i : (∏ r ∈ Finset.univ.erase i, (d' r : ℕ)) = (d' j : ℕ) * P := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, hP_eq]
  have hd'j : (∏ r ∈ Finset.univ.erase j, (d' r : ℕ)) = (d' i : ℕ) * P := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem, herase_comm, hP_eq]
  -- Every r ∈ R has the EXACT same facet product in d and d'!
  have hR_eq : ∑ r ∈ R, (∏ s ∈ Finset.univ.erase r, (d' s : ℕ)) =
      ∑ r ∈ R, (∏ s ∈ Finset.univ.erase r, (d s : ℕ)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hi_r : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩
    have hj_r : j ∈ (Finset.univ.erase r).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hrj.symm, Finset.mem_univ j⟩⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ hi_r,
        ← Finset.mul_prod_erase ((Finset.univ.erase r).erase i) _ hj_r,
        ← Finset.mul_prod_erase (Finset.univ.erase r) (fun s => (d s : ℕ)) hi_r,
        ← Finset.mul_prod_erase ((Finset.univ.erase r).erase i) (fun s => (d s : ℕ)) hj_r,
        ← mul_assoc, ← mul_assoc, hprod]
    congr 1
    refine Finset.prod_congr rfl fun s hs => ?_
    have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
    have hsi : s ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    rw [hagree s hsi hsj]
  unfold halfSurfaceArea
  rw [hsplit (fun r => ∏ s ∈ Finset.univ.erase r, (d' s : ℕ)),
      hsplit (fun r => ∏ s ∈ Finset.univ.erase r, (d s : ℕ)),
      hdi, hdj, hd'i, hd'j, hR_eq]
  ring

/-- **Master Pairwise Divisor-Transfer Optimality Theorem:**
For EVERY minimizer `d : SideTuple n k`, every distinct pair `i ≠ j`, and every pair of positive
integers `a, b` with `a * b = d i * d j`, we must have `d i + d j ≤ a + b`. -/
theorem minimizer_pair_sum_le {n k : ℕ} {d : SideTuple n k} (hd : IsMinimizer d)
    {i j : Fin k} (hij : i ≠ j) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hprod : a * b = (d i : ℕ) * (d j : ℕ)) :
    (d i : ℕ) + (d j : ℕ) ≤ a + b := by
  rcases hd with ⟨⟨hpos, _, hvol⟩, hmin⟩
  have hP_pos : 0 < ∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ) :=
    Finset.prod_pos fun r _ => hpos r
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hvol_split : (d i : ℕ) * (d j : ℕ) * (∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)) = n := by
    calc (d i : ℕ) * (d j : ℕ) * ∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)
        = (d i : ℕ) * ((d j : ℕ) * ∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)) := mul_assoc _ _ _
      _ = (d i : ℕ) * ∏ r ∈ Finset.univ.erase i, (d r : ℕ) := by
          rw [Finset.mul_prod_erase (Finset.univ.erase i) (fun r => (d r : ℕ)) hj_mem]
      _ = ∏ r, (d r : ℕ) := Finset.mul_prod_erase Finset.univ (fun r => (d r : ℕ)) (Finset.mem_univ i)
      _ = n := hvol
  have ha_le : a ≤ n := by
    calc a ≤ a * b := Nat.le_mul_of_pos_right a hb
      _ ≤ a * b * (∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)) :=
          Nat.le_mul_of_pos_right _ hP_pos
      _ = (d i : ℕ) * (d j : ℕ) * (∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)) := by rw [hprod]
      _ = n := hvol_split
  have hb_le : b ≤ n := by
    calc b ≤ a * b := Nat.le_mul_of_pos_left b ha
      _ ≤ a * b * (∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)) :=
          Nat.le_mul_of_pos_right _ hP_pos
      _ = (d i : ℕ) * (d j : ℕ) * (∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)) := by rw [hprod]
      _ = n := hvol_split
  -- Build the swapped raw tuple d' and sort it using `Tuple.sort`.
  let d' : SideTuple n k := fun r =>
    if r = i then ⟨a, Nat.lt_succ_of_le ha_le⟩
    else if r = j then ⟨b, Nat.lt_succ_of_le hb_le⟩
    else d r
  have hd'_i : (d' i : ℕ) = a := by simp [d']
  have hd'_j : (d' j : ℕ) = b := by simp [d', hij.symm]
  have hd'_agree : ∀ r, r ≠ i → r ≠ j → d' r = d r := fun r hri hrj => by simp [d', hri, hrj]
  have hd'_pos : ∀ r, 0 < (d' r : ℕ) := fun r => by
    dsimp only [d']; split_ifs
    · exact ha
    · exact hb
    · exact hpos r
  have hd'_vol : ∏ r, (d' r : ℕ) = n := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, ← mul_assoc, hd'_i, hd'_j, hprod]
    have hP_eq : ∏ r ∈ (Finset.univ.erase i).erase j, (d' r : ℕ) =
        ∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [hd'_agree r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1]
    rw [hP_eq, hvol_split]
  let σ : Equiv.Perm (Fin k) := Tuple.sort d'
  let e : SideTuple n k := d' ∘ σ
  have he_adm : IsAdmissible e := by
    refine ⟨fun r => hd'_pos (σ r), Tuple.monotone_sort d', ?_⟩
    exact (Fintype.prod_equiv σ (fun r => (d' (σ r) : ℕ)) (fun r => (d' r : ℕ)) (fun _ => rfl)).trans hd'_vol
  have hle : halfSurfaceArea d ≤ halfSurfaceArea d' := by
    have h1 := hmin e he_adm
    rwa [halfSurfaceArea_comp_equiv d' σ] at h1
  have hswap := halfSurfaceArea_pair_swap d d' hij hd'_agree (by rw [hd'_i, hd'_j, hprod])
  rw [hd'_i, hd'_j] at hswap
  set P := ∏ r ∈ (Finset.univ.erase i).erase j, (d r : ℕ)
  have hmul : ((d i : ℕ) + (d j : ℕ)) * P ≤ (a + b) * P := by omega
  exact Nat.le_of_mul_le_mul_right hmul hP_pos

/-! ### 3. Complete Uniqueness in Dimension $k = 2$ (Rotgé–Tenenbaum Theorem 1) -/

/-- **Rotgé–Tenenbaum Theorem 1 (Dimension $k = 2$):**
For EVERY positive integer volume $n \ge 1$, the minimum-surface integral rectangle is unique. -/
theorem minimum_surface_box_unique_dim2 :
    ∀ n : ℕ, 1 ≤ n → ∃! d : SideTuple n 2, IsMinimizer d := by
  intro n hn
  obtain ⟨d, hd⟩ := exists_minimizer hn (by decide : 1 ≤ 2)
  refine ⟨d, hd, fun e he => ?_⟩
  have hS : halfSurfaceArea e = halfSurfaceArea d :=
    le_antisymm (he.2 d hd.1) (hd.2 e he.1)
  have hSd : halfSurfaceArea d = (d 1 : ℕ) + (d 0 : ℕ) := by
    unfold halfSurfaceArea
    rw [Fin.sum_univ_two]
    have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_singleton]
  have hSe : halfSurfaceArea e = (e 1 : ℕ) + (e 0 : ℕ) := by
    unfold halfSurfaceArea
    rw [Fin.sum_univ_two]
    have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_singleton]
  have hsum : (e 0 : ℕ) + (e 1 : ℕ) = (d 0 : ℕ) + (d 1 : ℕ) := by omega
  have hprod_d : (d 0 : ℕ) * (d 1 : ℕ) = n := by
    have hv := hd.1.2.2; rw [Fin.prod_univ_two] at hv; exact hv
  have hprod_e : (e 0 : ℕ) * (e 1 : ℕ) = n := by
    have hv := he.1.2.2; rw [Fin.prod_univ_two] at hv; exact hv
  have hd_le : (d 0 : ℕ) ≤ (d 1 : ℕ) := hd.1.2.1 (by decide : (0 : Fin 2) ≤ 1)
  have he_le : (e 0 : ℕ) ≤ (e 1 : ℕ) := he.1.2.1 (by decide : (0 : Fin 2) ≤ 1)
  -- Since (d0 + d1 = e0 + e1) and (d0 * d1 = e0 * e1) with d0 ≤ d1 and e0 ≤ e1, we get d0 = e0 and d1 = e1!
  have hquad : (((d 0 : ℕ) : ℤ) - ((e 0 : ℕ) : ℤ)) * (((d 0 : ℕ) : ℤ) - ((e 1 : ℕ) : ℤ)) = 0 := by
    have hs : ((e 0 : ℕ) : ℤ) + ((e 1 : ℕ) : ℤ) = ((d 0 : ℕ) : ℤ) + ((d 1 : ℕ) : ℤ) := by exact_mod_cast hsum
    have hp : ((e 0 : ℕ) : ℤ) * ((e 1 : ℕ) : ℤ) = ((d 0 : ℕ) : ℤ) * ((d 1 : ℕ) : ℤ) := by
      exact_mod_cast (hprod_e.trans hprod_d.symm)
    nlinarith
  have heq0 : (e 0 : ℕ) = (d 0 : ℕ) := by
    rcases mul_eq_zero.mp hquad with h | h <;> omega
  have heq1 : (e 1 : ℕ) = (d 1 : ℕ) := by omega
  ext i
  fin_cases i
  · exact heq0
  · exact heq1

/-! ### 4. Complete Uniqueness for ALL Prime Powers $n = p^m$ and ALL Dimensions $k \ge 2$ -/

/-- A monotone balanced tuple of natural numbers (`e j ≤ e i + 1`) with prescribed sum `m`
is uniquely determined by `k` and `m`. -/
lemma balanced_monotone_unique {k m : ℕ} (hk : 0 < k) (e₁ e₂ : Fin k → ℕ)
    (hm₁ : Monotone e₁) (hm₂ : Monotone e₂)
    (hb₁ : ∀ i j, e₁ j ≤ e₁ i + 1) (hb₂ : ∀ i j, e₂ j ≤ e₂ i + 1)
    (hs₁ : ∑ i, e₁ i = m) (hs₂ : ∑ i, e₂ i = m) : e₁ = e₂ := by
  -- Characterize any balanced monotone tuple explicitly in terms of m / k and m % k!
  have hchar : ∀ e : Fin k → ℕ, Monotone e → (∀ i j, e j ≤ e i + 1) → (∑ i, e i = m) →
      ∀ i : Fin k, e i = m / k + if k - m % k ≤ i.val then 1 else 0 := by
    intro e hm hb hs
    let q := e ⟨0, hk⟩
    have hge : ∀ i : Fin k, q ≤ e i := fun i => hm (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
    have hle : ∀ i : Fin k, e i ≤ q + 1 := fun i => hb ⟨0, hk⟩ i
    -- Let S = {i | e i = q + 1}. Every element of S is greater than every element outside S.
    let S : Finset (Fin k) := Finset.univ.filter fun i => e i = q + 1
    have hsum_eq : ∑ i : Fin k, e i = k * q + S.card := by
      have hdecomp : ∀ i : Fin k, e i = q + if e i = q + 1 then 1 else 0 := fun i => by
        have h1 := hge i; have h2 := hle i; split_ifs <;> omega
      have hsum1 : ∑ i : Fin k, e i = ∑ i : Fin k, (q + if e i = q + 1 then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => hdecomp i
      rw [hsum1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_boole]
      rfl
    have hScard_lt : S.card < k := by
      have h0_not : (⟨0, hk⟩ : Fin k) ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hsub : S ⊆ Finset.univ.erase ⟨0, hk⟩ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => h0_not (h ▸ hx), Finset.mem_univ x⟩
      calc S.card ≤ (Finset.univ.erase ⟨0, hk⟩).card := Finset.card_le_card hsub
        _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        _ < k := by omega
    have hq_eq : q = m / k := by
      have hkm : m = k * q + S.card := hs.symm.trans hsum_eq
      rw [hkm, Nat.mul_add_div hk, Nat.div_eq_of_lt hScard_lt, add_zero]
    have hScard_eq : S.card = m % k := by
      have hkm : m = k * q + S.card := hs.symm.trans hsum_eq
      rw [hkm, Nat.mul_add_mod, Nat.mod_eq_of_lt hScard_lt]
    -- Because e is monotone, S must equal {i : Fin k | k - S.card ≤ i.val}!
    let T : Finset (Fin k) := Finset.univ.filter fun i => k - S.card ≤ i.val
    have hT_card : T.card = S.card := by
      have hbij : T = (Finset.Ico (k - S.card) k).attach.image
          (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin k)) := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hi; exact ⟨i.val, ⟨hi, i.isLt⟩, rfl⟩
        · rintro ⟨v, ⟨hv1, _⟩, rfl⟩; exact hv1
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Nat.card_Ico]
      omega
    have hS_eq_T : S = T := by
      -- Since e is monotone, S is upward-closed; if any i ∈ S had i.val < k - S.card, then
      -- {j | i.val ≤ j.val} ⊆ S would have cardinality > S.card!
      have hsub : S ⊆ T := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        push Not at hlt
        have hup : Finset.univ.filter (fun j : Fin k => i.val ≤ j.val) ⊆ S := by
          intro j hj
          have hij : i ≤ j := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
          have hei : e i = q + 1 := (Finset.mem_filter.mp hi).2
          have h1 := hm hij
          have h2 := hle j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hup_card : (Finset.univ.filter (fun j : Fin k => i.val ≤ j.val)).card = k - i.val := by
          have hbij : Finset.univ.filter (fun j : Fin k => i.val ≤ j.val) =
              (Finset.Ico i.val k).attach.image
                (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin k)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
            constructor
            · intro hj; exact ⟨j.val, ⟨hj, j.isLt⟩, rfl⟩
            · rintro ⟨v, ⟨hv1, _⟩, rfl⟩; exact hv1
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Nat.card_Ico]
        have hle_card := Finset.card_le_card hup
        rw [hup_card] at hle_card
        omega
      exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hT_card)
    intro i
    have hmem : i ∈ S ↔ k - m % k ≤ i.val := by
      rw [hS_eq_T, ← hScard_eq]
      simp [T]
    have h1 := hge i
    have h2 := hle i
    split_ifs with hi
    · have hiS : i ∈ S := hmem.mpr hi
      have hei : e i = q + 1 := (Finset.mem_filter.mp hiS).2
      omega
    · have hiS : i ∉ S := fun h => hi (hmem.mp h)
      have hne : e i ≠ q + 1 := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
  ext i
  rw [hchar e₁ hm₁ hb₁ hs₁ i, hchar e₂ hm₂ hb₂ hs₂ i]

/-- **Complete Uniqueness for ALL Prime Powers $n = p^m$ and ALL Dimensions $k \ge 2$:**
For every prime $p$, every exponent $m \ge 0$, and every dimension $k \ge 2$, the minimum-surface
integral box of volume $p^m$ in $\mathbb{Z}_{>0}^k$ is unique (the balanced power distribution
$p^{\lfloor m/k \rfloor}$ and $p^{\lfloor m/k \rfloor + 1}$). -/
theorem minimum_surface_box_unique_prime_pow :
    ∀ (p : ℕ), p.Prime → ∀ (m k : ℕ), 2 ≤ k → ∃! d : SideTuple (p ^ m) k, IsMinimizer d := by
  intro p hp m k hk
  have hn : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
  obtain ⟨d, hd⟩ := exists_minimizer hn (by omega : 1 ≤ k)
  refine ⟨d, hd, fun e he => ?_⟩
  -- Extract the exponent tuple for any minimizer of volume p^m!
  have extract : ∀ x : SideTuple (p ^ m) k, IsMinimizer x →
      ∃ exp : Fin k → ℕ, (∀ i, (x i : ℕ) = p ^ (exp i)) ∧
        Monotone exp ∧ (∀ i j, exp j ≤ exp i + 1) ∧ (∑ i, exp i = m) := by
    intro x hx
    have hdvd : ∀ i, (x i : ℕ) ∣ p ^ m := fun i => by
      have h1 : (x i : ℕ) ∣ ∏ j, (x j : ℕ) :=
        Finset.dvd_prod_of_mem (fun j => (x j : ℕ)) (Finset.mem_univ i)
      rwa [hx.1.2.2] at h1
    have hex : ∀ i, ∃ a, a ≤ m ∧ (x i : ℕ) = p ^ a := fun i =>
      (Nat.dvd_prime_pow hp).mp (hdvd i)
    choose exp _ hexp using hex
    have hmon : Monotone exp := by
      intro i j hij
      have hle : (x i : ℕ) ≤ (x j : ℕ) := hx.1.2.1 hij
      rw [hexp i, hexp j] at hle
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hsum : ∑ i, exp i = m := by
      have hprod : p ^ (∑ i, exp i) = p ^ m := by
        calc p ^ (∑ i, exp i) = ∏ i, p ^ (exp i) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
          _ = ∏ i, (x i : ℕ) := Finset.prod_congr rfl fun i _ => (hexp i).symm
          _ = p ^ m := hx.1.2.2
      exact Nat.pow_right_injective hp.two_le hprod
    have hbal : ∀ i j, exp j ≤ exp i + 1 := by
      intro i j
      by_contra hgt
      push Not at hgt
      have hij : i ≠ j := fun h => by subst h; omega
      have hprod_eq : p ^ (exp i + 1) * p ^ (exp j - 1) = (x i : ℕ) * (x j : ℕ) := by
        rw [hexp i, hexp j, ← pow_add, ← pow_add]
        congr 1
        omega
      have hle := minimizer_pair_sum_le hx hij (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hprod_eq
      rw [hexp i, hexp j] at hle
      -- Rewrite p^(exp j) = p * p^(exp j - 1) and p^(exp i + 1) = p * p^(exp i)!
      have hstep : p ^ (exp j) = p * p ^ (exp j - 1) := by
        conv_lhs => rw [show exp j = (exp j - 1) + 1 by omega, pow_succ, mul_comm]
      have hstep' : p ^ (exp i + 1) = p * p ^ (exp i) := by rw [pow_succ, mul_comm]
      rw [hstep, hstep'] at hle
      have hpow_le : p ^ (exp j - 1) ≤ p ^ (exp i) := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hexp_le := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
      omega
    exact ⟨exp, hexp, hmon, hbal, hsum⟩
  obtain ⟨exp_d, hdx, hmd, hbd, hsd⟩ := extract d hd
  obtain ⟨exp_e, hex, hme, hbe, hse⟩ := extract e he
  have hexp_eq : exp_e = exp_d :=
    balanced_monotone_unique (by omega) exp_e exp_d hme hmd hbe hbd hse hsd
  ext i
  rw [hex i, hdx i, hexp_eq]

/-! ### 5. Complete Uniqueness for ALL Volumes $n \ge 1$ in Dimension $k \ge \Omega(n)$ -/

/-- Helper: the length of `primeFactorsList` is additive over products of positive integers. -/
lemma primeFactorsList_length_prod {k : ℕ} (f : Fin k → ℕ) (hpos : ∀ i, 0 < f i) :
    (∏ i, f i).primeFactorsList.length = ∑ i, (f i).primeFactorsList.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have h1 : ∏ i : Fin k, f i.castSucc ≠ 0 :=
      (Finset.prod_pos fun i _ => hpos i.castSucc).ne'
    have h2 : f (Fin.last k) ≠ 0 := (hpos (Fin.last k)).ne'
    have hperm := Nat.perm_primeFactorsList_mul h1 h2
    rw [hperm.length_eq, List.length_append, ih (fun i => f i.castSucc) (fun i => hpos i.castSucc)]

/-- Helper: if `x > 0` has `x.primeFactorsList.length ≥ 2`, then `x` splits as `a * b`
with `2 ≤ a` and `2 ≤ b`. -/
lemma exists_mul_ge_two_of_two_le_primeFactorsList {x : ℕ} (hx : 0 < x)
    (hlen : 2 ≤ x.primeFactorsList.length) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = x := by
  cases h : x.primeFactorsList with
  | nil => rw [h] at hlen; simp at hlen
  | cons p rest =>
    cases rest with
    | nil => rw [h] at hlen; simp at hlen
    | cons q rest' =>
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
      have hprod : x.primeFactorsList.prod = x := Nat.prod_primeFactorsList hx.ne'
      rw [h, List.prod_cons, List.prod_cons] at hprod
      have hrest_pos : 1 ≤ rest'.prod := by
        refine List.one_le_prod_of_one_le fun r hr => ?_
        exact (Nat.prime_of_mem_primeFactorsList (by rw [h]; simp [hr])).one_lt.le
      refine ⟨p, q * rest'.prod, hp.two_le, ?_, ?_⟩
      · calc 2 ≤ q := hq.two_le
          _ = q * 1 := (mul_one q).symm
          _ ≤ q * rest'.prod := Nat.mul_le_mul_left q hrest_pos
      · exact hprod

/-- Helper: a positive integer `x` with `x.primeFactorsList.length ≤ 1` is either `1` or prime. -/
lemma eq_one_or_prime_of_primeFactorsList_length_le_one {x : ℕ} (hx : 0 < x)
    (hlen : x.primeFactorsList.length ≤ 1) : x = 1 ∨ x.Prime := by
  cases h : x.primeFactorsList with
  | nil =>
    left
    have hprod := Nat.prod_primeFactorsList hx.ne'
    rw [h, List.prod_nil] at hprod
    exact hprod.symm
  | cons p rest =>
    cases rest with
    | nil =>
      right
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
      have hprod := Nat.prod_primeFactorsList hx.ne'
      rw [h, List.prod_cons, List.prod_nil, mul_one] at hprod
      rwa [← hprod]
    | cons _ _ =>
      rw [h] at hlen
      simp at hlen

/-- **Complete Uniqueness When Dimension $k \ge \Omega(n)$:**
For EVERY positive integer $n \ge 1$ and EVERY dimension $k \ge \Omega(n)$ (the number of prime
factors of $n$ with multiplicity), the minimum-surface integral box is unique — it consists of
$k - \Omega(n)$ ones followed by the sorted prime factors of $n$. -/
theorem minimum_surface_box_unique_of_bigOmega_le_dim :
    ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℕ), 2 ≤ k → n.primeFactorsList.length ≤ k →
      ∃! d : SideTuple n k, IsMinimizer d := by
  intro n hn k hk hOmega
  obtain ⟨d, hd⟩ := exists_minimizer hn (by omega : 1 ≤ k)
  refine ⟨d, hd, fun e he => ?_⟩
  -- For ANY minimizer x, every coordinate is either 1 or prime!
  have hall_one_or_prime : ∀ x : SideTuple n k, IsMinimizer x →
      ∀ i : Fin k, (x i : ℕ) = 1 ∨ Nat.Prime (x i : ℕ) := by
    intro x hx j
    apply eq_one_or_prime_of_primeFactorsList_length_le_one (hx.1.1 j)
    by_contra hgt
    push Not at hgt
    have hlen_sum : ∑ i : Fin k, ((x i : ℕ)).primeFactorsList.length = n.primeFactorsList.length := by
      rw [← primeFactorsList_length_prod (fun i => (x i : ℕ)) hx.1.1, hx.1.2.2]
    -- Since coordinate j uses ≥ 2 prime factors and total ≤ k, some i ≠ j must have 0 prime factors (= 1)!
    have hex_one : ∃ i : Fin k, i ≠ j ∧ (x i : ℕ) = 1 := by
      by_contra hnone
      push Not at hnone
      have hge1 : ∀ i ∈ Finset.univ.erase j, 1 ≤ ((x i : ℕ)).primeFactorsList.length := by
        intro i hi
        have hne1 : (x i : ℕ) ≠ 1 := hnone i (Finset.mem_erase.mp hi).1
        have hpos := hx.1.1 i
        by_contra h0
        have hnil : ((x i : ℕ)).primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hprod := Nat.prod_primeFactorsList hpos.ne'
        rw [hnil, List.prod_nil] at hprod
        exact hne1 hprod.symm
      have hsum_rest : k - 1 ≤ ∑ i ∈ Finset.univ.erase j, ((x i : ℕ)).primeFactorsList.length := by
        calc k - 1 = (Finset.univ.erase j).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          _ = ∑ _i ∈ Finset.univ.erase j, 1 := by simp
          _ ≤ ∑ i ∈ Finset.univ.erase j, ((x i : ℕ)).primeFactorsList.length :=
              Finset.sum_le_sum hge1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hlen_sum
      omega
    obtain ⟨i, hij, hxi⟩ := hex_one
    obtain ⟨a, b, ha2, hb2, hab⟩ :=
      exists_mul_ge_two_of_two_le_primeFactorsList (hx.1.1 j) hgt
    have hprod_eq : a * b = (x i : ℕ) * (x j : ℕ) := by rw [hxi, one_mul, hab]
    have hle := minimizer_pair_sum_le hx hij (by omega) (by omega) hprod_eq
    rw [hxi, ← hab] at hle
    nlinarith
  -- A sorted tuple of ones and primes with product n has a unique list representation:
  -- (k - m) copies of 1 followed by n.primeFactorsList!
  have hlist_eq : ∀ x : SideTuple n k, IsMinimizer x →
      (List.ofFn fun i : Fin k => (x i : ℕ)) =
        List.replicate (k - n.primeFactorsList.length) 1 ++ n.primeFactorsList := by
    intro x hx
    let L := List.ofFn fun i : Fin k => (x i : ℕ)
    have hL_len : L.length = k := List.length_ofFn
    have hL_prod : L.prod = n := by
      rw [List.prod_ofFn]
      exact hx.1.2.2
    have hL_sorted : L.Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [L, List.getElem_ofFn]
      exact hx.1.2.1 (Fin.mk_le_mk.mpr (le_of_lt hij))
    have hL_mem : ∀ y ∈ L, y = 1 ∨ y.Prime := by
      intro y hy
      rw [List.mem_ofFn] at hy
      rcases hy with ⟨i, rfl⟩
      exact hall_one_or_prime x hx i
    -- Partition L into 1s and primes (> 1); since L is sorted and every prime > 1, L = ones ++ primes!
    let P := L.filter (· ≠ 1)
    let O := L.filter (· == 1)
    have hP_prime : ∀ p ∈ P, p.Prime := by
      intro p hp
      rcases List.mem_filter.mp hp with ⟨hpL, hpne⟩
      have hne1 : p ≠ 1 := by simpa using hpne
      exact (hL_mem p hpL).resolve_left hne1
    have hP_sorted : P.Pairwise (· ≤ ·) := hL_sorted.filter _
    have hP_prod : P.prod = n := by
      rw [← hL_prod]
      have hgen : ∀ l : List ℕ, (l.filter (· ≠ 1)).prod = l.prod := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          by_cases ha : a = 1
          · subst ha
            rw [List.filter_cons_of_neg (by simp), List.prod_cons, one_mul, ih]
          · rw [List.filter_cons_of_pos (by simpa using ha), List.prod_cons, List.prod_cons, ih]
      exact hgen L
    have hP_eq : P = n.primeFactorsList := by
      have hperm : P.Perm n.primeFactorsList := Nat.primeFactorsList_unique hP_prod hP_prime
      exact List.Perm.eq_of_pairwise' hP_sorted (Nat.primeFactorsList_sorted n).pairwise hperm
    -- Show L = replicate (L.length - P.length) 1 ++ P directly by induction on sorted lists of 1s and >1s!
    have hsplit : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (∀ y ∈ l, y = 1 ∨ 2 ≤ y) →
        l = List.replicate (l.length - (l.filter (· ≠ 1)).length) 1 ++ l.filter (· ≠ 1) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a tl ih =>
        intro hpw hall
        rcases List.pairwise_cons.mp hpw with ⟨ha_le, htl_pw⟩
        have htl_all : ∀ y ∈ tl, y = 1 ∨ 2 ≤ y := fun y hy => hall y (List.mem_cons_of_mem a hy)
        rcases hall a (List.mem_cons_self) with rfl | ha2
        · -- a = 1
          have hfilt : ((1 :: tl).filter (· ≠ 1)) = tl.filter (· ≠ 1) :=
            List.filter_cons_of_neg (by simp)
          have hlen_le : (tl.filter (· ≠ 1)).length ≤ tl.length := List.length_filter_le _ _
          rw [hfilt, List.length_cons, show tl.length + 1 - (tl.filter (· ≠ 1)).length =
              (tl.length - (tl.filter (· ≠ 1)).length) + 1 by omega,
              List.replicate_succ, List.cons_append]
          congr 1
          exact ih htl_pw htl_all
        · -- a ≥ 2, so EVERY element of tl is ≥ a ≥ 2, hence ≠ 1!
          have htl_ge2 : ∀ y ∈ tl, y ≠ 1 := fun y hy => by
            have h1 := ha_le y hy; omega
          have hfilt_tl : tl.filter (· ≠ 1) = tl :=
            List.filter_eq_self.mpr fun y hy => by simpa using htl_ge2 y hy
          have hfilt : ((a :: tl).filter (· ≠ 1)) = a :: tl := by
            rw [List.filter_cons_of_pos (by simpa using (show a ≠ 1 by omega)), hfilt_tl]
          rw [hfilt, Nat.sub_self, List.replicate_zero, List.nil_append]
    have hL_all2 : ∀ y ∈ L, y = 1 ∨ 2 ≤ y := fun y hy =>
      (hL_mem y hy).imp id Nat.Prime.two_le
    have hres := hsplit L hL_sorted hL_all2
    rwa [hL_len, show L.filter (· ≠ 1) = P from rfl, hP_eq] at hres
  have hEqList : (List.ofFn fun i : Fin k => (e i : ℕ)) = (List.ofFn fun i : Fin k => (d i : ℕ)) :=
    (hlist_eq e he).trans (hlist_eq d hd).symm
  ext i
  have hget := congrArg (fun l => l[i.val]?) hEqList
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

/-- **Corollary 1 (ALL Semiprimes in ALL Dimensions $k \ge 2$):**
For all primes $p, q$ and all dimensions $k \ge 2$, the volume-$pq$ box minimizer is unique. -/
theorem minimum_surface_box_unique_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃! d : SideTuple (p * q) k, IsMinimizer d := by
  have hpf : ∀ r : ℕ, r.Prime → r.primeFactorsList = [r] := fun r hr =>
    List.perm_singleton.mp (Nat.primeFactorsList_unique (l := [r]) (by simp) (by simp [hr])).symm
  have hOmega : (p * q).primeFactorsList.length = 2 := by
    have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
    rw [hperm.length_eq, List.length_append, hpf p hp, hpf q hq]
    rfl
  exact minimum_surface_box_unique_of_bigOmega_le_dim (p * q)
    (Nat.mul_pos hp.pos hq.pos) k hk (by omega)

/-- **Corollary 2 (Exponential Volume Range $1 \le n < 2^{k+1}$ in Every Dimension $k \ge 2$):**
Every positive integer $n < 2^{k+1}$ has $\Omega(n) \le k$, hence admits a unique minimum-surface
integral box in dimension $k$. -/
theorem minimum_surface_box_unique_of_lt_two_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hbound : n < 2 ^ (k + 1)) :
    ∃! d : SideTuple n k, IsMinimizer d := by
  have hpow : 2 ^ n.primeFactorsList.length ≤ n := by
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    have hge2 : ∀ p ∈ n.primeFactorsList, 2 ≤ p := fun p hp =>
      (Nat.prime_of_mem_primeFactorsList hp).two_le
    have hlist : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hl
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hl a List.mem_cons_self)
          (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
    exact (hlist n.primeFactorsList hge2).trans (le_of_eq hprod)
  have hlt : 2 ^ n.primeFactorsList.length < 2 ^ (k + 1) := lt_of_le_of_lt hpow hbound
  have hOmega : n.primeFactorsList.length < k + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  exact minimum_surface_box_unique_of_bigOmega_le_dim n hn k hk (by omega)

#print axioms exists_minimizer
#print axioms minimizer_pair_sum_le
#print axioms minimum_surface_box_unique_dim2
#print axioms minimum_surface_box_unique_prime_pow
#print axioms minimum_surface_box_unique_of_bigOmega_le_dim
#print axioms minimum_surface_box_unique_semiprime
#print axioms minimum_surface_box_unique_of_lt_two_pow

end Arxiv2602_02349IntegralBoxUniqueness
