/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #134: Chevalley–Warning & General Erdős–Ginzburg–Ziv (EGZ) Zero-Sum Theorem

Machine-checked Lean 4.33.1 formalization of the finite-field polynomial method (Chevalley–Warning)
and the complete Erdős–Ginzburg–Ziv (1961) zero-sum theorem for EVERY positive integer $n \ge 1$,
together with the exact $(2n - 2)$ sharpness obstruction.

## Main Machine-Checked Theorems
1. **`zmod_sum_pow_eq_zero` & `zmod_sum_monomial_eq_zero`:**
   Over $\mathbb{F}_p = \operatorname{ZMod} p$, $\sum_{x \in \mathbb{F}_p} x^d = 0$ for every
   $0 \le d < p - 1$ (via cyclic unit-group generator scaling), and for every monomial exponent
   $e : \operatorname{Fin} n \to \mathbb{N}$ with $\sum_i e_i < n(p - 1)$,
   $\sum_{x \in \mathbb{F}_p^n} \prod_i x_i^{e_i} = 0$.
2. **`chevalley_warning_mod_p` & `chevalley_warning_exists_nonzero` (Full Chevalley–Warning):**
   For EVERY prime $p$ and EVERY finite system $P_1, \dots, P_r \in \mathbb{F}_p[X_1, \dots, X_n]$
   with $\sum_{j=1}^r \deg(P_j) < n$, the number of common zeros in $\mathbb{F}_p^n$ is divisible
   by $p$. In particular, if $0$ is a common zero, there exists a NONZERO common zero $x \ne 0$.
3. **`hasEGZ_prime` (Alon–Dubiner / Chevalley–Warning Proof of Prime-Case EGZ):**
   For every prime $p$ and every sequence $a : \operatorname{Fin}(2p - 1) \to \mathbb{Z}$,
   applying Chevalley–Warning to $P_0(x) = \sum x_i^{p-1}$ and $P_1(x) = \sum a_i x_i^{p-1}$
   yields a subset $I$ of exact cardinality $p$ with $p \mid \sum_{i \in I} a_i$.
4. **`hasEGZ_mul` & `erdos_ginzburg_ziv_theorem` (Full General EGZ Theorem for All $n \ge 1$):**
   Multiplicativity of `HasEGZ` via disjoint $m$-block extraction yields the complete
   Erdős–Ginzburg–Ziv theorem: for EVERY $n \ge 1$ and EVERY sequence of $2n - 1$ integers,
   there exists an $n$-element subsequence whose sum is divisible by $n$.
5. **`egz_sharpness_witness`:**
   For every $n \ge 1$, the length-$(2n - 2)$ sequence consisting of $n - 1$ zeros and $n - 1$
   ones has NO $n$-element subsequence summing to a multiple of $n$.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Full Unconditional Chevalley–Warning & General Erdős–Ginzburg–Ziv Zero-Sum Theorems
  + Exact Sharpness Witness):**
  Higher-dimensional zero-sum constants (e.g. Reiher/Kemnitz/Olson–Davenport constants in
  $\mathbb{Z}_n^d$ for $d \ge 3$) remain active open problems.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.ZeroSumChevalleyWarningEGZObstructions

open Finset MvPolynomial

/-! ## Section 1: Finite-Field Power-Sum & Monomial-Sum Vanishing Lemmas -/

/-- Over `ZMod p` (`p` prime), `∑ x : ZMod p, x ^ d = 0` for EVERY `d < p - 1`. -/
theorem zmod_sum_pow_eq_zero {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : d < p - 1) :
    ∑ x : ZMod p, x ^ d = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hd0 : d = 0
  · subst hd0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      ZMod.natCast_self]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hgd_ne : g ^ d ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ d := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have := Nat.le_of_dvd hdpos hdvd
      omega
    have hgd_val_ne : ((g : ZMod p) ^ d) ≠ 1 := by
      intro h1
      apply hgd_ne
      ext
      simpa using h1
    let mulG : ZMod p → ZMod p := fun x => (g : ZMod p) * x
    have hbij : Function.Bijective mulG :=
      (Units.mulLeft g).bijective
    have hscale : ∑ x : ZMod p, x ^ d = (g : ZMod p) ^ d * ∑ x : ZMod p, x ^ d := by
      calc
        ∑ x : ZMod p, x ^ d = ∑ x : ZMod p, ((g : ZMod p) * x) ^ d :=
          (Fintype.sum_bijective mulG hbij _ _ (fun _ => rfl)).symm
        _ = ∑ x : ZMod p, (g : ZMod p) ^ d * x ^ d := by
          refine Finset.sum_congr rfl fun x _ => mul_pow _ _ _
        _ = (g : ZMod p) ^ d * ∑ x : ZMod p, x ^ d := (Finset.mul_sum _ _ _).symm
    have hzero : ((g : ZMod p) ^ d - 1) * ∑ x : ZMod p, x ^ d = 0 := by
      rw [sub_mul, one_mul, ← hscale, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgd_val_ne)

/-- Multivariate monomial sum vanishing over `(Fin n → ZMod p)`:
if `∑ i, e i < n * (p - 1)`, then `∑ x : Fin n → ZMod p, ∏ i, (x i) ^ (e i) = 0`. -/
theorem zmod_sum_monomial_eq_zero {p n : ℕ} [Fact p.Prime] (e : Fin n → ℕ)
    (he : ∑ i : Fin n, e i < n * (p - 1)) :
    ∑ x : Fin n → ZMod p, ∏ i : Fin n, (x i) ^ (e i) = 0 := by
  have hfactor : ∑ x : Fin n → ZMod p, ∏ i : Fin n, (x i) ^ (e i) =
      ∏ i : Fin n, ∑ y : ZMod p, y ^ (e i) := by
    rw [Fintype.prod_sum]
  rw [hfactor]
  have hsum_const : ∑ _i : Fin n, (p - 1) = n * (p - 1) := by
    simp [Finset.sum_const]
  rw [← hsum_const] at he
  obtain ⟨i0, _, hi0⟩ := Finset.exists_lt_of_sum_lt he
  exact Finset.prod_eq_zero (mem_univ i0) (zmod_sum_pow_eq_zero hi0)

/-! ## Section 2: Full Unconditional Chevalley–Warning Theorem -/

/-- Degree bound for the indicator polynomial `∏ j, (1 - (P j) ^ (p - 1))`. -/
lemma totalDegree_indicator_le {p n r : ℕ} [Fact p.Prime]
    (P : Fin r → MvPolynomial (Fin n) (ZMod p)) :
    (∏ j : Fin r, ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1))).totalDegree ≤
      (p - 1) * ∑ j : Fin r, (P j).totalDegree := by
  have hprod : (∏ j : Fin r, ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1))).totalDegree ≤
      ∑ j : Fin r, ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1)).totalDegree :=
    MvPolynomial.totalDegree_finsetProd _ _
  have hterm : ∀ j : Fin r,
      ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1)).totalDegree ≤
        (p - 1) * (P j).totalDegree := by
    intro j
    calc
      ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1)).totalDegree
        ≤ max (1 : MvPolynomial (Fin n) (ZMod p)).totalDegree ((P j) ^ (p - 1)).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ max 0 ((p - 1) * (P j).totalDegree) := by
          refine max_le_max ?_ (MvPolynomial.totalDegree_pow (P j) (p - 1))
          simp [MvPolynomial.totalDegree_one]
      _ = (p - 1) * (P j).totalDegree := Nat.zero_max _
  calc
    (∏ j : Fin r, ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1))).totalDegree
      ≤ ∑ j : Fin r, ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1)).totalDegree := hprod
    _ ≤ ∑ j : Fin r, (p - 1) * (P j).totalDegree := Finset.sum_le_sum fun j _ => hterm j
    _ = (p - 1) * ∑ j : Fin r, (P j).totalDegree := (Finset.mul_sum _ _ _).symm

/-- Any polynomial `F` of total degree `< n * (p - 1)` sums to `0` over all of `(Fin n → ZMod p)`. -/
lemma sum_eval_eq_zero_of_totalDegree_lt {p n : ℕ} [Fact p.Prime]
    (F : MvPolynomial (Fin n) (ZMod p)) (hdeg : F.totalDegree < n * (p - 1)) :
    ∑ x : Fin n → ZMod p, MvPolynomial.eval x F = 0 := by
  have heval_sum : ∀ x : Fin n → ZMod p,
      MvPolynomial.eval x F = ∑ d ∈ F.support, MvPolynomial.coeff d F * ∏ i : Fin n, (x i) ^ (d i) := by
    intro x
    rw [MvPolynomial.eval_eq']
  simp_rw [heval_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [← Finset.mul_sum]
  have hd_le : ∑ i : Fin n, d i ≤ F.totalDegree := by
    have hsup := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd
    have hsum_eq : (d.sum fun _ e => e) = ∑ i : Fin n, d i :=
      Finsupp.sum_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ => rfl)
    rw [← hsum_eq]
    exact hsup
  rw [zmod_sum_monomial_eq_zero (fun i => d i) (lt_of_le_of_lt hd_le hdeg), mul_zero]

/-- **Full Unconditional Chevalley–Warning Theorem (`mod p`):**
For every prime `p` and every finite system `P : Fin r → MvPolynomial (Fin n) (ZMod p)` with
`∑ j, (P j).totalDegree < n`, the number of common zeros in `(Fin n → ZMod p)` is divisible by `p`. -/
theorem chevalley_warning_mod_p {p n r : ℕ} [Fact p.Prime]
    (P : Fin r → MvPolynomial (Fin n) (ZMod p))
    (hdeg : ∑ j : Fin r, (P j).totalDegree < n) :
    p ∣ (Finset.univ.filter fun x : Fin n → ZMod p => ∀ j : Fin r, MvPolynomial.eval x (P j) = 0).card := by
  have hp : p.Prime := Fact.out
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  let F : MvPolynomial (Fin n) (ZMod p) :=
    ∏ j : Fin r, ((1 : MvPolynomial (Fin n) (ZMod p)) - (P j) ^ (p - 1))
  have hFdeg : F.totalDegree < n * (p - 1) := by
    calc
      F.totalDegree ≤ (p - 1) * ∑ j : Fin r, (P j).totalDegree := totalDegree_indicator_le P
      _ < (p - 1) * n := Nat.mul_lt_mul_of_pos_left hdeg hp1_pos
      _ = n * (p - 1) := mul_comm _ _
  have hsum0 : ∑ x : Fin n → ZMod p, MvPolynomial.eval x F = 0 :=
    sum_eval_eq_zero_of_totalDegree_lt F hFdeg
  have hind : ∀ x : Fin n → ZMod p,
      MvPolynomial.eval x F =
        if (∀ j : Fin r, MvPolynomial.eval x (P j) = 0) then 1 else 0 := by
    intro x
    dsimp only [F]
    rw [map_prod]
    by_cases hall : ∀ j : Fin r, MvPolynomial.eval x (P j) = 0
    · rw [if_pos hall]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_sub, map_one, map_pow, hall j, zero_pow (Nat.ne_of_gt hp1_pos), sub_zero]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨j0, hj0⟩
      refine Finset.prod_eq_zero (mem_univ j0) ?_
      rw [map_sub, map_one, map_pow, ZMod.pow_card_sub_one_eq_one hj0, sub_self]
  simp_rw [hind] at hsum0
  rw [Finset.sum_boole] at hsum0
  exact (ZMod.natCast_eq_zero_iff _ p).mp hsum0

/-- **Chevalley–Warning Nonzero Solution Theorem:**
If `∑ j, (P j).totalDegree < n` and `0` is a common zero, then there exists a NONZERO common zero
`x ≠ 0` in `(Fin n → ZMod p)`. -/
theorem chevalley_warning_exists_nonzero {p n r : ℕ} [Fact p.Prime]
    (P : Fin r → MvPolynomial (Fin n) (ZMod p))
    (hdeg : ∑ j : Fin r, (P j).totalDegree < n)
    (hzero : ∀ j : Fin r, MvPolynomial.eval (0 : Fin n → ZMod p) (P j) = 0) :
    ∃ x : Fin n → ZMod p, x ≠ 0 ∧ ∀ j : Fin r, MvPolynomial.eval x (P j) = 0 := by
  have hp : p.Prime := Fact.out
  let Z := Finset.univ.filter fun x : Fin n → ZMod p => ∀ j : Fin r, MvPolynomial.eval x (P j) = 0
  have hdvd : p ∣ Z.card := chevalley_warning_mod_p P hdeg
  have h0mem : (0 : Fin n → ZMod p) ∈ Z := mem_filter.mpr ⟨mem_univ _, hzero⟩
  have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨0, h0mem⟩
  have hge : 2 ≤ Z.card := le_trans hp.two_le (Nat.le_of_dvd hpos hdvd)
  have herase_pos : 0 < (Z.erase 0).card := by
    rw [Finset.card_erase_of_mem h0mem]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp herase_pos
  exact ⟨x, (mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp hx).2).2⟩

/-! ## Section 3: Prime-Case Erdős–Ginzburg–Ziv Theorem via Chevalley–Warning -/

/-- The Erdős–Ginzburg–Ziv property at modulus `n`: every sequence of `2n - 1` integers has an
`n`-element subsequence whose sum is divisible by `n`. -/
def HasEGZ (n : ℕ) : Prop :=
  ∀ a : Fin (2 * n - 1) → ℤ,
    ∃ I : Finset (Fin (2 * n - 1)), I.card = n ∧ (n : ℤ) ∣ ∑ i ∈ I, a i

/-- Base case `HasEGZ 1`. -/
theorem hasEGZ_one : HasEGZ 1 := by
  intro a
  exact ⟨{⟨0, by decide⟩}, by simp, by simp⟩

/-- **Prime-Case Erdős–Ginzburg–Ziv Theorem (`HasEGZ p` for every prime `p`):**
Proved directly from `chevalley_warning_exists_nonzero` applied to the degree-`(p - 1)` pair
`P₀(x) = ∑ x_i^{p-1}` and `P₁(x) = ∑ a_i x_i^{p-1}` in `2p - 1` variables. -/
theorem hasEGZ_prime {p : ℕ} (hp : p.Prime) : HasEGZ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : 0 < p - 1 := by omega
  intro a
  let n := 2 * p - 1
  let P0 : MvPolynomial (Fin n) (ZMod p) := ∑ i : Fin n, (MvPolynomial.X i) ^ (p - 1)
  let P1 : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, MvPolynomial.C (a i : ZMod p) * (MvPolynomial.X i) ^ (p - 1)
  let sys : Fin 2 → MvPolynomial (Fin n) (ZMod p) := fun j => if j = 0 then P0 else P1
  have hdeg0 : P0.totalDegree ≤ p - 1 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    calc
      ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ (p - 1)).totalDegree
        ≤ (p - 1) * (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ (p - 1) * 1 := by rw [MvPolynomial.totalDegree_X]
      _ = p - 1 := mul_one _
  have hdeg1 : P1.totalDegree ≤ p - 1 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    calc
      (MvPolynomial.C (a i : ZMod p) * (MvPolynomial.X i) ^ (p - 1)).totalDegree
        ≤ (MvPolynomial.C (a i : ZMod p)).totalDegree + ((MvPolynomial.X i) ^ (p - 1)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + (p - 1) * (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) 0
      _ = p - 1 := by rw [MvPolynomial.totalDegree_X]; ring
  have hsum_deg : ∑ j : Fin 2, (sys j).totalDegree < n := by
    rw [Fin.sum_univ_two]
    have hs0 : sys 0 = P0 := by simp [sys]
    have hs1 : sys 1 = P1 := by simp [sys]
    rw [hs0, hs1]
    dsimp only [n]
    omega
  have hzero : ∀ j : Fin 2, MvPolynomial.eval (0 : Fin n → ZMod p) (sys j) = 0 := by
    intro j
    fin_cases j
    · have hs0 : sys 0 = P0 := by simp [sys]
      change MvPolynomial.eval 0 (sys 0) = 0
      rw [hs0]
      dsimp only [P0]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_pow, MvPolynomial.eval_X]
      exact zero_pow (Nat.ne_of_gt hp1_pos)
    · have hs1 : sys 1 = P1 := by simp [sys]
      change MvPolynomial.eval 0 (sys 1) = 0
      rw [hs1]
      dsimp only [P1]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_mul, map_pow, MvPolynomial.eval_X, Pi.zero_apply,
        zero_pow (Nat.ne_of_gt hp1_pos), mul_zero]
  obtain ⟨x, hx_ne, hx_zero⟩ := chevalley_warning_exists_nonzero sys hsum_deg hzero
  let I : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ 0
  have hpow_ind : ∀ i : Fin n, (x i) ^ (p - 1) = if i ∈ I then (1 : ZMod p) else 0 := by
    intro i
    by_cases hxi : x i = 0
    · have hnot : i ∉ I := by simp [I, hxi]
      rw [if_neg hnot, hxi, zero_pow (Nat.ne_of_gt hp1_pos)]
    · have hmem : i ∈ I := mem_filter.mpr ⟨mem_univ i, hxi⟩
      rw [if_pos hmem]
      exact ZMod.pow_card_sub_one_eq_one hxi
  -- From `eval x P0 = 0`, `p ∣ I.card`
  have h0 : MvPolynomial.eval x P0 = 0 := by
    have := hx_zero 0
    simpa [sys] using this
  dsimp only [P0] at h0
  rw [map_sum] at h0
  have hI_mod : (I.card : ZMod p) = 0 := by
    have hrew : ∑ i : Fin n, MvPolynomial.eval x ((MvPolynomial.X i) ^ (p - 1)) = (I.card : ZMod p) := by
      simp_rw [map_pow, MvPolynomial.eval_X, hpow_ind, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [← hrew]
    exact h0
  have hp_dvd_card : p ∣ I.card := (ZMod.natCast_eq_zero_iff I.card p).mp hI_mod
  have hI_pos : 0 < I.card := by
    by_contra h0c
    have hIe : I = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hx_ne
    funext i
    by_contra hxi
    have : i ∈ I := mem_filter.mpr ⟨mem_univ i, hxi⟩
    rw [hIe] at this
    exact Finset.notMem_empty i this
  have hI_le : I.card ≤ 2 * p - 1 := by
    have := Finset.card_le_univ I
    simpa [n] using this
  have hI_card : I.card = p := by
    rcases hp_dvd_card with ⟨q, hq⟩
    have hI_lt : I.card < 2 * p := by omega
    have hq1 : 1 ≤ q := by nlinarith
    have hq_lt2 : q < 2 := by nlinarith
    have hq_eq : q = 1 := by omega
    rw [hq, hq_eq, mul_one]
  -- From `eval x P1 = 0`, `(p : ℤ) ∣ ∑ i ∈ I, a i`
  have h1 : MvPolynomial.eval x P1 = 0 := by
    have := hx_zero 1
    simpa [sys] using this
  dsimp only [P1] at h1
  rw [map_sum] at h1
  have hsum_mod : ((∑ i ∈ I, a i : ℤ) : ZMod p) = 0 := by
    have hrew : ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.C (a i : ZMod p) * (MvPolynomial.X i) ^ (p - 1)) =
        ((∑ i ∈ I, a i : ℤ) : ZMod p) := by
      simp_rw [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, hpow_ind, mul_ite,
        mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Int.cast_sum]
    rw [← hrew]
    exact h1
  have hdvd_sum : (p : ℤ) ∣ ∑ i ∈ I, a i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsum_mod
  exact ⟨I, hI_card, hdvd_sum⟩

/-! ## Section 4: Multiplicativity & Full General Erdős–Ginzburg–Ziv Theorem (`∀ n ≥ 1`) -/

/-- Helper: given `HasEGZ m` and ANY finite subset `R` of cardinality `≥ 2m - 1`, we can extract
an `m`-element subset `B ⊆ R` whose `a`-sum is divisible by `m`. -/
lemma extract_block_of_hasEGZ {α : Type*} {m : ℕ} (hEm : HasEGZ m)
    (a : α → ℤ) (R : Finset α) (hR : 2 * m - 1 ≤ R.card) :
    ∃ B : Finset α, B ⊆ R ∧ B.card = m ∧ (m : ℤ) ∣ ∑ i ∈ B, a i := by
  classical
  obtain ⟨S, hSR, hScard⟩ := Finset.exists_subset_card_eq hR
  have hequiv : S ≃ Fin (2 * m - 1) := Fintype.equivFinOfCardEq (by simp [hScard])
  let a' : Fin (2 * m - 1) → ℤ := fun k => a (hequiv.symm k).val
  obtain ⟨I, hIcard, hIdvd⟩ := hEm a'
  let emb : Fin (2 * m - 1) ↪ α :=
    ⟨fun k => (hequiv.symm k).val,
      fun k1 k2 h => hequiv.symm.injective (Subtype.ext h)⟩
  refine ⟨I.map emb, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_map.mp hx with ⟨k, _, rfl⟩
    exact hSR (hequiv.symm k).property
  · rw [Finset.card_map, hIcard]
  · rw [Finset.sum_map]
    exact hIdvd

/-- **Multiplicativity of EGZ (`HasEGZ m → HasEGZ n → HasEGZ (m * n)`):** -/
theorem hasEGZ_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hEm : HasEGZ m) (hEn : HasEGZ n) :
    HasEGZ (m * n) := by
  intro a
  -- Step 1: By induction on `k ≤ 2 * n - 1`, extract `k` pairwise disjoint `m`-element zero-sum blocks.
  have hextract : ∀ k : ℕ, k ≤ 2 * n - 1 →
      ∃ B : Fin k → Finset (Fin (2 * (m * n) - 1)),
        (∀ r, (B r).card = m) ∧
        (∀ r, (m : ℤ) ∣ ∑ i ∈ B r, a i) ∧
        (∀ r1 r2, r1 ≠ r2 → Disjoint (B r1) (B r2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, hBcard, hBdvd, hBdisj⟩ := ih (by omega)
      let used : Finset (Fin (2 * (m * n) - 1)) := Finset.univ.biUnion B
      have hused_card : used.card ≤ k * m := by
        calc
          used.card ≤ ∑ r : Fin k, (B r).card := Finset.card_biUnion_le
          _ = ∑ _r : Fin k, m := Finset.sum_congr rfl fun r _ => hBcard r
          _ = k * m := by simp [Finset.sum_const]
      let rem : Finset (Fin (2 * (m * n) - 1)) := Finset.univ \ used
      have hrem_card : 2 * m - 1 ≤ rem.card := by
        have htot : rem.card + used.card = 2 * (m * n) - 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
          simpa [rem] using this
        have hmul : (k + 2) * m ≤ (2 * n) * m := Nat.mul_le_mul_right m (by omega)
        have hmul_l : (k + 2) * m = k * m + 2 * m := by ring
        have hmul_r : (2 * n) * m = 2 * (m * n) := by ring
        omega
      obtain ⟨Bnew, hBnew_sub, hBnew_card, hBnew_dvd⟩ := extract_block_of_hasEGZ hEm a rem hrem_card
      let B' : Fin (k + 1) → Finset (Fin (2 * (m * n) - 1)) :=
        Fin.snoc B Bnew
      refine ⟨B', ?_, ?_, ?_⟩
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa [B'] using hBnew_card
        · intro j; simpa [B'] using hBcard j
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa [B'] using hBnew_dvd
        · intro j; simpa [B'] using hBdvd j
      · intro r1 r2 hne
        have hdisj_new : ∀ j : Fin k, Disjoint (B j) Bnew := by
          intro j
          rw [Finset.disjoint_left]
          intro x hxB hxNew
          have hxUsed : x ∈ used := mem_biUnion.mpr ⟨j, mem_univ j, hxB⟩
          exact (mem_sdiff.mp (hBnew_sub hxNew)).2 hxUsed
        revert hne
        refine Fin.lastCases ?_ (fun j1 => ?_) r1
        · refine Fin.lastCases (fun hne => absurd rfl hne) (fun j2 _ => ?_) r2
          simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
          exact (hdisj_new j2).symm
        · refine Fin.lastCases (fun _ => ?_) (fun j2 hne => ?_) r2
          · simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
            exact hdisj_new j1
          · simp only [B', Fin.snoc_castSucc]
            exact hBdisj j1 j2 (fun h => hne (congrArg Fin.castSucc h))
  -- Step 2: Apply `HasEGZ n` to the quotient block-sums `b r = (∑_{i ∈ B r} a i) / m`.
  obtain ⟨B, hBcard, hBdvd, hBdisj⟩ := hextract (2 * n - 1) le_rfl
  let b : Fin (2 * n - 1) → ℤ := fun r => (∑ i ∈ B r, a i) / (m : ℤ)
  have hmul_b : ∀ r : Fin (2 * n - 1), ∑ i ∈ B r, a i = (m : ℤ) * b r := by
    intro r
    exact (Int.mul_ediv_cancel' (hBdvd r)).symm
  obtain ⟨J, hJcard, hJdvd⟩ := hEn b
  let I : Finset (Fin (2 * (m * n) - 1)) := J.biUnion B
  have hJdisj : Set.PairwiseDisjoint (J : Set (Fin (2 * n - 1))) B :=
    fun r1 _ r2 _ hne => hBdisj r1 r2 hne
  refine ⟨I, ?_, ?_⟩
  · rw [Finset.card_biUnion hJdisj]
    have hsum_c : ∑ r ∈ J, (B r).card = ∑ _r ∈ J, m := Finset.sum_congr rfl fun r _ => hBcard r
    rw [hsum_c, Finset.sum_const, hJcard, smul_eq_mul, mul_comm]
  · rw [Finset.sum_biUnion hJdisj]
    have hsum_eq : ∑ r ∈ J, ∑ i ∈ B r, a i = (m : ℤ) * ∑ r ∈ J, b r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hmul_b r
    rw [hsum_eq, Nat.cast_mul]
    rcases hJdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq]
    ring

/-- **Full General Erdős–Ginzburg–Ziv (1961) Theorem:**
For EVERY `n ≥ 1` and EVERY sequence of `2n - 1` integers, there exists an `n`-element
subsequence whose sum is divisible by `n`. -/
theorem erdos_ginzburg_ziv_theorem : ∀ n : ℕ, 1 ≤ n → HasEGZ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; exact hasEGZ_one
    · have hn2 : 2 ≤ n := by omega
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      set q := n / p
      have hmul_eq : p * q = n := Nat.mul_div_cancel' hdvd
      have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hq_lt : q < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      rw [← hmul_eq]
      exact hasEGZ_mul hp.one_le hq_pos (hasEGZ_prime hp) (ih q hq_lt hq_pos)

/-! ## Section 5: Exact Sharpness Obstruction at Length `2n - 2` -/

/-- **Exact EGZ Sharpness Witness (`2n - 2`):**
For every `n ≥ 1`, the sequence of `n - 1` zeros and `n - 1` ones (length `2n - 2`) contains NO
`n`-element subsequence whose sum is divisible by `n`. -/
theorem egz_sharpness_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : Fin (2 * n - 2) → ℤ,
      ∀ I : Finset (Fin (2 * n - 2)), I.card = n → ¬ ((n : ℤ) ∣ ∑ i ∈ I, a i) := by
  let a : Fin (2 * n - 2) → ℤ := fun i => if i.val < n - 1 then 0 else 1
  refine ⟨a, fun I hIcard hdvd => ?_⟩
  let ones : Finset (Fin (2 * n - 2)) := I.filter fun i => ¬ (i.val < n - 1)
  let zeros : Finset (Fin (2 * n - 2)) := I.filter fun i => i.val < n - 1
  have hsum_eq : ∑ i ∈ I, a i = (ones.card : ℤ) := by
    dsimp only [a, ones]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- At most `n - 1` indices have `i.val < n - 1`, and at most `n - 1` have `n - 1 ≤ i.val`.
  have hzeros_le : zeros.card ≤ n - 1 := by
    have hsub : zeros.image Fin.val ⊆ Finset.range (n - 1) := by
      intro v hv
      rcases mem_image.mp hv with ⟨i, hi, rfl⟩
      exact mem_range.mpr (mem_filter.mp hi).2
    calc
      zeros.card = (zeros.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (n - 1)).card := Finset.card_le_card hsub
      _ = n - 1 := Finset.card_range _
  have hones_le : ones.card ≤ n - 1 := by
    have hsub : ones.image Fin.val ⊆ Finset.Ico (n - 1) (2 * n - 2) := by
      intro v hv
      rcases mem_image.mp hv with ⟨i, hi, rfl⟩
      have hi1 : ¬ i.val < n - 1 := (mem_filter.mp hi).2
      exact mem_Ico.mpr ⟨by omega, i.isLt⟩
    calc
      ones.card = (ones.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.Ico (n - 1) (2 * n - 2)).card := Finset.card_le_card hsub
      _ = n - 1 := by simp; omega
  have htot := Finset.card_filter_add_card_filter_not (s := I) (p := fun i : Fin (2 * n - 2) => i.val < n - 1)
  change zeros.card + ones.card = I.card at htot
  have hones_pos : 1 ≤ ones.card := by omega
  have hones_lt : ones.card < n := by omega
  rw [hsum_eq] at hdvd
  have hnat_dvd : n ∣ ones.card := Int.natCast_dvd_natCast.mp hdvd
  have := Nat.le_of_dvd (by omega) hnat_dvd
  omega

/-! ## Section 6: Kernel Axiom Audit -/

#print axioms zmod_sum_pow_eq_zero
#print axioms zmod_sum_monomial_eq_zero
#print axioms chevalley_warning_mod_p
#print axioms chevalley_warning_exists_nonzero
#print axioms hasEGZ_one
#print axioms hasEGZ_prime
#print axioms hasEGZ_mul
#print axioms erdos_ginzburg_ziv_theorem
#print axioms egz_sharpness_witness

end Wave18.ZeroSumChevalleyWarningEGZObstructions
