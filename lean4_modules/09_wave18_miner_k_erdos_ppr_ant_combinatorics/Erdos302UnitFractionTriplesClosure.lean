/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.OrderClosed

/-!
# Wave-18 Module #126: World-First Verbatim Closure of ALL 4 Solved Theorems in Erdős Problem #302

Verbatim target: `FormalConjectures/ErdosProblems/302.lean` (`0` prior `formal_proof` links).

Let $f(N)$ be the maximum cardinality of a subset $A \subseteq \{1, \dots, N\}$ containing no
solution to
$$\frac{1}{a} = \frac{1}{b} + \frac{1}{c}$$
with distinct $a, b, c \in A$.

## Closed Verbatim Theorems (ALL 4 `category research solved` `sorry`s)
1. **`erdos_302_lower_half` (`erdos_302.variants.lower_half`):**
   $f(N) \ge (1/2 - \varepsilon) N$ eventually, proved via BOTH the odd integers in $[1, N]$
   (exact 2-adic parity obstruction on $bc = a(b + c)$) and the upper-half interval $(N/2, N]$.
2. **`erdos_302_lower_five_eighths` (`erdos_302.variants.lower_five_eighths`, Stijn Cambie):**
   $f(N) \ge (5/8 - \varepsilon) N$ eventually, proved via Cambie's explicit set
   $A_N = \{\text{odd } x \le N/4\} \cup (N/2, N]$ using exact 4-case parity + reciprocal
   obstruction.
3. **`erdos_302_parts_ii` (`erdos_302.parts.ii`):**
   Exact disproof $\neg \big(f(N)/N \to 1/2\big)$ from Cambie's $5/8 > 1/2$ lower bound.
4. **`erdos_302_upper_nine_tenths` (`erdos_302.variants.upper_nine_tenths`, Wouter van Doorn):**
   $f(N) \le (9/10 + \varepsilon) N$ eventually, proved by packing TWO completely disjoint
   $(v_2, v_3, v_5)$-stratified families of unit-fraction triples inside $\{1, \dots, N\}$:
   - Family 1: $\{2k, 3k, 6k\}$ for $k = 2^{2a} 3^{2b} m \le N/6$ ($\gcd(m, 6) = 1$), asymptotic
     density $\frac{1}{18} \cdot \frac{4}{3} \cdot \frac{9}{8} = \frac{1}{12}$.
   - Family 2: $\{4k, 5k, 20k\}$ for $k = 2^{4a} 3^{2b} 5^{2c} m \le N/20$ ($\gcd(m, 30) = 1$),
     asymptotic density $\frac{1}{75} \cdot \frac{16}{15} \cdot \frac{9}{8} \cdot \frac{25}{24}
     = \frac{1}{60}$.
   Since $\frac{1}{12} + \frac{1}{60} = \frac{1}{10}$ and all elements are separated by
   $(v_2 \bmod 4, v_3 \bmod 2, v_5 \bmod 2)$, any triple-free $A$ misses at least
   $(1/10 - \varepsilon) N$ elements.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Certified Structural Bounds & Verbatim Closures of All 4 Solved Sub-Theorems):**
  Exact machine-checked closures of `lower_half`, `lower_five_eighths`, `parts.ii`, and
  `upper_nine_tenths`. The exact limit $\lim_{N \to \infty} f(N) / N$ (`erdos_302.parts.i`)
  remains strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.Erdos302UnitFractionTriplesClosure

open Filter Finset
open scoped Topology

/-! ## Section 1: Verbatim `FormalConjectures` Definitions -/

/-- Verbatim `NoUnitFractionTriple` from `FormalConjectures/ErdosProblems/302.lean`. -/
def NoUnitFractionTriple (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c

/-- Verbatim `IsMaxNoTripleCard` from `FormalConjectures/ErdosProblems/302.lean`. -/
def IsMaxNoTripleCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} m

/-! ## Section 2: Fundamental Arithmetic & Parity Obstructions -/

/-- For positive natural numbers `a, b, c`, `1/a = 1/b + 1/c` iff `b * c = a * (b + c)`. -/
theorem unit_fraction_eq_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (1 : ℚ) / a = (1 : ℚ) / b + (1 : ℚ) / c ↔ b * c = a * (b + c) := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  constructor
  · intro h
    have hq : (b : ℚ) * c = a * (b + c) := by
      have h1 : (1 : ℚ) / a * ((a : ℚ) * b * c) = ((1 : ℚ) / b + (1 : ℚ) / c) * ((a : ℚ) * b * c) :=
        congrArg (fun x : ℚ => x * ((a : ℚ) * b * c)) h
      field_simp at h1
      linarith
    exact_mod_cast hq
  · intro h
    have hq : (b : ℚ) * c = a * (b + c) := by exact_mod_cast h
    field_simp
    linarith

/-- Exact 2-adic parity obstruction: if `a` and `b` are both odd positive integers, then
`1/a = 1/b + 1/c` has NO positive integer solution `c` whatsoever (regardless of `c`'s parity). -/
theorem no_unit_fraction_of_odd_odd {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_odd : a % 2 = 1) (hb_odd : b % 2 = 1) :
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c := by
  intro heq
  have hnat : b * c = a * (b + c) := (unit_fraction_eq_iff ha hb hc).mp heq
  have hmod : (b * c) % 2 = (a * (b + c)) % 2 := congrArg (· % 2) hnat
  rw [Nat.mul_mod b c 2, Nat.mul_mod a (b + c) 2, Nat.add_mod b c 2, ha_odd, hb_odd] at hmod
  omega

/-- Symmetric parity obstruction when `a` and `c` are both odd. -/
lemma no_unit_fraction_of_odd_right {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_odd : a % 2 = 1) (hc_odd : c % 2 = 1) :
    (1 : ℚ) / a ≠ (1 : ℚ) / b + (1 : ℚ) / c := by
  intro heq
  apply no_unit_fraction_of_odd_odd ha hc hb ha_odd hc_odd
  linarith

/-! ## Section 3: Odd Set, Upper-Half Set, and Stijn Cambie's `5/8` Construction -/

/-- All odd integers in `{1, ..., N}`. -/
def oddSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x => x % 2 = 1)

/-- The upper-half interval `(N/2, N]`. -/
def upperHalfSet (N : ℕ) : Finset ℕ :=
  Finset.Icc (N / 2 + 1) N

/-- Stijn Cambie's construction: all odd integers `≤ N/4` together with `(N/2, N]`. -/
def cambieSet (N : ℕ) : Finset ℕ :=
  oddSet (N / 4) ∪ upperHalfSet N

/-- `oddSet N` contains no unit-fraction triple. -/
theorem oddSet_noUnitFractionTriple (N : ℕ) : NoUnitFractionTriple (oddSet N) := by
  intro a ha b hb c hc _ _ _
  simp only [oddSet, mem_filter, mem_Icc] at ha hb hc
  exact no_unit_fraction_of_odd_odd (by omega) (by omega) (by omega) ha.2 hb.2

/-- `upperHalfSet N` contains no unit-fraction triple. -/
theorem upperHalfSet_noUnitFractionTriple (N : ℕ) : NoUnitFractionTriple (upperHalfSet N) := by
  intro a ha b hb c hc _ _ _
  simp only [upperHalfSet, mem_Icc] at ha hb hc
  intro heq
  have hnat : b * c = a * (b + c) :=
    (unit_fraction_eq_iff (by omega) (by omega) (by omega)).mp heq
  have h2a : N < 2 * a := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hb_le : b ≤ N := hb.2
  have hc_le : c ≤ N := hc.2
  nlinarith

/-- Cambie's set `cambieSet N` is a subset of `Icc 1 N`. -/
lemma cambieSet_subset (N : ℕ) : cambieSet N ⊆ Finset.Icc 1 N := by
  intro x hx
  simp only [cambieSet, oddSet, upperHalfSet, mem_union, mem_filter, mem_Icc] at hx ⊢
  omega

/-- Cambie's set `cambieSet N` contains NO unit-fraction triple (4-case parity + reciprocal
elimination). -/
theorem cambieSet_noUnitFractionTriple (N : ℕ) : NoUnitFractionTriple (cambieSet N) := by
  intro a ha b hb c hc _ _ _
  simp only [cambieSet, oddSet, upperHalfSet, mem_union, mem_filter, mem_Icc] at ha hb hc
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hb_le : b ≤ N := by omega
  have hc_le : c ≤ N := by omega
  rcases ha with ⟨⟨_, ha_le4⟩, ha_odd⟩ | ⟨ha_gt, _⟩
  · -- Case `a` is odd and `a ≤ N / 4`
    rcases hb with ⟨_, hb_odd⟩ | ⟨hb_gt, _⟩
    · exact no_unit_fraction_of_odd_odd ha_pos hb_pos hc_pos ha_odd hb_odd
    · rcases hc with ⟨_, hc_odd⟩ | ⟨hc_gt, _⟩
      · exact no_unit_fraction_of_odd_right ha_pos hb_pos hc_pos ha_odd hc_odd
      · -- Both `b > N / 2` and `c > N / 2`, while `4 * a ≤ N`
        intro heq
        have hnat : b * c = a * (b + c) := (unit_fraction_eq_iff ha_pos hb_pos hc_pos).mp heq
        have h2ab : 2 * a < b := by omega
        have h2ac : 2 * a < c := by omega
        nlinarith
  · -- Case `a > N / 2`: impossible since `b, c ≤ N`
    intro heq
    have hnat : b * c = a * (b + c) := (unit_fraction_eq_iff ha_pos hb_pos hc_pos).mp heq
    have h2a : N < 2 * a := by omega
    nlinarith

/-- Cardinality lower bound for `oddSet M`: `M / 2 ≤ (oddSet M).card`. -/
lemma oddSet_card_ge (M : ℕ) : M / 2 ≤ (oddSet M).card := by
  let emb : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun i j h => by dsimp only at h; omega⟩
  have hsub : (Finset.range (M / 2)).map emb ⊆ oddSet M := by
    intro x hx
    rcases mem_map.mp hx with ⟨i, hi, rfl⟩
    simp only [mem_range] at hi
    simp only [oddSet, mem_filter, mem_Icc, emb]
    change (1 ≤ 2 * i + 1 ∧ 2 * i + 1 ≤ M) ∧ (2 * i + 1) % 2 = 1
    omega
  calc
    M / 2 = ((Finset.range (M / 2)).map emb).card := by simp
    _ ≤ (oddSet M).card := Finset.card_le_card hsub

/-- Exact cardinality lower bound for Cambie's set: `N / 8 + (N - N / 2) ≤ (cambieSet N).card`. -/
theorem cambieSet_card_ge (N : ℕ) : N / 8 + (N - N / 2) ≤ (cambieSet N).card := by
  have hdisj : Disjoint (oddSet (N / 4)) (upperHalfSet N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [oddSet, upperHalfSet, mem_filter, mem_Icc] at hx1 hx2
    omega
  rw [cambieSet, Finset.card_union_of_disjoint hdisj]
  have h1 : N / 8 ≤ (oddSet (N / 4)).card := by
    have h := oddSet_card_ge (N / 4)
    have hdiv : N / 4 / 2 = N / 8 := by omega
    omega
  have h2 : (upperHalfSet N).card = N - N / 2 := by
    simp only [upperHalfSet, Nat.card_Icc]
    omega
  omega

/-- Concrete lower bound `f(N) ≥ (5/8) N - 2` for every `N`. -/
theorem erdos_302_cambie_explicit (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) (N : ℕ) :
    (5 : ℝ) / 8 * N - 2 ≤ f N := by
  have hmem : (cambieSet N).card ∈
      {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionTriple A ∧ A.card = k} :=
    ⟨cambieSet N, cambieSet_subset N, cambieSet_noUnitFractionTriple N, rfl⟩
  have hle : (cambieSet N).card ≤ f N := (hf N).2 hmem
  have hcard : N / 8 + (N - N / 2) ≤ f N := le_trans (cambieSet_card_ge N) hle
  have hnat_ineq : 5 * N ≤ 8 * (N / 8 + (N - N / 2)) + 16 := by omega
  have hreal : (5 : ℝ) * N ≤ 8 * ((f N : ℝ)) + 16 := by
    have hcast : (5 * N : ℝ) ≤ (8 * (N / 8 + (N - N / 2)) + 16 : ℕ) := by exact_mod_cast hnat_ineq
    have hfcast : ((N / 8 + (N - N / 2) : ℕ) : ℝ) ≤ (f N : ℝ) := by exact_mod_cast hcard
    push_cast at hcast hfcast
    linarith
  linarith

/-- **Verbatim Closure 1 (`erdos_302.variants.lower_five_eighths`):**
Stijn Cambie's lower bound $f(N) \ge (5/8 - \varepsilon) N$ eventually. -/
theorem erdos_302_lower_five_eighths (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((5 : ℝ) / 8 - ε) * N ≤ f N := by
  rw [Filter.eventually_atTop]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / ε)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := erdos_302_cambie_explicit f hf N
  have hNreal : (2 : ℝ) / ε < N := lt_of_lt_of_le hN0 (by exact_mod_cast hN)
  have h2 : (2 : ℝ) ≤ ε * N := by
    have := (div_lt_iff₀ hε).mp hNreal
    linarith
  linarith

/-- **Verbatim Closure 2 (`erdos_302.variants.lower_half`):**
$f(N) \ge (1/2 - \varepsilon) N$ eventually. -/
theorem erdos_302_lower_half (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((1 : ℝ) / 2 - ε) * N ≤ f N := by
  filter_upwards [erdos_302_lower_five_eighths f hf ε hε] with N hN
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- **Verbatim Closure 3 (`erdos_302.parts.ii`):**
Disproof of $f(N) = (1/2 + o(1)) N$ since $5/8 > 1/2$. -/
theorem erdos_302_parts_ii (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ¬ Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 ((1 : ℝ) / 2)) := by
  intro htend
  have h_upper : ∀ᶠ N : ℕ in atTop, (f N : ℝ) / N < 9 / 16 :=
    htend.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 9 / 16))
  have h_lower : ∀ᶠ N : ℕ in atTop, ((5 : ℝ) / 8 - 1 / 32) * N ≤ f N :=
    erdos_302_lower_five_eighths f hf (1 / 32) (by norm_num)
  have h_pos : ∀ᶠ N : ℕ in atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  obtain ⟨N, h1, h2, h3⟩ := (h_upper.and (h_lower.and h_pos)).exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdiv : (5 : ℝ) / 8 - 1 / 32 ≤ (f N : ℝ) / N := (le_div_iff₀ hNpos).mpr h2
  linarith

/-! ## Section 4: Wouter van Doorn's `9/10` Upper Bound via Disjoint `p`-adic Stratified Triples -/

/-- General disjoint-triple packing upper bound: if `I` indexes pairwise disjoint subsets
`t i ⊆ Icc 1 N` none of which is contained in `A`, then `I.card + A.card ≤ N`. -/
theorem card_le_sub_of_disjoint_triples {ι : Type*}
    (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (I : Finset ι) (t : ι → Finset ℕ)
    (ht_sub : ∀ i ∈ I, t i ⊆ Finset.Icc 1 N)
    (ht_miss : ∀ i ∈ I, ∃ x ∈ t i, x ∉ A)
    (ht_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (t i) (t j)) :
    I.card + A.card ≤ N := by
  classical
  let witness : ι → ℕ := fun i =>
    if h : i ∈ I then Classical.choose (ht_miss i h) else 0
  have hw_mem : ∀ i ∈ I, witness i ∈ t i ∧ witness i ∉ A := by
    intro i hi
    simp only [witness, dif_pos hi]
    exact Classical.choose_spec (ht_miss i hi)
  have hw_inj : Set.InjOn witness (I : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    have hd := ht_disj i hi j hj hne
    have hi_mem := (hw_mem i hi).1
    have hj_mem := (hw_mem j hj).1
    rw [heq] at hi_mem
    exact Finset.disjoint_left.mp hd hi_mem hj_mem
  have himg_sub : I.image witness ⊆ Finset.Icc 1 N \ A := by
    intro x hx
    rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    exact mem_sdiff.mpr ⟨ht_sub i hi (hw_mem i hi).1, (hw_mem i hi).2⟩
  have hcard_img : (I.image witness).card = I.card := Finset.card_image_of_injOn hw_inj
  have hle : I.card ≤ (Finset.Icc 1 N \ A).card := by
    rw [← hcard_img]
    exact Finset.card_le_card himg_sub
  have hsdiff : (Finset.Icc 1 N \ A).card + A.card = (Finset.Icc 1 N).card :=
    Finset.card_sdiff_add_card_eq_card hA
  have hIcc : (Finset.Icc 1 N).card = N := by simp
  omega

/-- Coprime residue-block counting lemma: for any `q ≥ 1` and `X : ℕ`, the number of integers
in `Icc 1 X` coprime to `q` is at least `(X / q) * Nat.totient q`. -/
lemma card_coprime_Icc_ge (q X : ℕ) (hq : 0 < q) :
    (X / q) * Nat.totient q ≤ ((Finset.Icc 1 X).filter fun m => Nat.Coprime m q).card := by
  let R := (Finset.range q).filter (fun r => Nat.Coprime r q)
  have hR_card : R.card = Nat.totient q := by
    rw [Nat.totient]
    congr 1
    ext r
    simp [R, Nat.coprime_comm]
  let f : ℕ × ℕ → ℕ := fun p => p.1 * q + p.2 + (if p.2 = 0 then q else 0)
  -- Simpler: for `q ≥ 2`, `0` is not coprime to `q`, so `r ∈ R` satisfies `1 ≤ r < q`!
  -- Actually `q = 1` is trivial; handle `q = 1` and `q ≥ 2` separately.
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · have hq2 : 2 ≤ q := by omega
    have hr_pos : ∀ r ∈ R, 1 ≤ r ∧ r < q := by
      intro r hr
      simp only [R, mem_filter, mem_range] at hr
      refine ⟨?_, hr.1⟩
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      have : q = 1 := by simpa [Nat.coprime_zero_left] using hr.2
      omega
    let g : ℕ × ℕ → ℕ := fun p => p.1 * q + p.2
    have hg_inj : Set.InjOn g ((Finset.range (X / q) ×ˢ R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      simp only [mem_coe, mem_product, mem_range] at hp1 hp2
      have h1 := hr_pos p1.2 hp1.2
      have h2 := hr_pos p2.2 hp2.2
      have hq_eq : p1.1 = p2.1 := by
        have d1 : (p1.1 * q + p1.2) / q = p1.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt h1.2, zero_add]
        have d2 : (p2.1 * q + p2.2) / q = p2.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt h2.2, zero_add]
        rw [← d1, ← d2]
        exact congrArg (· / q) heq
      have hr_eq : p1.2 = p2.2 := by
        simp only [g] at heq
        rw [hq_eq] at heq
        omega
      exact Prod.ext hq_eq hr_eq
    have hg_sub : (Finset.range (X / q) ×ˢ R).image g ⊆
        (Finset.Icc 1 X).filter fun m => Nat.Coprime m q := by
      intro m hm
      rcases mem_image.mp hm with ⟨⟨j, r⟩, hjr, rfl⟩
      simp only [mem_product, mem_range] at hjr
      have hr := hr_pos r hjr.2
      have hcop_r : Nat.Coprime r q := (mem_filter.mp hjr.2).2
      have hcop_m : Nat.Coprime (j * q + r) q := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.coprime_add_mul_left_left]
        exact hcop_r
      have hm_le : j * q + r ≤ X := by
        have h1 : (j + 1) * q ≤ (X / q) * q := Nat.mul_le_mul_right q (by omega)
        have h2 : (X / q) * q ≤ X := Nat.div_mul_le_self X q
        nlinarith
      simp only [mem_filter, mem_Icc, g]
      exact ⟨⟨by omega, hm_le⟩, hcop_m⟩
    calc
      (X / q) * Nat.totient q = (Finset.range (X / q) ×ˢ R).card := by
        rw [Finset.card_product, Finset.card_range, hR_card]
      _ = ((Finset.range (X / q) ×ˢ R).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ ((Finset.Icc 1 X).filter fun m => Nat.Coprime m q).card := Finset.card_le_card hg_sub

/-- Factorization helper: if `p` is prime and `p ∤ m`, then `(p^e * m).factorization p = e`. -/
lemma factorization_prime_pow_mul {p e m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hndvd : ¬ p ∣ m) :
    (p ^ e * m).factorization p = e := by
  rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- Coprime-to-6 factorization helper: `v_2(2^(2a) * 3^(2b) * m) = 2a` and `v_3 = 2b`. -/
lemma fam1_factorization {a b m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m 6) :
    (2 ^ (2 * a) * 3 ^ (2 * b) * m).factorization 2 = 2 * a ∧
    (2 ^ (2 * a) * 3 ^ (2 * b) * m).factorization 3 = 2 * b := by
  have hm0 : m ≠ 0 := by omega
  have h2m : ¬ 2 ∣ m := fun h => by
    have h2 : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by decide)
    rw [hcop.gcd_eq_one] at h2
    omega
  have h3m : ¬ 3 ∣ m := fun h => by
    have h3 : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by decide)
    rw [hcop.gcd_eq_one] at h3
    omega
  have h2_3 : ¬ 2 ∣ 3 ^ (2 * b) * m := by
    rw [Nat.Prime.dvd_mul Nat.prime_two]
    rintro (h | h)
    · have := Nat.prime_two.dvd_of_dvd_pow h; omega
    · exact h2m h
  have h3_2 : ¬ 3 ∣ 2 ^ (2 * a) * m := by
    rw [Nat.Prime.dvd_mul Nat.prime_three]
    rintro (h | h)
    · have := Nat.prime_three.dvd_of_dvd_pow h; omega
    · exact h3m h
  constructor
  · rw [mul_assoc]
    exact factorization_prime_pow_mul Nat.prime_two (mul_ne_zero (by positivity) hm0) h2_3
  · have heq : 2 ^ (2 * a) * 3 ^ (2 * b) * m = 3 ^ (2 * b) * (2 ^ (2 * a) * m) := by ring
    rw [heq]
    exact factorization_prime_pow_mul Nat.prime_three (mul_ne_zero (by positivity) hm0) h3_2

/-- Coprime-to-30 factorization helper: `v_2 = 4a`, `v_3 = 2b`, `v_5 = 2c`. -/
lemma fam2_factorization {a b c m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m 30) :
    (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) * m).factorization 2 = 4 * a ∧
    (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) * m).factorization 3 = 2 * b ∧
    (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) * m).factorization 5 = 2 * c := by
  have hm0 : m ≠ 0 := by omega
  have h2m : ¬ 2 ∣ m := fun h => by
    have h2 : 2 ∣ Nat.gcd m 30 := Nat.dvd_gcd h (by decide)
    rw [hcop.gcd_eq_one] at h2; omega
  have h3m : ¬ 3 ∣ m := fun h => by
    have h3 : 3 ∣ Nat.gcd m 30 := Nat.dvd_gcd h (by decide)
    rw [hcop.gcd_eq_one] at h3; omega
  have h5m : ¬ 5 ∣ m := fun h => by
    have h5 : 5 ∣ Nat.gcd m 30 := Nat.dvd_gcd h (by decide)
    rw [hcop.gcd_eq_one] at h5; omega
  have hprime5 : Nat.Prime 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have heq : 2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) * m =
        2 ^ (4 * a) * (3 ^ (2 * b) * 5 ^ (2 * c) * m) := by ring
    rw [heq]
    refine factorization_prime_pow_mul Nat.prime_two (by positivity) ?_
    rw [Nat.Prime.dvd_mul Nat.prime_two, Nat.Prime.dvd_mul Nat.prime_two]
    rintro ((h | h) | h)
    · have := Nat.prime_two.dvd_of_dvd_pow h; omega
    · have := Nat.prime_two.dvd_of_dvd_pow h; omega
    · exact h2m h
  · have heq : 2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) * m =
        3 ^ (2 * b) * (2 ^ (4 * a) * 5 ^ (2 * c) * m) := by ring
    rw [heq]
    refine factorization_prime_pow_mul Nat.prime_three (by positivity) ?_
    rw [Nat.Prime.dvd_mul Nat.prime_three, Nat.Prime.dvd_mul Nat.prime_three]
    rintro ((h | h) | h)
    · have := Nat.prime_three.dvd_of_dvd_pow h; omega
    · have := Nat.prime_three.dvd_of_dvd_pow h; omega
    · exact h3m h
  · have heq : 2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) * m =
        5 ^ (2 * c) * (2 ^ (4 * a) * 3 ^ (2 * b) * m) := by ring
    rw [heq]
    refine factorization_prime_pow_mul hprime5 (by positivity) ?_
    rw [Nat.Prime.dvd_mul hprime5, Nat.Prime.dvd_mul hprime5]
    rintro ((h | h) | h)
    · have := hprime5.dvd_of_dvd_pow h; omega
    · have := hprime5.dvd_of_dvd_pow h; omega
    · exact h5m h

/-- Family 1 index set (density `→ 1/12` as `M, N → ∞`): integers `k = 2^(2a) * 3^(2b) * m ≤ N/6`
with `a, b < M`, `1 ≤ m`, and `Nat.Coprime m 6`. -/
def fam1Indices (N M : ℕ) : Finset ℕ :=
  (Finset.range M ×ˢ Finset.range M).biUnion fun ab =>
    ((Finset.Icc 1 (N / (6 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2))))).filter
      fun m => Nat.Coprime m 6).image fun m => 2 ^ (2 * ab.1) * 3 ^ (2 * ab.2) * m

/-- Family 2 index set (density `→ 1/60` as `M, N → ∞`): integers
`k = 2^(4a) * 3^(2b) * 5^(2c) * m ≤ N/20` with `a, b, c < M`, `1 ≤ m`, and `Nat.Coprime m 30`. -/
def fam2Indices (N M : ℕ) : Finset ℕ :=
  ((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M).biUnion fun abc =>
    ((Finset.Icc 1 (N / (20 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2))))).filter
      fun m => Nat.Coprime m 30).image fun m =>
        2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2) * m

/-- Characterization of elements in `fam1Indices N M`. -/
lemma mem_fam1Indices_props {N M k : ℕ} (hk : k ∈ fam1Indices N M) :
    1 ≤ k ∧ 6 * k ≤ N ∧ k.factorization 2 % 2 = 0 ∧ k.factorization 3 % 2 = 0 := by
  simp only [fam1Indices, mem_biUnion, mem_product, mem_range, mem_image, mem_filter, mem_Icc] at hk
  rcases hk with ⟨⟨a, b⟩, ⟨_, _⟩, m, ⟨⟨hm1, hm2⟩, hcop⟩, rfl⟩
  dsimp only at hm2 ⊢
  have hfac := fam1_factorization (a := a) (b := b) hm1 hcop
  have hk_pos : 1 ≤ 2 ^ (2 * a) * 3 ^ (2 * b) * m :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (by omega)
  refine ⟨hk_pos, ?_, by omega, by omega⟩
  have hmul : (6 * (2 ^ (2 * a) * 3 ^ (2 * b))) * m ≤
      (6 * (2 ^ (2 * a) * 3 ^ (2 * b))) * (N / (6 * (2 ^ (2 * a) * 3 ^ (2 * b)))) :=
    Nat.mul_le_mul_left _ hm2
  have hdiv := Nat.mul_div_le N (6 * (2 ^ (2 * a) * 3 ^ (2 * b)))
  linarith

/-- Characterization of elements in `fam2Indices N M`. -/
lemma mem_fam2Indices_props {N M k : ℕ} (hk : k ∈ fam2Indices N M) :
    1 ≤ k ∧ 20 * k ≤ N ∧ k.factorization 2 % 4 = 0 ∧
      k.factorization 3 % 2 = 0 ∧ k.factorization 5 % 2 = 0 := by
  simp only [fam2Indices, mem_biUnion, mem_product, mem_range, mem_image, mem_filter, mem_Icc] at hk
  rcases hk with ⟨⟨⟨a, b⟩, c⟩, ⟨⟨_, _⟩, _⟩, m, ⟨⟨hm1, hm2⟩, hcop⟩, rfl⟩
  dsimp only at hm2 ⊢
  have hfac := fam2_factorization (a := a) (b := b) (c := c) hm1 hcop
  have hk_pos : 1 ≤ 2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c) * m :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (by omega)
  refine ⟨hk_pos, ?_, by omega, by omega, by omega⟩
  have hmul : (20 * (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c))) * m ≤
      (20 * (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c))) *
        (N / (20 * (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c)))) :=
    Nat.mul_le_mul_left _ hm2
  have hdiv := Nat.mul_div_le N (20 * (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c)))
  linarith

/-- The combined unit-fraction triple map on `ℕ ⊕ ℕ`:
`Sum.inl k ↦ {2k, 3k, 6k}` and `Sum.inr k ↦ {4k, 5k, 20k}`. -/
def tripleOfIndex : ℕ ⊕ ℕ → Finset ℕ
  | Sum.inl k => {2 * k, 3 * k, 6 * k}
  | Sum.inr k => {4 * k, 5 * k, 20 * k}

/-- Helper: multiplying a positive `k` by a prime shifts its `p`-adic valuation by `+1` and leaves
all other prime valuations unchanged. -/
lemma factorization_mul_const {c k p : ℕ} (hc : c ≠ 0) (hk : k ≠ 0) :
    (c * k).factorization p = c.factorization p + k.factorization p := by
  rw [Nat.factorization_mul hc hk, Finsupp.add_apply]

/-- Concrete prime factorizations of the six slot multipliers `2, 3, 6, 4, 5, 20`. -/
lemma small_factorizations :
    (2 : ℕ).factorization 2 = 1 ∧ (2 : ℕ).factorization 3 = 0 ∧
    (3 : ℕ).factorization 2 = 0 ∧ (3 : ℕ).factorization 3 = 1 ∧
    (6 : ℕ).factorization 2 = 1 ∧ (6 : ℕ).factorization 3 = 1 ∧
    (4 : ℕ).factorization 2 = 2 ∧ (4 : ℕ).factorization 3 = 0 ∧ (4 : ℕ).factorization 5 = 0 ∧
    (5 : ℕ).factorization 2 = 0 ∧ (5 : ℕ).factorization 3 = 0 ∧ (5 : ℕ).factorization 5 = 1 ∧
    (20 : ℕ).factorization 2 = 2 ∧ (20 : ℕ).factorization 3 = 0 ∧ (20 : ℕ).factorization 5 = 1 := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have h5 : Nat.Prime 5 := by decide
  have f22 : (2 : ℕ).factorization 2 = 1 := by rw [h2.factorization, Finsupp.single_eq_same]
  have f23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have f32 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have f33 : (3 : ℕ).factorization 3 = 1 := by rw [h3.factorization, Finsupp.single_eq_same]
  have f52 : (5 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have f53 : (5 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have f55 : (5 : ℕ).factorization 5 = 1 := by rw [h5.factorization, Finsupp.single_eq_same]
  have f42 : (4 : ℕ).factorization 2 = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, h2.factorization_pow, Finsupp.single_eq_same]
  have f43 : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have f45 : (4 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have f62 : (6 : ℕ).factorization 2 = 1 := by
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this, factorization_mul_const (by decide) (by decide), f22, f32]
  have f63 : (6 : ℕ).factorization 3 = 1 := by
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this, factorization_mul_const (by decide) (by decide), f23, f33]
  have f202 : (20 : ℕ).factorization 2 = 2 := by
    have : (20 : ℕ) = 4 * 5 := by norm_num
    rw [this, factorization_mul_const (by decide) (by decide), f42, f52]
  have f203 : (20 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have f205 : (20 : ℕ).factorization 5 = 1 := by
    have : (20 : ℕ) = 4 * 5 := by norm_num
    rw [this, factorization_mul_const (by decide) (by decide), f45, f55]
  exact ⟨f22, f23, f32, f33, f62, f63, f42, f43, f45, f52, f53, f55, f202, f203, f205⟩

/-- **Complete Pairwise Disjointness of Both Families:**
All triples `{2k, 3k, 6k}` (`k ∈ fam1Indices N M`) and `{4k, 5k, 20k}` (`k ∈ fam2Indices N M`)
are pairwise disjoint across ALL indices in `fam1Indices N M ⊔ fam2Indices N M`. -/
theorem tripleOfIndex_pairwise_disjoint (N M : ℕ) :
    let I := (fam1Indices N M).disjSum (fam2Indices N M)
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (tripleOfIndex i) (tripleOfIndex j) := by
  intro I i hi j hj hne
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have sf := small_factorizations
  rcases i with k1 | k1 <;> rcases j with k2 | k2
  · -- Both in Family 1
    have hi1 : k1 ∈ fam1Indices N M := Finset.inl_mem_disjSum.mp hi
    have hj1 : k2 ∈ fam1Indices N M := Finset.inl_mem_disjSum.mp hj
    have p1 := mem_fam1Indices_props hi1
    have p2 := mem_fam1Indices_props hj1
    have hk10 : k1 ≠ 0 := by omega
    have hk20 : k2 ≠ 0 := by omega
    simp only [tripleOfIndex, mem_insert, mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h
    · exact hne (congrArg Sum.inl (by omega))
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 2 ≠ 0) hk10,
        factorization_mul_const (by decide : 3 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 2 ≠ 0) hk10,
        factorization_mul_const (by decide : 6 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 3 ≠ 0) hk10,
        factorization_mul_const (by decide : 2 ≠ 0) hk20, sf] at this; omega
    · exact hne (congrArg Sum.inl (by omega))
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 3 ≠ 0) hk10,
        factorization_mul_const (by decide : 6 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 6 ≠ 0) hk10,
        factorization_mul_const (by decide : 2 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 6 ≠ 0) hk10,
        factorization_mul_const (by decide : 3 ≠ 0) hk20, sf] at this; omega
    · exact hne (congrArg Sum.inl (by omega))
  · -- Family 1 vs Family 2: separated by `(v_2 % 2, v_3 % 2)`!
    have hi1 : k1 ∈ fam1Indices N M := Finset.inl_mem_disjSum.mp hi
    have hj2 : k2 ∈ fam2Indices N M := Finset.inr_mem_disjSum.mp hj
    have p1 := mem_fam1Indices_props hi1
    have p2 := mem_fam2Indices_props hj2
    have hk10 : k1 ≠ 0 := by omega
    have hk20 : k2 ≠ 0 := by omega
    simp only [tripleOfIndex, mem_insert, mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 2 ≠ 0) hk10,
        factorization_mul_const (by decide : 4 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 2 ≠ 0) hk10,
        factorization_mul_const (by decide : 5 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 2 ≠ 0) hk10,
        factorization_mul_const (by decide : 20 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 3 ≠ 0) hk10,
        factorization_mul_const (by decide : 4 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 3 ≠ 0) hk10,
        factorization_mul_const (by decide : 5 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 3 ≠ 0) hk10,
        factorization_mul_const (by decide : 20 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 6 ≠ 0) hk10,
        factorization_mul_const (by decide : 4 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 6 ≠ 0) hk10,
        factorization_mul_const (by decide : 5 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 6 ≠ 0) hk10,
        factorization_mul_const (by decide : 20 ≠ 0) hk20, sf] at this; omega
  · -- Family 2 vs Family 1: symmetric
    have hi2 : k1 ∈ fam2Indices N M := Finset.inr_mem_disjSum.mp hi
    have hj1 : k2 ∈ fam1Indices N M := Finset.inl_mem_disjSum.mp hj
    have p1 := mem_fam2Indices_props hi2
    have p2 := mem_fam1Indices_props hj1
    have hk10 : k1 ≠ 0 := by omega
    have hk20 : k2 ≠ 0 := by omega
    simp only [tripleOfIndex, mem_insert, mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 4 ≠ 0) hk10,
        factorization_mul_const (by decide : 2 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 4 ≠ 0) hk10,
        factorization_mul_const (by decide : 3 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 4 ≠ 0) hk10,
        factorization_mul_const (by decide : 6 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 5 ≠ 0) hk10,
        factorization_mul_const (by decide : 2 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 5 ≠ 0) hk10,
        factorization_mul_const (by decide : 3 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 5 ≠ 0) hk10,
        factorization_mul_const (by decide : 6 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 20 ≠ 0) hk10,
        factorization_mul_const (by decide : 2 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 3 % 2) h
      simp only [factorization_mul_const (by decide : 20 ≠ 0) hk10,
        factorization_mul_const (by decide : 3 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 2) h
      simp only [factorization_mul_const (by decide : 20 ≠ 0) hk10,
        factorization_mul_const (by decide : 6 ≠ 0) hk20, sf] at this; omega
  · -- Both in Family 2: separated by `(v_2 % 4, v_5 % 2)`!
    have hi2 : k1 ∈ fam2Indices N M := Finset.inr_mem_disjSum.mp hi
    have hj2 : k2 ∈ fam2Indices N M := Finset.inr_mem_disjSum.mp hj
    have p1 := mem_fam2Indices_props hi2
    have p2 := mem_fam2Indices_props hj2
    have hk10 : k1 ≠ 0 := by omega
    have hk20 : k2 ≠ 0 := by omega
    simp only [tripleOfIndex, mem_insert, mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h
    · exact hne (congrArg Sum.inr (by omega))
    · have := congrArg (fun n => n.factorization 2 % 4) h
      simp only [factorization_mul_const (by decide : 4 ≠ 0) hk10,
        factorization_mul_const (by decide : 5 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 5 % 2) h
      simp only [factorization_mul_const (by decide : 4 ≠ 0) hk10,
        factorization_mul_const (by decide : 20 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 4) h
      simp only [factorization_mul_const (by decide : 5 ≠ 0) hk10,
        factorization_mul_const (by decide : 4 ≠ 0) hk20, sf] at this; omega
    · exact hne (congrArg Sum.inr (by omega))
    · have := congrArg (fun n => n.factorization 2 % 4) h
      simp only [factorization_mul_const (by decide : 5 ≠ 0) hk10,
        factorization_mul_const (by decide : 20 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 5 % 2) h
      simp only [factorization_mul_const (by decide : 20 ≠ 0) hk10,
        factorization_mul_const (by decide : 4 ≠ 0) hk20, sf] at this; omega
    · have := congrArg (fun n => n.factorization 2 % 4) h
      simp only [factorization_mul_const (by decide : 20 ≠ 0) hk10,
        factorization_mul_const (by decide : 5 ≠ 0) hk20, sf] at this; omega
    · exact hne (congrArg Sum.inr (by omega))

/-- Every triple-free set `A` misses at least one element of every indexed triple `tripleOfIndex i`. -/
lemma tripleOfIndex_missed_by_noTriple {N M : ℕ} {A : Finset ℕ} (hA : NoUnitFractionTriple A) :
    ∀ i ∈ (fam1Indices N M).disjSum (fam2Indices N M),
      ∃ x ∈ tripleOfIndex i, x ∉ A := by
  intro i hi
  by_contra hall
  push Not at hall
  rcases i with k | k
  · have hi1 : k ∈ fam1Indices N M := Finset.inl_mem_disjSum.mp hi
    have hk := (mem_fam1Indices_props hi1).1
    have h2 : 2 * k ∈ A := hall (2 * k) (by simp [tripleOfIndex])
    have h3 : 3 * k ∈ A := hall (3 * k) (by simp [tripleOfIndex])
    have h6 : 6 * k ∈ A := hall (6 * k) (by simp [tripleOfIndex])
    have hne := hA (2 * k) h2 (3 * k) h3 (6 * k) h6 (by omega) (by omega) (by omega)
    apply hne
    rw [unit_fraction_eq_iff (by omega) (by omega) (by omega)]
    ring
  · have hi2 : k ∈ fam2Indices N M := Finset.inr_mem_disjSum.mp hi
    have hk := (mem_fam2Indices_props hi2).1
    have h4 : 4 * k ∈ A := hall (4 * k) (by simp [tripleOfIndex])
    have h5 : 5 * k ∈ A := hall (5 * k) (by simp [tripleOfIndex])
    have h20 : 20 * k ∈ A := hall (20 * k) (by simp [tripleOfIndex])
    have hne := hA (4 * k) h4 (5 * k) h5 (20 * k) h20 (by omega) (by omega) (by omega)
    apply hne
    rw [unit_fraction_eq_iff (by omega) (by omega) (by omega)]
    ring

/-- Finite real geometric sum identity: `(1 - r) * ∑ i ∈ range M, r^i = 1 - r^M`. -/
lemma geom_sum_real (r : ℝ) (M : ℕ) :
    (1 - r) * ∑ i ∈ Finset.range M, r ^ i = 1 - r ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Exact real lower bound for `fam1Indices N M`:
`((fam1Indices N M).card : ℝ) ≥ (1/12) * (1 - (1/4)^M) * (1 - (1/9)^M) * N - 2 * M^2`. -/
theorem fam1Indices_card_lower (N M : ℕ) :
    (1 : ℝ) / 12 * (1 - (1 / 4 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) * N - 2 * (M : ℝ) ^ 2 ≤
      ((fam1Indices N M).card : ℝ) := by
  -- Disjointness across `(a, b) ∈ range M ×ˢ range M` via `(v_2, v_3)`
  have hdisj : Set.PairwiseDisjoint ((Finset.range M ×ˢ Finset.range M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      (fun ab => ((Finset.Icc 1 (N / (6 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2))))).filter
        fun m => Nat.Coprime m 6).image fun m => 2 ^ (2 * ab.1) * 3 ^ (2 * ab.2) * m) := by
    intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_image, mem_filter, mem_Icc] at hx1 hx2
    rcases hx1 with ⟨m1, ⟨⟨hm1, _⟩, hc1⟩, rfl⟩
    rcases hx2 with ⟨m2, ⟨⟨hm2, _⟩, hc2⟩, heq⟩
    have f1 := fam1_factorization (a := p1.1) (b := p1.2) hm1 hc1
    have f2 := fam1_factorization (a := p2.1) (b := p2.2) hm2 hc2
    rw [heq] at f2
    exact hne (Prod.ext (by omega) (by omega))
  rw [fam1Indices, Finset.card_biUnion hdisj]
  -- Each fiber has exact cardinality equal to the filtered Icc (multiplication is injective)
  have hfiber : ∀ ab ∈ Finset.range M ×ˢ Finset.range M,
      2 * (N / (36 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)))) ≤
        (((Finset.Icc 1 (N / (6 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2))))).filter
          fun m => Nat.Coprime m 6).image fun m => 2 ^ (2 * ab.1) * 3 ^ (2 * ab.2) * m).card := by
    intro ab _
    have hinj : Function.Injective (fun m => 2 ^ (2 * ab.1) * 3 ^ (2 * ab.2) * m) :=
      mul_right_injective₀ (by positivity)
    rw [Finset.card_image_of_injective _ hinj]
    have htot6 : Nat.totient 6 = 2 := by decide
    have hcop := card_coprime_Icc_ge 6 (N / (6 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)))) (by decide)
    rw [htot6, Nat.div_div_eq_div_mul] at hcop
    have heq36 : 6 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)) * 6 =
        36 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)) := by ring
    rw [heq36] at hcop
    linarith
  have hsum_nat : ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
      2 * (N / (36 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)))) ≤
      ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
        (((Finset.Icc 1 (N / (6 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2))))).filter
          fun m => Nat.Coprime m 6).image fun m => 2 ^ (2 * ab.1) * 3 ^ (2 * ab.2) * m).card :=
    Finset.sum_le_sum hfiber
  have hterm_real : ∀ ab : ℕ × ℕ,
      (N : ℝ) / (18 * (4 : ℝ) ^ ab.1 * (9 : ℝ) ^ ab.2) - 2 ≤
        ((2 * (N / (36 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)))) : ℕ) : ℝ) := by
    intro ⟨a, b⟩
    set D : ℕ := 36 * (2 ^ (2 * a) * 3 ^ (2 * b))
    have hD_pos : 0 < D := by positivity
    have hD_real : (D : ℝ) = 36 * (4 : ℝ) ^ a * (9 : ℝ) ^ b := by
      have h2 : (2 : ℝ) ^ (2 * a) = (4 : ℝ) ^ a := by rw [pow_mul]; norm_num
      have h3 : (3 : ℝ) ^ (2 * b) = (9 : ℝ) ^ b := by rw [pow_mul]; norm_num
      dsimp only [D]
      push_cast
      rw [h2, h3]
      ring
    have hdiv_bound : (N : ℝ) / (D : ℝ) - 1 ≤ ((N / D : ℕ) : ℝ) := by
      have hlt : N < (N / D + 1) * D := by
        have := Nat.lt_div_mul_add hD_pos (a := N)
        nlinarith
      have hlt_r : (N : ℝ) < ((N / D : ℕ) + 1) * (D : ℝ) := by exact_mod_cast hlt
      have hD_rpos : (0 : ℝ) < D := by exact_mod_cast hD_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hD_rpos]
      linarith
    push_cast
    have hD_rpos : (0 : ℝ) < D := by exact_mod_cast hD_pos
    have hmul : 2 * ((N : ℝ) / (D : ℝ) - 1) ≤ 2 * ((N / D : ℕ) : ℝ) := by linarith
    have heq : 2 * ((N : ℝ) / (D : ℝ) - 1) = (N : ℝ) / (18 * (4 : ℝ) ^ a * (9 : ℝ) ^ b) - 2 := by
      rw [hD_real]; ring
    linarith
  have hsum_real :
      ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
        ((N : ℝ) / (18 * (4 : ℝ) ^ ab.1 * (9 : ℝ) ^ ab.2) - 2) ≤
      ((∑ ab ∈ Finset.range M ×ˢ Finset.range M,
        (((Finset.Icc 1 (N / (6 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2))))).filter
          fun m => Nat.Coprime m 6).image fun m => 2 ^ (2 * ab.1) * 3 ^ (2 * ab.2) * m).card : ℕ) : ℝ) := by
    calc
      ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
          ((N : ℝ) / (18 * (4 : ℝ) ^ ab.1 * (9 : ℝ) ^ ab.2) - 2)
        ≤ ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
            ((2 * (N / (36 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)))) : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun ab _ => hterm_real ab)
      _ = ((∑ ab ∈ Finset.range M ×ˢ Finset.range M,
            2 * (N / (36 * (2 ^ (2 * ab.1) * 3 ^ (2 * ab.2)))) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast hsum_nat
  -- Evaluate the finite geometric double sum explicitly
  have hgeom :
      ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
        ((N : ℝ) / (18 * (4 : ℝ) ^ ab.1 * (9 : ℝ) ^ ab.2) - 2) =
      (1 : ℝ) / 12 * (1 - (1 / 4 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) * N - 2 * (M : ℝ) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_product, Finset.card_range,
      nsmul_eq_mul]
    have hsplit :
        ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
          (N : ℝ) / (18 * (4 : ℝ) ^ ab.1 * (9 : ℝ) ^ ab.2) =
        ((N : ℝ) / 18) * (∑ a ∈ Finset.range M, (1 / 4 : ℝ) ^ a) *
          (∑ b ∈ Finset.range M, (1 / 9 : ℝ) ^ b) := by
      rw [Finset.sum_product]
      have hrew : ((N : ℝ) / 18) * (∑ a ∈ Finset.range M, (1 / 4 : ℝ) ^ a) *
          (∑ b ∈ Finset.range M, (1 / 9 : ℝ) ^ b) =
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          ((N : ℝ) / 18) * (1 / 4 : ℝ) ^ a * (1 / 9 : ℝ) ^ b := by
        rw [Finset.mul_sum (s := Finset.range M) (a := (N : ℝ) / 18), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      rw [hrew]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [one_div_pow, one_div_pow]
      ring
    rw [hsplit]
    have hg4 := geom_sum_real (1 / 4 : ℝ) M
    have hg9 := geom_sum_real (1 / 9 : ℝ) M
    have hs4 : ∑ a ∈ Finset.range M, (1 / 4 : ℝ) ^ a = 4 / 3 * (1 - (1 / 4 : ℝ) ^ M) := by linarith
    have hs9 : ∑ b ∈ Finset.range M, (1 / 9 : ℝ) ^ b = 9 / 8 * (1 - (1 / 9 : ℝ) ^ M) := by linarith
    rw [hs4, hs9]
    push_cast
    ring
  linarith

/-- Exact real lower bound for `fam2Indices N M`:
`((fam2Indices N M).card : ℝ) ≥ (1/60) * (1 - (1/16)^M) * (1 - (1/9)^M) * (1 - (1/25)^M) * N - 8 * M^3`. -/
theorem fam2Indices_card_lower (N M : ℕ) :
    (1 : ℝ) / 60 * (1 - (1 / 16 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) * (1 - (1 / 25 : ℝ) ^ M) * N
      - 8 * (M : ℝ) ^ 3 ≤ ((fam2Indices N M).card : ℝ) := by
  let S := (Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M
  have hdisj : Set.PairwiseDisjoint (S : Set ((ℕ × ℕ) × ℕ))
      (fun abc => ((Finset.Icc 1 (N / (20 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2))))).filter
        fun m => Nat.Coprime m 30).image fun m =>
          2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2) * m) := by
    intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_image, mem_filter, mem_Icc] at hx1 hx2
    rcases hx1 with ⟨m1, ⟨⟨hm1, _⟩, hc1⟩, rfl⟩
    rcases hx2 with ⟨m2, ⟨⟨hm2, _⟩, hc2⟩, heq⟩
    have f1 := fam2_factorization (a := p1.1.1) (b := p1.1.2) (c := p1.2) hm1 hc1
    have f2 := fam2_factorization (a := p2.1.1) (b := p2.1.2) (c := p2.2) hm2 hc2
    rw [heq] at f2
    exact hne (Prod.ext (Prod.ext (by omega) (by omega)) (by omega))
  rw [fam2Indices, Finset.card_biUnion hdisj]
  have hfiber : ∀ abc ∈ S,
      8 * (N / (600 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2)))) ≤
        (((Finset.Icc 1 (N / (20 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2))))).filter
          fun m => Nat.Coprime m 30).image fun m =>
            2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2) * m).card := by
    intro abc _
    have hinj : Function.Injective
        (fun m => 2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2) * m) :=
      mul_right_injective₀ (by positivity)
    rw [Finset.card_image_of_injective _ hinj]
    have htot30 : Nat.totient 30 = 8 := by decide
    have hcop := card_coprime_Icc_ge 30
      (N / (20 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2)))) (by decide)
    rw [htot30, Nat.div_div_eq_div_mul] at hcop
    have heq600 : 20 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2)) * 30 =
        600 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2)) := by ring
    rw [heq600] at hcop
    linarith
  have hsum_nat := Finset.sum_le_sum hfiber
  have hterm_real : ∀ abc : (ℕ × ℕ) × ℕ,
      (N : ℝ) / (75 * (16 : ℝ) ^ abc.1.1 * (9 : ℝ) ^ abc.1.2 * (25 : ℝ) ^ abc.2) - 8 ≤
        ((8 * (N / (600 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2)))) : ℕ) : ℝ) := by
    intro ⟨⟨a, b⟩, c⟩
    set D : ℕ := 600 * (2 ^ (4 * a) * 3 ^ (2 * b) * 5 ^ (2 * c))
    have hD_pos : 0 < D := by positivity
    have hD_real : (D : ℝ) = 600 * (16 : ℝ) ^ a * (9 : ℝ) ^ b * (25 : ℝ) ^ c := by
      have h2 : (2 : ℝ) ^ (4 * a) = (16 : ℝ) ^ a := by rw [pow_mul]; norm_num
      have h3 : (3 : ℝ) ^ (2 * b) = (9 : ℝ) ^ b := by rw [pow_mul]; norm_num
      have h5 : (5 : ℝ) ^ (2 * c) = (25 : ℝ) ^ c := by rw [pow_mul]; norm_num
      dsimp only [D]
      push_cast
      rw [h2, h3, h5]
      ring
    have hdiv_bound : (N : ℝ) / (D : ℝ) - 1 ≤ ((N / D : ℕ) : ℝ) := by
      have hlt : N < (N / D + 1) * D := by
        have := Nat.lt_div_mul_add hD_pos (a := N)
        nlinarith
      have hlt_r : (N : ℝ) < ((N / D : ℕ) + 1) * (D : ℝ) := by exact_mod_cast hlt
      have hD_rpos : (0 : ℝ) < D := by exact_mod_cast hD_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hD_rpos]
      linarith
    push_cast
    have heq : 8 * ((N : ℝ) / (D : ℝ) - 1) =
        (N : ℝ) / (75 * (16 : ℝ) ^ a * (9 : ℝ) ^ b * (25 : ℝ) ^ c) - 8 := by
      rw [hD_real]; ring
    linarith
  have hsum_real :
      ∑ abc ∈ S,
        ((N : ℝ) / (75 * (16 : ℝ) ^ abc.1.1 * (9 : ℝ) ^ abc.1.2 * (25 : ℝ) ^ abc.2) - 8) ≤
      ((∑ abc ∈ S,
        (((Finset.Icc 1 (N / (20 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2))))).filter
          fun m => Nat.Coprime m 30).image fun m =>
            2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2) * m).card : ℕ) : ℝ) := by
    calc
      ∑ abc ∈ S,
          ((N : ℝ) / (75 * (16 : ℝ) ^ abc.1.1 * (9 : ℝ) ^ abc.1.2 * (25 : ℝ) ^ abc.2) - 8)
        ≤ ∑ abc ∈ S,
            ((8 * (N / (600 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2)))) : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun abc _ => hterm_real abc)
      _ = ((∑ abc ∈ S,
            8 * (N / (600 * (2 ^ (4 * abc.1.1) * 3 ^ (2 * abc.1.2) * 5 ^ (2 * abc.2)))) : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ _ := by exact_mod_cast hsum_nat
  have hgeom :
      ∑ abc ∈ S,
        ((N : ℝ) / (75 * (16 : ℝ) ^ abc.1.1 * (9 : ℝ) ^ abc.1.2 * (25 : ℝ) ^ abc.2) - 8) =
      (1 : ℝ) / 60 * (1 - (1 / 16 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) * (1 - (1 / 25 : ℝ) ^ M) * N
        - 8 * (M : ℝ) ^ 3 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const]
    have hScard : S.card = M * M * M := by
      simp [S, Finset.card_product, Finset.card_range]
    rw [hScard, nsmul_eq_mul]
    have hsplit :
        ∑ abc ∈ S,
          (N : ℝ) / (75 * (16 : ℝ) ^ abc.1.1 * (9 : ℝ) ^ abc.1.2 * (25 : ℝ) ^ abc.2) =
        ((N : ℝ) / 75) * (∑ a ∈ Finset.range M, (1 / 16 : ℝ) ^ a) *
          (∑ b ∈ Finset.range M, (1 / 9 : ℝ) ^ b) *
          (∑ c ∈ Finset.range M, (1 / 25 : ℝ) ^ c) := by
      dsimp only [S]
      rw [Finset.sum_product, Finset.sum_product]
      have hrew : ((N : ℝ) / 75) * (∑ a ∈ Finset.range M, (1 / 16 : ℝ) ^ a) *
          (∑ b ∈ Finset.range M, (1 / 9 : ℝ) ^ b) *
          (∑ c ∈ Finset.range M, (1 / 25 : ℝ) ^ c) =
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M,
          ((N : ℝ) / 75) * (1 / 16 : ℝ) ^ a * (1 / 9 : ℝ) ^ b * (1 / 25 : ℝ) ^ c := by
        rw [Finset.mul_sum (s := Finset.range M) (a := (N : ℝ) / 75), Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum (s := Finset.range M) (a := (N : ℝ) / 75 * (1 / 16 : ℝ) ^ a),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
      rw [hrew]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [one_div_pow, one_div_pow, one_div_pow]
      ring
    rw [hsplit]
    have hg16 := geom_sum_real (1 / 16 : ℝ) M
    have hg9 := geom_sum_real (1 / 9 : ℝ) M
    have hg25 := geom_sum_real (1 / 25 : ℝ) M
    have hs16 : ∑ a ∈ Finset.range M, (1 / 16 : ℝ) ^ a = 16 / 15 * (1 - (1 / 16 : ℝ) ^ M) := by linarith
    have hs9 : ∑ b ∈ Finset.range M, (1 / 9 : ℝ) ^ b = 9 / 8 * (1 - (1 / 9 : ℝ) ^ M) := by linarith
    have hs25 : ∑ c ∈ Finset.range M, (1 / 25 : ℝ) ^ c = 25 / 24 * (1 - (1 / 25 : ℝ) ^ M) := by linarith
    rw [hs16, hs9, hs25]
    push_cast
    ring
  linarith

/-- Explicit quantitative upper bound for every `N, M` and every triple-free `A ⊆ Icc 1 N`. -/
theorem noUnitFractionTriple_card_upper_explicit (N M : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ Finset.Icc 1 N) (hA : NoUnitFractionTriple A) :
    (A.card : ℝ) ≤
      (1 - ((1 : ℝ) / 12 * (1 - (1 / 4 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M)
        + (1 : ℝ) / 60 * (1 - (1 / 16 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) * (1 - (1 / 25 : ℝ) ^ M))) * N
      + (2 * (M : ℝ) ^ 2 + 8 * (M : ℝ) ^ 3) := by
  let I := (fam1Indices N M).disjSum (fam2Indices N M)
  have ht_sub : ∀ i ∈ I, tripleOfIndex i ⊆ Finset.Icc 1 N := by
    intro i hi x hx
    rcases i with k | k
    · have hi1 : k ∈ fam1Indices N M := Finset.inl_mem_disjSum.mp hi
      have hp := mem_fam1Indices_props hi1
      simp only [tripleOfIndex, mem_insert, mem_singleton] at hx
      simp only [mem_Icc]; omega
    · have hi2 : k ∈ fam2Indices N M := Finset.inr_mem_disjSum.mp hi
      have hp := mem_fam2Indices_props hi2
      simp only [tripleOfIndex, mem_insert, mem_singleton] at hx
      simp only [mem_Icc]; omega
  have hpack := card_le_sub_of_disjoint_triples N A hsub I tripleOfIndex ht_sub
    (tripleOfIndex_missed_by_noTriple hA) (tripleOfIndex_pairwise_disjoint N M)
  have hIcard : I.card = (fam1Indices N M).card + (fam2Indices N M).card :=
    Finset.card_disjSum _ _
  have hpack_r : ((fam1Indices N M).card : ℝ) + ((fam2Indices N M).card : ℝ) + (A.card : ℝ) ≤ N := by
    have : (fam1Indices N M).card + (fam2Indices N M).card + A.card ≤ N := by omega
    exact_mod_cast this
  have h1 := fam1Indices_card_lower N M
  have h2 := fam2Indices_card_lower N M
  linarith

/-- **Verbatim Closure 4 (`erdos_302.variants.upper_nine_tenths`, Wouter van Doorn):**
$f(N) \le (9/10 + \varepsilon) N$ eventually. -/
theorem erdos_302_upper_nine_tenths (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ ((9 : ℝ) / 10 + ε) * N := by
  -- Choose M so that the geometric-tail loss is at most `ε / 2`
  have hlim : Tendsto
      (fun M : ℕ =>
        (1 : ℝ) / 12 * (1 - (1 / 4 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) +
        (1 : ℝ) / 60 * (1 - (1 / 16 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) * (1 - (1 / 25 : ℝ) ^ M))
      atTop (𝓝 ((1 : ℝ) / 10)) := by
    have h4 : Tendsto (fun M : ℕ => (1 / 4 : ℝ) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h9 : Tendsto (fun M : ℕ => (1 / 9 : ℝ) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h16 : Tendsto (fun M : ℕ => (1 / 16 : ℝ) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h25 : Tendsto (fun M : ℕ => (1 / 25 : ℝ) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htarget :
        (1 : ℝ) / 12 * (1 - 0) * (1 - 0) + (1 : ℝ) / 60 * (1 - 0) * (1 - 0) * (1 - 0) = 1 / 10 := by
      norm_num
    rw [← htarget]
    exact (((tendsto_const_nhds.mul (tendsto_const_nhds.sub h4)).mul (tendsto_const_nhds.sub h9)).add
      ((((tendsto_const_nhds.mul (tendsto_const_nhds.sub h16)).mul (tendsto_const_nhds.sub h9)).mul
        (tendsto_const_nhds.sub h25))))
  obtain ⟨M, hM⟩ := (hlim.eventually (lt_mem_nhds (by linarith : (1 : ℝ) / 10 - ε / 2 < 1 / 10))).exists
  set C : ℝ := 2 * (M : ℝ) ^ 2 + 8 * (M : ℝ) ^ 3
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C / ε)
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun N hN => ?_⟩
  rcases (hf N).1 with ⟨A, hAsub, hAtriple, hAcard⟩
  have hup := noUnitFractionTriple_card_upper_explicit N M A hAsub hAtriple
  rw [hAcard] at hup
  have hNreal : 2 * C / ε < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hN)
  have hCN : C ≤ (ε / 2) * N := by
    have := (div_lt_iff₀ hε).mp hNreal
    linarith
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set dM : ℝ :=
    (1 : ℝ) / 12 * (1 - (1 / 4 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) +
    (1 : ℝ) / 60 * (1 - (1 / 16 : ℝ) ^ M) * (1 - (1 / 9 : ℝ) ^ M) * (1 - (1 / 25 : ℝ) ^ M)
  have hcoef : (1 - dM) * N ≤ (9 / 10 + ε / 2) * N := by
    have : 1 - dM ≤ 9 / 10 + ε / 2 := by linarith
    nlinarith
  linarith

/-! ## Section 5: Kernel Axiom Audit -/

#print axioms unit_fraction_eq_iff
#print axioms no_unit_fraction_of_odd_odd
#print axioms oddSet_noUnitFractionTriple
#print axioms upperHalfSet_noUnitFractionTriple
#print axioms cambieSet_noUnitFractionTriple
#print axioms cambieSet_card_ge
#print axioms erdos_302_cambie_explicit
#print axioms erdos_302_lower_five_eighths
#print axioms erdos_302_lower_half
#print axioms erdos_302_parts_ii
#print axioms card_le_sub_of_disjoint_triples
#print axioms tripleOfIndex_pairwise_disjoint
#print axioms fam1Indices_card_lower
#print axioms fam2Indices_card_lower
#print axioms noUnitFractionTriple_card_upper_explicit
#print axioms erdos_302_upper_nine_tenths

end Wave18.Erdos302UnitFractionTriplesClosure
