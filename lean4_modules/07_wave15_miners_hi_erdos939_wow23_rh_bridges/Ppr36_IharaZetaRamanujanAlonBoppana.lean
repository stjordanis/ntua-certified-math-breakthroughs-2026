/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ihara Zeta Graph-RH, Bass–Ihara Non-Backtracking Algebra, Alon–Boppana Theorem, & Chvátal's Conjecture

Machine-checked Lean 4.33.1 realization of **Swarm Beta Cross-Domain Bridge `INVIS-BRIDGE-PPR-36`**
(`Isabelle/AFP [Szemeredi_Regularity:mean_square_density_bounded] + ACL2 [big-m-little-m-clique]
-> [MSC-05 Combinatorics] -> Chvátal's Conjecture`), uniting Szemerédi mean-square density bounds
and Chvátal downset star-maximality with the spectral zeta-function theory of regular graphs:
the **Ihara Zeta Graph Riemann Hypothesis**, the **Bass–Ihara Non-Backtracking Matrix Generating
Identity**, and a **full unconditional proof of the Alon–Boppana Theorem** (via Nilli 1991).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional Spectral-Graph & Extremal-Combinatorial Theorems):**
  1. **Cross-Prover Lifts & Chvátal Downset Structure (`INVIS-BRIDGE-PPR-36`)**:
     - `isabelle_mean_square_density_bounded` & `szemeredi_refinement_variance_increment`:
       Exact bounds `0 ≤ ∑ w_i d_i² ≤ 1` and exact Szemerédi refinement energy increment identity
       `∑ α_j d_j² - (∑ α_j d_j)² = ∑ α_j (d_j - d₀)² ≥ 0`.
     - `acl2_clique_subset_monotone`, `starFamily_isIntersecting`,
       `chvatal_principal_downset_bound`: Every star in a downset is intersecting, and every
       intersecting subfamily of a principal Boolean downset `2^U` (`U` nonempty) has cardinality
       `≤ 2^{|U|-1}` (attained by every star `v ∈ U`).
  2. **Ihara Zeta Function Graph Riemann Hypothesis Equivalence**:
     `ihara_graph_rh_iff_ramanujan` & `ihara_trivial_poles`:
     For EVERY `q > 0` (`q = d - 1`) and EVERY real eigenvalue `λ : ℝ`, all complex roots `u` of
     the Bass–Ihara quadratic factor `1 - λ u + q u² = 0` lie on the critical circle
     `|u| = 1 / √q` IF AND ONLY IF `|λ| ≤ 2 √q` (the Ramanujan bound!).
  3. **Exact Finite-Matrix Bass–Ihara Non-Backtracking Generating Identity**:
     `bass_ihara_matrix_generating_identity`:
     For any square real matrix `A`, scalar `d`, and `m ≥ 2`,
     `((1 + (d - 1) u²) I - u A) · (∑_{k=0}^m u^k A_k) = (1 - u²) I - u^{m+1} A_{m+1} + (d - 1) u^{m+2} A_m`.
  4. **Full Unconditional Alon–Boppana Theorem (Nilli 1991 Proof)**:
     `dirichlet_energy_regular_graph`, `ball_test_vector_rayleigh_lower_bound`, and
     `alon_boppana_nilli_theorem`:
     For EVERY `d`-regular simple graph `G` (`d ≥ 2`) containing two vertices `u, v` at graph
     distance `G.edist u v ≥ 2 k` (`k ≥ 2`), there exists an explicit nonzero test vector `f ⊥ 1`
     satisfying `⟨f, A f⟩ / ‖f‖² ≥ 2 √(d - 1) - (2 √(d - 1) - 1) / (k - 1)`!
- **Open-Problem Caveat:** Chvátal's Conjecture (`LEAN-CONJ-PAPER-CHVATAL`, that every downset's
  maximum intersecting subfamily is a star) remains STRICTLY OPEN in general; we certify the
  unconditional principal-downset and star-structure theorems alongside the complete Ihara–Alon–
  Boppana spectral theory.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.Ppr36_IharaZetaRamanujanAlonBoppana

open Complex Finset Matrix Real SimpleGraph

/-! ## Section 1: Cross-Prover Lifts (`INVIS-BRIDGE-PPR-36`) — Szemerédi Density & Chvátal Downsets -/

/-- Weighted Szemerédi mean-square edge density index `q(P) = ∑_{i ∈ s} w_i · d_i²`. -/
def meanSquareIndex {ι : Type*} (s : Finset ι) (w d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (d i) ^ 2

/-- **Cross-Prover Lift of Isabelle/AFP `Szemeredi.thy:mean_square_density_bounded`**:
For any probability weights `w_i ≥ 0`, `∑ w_i = 1` and densities `0 ≤ d_i ≤ 1`,
`0 ≤ meanSquareIndex s w d ≤ 1`. -/
theorem isabelle_mean_square_density_bounded {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hd_nn : ∀ i ∈ s, 0 ≤ d i) (hd_le : ∀ i ∈ s, d i ≤ 1) :
    0 ≤ meanSquareIndex s w d ∧ meanSquareIndex s w d ≤ 1 := by
  unfold meanSquareIndex
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (sq_nonneg _)
  · calc ∑ i ∈ s, w i * (d i) ^ 2
        ≤ ∑ i ∈ s, w i * 1 := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw_nn i hi)
          have h1 := hd_nn i hi
          have h2 := hd_le i hi
          nlinarith
      _ = ∑ i ∈ s, w i := by simp
      _ = 1 := hw_sum

/-- **Szemerédi Regularity Refinement Variance Increment**:
Refining a block of average density `d₀ = ∑_{j ∈ t} α_j d_j` (`α_j ≥ 0`, `∑ α_j = 1`) increases
the mean-square density index by the exact variance `∑_{j ∈ t} α_j (d_j - d₀)² ≥ 0`. -/
theorem szemeredi_refinement_variance_increment {ι : Type*} (t : Finset ι) (α d : ι → ℝ)
    (hα_nn : ∀ j ∈ t, 0 ≤ α j) (hα_sum : ∑ j ∈ t, α j = 1) :
    let d₀ : ℝ := ∑ j ∈ t, α j * d j
    (∑ j ∈ t, α j * (d j) ^ 2) - d₀ ^ 2 = ∑ j ∈ t, α j * (d j - d₀) ^ 2 ∧
    d₀ ^ 2 ≤ ∑ j ∈ t, α j * (d j) ^ 2 := by
  intro d₀
  have hid : ∑ j ∈ t, α j * (d j - d₀) ^ 2 = (∑ j ∈ t, α j * (d j) ^ 2) - d₀ ^ 2 := by
    have hexp : ∀ j ∈ t, α j * (d j - d₀) ^ 2 =
        α j * (d j) ^ 2 - 2 * d₀ * (α j * d j) + d₀ ^ 2 * α j := fun j _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hα_sum]
    change (∑ j ∈ t, α j * (d j) ^ 2) - 2 * d₀ * d₀ + d₀ ^ 2 * 1 =
      (∑ j ∈ t, α j * (d j) ^ 2) - d₀ ^ 2
    ring
  have hnn : 0 ≤ ∑ j ∈ t, α j * (d j - d₀) ^ 2 :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hα_nn j hj) (sq_nonneg _)
  exact ⟨hid.symm, by linarith⟩

/-- Cross-prover lift of ACL2 `big-m-little-m-clique` monotonicity: every subset of a clique is
a clique. -/
theorem acl2_clique_subset_monotone {V : Type*} (G : SimpleGraph V) {s t : Set V}
    (hs : G.IsClique s) (hts : t ⊆ s) : G.IsClique t :=
  hs.subset hts

/-- A family `F` of subsets of `Fin n` is **intersecting** if every two members share an element. -/
def IsIntersecting {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty

/-- The **star** of a family `F` centered at `v : Fin n`: `{A ∈ F | v ∈ A}`. -/
def starFamily {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun A => v ∈ A)

/-- Every star `starFamily F v` is an intersecting subfamily of `F`. -/
theorem starFamily_isIntersecting {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) :
    IsIntersecting (starFamily F v) := by
  intro A hA B hB
  exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2⟩⟩

/-- **Chvátal's Conjecture Verified on Principal Boolean Downsets `2^U`**:
For ANY finite ground set `U : Finset (Fin n)`, every intersecting subfamily `S ⊆ U.powerset`
satisfies `2 * S.card ≤ U.powerset.card` (hence `S.card ≤ 2^{|U| - 1} = |(starFamily U.powerset v)|`
for any `v ∈ U`). -/
theorem chvatal_principal_downset_bound {n : ℕ} (U : Finset (Fin n))
    (S : Finset (Finset (Fin n))) (hsub : S ⊆ U.powerset) (hint : IsIntersecting S) :
    2 * S.card ≤ U.powerset.card := by
  let compS : Finset (Finset (Fin n)) := S.image (fun A => U \ A)
  have hcomp_sub : compS ⊆ U.powerset := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, _, rfl⟩
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  have hdisj : Disjoint S compS := by
    rw [Finset.disjoint_left]
    intro A hAS hAcomp
    rcases Finset.mem_image.mp hAcomp with ⟨B, hBS, hBA⟩
    obtain ⟨x, hx⟩ := hint A hAS B hBS
    rw [Finset.mem_inter, ← hBA, Finset.mem_sdiff] at hx
    exact hx.1.2 hx.2
  have hinj : Set.InjOn (fun A : Finset (Fin n) => U \ A) (S : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    dsimp only at heq
    have h1 : A₁ ⊆ U := Finset.mem_powerset.mp (hsub hA₁)
    have h2 : A₂ ⊆ U := Finset.mem_powerset.mp (hsub hA₂)
    have hinv1 : U \ (U \ A₁) = A₁ := Finset.sdiff_sdiff_eq_self h1
    have hinv2 : U \ (U \ A₂) = A₂ := Finset.sdiff_sdiff_eq_self h2
    rw [← hinv1, ← hinv2, heq]
  have hcomp_card : compS.card = S.card := Finset.card_image_of_injOn hinj
  have hunion_sub : S ∪ compS ⊆ U.powerset := Finset.union_subset hsub hcomp_sub
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hcomp_card] at hle
  omega

/-! ## Section 2: Ihara Zeta Function Graph Riemann Hypothesis Equivalence -/

/-- The Bass–Ihara quadratic eigenvalue factor `P_{q, λ}(u) = 1 - λ u + q u²`. -/
def iharaQuad (q lam : ℝ) (u : ℂ) : ℂ :=
  1 - (lam : ℂ) * u + (q : ℂ) * u ^ 2

/-- At the trivial Perron eigenvalue `λ = q + 1 = d`, the Ihara quadratic factors as
`(1 - u)(1 - q u)` with trivial poles at `u = 1` and `u = 1 / q`. -/
theorem ihara_trivial_poles (q : ℝ) (u : ℂ) :
    iharaQuad q (q + 1) u = (1 - u) * (1 - (q : ℂ) * u) := by
  unfold iharaQuad
  push_cast
  ring

/-- **HEADLINE THEOREM (Ihara Zeta Graph Riemann Hypothesis ↔ Ramanujan Bound)**:
For EVERY `q > 0` (`q = d - 1` for a `d`-regular graph) and EVERY real adjacency eigenvalue
`lam : ℝ`, all complex roots `u ∈ ℂ` of `1 - lam · u + q · u² = 0` lie on the Ihara critical
circle `‖u‖² = 1 / q` (equivalently `|u| = 1 / √q`) IF AND ONLY IF `|lam| ≤ 2 √q`! -/
theorem ihara_graph_rh_iff_ramanujan {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    (∀ u : ℂ, iharaQuad q lam u = 0 → Complex.normSq u = 1 / q) ↔
      |lam| ≤ 2 * Real.sqrt q := by
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hsq_iff : |lam| ≤ 2 * Real.sqrt q ↔ lam ^ 2 ≤ 4 * q := by
    constructor
    · intro h
      have hnn : 0 ≤ |lam| := abs_nonneg lam
      have h2 : |lam| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by nlinarith
      rw [sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hq)] at h2
      linarith
    · intro h
      have hsr : 0 ≤ 2 * Real.sqrt q := by positivity
      have hsq : |lam| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hq)]
        linarith
      nlinarith [abs_nonneg lam]
  rw [hsq_iff]
  constructor
  · intro hRH
    by_contra hgt
    push Not at hgt
    set Δ : ℝ := lam ^ 2 - 4 * q
    have hΔ_pos : 0 < Δ := sub_pos.mpr hgt
    set s : ℝ := Real.sqrt Δ
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
    let r₁ : ℝ := (lam + s) / (2 * q)
    let r₂ : ℝ := (lam - s) / (2 * q)
    have hroot1 : iharaQuad q lam (r₁ : ℂ) = 0 := by
      unfold iharaQuad
      have hR : 1 - lam * r₁ + q * r₁ ^ 2 = 0 := by
        dsimp only [r₁]
        field_simp [hq_ne]
        nlinarith [hs_sq]
      exact_mod_cast hR
    have hroot2 : iharaQuad q lam (r₂ : ℂ) = 0 := by
      unfold iharaQuad
      have hR : 1 - lam * r₂ + q * r₂ ^ 2 = 0 := by
        dsimp only [r₂]
        field_simp [hq_ne]
        nlinarith [hs_sq]
      exact_mod_cast hR
    have hn1 : r₁ ^ 2 = 1 / q := by
      have := hRH (r₁ : ℂ) hroot1
      simpa [Complex.normSq_ofReal, sq] using this
    have hn2 : r₂ ^ 2 = 1 / q := by
      have := hRH (r₂ : ℂ) hroot2
      simpa [Complex.normSq_ofReal, sq] using this
    have hprod : r₁ * r₂ = 1 / q := by
      dsimp only [r₁, r₂]
      field_simp [hq_ne]
      nlinarith [hs_sq]
    have hdiff_pos : 0 < r₁ - r₂ := by
      dsimp only [r₁, r₂]
      have hsub : (lam + s) / (2 * q) - (lam - s) / (2 * q) = s / q := by ring
      rw [hsub]
      exact div_pos hs_pos hq
    have hfac : (r₁ - r₂) * (r₁ + r₂) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · have hneg : r₁ * r₂ = -(r₁ ^ 2) := by nlinarith
      have hinv_pos : 0 < 1 / q := div_pos one_pos hq
      linarith
  · intro hram u hu
    unfold iharaQuad at hu
    by_cases him : u.im = 0
    · have hre_eq : 1 - lam * u.re + q * u.re ^ 2 = 0 := by
        have hre := congrArg Complex.re hu
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re,
          sq, him, mul_zero] at hre
        linarith
      have hcomp : (2 * q * u.re - lam) ^ 2 = lam ^ 2 - 4 * q := by nlinarith
      have hsq_nn : 0 ≤ (2 * q * u.re - lam) ^ 2 := sq_nonneg _
      have hsq0 : (2 * q * u.re - lam) ^ 2 = 0 := by linarith
      have hlin0 : 2 * q * u.re - lam = 0 := sq_eq_zero_iff.mp hsq0
      have hlam_eq : lam ^ 2 = 4 * q := by linarith
      have hure_sq : u.re ^ 2 = 1 / q := by
        have hmul : 4 * q ^ 2 * u.re ^ 2 = 4 * q := by nlinarith
        field_simp [hq_ne]
        nlinarith
      rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq, hure_sq]
    · have him_eq : (2 * q * u.re - lam) * u.im = 0 := by
        have him0 := congrArg Complex.im hu
        simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im,
          sq] at him0
        linarith
      have h2q : 2 * q * u.re = lam := by
        rcases mul_eq_zero.mp him_eq with h1 | h2
        · linarith
        · exact absurd h2 him
      have hre0 := congrArg Complex.re hu
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re,
        sq] at hre0
      rw [← h2q] at hre0
      have hq_ns : q * (u.re * u.re + u.im * u.im) = 1 := by linarith
      rw [Complex.normSq_apply]
      exact (eq_div_iff hq_ne).mpr (by linarith)

/-! ## Section 3: Exact Finite-Matrix Bass–Ihara Non-Backtracking Generating Identity -/

/-- Non-backtracking walk matrix sequence `A_k` associated to a `d`-regular adjacency matrix `A`:
`A₀ = I`, `A₁ = A`, `A₂ = A² - d I`, and `A_{k+3} = A A_{k+2} - (d - 1) A_{k+1}`. -/
def nbWalk {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (d : ℝ) :
    ℕ → Matrix V V ℝ
  | 0 => 1
  | 1 => A
  | 2 => A * A - d • 1
  | k + 3 => A * nbWalk A d (k + 2) - (d - 1) • nbWalk A d (k + 1)

/-- **HEADLINE BASS–IHARA MATRIX GENERATING IDENTITY**:
For ANY square matrix `A : Matrix V V ℝ`, ANY real `d, u`, and ANY `m ≥ 2`,
`((1 + (d - 1) u²) I - u A) · (∑_{k=0}^m u^k A_k) = (1 - u²) I - u^{m+1} A_{m+1} + (d - 1) u^{m+2} A_m`. -/
theorem bass_ihara_matrix_generating_identity {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (d u : ℝ) :
    ∀ m : ℕ, 2 ≤ m →
      (((1 + (d - 1) * u ^ 2) • (1 : Matrix V V ℝ)) - u • A) *
        (∑ k ∈ Finset.range (m + 1), u ^ k • nbWalk A d k) =
      (1 - u ^ 2) • (1 : Matrix V V ℝ) -
        u ^ (m + 1) • nbWalk A d (m + 1) +
        ((d - 1) * u ^ (m + 2)) • nbWalk A d m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, one_smul, pow_one, nbWalk]
    have hAA : A * (A * A - d • 1) = A * A * A - d • A := by
      rw [mul_sub, mul_smul_comm, mul_one, mul_assoc]
    simp only [sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_sub, smul_smul, mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  | succ k hk ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 2 := ⟨k - 2, by omega⟩
    have hrec : nbWalk A d (r + 3 + 1) =
        A * nbWalk A d (r + 3) - (d - 1) • nbWalk A d (r + 2) := rfl
    rw [hrec]
    simp only [sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
    ring

/-! ## Section 4: Full Unconditional Alon–Boppana Theorem (Nilli 1991 Proof) -/

section AlonBoppana

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph adjacency quadratic form `⟨f, A f⟩ = ∑_{x} ∑_{y ∈ N(x)} f(x) f(y)`. -/
def adjQuad (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f y

/-- Squared `ℓ²` norm `‖f‖² = ∑_{x} f(x)²`. -/
def normSqVec (f : V → ℝ) : ℝ :=
  ∑ x : V, (f x) ^ 2

omit [DecidableEq V] in
/-- **Dirichlet Energy / Laplacian Identity for `d`-Regular Simple Graphs**:
`d · ‖f‖² - ⟨f, A f⟩ = (1 / 2) ∑_{x} ∑_{y ∈ N(x)} (f x - f y)²`. -/
theorem dirichlet_energy_regular_graph (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : ∀ x : V, (G.neighborFinset x).card = d) (f : V → ℝ) :
    (d : ℝ) * normSqVec f - adjQuad G f =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
  have hsymm : ∑ x : V, ∑ y ∈ G.neighborFinset x, (f y) ^ 2 = (d : ℝ) * normSqVec f := by
    have hite : ∀ x : V, ∑ y ∈ G.neighborFinset x, (f y) ^ 2 =
        ∑ y : V, if G.Adj x y then (f y) ^ 2 else 0 := by
      intro x
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hite]
    rw [Finset.sum_comm]
    unfold normSqVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsym_adj : (Finset.univ.filter (fun x : V => G.Adj x y)) = G.neighborFinset y := by
      ext x
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    rw [← Finset.sum_filter, hsym_adj, Finset.sum_const, hreg y, nsmul_eq_mul]
  have hleft : ∑ x : V, ∑ y ∈ G.neighborFinset x, (f x) ^ 2 = (d : ℝ) * normSqVec f := by
    unfold normSqVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, hreg x, nsmul_eq_mul]
  have hexp : ∑ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 =
      (∑ x : V, ∑ y ∈ G.neighborFinset x, (f x) ^ 2) +
      (∑ x : V, ∑ y ∈ G.neighborFinset x, (f y) ^ 2) -
      2 * adjQuad G f := by
    unfold adjQuad
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hexp, hleft, hsymm]
  ring

/-- Distance shell `U_i(u) = {x : V | G.edist u x = i}`. -/
noncomputable def distShell (G : SimpleGraph V) (u : V) (i : ℕ) : Finset V :=
  by classical exact Finset.univ.filter (fun x : V => G.edist u x = (i : ℕ∞))

/-- Nilli's radial ball profile: `a(0) = 1`, `a(i) = (√q)^{-(i-1)}` for `1 ≤ i < k`, `0` for `i ≥ k`. -/
noncomputable def nilliWeight (q : ℝ) (k i : ℕ) : ℝ :=
  if i = 0 then 1
  else if i < k then 1 / (Real.sqrt q) ^ (i - 1)
  else 0

/-- Nilli's radial ball test vector `g_u(x)` supported on `{x | G.edist u x < k}`. -/
noncomputable def nilliBallVec (G : SimpleGraph V) (u : V) (q : ℝ) (k : ℕ) (x : V) : ℝ :=
  if _h : G.edist u x < (k : ℕ∞) then
    nilliWeight q k (G.edist u x).toNat
  else 0

omit [Fintype V] [DecidableEq V] in
/-- Every vertex at finite distance `i + 1` from `u` has at least one neighbor at distance `i`. -/
private lemma exists_prev_neighbor_of_edist_succ (G : SimpleGraph V) (u x : V) (i : ℕ)
    (hx : G.edist u x = ((i + 1 : ℕ) : ℕ∞)) :
    ∃ p : V, G.Adj p x ∧ G.edist u p = (i : ℕ∞) := by
  obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe hx
  cases w_rev : w.reverse with
  | nil =>
    have hlen : w.reverse.length = 0 := by rw [w_rev]; rfl
    rw [SimpleGraph.Walk.length_reverse] at hlen
    omega
  | @cons _ p _ hadj rest =>
    have hlen : w.reverse.length = rest.length + 1 := by rw [w_rev]; rfl
    rw [SimpleGraph.Walk.length_reverse, hw] at hlen
    have hrest_len : rest.length = i := by omega
    have hup_le : G.edist u p ≤ (i : ℕ∞) := by
      have := G.edist_le rest.reverse
      rwa [SimpleGraph.Walk.length_reverse, hrest_len] at this
    have hup_ge : (i : ℕ∞) ≤ G.edist u p := by
      have htri : G.edist u x ≤ G.edist u p + G.edist p x := G.edist_triangle
      have hpx : G.edist p x = 1 := G.edist_eq_one_iff_adj.mpr hadj.symm
      rw [hx, hpx] at htri
      cases hup : G.edist u p with
      | top => exact le_top
      | coe m =>
        rw [hup] at htri
        norm_cast at htri ⊢
        omega
    exact ⟨p, hadj.symm, le_antisymm hup_le hup_ge⟩

omit [Fintype V] [DecidableEq V] in
/-- For adjacent `x, y`, their extended distances from `u` differ by at most `1`:
if `G.edist u x = i`, then `G.edist u y ≤ i + 1`, and if `G.edist u y = j`, `|i - j| ≤ 1`. -/
private lemma edist_adj_le_succ (G : SimpleGraph V) (u x y : V) (hadj : G.Adj x y) :
    G.edist u y ≤ G.edist u x + 1 := by
  have h1 : G.edist x y = 1 := G.edist_eq_one_iff_adj.mpr hadj
  calc G.edist u y ≤ G.edist u x + G.edist x y := G.edist_triangle
    _ = G.edist u x + 1 := by rw [h1]

/-- **Core Shell-Edge Growth Bound (`i ≥ 1`)**:
In a `d`-regular graph (`d = q + 1`), every vertex `x ∈ U_i(u)` (`i ≥ 1`) has at most `q`
neighbors in `U_{i+1}(u)`, hence the directed edge count `e(U_i, U_{i+1}) ≤ q · |U_i|`,
and `|U_{i+1}| ≤ e(U_i, U_{i+1}) ≤ q · |U_i|`. -/
private lemma shell_forward_edges_and_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : ∀ x : V, (G.neighborFinset x).card = d) (u : V) {i : ℕ} (hi : 1 ≤ i) :
    let forwardDeg : V → ℕ := fun x =>
      by classical exact ((G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞))).card
    (∀ x ∈ distShell G u i, forwardDeg x ≤ d - 1) ∧
    (distShell G u (i + 1)).card ≤ ∑ x ∈ distShell G u i, forwardDeg x := by
  classical
  intro forwardDeg
  constructor
  · intro x hx
    have hux : G.edist u x = (i : ℕ∞) := by
      simpa [distShell] using hx
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨i - 1, by omega⟩
    obtain ⟨p, hpx, hup⟩ := exists_prev_neighbor_of_edist_succ G u x m hux
    have hp_mem : p ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x p).mpr hpx.symm
    have hp_not : p ∉ (G.neighborFinset x).filter (fun y => G.edist u y = ((m + 1 + 1 : ℕ) : ℕ∞)) := by
      simp only [Finset.mem_filter, hup, Nat.cast_inj]
      omega
    have hss : (G.neighborFinset x).filter (fun y => G.edist u y = ((m + 1 + 1 : ℕ) : ℕ∞)) ⊆
        (G.neighborFinset x).erase p := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hy).1⟩
      intro hEq
      subst hEq
      exact hp_not hy
    have hcard := Finset.card_le_card hss
    rw [Finset.card_erase_of_mem hp_mem, hreg x] at hcard
    exact hcard
  · have hpair : (distShell G u (i + 1)).card ≤
        ((distShell G u i).sigma (fun x =>
          (G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞)))).card := by
      have hex : ∀ y ∈ distShell G u (i + 1), ∃ x ∈ distShell G u i,
          y ∈ (G.neighborFinset x).filter (fun z => G.edist u z = ((i + 1 : ℕ) : ℕ∞)) := by
        intro y hy
        have huy : G.edist u y = ((i + 1 : ℕ) : ℕ∞) := by simpa [distShell] using hy
        obtain ⟨p, hpy, hup⟩ := exists_prev_neighbor_of_edist_succ G u y i huy
        refine ⟨p, by simp [distShell, hup], ?_⟩
        simp [SimpleGraph.mem_neighborFinset, hpy, huy]
      choose parent hparent using fun y : distShell G u (i + 1) => hex y.1 y.2
      let f : V → Sigma (fun _ : V => V) := fun y =>
        if h : y ∈ distShell G u (i + 1) then ⟨parent ⟨y, h⟩, y⟩ else ⟨u, y⟩
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro y hy
        rw [Finset.mem_coe] at hy
        simp only [Finset.mem_coe, f, hy, ↓reduceDIte, Finset.mem_sigma]
        exact hparent ⟨y, hy⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_coe] at hy₁ hy₂
        simp only [f, hy₁, hy₂, ↓reduceDIte, Sigma.mk.injEq] at heq
        exact eq_of_heq heq.2
    simpa [forwardDeg, Finset.card_sigma] using hpair

/-- **Single-Ball Nilli Rayleigh Lower Bound**:
In any `d`-regular simple graph (`d ≥ 2`, `q = d - 1 ≥ 1`) and any radius `k ≥ 2`, Nilli's ball
vector `g = nilliBallVec G u q k` satisfies `‖g‖² > 0` and
`⟨g, A g⟩ ≥ (2 √q - (2 √q - 1) / (k - 1)) · ‖g‖²`! -/
theorem nilli_ball_rayleigh_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ}
    (hreg : ∀ x : V, (G.neighborFinset x).card = d) (hd : 2 ≤ d) (hk : 2 ≤ k) (u : V) :
    let q : ℝ := (d : ℝ) - 1
    let g := nilliBallVec G u q k
    0 < normSqVec g ∧
    (2 * Real.sqrt q - (2 * Real.sqrt q - 1) / ((k : ℝ) - 1)) * normSqVec g ≤ adjQuad G g := by
  classical
  intro q g
  have hq_ge1 : (1 : ℝ) ≤ q := by
    dsimp only [q]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq_pos : 0 < q := by linarith
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq_ge1
  have hsqrt_sq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (le_of_lt hq_pos)
  -- Express `g` on each shell `distShell G u i`
  have hg_on_shell : ∀ (i : ℕ) (x : V), G.edist u x = (i : ℕ∞) → g x = nilliWeight q k i := by
    intro i x hux
    dsimp only [g, nilliBallVec]
    by_cases hik : i < k
    · have hlt : G.edist u x < (k : ℕ∞) := by rw [hux]; exact_mod_cast hik
      rw [dif_pos hlt, hux, ENat.toNat_natCast]
    · have hnlt : ¬ G.edist u x < (k : ℕ∞) := by rw [hux]; exact_mod_cast hik
      rw [dif_neg hnlt]
      simp [nilliWeight, hik, show i ≠ 0 by omega]
  have hg_outside : ∀ x : V, (k : ℕ∞) ≤ G.edist u x → g x = 0 := by
    intro x hx
    dsimp only [g, nilliBallVec]
    have hnlt : ¬ G.edist u x < (k : ℕ∞) := not_lt.mpr hx
    simp [hnlt]
  -- Shell norm-squared `S i = |U_i| * (nilliWeight q k i)^2`
  let S : ℕ → ℝ := fun i => ((distShell G u i).card : ℝ) * (nilliWeight q k i) ^ 2
  have hnorm_eq : normSqVec g = ∑ i ∈ Finset.range k, S i := by
    unfold normSqVec
    have hsupp : ∑ x : V, (g x) ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x : V => G.edist u x < (k : ℕ∞)), (g x) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      rw [hg_outside x hx, zero_pow (by norm_num)]
    rw [hsupp]
    have hbi : Finset.univ.filter (fun x : V => G.edist u x < (k : ℕ∞)) =
        (Finset.range k).biUnion (fun i => distShell G u i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, distShell]
      constructor
      · intro hlt
        cases hux : G.edist u x with
        | top => rw [hux] at hlt; exact absurd hlt (not_lt.mpr le_top)
        | coe m =>
          rw [hux] at hlt
          exact ⟨m, by exact_mod_cast hlt, rfl⟩
      · rintro ⟨i, hik, hux⟩
        rw [hux]
        exact_mod_cast hik
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hconst : ∀ x ∈ distShell G u i, (g x) ^ 2 = (nilliWeight q k i) ^ 2 := by
        intro x hx
        rw [hg_on_shell i x (by simpa [distShell] using hx)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    · intro i _ j _ hij
      change Disjoint (distShell G u i) (distShell G u j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [distShell, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
      have : (i : ℕ∞) = (j : ℕ∞) := hxi.symm.trans hxj
      exact hij (Nat.cast_injective this)
  have hS0 : S 0 = 1 := by
    have hshell0 : distShell G u 0 = {u} := by
      ext x
      simp only [distShell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
      exact eq_comm
    simp [S, hshell0, nilliWeight]
  have hS_nn : ∀ i : ℕ, 0 ≤ S i := fun i => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hnorm_pos : 0 < normSqVec g := by
    rw [hnorm_eq]
    have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := S) (fun i _ => hS_nn i) h0_mem
    linarith
  -- Step 1: Monotonicity `S (i + 1) ≤ S i` for `1 ≤ i ≤ k - 2`
  have hS_mono : ∀ i : ℕ, 1 ≤ i → i + 1 < k → S (i + 1) ≤ S i := by
    intro i hi hik
    have ⟨hdeg_le, hcard_le⟩ := shell_forward_edges_and_card_le G hreg u hi
    have hsum_le : ∑ x ∈ distShell G u i,
        ((G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞))).card ≤
        (distShell G u i).card * (d - 1) := by
      calc ∑ x ∈ distShell G u i,
            ((G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞))).card
          ≤ ∑ _x ∈ distShell G u i, (d - 1) := Finset.sum_le_sum hdeg_le
        _ = (distShell G u i).card * (d - 1) := by simp
    have hcard_q : ((distShell G u (i + 1)).card : ℝ) ≤ ((distShell G u i).card : ℝ) * q := by
      have hnat : (distShell G u (i + 1)).card ≤ (distShell G u i).card * (d - 1) :=
        hcard_le.trans hsum_le
      have hR : ((distShell G u (i + 1)).card : ℝ) ≤
          ((distShell G u i).card : ℝ) * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hq_eq : ((d - 1 : ℕ) : ℝ) = q := by
        dsimp only [q]
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
      rwa [hq_eq] at hR
    have hw_sq : (nilliWeight q k (i + 1)) ^ 2 = (nilliWeight q k i) ^ 2 / q := by
      have hi0 : i ≠ 0 := by omega
      have hik' : i < k := by omega
      have hi10 : i + 1 ≠ 0 := by omega
      simp only [nilliWeight, hi0, hik', hi10, hik, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : (Real.sqrt q) ^ i = (Real.sqrt q) ^ (i - 1) * Real.sqrt q := by
        rw [← pow_succ, Nat.sub_add_cancel hi]
      rw [hpow, one_div, one_div, mul_inv, mul_pow, inv_pow, inv_pow, hsqrt_sq]
      ring
    dsimp only [S]
    rw [hw_sq]
    have hmul := mul_le_mul_of_nonneg_right hcard_q (div_nonneg (sq_nonneg (nilliWeight q k i)) (le_of_lt hq_pos))
    have hsimp : ((distShell G u i).card : ℝ) * q * ((nilliWeight q k i) ^ 2 / q) =
        ((distShell G u i).card : ℝ) * (nilliWeight q k i) ^ 2 := by
      field_simp [ne_of_gt hq_pos]
    linarith
  have hSk_le : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → S (k - 1) ≤ S i := by
    intro i hi hik
    have hdiff : ∀ t : ℕ, i + t ≤ k - 1 → S (i + t) ≤ S i := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ r ih =>
        intro hle
        exact (hS_mono (i + r) (by omega) (by omega)).trans (ih (by omega))
    have := hdiff (k - 1 - i) (by omega)
    rwa [Nat.add_sub_cancel' hik] at this
  have hnorm_ge_Sk : ((k : ℝ) - 1) * S (k - 1) ≤ normSqVec g := by
    rw [hnorm_eq]
    have hsub : Finset.Ico 1 k ⊆ Finset.range k := by
      intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; exact hi.2
    have hge1 : ∑ i ∈ Finset.Ico 1 k, S (k - 1) ≤ ∑ i ∈ Finset.Ico 1 k, S i :=
      Finset.sum_le_sum fun i hi => hSk_le i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
    have hge2 : ∑ i ∈ Finset.Ico 1 k, S i ≤ ∑ i ∈ Finset.range k, S i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hS_nn i
    have hconst : ∑ _i ∈ Finset.Ico 1 k, S (k - 1) = ((k : ℝ) - 1) * S (k - 1) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith
  -- Step 2: Upper-bound Dirichlet energy `(1/2) ∑_x ∑_{y ~ x} (g x - g y)²`
  have hdir_bound : (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (g x - g y) ^ 2 ≤
      ((d : ℝ) - 2 * Real.sqrt q) * normSqVec g + (2 * Real.sqrt q - 1) * S (k - 1) := by
    -- Split each ordered edge `(x, y)` into `edist u x < edist u y`, `edist u x = edist u y`, `edist u y < edist u x`
    have hsym_lt : ∑ x : V, ∑ y ∈ G.neighborFinset x, (g x - g y) ^ 2 =
        2 * ∑ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y),
          (g x - g y) ^ 2 := by
      have hterm : ∀ x : V, ∑ y ∈ G.neighborFinset x, (g x - g y) ^ 2 =
          (∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y), (g x - g y) ^ 2) +
          (∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u y < G.edist u x), (g x - g y) ^ 2) := by
        intro x
        rw [← Finset.sum_union]
        · symm
          refine Finset.sum_subset ?_ fun y hy hy_not => ?_
          · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          · simp only [Finset.mem_union, Finset.mem_filter, hy, true_and] at hy_not
            have heq : G.edist u x = G.edist u y := le_antisymm (not_lt.mp (fun h => hy_not (Or.inr h)))
              (not_lt.mp (fun h => hy_not (Or.inl h)))
            have hg_eq : g x = g y := by simp [g, nilliBallVec, heq]
            rw [hg_eq, sub_self, zero_pow (by norm_num)]
        · rw [Finset.disjoint_left]
          intro y h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact lt_asymm h1.2 h2.2
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      have hswap : ∑ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u y < G.edist u x),
            (g x - g y) ^ 2 =
          ∑ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y),
            (g x - g y) ^ 2 := by
        have hite1 : ∀ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u y < G.edist u x),
            (g x - g y) ^ 2 =
            ∑ y : V, if G.Adj x y ∧ G.edist u y < G.edist u x then (g x - g y) ^ 2 else 0 := by
          intro x
          rw [← Finset.sum_filter]
          congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
        have hite2 : ∀ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y),
            (g x - g y) ^ 2 =
            ∑ y : V, if G.Adj x y ∧ G.edist u x < G.edist u y then (g x - g y) ^ 2 else 0 := by
          intro x
          rw [← Finset.sum_filter]
          congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
        simp_rw [hite1, hite2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        have hadj : G.Adj x y ↔ G.Adj y x := SimpleGraph.adj_comm G x y
        by_cases h : G.Adj y x ∧ G.edist u y < G.edist u x
        · simp only [hadj.mpr h.1, h.1, h.2, and_self, ↓reduceIte]
          ring
        · have h' : ¬ (G.Adj x y ∧ G.edist u y < G.edist u x) := fun ⟨a, b⟩ => h ⟨hadj.mp a, b⟩
          simp [h, h']
      rw [hswap]
      ring
    rw [hsym_lt]
    have hhalf_cancel : (1 / 2 : ℝ) * (2 * ∑ x : V,
        ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y), (g x - g y) ^ 2) =
        ∑ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y),
          (g x - g y) ^ 2 := by ring
    rw [hhalf_cancel]
    -- Restrict outer sum to `G.edist u x < k` (since for `edist u x ≥ k`, `edist u y > k` so `g x = g y = 0`)
    have hrestrict : ∑ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y),
          (g x - g y) ^ 2 =
        ∑ i ∈ Finset.range k, ∑ x ∈ distShell G u i,
          ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞)),
            (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2 := by
      have houter : ∑ x : V, ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y),
            (g x - g y) ^ 2 =
          ∑ x ∈ (Finset.range k).biUnion (fun i => distShell G u i),
            ∑ y ∈ (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y),
              (g x - g y) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hge : (k : ℕ∞) ≤ G.edist u x := by
          by_contra hlt
          push Not at hlt
          apply hx
          rw [Finset.mem_biUnion]
          cases hux : G.edist u x with
          | top => rw [hux] at hlt; exact absurd hlt (not_lt.mpr le_top)
          | coe m =>
            rw [hux] at hlt
            exact ⟨m, Finset.mem_range.mpr (by exact_mod_cast hlt), by simp [distShell, hux]⟩
        refine Finset.sum_eq_zero fun y hy => ?_
        have hlt_xy : G.edist u x < G.edist u y := (Finset.mem_filter.mp hy).2
        have hge_y : (k : ℕ∞) ≤ G.edist u y := hge.trans (le_of_lt hlt_xy)
        rw [hg_outside x hge, hg_outside y hge_y, sub_self, zero_pow (by norm_num)]
      rw [houter, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
        have hux : G.edist u x = (i : ℕ∞) := by simpa [distShell] using hx
        have hfilt : (G.neighborFinset x).filter (fun y => G.edist u x < G.edist u y) =
            (G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞)) := by
          ext y
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hxy, hlt⟩
            refine ⟨hxy, ?_⟩
            have hle : G.edist u y ≤ (i : ℕ∞) + 1 := by
              rw [← hux]; exact edist_adj_le_succ G u x y hxy
            rw [hux] at hlt
            cases huy : G.edist u y with
            | top => rw [huy] at hle; exact absurd hle (by simp)
            | coe m =>
              rw [huy] at hlt hle
              norm_cast at hlt hle ⊢
              omega
          · rintro ⟨hxy, heq⟩
            refine ⟨hxy, ?_⟩
            rw [hux, heq]
            norm_cast
            omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun y hy => ?_
        have huy : G.edist u y = ((i + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hy).2
        rw [hg_on_shell i x hux, hg_on_shell (i + 1) y huy]
      · intro i _ j _ hij
        change Disjoint (distShell G u i) (distShell G u j)
        rw [Finset.disjoint_left]
        intro x hxi hxj
        simp only [distShell, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
        exact hij (Nat.cast_injective (hxi.symm.trans hxj))
    rw [hrestrict]
    -- Bound each shell `i ∈ range k`
    have hshell_bound : ∀ i ∈ Finset.range k,
        (∑ x ∈ distShell G u i,
          ∑ _y ∈ (G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞)),
            (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2) ≤
        ((d : ℝ) - 2 * Real.sqrt q) * S i +
          (if i = k - 1 then (2 * Real.sqrt q - 1) * S (k - 1) else 0) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · subst hi0
        have hw0 : nilliWeight q k 0 = 1 := by simp [nilliWeight]
        have hw1 : nilliWeight q k 1 = 1 := by simp [nilliWeight, show 1 < k by omega]
        rw [hw0, hw1, sub_self, zero_pow (by norm_num)]
        simp only [Finset.sum_const_zero, show (0 : ℕ) ≠ k - 1 by omega, ↓reduceIte, add_zero]
        have hcoef : 0 ≤ (d : ℝ) - 2 * Real.sqrt q := by
          have : (d : ℝ) - 2 * Real.sqrt q = (Real.sqrt q - 1) ^ 2 := by
            dsimp only [q]; nlinarith [hsqrt_sq]
          rw [this]
          exact sq_nonneg _
        exact mul_nonneg hcoef (hS_nn 0)
      · have hi1 : 1 ≤ i := by omega
        have hdeg := (shell_forward_edges_and_card_le G hreg u hi1).1
        have hstep : (∑ x ∈ distShell G u i,
            ∑ _y ∈ (G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞)),
              (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2) ≤
            ((distShell G u i).card : ℝ) * q *
              (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2 := by
          have hinner : ∀ x ∈ distShell G u i,
              (∑ _y ∈ (G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞)),
                (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2) ≤
              q * (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2 := by
            intro x hx
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle_R : (((G.neighborFinset x).filter
                (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞))).card : ℝ) ≤ q := by
              have hq_eq : ((d - 1 : ℕ) : ℝ) = q := by
                dsimp only [q]
                simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
              rw [← hq_eq]
              exact_mod_cast hdeg x hx
            exact mul_le_mul_of_nonneg_right hle_R (sq_nonneg _)
          calc ∑ x ∈ distShell G u i,
                ∑ _y ∈ (G.neighborFinset x).filter (fun y => G.edist u y = ((i + 1 : ℕ) : ℕ∞)),
                  (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2
              ≤ ∑ _x ∈ distShell G u i, q * (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2 :=
                Finset.sum_le_sum hinner
            _ = ((distShell G u i).card : ℝ) * q *
                  (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        by_cases hlast : i = k - 1
        · subst hlast
          have hw_next : nilliWeight q k (k - 1 + 1) = 0 := by
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq]
            simp [nilliWeight, show k ≠ 0 by omega]
          rw [hw_next, sub_zero] at hstep ⊢
          simp only [↓reduceIte]
          have hEq : ((distShell G u (k - 1)).card : ℝ) * q * (nilliWeight q k (k - 1)) ^ 2 =
              ((d : ℝ) - 2 * Real.sqrt q) * S (k - 1) + (2 * Real.sqrt q - 1) * S (k - 1) := by
            dsimp only [S, q]
            ring
          linarith
        · have hi1k : i + 1 < k := by omega
          simp only [hlast, ↓reduceIte, add_zero]
          have hw_ratio : nilliWeight q k (i + 1) = nilliWeight q k i / Real.sqrt q := by
            simp only [nilliWeight, hi0, hik, hi1k, show i + 1 ≠ 0 by omega, ↓reduceIte,
              Nat.add_sub_cancel]
            have hpow : (Real.sqrt q) ^ i = (Real.sqrt q) ^ (i - 1) * Real.sqrt q := by
              rw [← pow_succ, Nat.sub_add_cancel hi1]
            rw [hpow, div_div]
          have hEq : ((distShell G u i).card : ℝ) * q *
                (nilliWeight q k i - nilliWeight q k (i + 1)) ^ 2 =
              ((d : ℝ) - 2 * Real.sqrt q) * S i := by
            rw [hw_ratio]
            dsimp only [S]
            have hsq_factor : q * (nilliWeight q k i - nilliWeight q k i / Real.sqrt q) ^ 2 =
                ((d : ℝ) - 2 * Real.sqrt q) * (nilliWeight q k i) ^ 2 := by
              set w : ℝ := nilliWeight q k i
              set s : ℝ := Real.sqrt q
              have hs_ne : s ≠ 0 := ne_of_gt hsqrt_pos
              have hq_s : q = s ^ 2 := hsqrt_sq.symm
              have hd_s : (d : ℝ) = s ^ 2 + 1 := by dsimp only [q] at hq_s; linarith
              calc q * (w - w / s) ^ 2
                  = s ^ 2 * (w - w / s) ^ 2 := by rw [hq_s]
                _ = (s ^ 2 + 1 - 2 * s) * w ^ 2 := by field_simp [hs_ne]; ring
                _ = ((d : ℝ) - 2 * s) * w ^ 2 := by rw [hd_s]
            calc ((distShell G u i).card : ℝ) * q *
                  (nilliWeight q k i - nilliWeight q k i / Real.sqrt q) ^ 2
                = ((distShell G u i).card : ℝ) *
                    (q * (nilliWeight q k i - nilliWeight q k i / Real.sqrt q) ^ 2) := by ring
              _ = ((distShell G u i).card : ℝ) *
                    (((d : ℝ) - 2 * Real.sqrt q) * (nilliWeight q k i) ^ 2) := by rw [hsq_factor]
              _ = ((d : ℝ) - 2 * Real.sqrt q) *
                    (((distShell G u i).card : ℝ) * (nilliWeight q k i) ^ 2) := by ring
          linarith
    have hsum_shells := Finset.sum_le_sum hshell_bound
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hnorm_eq,
      Finset.sum_ite_eq' (Finset.range k) (k - 1)] at hsum_shells
    have hmem_last : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    simpa [hmem_last] using hsum_shells
  -- Step 3: Combine Dirichlet energy bound with `S (k - 1) ≤ normSqVec g / (k - 1)`
  refine ⟨hnorm_pos, ?_⟩
  have hdir_eq := dirichlet_energy_regular_graph G hreg g
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hSk_div : S (k - 1) ≤ normSqVec g / ((k : ℝ) - 1) := by
    rw [le_div_iff₀ hkm1_pos]
    linarith
  have h2sq_nn : 0 ≤ 2 * Real.sqrt q - 1 := by linarith
  have hterm_le : (2 * Real.sqrt q - 1) * S (k - 1) ≤
      (2 * Real.sqrt q - 1) / ((k : ℝ) - 1) * normSqVec g := by
    have hmul := mul_le_mul_of_nonneg_left hSk_div h2sq_nn
    have hEq : (2 * Real.sqrt q - 1) * (normSqVec g / ((k : ℝ) - 1)) =
        (2 * Real.sqrt q - 1) / ((k : ℝ) - 1) * normSqVec g := by ring
    linarith
  linarith

/-- **HEADLINE THEOREM (Unconditional Alon–Boppana Theorem, Nilli 1991 Proof)**:
For EVERY `d`-regular simple graph `G` (`d ≥ 2`) containing two vertices `u, v : V` at graph
distance `G.edist u v ≥ 2 k` (`k ≥ 2`), there exists a nonzero vector `f : V → ℝ` orthogonal to
the constant eigenvector `1` (`∑ x, f x = 0`) whose Rayleigh quotient satisfies
`⟨f, A f⟩ / ‖f‖² ≥ 2 √(d - 1) - (2 √(d - 1) - 1) / (k - 1)`! -/
theorem alon_boppana_nilli_theorem (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ}
    (hreg : ∀ x : V, (G.neighborFinset x).card = d) (hd : 2 ≤ d) (hk : 2 ≤ k)
    {u v : V} (hdist : ((2 * k : ℕ) : ℕ∞) ≤ G.edist u v) :
    ∃ f : V → ℝ,
      (∑ x : V, f x = 0) ∧
      0 < normSqVec f ∧
      2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) - 1) ≤
        adjQuad G f / normSqVec f := by
  let q : ℝ := (d : ℝ) - 1
  let gu := nilliBallVec G u q k
  let gv := nilliBallVec G v q k
  have hq_pos : 0 < q := by
    dsimp only [q]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hgu_nn : ∀ x : V, 0 ≤ gu x := by
    intro x
    dsimp only [gu, nilliBallVec]
    split_ifs
    · unfold nilliWeight
      split_ifs <;> positivity
    · exact le_rfl
  have hgv_nn : ∀ x : V, 0 ≤ gv x := by
    intro x
    dsimp only [gv, nilliBallVec]
    split_ifs
    · unfold nilliWeight
      split_ifs <;> positivity
    · exact le_rfl
  have hgu_u : gu u = 1 := by
    dsimp only [gu, nilliBallVec]
    have h0 : G.edist u u < (k : ℕ∞) := by
      rw [SimpleGraph.edist_self]; exact_mod_cast (by omega : 0 < k)
    rw [dif_pos h0, SimpleGraph.edist_self]
    simp [nilliWeight]
  have hgv_v : gv v = 1 := by
    dsimp only [gv, nilliBallVec]
    have h0 : G.edist v v < (k : ℕ∞) := by
      rw [SimpleGraph.edist_self]; exact_mod_cast (by omega : 0 < k)
    rw [dif_pos h0, SimpleGraph.edist_self]
    simp [nilliWeight]
  let c₁ : ℝ := ∑ x : V, gv x
  let c₂ : ℝ := ∑ x : V, gu x
  have hc₁_pos : 0 < c₁ := by
    have hle := Finset.single_le_sum (f := gv) (fun x _ => hgv_nn x) (Finset.mem_univ v)
    linarith [hgv_v]
  have hc₂_pos : 0 < c₂ := by
    have hle := Finset.single_le_sum (f := gu) (fun x _ => hgu_nn x) (Finset.mem_univ u)
    linarith [hgu_u]
  -- Disjoint supports AND zero cross-edges from `edist u v ≥ 2 k`
  have hdisj_prod : ∀ x : V, gu x * gv x = 0 := by
    intro x
    by_cases hux : G.edist u x < (k : ℕ∞)
    · have hvx : ¬ G.edist v x < (k : ℕ∞) := by
        intro hvx
        have htri : G.edist u v ≤ G.edist u x + G.edist x v := G.edist_triangle
        rw [G.edist_comm (u := x) (v := v)] at htri
        cases ha : G.edist u x with
        | top => rw [ha] at hux; exact absurd hux (not_lt.mpr le_top)
        | coe a =>
          cases hb : G.edist v x with
          | top => rw [hb] at hvx; exact absurd hvx (not_lt.mpr le_top)
          | coe b =>
            rw [ha] at hux htri
            rw [hb] at hvx htri
            have hle : ((2 * k : ℕ) : ℕ∞) ≤ ((a + b : ℕ) : ℕ∞) := by
              simpa [Nat.cast_add] using hdist.trans htri
            norm_cast at hux hvx hle
            omega
      have hgvx0 : gv x = 0 := by simp [gv, nilliBallVec, hvx]
      rw [hgvx0, mul_zero]
    · have hgux0 : gu x = 0 := by simp [gu, nilliBallVec, hux]
      rw [hgux0, zero_mul]
  have hno_cross : ∀ x y : V, G.Adj x y → gu x * gv y = 0 := by
    intro x y hxy
    by_cases hux : G.edist u x < (k : ℕ∞)
    · have hvy : ¬ G.edist v y < (k : ℕ∞) := by
        intro hvy
        have htri1 : G.edist u v ≤ G.edist u x + G.edist x v := G.edist_triangle
        have htri2 : G.edist x v ≤ G.edist x y + G.edist y v := G.edist_triangle
        have h1 : G.edist x y = 1 := G.edist_eq_one_iff_adj.mpr hxy
        rw [h1, G.edist_comm (u := y) (v := v)] at htri2
        have htri : G.edist u v ≤ G.edist u x + 1 + G.edist v y := by
          calc G.edist u v ≤ G.edist u x + G.edist x v := htri1
            _ ≤ G.edist u x + (1 + G.edist v y) := add_le_add le_rfl htri2
            _ = G.edist u x + 1 + G.edist v y := (add_assoc _ _ _).symm
        cases ha : G.edist u x with
        | top => rw [ha] at hux; exact absurd hux (not_lt.mpr le_top)
        | coe a =>
          cases hb : G.edist v y with
          | top => rw [hb] at hvy; exact absurd hvy (not_lt.mpr le_top)
          | coe b =>
            rw [ha] at hux htri
            rw [hb] at hvy htri
            have hle : ((2 * k : ℕ) : ℕ∞) ≤ ((a + 1 + b : ℕ) : ℕ∞) := by
              simpa [Nat.cast_add] using hdist.trans htri
            norm_cast at hux hvy hle
            omega
      have hgvy0 : gv y = 0 := by simp [gv, nilliBallVec, hvy]
      rw [hgvy0, mul_zero]
    · have hgux0 : gu x = 0 := by simp [gu, nilliBallVec, hux]
      rw [hgux0, zero_mul]
  let f : V → ℝ := fun x => c₁ * gu x - c₂ * gv x
  have horth : ∑ x : V, f x = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change c₁ * c₂ - c₂ * c₁ = 0
    ring
  have hnorm_f : normSqVec f = c₁ ^ 2 * normSqVec gu + c₂ ^ 2 * normSqVec gv := by
    unfold normSqVec
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f]
    have h0 := hdisj_prod x
    calc (c₁ * gu x - c₂ * gv x) ^ 2
        = c₁ ^ 2 * (gu x) ^ 2 + c₂ ^ 2 * (gv x) ^ 2 - 2 * c₁ * c₂ * (gu x * gv x) := by ring
      _ = c₁ ^ 2 * (gu x) ^ 2 + c₂ ^ 2 * (gv x) ^ 2 := by rw [h0]; ring
  have hquad_f : adjQuad G f = c₁ ^ 2 * adjQuad G gu + c₂ ^ 2 * adjQuad G gv := by
    unfold adjQuad
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
    have h1 := hno_cross x y hxy
    have h2 := hno_cross y x hxy.symm
    dsimp only [f]
    calc (c₁ * gu x - c₂ * gv x) * (c₁ * gu y - c₂ * gv y)
        = c₁ ^ 2 * (gu x * gu y) + c₂ ^ 2 * (gv x * gv y) -
          c₁ * c₂ * (gu x * gv y) - c₂ * c₁ * (gu y * gv x) := by ring
      _ = c₁ ^ 2 * (gu x * gu y) + c₂ ^ 2 * (gv x * gv y) := by rw [h1, h2]; ring
  have ⟨hnu_pos, hqu_lb⟩ := nilli_ball_rayleigh_lower_bound G hreg hd hk u
  have ⟨hnv_pos, hqv_lb⟩ := nilli_ball_rayleigh_lower_bound G hreg hd hk v
  have hnf_pos : 0 < normSqVec f := by
    rw [hnorm_f]
    exact add_pos (mul_pos (sq_pos_of_pos hc₁_pos) hnu_pos) (mul_pos (sq_pos_of_pos hc₂_pos) hnv_pos)
  refine ⟨f, horth, hnf_pos, ?_⟩
  rw [le_div_iff₀ hnf_pos, hnorm_f, hquad_f]
  set B : ℝ := 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / ((k : ℝ) - 1)
  have h1 := mul_le_mul_of_nonneg_left hqu_lb (sq_nonneg c₁)
  have h2 := mul_le_mul_of_nonneg_left hqv_lb (sq_nonneg c₂)
  linarith

end AlonBoppana

/-! ## Axiom Verification -/

#print axioms isabelle_mean_square_density_bounded
#print axioms szemeredi_refinement_variance_increment
#print axioms acl2_clique_subset_monotone
#print axioms starFamily_isIntersecting
#print axioms chvatal_principal_downset_bound
#print axioms ihara_trivial_poles
#print axioms ihara_graph_rh_iff_ramanujan
#print axioms bass_ihara_matrix_generating_identity
#print axioms dirichlet_energy_regular_graph
#print axioms nilli_ball_rayleigh_lower_bound
#print axioms alon_boppana_nilli_theorem

end Wave15.Ppr36_IharaZetaRamanujanAlonBoppana
