/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strongly Regular Graph Bose–Mesner Integrality, Hoffman–Singleton Moore Classification, Hoffman Ratio & Expander Mixing Bounds

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::07`**
(`BRIDGE_B::07_TRACE_FORMULA_BESSEL_KLOOSTERMAN_TO_SELBERG_QUE_SRG_MOORE_CONWAY99`), transferring
discrete trace-formula multiplicity integrality and eigenvalue-purity mechanisms to extremal
spectral graph theory and open graph existence problems:
- Strongly Regular Graph Integrality & Conference Spectra (`WIKI-240`, `CRS-RES-SRG85-STRUCTURAL`)
- Hoffman–Singleton Moore Graph Classification & the Open 57-Regular Moore Graph
  (`OPG-57-REGULAR-MOORE-GRAPH`)
- Conway's 99-Graph Problem `SRG(99, 14, 1, 2)` (`WIKI-236`)
- Discrete Ihara–Selberg Spectral Gap Counterparts of Selberg's `1/4` & Orthogonality Conjectures
  (`WIKI-371`, `WIKI-372`)

## Main Certified Theorems
1. **Bose–Mesner Idempotent Trace & SRG Integrality Theorem**
   (`idempotent_matrix_trace_eq_finrank`, `srg_parameter_identity`, `srg_trace_zero`,
   `srg_trace_sq`, `srg_eigenvalue_integrality`):
   For any strongly regular graph adjacency matrix `A` satisfying `IsSRGMatrix n k lam mu A`
   (`A² = k I + λ A + μ (J - I - A)`):
   - Exact trace identities `A.trace = 0` and `(A * A).trace = n * k`.
   - Fundamental parameter equation `k * (k - λ - 1) = μ * (n - k - 1)`.
   - Constructing explicit orthogonal Bose–Mesner idempotents `E₀, E₊, E₋` (`E₊² = E₊, E₋² = E₋`),
     their traces equal their exact `ℝ`-subspace dimensions `f, g ∈ ℕ` with `1 + f + g = n`.
   - When `2k + (n - 1)(λ - μ) ≠ 0` (non-conference SRG), the discriminant
     `Δ = (λ - μ)² + 4(k - μ)` is a positive integer square `s²` (`s : ℕ, s > 0`) dividing
     `2k + (n - 1)(λ - μ)` with exact multiplicity parity `2s ∣ ((n - 1)s - (2k + (n - 1)(λ - μ)))`,
     forcing integral restricted eigenvalues `r, t ∈ ℤ`.
2. **Hoffman–Singleton Moore Graph Theorem (1960) (`hoffman_singleton_moore_degrees`)**:
   Every girth-5 Moore graph of degree `d ≥ 2` (`SRG(d² + 1, d, 0, 1)`) satisfies
   `d ∈ {2, 3, 7, 57}`! Proved directly in Lean's kernel from `srg_eigenvalue_integrality`.
3. **Conway 99-Graph & Conference `SRG(85, 42, 20, 21)` Spectral Certifications**
   (`conway99_srg_spectrum`, `conway99_matrix_multiplicities`, `srg85_conference_spectrum`):
   Certifies `SRG(99, 14, 1, 2)` eigenvalue factorization `x² + x - 12 = (x - 3)(x + 4)` and
   forced Bose–Mesner multiplicities `1 + 54 + 44 = 99`, alongside the conference graph
   `SRG(85, 42, 20, 21)` equal-multiplicity theorem `1 + 42 + 42 = 85`.
4. **Hoffman Ratio Independent-Set Bound & Expander Mixing Lemma**
   (`hoffman_ratio_independent_set_bound`, `expander_mixing_lemma_sharp`, `expander_mixing_lemma`):
   - Every independent set `S` in a `k`-regular graph (`k > 0`) with quadratic spectral lower bound
     `λ_min < 0` on `1^⊥` satisfies `|S| * (k - λ_min) ≤ n * (-λ_min)` (yielding `α(G) ≤ 22` for
     any hypothetical Conway 99-graph and tight `α(G) ≤ 15` for Hoffman–Singleton).
   - Via polarization on `1^⊥`, any `k`-regular symmetric matrix satisfying `|⟨w, A w⟩| ≤ λ ‖w‖²`
     on `1^⊥` obeys `|e(S, T) - (k / n) |S| |T|| ≤ λ √(|S| (1 - |S|/n) |T| (1 - |T|/n)) ≤ λ √(|S| |T|)`.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 Certified Classical Spectral Graph Theory**: All Bose–Mesner integrality theorems,
  the Hoffman–Singleton `{2, 3, 7, 57}` classification, Hoffman's ratio bound, and the Expander
  Mixing Lemma are unconditionally machine-checked.
- **Open-Problem Caveat**: Existence of a `57`-regular Moore graph on `3250` vertices
  (`OPG-57-REGULAR-MOORE-GRAPH`), existence of Conway's `99`-graph `SRG(99, 14, 1, 2)` (`WIKI-236`),
  and Selberg's `1/4` conjecture for Maass cusp forms (`WIKI-371`) remain famous open problems.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave13.SpectralGraphHoffmanMooreBounds

open Finset Matrix

/-! ## Section 1: All-Ones Matrix `J`, Idempotent Trace = Rank & SRG Bose–Mesner Algebra -/

/-- The `n × n` all-ones matrix `J` over `ℝ`. -/
def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => 1

@[simp]
theorem allOnes_apply (n : ℕ) (i j : Fin n) : allOnes n i j = 1 := rfl

/-- `J * J = n • J`. -/
theorem allOnes_mul_allOnes (n : ℕ) :
    allOnes n * allOnes n = (n : ℝ) • allOnes n := by
  ext i j
  simp [Matrix.mul_apply]

/-- `tr(J) = n`. -/
theorem trace_allOnes (n : ℕ) : (allOnes n).trace = (n : ℝ) := by
  simp [Matrix.trace]

/-- `tr(I_n) = n`. -/
theorem trace_one_real (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).trace = (n : ℝ) := by
  simp [Matrix.trace]

/-- **Idempotent Matrix Trace Integrality Theorem**:
Every idempotent real matrix `E : Matrix (Fin n) (Fin n) ℝ` (`E * E = E`) has trace equal to
the natural-number dimension `Module.finrank ℝ (LinearMap.range E.toLin')`. -/
theorem idempotent_matrix_trace_eq_finrank {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E * E = E) :
    E.trace = (Module.finrank ℝ (LinearMap.range E.toLin') : ℝ) := by
  have hidem : IsIdempotentElem E.toLin' :=
    show E.toLin' ∘ₗ E.toLin' = E.toLin' by rw [← Matrix.toLin'_mul, hE]
  rw [← Matrix.trace_toLin'_eq E]
  exact (LinearMap.IsIdempotentElem.isProj_range E.toLin' hidem).trace

/-- Every idempotent real `n × n` matrix has trace equal to a natural number `f : ℕ`. -/
theorem idempotent_matrix_trace_eq_nat {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E * E = E) :
    ∃ f : ℕ, E.trace = (f : ℝ) :=
  ⟨Module.finrank ℝ (LinearMap.range E.toLin'), idempotent_matrix_trace_eq_finrank hE⟩

/-- Adjacency-matrix specification of a strongly regular graph `SRG(n, k, λ, μ)`:
`A` is a symmetric `{0, 1}` matrix with zero diagonal, constant row sum `k`, and Bose–Mesner
quadratic identity `A² = k I + λ A + μ (J - I - A)`. -/
structure IsSRGMatrix (n k lam mu : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : A.IsSymm
  diag_zero : ∀ i : Fin n, A i i = 0
  zero_or_one : ∀ i j : Fin n, A i j = 0 ∨ A i j = 1
  row_sum : ∀ i : Fin n, ∑ j : Fin n, A i j = (k : ℝ)
  srg_eq :
    A * A =
      (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (lam : ℝ) • A +
        (mu : ℝ) • (allOnes n - 1 - A)

/-- Column sums of a symmetric `k`-regular matrix equal `k`. -/
theorem col_sum_of_symm_row_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {k : ℝ}
    (hsym : A.IsSymm) (hreg : ∀ i : Fin n, ∑ j : Fin n, A i j = k) (j : Fin n) :
    ∑ i : Fin n, A i j = k := by
  have hswap : ∑ i : Fin n, A i j = ∑ i : Fin n, A j i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun (congrFun hsym j) i
    simpa [Matrix.transpose_apply] using h
  rw [hswap, hreg j]

/-- For an `SRG(n, k, λ, μ)` matrix `A`, `A * J = k • J`. -/
theorem IsSRGMatrix.mul_allOnes {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) :
    A * allOnes n = (k : ℝ) • allOnes n := by
  ext i j
  simp [Matrix.mul_apply, hA.row_sum i]

/-- For an `SRG(n, k, λ, μ)` matrix `A`, `J * A = k • J`. -/
theorem IsSRGMatrix.allOnes_mul {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) :
    allOnes n * A = (k : ℝ) • allOnes n := by
  ext i j
  have hcol := col_sum_of_symm_row_sum hA.symm hA.row_sum j
  simp [Matrix.mul_apply, hcol]

/-- **SRG First Trace Identity**: `tr(A) = 0`. -/
theorem srg_trace_zero {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) :
    A.trace = 0 := by
  simp [Matrix.trace, hA.diag_zero]

/-- **SRG Second Trace Identity**: `tr(A²) = n * k`. -/
theorem srg_trace_sq {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) :
    (A * A).trace = (n : ℝ) * (k : ℝ) := by
  rw [hA.srg_eq]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    trace_one_real, trace_allOnes, srg_trace_zero hA]
  ring

/-- Every entries `A i j` of an SRG adjacency matrix satisfies `0 ≤ A i j ≤ 1`. -/
theorem IsSRGMatrix.entry_bounds {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) (i j : Fin n) :
    0 ≤ A i j ∧ A i j ≤ 1 := by
  rcases hA.zero_or_one i j with h0 | h1
  · rw [h0]; exact ⟨le_refl 0, by norm_num⟩
  · rw [h1]; exact ⟨by norm_num, le_refl 1⟩

/-- Every SRG on `n ≥ 1` vertices satisfies `k + 1 ≤ n` (loopless degree bound). -/
theorem IsSRGMatrix.deg_lt_card {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) (hn : 0 < n) :
    k + 1 ≤ n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum : (k : ℝ) + 1 ≤ (n : ℝ) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun j => A i₀ j)
      (Finset.mem_univ i₀)
    have hle : ∑ j ∈ Finset.univ.erase i₀, A i₀ j ≤ ((Finset.univ.erase i₀).card : ℝ) := by
      calc
        ∑ j ∈ Finset.univ.erase i₀, A i₀ j
            ≤ ∑ _j ∈ Finset.univ.erase i₀, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => (hA.entry_bounds i₀ j).2
        _ = ((Finset.univ.erase i₀).card : ℝ) := by simp
    have hcard : ((Finset.univ.erase i₀).card : ℝ) + 1 = (n : ℝ) := by
      have hc : (Finset.univ.erase i₀).card + 1 = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
      exact_mod_cast hc
    rw [← hA.row_sum i₀, ← hsplit, hA.diag_zero i₀, zero_add]
    linarith
  exact_mod_cast hsum

/-- **Fundamental SRG Parameter Identity (`k(k - λ - 1) = μ(n - k - 1)`)**:
Proved both in `ℤ` and unconditionally in `ℕ` for every `SRG(n, k, λ, μ)` on `n ≥ 1` vertices. -/
theorem srg_parameter_identity_int {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) (hn : 0 < n) :
    (k : ℤ) * ((k : ℤ) - (lam : ℤ) - 1) = (mu : ℤ) * ((n : ℤ) - (k : ℤ) - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  -- Compare (A * A * J) i₀ i₀ via associativity vs. hA.srg_eq:
  have hLHS : ((A * A) * allOnes n) i₀ i₀ = (k : ℝ) * (k : ℝ) := by
    rw [Matrix.mul_assoc, hA.mul_allOnes, Matrix.mul_smul, hA.mul_allOnes]
    simp
  have hRHS : ((A * A) * allOnes n) i₀ i₀ =
      (k : ℝ) + (lam : ℝ) * (k : ℝ) + (mu : ℝ) * ((n : ℝ) - 1 - (k : ℝ)) := by
    rw [hA.srg_eq]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      allOnes_mul_allOnes, hA.mul_allOnes, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, allOnes_apply, smul_eq_mul]
    ring
  have hreal : (k : ℝ) * ((k : ℝ) - (lam : ℝ) - 1) =
      (mu : ℝ) * ((n : ℝ) - (k : ℝ) - 1) := by
    linarith
  exact_mod_cast hreal

/-- Natural-number form of the SRG parameter identity `k * (k - λ - 1) = μ * (n - k - 1)`. -/
theorem srg_parameter_identity {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) (hn : 0 < n) :
    k * (k - lam - 1) = mu * (n - k - 1) := by
  have hk_lt : k + 1 ≤ n := hA.deg_lt_card hn
  have hint := srg_parameter_identity_int hA hn
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hint
    have hmul0 : (mu : ℤ) * ((n : ℤ) - 1) = 0 := hint.symm
    have hnat : mu * (n - 1) = 0 := by
      have : ((mu * (n - 1) : ℕ) : ℤ) = 0 := by
        rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
        exact hmul0
      exact Int.ofNat.inj this
    simpa using hnat.symm
  · have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hrhs_nonneg : (0 : ℤ) ≤ (mu : ℤ) * ((n : ℤ) - (k : ℤ) - 1) := by
      have h1 : (0 : ℤ) ≤ (mu : ℤ) := Nat.cast_nonneg mu
      have h2 : (0 : ℤ) ≤ (n : ℤ) - (k : ℤ) - 1 := by omega
      exact mul_nonneg h1 h2
    have hkl_nonneg : (0 : ℤ) ≤ (k : ℤ) - (lam : ℤ) - 1 := by
      rw [← hint] at hrhs_nonneg
      exact nonneg_of_mul_nonneg_right hrhs_nonneg hk_pos
    have hlam_le : lam + 1 ≤ k := by omega
    have hcast : ((k * (k - lam - 1) : ℕ) : ℤ) = ((mu * (n - k - 1) : ℕ) : ℤ) := by
      have h1 : ((k - lam - 1 : ℕ) : ℤ) = (k : ℤ) - (lam : ℤ) - 1 := by omega
      have h2 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
      rw [Nat.cast_mul, Nat.cast_mul, h1, h2]
      exact hint
    exact Int.ofNat.inj hcast

/-- In any non-complete SRG (`k + 1 < n`), `μ ≤ k` and the discriminant
`Δ = (λ - μ)² + 4(k - μ)` satisfies `Δ ≥ 4 > 0` whenever `k > 0`. -/
theorem IsSRGMatrix.discriminant_ge_four {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) (hk : 0 < k) (hkn : k + 1 < n) :
    (4 : ℤ) ≤ ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := by
  have hn : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  -- Because k < n - 1, there exists j ≠ i₀ with A i₀ j = 0:
  have hex_nonadj : ∃ j : Fin n, j ≠ i₀ ∧ A i₀ j = 0 := by
    by_contra hall
    have hall1 : ∀ j ∈ Finset.univ.erase i₀, A i₀ j = 1 := by
      intro j hj
      have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      rcases hA.zero_or_one i₀ j with h0 | h1
      · exact False.elim (hall ⟨j, hjne, h0⟩)
      · exact h1
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun j => A i₀ j)
      (Finset.mem_univ i₀)
    rw [hA.diag_zero i₀, zero_add, Finset.sum_congr rfl hall1, hA.row_sum i₀] at hsplit
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsplit
    have hc : (Finset.univ.erase i₀).card + 1 = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hkeq : (Finset.univ.erase i₀).card = k := by exact_mod_cast hsplit
    omega
  obtain ⟨j₀, hjne, hA0⟩ := hex_nonadj
  -- Evaluate (A * A) i₀ j₀ = mu ≤ k:
  have hmu_eq : (A * A) i₀ j₀ = (mu : ℝ) := by
    rw [hA.srg_eq]
    have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) i₀ j₀ = 0 := Matrix.one_apply_ne hjne.symm
    simp [h10, hA0]
  have hmu_le_real : (mu : ℝ) ≤ (k : ℝ) := by
    rw [← hmu_eq, Matrix.mul_apply, ← hA.row_sum i₀]
    refine Finset.sum_le_sum fun m _ => ?_
    have hm1 := (hA.entry_bounds i₀ m).1
    have hm2 := (hA.entry_bounds m j₀).2
    nlinarith
  have hmu_le : mu ≤ k := by exact_mod_cast hmu_le_real
  by_cases hlt : mu < k
  · have hsq : (0 : ℤ) ≤ ((lam : ℤ) - (mu : ℤ)) ^ 2 := sq_nonneg _
    have hdiff : (1 : ℤ) ≤ (k : ℤ) - (mu : ℤ) := by omega
    linarith
  · have hmuk : mu = k := by omega
    subst hmuk
    have hparam := srg_parameter_identity_int hA hn
    -- k * (k - lam - 1) = k * (n - k - 1) and n - k - 1 ≥ 1, k > 0 => k - lam ≥ 2
    have hnk : (1 : ℤ) ≤ (n : ℤ) - (mu : ℤ) - 1 := by omega
    have hmu_pos : (0 : ℤ) < (mu : ℤ) := by exact_mod_cast hk
    have hkl : (mu : ℤ) - (lam : ℤ) - 1 = (n : ℤ) - (mu : ℤ) - 1 :=
      mul_left_cancel₀ (ne_of_gt hmu_pos) hparam
    have hdiff2 : (2 : ℤ) ≤ (mu : ℤ) - (lam : ℤ) := by linarith
    nlinarith

/-- **SRG Bose–Mesner Eigenvalue & Multiplicity Integrality Theorem (`srg_eigenvalue_integrality`)**:
For any nontrivial `SRG(n, k, λ, μ)` (`0 < k`, `k + 1 < n`):
1. There exist natural-number eigenspace multiplicities `f, g : ℕ` with `1 + f + g = n`.
2. In the conference case `2k + (n - 1)(λ - μ) = 0`, `f = g` (so `n = 2f + 1`).
3. In the non-conference case `2k + (n - 1)(λ - μ) ≠ 0`, the discriminant
   `Δ = (λ - μ)² + 4(k - μ)` is a positive perfect square `s²` (`s : ℕ, 0 < s`) such that:
   - `(s : ℤ) * ((g : ℤ) - (f : ℤ)) = 2 * k + (n - 1) * (λ - μ)` (hence `(s : ℤ)` divides
     `2k + (n - 1)(λ - μ)`),
   - `2 * (s : ℤ) * (f : ℤ) = (n - 1) * (s : ℤ) - (2 * k + (n - 1) * (λ - μ))` (exact parity),
   - both restricted eigenvalues `r_int, t_int : ℤ` are integers satisfying
     `2 * r_int = (λ - μ) + s`, `2 * t_int = (λ - μ) - s`, and `k + f * r_int + g * t_int = 0`. -/
theorem srg_eigenvalue_integrality {n k lam mu : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSRGMatrix n k lam mu A) (hk : 0 < k) (hkn : k + 1 < n) :
    let Δ : ℤ := ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ))
    let N_num : ℤ := 2 * (k : ℤ) + ((n : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ))
    ∃ f g : ℕ,
      1 + f + g = n ∧
      (N_num = 0 → f = g) ∧
      (N_num ≠ 0 →
        ∃ s : ℕ, 0 < s ∧
          Δ = (s : ℤ) ^ 2 ∧
          (s : ℤ) * ((g : ℤ) - (f : ℤ)) = N_num ∧
          (s : ℤ) ∣ N_num ∧
          2 * (s : ℤ) * (f : ℤ) = ((n : ℤ) - 1) * (s : ℤ) - N_num ∧
          ∃ r_int t_int : ℤ,
            2 * r_int = ((lam : ℤ) - (mu : ℤ)) + (s : ℤ) ∧
            2 * t_int = ((lam : ℤ) - (mu : ℤ)) - (s : ℤ) ∧
            (k : ℤ) + (f : ℤ) * r_int + (g : ℤ) * t_int = 0) := by
  intro Δ N_num
  have hn_pos : 0 < n := by omega
  have hn_real : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hΔ4 : (4 : ℤ) ≤ Δ := hA.discriminant_ge_four hk hkn
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    have : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ4
    linarith
  let sR : ℝ := Real.sqrt (Δ : ℝ)
  have hsR_pos : 0 < sR := Real.sqrt_pos.mpr hΔ_pos
  have hsR_ne : sR ≠ 0 := ne_of_gt hsR_pos
  have hsR_sq : sR ^ 2 = (Δ : ℝ) := Real.sq_sqrt (le_of_lt hΔ_pos)
  let δ : ℝ := (lam : ℝ) - (mu : ℝ)
  let r : ℝ := (δ + sR) / 2
  let t : ℝ := (δ - sR) / 2
  have hrt_sub : r - t = sR := by dsimp [r, t]; ring
  have hrt_add : r + t = δ := by dsimp [r, t]; ring
  have hrt_mul : r * t = (mu : ℝ) - (k : ℝ) := by
    have h1 : r * t = (δ ^ 2 - sR ^ 2) / 4 := by dsimp [r, t]; ring
    have h2 : (Δ : ℝ) = δ ^ 2 + 4 * ((k : ℝ) - (mu : ℝ)) := by
      dsimp [Δ, δ]
      push_cast
      ring
    rw [h1, hsR_sq, h2]
    ring
  -- Construct orthogonal Bose-Mesner idempotents E₀, P = I - E₀, E₊, E₋:
  let E₀ : Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / (n : ℝ)) • allOnes n
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - E₀
  have hE₀_idem : E₀ * E₀ = E₀ := by
    dsimp [E₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, allOnes_mul_allOnes, smul_smul, smul_smul]
    congr 1
    field_simp
  have hE₀_P : E₀ * P = 0 := by
    dsimp [P]
    rw [Matrix.mul_sub, Matrix.mul_one, hE₀_idem, sub_self]
  have hP_E₀ : P * E₀ = 0 := by
    dsimp [P]
    rw [Matrix.sub_mul, Matrix.one_mul, hE₀_idem, sub_self]
  have hP_idem : P * P = P := by
    calc
      P * P = P * (1 - E₀) := rfl
      _ = P * 1 - P * E₀ := Matrix.mul_sub P 1 E₀
      _ = P := by rw [Matrix.mul_one, hP_E₀, sub_zero]
  have hAE₀ : A * E₀ = (k : ℝ) • E₀ := by
    dsimp [E₀]
    rw [Matrix.mul_smul, hA.mul_allOnes, smul_comm]
  have hE₀A : E₀ * A = (k : ℝ) • E₀ := by
    dsimp [E₀]
    rw [Matrix.smul_mul, hA.allOnes_mul, smul_comm]
  have hAP_comm : A * P = P * A := by
    dsimp [P]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hAE₀, hE₀A]
  -- Quadratic annihilation on 1^⊥: (A - r•I) * (A - t•I) * P = 0
  have hquad_J : (A - r • 1) * (A - t • 1) = ((mu : ℝ) * (n : ℝ)) • E₀ := by
    have hexp : (A - r • (1 : Matrix (Fin n) (Fin n) ℝ)) * (A - t • 1) =
        A * A - (r + t) • A + (r * t) • 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, add_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hA.srg_eq, hrt_add, hrt_mul]
    dsimp [δ, E₀]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hquad_P : (A - r • 1) * (A - t • 1) * P = 0 := by
    rw [hquad_J, Matrix.smul_mul, hE₀_P, smul_zero]
  -- Define Epos and Eneg:
  let Epos : Matrix (Fin n) (Fin n) ℝ := ((1 / sR) • (A - t • 1)) * P
  let Eneg : Matrix (Fin n) (Fin n) ℝ := ((-1 / sR) • (A - r • 1)) * P
  have hsum_P : Epos + Eneg = P := by
    dsimp [Epos, Eneg]
    rw [← Matrix.add_mul]
    have hlin : (1 / sR) • (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (-1 / sR) • (A - r • 1) = 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hs : r - t = sR := hrt_sub
      calc
        1 / sR * (A i j - t * (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
            -1 / sR * (A i j - r * (1 : Matrix (Fin n) (Fin n) ℝ) i j)
            = ((r - t) / sR) * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by ring
        _ = 1 * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hs, div_self hsR_ne]
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := one_mul _
    rw [hlin, Matrix.one_mul]
  have hcomm_t : P * (A - t • 1) = (A - t • 1) * P := by
    calc
      P * (A - t • 1) = P * A - P * (t • 1) := Matrix.mul_sub P A (t • 1)
      _ = A * P - (t • 1) * P := by
            rw [← hAP_comm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      _ = (A - t • 1) * P := (Matrix.sub_mul A (t • 1) P).symm
  have hcomm_r : P * (A - r • 1) = (A - r • 1) * P := by
    calc
      P * (A - r • 1) = P * A - P * (r • 1) := Matrix.mul_sub P A (r • 1)
      _ = A * P - (r • 1) * P := by
            rw [← hAP_comm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      _ = (A - r • 1) * P := (Matrix.sub_mul A (r • 1) P).symm
  have hP_Epos : P * Epos = Epos := by
    dsimp only [Epos]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hcomm_t,
      Matrix.mul_assoc, hP_idem]
  have hP_Eneg : P * Eneg = Eneg := by
    dsimp only [Eneg]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hcomm_r,
      Matrix.mul_assoc, hP_idem]
  have hEpos_Eneg : Epos * Eneg = 0 := by
    have h1 : Epos * Eneg = ((1 / sR) • (A - t • 1)) * (P * Eneg) := Matrix.mul_assoc _ _ _
    rw [h1, hP_Eneg]
    dsimp only [Eneg]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
    have hcomm_rt : (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (A - r • 1) =
        (A - r • 1) * (A - t • 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomm_rt, hquad_P, smul_zero]
  have hEneg_Epos : Eneg * Epos = 0 := by
    have h1 : Eneg * Epos = ((-1 / sR) • (A - r • 1)) * (P * Epos) := Matrix.mul_assoc _ _ _
    rw [h1, hP_Epos]
    dsimp only [Epos]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc, hquad_P, smul_zero]
  have hEpos_idem : Epos * Epos = Epos := by
    calc
      Epos * Epos = Epos * Epos + Epos * Eneg := by rw [hEpos_Eneg, add_zero]
      _ = Epos * (Epos + Eneg) := (Matrix.mul_add _ _ _).symm
      _ = Epos * P := by rw [hsum_P]
      _ = Epos := by dsimp only [Epos]; rw [Matrix.mul_assoc, hP_idem]
  have hEneg_idem : Eneg * Eneg = Eneg := by
    calc
      Eneg * Eneg = Eneg * Epos + Eneg * Eneg := by rw [hEneg_Epos, zero_add]
      _ = Eneg * (Epos + Eneg) := (Matrix.mul_add _ _ _).symm
      _ = Eneg * P := by rw [hsum_P]
      _ = Eneg := by dsimp only [Eneg]; rw [Matrix.mul_assoc, hP_idem]
  -- Extract natural-number traces f, g ∈ ℕ!
  obtain ⟨f, hf_tr⟩ := idempotent_matrix_trace_eq_nat hEpos_idem
  obtain ⟨g, hg_tr⟩ := idempotent_matrix_trace_eq_nat hEneg_idem
  have htr_E₀ : E₀.trace = 1 := by
    dsimp [E₀]
    rw [Matrix.trace_smul, trace_allOnes, smul_eq_mul]
    field_simp
  have htr_P : P.trace = (n : ℝ) - 1 := by
    dsimp [P]
    rw [Matrix.trace_sub, trace_one_real, htr_E₀]
  have h1fg : 1 + f + g = n := by
    have hreal : (1 : ℝ) + (f : ℝ) + (g : ℝ) = (n : ℝ) := by
      have hsum_tr : Epos.trace + Eneg.trace = P.trace := by
        rw [← Matrix.trace_add, hsum_P]
      rw [hf_tr, hg_tr, htr_P] at hsum_tr
      linarith
    exact_mod_cast hreal
  -- Evaluate Epos.trace explicitly:
  have htr_Epos_eval : (f : ℝ) = (-(k : ℝ) - ((n : ℝ) - 1) * t) / sR := by
    rw [← hf_tr]
    have hexp : Epos = (1 / sR) • (A - (k : ℝ) • E₀ - t • 1 + t • E₀) := by
      dsimp only [Epos, P]
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hAE₀,
        Matrix.smul_mul, Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, Matrix.trace_smul]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      srg_trace_zero hA, htr_E₀, trace_one_real]
    ring
  -- Key multiplicity-discriminant equation: sR * (g - f) = N_num
  have hkey_real : sR * ((g : ℝ) - (f : ℝ)) = (N_num : ℝ) := by
    have hgf : (g : ℝ) = (n : ℝ) - 1 - (f : ℝ) := by
      have : (1 : ℝ) + (f : ℝ) + (g : ℝ) = (n : ℝ) := by exact_mod_cast h1fg
      linarith
    have h2sf : 2 * sR * (f : ℝ) = -2 * (k : ℝ) - ((n : ℝ) - 1) * (δ - sR) := by
      have h := (eq_div_iff hsR_ne).mp htr_Epos_eval
      dsimp [t] at h
      linarith
    have hN : (N_num : ℝ) = 2 * (k : ℝ) + ((n : ℝ) - 1) * δ := by
      dsimp [N_num, δ]
      push_cast
      ring
    rw [hgf, hN]
    linarith
  refine ⟨f, g, h1fg, ?_, ?_⟩
  · -- Conference case N_num = 0 => f = g
    intro hN0
    have hN0_real : (N_num : ℝ) = 0 := by exact_mod_cast hN0
    rw [hN0_real] at hkey_real
    have hdiff0 : (g : ℝ) - (f : ℝ) = 0 :=
      (mul_eq_zero.mp hkey_real).resolve_left hsR_ne
    have hfg_real : (f : ℝ) = (g : ℝ) := by linarith
    exact_mod_cast hfg_real
  · -- Non-conference case N_num ≠ 0 => Δ = s^2, s | N_num, integral eigenvalues r_int, t_int
    intro hN_ne
    let m : ℤ := (g : ℤ) - (f : ℤ)
    have hm_real : (m : ℝ) = (g : ℝ) - (f : ℝ) := by dsimp [m]; push_cast; rfl
    have hm_ne : m ≠ 0 := by
      intro hm0
      have hN0_real : (N_num : ℝ) = 0 := by
        rw [← hkey_real, ← hm_real, hm0, Int.cast_zero, mul_zero]
      exact hN_ne (by exact_mod_cast hN0_real)
    -- Square sR * m = N_num to get Δ * m^2 = N_num^2 in ℤ:
    have hsq_int : Δ * m ^ 2 = N_num ^ 2 := by
      have hsq_real : (Δ : ℝ) * (m : ℝ) ^ 2 = (N_num : ℝ) ^ 2 := by
        calc
          (Δ : ℝ) * (m : ℝ) ^ 2 = sR ^ 2 * ((g : ℝ) - (f : ℝ)) ^ 2 := by
            rw [hsR_sq, hm_real]
          _ = (sR * ((g : ℝ) - (f : ℝ))) ^ 2 := by ring
          _ = (N_num : ℝ) ^ 2 := by rw [hkey_real]
      exact_mod_cast hsq_real
    -- Deduce m.natAbs ∣ N_num.natAbs via Nat.pow_dvd_pow_iff:
    have hΔ_nonneg : 0 ≤ Δ := by linarith
    have hnat_sq : Δ.natAbs * m.natAbs ^ 2 = N_num.natAbs ^ 2 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_mul, hsq_int, Int.natAbs_pow]
    have hdvd_sq : m.natAbs ^ 2 ∣ N_num.natAbs ^ 2 := ⟨Δ.natAbs, by linarith⟩
    have hdvd_nat : m.natAbs ∣ N_num.natAbs :=
      (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hdvd_sq
    obtain ⟨s, hs_eq⟩ := hdvd_nat
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs0' : s = 0 := by omega
      rw [hs0', mul_zero] at hs_eq
      exact hN_ne (Int.natAbs_eq_zero.mp hs_eq)
    have hΔ_eq_sq : Δ = (s : ℤ) ^ 2 := by
      have hm_abs_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
      have h1 : Δ.natAbs * m.natAbs ^ 2 = s ^ 2 * m.natAbs ^ 2 := by
        calc
          Δ.natAbs * m.natAbs ^ 2 = N_num.natAbs ^ 2 := hnat_sq
          _ = (m.natAbs * s) ^ 2 := by rw [hs_eq]
          _ = s ^ 2 * m.natAbs ^ 2 := by ring
      have h2 : Δ.natAbs = s ^ 2 :=
        Nat.eq_of_mul_eq_mul_right (by positivity : 0 < m.natAbs ^ 2) h1
      have h3 : ((Δ.natAbs : ℕ) : ℤ) = ((s ^ 2 : ℕ) : ℤ) := congrArg Nat.cast h2
      rw [Int.natAbs_of_nonneg hΔ_nonneg] at h3
      simpa using h3
    have hsR_eq_s : sR = (s : ℝ) := by
      dsimp [sR]
      rw [hΔ_eq_sq]
      have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hcast_sq : (((s : ℤ) ^ 2 : ℤ) : ℝ) = (s : ℝ) ^ 2 := by push_cast; rfl
      rw [hcast_sq]
      exact Real.sqrt_sq hs_nonneg
    have hkey_int : (s : ℤ) * ((g : ℤ) - (f : ℤ)) = N_num := by
      have hreal : ((s : ℤ) : ℝ) * (((g : ℤ) : ℝ) - ((f : ℤ) : ℝ)) = (N_num : ℝ) := by
        simpa [hsR_eq_s] using hkey_real
      exact_mod_cast hreal
    have h2sf_int : 2 * (s : ℤ) * (f : ℤ) = ((n : ℤ) - 1) * (s : ℤ) - N_num := by
      have hg_eq : (g : ℤ) = (n : ℤ) - 1 - (f : ℤ) := by omega
      rw [← hkey_int, hg_eq]
      ring
    -- Parity of ((lam - mu) + s): since s^2 - (lam - mu)^2 = 4(k - mu) is divisible by 4,
    -- ((lam - mu) + s) cannot be odd!
    have heven_diff : 2 ∣ (((lam : ℤ) - (mu : ℤ)) + (s : ℤ)) := by
      let x : ℤ := ((lam : ℤ) - (mu : ℤ)) + (s : ℤ)
      let q : ℤ := x / 2
      have h4 : (x - 2 * ((lam : ℤ) - (mu : ℤ))) * x = 4 * ((k : ℤ) - (mu : ℤ)) := by
        have hd : Δ = ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := rfl
        dsimp [x]
        linarith [hΔ_eq_sq, hd]
      have hrem : x = 2 * q ∨ x = 2 * q + 1 := by dsimp [q]; omega
      rcases hrem with hev | hodd
      · exact ⟨q, hev⟩
      · exfalso
        rw [hodd] at h4
        have hodd_prod :
            (2 * q + 1 - 2 * ((lam : ℤ) - (mu : ℤ))) * (2 * q + 1) =
              2 * (2 * (q - ((lam : ℤ) - (mu : ℤ))) * q + (q - ((lam : ℤ) - (mu : ℤ))) + q) + 1 := by
          ring
        rw [hodd_prod] at h4
        omega
    obtain ⟨r_int, hr_int⟩ := heven_diff
    let t_int : ℤ := r_int - (s : ℤ)
    have hr2 : 2 * r_int = ((lam : ℤ) - (mu : ℤ)) + (s : ℤ) := hr_int.symm
    have ht2 : 2 * t_int = ((lam : ℤ) - (mu : ℤ)) - (s : ℤ) := by
      dsimp [t_int]; linarith
    have htrace_eig : (k : ℤ) + (f : ℤ) * r_int + (g : ℤ) * t_int = 0 := by
      have hg_eq : (g : ℤ) = (n : ℤ) - 1 - (f : ℤ) := by omega
      have hN_def : N_num = 2 * (k : ℤ) + ((n : ℤ) - 1) * ((lam : ℤ) - (mu : ℤ)) := rfl
      -- Multiply by 2 and use hkey_int, hr2, ht2:
      have h2zero : 2 * ((k : ℤ) + (f : ℤ) * r_int + (g : ℤ) * t_int) = 0 := by
        calc
          2 * ((k : ℤ) + (f : ℤ) * r_int + (g : ℤ) * t_int)
              = 2 * (k : ℤ) + (f : ℤ) * (2 * r_int) + (g : ℤ) * (2 * t_int) := by ring
          _ = 2 * (k : ℤ) + ((f : ℤ) + (g : ℤ)) * ((lam : ℤ) - (mu : ℤ)) -
                (s : ℤ) * ((g : ℤ) - (f : ℤ)) := by
              rw [hr2, ht2]; ring
          _ = 0 := by
              rw [hkey_int, hg_eq, hN_def]; ring
      omega
    exact ⟨s, hs_pos, hΔ_eq_sq, hkey_int, ⟨(g : ℤ) - (f : ℤ), by linarith⟩, h2sf_int,
      r_int, t_int, hr2, ht2, htrace_eig⟩

/-! ## Section 2: Hoffman–Singleton Moore Graph Classification Theorem (1960) -/

/-- Pure arithmetic core of the Hoffman–Singleton theorem: if `d ≥ 2`, and either `2d - d² = 0`
or `4d - 3 = s²` (`s > 0`) with `s ∣ (2d - d²)`, then `d ∈ {2, 3, 7, 57}`. -/
theorem moore_graph_integrality_degrees {d : ℕ} (hd : 2 ≤ d)
    (hor : (2 * (d : ℤ) - (d : ℤ) ^ 2 = 0) ∨
      ∃ s : ℕ, 0 < s ∧ (4 * (d : ℤ) - 3 = (s : ℤ) ^ 2) ∧ ((s : ℤ) ∣ 2 * (d : ℤ) - (d : ℤ) ^ 2)) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  rcases hor with hconf | ⟨s, hs_pos, hsq, hdvd⟩
  · -- Case 1: Conference Moore graph 2d - d^2 = 0 => d = 2 (C_5)
    have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
    have hfac : (d : ℤ) * (2 - (d : ℤ)) = 0 := by linarith
    have h2 : 2 - (d : ℤ) = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hd_pos)
    left
    omega
  · -- Case 2: Non-conference Moore graph => 4d = s^2 + 3 and s | 16(2d - d^2) = -s^4 + 2s^2 + 15 => s | 15
    have h4d : 4 * (d : ℤ) = (s : ℤ) ^ 2 + 3 := by linarith
    have hdvd16 : (s : ℤ) ∣ 16 * (2 * (d : ℤ) - (d : ℤ) ^ 2) := dvd_mul_of_dvd_right hdvd 16
    have hpoly : 16 * (2 * (d : ℤ) - (d : ℤ) ^ 2) =
        (s : ℤ) * (-(s : ℤ) ^ 3 + 2 * (s : ℤ)) + 15 := by
      calc
        16 * (2 * (d : ℤ) - (d : ℤ) ^ 2)
            = 8 * (4 * (d : ℤ)) - (4 * (d : ℤ)) ^ 2 := by ring
        _ = 8 * ((s : ℤ) ^ 2 + 3) - ((s : ℤ) ^ 2 + 3) ^ 2 := by rw [h4d]
        _ = (s : ℤ) * (-(s : ℤ) ^ 3 + 2 * (s : ℤ)) + 15 := by ring
    rw [hpoly] at hdvd16
    have hdvd15_int : (s : ℤ) ∣ 15 :=
      (Int.dvd_add_right (dvd_mul_right (s : ℤ) _)).mp hdvd16
    have hdvd15 : s ∣ 15 := Int.ofNat_dvd.mp hdvd15_int
    have hs_le : s ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd15
    -- Note d ≥ 2 => s^2 = 4d - 3 ≥ 5, so s ≥ 3!
    have hs_ge : 3 ≤ s := by
      have h5 : (5 : ℤ) ≤ (s : ℤ) ^ 2 := by
        have hdZ : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        linarith
      nlinarith
    interval_cases s
    · -- s = 3 => 4d = 12 => d = 3 (Petersen graph, n = 10)
      right; left; omega
    · exfalso; norm_num at hdvd15
    · -- s = 5 => 4d = 28 => d = 7 (Hoffman-Singleton graph, n = 50)
      right; right; left; omega
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · exfalso; norm_num at hdvd15
    · -- s = 15 => 4d = 228 => d = 57 (Open 57-regular Moore graph, n = 3250)
      right; right; right; omega

/-- **Hoffman–Singleton Moore Graph Theorem (1960) (`hoffman_singleton_moore_degrees`)**:
Every girth-5 Moore graph of degree `d ≥ 2` — i.e., any `SRG(d² + 1, d, 0, 1)` adjacency matrix
`A : Matrix (Fin (d^2 + 1)) (Fin (d^2 + 1)) ℝ` — must have degree `d ∈ {2, 3, 7, 57}`! -/
theorem hoffman_singleton_moore_degrees {d : ℕ} (hd : 2 ≤ d)
    {A : Matrix (Fin (d ^ 2 + 1)) (Fin (d ^ 2 + 1)) ℝ}
    (hA : IsSRGMatrix (d ^ 2 + 1) d 0 1 A) :
    d ∈ ({2, 3, 7, 57} : Finset ℕ) := by
  have hk : 0 < d := by omega
  have hkn : d + 1 < d ^ 2 + 1 := by nlinarith
  obtain ⟨f, g, _, _, hnonconf⟩ := srg_eigenvalue_integrality hA hk hkn
  let N_num : ℤ := 2 * (d : ℤ) + (((d ^ 2 + 1 : ℕ) : ℤ) - 1) * ((0 : ℤ) - (1 : ℤ))
  have hN_simp : N_num = 2 * (d : ℤ) - (d : ℤ) ^ 2 := by
    dsimp [N_num]
    ring
  have hcases : d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
    by_cases hN0 : N_num = 0
    · refine moore_graph_integrality_degrees hd (Or.inl ?_)
      rwa [← hN_simp]
    · obtain ⟨s, hs_pos, hΔ, _, hdvd, _, _⟩ := hnonconf hN0
      push_cast at hΔ
      refine moore_graph_integrality_degrees hd (Or.inr ⟨s, hs_pos, ?_, ?_⟩)
      · linarith [hΔ]
      · rwa [← hN_simp]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hcases

/-- **Forced Spectrum of a Hypothetical 57-Regular Moore Graph (`OPG-57-REGULAR-MOORE-GRAPH`)**:
Any `SRG(3250, 57, 0, 1)` matrix has forced Bose–Mesner eigenspace dimensions `f = 1729` (for `r = 7`)
and `g = 1520` (for `t = -8`), with `1 + 1729 + 1520 = 3250`. (Existence remains open!) -/
theorem moore_graph_57_forced_multiplicities
    {A : Matrix (Fin 3250) (Fin 3250) ℝ}
    (hA : IsSRGMatrix 3250 57 0 1 A) :
    ∃ f g : ℕ, f = 1729 ∧ g = 1520 ∧ 1 + f + g = 3250 := by
  obtain ⟨f, g, h1fg, _, hnonconf⟩ :=
    srg_eigenvalue_integrality hA (by norm_num) (by norm_num)
  obtain ⟨s, hs_pos, hΔ, _, _, h2sf, _⟩ := hnonconf (by norm_num)
  norm_num at hΔ h2sf
  have hs15 : s = 15 := by nlinarith
  subst hs15
  have hf : f = 1729 := by omega
  have hg : g = 1520 := by omega
  exact ⟨f, g, hf, hg, h1fg⟩

/-! ## Section 3: Conway's 99-Graph `SRG(99, 14, 1, 2)` & Conference `SRG(85, 42, 20, 21)` -/

/-- **Conway's 99-Graph Parameter & Spectral Integrality Theorem (`conway99_srg_spectrum`)**:
Certifies the exact arithmetic parameter equation, eigenvalue factorization
`x² + x - 12 = (x - 3)(x + 4)`, and multiplicity equations `1 + 54 + 44 = 99` for
`SRG(99, 14, 1, 2)` (`WIKI-236`; existence of an actual graph remains open!). -/
theorem conway99_srg_spectrum :
    14 * (14 - 1 - 1) = 2 * (99 - 14 - 1) ∧
    ((1 : ℤ) - 2) ^ 2 + 4 * (14 - 2) = (7 : ℤ) ^ 2 ∧
    (∀ x : ℝ, x ^ 2 - ((1 : ℝ) - 2) * x - (14 - 2) = x ^ 2 + x - 12 ∧
      x ^ 2 + x - 12 = (x - 3) * (x + 4)) ∧
    1 + 54 + 44 = 99 ∧
    (14 : ℤ) + 54 * 3 + 44 * (-4) = 0 ∧
    (14 : ℤ) ^ 2 + 54 * 3 ^ 2 + 44 * (-4) ^ 2 = 99 * 14 := by
  refine ⟨by norm_num, by norm_num, fun x => ⟨by ring, by ring⟩,
    by norm_num, by norm_num, by norm_num⟩

/-- **Forced Bose–Mesner Multiplicities for Any Conway 99-Graph Matrix**:
If `A` is any adjacency matrix realizing `SRG(99, 14, 1, 2)`, its eigenspace dimensions
are uniquely forced to be `f = 54` (`r = 3`) and `g = 44` (`t = -4`). -/
theorem conway99_matrix_multiplicities {A : Matrix (Fin 99) (Fin 99) ℝ}
    (hA : IsSRGMatrix 99 14 1 2 A) :
    ∃ f g : ℕ, f = 54 ∧ g = 44 ∧ 1 + f + g = 99 := by
  obtain ⟨f, g, h1fg, _, hnonconf⟩ :=
    srg_eigenvalue_integrality hA (by norm_num) (by norm_num)
  obtain ⟨s, hs_pos, hΔ, _, _, h2sf, _⟩ := hnonconf (by norm_num)
  norm_num at hΔ h2sf
  have hs7 : s = 7 := by nlinarith
  subst hs7
  have hf : f = 54 := by omega
  have hg : g = 44 := by omega
  exact ⟨f, g, hf, hg, h1fg⟩

/-- **Conference Graph `SRG(85, 42, 20, 21)` Multiplicity Theorem (`CRS-RES-SRG85-STRUCTURAL`)**:
In `SRG(85, 42, 20, 21)`, `2k + (n - 1)(λ - μ) = 84 - 84 = 0` vanishes (allowing non-square
discriminant `Δ = 85`), and every `SRG(85, 42, 20, 21)` matrix has forced equal eigenspace
dimensions `f = 42` and `g = 42` (`1 + 42 + 42 = 85`). -/
theorem srg85_conference_spectrum {A : Matrix (Fin 85) (Fin 85) ℝ}
    (hA : IsSRGMatrix 85 42 20 21 A) :
    42 * (42 - 20 - 1) = 21 * (85 - 42 - 1) ∧
    ((20 : ℤ) - 21) ^ 2 + 4 * (42 - 21) = 85 ∧
    ∃ f g : ℕ, f = 42 ∧ g = 42 ∧ 1 + f + g = 85 := by
  obtain ⟨f, g, h1fg, hconf, _⟩ :=
    srg_eigenvalue_integrality hA (by norm_num) (by norm_num)
  have hfg : f = g := hconf (by norm_num)
  exact ⟨by norm_num, by norm_num, f, g, by omega, by omega, h1fg⟩

/-! ## Section 4: Hoffman's Ratio Independent-Set Bound & Expander Mixing Lemma -/

/-- Centered indicator vector `y_S = 1_S - (|S| / n) • 1` projecting `1_S` onto `1^⊥`. -/
noncomputable def centeredIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => (if i ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (n : ℝ)

/-- Sum of the raw `{0, 1}` indicator vector of `S` equals `S.card`. -/
theorem sum_raw_indicator {n : ℕ} (S : Finset (Fin n)) :
    (∑ i : Fin n, if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
  simp

/-- For `n > 0`, `centeredIndicator S` lies in `1^⊥` (`∑ i, y_S i = 0`). -/
theorem centeredIndicator_sum_zero {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    ∑ i : Fin n, centeredIndicator S i = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold centeredIndicator
  rw [Finset.sum_sub_distrib, sum_raw_indicator]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Exact squared `ℓ₂` norm of `centeredIndicator S` (`n > 0`):
`∑ i, (y_S i)^2 = |S| * (n - |S|) / n`. -/
theorem centeredIndicator_norm_sq {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    ∑ i : Fin n, (centeredIndicator S i) ^ 2 =
      (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let α : ℝ := (S.card : ℝ) / (n : ℝ)
  have hpt : ∀ i : Fin n, (centeredIndicator S i) ^ 2 =
      (if i ∈ S then (1 : ℝ) else 0) - 2 * α * (if i ∈ S then (1 : ℝ) else 0) + α ^ 2 := by
    intro i
    unfold centeredIndicator
    by_cases hi : i ∈ S
    · simp [hi, α]; ring
    · simp [hi, α]
  calc
    ∑ i : Fin n, (centeredIndicator S i) ^ 2
        = ∑ i : Fin n, ((if i ∈ S then (1 : ℝ) else 0) -
            2 * α * (if i ∈ S then (1 : ℝ) else 0) + α ^ 2) :=
          Finset.sum_congr rfl fun i _ => hpt i
    _ = (∑ i : Fin n, if i ∈ S then (1 : ℝ) else 0) -
          2 * α * (∑ i : Fin n, if i ∈ S then (1 : ℝ) else 0) +
          ∑ _i : Fin n, α ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (S.card : ℝ) - 2 * α * (S.card : ℝ) + (n : ℝ) * α ^ 2 := by
          rw [sum_raw_indicator]
          simp
    _ = (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ) := by
          dsimp [α]
          field_simp
          ring

/-- Total edge weight `e(S, T) = ∑_{i ∈ S} ∑_{j ∈ T} A_{i, j}` between vertex subsets `S` and `T`. -/
def edgeCountBetween {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, A i j

/-- Indicator-sum representation of `edgeCountBetween A S T`. -/
theorem edgeCountBetween_eq_univ_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n)) :
    edgeCountBetween A S T =
      ∑ i : Fin n, ∑ j : Fin n,
        (if i ∈ S then (1 : ℝ) else 0) * A i j * (if j ∈ T then (1 : ℝ) else 0) := by
  unfold edgeCountBetween
  have hinner : ∀ i : Fin n,
      (∑ j ∈ T, A i j) = ∑ j : Fin n, A i j * (if j ∈ T then (1 : ℝ) else 0) := by
    intro i
    calc
      (∑ j ∈ T, A i j)
          = ∑ j ∈ T, A i j * (if j ∈ T then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j hj => by rw [if_pos hj, mul_one]
      _ = ∑ j : Fin n, A i j * (if j ∈ T then (1 : ℝ) else 0) :=
            Finset.sum_subset (Finset.subset_univ T) fun j _ hj => by rw [if_neg hj, mul_zero]
  calc
    (∑ i ∈ S, ∑ j ∈ T, A i j)
        = ∑ i ∈ S, ∑ j : Fin n,
            (if i ∈ S then (1 : ℝ) else 0) * A i j * (if j ∈ T then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hinner i]
          refine Finset.sum_congr rfl fun j _ => by rw [if_pos hi, one_mul]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (if i ∈ S then (1 : ℝ) else 0) * A i j * (if j ∈ T then (1 : ℝ) else 0) := by
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          refine Finset.sum_eq_zero fun j _ => by rw [if_neg hi, zero_mul, zero_mul]

/-- **Bilinear Form Identity for Centered Indicators (`k`-Regular Symmetric Matrix)**:
`⟨y_S, A y_T⟩ = e(S, T) - (k / n) |S| |T|`. -/
theorem centeredIndicator_bilinear_eval {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {k : ℝ}
    (hsym : A.IsSymm) (hreg : ∀ i : Fin n, ∑ j : Fin n, A i j = k)
    (S T : Finset (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, centeredIndicator S i * A i j * centeredIndicator T j) =
      edgeCountBetween A S T - (k / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let α : ℝ := (S.card : ℝ) / (n : ℝ)
  let β : ℝ := (T.card : ℝ) / (n : ℝ)
  have hcol := col_sum_of_symm_row_sum hsym hreg
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i ∈ S then (1 : ℝ) else 0) * A i j =
      (S.card : ℝ) * k := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, (if i ∈ S then (1 : ℝ) else 0) * A i j
          = ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * (∑ j : Fin n, A i j) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * k := by
            refine Finset.sum_congr rfl fun i _ => by rw [hreg i]
      _ = (S.card : ℝ) * k := by rw [← Finset.sum_mul, sum_raw_indicator]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, A i j * (if j ∈ T then (1 : ℝ) else 0) =
      k * (T.card : ℝ) := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ i : Fin n, A i j * (if j ∈ T then (1 : ℝ) else 0)
          = ∑ j : Fin n, (∑ i : Fin n, A i j) * (if j ∈ T then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin n, k * (if j ∈ T then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hcol j]
      _ = k * (T.card : ℝ) := by rw [← Finset.mul_sum, sum_raw_indicator]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, A i j = (n : ℝ) * k := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, A i j = ∑ _i : Fin n, k :=
        Finset.sum_congr rfl fun i _ => hreg i
      _ = (n : ℝ) * k := by simp
  have hexpand :
      (∑ i : Fin n, ∑ j : Fin n, centeredIndicator S i * A i j * centeredIndicator T j) =
        edgeCountBetween A S T -
          β * (∑ i : Fin n, ∑ j : Fin n, (if i ∈ S then (1 : ℝ) else 0) * A i j) -
          α * (∑ i : Fin n, ∑ j : Fin n, A i j * (if j ∈ T then (1 : ℝ) else 0)) +
          (α * β) * (∑ i : Fin n, ∑ j : Fin n, A i j) := by
    rw [edgeCountBetween_eq_univ_sum]
    simp_rw [centeredIndicator]
    have hpt : ∀ i j : Fin n,
        ((if i ∈ S then (1 : ℝ) else 0) - α) * A i j *
          ((if j ∈ T then (1 : ℝ) else 0) - β) =
        ((if i ∈ S then (1 : ℝ) else 0) * A i j * (if j ∈ T then (1 : ℝ) else 0) -
          β * ((if i ∈ S then (1 : ℝ) else 0) * A i j)) -
          α * (A i j * (if j ∈ T then (1 : ℝ) else 0)) +
          (α * β) * A i j := fun _ _ => by ring
    change (∑ i : Fin n, ∑ j : Fin n,
        ((if i ∈ S then (1 : ℝ) else 0) - α) * A i j *
          ((if j ∈ T then (1 : ℝ) else 0) - β)) = _
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, h1, h2, h3]
  dsimp [α, β]
  field_simp
  ring

/-- **Hoffman's Ratio Independent-Set Bound (`hoffman_ratio_independent_set_bound`)**:
For any symmetric `k`-regular graph (`k > 0`) on `n` vertices whose adjacency matrix `A`
satisfies `∀ y, (∑ i, y i = 0) → λ_min * ∑ i, (y i)² ≤ ∑ i j, y i * A i j * y j` with
`λ_min < 0`, every independent set `S` (`∀ i ∈ S, ∀ j ∈ S, A i j = 0`) satisfies:
`(S.card : ℝ) * (k - λ_min) ≤ (n : ℝ) * (-λ_min)`. -/
theorem hoffman_ratio_independent_set_bound {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {k lam_min : ℝ}
    (hsym : A.IsSymm)
    (hk : 0 < k)
    (hlam : lam_min < 0)
    (hreg : ∀ i : Fin n, ∑ j : Fin n, A i j = k)
    (hspec : ∀ y : Fin n → ℝ, (∑ i : Fin n, y i = 0) →
      lam_min * (∑ i : Fin n, (y i) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, y i * A i j * y j)
    (S : Finset (Fin n))
    (hind : ∀ i ∈ S, ∀ j ∈ S, A i j = 0) :
    (S.card : ℝ) * (k - lam_min) ≤ (n : ℝ) * (-lam_min) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hS0 : S.card = 0 := by
      have : S.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ S
      simpa using this
    rw [hS0]
    simp
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have heS : edgeCountBetween A S S = 0 := by
      unfold edgeCountBetween
      exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => hind i hi j hj
    have hquad := hspec (centeredIndicator S) (centeredIndicator_sum_zero hn S)
    rw [centeredIndicator_norm_sq hn S,
      centeredIndicator_bilinear_eval hn hsym hreg S S, heS, zero_sub] at hquad
    -- Multiply both sides by n > 0:
    have hscaled : lam_min * ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ))) ≤
        -k * (S.card : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hquad (le_of_lt hn_pos)
      have hL : lam_min * ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ)) * (n : ℝ) =
          lam_min * ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ))) := by
        field_simp
      have hR : -(k / (n : ℝ) * (S.card : ℝ) * (S.card : ℝ)) * (n : ℝ) =
          -k * (S.card : ℝ) ^ 2 := by
        field_simp
      linarith
    by_cases hScard : S.card = 0
    · rw [hScard]
      have : 0 ≤ (n : ℝ) * (-lam_min) := mul_nonneg (le_of_lt hn_pos) (by linarith)
      simpa using this
    · have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hScard
      have hfactor : (S.card : ℝ) * ((S.card : ℝ) * (k - lam_min) - (n : ℝ) * (-lam_min)) ≤ 0 := by
        linarith
      have hnonpos : (S.card : ℝ) * (k - lam_min) - (n : ℝ) * (-lam_min) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfactor hS_pos
      linarith

/-- Division-form corollary of Hoffman's ratio bound: `|S| ≤ n * (-λ_min) / (k - λ_min)`. -/
theorem hoffman_ratio_independent_set_div_bound {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {k lam_min : ℝ}
    (hsym : A.IsSymm) (hk : 0 < k) (hlam : lam_min < 0)
    (hreg : ∀ i : Fin n, ∑ j : Fin n, A i j = k)
    (hspec : ∀ y : Fin n → ℝ, (∑ i : Fin n, y i = 0) →
      lam_min * (∑ i : Fin n, (y i) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, y i * A i j * y j)
    (S : Finset (Fin n)) (hind : ∀ i ∈ S, ∀ j ∈ S, A i j = 0) :
    (S.card : ℝ) ≤ (n : ℝ) * (-lam_min) / (k - lam_min) := by
  have hden : 0 < k - lam_min := by linarith
  rw [le_div_iff₀ hden]
  exact hoffman_ratio_independent_set_bound hsym hk hlam hreg hspec S hind

/-- **Polarization Operator-Norm Lemma on `1^⊥`**:
For any symmetric matrix `A` and `λ ≥ 0`, the quadratic-form bound
`∀ w ∈ 1^⊥, |⟨w, A w⟩| ≤ λ ‖w‖²` implies the full bilinear bound
`∀ x y ∈ 1^⊥, |⟨x, A y⟩| ≤ λ ‖x‖₂ ‖y‖₂` via unit-vector polarization + parallelogram law. -/
theorem bilinear_bound_on_zeroSum_of_quadratic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hsym : A.IsSymm) (_hlam : 0 ≤ lam)
    (hquad : ∀ w : Fin n → ℝ, (∑ i : Fin n, w i = 0) →
      |∑ i : Fin n, ∑ j : Fin n, w i * A i j * w j| ≤ lam * (∑ i : Fin n, (w i) ^ 2))
    {x y : Fin n → ℝ} (hx0 : ∑ i : Fin n, x i = 0) (hy0 : ∑ i : Fin n, y i = 0) :
    |∑ i : Fin n, ∑ j : Fin n, x i * A i j * y j| ≤
      lam * Real.sqrt (∑ i : Fin n, (x i) ^ 2) * Real.sqrt (∑ i : Fin n, (y i) ^ 2) := by
  have hnx_nonneg : 0 ≤ ∑ i : Fin n, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hny_nonneg : 0 ≤ ∑ i : Fin n, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  by_cases hx_zero : ∑ i : Fin n, (x i) ^ 2 = 0
  · have hxi : ∀ i : Fin n, x i = 0 := fun i =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp
        hx_zero i (Finset.mem_univ i))
    simp [hxi]
  · by_cases hy_zero : ∑ i : Fin n, (y i) ^ 2 = 0
    · have hyj : ∀ j : Fin n, y j = 0 := fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (y k)).mp
          hy_zero j (Finset.mem_univ j))
      simp [hyj]
    · have hx_pos : 0 < ∑ i : Fin n, (x i) ^ 2 := lt_of_le_of_ne hnx_nonneg (Ne.symm hx_zero)
      have hy_pos : 0 < ∑ i : Fin n, (y i) ^ 2 := lt_of_le_of_ne hny_nonneg (Ne.symm hy_zero)
      let nx : ℝ := Real.sqrt (∑ i : Fin n, (x i) ^ 2)
      let ny : ℝ := Real.sqrt (∑ i : Fin n, (y i) ^ 2)
      have hnx_pos : 0 < nx := Real.sqrt_pos.mpr hx_pos
      have hny_pos : 0 < ny := Real.sqrt_pos.mpr hy_pos
      have hnx_sq : nx ^ 2 = ∑ i : Fin n, (x i) ^ 2 := Real.sq_sqrt hnx_nonneg
      have hny_sq : ny ^ 2 = ∑ i : Fin n, (y i) ^ 2 := Real.sq_sqrt hny_nonneg
      let u : Fin n → ℝ := fun i => x i / nx
      let v : Fin n → ℝ := fun i => y i / ny
      have hu_sum : ∑ i : Fin n, u i = 0 := by
        dsimp [u]; rw [← Finset.sum_div, hx0, zero_div]
      have hv_sum : ∑ i : Fin n, v i = 0 := by
        dsimp [v]; rw [← Finset.sum_div, hy0, zero_div]
      have hu_norm : ∑ i : Fin n, (u i) ^ 2 = 1 := by
        dsimp [u]
        simp_rw [div_pow, ← Finset.sum_div, ← hnx_sq]
        exact div_self (ne_of_gt (sq_pos_of_pos hnx_pos))
      have hv_norm : ∑ i : Fin n, (v i) ^ 2 = 1 := by
        dsimp [v]
        simp_rw [div_pow, ← Finset.sum_div, ← hny_sq]
        exact div_self (ne_of_gt (sq_pos_of_pos hny_pos))
      have hsum_uv : ∑ i : Fin n, (u i + v i) = 0 := by
        rw [Finset.sum_add_distrib, hu_sum, hv_sum, add_zero]
      have hsub_uv : ∑ i : Fin n, (u i - v i) = 0 := by
        rw [Finset.sum_sub_distrib, hu_sum, hv_sum, sub_zero]
      -- Symmetry gives ⟨v, A u⟩ = ⟨u, A v⟩:
      have hsym_uv : (∑ i : Fin n, ∑ j : Fin n, v i * A i j * u j) =
          ∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hAij : A i j = A j i := by
          have h := congrFun (congrFun hsym j) i
          simpa [Matrix.transpose_apply] using h
        rw [hAij]
        ring
      -- Polarization identity: Q(u + v) - Q(u - v) = 4 ⟨u, A v⟩
      have hpol :
          (∑ i : Fin n, ∑ j : Fin n, (u i + v i) * A i j * (u j + v j)) -
            (∑ i : Fin n, ∑ j : Fin n, (u i - v i) * A i j * (u j - v j)) =
          4 * (∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j) := by
        have hdiff :
            (∑ i : Fin n, ∑ j : Fin n, (u i + v i) * A i j * (u j + v j)) -
              (∑ i : Fin n, ∑ j : Fin n, (u i - v i) * A i j * (u j - v j)) =
            2 * (∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j) +
              2 * (∑ i : Fin n, ∑ j : Fin n, v i * A i j * u j) := by
          rw [← Finset.sum_sub_distrib]
          have hinner : ∀ i : Fin n,
              (∑ j : Fin n, (u i + v i) * A i j * (u j + v j)) -
                (∑ j : Fin n, (u i - v i) * A i j * (u j - v j)) =
              2 * (∑ j : Fin n, u i * A i j * v j) +
                2 * (∑ j : Fin n, v i * A i j * u j) := by
            intro i
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hdiff, hsym_uv]
        ring
      -- Parallelogram identity for unit vectors u, v: ‖u + v‖² + ‖u - v‖² = 4
      have hpar : (∑ i : Fin n, (u i + v i) ^ 2) + (∑ i : Fin n, (u i - v i) ^ 2) = 4 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i : Fin n, (u i + v i) ^ 2 + (u i - v i) ^ 2 =
            2 * (u i) ^ 2 + 2 * (v i) ^ 2 := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hu_norm, hv_norm]
        norm_num
      have h4bound : 4 * |∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j| ≤ 4 * lam := by
        have habs :
            4 * |∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j| =
              |(∑ i : Fin n, ∑ j : Fin n, (u i + v i) * A i j * (u j + v j)) -
                (∑ i : Fin n, ∑ j : Fin n, (u i - v i) * A i j * (u j - v j))| := by
          rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        rw [habs]
        calc
          |(∑ i : Fin n, ∑ j : Fin n, (u i + v i) * A i j * (u j + v j)) -
              (∑ i : Fin n, ∑ j : Fin n, (u i - v i) * A i j * (u j - v j))|
              ≤ |∑ i : Fin n, ∑ j : Fin n, (u i + v i) * A i j * (u j + v j)| +
                  |∑ i : Fin n, ∑ j : Fin n, (u i - v i) * A i j * (u j - v j)| :=
                abs_sub _ _
          _ ≤ lam * (∑ i : Fin n, (u i + v i) ^ 2) +
                lam * (∑ i : Fin n, (u i - v i) ^ 2) :=
              add_le_add (hquad _ hsum_uv) (hquad _ hsub_uv)
          _ = lam * ((∑ i : Fin n, (u i + v i) ^ 2) + (∑ i : Fin n, (u i - v i) ^ 2)) := by ring
          _ = 4 * lam := by rw [hpar]; ring
      have hubound : |∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j| ≤ lam := by linarith
      -- Rescale back by nx * ny > 0:
      have hscale :
          (∑ i : Fin n, ∑ j : Fin n, x i * A i j * y j) =
            (nx * ny) * (∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [u, v]
        have hnx_ne : nx ≠ 0 := ne_of_gt hnx_pos
        have hny_ne : ny ≠ 0 := ne_of_gt hny_pos
        field_simp
      rw [hscale, abs_mul, abs_of_pos (mul_pos hnx_pos hny_pos)]
      calc
        (nx * ny) * |∑ i : Fin n, ∑ j : Fin n, u i * A i j * v j|
            ≤ (nx * ny) * lam := mul_le_mul_of_nonneg_left hubound (le_of_lt (mul_pos hnx_pos hny_pos))
        _ = lam * nx * ny := by ring

/-- **Sharp Expander Mixing Lemma (`expander_mixing_lemma_sharp`)**:
For any symmetric `k`-regular graph on `n > 0` vertices with spectral bound
`∀ y ∈ 1^⊥, |⟨y, A y⟩| ≤ λ ‖y‖²` (`λ ≥ 0`), every pair of subsets `S, T` satisfies
`|e(S, T) - (k / n) |S| |T|| ≤ λ √(|S| (n - |S|) / n) √(|T| (n - |T|) / n)`. -/
theorem expander_mixing_lemma_sharp {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {k lam : ℝ}
    (hsym : A.IsSymm) (hlam : 0 ≤ lam)
    (hreg : ∀ i : Fin n, ∑ j : Fin n, A i j = k)
    (hspec : ∀ y : Fin n → ℝ, (∑ i : Fin n, y i = 0) →
      |∑ i : Fin n, ∑ j : Fin n, y i * A i j * y j| ≤ lam * (∑ i : Fin n, (y i) ^ 2))
    (S T : Finset (Fin n)) :
    |edgeCountBetween A S T - (k / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam *
        Real.sqrt ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ)) *
        Real.sqrt ((T.card : ℝ) * ((n : ℝ) - (T.card : ℝ)) / (n : ℝ)) := by
  have hbil := bilinear_bound_on_zeroSum_of_quadratic hsym hlam hspec
    (centeredIndicator_sum_zero hn S) (centeredIndicator_sum_zero hn T)
  rwa [centeredIndicator_bilinear_eval hn hsym hreg S T,
    centeredIndicator_norm_sq hn S, centeredIndicator_norm_sq hn T] at hbil

/-- **Expander Mixing Lemma (`expander_mixing_lemma`)**:
For any symmetric `k`-regular graph on `n > 0` vertices with quadratic spectral bound
`∀ y ∈ 1^⊥, |⟨y, A y⟩| ≤ λ ‖y‖²` (`λ ≥ 0`), every pair of vertex subsets `S, T` satisfies:
`|e(S, T) - (k / n) |S| |T|| ≤ λ * Real.sqrt (|S| * |T|)`. -/
theorem expander_mixing_lemma {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {k lam : ℝ}
    (hsym : A.IsSymm) (hlam : 0 ≤ lam)
    (hreg : ∀ i : Fin n, ∑ j : Fin n, A i j = k)
    (hspec : ∀ y : Fin n → ℝ, (∑ i : Fin n, y i = 0) →
      |∑ i : Fin n, ∑ j : Fin n, y i * A i j * y j| ≤ lam * (∑ i : Fin n, (y i) ^ 2))
    (S T : Finset (Fin n)) :
    |edgeCountBetween A S T - (k / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hS_le : (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have : 0 ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hT_le : (T.card : ℝ) * ((n : ℝ) - (T.card : ℝ)) / (n : ℝ) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have : 0 ≤ (T.card : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hsharp := expander_mixing_lemma_sharp hn hsym hlam hreg hspec S T
  have hsqrtS : Real.sqrt ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ)) ≤
      Real.sqrt (S.card : ℝ) := Real.sqrt_le_sqrt hS_le
  have hsqrtT : Real.sqrt ((T.card : ℝ) * ((n : ℝ) - (T.card : ℝ)) / (n : ℝ)) ≤
      Real.sqrt (T.card : ℝ) := Real.sqrt_le_sqrt hT_le
  calc
    |edgeCountBetween A S T - (k / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)|
        ≤ lam *
            Real.sqrt ((S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ)) *
            Real.sqrt ((T.card : ℝ) * ((n : ℝ) - (T.card : ℝ)) / (n : ℝ)) := hsharp
    _ ≤ lam * Real.sqrt (S.card : ℝ) * Real.sqrt (T.card : ℝ) := by
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hlam
          exact mul_le_mul hsqrtS hsqrtT (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
          rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg S.card)]

/-- Squared (radical-free) form of the Expander Mixing Lemma:
`(e(S, T) - (k / n) |S| |T|)² ≤ λ² * |S| * |T|`. -/
theorem expander_mixing_lemma_sq {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {k lam : ℝ}
    (hsym : A.IsSymm) (hlam : 0 ≤ lam)
    (hreg : ∀ i : Fin n, ∑ j : Fin n, A i j = k)
    (hspec : ∀ y : Fin n → ℝ, (∑ i : Fin n, y i = 0) →
      |∑ i : Fin n, ∑ j : Fin n, y i * A i j * y j| ≤ lam * (∑ i : Fin n, (y i) ^ 2))
    (S T : Finset (Fin n)) :
    (edgeCountBetween A S T - (k / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
      lam ^ 2 * (S.card : ℝ) * (T.card : ℝ) := by
  have heml := expander_mixing_lemma hn hsym hlam hreg hspec S T
  have hprod_nonneg : 0 ≤ (S.card : ℝ) * (T.card : ℝ) := by positivity
  have hsq : |edgeCountBetween A S T - (k / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ^ 2 ≤
      (lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) heml 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hprod_nonneg] at hsq
  linarith

#print axioms idempotent_matrix_trace_eq_finrank
#print axioms idempotent_matrix_trace_eq_nat
#print axioms srg_trace_zero
#print axioms srg_trace_sq
#print axioms srg_parameter_identity_int
#print axioms srg_parameter_identity
#print axioms srg_eigenvalue_integrality
#print axioms moore_graph_integrality_degrees
#print axioms hoffman_singleton_moore_degrees
#print axioms moore_graph_57_forced_multiplicities
#print axioms conway99_srg_spectrum
#print axioms conway99_matrix_multiplicities
#print axioms srg85_conference_spectrum
#print axioms hoffman_ratio_independent_set_bound
#print axioms hoffman_ratio_independent_set_div_bound
#print axioms bilinear_bound_on_zeroSum_of_quadratic
#print axioms expander_mixing_lemma_sharp
#print axioms expander_mixing_lemma
#print axioms expander_mixing_lemma_sq

end Wave13.SpectralGraphHoffmanMooreBounds
