import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Symmetric Matrix Spread & the Fallat-Xing Rank-Two Conjecture

## Research Problem
**Fallat-Xing Conjecture (2012)** (`FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean`,
live `main` commit `6c1210edb4`):
For every integer `n ≥ 2` and every real interval `[a, b]` with `a < b`, does there exist a
rank-two real symmetric `n × n` matrix `B` with entries in `{a, b}` that maximizes the eigenvalue
spread `spread hA = Metric.diam (Set.range hA.eigenvalues)` over all real symmetric matrices
`A ∈ [a, b]^{n × n}`?

## Epistemic Status (`MATH-INV-01`: Tier 2)
The full Fallat-Xing conjecture remains strictly open in general dimension and for general
asymmetric intervals `[a, b]`. This module provides a machine-checked structural, spectral,
convex-analytic, and infinite-family formalization establishing:
1. Verbatim upstream alignment (`spread`, `HasRankTwoMaximizer`, `FallatXingConjecture`).
2. Core eigenvalue-spread API, eigenvector membership, Rayleigh quotient bounds, sign/scale/shift
   and permutation-conjugation invariances, and convexity of `spread` on Hermitian matrices.
3. Exact interval scaling and negation equivalences, plus the general Bohemian endpoint-extremality
   theorem reducing `HasRankTwoMaximizer n a b` to `{a, b}`-valued symmetric matrices.
4. Trace-centered Mirsky-Schur-Frobenius spread upper bound and universal box ceiling
   `spread hA ≤ √2 * n * max |a| |b|`.
5. General two-block rank-two symmetric matrix construction (`twoBlockMat`), exact rank `2`
   certification, and explicit spectral spread lower bound for arbitrary `(p, q, x, y, z)`.
6. Complete unconditional resolution of Fallat-Xing for:
   - Order `n = 2` on every interval `[a, b]` (`a < b`),
   - All even orders `n = 2 * m` (`m ≥ 1`) on every symmetric interval `[-c, c]` (`c > 0`),
     attaining the exact Mirsky ceiling `2 * √2 * m * c`,
   - Order `n = 3` on every symmetric interval `[-c, c]` (`c > 0`), attaining the exact sharp
     maximum `√17 * c` via endpoint extremality and exact characteristic-polynomial classification,
   - Explicit sharp rank-two lower bound `√(2 * n ^ 2 - 1) * c` for all odd orders `n = 2 * m + 1`
     on every symmetric interval `[-c, c]`.

## Scholarly Attribution
- S. M. Fallat and Y. Xing, *On the spread of certain normal matrices*, Linear Multilinear Algebra
  **60** (2012), 1391-1407, Conjecture 2.7.
- N. J. Calkin, R. M. Corless, L. Gonzalez-Vega, J. R. Sendra, and J. Sendra, *On the maximal
  spread of symmetric Bohemian matrices*, arXiv:2510.15919 (2025).
- L. Mirsky, *The spread of a matrix*, Mathematika **3** (1956), 127-130.
-/

namespace Arxiv.«2510.15919».Track15

open Matrix Finset

/-- The largest distance between two eigenvalues of a real symmetric matrix. -/
noncomputable def spread {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  Metric.diam (Set.range hA.eigenvalues)

/-- Some rank-two symmetric matrix with endpoint entries attains the largest spread
among all real symmetric matrices of the same order with entries in the interval. -/
def HasRankTwoMaximizer (n : ℕ) (a b : ℝ) : Prop :=
  ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
    (∀ i j, B i j = a ∨ B i j = b) ∧ B.rank = 2 ∧
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      (∀ i j, A i j ∈ Set.Icc a b) → spread hA ≤ spread hB

/-- Full Fallat-Xing conjecture for all orders `n ≥ 2` and nondegenerate intervals `[a, b]`. -/
def FallatXingConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a b : ℝ), a < b → HasRankTwoMaximizer n a b

/-! ### 1. Verbatim Alignment & Core Spectral Spread API -/

/-- Verbatim alignment with upstream `Arxiv.«2510.15919».fallat_xing`. -/
theorem fallatXing_statement_align :
    FallatXingConjecture ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (a b : ℝ), a < b → HasRankTwoMaximizer n a b :=
  Iff.rfl

/-- The eigenvalue spread is always nonnegative. -/
theorem spread_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    0 ≤ spread hA :=
  Metric.diam_nonneg

private lemma isBounded_range_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Bornology.IsBounded (Set.range hA.eigenvalues) :=
  (Set.finite_range hA.eigenvalues).isBounded

/-- The absolute difference of any two eigenvalues is at most the spread. -/
theorem abs_eigenvalues_sub_le_spread {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i j : Fin n) :
    |hA.eigenvalues i - hA.eigenvalues j| ≤ spread hA := by
  have h := Metric.dist_le_diam_of_mem (isBounded_range_eigenvalues hA)
    (Set.mem_range_self i) (Set.mem_range_self j)
  simpa [spread, Real.dist_eq] using h

/-- For nonnegative `C`, `spread hA ≤ C` iff all pairwise eigenvalue gaps are at most `C`. -/
theorem spread_le_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) :
    spread hA ≤ C ↔ ∀ i j : Fin n, |hA.eigenvalues i - hA.eigenvalues j| ≤ C := by
  constructor
  · intro h i j
    exact (abs_eigenvalues_sub_le_spread hA i j).trans h
  · intro h
    refine Metric.diam_le_of_forall_dist_le hC ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa [Real.dist_eq] using h i j

/-- For nonempty order `n > 0`, the spread equals the difference between the maximum and minimum
eigenvalues, attained at concrete indices `i, j : Fin n`. -/
theorem exists_eigenvalues_spread {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ i j : Fin n,
      (∀ k, hA.eigenvalues k ≤ hA.eigenvalues i) ∧
      (∀ k, hA.eigenvalues j ≤ hA.eigenvalues k) ∧
      spread hA = hA.eigenvalues i - hA.eigenvalues j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  have hge : hA.eigenvalues j ≤ hA.eigenvalues i := hj i (Finset.mem_univ i)
  refine ⟨i, j, fun k => hi k (Finset.mem_univ k), fun k => hj k (Finset.mem_univ k), ?_⟩
  apply le_antisymm
  · rw [spread_le_iff hA (sub_nonneg.mpr hge)]
    intro a b
    have ha1 := hi a (Finset.mem_univ a)
    have ha2 := hj a (Finset.mem_univ a)
    have hb1 := hi b (Finset.mem_univ b)
    have hb2 := hj b (Finset.mem_univ b)
    rw [abs_le]
    constructor <;> linarith
  · have h1 := abs_eigenvalues_sub_le_spread hA i j
    rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at h1

private lemma dotProduct_mulVec_comm_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (u v : Fin n → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct (A *ᵥ u) v := by
  have hsym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA
  calc dotProduct u (A *ᵥ v)
      = dotProduct (u ᵥ* A) v := Matrix.dotProduct_mulVec u A v
    _ = dotProduct (Aᵀ *ᵥ u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (A *ᵥ u) v := by rw [hsym]

private lemma euclidean_inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ _ _ u v = dotProduct (⇑u) (⇑v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Every real scalar with a nonzero eigenvector of a real symmetric matrix appears among its
spectral eigenvalues `hA.eigenvalues`. -/
theorem mem_range_eigenvalues_of_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : Fin n → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ ∈ Set.range hA.eigenvalues := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : x ≠ 0 := by
    intro h
    apply hv
    funext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z k) h
    simpa [x] using hk
  have hex : ∃ i : Fin n, @inner ℝ _ _ (b i) x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    rw [← b.sum_repr x]
    apply Finset.sum_eq_zero
    intro i _
    have hcoeff : b.repr x i = 0 := by
      rw [b.repr_apply_apply]
      exact hall i
    simp [hcoeff]
  obtain ⟨i, hi⟩ := hex
  have hinner : @inner ℝ _ _ (b i) x = dotProduct (⇑(b i)) v := by
    simpa [x] using euclidean_inner_eq_dotProduct (b i) x
  have hdot_ne : dotProduct (⇑(b i)) v ≠ 0 := hinner ▸ hi
  have h1 : dotProduct (⇑(b i)) (A *ᵥ v) = μ * dotProduct (⇑(b i)) v := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct (⇑(b i)) (A *ᵥ v) = hA.eigenvalues i * dotProduct (⇑(b i)) v := by
    rw [dotProduct_mulVec_comm_of_isHermitian hA, hA.mulVec_eigenvectorBasis i,
      smul_dotProduct, smul_eq_mul]
  have heq : μ = hA.eigenvalues i := mul_right_cancel₀ hdot_ne (h1.symm.trans h2)
  exact ⟨i, heq.symm⟩

/-! ### 2. Rayleigh Quotient Bounds, Symmetries & Convexity of `spread` -/

private lemma rayleigh_eq_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : Fin n → ℝ) :
    dotProduct v (A *ᵥ v) =
      ∑ i : Fin n, hA.eigenvalues i * (dotProduct (⇑(hA.eigenvectorBasis i)) v) ^ 2 ∧
    dotProduct v v =
      ∑ i : Fin n, (dotProduct (⇑(hA.eigenvectorBasis i)) v) ^ 2 := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hrepr : ∀ i, b.repr x i = dotProduct (⇑(b i)) v := fun i => by
    rw [b.repr_apply_apply]
    simpa [x] using euclidean_inner_eq_dotProduct (b i) x
  have hv_sum : v = ∑ i : Fin n, (b.repr x i) • (⇑(b i)) := by
    have h := (b.sum_repr x).symm
    funext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z k) h
    simpa [x] using hk
  have horth : ∀ i j : Fin n,
      dotProduct (⇑(b i)) (⇑(b j)) = if i = j then 1 else 0 := by
    intro i j
    rw [← euclidean_inner_eq_dotProduct]
    simpa [orthonormal_iff_ite] using (orthonormal_iff_ite.mp b.orthonormal) i j
  have hAv : A *ᵥ v = ∑ i : Fin n, (b.repr x i * hA.eigenvalues i) • (⇑(b i)) := by
    conv_lhs => rw [hv_sum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
  constructor
  · conv_lhs => rw [hAv, hv_sum]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, hrepr i]; ring
    · intro j _ hji
      split_ifs with h
      · exact (hji h).elim
      · ring
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · conv_lhs => rw [hv_sum]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, hrepr i]; ring
    · intro j _ hji
      split_ifs with h
      · exact (hji h).elim
      · ring
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Rayleigh quotient sandwich for any unit vector `v` (`dotProduct v v = 1`). -/
theorem rayleigh_mem_Icc_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : Fin n → ℝ} (hv : dotProduct v v = 1) :
    ∀ {i j : Fin n},
      (∀ k, hA.eigenvalues k ≤ hA.eigenvalues i) →
      (∀ k, hA.eigenvalues j ≤ hA.eigenvalues k) →
      hA.eigenvalues j ≤ dotProduct v (A *ᵥ v) ∧ dotProduct v (A *ᵥ v) ≤ hA.eigenvalues i := by
  intro i j hi hj
  obtain ⟨hray, hnorm⟩ := rayleigh_eq_sum_eigenvalues hA v
  have hsum1 : ∑ k : Fin n, (dotProduct (⇑(hA.eigenvectorBasis k)) v) ^ 2 = 1 :=
    hnorm.symm.trans hv
  rw [hray]
  constructor
  · calc hA.eigenvalues j
        = ∑ k : Fin n, hA.eigenvalues j * (dotProduct (⇑(hA.eigenvectorBasis k)) v) ^ 2 := by
          rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ k : Fin n, hA.eigenvalues k * (dotProduct (⇑(hA.eigenvectorBasis k)) v) ^ 2 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hj k) (sq_nonneg _)
  · calc ∑ k : Fin n, hA.eigenvalues k * (dotProduct (⇑(hA.eigenvectorBasis k)) v) ^ 2
        ≤ ∑ k : Fin n, hA.eigenvalues i * (dotProduct (⇑(hA.eigenvectorBasis k)) v) ^ 2 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hi k) (sq_nonneg _)
      _ = hA.eigenvalues i := by rw [← Finset.mul_sum, hsum1, mul_one]

/-- The difference of Rayleigh quotients at any two unit vectors is bounded above by `spread hA`. -/
theorem rayleigh_sub_le_spread {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {u w : Fin n → ℝ} (hu : dotProduct u u = 1) (hw : dotProduct w w = 1) :
    dotProduct u (A *ᵥ u) - dotProduct w (A *ᵥ w) ≤ spread hA := by
  obtain ⟨i, j, hi, hj, hsp⟩ := exists_eigenvalues_spread hn hA
  have hu_le := (rayleigh_mem_Icc_eigenvalues hA hu hi hj).2
  have hw_ge := (rayleigh_mem_Icc_eigenvalues hA hw hi hj).1
  linarith

/-- Negating a symmetric matrix preserves its spread. -/
theorem spread_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    spread (Matrix.isHermitian_neg_iff.mpr hA) = spread hA := by
  have hneg : (-A).IsHermitian := Matrix.isHermitian_neg_iff.mpr hA
  have hset : Set.range hneg.eigenvalues = (fun x => -x) '' Set.range hA.eigenvalues := by
    ext μ
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨-hneg.eigenvalues i, ?_, neg_neg _⟩
      have hv : (⇑(hneg.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have h1 := hneg.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hneg.eigenvectorBasis i) (hneg.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct, h0, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : A *ᵥ (⇑(hneg.eigenvectorBasis i)) =
          (-hneg.eigenvalues i) • (⇑(hneg.eigenvectorBasis i)) := by
        have h := hneg.mulVec_eigenvectorBasis i
        rw [Matrix.neg_mulVec] at h
        have h' := congrArg Neg.neg h
        simpa [neg_smul] using h'
      exact mem_range_eigenvalues_of_mulVec hA hv heig
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      have hv : (⇑(hA.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have h1 := hA.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct, h0, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : (-A) *ᵥ (⇑(hA.eigenvectorBasis i)) =
          (-hA.eigenvalues i) • (⇑(hA.eigenvectorBasis i)) := by
        rw [Matrix.neg_mulVec, hA.mulVec_eigenvectorBasis i, neg_smul]
      exact mem_range_eigenvalues_of_mulVec hneg hv heig
  rw [spread, spread, hset]
  have hiso : Isometry (fun x : ℝ => -x) :=
    Isometry.of_dist_eq fun x y => by simp [Real.dist_eq]
  exact hiso.diam_image _

/-- Real scalar multiplication scales spread by `|c|`. -/
theorem spread_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    spread (hA.smul (IsSelfAdjoint.all c)) = |c| * spread hA := by
  have hcA : (c • A).IsHermitian := hA.smul (IsSelfAdjoint.all c)
  change spread hcA = |c| * spread hA
  by_cases hn : n = 0
  · subst hn
    simp [spread]
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hc : c = 0
  · have h0 : ∀ i : Fin n, hcA.eigenvalues i = 0 := by
      intro i
      rw [hcA.eigenvalues_eq i]
      simp [hc]
    have hsp0 : spread hcA = 0 := by
      apply le_antisymm _ (spread_nonneg hcA)
      rw [spread_le_iff hcA le_rfl]
      intro i j
      rw [h0 i, h0 j]
      simp
    rw [hsp0, hc, abs_zero, zero_mul]
  have hset : Set.range hcA.eigenvalues = (fun x => c * x) '' Set.range hA.eigenvalues := by
    ext μ
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨c⁻¹ * hcA.eigenvalues i, ?_, by field_simp⟩
      have hv : (⇑(hcA.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have h1 := hcA.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hcA.eigenvectorBasis i) (hcA.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct, h0, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : A *ᵥ (⇑(hcA.eigenvectorBasis i)) =
          (c⁻¹ * hcA.eigenvalues i) • (⇑(hcA.eigenvectorBasis i)) := by
        have h := hcA.mulVec_eigenvectorBasis i
        rw [Matrix.smul_mulVec] at h
        have h' := congrArg (c⁻¹ • ·) h
        simpa [smul_smul, hc] using h'
      exact mem_range_eigenvalues_of_mulVec hA hv heig
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      have hv : (⇑(hA.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have h1 := hA.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct, h0, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : (c • A) *ᵥ (⇑(hA.eigenvectorBasis i)) =
          (c * hA.eigenvalues i) • (⇑(hA.eigenvectorBasis i)) := by
        rw [Matrix.smul_mulVec, hA.mulVec_eigenvectorBasis i, smul_smul]
      exact mem_range_eigenvalues_of_mulVec hcA hv heig
  apply le_antisymm
  · rw [spread_le_iff hcA (mul_nonneg (abs_nonneg c) (spread_nonneg hA))]
    intro i j
    have hi : hcA.eigenvalues i ∈ (fun x => c * x) '' Set.range hA.eigenvalues :=
      hset ▸ Set.mem_range_self i
    have hj : hcA.eigenvalues j ∈ (fun x => c * x) '' Set.range hA.eigenvalues :=
      hset ▸ Set.mem_range_self j
    rcases hi with ⟨_, ⟨a, rfl⟩, ha⟩
    rcases hj with ⟨_, ⟨b, rfl⟩, hb⟩
    rw [← ha, ← hb, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_eigenvalues_sub_le_spread hA a b) (abs_nonneg c)
  · obtain ⟨i, j, _, _, hsp⟩ := exists_eigenvalues_spread hpos hA
    have hi : c * hA.eigenvalues i ∈ Set.range hcA.eigenvalues :=
      hset.symm ▸ ⟨hA.eigenvalues i, Set.mem_range_self i, rfl⟩
    have hj : c * hA.eigenvalues j ∈ Set.range hcA.eigenvalues :=
      hset.symm ▸ ⟨hA.eigenvalues j, Set.mem_range_self j, rfl⟩
    rcases hi with ⟨p, hp⟩
    rcases hj with ⟨q, hq⟩
    have hdist := abs_eigenvalues_sub_le_spread hcA p q
    rw [hp, hq, ← mul_sub, abs_mul, ← hsp, abs_of_nonneg (spread_nonneg hA)] at hdist
    exact hdist

/-- Shifting by a scalar multiple of the identity preserves spread. -/
theorem spread_add_scalar_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    spread (hA.add ((Matrix.isHermitian_one (n := Fin n) (α := ℝ)).smul (IsSelfAdjoint.all c))) =
      spread hA := by
  have hAc : (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    hA.add ((Matrix.isHermitian_one (n := Fin n) (α := ℝ)).smul (IsSelfAdjoint.all c))
  have hset : Set.range hAc.eigenvalues = (fun x => x + c) '' Set.range hA.eigenvalues := by
    ext μ
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨hAc.eigenvalues i - c, ?_, sub_add_cancel _ _⟩
      have hv : (⇑(hAc.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have h1 := hAc.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hAc.eigenvectorBasis i) (hAc.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct, h0, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : A *ᵥ (⇑(hAc.eigenvectorBasis i)) =
          (hAc.eigenvalues i - c) • (⇑(hAc.eigenvectorBasis i)) := by
        have h := hAc.mulVec_eigenvectorBasis i
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
        funext k
        have hk := congrArg (fun f : Fin n → ℝ => f k) h
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      exact mem_range_eigenvalues_of_mulVec hA hv heig
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      have hv : (⇑(hA.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have h1 := hA.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct, h0, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (⇑(hA.eigenvectorBasis i)) =
          (hA.eigenvalues i + c) • (⇑(hA.eigenvectorBasis i)) := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hA.mulVec_eigenvectorBasis i, add_smul]
      exact mem_range_eigenvalues_of_mulVec hAc hv heig
  rw [spread, spread, hset]
  have hiso : Isometry (fun x : ℝ => x + c) :=
    Isometry.of_dist_eq fun x y => by simp [Real.dist_eq]
  exact hiso.diam_image _

/-- Simultaneous permutation of rows and columns preserves spread. -/
theorem spread_submatrix_perm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (σ : Equiv.Perm (Fin n)) :
    spread ((Matrix.isHermitian_submatrix_equiv σ).mpr hA) = spread hA := by
  have hS : (A.submatrix σ σ).IsHermitian := (Matrix.isHermitian_submatrix_equiv σ).mpr hA
  have hset : Set.range hS.eigenvalues = Set.range hA.eigenvalues := by
    ext μ
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      let v : Fin n → ℝ := fun k => (⇑(hS.eigenvectorBasis i)) (σ.symm k)
      have hv : v ≠ 0 := by
        intro h0
        have h1 := hS.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hS.eigenvectorBasis i) (hS.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct]
          have hzero : (⇑(hS.eigenvectorBasis i) : Fin n → ℝ) = 0 := by
            funext k
            have hk := congrArg (fun f : Fin n → ℝ => f (σ k)) h0
            simpa [v] using hk
          rw [hzero, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : A *ᵥ v = hS.eigenvalues i • v := by
        have h := hS.mulVec_eigenvectorBasis i
        funext k
        have hk := congrArg (fun f : Fin n → ℝ => f (σ.symm k)) h
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.smul_apply,
          smul_eq_mul, Equiv.apply_symm_apply] at hk ⊢
        rw [← hk]
        exact Fintype.sum_equiv σ.symm _ _ fun j => by simp [v]
      exact mem_range_eigenvalues_of_mulVec hA hv heig
    · rintro ⟨i, rfl⟩
      let v : Fin n → ℝ := fun k => (⇑(hA.eigenvectorBasis i)) (σ k)
      have hv : v ≠ 0 := by
        intro h0
        have h1 := hA.eigenvectorBasis.orthonormal.1 i
        have h2 : @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 0 := by
          rw [euclidean_inner_eq_dotProduct]
          have hzero : (⇑(hA.eigenvectorBasis i) : Fin n → ℝ) = 0 := by
            funext k
            have hk := congrArg (fun f : Fin n → ℝ => f (σ.symm k)) h0
            simpa [v] using hk
          rw [hzero, dotProduct_zero]
        rw [real_inner_self_eq_norm_sq, h1] at h2
        norm_num at h2
      have heig : (A.submatrix σ σ) *ᵥ v = hA.eigenvalues i • v := by
        have h := hA.mulVec_eigenvectorBasis i
        funext k
        have hk := congrArg (fun f : Fin n → ℝ => f (σ k)) h
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.smul_apply,
          smul_eq_mul] at hk ⊢
        rw [← hk]
        exact Fintype.sum_equiv σ _ _ fun j => by simp [v]
      exact mem_range_eigenvalues_of_mulVec hS hv heig
  rw [spread, spread, hset]

/-- Eigenvalue spread is convex on the space of real symmetric matrices. -/
theorem spread_convex {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    spread ((hA.smul (IsSelfAdjoint.all (1 - t))).add (hB.smul (IsSelfAdjoint.all t))) ≤
      (1 - t) * spread hA + t * spread hB := by
  have hC : ((1 - t) • A + t • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all (1 - t))).add (hB.smul (IsSelfAdjoint.all t))
  by_cases hn : n = 0
  · subst hn
    simp [spread]
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨i, j, _, _, hsp⟩ := exists_eigenvalues_spread hpos hC
  let u : Fin n → ℝ := ⇑(hC.eigenvectorBasis i)
  let w : Fin n → ℝ := ⇑(hC.eigenvectorBasis j)
  have hu : dotProduct u u = 1 := by
    have h1 := hC.eigenvectorBasis.orthonormal.1 i
    have h2 := euclidean_inner_eq_dotProduct (hC.eigenvectorBasis i) (hC.eigenvectorBasis i)
    rw [real_inner_self_eq_norm_sq, h1, one_pow] at h2
    exact h2.symm
  have hw : dotProduct w w = 1 := by
    have h1 := hC.eigenvectorBasis.orthonormal.1 j
    have h2 := euclidean_inner_eq_dotProduct (hC.eigenvectorBasis j) (hC.eigenvectorBasis j)
    rw [real_inner_self_eq_norm_sq, h1, one_pow] at h2
    exact h2.symm
  have hCu : dotProduct u (((1 - t) • A + t • B) *ᵥ u) = hC.eigenvalues i := by
    rw [hC.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hu, mul_one]
  have hCw : dotProduct w (((1 - t) • A + t • B) *ᵥ w) = hC.eigenvalues j := by
    rw [hC.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hw, mul_one]
  have hlin :
      dotProduct u (((1 - t) • A + t • B) *ᵥ u) -
        dotProduct w (((1 - t) • A + t • B) *ᵥ w) =
      (1 - t) * (dotProduct u (A *ᵥ u) - dotProduct w (A *ᵥ w)) +
        t * (dotProduct u (B *ᵥ u) - dotProduct w (B *ᵥ w)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hsp, ← hCu, ← hCw, hlin]
  have h1 := rayleigh_sub_le_spread hpos hA hu hw
  have h2 := rayleigh_sub_le_spread hpos hB hu hw
  nlinarith

/-! ### 3. Interval Symmetries & Bohemian Endpoint Extremality -/

/-- Positive rescaling preserves `HasRankTwoMaximizer`. -/
theorem hasRankTwoMaximizer_scale_pos {n : ℕ} {a b t : ℝ} (ht : 0 < t) :
    HasRankTwoMaximizer n a b ↔ HasRankTwoMaximizer n (t * a) (t * b) := by
  have ht_ne : t ≠ 0 := ht.ne'
  have ht_mem : t ∈ nonZeroDivisors ℝ := mem_nonZeroDivisors_of_ne_zero ht_ne
  have hti_mem : t⁻¹ ∈ nonZeroDivisors ℝ := mem_nonZeroDivisors_of_ne_zero (inv_ne_zero ht_ne)
  constructor
  · rintro ⟨B, hB, hBep, hBrk, hBmax⟩
    refine ⟨t • B, hB.smul (IsSelfAdjoint.all t), ?_, ?_, ?_⟩
    · intro i j
      rcases hBep i j with h | h <;> simp [h]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors B ht_mem, hBrk]
    · intro A hA hAbox
      have hA' : ∀ i j, (t⁻¹ • A) i j ∈ Set.Icc a b := by
        intro i j
        obtain ⟨h1, h2⟩ := hAbox i j
        simp only [Matrix.smul_apply, smul_eq_mul, Set.mem_Icc]
        constructor
        · exact (le_inv_mul_iff₀ ht).mpr h1
        · exact (inv_mul_le_iff₀ ht).mpr h2
      have hle := hBmax (t⁻¹ • A) (hA.smul (IsSelfAdjoint.all t⁻¹)) hA'
      rw [spread_smul hA t⁻¹, abs_of_pos (inv_pos.mpr ht)] at hle
      rw [spread_smul hB t, abs_of_pos ht]
      have hmul := mul_le_mul_of_nonneg_left hle ht.le
      have hcancel : t * (t⁻¹ * spread hA) = spread hA := by field_simp
      linarith
  · rintro ⟨B, hB, hBep, hBrk, hBmax⟩
    refine ⟨t⁻¹ • B, hB.smul (IsSelfAdjoint.all t⁻¹), ?_, ?_, ?_⟩
    · intro i j
      rcases hBep i j with h | h
      · left; simp [h, inv_mul_cancel_left₀ ht_ne]
      · right; simp [h, inv_mul_cancel_left₀ ht_ne]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors B hti_mem, hBrk]
    · intro A hA hAbox
      have hA' : ∀ i j, (t • A) i j ∈ Set.Icc (t * a) (t * b) := by
        intro i j
        obtain ⟨h1, h2⟩ := hAbox i j
        simp only [Matrix.smul_apply, smul_eq_mul, Set.mem_Icc]
        exact ⟨mul_le_mul_of_nonneg_left h1 ht.le, mul_le_mul_of_nonneg_left h2 ht.le⟩
      have hle := hBmax (t • A) (hA.smul (IsSelfAdjoint.all t)) hA'
      rw [spread_smul hA t, abs_of_pos ht] at hle
      rw [spread_smul hB t⁻¹, abs_of_pos (inv_pos.mpr ht)]
      have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr ht).le
      have hcancel : t⁻¹ * (t * spread hA) = spread hA := by field_simp
      linarith

/-- Negating the interval `[a, b]` to `[-b, -a]` preserves `HasRankTwoMaximizer`. -/
theorem hasRankTwoMaximizer_neg {n : ℕ} {a b : ℝ} :
    HasRankTwoMaximizer n a b ↔ HasRankTwoMaximizer n (-b) (-a) := by
  have hneg_one : (-1 : ℝ) ∈ nonZeroDivisors ℝ := mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have hrank_neg : ∀ (M : Matrix (Fin n) (Fin n) ℝ), (-M).rank = M.rank := fun M => by
    have : -M = (-1 : ℝ) • M := by ext i j; simp
    rw [this, Matrix.rank_smul_of_mem_nonZeroDivisors M hneg_one]
  constructor
  · rintro ⟨B, hB, hBep, hBrk, hBmax⟩
    refine ⟨-B, Matrix.isHermitian_neg_iff.mpr hB, ?_, by rw [hrank_neg, hBrk], ?_⟩
    · intro i j
      rcases hBep i j with h | h
      · right; simp [h]
      · left; simp [h]
    · intro A hA hAbox
      have hA' : ∀ i j, (-A) i j ∈ Set.Icc a b := by
        intro i j
        obtain ⟨h1, h2⟩ := hAbox i j
        simp only [Matrix.neg_apply, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      have hle := hBmax (-A) (Matrix.isHermitian_neg_iff.mpr hA) hA'
      rw [spread_neg hA] at hle
      rw [spread_neg hB]
      exact hle
  · rintro ⟨B, hB, hBep, hBrk, hBmax⟩
    refine ⟨-B, Matrix.isHermitian_neg_iff.mpr hB, ?_, by rw [hrank_neg, hBrk], ?_⟩
    · intro i j
      rcases hBep i j with h | h
      · right; simp [h]
      · left; simp [h]
    · intro A hA hAbox
      have hA' : ∀ i j, (-A) i j ∈ Set.Icc (-b) (-a) := by
        intro i j
        obtain ⟨h1, h2⟩ := hAbox i j
        simp only [Matrix.neg_apply, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      have hle := hBmax (-A) (Matrix.isHermitian_neg_iff.mpr hA) hA'
      rw [spread_neg hA] at hle
      rw [spread_neg hB]
      exact hle

private def setSymEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (v : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then v else A i j

private lemma setSymEntry_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (p q : Fin n) (v : ℝ) :
    (setSymEntry A p q v).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm] at hA ⊢
  ext i j
  simp only [Matrix.transpose_apply, setSymEntry, Matrix.of_apply]
  have hcond : ((j = p ∧ i = q) ∨ (j = q ∧ i = p)) ↔ ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) := by
    tauto
  have hsym : A j i = A i j := by
    have h := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using h
  rw [if_congr hcond rfl hsym]

private lemma sym_convex_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {a b : ℝ} (hab : a < b) (p q : Fin n) (hpq : A p q ∈ Set.Icc a b) :
    let t := (A p q - a) / (b - a)
    0 ≤ t ∧ t ≤ 1 ∧ A = (1 - t) • setSymEntry A p q a + t • setSymEntry A p q b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsym : A q p = A p q := by
    have h := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hA) p) q
    simpa [Matrix.transpose_apply] using h
  refine ⟨div_nonneg (sub_nonneg.mpr hpq.1) hba.le,
    (div_le_one hba).mpr (sub_le_sub_right hpq.2 a), ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, setSymEntry, Matrix.of_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · field_simp [hba.ne']; ring
    · rw [hsym]; field_simp [hba.ne']; ring
  · ring

/-- **Bohemian Endpoint Extremality Theorem:** For every order `n` and interval `[a, b]` with
`a < b`, every real symmetric matrix `A ∈ [a, b]^{n × n}` has spread bounded above by some
symmetric endpoint matrix `B ∈ {a, b}^{n × n}`. -/
theorem exists_endpoint_ge_spread {n : ℕ} {a b : ℝ} (hab : a < b)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAbox : ∀ i j, A i j ∈ Set.Icc a b) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      (∀ i j, B i j = a ∨ B i j = b) ∧ spread hA ≤ spread hB := by
  classical
  let nonEnd (M : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => ¬ (M p.1 p.2 = a ∨ M p.1 p.2 = b)
  suffices hrec : ∀ k : ℕ, ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
      (∀ i j, M i j ∈ Set.Icc a b) → (nonEnd M).card ≤ k →
      ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
        (∀ i j, B i j = a ∨ B i j = b) ∧ spread hM ≤ spread hB from
    hrec (nonEnd A).card A hA hAbox le_rfl
  intro k
  induction k with
  | zero =>
    intro M hM _ hcard
    refine ⟨M, hM, ?_, le_rfl⟩
    intro i j
    by_contra hne
    have hmem : (i, j) ∈ nonEnd M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hpos : 0 < (nonEnd M).card := Finset.card_pos.mpr ⟨(i, j), hmem⟩
    omega
  | succ k ih =>
    intro M hM hMbox hcard
    by_cases hemp : (nonEnd M).Nonempty
    · obtain ⟨⟨p, q⟩, hpq_mem⟩ := hemp
      have hpq_ne : ¬ (M p q = a ∨ M p q = b) := (Finset.mem_filter.mp hpq_mem).2
      obtain ⟨ht0, ht1, hdec⟩ := sym_convex_decomp hM hab p q (hMbox p q)
      let Ma := setSymEntry M p q a
      let Mb := setSymEntry M p q b
      have hMa : Ma.IsHermitian := setSymEntry_isHermitian hM p q a
      have hMb : Mb.IsHermitian := setSymEntry_isHermitian hM p q b
      have hMabox : ∀ i j, Ma i j ∈ Set.Icc a b := fun i j => by
        simp only [Ma, setSymEntry, Matrix.of_apply]
        split_ifs
        · exact ⟨le_rfl, hab.le⟩
        · exact hMbox i j
      have hMbBox : ∀ i j, Mb i j ∈ Set.Icc a b := fun i j => by
        simp only [Mb, setSymEntry, Matrix.of_apply]
        split_ifs
        · exact ⟨hab.le, le_rfl⟩
        · exact hMbox i j
      have hsub_a : nonEnd Ma ⊂ nonEnd M := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(p, q), hpq_mem, ?_⟩
          simp [nonEnd, Ma, setSymEntry]
        · intro x hx
          dsimp only [nonEnd, Ma, setSymEntry] at hx ⊢
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hx' := hx.2
          dsimp only [Matrix.of_apply] at hx'
          split_ifs at hx'
          · exact (hx' (Or.inl rfl)).elim
          · exact hx'
      have hsub_b : nonEnd Mb ⊂ nonEnd M := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(p, q), hpq_mem, ?_⟩
          simp [nonEnd, Mb, setSymEntry]
        · intro x hx
          dsimp only [nonEnd, Mb, setSymEntry] at hx ⊢
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hx' := hx.2
          dsimp only [Matrix.of_apply] at hx'
          split_ifs at hx'
          · exact (hx' (Or.inr rfl)).elim
          · exact hx'
      have hcard_a : (nonEnd Ma).card ≤ k := by
        have := Finset.card_lt_card hsub_a; omega
      have hcard_b : (nonEnd Mb).card ≤ k := by
        have := Finset.card_lt_card hsub_b; omega
      have hconv := spread_convex hMa hMb ht0 ht1
      have hsp_eq :
          spread hM =
            spread ((hMa.smul (IsSelfAdjoint.all (1 - (M p q - a) / (b - a)))).add
              (hMb.smul (IsSelfAdjoint.all ((M p q - a) / (b - a))))) := by
        have hcongr : ∀ {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
            X = Y → spread hX = spread hY := by
          intro X Y hX hY hXY; subst hXY; rfl
        exact hcongr hM _ hdec
      have hM_eq : spread hM ≤ (1 - (M p q - a) / (b - a)) * spread hMa +
          ((M p q - a) / (b - a)) * spread hMb := by
        rw [hsp_eq]; exact hconv
      by_cases hle : spread hMa ≤ spread hMb
      · obtain ⟨B, hB, hBep, hBge⟩ := ih Mb hMb hMbBox hcard_b
        refine ⟨B, hB, hBep, ?_⟩
        nlinarith
      · push Not at hle
        obtain ⟨B, hB, hBep, hBge⟩ := ih Ma hMa hMabox hcard_a
        refine ⟨B, hB, hBep, ?_⟩
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨M, hM, ?_, le_rfl⟩
      intro i j
      by_contra hne
      have hmem : (i, j) ∈ nonEnd M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem

/-- Reduction of `HasRankTwoMaximizer` to symmetric `{a, b}`-valued Bohemian matrices. -/
theorem hasRankTwoMaximizer_iff_bohemian {n : ℕ} {a b : ℝ} (hab : a < b) :
    HasRankTwoMaximizer n a b ↔
      ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
        (∀ i j, B i j = a ∨ B i j = b) ∧ B.rank = 2 ∧
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
          (∀ i j, A i j = a ∨ A i j = b) → spread hA ≤ spread hB := by
  constructor
  · rintro ⟨B, hB, hBep, hBrk, hBmax⟩
    refine ⟨B, hB, hBep, hBrk, fun A hA hAep => hBmax A hA fun i j => ?_⟩
    rcases hAep i j with h | h <;> rw [h]
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
  · rintro ⟨B, hB, hBep, hBrk, hBmax⟩
    refine ⟨B, hB, hBep, hBrk, fun A hA hAbox => ?_⟩
    obtain ⟨E, hE, hEep, hle⟩ := exists_endpoint_ge_spread hab A hA hAbox
    exact hle.trans (hBmax E hE hEep)

/-! ### 4. Mirsky-Schur-Frobenius Trace-Centered Spread Upper Bound -/

/-- Sum of squared eigenvalues equals the squared Frobenius norm for every real symmetric matrix. -/
theorem sum_sq_eigenvalues_eq_frobenius_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∑ i : Fin n, (hA.eigenvalues i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  have hsym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA
  have htr_frob : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : A j i = A i j := by
      have h := congrFun (congrFun hsym i) j
      simpa [Matrix.transpose_apply] using h
    rw [hij, sq]
  have hU_mul :
      A * A =
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) *
          star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    have hspec := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
    conv_lhs => rw [hspec]
    calc (↑hA.eigenvectorUnitary * Matrix.diagonal hA.eigenvalues * star ↑hA.eigenvectorUnitary) *
          (↑hA.eigenvectorUnitary * Matrix.diagonal hA.eigenvalues * star ↑hA.eigenvectorUnitary)
        = ↑hA.eigenvectorUnitary * Matrix.diagonal hA.eigenvalues *
          (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * ↑hA.eigenvectorUnitary) *
          Matrix.diagonal hA.eigenvalues * star ↑hA.eigenvectorUnitary := by
            simp only [Matrix.mul_assoc]
      _ = ↑hA.eigenvectorUnitary *
          (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) *
          star ↑hA.eigenvectorUnitary := by
            rw [Unitary.coe_star_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = ↑hA.eigenvectorUnitary * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) *
          star ↑hA.eigenvectorUnitary := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun i => hA.eigenvalues i * hA.eigenvalues i) =
                (fun i => (hA.eigenvalues i) ^ 2) := funext fun i => (sq (hA.eigenvalues i)).symm
            rw [hdiag]
  have htr_eig : (A * A).trace = ∑ i : Fin n, (hA.eigenvalues i) ^ 2 := by
    rw [hU_mul, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal]
  exact htr_eig.symm.trans htr_frob

/-- **Mirsky's Trace-Centered Spread Inequality (1956):**
`n * (spread hA)^2 ≤ 2 * n * ‖A‖_F^2 - 2 * (tr A)^2`. -/
theorem mirsky_trace_centered_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (n : ℝ) * (spread hA) ^ 2 ≤
      2 * (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) - 2 * (A.trace) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [spread]
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  obtain ⟨p, q, _, _, hsp⟩ := exists_eigenvalues_spread hpos hA
  have htr : A.trace = ∑ k : Fin n, hA.eigenvalues k := by
    simpa using hA.trace_eq_sum_eigenvalues
  have hfrob : ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2 = ∑ k : Fin n, (hA.eigenvalues k) ^ 2 :=
    (sum_sq_eigenvalues_eq_frobenius_sq hA).symm
  rw [hsp, htr, hfrob]
  let μ : ℝ := (∑ k : Fin n, hA.eigenvalues k) / (n : ℝ)
  have hshift :
      (n : ℝ) * ∑ k : Fin n, (hA.eigenvalues k - μ) ^ 2 =
        (n : ℝ) * ∑ k : Fin n, (hA.eigenvalues k) ^ 2 - (∑ k : Fin n, hA.eigenvalues k) ^ 2 := by
    have hexp :
        ∑ k : Fin n, (hA.eigenvalues k - μ) ^ 2 =
          (∑ k : Fin n, (hA.eigenvalues k) ^ 2) -
            2 * μ * (∑ k : Fin n, hA.eigenvalues k) + (n : ℝ) * μ ^ 2 := by
      have h1 : ∀ k : Fin n, (hA.eigenvalues k - μ) ^ 2 =
          (hA.eigenvalues k) ^ 2 - 2 * μ * hA.eigenvalues k + μ ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]
    dsimp only [μ]
    field_simp [hn_pos.ne']
    ring
  have hpair :
      (hA.eigenvalues p - hA.eigenvalues q) ^ 2 ≤
        2 * ∑ k : Fin n, (hA.eigenvalues k - μ) ^ 2 := by
    by_cases hpq : p = q
    · subst hpq
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => sq_nonneg _)
    · have h2 : (hA.eigenvalues p - hA.eigenvalues q) ^ 2 ≤
          2 * ((hA.eigenvalues p - μ) ^ 2 + (hA.eigenvalues q - μ) ^ 2) := by
        have hsq : 0 ≤ ((hA.eigenvalues p - μ) + (hA.eigenvalues q - μ)) ^ 2 := sq_nonneg _
        nlinarith
      have hsub : (hA.eigenvalues p - μ) ^ 2 + (hA.eigenvalues q - μ) ^ 2 ≤
          ∑ k : Fin n, (hA.eigenvalues k - μ) ^ 2 := by
        have hpair_sum :
            ∑ k ∈ ({p, q} : Finset (Fin n)), (hA.eigenvalues k - μ) ^ 2 =
              (hA.eigenvalues p - μ) ^ 2 + (hA.eigenvalues q - μ) ^ 2 :=
          Finset.sum_pair hpq
        rw [← hpair_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
      linarith
  have hmul := mul_le_mul_of_nonneg_left hpair hn_pos.le
  linarith

/-- Frobenius spread ceiling: `spread hA ≤ √(2 * ‖A‖_F^2)`. -/
theorem spread_le_sqrt_two_mul_frobenius {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    spread hA ≤ Real.sqrt (2 * ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) := by
  by_cases hn : n = 0
  · subst hn; simp [spread]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hm := mirsky_trace_centered_bound hA
  have htr_sq : 0 ≤ (A.trace) ^ 2 := sq_nonneg _
  have hsq : (spread hA) ^ 2 ≤ 2 * ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Universal box spread ceiling: for every symmetric `A ∈ [a, b]^{n × n}`,
`spread hA ≤ √2 * n * max |a| |b|`. -/
theorem spread_le_box_mirsky {n : ℕ} {a b : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hAbox : ∀ i j, A i j ∈ Set.Icc a b) :
    spread hA ≤ Real.sqrt 2 * (n : ℝ) * max |a| |b| := by
  have hM : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hentry : ∀ i j, (A i j) ^ 2 ≤ (max |a| |b|) ^ 2 := fun i j => by
    have habs : |A i j| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [(hAbox i j).1, neg_le_abs a, le_max_left |a| |b|],
       by linarith [(hAbox i j).2, le_abs_self b, le_max_right |a| |b|]⟩
    have hsq := sq_le_sq₀ (abs_nonneg _) hM |>.mpr habs
    simpa [sq_abs] using hsq
  have hfrob : ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ (n : ℝ) ^ 2 * (max |a| |b|) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (max |a| |b|) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (n : ℝ) ^ 2 * (max |a| |b|) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hle := spread_le_sqrt_two_mul_frobenius hA
  refine hle.trans ?_
  have hsq : 2 * ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤
      (Real.sqrt 2 * (n : ℝ) * max |a| |b|) ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc 2 * ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2
        ≤ 2 * ((n : ℝ) ^ 2 * (max |a| |b|) ^ 2) := by linarith
      _ = (Real.sqrt 2 * (n : ℝ) * max |a| |b|) ^ 2 := by
          rw [mul_pow, mul_pow, h2]; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-! ### 5. General Two-Block Rank-Two Symmetric Matrix Family -/

/-- The `n × n` real symmetric two-block matrix with block split at index `p`, taking value `x`
on the top-left `p × p` block, `z` on the bottom-right `(n - p) × (n - p)` block, and `y` on
both off-diagonal blocks. -/
def twoBlockMat (n p : ℕ) (x y z : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val < p then (if j.val < p then x else y)
    else (if j.val < p then y else z)

/-- Every `twoBlockMat n p x y z` is real symmetric. -/
theorem twoBlockMat_isHermitian (n p : ℕ) (x y z : ℝ) :
    (twoBlockMat n p x y z).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, twoBlockMat, Matrix.of_apply]
  split_ifs <;> rfl

/-- Every `twoBlockMat n p x y z` has rank at most `2`. -/
theorem twoBlockMat_rank_le_two (n p : ℕ) (x y z : ℝ) :
    (twoBlockMat n p x y z).rank ≤ 2 := by
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    Matrix.of fun i k =>
      if k = 0 then (if i.val < p then 1 else 0)
      else (if i.val < p then 0 else 1)
  let V : Matrix (Fin 2) (Fin n) ℝ :=
    Matrix.of fun k j =>
      if k = 0 then (if j.val < p then x else y)
      else (if j.val < p then y else z)
  have hUV : twoBlockMat n p x y z = U * V := by
    ext i j
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [twoBlockMat, U, V, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      ↓reduceIte, h10]
    split_ifs <;> ring
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

/-- Whenever `1 ≤ p < n` and `x * z ≠ y ^ 2`, `twoBlockMat n p x y z` has exact rank `2`. -/
theorem twoBlockMat_rank_eq_two {n p : ℕ} (hp : 0 < p) (hpn : p < n) {x y z : ℝ}
    (hdet : x * z - y ^ 2 ≠ 0) :
    (twoBlockMat n p x y z).rank = 2 := by
  apply le_antisymm (twoBlockMat_rank_le_two n p x y z)
  let r : Fin 2 → Fin n := fun k => if k = 0 then ⟨0, lt_trans hp hpn⟩ else ⟨p, hpn⟩
  have hsub : (twoBlockMat n p x y z).submatrix r r = !![x, y; y, z] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoBlockMat, r, hp]
  have hdet_sub : ((twoBlockMat n p x y z).submatrix r r).det ≠ 0 := by
    rw [hsub, Matrix.det_fin_two]
    simpa [sq] using hdet
  have hrk2 : ((twoBlockMat n p x y z).submatrix r r).rank = 2 := by
    simpa using Matrix.rank_of_det_ne_zero hdet_sub
  rw [← hrk2]
  exact Matrix.rank_submatrix_le (twoBlockMat n p x y z) r r

private lemma card_fin_lt (n p : ℕ) (hpn : p ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.val < p).card = p := by
  have himg :
      (Finset.univ.filter fun i : Fin n => i.val < p) =
        (Finset.univ : Finset (Fin p)).map
          ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hpn⟩, fun a b h => by
            apply Fin.ext; simpa using congrArg Fin.val h⟩ := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hlt; exact ⟨⟨i, hlt⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, heq⟩
      have : k = i := congrArg Fin.val heq
      omega
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_not_lt (n p : ℕ) (hpn : p ≤ n) :
    (Finset.univ.filter fun i : Fin n => ¬ i.val < p).card = n - p := by
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => i.val < p)
  rw [card_fin_lt n p hpn, Finset.card_univ, Fintype.card_fin] at htot
  omega

private lemma twoBlockMat_mulVec_const {n p : ℕ} (hpn : p ≤ n) (x y z α β : ℝ) :
    let v : Fin n → ℝ := fun j => if j.val < p then α else β
    twoBlockMat n p x y z *ᵥ v =
      fun i => if i.val < p then (p : ℝ) * x * α + ((n - p : ℕ) : ℝ) * y * β
        else (p : ℝ) * y * α + ((n - p : ℕ) : ℝ) * z * β := by
  intro v
  funext i
  simp only [Matrix.mulVec, dotProduct, twoBlockMat, Matrix.of_apply, v]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j : Fin n => j.val < p)]
  by_cases hi : i.val < p
  · simp only [if_pos hi]
    have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < p),
        (if j.val < p then x else y) * (if j.val < p then α else β) =
        (p : ℝ) * x * α := by
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j.val < p),
          (if j.val < p then x else y) * (if j.val < p then α else β) = x * α := by
        intro j hj; simp [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_fin_lt n p hpn, nsmul_eq_mul]
      ring
    have hs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < p),
        (if j.val < p then x else y) * (if j.val < p then α else β) =
        ((n - p : ℕ) : ℝ) * y * β := by
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < p),
          (if j.val < p then x else y) * (if j.val < p then α else β) = y * β := by
        intro j hj; simp [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_fin_not_lt n p hpn, nsmul_eq_mul]
      ring
    rw [hs1, hs2]
  · simp only [if_neg hi]
    have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < p),
        (if j.val < p then y else z) * (if j.val < p then α else β) =
        (p : ℝ) * y * α := by
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j.val < p),
          (if j.val < p then y else z) * (if j.val < p then α else β) = y * α := by
        intro j hj; simp [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_fin_lt n p hpn, nsmul_eq_mul]
      ring
    have hs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < p),
        (if j.val < p then y else z) * (if j.val < p then α else β) =
        ((n - p : ℕ) : ℝ) * z * β := by
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < p),
          (if j.val < p then y else z) * (if j.val < p then α else β) = z * β := by
        intro j hj; simp [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_fin_not_lt n p hpn, nsmul_eq_mul]
      ring
    rw [hs1, hs2]

/-- Explicit spectral spread lower bound for any `twoBlockMat n p x y z` with `1 ≤ p < n` and
`y ≠ 0`: its spread is at least `√((p * x - (n - p) * z)^2 + 4 * p * (n - p) * y^2)`. -/
theorem twoBlockMat_spread_ge {n p : ℕ} (hp : 0 < p) (hpn : p < n) {x y z : ℝ} (hy : y ≠ 0) :
    Real.sqrt (((p : ℝ) * x - ((n - p : ℕ) : ℝ) * z) ^ 2 +
        4 * (p : ℝ) * ((n - p : ℕ) : ℝ) * y ^ 2) ≤
      spread (twoBlockMat_isHermitian n p x y z) := by
  let q : ℕ := n - p
  have hq : 0 < q := Nat.sub_pos_of_lt hpn
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let Δ : ℝ := ((p : ℝ) * x - (q : ℝ) * z) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * y ^ 2
  have hΔ_pos : 0 < Δ := by
    have h1 : 0 ≤ ((p : ℝ) * x - (q : ℝ) * z) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * (p : ℝ) * (q : ℝ) * y ^ 2 := by positivity
    linarith
  let s : ℝ := Real.sqrt Δ
  have hs_sq : s ^ 2 = ((p : ℝ) * x - (q : ℝ) * z) ^ 2 + 4 * (p : ℝ) * (q : ℝ) * y ^ 2 :=
    Real.sq_sqrt hΔ_pos.le
  let lam1 : ℝ := ((p : ℝ) * x + (q : ℝ) * z + s) / 2
  let lam2 : ℝ := ((p : ℝ) * x + (q : ℝ) * z - s) / 2
  let α₁ : ℝ := (q : ℝ) * y
  let β₁ : ℝ := lam1 - (p : ℝ) * x
  let α₂ : ℝ := (q : ℝ) * y
  let β₂ : ℝ := lam2 - (p : ℝ) * x
  have hα_ne : α₁ ≠ 0 := mul_ne_zero hq_pos.ne' hy
  let v₁ : Fin n → ℝ := fun j => if j.val < p then α₁ else β₁
  let v₂ : Fin n → ℝ := fun j => if j.val < p then α₂ else β₂
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have hk := congrArg (fun f : Fin n → ℝ => f ⟨0, lt_trans hp hpn⟩) h0
    simp only [v₁, Pi.zero_apply, if_pos hp] at hk
    exact hα_ne hk
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    have hk := congrArg (fun f : Fin n → ℝ => f ⟨0, lt_trans hp hpn⟩) h0
    simp only [v₂, Pi.zero_apply, if_pos hp] at hk
    exact hα_ne hk
  have heig₁ : twoBlockMat n p x y z *ᵥ v₁ = lam1 • v₁ := by
    rw [twoBlockMat_mulVec_const hpn.le x y z α₁ β₁]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, v₁]
    by_cases hi : i.val < p
    · simp only [if_pos hi, α₁, β₁, q]
      ring
    · simp only [if_neg hi, α₁, β₁, lam1]
      change (p : ℝ) * y * ((q : ℝ) * y) +
          (q : ℝ) * z * (((p : ℝ) * x + (q : ℝ) * z + s) / 2 - (p : ℝ) * x) =
        ((p : ℝ) * x + (q : ℝ) * z + s) / 2 *
          (((p : ℝ) * x + (q : ℝ) * z + s) / 2 - (p : ℝ) * x)
      linear_combination -hs_sq / 4
  have heig₂ : twoBlockMat n p x y z *ᵥ v₂ = lam2 • v₂ := by
    rw [twoBlockMat_mulVec_const hpn.le x y z α₂ β₂]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, v₂]
    by_cases hi : i.val < p
    · simp only [if_pos hi, α₂, β₂, q]
      ring
    · simp only [if_neg hi, α₂, β₂, lam2]
      change (p : ℝ) * y * ((q : ℝ) * y) +
          (q : ℝ) * z * (((p : ℝ) * x + (q : ℝ) * z - s) / 2 - (p : ℝ) * x) =
        ((p : ℝ) * x + (q : ℝ) * z - s) / 2 *
          (((p : ℝ) * x + (q : ℝ) * z - s) / 2 - (p : ℝ) * x)
      linear_combination -hs_sq / 4
  have hmem₁ := mem_range_eigenvalues_of_mulVec (twoBlockMat_isHermitian n p x y z) hv₁_ne heig₁
  have hmem₂ := mem_range_eigenvalues_of_mulVec (twoBlockMat_isHermitian n p x y z) hv₂_ne heig₂
  rcases hmem₁ with ⟨i₁, hi₁⟩
  rcases hmem₂ with ⟨i₂, hi₂⟩
  have hdist := abs_eigenvalues_sub_le_spread (twoBlockMat_isHermitian n p x y z) i₁ i₂
  rw [hi₁, hi₂] at hdist
  have hdiff : lam1 - lam2 = s := by dsimp only [lam1, lam2]; ring
  rw [hdiff, abs_of_nonneg (Real.sqrt_nonneg _)] at hdist
  exact hdist

/-! ### 6. Complete Unconditional Resolutions of Fallat-Xing Infinite & Exact Families -/

/-- Exact order-two spread formula (squared). -/
theorem spread_sq_order_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    (spread hA) ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * (A 0 1) ^ 2 := by
  have htr : A 0 0 + A 1 1 = hA.eigenvalues 0 + hA.eigenvalues 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hA.trace_eq_sum_eigenvalues
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = hA.eigenvalues 0 * hA.eigenvalues 1 := by
    simpa [Matrix.det_fin_two, Fin.prod_univ_two] using hA.det_eq_prod_eigenvalues
  have hsym : A 1 0 = A 0 1 := by
    have h := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hA) 0) 1
    simpa [Matrix.transpose_apply] using h
  rw [hsym] at hdet
  have hrange : Set.range hA.eigenvalues = {hA.eigenvalues 0, hA.eigenvalues 1} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  rw [spread, hrange, Metric.diam_pair, Real.dist_eq, sq_abs]
  nlinarith [congrArg (fun t : ℝ => t ^ 2) htr]

/-- Complete unconditional resolution of Fallat-Xing in order `n = 2` for every interval `[a, b]`. -/
theorem fallat_xing_order_two {a b : ℝ} (hab : a < b) :
    HasRankTwoMaximizer 2 a b := by
  obtain ⟨m, hm, hmabs, hdet⟩ :
      ∃ m : ℝ, (m = a ∨ m = b) ∧ |m| = max |a| |b| ∧ a * b - m ^ 2 ≠ 0 := by
    by_cases h : |a| ≤ |b|
    · refine ⟨b, Or.inr rfl, (max_eq_right h).symm, ?_⟩
      have hb : b ≠ 0 := by
        intro hb0; subst hb0
        simp only [abs_zero] at h
        have ha0 : a = 0 := abs_nonpos_iff.mp h
        linarith
      have : a * b - b ^ 2 = b * (a - b) := by ring
      rw [this]
      exact mul_ne_zero hb (sub_ne_zero.mpr hab.ne)
    · refine ⟨a, Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm, ?_⟩
      have ha : a ≠ 0 := by intro ha0; subst ha0; simp only [abs_zero] at h; linarith [abs_nonneg b]
      have : a * b - a ^ 2 = a * (b - a) := by ring
      rw [this]
      exact mul_ne_zero ha (sub_ne_zero.mpr hab.ne')
  let B := twoBlockMat 2 1 a m b
  have hB := twoBlockMat_isHermitian 2 1 a m b
  refine ⟨B, hB, ?_, twoBlockMat_rank_eq_two (by decide) (by decide) hdet, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [B, twoBlockMat, hm]
  · intro A hA hAbox
    have hspB : (spread hB) ^ 2 = (a - b) ^ 2 + 4 * (max |a| |b|) ^ 2 := by
      rw [spread_sq_order_two hB]
      have hB00 : twoBlockMat 2 1 a m b 0 0 = a := by simp [twoBlockMat]
      have hB11 : twoBlockMat 2 1 a m b 1 1 = b := by simp [twoBlockMat]
      have hB01 : twoBlockMat 2 1 a m b 0 1 = m := by simp [twoBlockMat]
      rw [hB00, hB11, hB01, ← sq_abs m, hmabs]
    have hspA : (spread hA) ^ 2 ≤ (a - b) ^ 2 + 4 * (max |a| |b|) ^ 2 := by
      rw [spread_sq_order_two hA]
      have hd : |A 0 0 - A 1 1| ≤ b - a := abs_le.mpr
        ⟨by linarith [(hAbox 0 0).1, (hAbox 1 1).2], by linarith [(hAbox 0 0).2, (hAbox 1 1).1]⟩
      have he : |A 0 1| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [(hAbox 0 1).1, neg_le_abs a, le_max_left |a| |b|],
         by linarith [(hAbox 0 1).2, le_abs_self b, le_max_right |a| |b|]⟩
      have hd2 := (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr hab.le)).mpr hd
      have he2 := (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg a) (le_max_left _ _))).mpr he
      simp only [sq_abs] at hd2 he2
      nlinarith
    have hsq : (spread hA) ^ 2 ≤ (spread hB) ^ 2 := hspB.symm ▸ hspA
    exact (sq_le_sq₀ (spread_nonneg hA) (spread_nonneg hB)).mp hsq

/-- **Infinite-Family Resolution (All Even Orders on Every Symmetric Interval):**
For every `m ≥ 1` and every `c > 0`, the Fallat-Xing conjecture holds unconditionally for order
`n = 2 * m` on `[-c, c]`, with exact maximal spread `√2 * (2 * m) * c` attained by the rank-two
block matrix `twoBlockMat (2 * m) m c c (-c)`. -/
theorem fallat_xing_even_symmetric_interval {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    HasRankTwoMaximizer (2 * m) (-c) c := by
  have hm_pos : 0 < m := hm
  have hmn : m < 2 * m := by omega
  have hdet : c * (-c) - c ^ 2 ≠ 0 := by
    have : c * (-c) - c ^ 2 = -(2 * c ^ 2) := by ring
    rw [this]
    exact neg_ne_zero.mpr (by positivity)
  let B := twoBlockMat (2 * m) m c c (-c)
  have hB := twoBlockMat_isHermitian (2 * m) m c c (-c)
  refine ⟨B, hB, ?_, twoBlockMat_rank_eq_two hm_pos hmn hdet, ?_⟩
  · intro i j
    simp only [B, twoBlockMat, Matrix.of_apply]
    split_ifs <;> simp
  · intro A hA hAbox
    have hupper : spread hA ≤ Real.sqrt 2 * ((2 * m : ℕ) : ℝ) * c := by
      have h := spread_le_box_mirsky hA hAbox
      have hmax : max |-c| |c| = c := by rw [abs_neg, max_self, abs_of_pos hc]
      rwa [hmax] at h
    have hlower : Real.sqrt 2 * ((2 * m : ℕ) : ℝ) * c ≤ spread hB := by
      have h := twoBlockMat_spread_ge hm_pos hmn hc.ne' (x := c) (z := -c)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h
      have hrad :
          ((m : ℝ) * c - (m : ℝ) * (-c)) ^ 2 + 4 * (m : ℝ) * (m : ℝ) * c ^ 2 =
            2 * (((2 * m : ℕ) : ℝ) * c) ^ 2 := by
        push_cast; ring
      rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (by positivity)] at h
      simpa [mul_assoc] using h
    exact hupper.trans hlower

/-- Exact sharp maximal spread `2 * √2 * m * c` for even order `2 * m` on `[-c, c]`. -/
theorem spread_even_symmetric_maximizer {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    spread (twoBlockMat_isHermitian (2 * m) m c c (-c)) =
      Real.sqrt 2 * ((2 * m : ℕ) : ℝ) * c := by
  have hB := twoBlockMat_isHermitian (2 * m) m c c (-c)
  apply le_antisymm
  · have hbox : ∀ i j, twoBlockMat (2 * m) m c c (-c) i j ∈ Set.Icc (-c) c := fun i j => by
      simp only [twoBlockMat, Matrix.of_apply]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have h := spread_le_box_mirsky hB hbox
    have hmax : max |-c| |c| = c := by rw [abs_neg, max_self, abs_of_pos hc]
    rwa [hmax] at h
  · have h := twoBlockMat_spread_ge hm (by omega : m < 2 * m) hc.ne' (x := c) (z := -c)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    have hrad :
        ((m : ℝ) * c - (m : ℝ) * (-c)) ^ 2 + 4 * (m : ℝ) * (m : ℝ) * c ^ 2 =
          2 * (((2 * m : ℕ) : ℝ) * c) ^ 2 := by
      push_cast; ring
    rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (by positivity)] at h
    simpa [mul_assoc] using h

/-- Explicit rank-two lower bound `√(2 * n^2 - 1) * c` for every odd order `n = 2 * m + 1` on
every symmetric interval `[-c, c]`, within `O(1 / n)` of the Mirsky ceiling `√(2 * n^2) * c`. -/
theorem odd_symmetric_rank_two_lower_bound {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    let B := twoBlockMat (2 * m + 1) (m + 1) c c (-c)
    (∀ i j, B i j = -c ∨ B i j = c) ∧ B.rank = 2 ∧
      Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1) * c ≤
        spread (twoBlockMat_isHermitian (2 * m + 1) (m + 1) c c (-c)) := by
  have hp : 0 < m + 1 := Nat.succ_pos m
  have hpn : m + 1 < 2 * m + 1 := by omega
  have hdet : c * (-c) - c ^ 2 ≠ 0 := by
    have : c * (-c) - c ^ 2 = -(2 * c ^ 2) := by ring
    rw [this]
    exact neg_ne_zero.mpr (by positivity)
  refine ⟨?_, twoBlockMat_rank_eq_two hp hpn hdet, ?_⟩
  · intro i j
    simp only [twoBlockMat, Matrix.of_apply]
    split_ifs <;> simp
  · have h := twoBlockMat_spread_ge hp hpn hc.ne' (x := c) (z := -c)
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    rw [hsub] at h
    have hrad :
        (((m + 1 : ℕ) : ℝ) * c - (m : ℝ) * (-c)) ^ 2 +
            4 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * c ^ 2 =
          (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1) * c ^ 2 := by
      push_cast; ring
    have hnonneg : 0 ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
      nlinarith
    rw [hrad, Real.sqrt_mul hnonneg, Real.sqrt_sq hc.le] at h
    exact h

private lemma det_fin_three_symm (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.IsHermitian) :
    B.det =
      B 0 0 * B 1 1 * B 2 2 + 2 * B 0 1 * B 0 2 * B 1 2 -
        B 0 0 * (B 1 2) ^ 2 - B 1 1 * (B 0 2) ^ 2 - B 2 2 * (B 0 1) ^ 2 := by
  have hsym : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB
  have h10 : B 1 0 = B 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 1
  have h20 : B 2 0 = B 0 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 2
  have h21 : B 2 1 = B 1 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 1) 2
  rw [Matrix.det_fin_three, h10, h20, h21]
  ring

private lemma spread_three_pm1_le_sqrt_seventeen {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.IsHermitian) (hBpm : ∀ i j, B i j = -1 ∨ B i j = 1) :
    spread hB ≤ Real.sqrt 17 := by
  have hsq1 : ∀ i j, (B i j) ^ 2 = 1 := fun i j => by
    rcases hBpm i j with h | h <;> rw [h] <;> norm_num
  have hfrob : ∑ i : Fin 3, ∑ j : Fin 3, (B i j) ^ 2 = 9 := by
    simp_rw [hsq1]
    simp
    norm_num
  have htr_eq : B.trace = B 0 0 + B 1 1 + B 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hd0 := hBpm 0 0
  have hd1 := hBpm 1 1
  have hd2 := hBpm 2 2
  by_cases htr3 : |B.trace| = 3
  · have hm := mirsky_trace_centered_bound hB
    rw [hfrob] at hm
    have htr_sq : (B.trace) ^ 2 = 9 := by
      have : (B.trace) ^ 2 = |B.trace| ^ 2 := (sq_abs _).symm
      rw [this, htr3]; norm_num
    rw [htr_sq] at hm
    have hle12 : (spread hB) ^ 2 ≤ 17 := by norm_num at hm; linarith
    exact Real.le_sqrt_of_sq_le hle12
  · have he1 : B.trace = 1 ∨ B.trace = -1 := by
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
      · exfalso; apply htr3; rw [htr_eq, h0, h1, h2]; norm_num
      · right; rw [htr_eq, h0, h1, h2]; norm_num
      · right; rw [htr_eq, h0, h1, h2]; norm_num
      · left; rw [htr_eq, h0, h1, h2]; norm_num
      · right; rw [htr_eq, h0, h1, h2]; norm_num
      · left; rw [htr_eq, h0, h1, h2]; norm_num
      · left; rw [htr_eq, h0, h1, h2]; norm_num
      · exfalso; apply htr3; rw [htr_eq, h0, h1, h2]; norm_num
    have hprod_d : B 0 0 * B 1 1 * B 2 2 = -B.trace := by
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
      all_goals
        rw [htr_eq, h0, h1, h2] at he1 ⊢
        first | (norm_num at he1; done) | norm_num
    have hdet_eq : B.det = -2 * B.trace + 2 * B 0 1 * B 0 2 * B 1 2 := by
      rw [det_fin_three_symm B hB, hprod_d, hsq1 1 2, hsq1 0 2, hsq1 0 1]
      linarith [htr_eq]
    have hxyz : B 0 1 * B 0 2 * B 1 2 = 1 ∨ B 0 1 * B 0 2 * B 1 2 = -1 := by
      rcases hBpm 0 1 with h1 | h1 <;> rcases hBpm 0 2 with h2 | h2 <;>
        rcases hBpm 1 2 with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
    let l0 := hB.eigenvalues 0
    let l1 := hB.eigenvalues 1
    let l2 := hB.eigenvalues 2
    have hs1 : l0 + l1 + l2 = B.trace := by
      have h := hB.trace_eq_sum_eigenvalues
      simpa [l0, l1, l2, Fin.sum_univ_three] using h.symm
    have hs2 : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 = 9 := by
      have h := sum_sq_eigenvalues_eq_frobenius_sq hB
      rw [hfrob] at h
      simpa [l0, l1, l2, Fin.sum_univ_three] using h
    have hs3 : l0 * l1 * l2 = B.det := by
      have h := hB.det_eq_prod_eigenvalues
      simpa [l0, l1, l2, Fin.prod_univ_three] using h.symm
    have he2 : l0 * l1 + l0 * l2 + l1 * l2 = -4 := by
      rcases he1 with h | h <;> nlinarith
    have hdet_cases : B.det = 0 ∨ B.det = -4 * B.trace := by
      rcases he1 with h | h <;> rcases hxyz with h' | h'
      · left; rw [hdet_eq, h]; linarith
      · right; rw [hdet_eq, h]; linarith
      · right; rw [hdet_eq, h]; linarith
      · left; rw [hdet_eq, h]; linarith
    have hpair_le : ∀ i j : Fin 3, |hB.eigenvalues i - hB.eigenvalues j| ≤ Real.sqrt 17 := by
      rcases hdet_cases with hdet0 | hdet4
      · -- det B = 0: one eigenvalue is 0 and the other two satisfy x + y = ±1, x * y = -4
        rw [hdet0] at hs3
        have hzero : l0 = 0 ∨ l1 = 0 ∨ l2 = 0 := by
          rcases mul_eq_zero.mp hs3 with h01 | h2
          · rcases mul_eq_zero.mp h01 with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        have hgap_sq : ∀ x y : ℝ, x + y = B.trace → x * y = -4 →
            |x - y| ≤ Real.sqrt 17 ∧ |x| ≤ Real.sqrt 17 ∧ |y| ≤ Real.sqrt 17 := by
          intro x y hxy hprod
          have htr1 : (B.trace) ^ 2 = 1 := by rcases he1 with h | h <;> rw [h] <;> norm_num
          have hsum_sq : (x + y) ^ 2 = 1 := by rw [hxy, htr1]
          have h1 : (x - y) ^ 2 = 17 := by nlinarith
          have h2 : x ^ 2 ≤ 17 := by nlinarith
          have h3 : y ^ 2 ≤ 17 := by nlinarith
          refine ⟨Real.le_sqrt_of_sq_le (by rw [sq_abs, h1]),
            Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h2),
            Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h3)⟩
        have hpair_of_zero : ∀ a b c : ℝ, a = 0 → b + c = B.trace → b * c = -4 →
            ∀ x y : ℝ, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
              |x - y| ≤ Real.sqrt 17 := by
          intro a b c ha hbc hprod x y hx hy
          obtain ⟨hab, hb, hc⟩ := hgap_sq b c hbc hprod
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · simp [Real.sqrt_nonneg]
          · rw [ha, zero_sub, abs_neg]; exact hb
          · rw [ha, zero_sub, abs_neg]; exact hc
          · rw [ha, sub_zero]; exact hb
          · simp [Real.sqrt_nonneg]
          · exact hab
          · rw [ha, sub_zero]; exact hc
          · rw [abs_sub_comm]; exact hab
          · simp [Real.sqrt_nonneg]
        have hmem : ∀ k : Fin 3,
            hB.eigenvalues k = l0 ∨ hB.eigenvalues k = l1 ∨ hB.eigenvalues k = l2 := by
          intro k; fin_cases k <;> simp [l0, l1, l2]
        intro i j
        rcases hzero with h0 | h1 | h2
        · exact hpair_of_zero l0 l1 l2 h0 (by linarith) (by nlinarith) _ _ (hmem i) (hmem j)
        · have hmem' : ∀ k : Fin 3,
              hB.eigenvalues k = l1 ∨ hB.eigenvalues k = l0 ∨ hB.eigenvalues k = l2 := fun k => by
            rcases hmem k with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          exact hpair_of_zero l1 l0 l2 h1 (by linarith) (by nlinarith) _ _ (hmem' i) (hmem' j)
        · have hmem' : ∀ k : Fin 3,
              hB.eigenvalues k = l2 ∨ hB.eigenvalues k = l0 ∨ hB.eigenvalues k = l1 := fun k => by
            rcases hmem k with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
          exact hpair_of_zero l2 l0 l1 h2 (by linarith) (by nlinarith) _ _ (hmem' i) (hmem' j)
      · -- det B = -4 * tr B: every eigenvalue satisfies (r - tr B)(r^2 - 4) = 0, so |r| ≤ 2
        have hroot : ∀ r : ℝ,
            (r - l0) * (r - l1) * (r - l2) = (r - B.trace) * (r ^ 2 - 4) := fun r => by
          rw [hdet4] at hs3
          linear_combination -r ^ 2 * hs1 + r * he2 - hs3
        have hbound : ∀ k : Fin 3, |hB.eigenvalues k| ≤ 2 := by
          intro k
          have h0 : (hB.eigenvalues k - l0) * (hB.eigenvalues k - l1) *
              (hB.eigenvalues k - l2) = 0 := by
            fin_cases k <;> simp [l0, l1, l2]
          rw [hroot (hB.eigenvalues k)] at h0
          rcases mul_eq_zero.mp h0 with htr_k | h4_k
          · have hkeq : hB.eigenvalues k = B.trace := sub_eq_zero.mp htr_k
            rw [hkeq]
            rcases he1 with h | h <;> rw [h] <;> norm_num
          · have hsq4 : (hB.eigenvalues k) ^ 2 = 4 := sub_eq_zero.mp h4_k
            have hle4 : (hB.eigenvalues k) ^ 2 ≤ 2 ^ 2 := by linarith
            exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
        intro i j
        have hi := hbound i
        have hj := hbound j
        have h4 : |hB.eigenvalues i - hB.eigenvalues j| ≤ 4 := by
          calc |hB.eigenvalues i - hB.eigenvalues j|
              ≤ |hB.eigenvalues i| + |hB.eigenvalues j| := abs_sub _ _
            _ ≤ 2 + 2 := add_le_add hi hj
            _ = 4 := by norm_num
        exact h4.trans (Real.le_sqrt_of_sq_le (by norm_num))
    exact (spread_le_iff hB (Real.sqrt_nonneg _)).mpr hpair_le

/-- **Complete Order-3 Symmetric-Interval Resolution of Fallat-Xing:**
For every `c > 0`, the Fallat-Xing conjecture holds unconditionally for order `n = 3` on `[-c, c]`,
with exact maximal spread `√17 * c` attained by the rank-two matrix `twoBlockMat 3 2 c c (-c)`. -/
theorem fallat_xing_three_symmetric_interval {c : ℝ} (hc : 0 < c) :
    HasRankTwoMaximizer 3 (-c) c := by
  have h1 : HasRankTwoMaximizer 3 (-1) 1 := by
    rw [hasRankTwoMaximizer_iff_bohemian (by norm_num : (-1 : ℝ) < 1)]
    obtain ⟨hBep, hBrk, hBge⟩ := odd_symmetric_rank_two_lower_bound (m := 1) le_rfl one_pos
    refine ⟨twoBlockMat 3 2 1 1 (-1), twoBlockMat_isHermitian 3 2 1 1 (-1), hBep, hBrk, ?_⟩
    intro A hA hAep
    have hle := spread_three_pm1_le_sqrt_seventeen hA hAep
    have h17 : Real.sqrt (2 * ((2 * 1 + 1 : ℕ) : ℝ) ^ 2 - 1) * 1 = Real.sqrt 17 := by
      norm_num
    rw [h17] at hBge
    exact hle.trans hBge
  have hsc := (hasRankTwoMaximizer_scale_pos (n := 3) (a := -1) (b := 1) hc).mp h1
  have hneg : c * (-1) = -c := by ring
  have hone : c * 1 = c := mul_one c
  rwa [hneg, hone] at hsc

end Arxiv.«2510.15919».Track15
