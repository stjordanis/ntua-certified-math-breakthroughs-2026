import OMAStatements.S_mo_386537
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Proof of `mo-386537`: Stability of Minimizing Geodesics vs. Geodesic Convexity

This file proves `OMA.S_mo_386537.main`, establishing both parts of MathOverflow #386537
(cf. Hedicke–Minguzzi–Schinnerl–Steinbauer–Suhr, *arXiv:2105.08998*):

1. **Counterexample (`minimalLimitProperty ∧ ¬ geodesicallyConvex`)**:
   We construct a 2-dimensional connected, second-countable smooth Riemannian manifold
   `CatenoidPlane` (globally `Coord 2 = ℝ²` with the smooth conformal catenoid metric
   `ds² = 4 e^{4u} du² + 4 e^{2u} dy²`, pullback of `4 x² (dx² + dy²)` under `(u, y) ↦ (e^u, y)`).
   We prove `¬ geodesicallyConvex CatenoidPlane` (no minimizing curve joins `(0, 0)` to `(0, 16)`)
   and `minimalLimitProperty CatenoidPlane` (every minimizing sequence with converging endpoints
   stays in a compact box and admits a uniformly convergent subsequence via Arzelà–Ascoli).

2. **Converse (`geodesicallyConvex → minimalLimitProperty`)**:
   For any `d`-dimensional connected, second-countable smooth Riemannian manifold `M`, we
   establish local `C¹` ODE flow differentiability, smooth Koszul Christoffel symbols, local
   diffeomorphism of `(p, v) ↦ (p, exp_p v)`, Gauss's Lemma, radial/angular Pythagorean length
   lower bounds in normal annuli, and hence local non-branching of minimizing geodesics.
   Combined with Arzelà–Ascoli and a maximal-agreement continuation argument on `[0, 1]`,
   geodesic convexity implies `minimalLimitProperty`.
-/

/-!
# Section 1: Pure Metric-Space Arzelà-Ascoli and Maximal-Interval Reduction

This module establishes:
1. Basic properties of `minimizing` curves (`LipschitzWith`, subsegments, concatenation).
2. `exists_subseq_tendstoUniformly_of_compact`: Cantor diagonal Arzelà-Ascoli on `[0, c]`
   for uniformly Lipschitz curves landing in a compact set `S ⊆ M`.
3. `exists_subseq_minimizing_of_compact`: corollary on `[0, 1]` for minimizing curves
   staying in a compact set (used directly in Part 1).
4. `LocalNonBranching` and `minimalLimitProperty_of_geodesicallyConvex_of_localNonBranching`:
   reduces Part 2 of `mo-386537` completely to local non-branching of minimizing geodesics.
-/

namespace OMA.P_mo_386537

open Filter Topology Set Metric
open OMA.S_mo_386537

section BasicMinimizing

variable {M : Type*} [MetricSpace M]

lemma minimizing_dist_eq {p q : M} {γ : Interval → M} (hγ : minimizing p q γ)
    (s t : Interval) : dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist p q := by
  rw [hγ.2.2 s t, Real.dist_eq]

lemma minimizing_lipschitzWith {p q : M} {γ : Interval → M} (hγ : minimizing p q γ) :
    LipschitzWith (nndist p q) γ := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [hγ.2.2 s t, mul_comm]
  exact le_rfl

lemma minimizing_continuous {p q : M} {γ : Interval → M} (hγ : minimizing p q γ) :
    Continuous γ :=
  (minimizing_lipschitzWith hγ).continuous

/-- Reparameterizing a minimizing curve onto a subinterval `[a, b] ⊆ [0, 1]`. -/
noncomputable def restrictSeg {M : Type*} (γ : Interval → M)
    (a b : Interval) (hab : (a : ℝ) ≤ b) : Interval → M :=
  fun t => γ ⟨(a : ℝ) + (t : ℝ) * ((b : ℝ) - (a : ℝ)), by
    have ha0 : (0 : ℝ) ≤ a := a.2.1
    have hb1 : (b : ℝ) ≤ 1 := b.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    constructor <;> nlinarith⟩

lemma minimizing_restrictSeg {p q : M} {γ : Interval → M} (hγ : minimizing p q γ)
    (a b : Interval) (hab : (a : ℝ) ≤ b) :
    minimizing (γ a) (γ b) (restrictSeg γ a b hab) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [restrictSeg, leftEnd]
  · simp [restrictSeg, rightEnd]
  · intro s t
    rw [restrictSeg, restrictSeg, hγ.2.2, hγ.2.2 a b]
    simp only [Real.dist_eq]
    have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
    have h1 : |((a : ℝ) + (s : ℝ) * ((b : ℝ) - (a : ℝ))) -
        ((a : ℝ) + (t : ℝ) * ((b : ℝ) - (a : ℝ)))| =
        |(s : ℝ) - (t : ℝ)| * ((b : ℝ) - (a : ℝ)) := by
      have : ((a : ℝ) + (s : ℝ) * ((b : ℝ) - (a : ℝ))) -
          ((a : ℝ) + (t : ℝ) * ((b : ℝ) - (a : ℝ))) =
          ((s : ℝ) - (t : ℝ)) * ((b : ℝ) - (a : ℝ)) := by ring
      rw [this, abs_mul, abs_of_nonneg hba]
    have h2 : |(a : ℝ) - (b : ℝ)| = (b : ℝ) - (a : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg hba]
    rw [h1, h2]
    ring

/-- Concatenation of two minimizing curves meeting at `x` with `dist p x + dist x q = dist p q`. -/
lemma exists_minimizing_concat {p x q : M} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {γ₁ : Set.Icc (0 : ℝ) ε → M} {γ₂ : Interval → M}
    (hγ₁0 : γ₁ ⟨0, ⟨le_rfl, hε0.le⟩⟩ = p)
    (hγ₁ε : γ₁ ⟨ε, ⟨hε0.le, le_rfl⟩⟩ = x)
    (hγ₁_dist : ∀ s t : Set.Icc (0 : ℝ) ε, dist (γ₁ s) (γ₁ t) = |(s : ℝ) - (t : ℝ)| * dist p q)
    (hγ₂ : minimizing x q γ₂)
    (hxq : dist x q = (1 - ε) * dist p q) :
    ∃ σ : Interval → M,
      minimizing p q σ ∧
      (∀ t : Interval, (ht : (t : ℝ) ≤ ε) → σ t = γ₁ ⟨t, ⟨t.2.1, ht⟩⟩) := by
  classical
  let σ : Interval → M := fun t =>
    if ht : (t : ℝ) ≤ ε then
      γ₁ ⟨t, ⟨t.2.1, ht⟩⟩
    else
      γ₂ ⟨((t : ℝ) - ε) / (1 - ε), by
        have h1 : 0 < 1 - ε := sub_pos.mpr hε1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hgt : ε < (t : ℝ) := not_le.mp ht
        constructor
        · exact div_nonneg (sub_nonneg.mpr hgt.le) h1.le
        · rw [div_le_one h1]; linarith⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hσ_le : ∀ t : Interval, (ht : (t : ℝ) ≤ ε) → σ t = γ₁ ⟨t, ⟨t.2.1, ht⟩⟩ := by
    intro t ht; simp [σ, ht]
  have hσ_gt : ∀ t : Interval, (ht : ε < (t : ℝ)) →
      σ t = γ₂ ⟨((t : ℝ) - ε) / (1 - ε), by
        constructor
        · exact div_nonneg (sub_nonneg.mpr ht.le) h1m.le
        · rw [div_le_one h1m]; linarith [t.2.2]⟩ := by
    intro t ht; simp [σ, not_le.mpr ht]
  have hσ_eq_ε : σ ⟨ε, ⟨hε0.le, hε1.le⟩⟩ = x := by
    rw [hσ_le _ le_rfl]; exact hγ₁ε
  have hdist_le : ∀ s t : Interval, dist (σ s) (σ t) ≤ |(s : ℝ) - (t : ℝ)| * dist p q := by
    intro s t
    by_cases hs : (s : ℝ) ≤ ε <;> by_cases ht : (t : ℝ) ≤ ε
    · rw [hσ_le s hs, hσ_le t ht, hγ₁_dist]
    · have hgt : ε < (t : ℝ) := not_le.mp ht
      rw [hσ_le s hs, hσ_gt t hgt]
      have hd1 : dist (γ₁ ⟨s, ⟨s.2.1, hs⟩⟩) x = |(s : ℝ) - ε| * dist p q := by
        rw [← hγ₁ε, hγ₁_dist]
      have hd2 : dist x (γ₂ ⟨((t : ℝ) - ε) / (1 - ε), by
          exact ⟨div_nonneg (sub_nonneg.mpr hgt.le) h1m.le,
            (div_le_one h1m).mpr (by linarith [t.2.2])⟩⟩) =
          |0 - ((t : ℝ) - ε) / (1 - ε)| * dist x q := by
        conv_lhs => rw [← hγ₂.1]
        rw [minimizing_dist_eq hγ₂]
        rfl
      calc dist (γ₁ ⟨s, ⟨s.2.1, hs⟩⟩) (γ₂ ⟨((t : ℝ) - ε) / (1 - ε), _⟩)
          ≤ dist (γ₁ ⟨s, ⟨s.2.1, hs⟩⟩) x + dist x (γ₂ ⟨((t : ℝ) - ε) / (1 - ε), _⟩) :=
            dist_triangle _ _ _
        _ = |(s : ℝ) - ε| * dist p q + |0 - ((t : ℝ) - ε) / (1 - ε)| * dist x q := by
            rw [hd1, hd2]
        _ = (ε - (s : ℝ)) * dist p q + ((t : ℝ) - ε) / (1 - ε) * ((1 - ε) * dist p q) := by
            rw [hxq, abs_of_nonpos (sub_nonpos.mpr hs), neg_sub, zero_sub, abs_neg,
              abs_of_nonneg (div_nonneg (sub_nonneg.mpr hgt.le) h1m.le)]
        _ = ((t : ℝ) - (s : ℝ)) * dist p q := by field_simp [h1m.ne']; ring
        _ = |(s : ℝ) - (t : ℝ)| * dist p q := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    · have hgs : ε < (s : ℝ) := not_le.mp hs
      rw [hσ_gt s hgs, hσ_le t ht]
      have hd1 : dist (γ₂ ⟨((s : ℝ) - ε) / (1 - ε), by
          exact ⟨div_nonneg (sub_nonneg.mpr hgs.le) h1m.le,
            (div_le_one h1m).mpr (by linarith [s.2.2])⟩⟩) x =
          |((s : ℝ) - ε) / (1 - ε) - 0| * dist x q := by
        conv_lhs => rw [← hγ₂.1]
        rw [minimizing_dist_eq hγ₂]
        rfl
      have hd2 : dist x (γ₁ ⟨t, ⟨t.2.1, ht⟩⟩) = |ε - (t : ℝ)| * dist p q := by
        rw [← hγ₁ε, hγ₁_dist]
      calc dist (γ₂ ⟨((s : ℝ) - ε) / (1 - ε), _⟩) (γ₁ ⟨t, ⟨t.2.1, ht⟩⟩)
          ≤ dist (γ₂ ⟨((s : ℝ) - ε) / (1 - ε), _⟩) x + dist x (γ₁ ⟨t, ⟨t.2.1, ht⟩⟩) :=
            dist_triangle _ _ _
        _ = |((s : ℝ) - ε) / (1 - ε) - 0| * dist x q + |ε - (t : ℝ)| * dist p q := by
            rw [hd1, hd2]
        _ = ((s : ℝ) - ε) / (1 - ε) * ((1 - ε) * dist p q) + (ε - (t : ℝ)) * dist p q := by
            rw [hxq, sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hgs.le) h1m.le),
              abs_of_nonneg (sub_nonneg.mpr ht)]
        _ = ((s : ℝ) - (t : ℝ)) * dist p q := by field_simp [h1m.ne']; ring
        _ = |(s : ℝ) - (t : ℝ)| * dist p q := by
            rw [abs_of_nonneg (by linarith)]
    · have hgs : ε < (s : ℝ) := not_le.mp hs
      have hgt : ε < (t : ℝ) := not_le.mp ht
      rw [hσ_gt s hgs, hσ_gt t hgt, minimizing_dist_eq hγ₂, hxq]
      have hsub : ((s : ℝ) - ε) / (1 - ε) - ((t : ℝ) - ε) / (1 - ε) =
          ((s : ℝ) - (t : ℝ)) / (1 - ε) := by ring
      rw [hsub, abs_div, abs_of_pos h1m]
      have heq : |(s : ℝ) - (t : ℝ)| / (1 - ε) * ((1 - ε) * dist p q) =
          |(s : ℝ) - (t : ℝ)| * dist p q := by
        field_simp [h1m.ne']
      exact le_of_eq heq
  have hσ0 : σ leftEnd = p := by
    rw [hσ_le leftEnd hε0.le]; exact hγ₁0
  have hσ1 : σ rightEnd = q := by
    rw [hσ_gt rightEnd hε1]
    have hdiv : ((1 : ℝ) - ε) / (1 - ε) = 1 := div_self h1m.ne'
    have heq : (⟨((1 : ℝ) - ε) / (1 - ε),
        by rw [hdiv]; exact ⟨zero_le_one, le_rfl⟩⟩ : Interval) = rightEnd := Subtype.ext hdiv
    convert hγ₂.2.1 using 1
    exact congrArg γ₂ heq
  refine ⟨σ, ⟨hσ0, hσ1, ?_⟩, hσ_le⟩
  intro s t
  rw [Real.dist_eq]
  -- If s ≤ t, then dist(p, q) ≤ dist(p, σ s) + dist(σ s, σ t) + dist(σ t, q) ≤ dist(p, q)
  have key : ∀ u v : Interval, (u : ℝ) ≤ v → dist (σ u) (σ v) = |(u : ℝ) - (v : ℝ)| * dist p q := by
    intro u v huv
    have hle := hdist_le u v
    have h0u := hdist_le leftEnd u
    have hv1 := hdist_le v rightEnd
    rw [hσ0, leftEnd] at h0u
    rw [hσ1, rightEnd] at hv1
    have htri : dist p q ≤ dist p (σ u) + dist (σ u) (σ v) + dist (σ v) q := by
      calc dist p q ≤ dist p (σ v) + dist (σ v) q := dist_triangle _ _ _
        _ ≤ (dist p (σ u) + dist (σ u) (σ v)) + dist (σ v) q := by gcongr; exact dist_triangle _ _ _
    have h0u' : dist p (σ u) ≤ (u : ℝ) * dist p q := by
      simpa [abs_of_nonpos (neg_nonpos.mpr u.2.1)] using h0u
    have hv1' : dist (σ v) q ≤ (1 - (v : ℝ)) * dist p q := by
      have : |(v : ℝ) - 1| = 1 - (v : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr v.2.2)]
      simpa [this] using hv1
    have huv' : |(u : ℝ) - (v : ℝ)| = (v : ℝ) - (u : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    rw [huv'] at hle ⊢
    linarith
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact key s t hst
  · rw [dist_comm, abs_sub_comm]; exact key t s hts

end BasicMinimizing

section ArzelaAscoli

variable {M : Type*} [MetricSpace M]

/-- Uniform convergence on a compact metric space from uniform Lipschitz continuity and
pointwise convergence on a dense subset. -/
lemma tendstoUniformly_of_lipschitz_of_dense {α : Type*} [MetricSpace α] [CompactSpace α]
    {f : ℕ → α → M} {g : α → M} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ n x y, dist (f n x) (f n y) ≤ K * dist x y)
    (hg : ∀ x y, dist (g x) (g y) ≤ K * dist x y)
    {D : Set α} (hD : Dense D)
    (hconv : ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ : ℝ := ε / (4 * (K + 1))
  have hδ : 0 < δ := by positivity
  -- Cover compact α by open balls of radius δ centered at points of D
  have hcov : (Set.univ : Set α) ⊆ ⋃ x ∈ D, Metric.ball x δ := by
    intro y _
    obtain ⟨x, hxD, hxy⟩ := Metric.mem_closure_iff.mp (hD y) δ hδ
    exact Set.mem_biUnion hxD (by simpa [Metric.mem_ball, dist_comm] using hxy)
  obtain ⟨F, hFD, hFfin, hFcov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun x (_ : x ∈ D) => Metric.isOpen_ball (x := x) (ε := δ)) hcov
  -- Uniformly bound dist (g x) (f n x) < ε / 2 on the finite set F
  have hfin : ∀ᶠ n in atTop, ∀ x ∈ hFfin.toFinset, dist (g x) (f n x) < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    have hc := Metric.tendsto_atTop.mp (hconv x (hFD (hFfin.mem_toFinset.mp hx)))
      (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := hc
    exact ⟨N, fun n hn => by rw [dist_comm]; exact hN n hn⟩
  filter_upwards [hfin] with n hn y
  obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ y))
  rw [Metric.mem_ball] at hyx
  have h1 : dist (g y) (g x) ≤ K * dist y x := hg y x
  have h2 : dist (g x) (f n x) < ε / 2 := hn x (hFfin.mem_toFinset.mpr hxF)
  have h3 : dist (f n x) (f n y) ≤ K * dist x y := hf n x y
  have hKδ : K * dist y x < ε / 4 := by
    have hKlt : K < K + 1 := lt_add_one K
    calc K * dist y x ≤ K * δ := mul_le_mul_of_nonneg_left hyx.le hK
      _ < (K + 1) * δ := mul_lt_mul_of_pos_right hKlt hδ
      _ = ε / 4 := by
          dsimp [δ]
          have hKp : (K + 1 : ℝ) ≠ 0 := by linarith
          field_simp [hKp]
  calc dist (g y) (f n y)
      ≤ dist (g y) (g x) + dist (g x) (f n y) := dist_triangle _ _ _
    _ ≤ dist (g y) (g x) + (dist (g x) (f n x) + dist (f n x) (f n y)) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 4 + (ε / 2 + ε / 4) := by
        rw [dist_comm x y] at h3
        linarith
    _ = ε := by ring

/-- Cantor diagonal extraction on a compact metric space for uniformly Lipschitz functions
taking values in a compact set `S`. -/
lemma exists_subseq_tendstoUniformly_of_compact {α : Type*} [MetricSpace α] [CompactSpace α]
    [Nonempty α]
    {f : ℕ → α → M} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ n x y, dist (f n x) (f n y) ≤ K * dist x y)
    {S : Set M} (hS : IsCompact S)
    (hfS : ∀ n x, f n x ∈ S) :
    ∃ (idx : ℕ → ℕ) (g : α → M), StrictMono idx ∧
      (∀ x, g x ∈ S) ∧
      (∀ x y, dist (g x) (g y) ≤ K * dist x y) ∧
      TendstoUniformly (f ∘ idx) g atTop := by
  classical
  -- Obtain a countable dense sequence q : ℕ → α
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq α
  -- Recursive construction of nested subsequences: step k makes (f ∘ sub k) converge at q k
  have hstep : ∀ (k : ℕ) (prev : ℕ → ℕ), StrictMono prev →
      ∃ next : ℕ → ℕ, StrictMono next ∧
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ next = prev ∘ φ) ∧
        ∃ y ∈ S, Tendsto (fun n => f (next n) (q k)) atTop (𝓝 y) := by
    intro k prev hprev
    obtain ⟨y, hyS, φ, hφ, hlim⟩ := hS.tendsto_subseq (fun n => hfS (prev n) (q k))
    exact ⟨prev ∘ φ, hprev.comp hφ, ⟨φ, hφ, rfl⟩, y, hyS, hlim⟩
  -- Build the chain of subsequences using Nat.rec
  let chain : ℕ → { s : ℕ → ℕ // StrictMono s } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k cur =>
      ⟨Classical.choose (hstep k cur.1 cur.2), (Classical.choose_spec (hstep k cur.1 cur.2)).1⟩
  have hchain_sub : ∀ k : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (chain (k + 1)).1 = (chain k).1 ∘ φ :=
    fun k => (Classical.choose_spec (hstep k (chain k).1 (chain k).2)).2.1
  have hchain_conv : ∀ k : ℕ,
      ∃ y ∈ S, Tendsto (fun n => f ((chain (k + 1)).1 n) (q k)) atTop (𝓝 y) :=
    fun k => (Classical.choose_spec (hstep k (chain k).1 (chain k).2)).2.2
  -- Show chain (k + m) is a subsequence of chain k
  have hchain_le : ∀ k m : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (chain (k + m)).1 = (chain k).1 ∘ φ := by
    intro k m
    induction m with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      obtain ⟨φ₁, hφ₁, heq₁⟩ := ih
      obtain ⟨φ₂, hφ₂, heq₂⟩ := hchain_sub (k + m)
      exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, by rw [Nat.add_succ, heq₂, heq₁]; rfl⟩
  -- Define the diagonal subsequence idx n = (chain (n + 1)).1 n
  let idx : ℕ → ℕ := fun n => (chain (n + 1)).1 n
  have hidx_strict : StrictMono idx := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨φ, hφ, heq⟩ := hchain_sub (n + 1)
    change (chain (n + 1)).1 n < (chain (n + 2)).1 (n + 1)
    rw [heq]
    have hlt : n < φ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hφ.id_le (n + 1))
    exact (chain (n + 1)).2 hlt
  -- At every dense point q k, f (idx n) (q k) converges!
  have hconv_q : ∀ k : ℕ, ∃ y ∈ S, Tendsto (fun n => f (idx n) (q k)) atTop (𝓝 y) := by
    intro k
    obtain ⟨y, hyS, hlim⟩ := hchain_conv k
    refine ⟨y, hyS, ?_⟩
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨max N k, fun n hn => ?_⟩
    have hk_le : k ≤ n := le_trans (le_max_right N k) hn
    have hN_le : N ≤ n := le_trans (le_max_left N k) hn
    have hdeq : n + 1 = (k + 1) + (n - k) := by omega
    obtain ⟨φ, hφ, heq⟩ := hchain_le (k + 1) (n - k)
    have hid : idx n = (chain (k + 1)).1 (φ n) := by
      change (chain (n + 1)).1 n = _
      rw [hdeq, heq]
      rfl
    rw [hid]
    exact hN (φ n) (le_trans hN_le (hφ.id_le n))
  -- For EVERY x ∈ α, fun n => f (idx n) x is Cauchy in the compact (hence complete) set S!
  have hcauchy : ∀ x : α, CauchySeq (fun n => f (idx n) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (K + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨k, hxk⟩ : ∃ k, dist x (q k) < δ := by
      have hm := Metric.mem_closure_iff.mp (hq_dense x) δ hδ
      obtain ⟨y, ⟨k, rfl⟩, hy⟩ := hm
      exact ⟨k, hy⟩
    obtain ⟨y, _, hlim⟩ := hconv_q k
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hKδ : K * dist x (q k) < ε / 4 := by
      calc K * dist x (q k) ≤ K * δ := mul_le_mul_of_nonneg_left hxk.le hK
        _ < (K + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one K) hδ
        _ = ε / 4 := by
            dsimp [δ]
            have hKp : (K + 1 : ℝ) ≠ 0 := by linarith
            field_simp [hKp]
    calc dist (f (idx m) x) (f (idx n) x)
        ≤ dist (f (idx m) x) (f (idx m) (q k)) + dist (f (idx m) (q k)) (f (idx n) x) :=
          dist_triangle _ _ _
      _ ≤ dist (f (idx m) x) (f (idx m) (q k)) +
            (dist (f (idx m) (q k)) y + dist y (f (idx n) (q k)) +
              dist (f (idx n) (q k)) (f (idx n) x)) := by
          gcongr
          calc dist (f (idx m) (q k)) (f (idx n) x)
              ≤ dist (f (idx m) (q k)) (f (idx n) (q k)) + dist (f (idx n) (q k)) (f (idx n) x) :=
                dist_triangle _ _ _
            _ ≤ (dist (f (idx m) (q k)) y + dist y (f (idx n) (q k))) +
                dist (f (idx n) (q k)) (f (idx n) x) := by gcongr; exact dist_triangle _ _ _
      _ < ε / 4 + (ε / 4 + ε / 4 + ε / 4) := by
          have h1 := (hf (idx m) x (q k)).trans_lt hKδ
          have h2 := hN m hm
          have h3 : dist y (f (idx n) (q k)) < ε / 4 := by rw [dist_comm]; exact hN n hn
          have h4 : dist (f (idx n) (q k)) (f (idx n) x) < ε / 4 := by
            rw [dist_comm]; exact (hf (idx n) x (q k)).trans_lt hKδ
          linarith
      _ = ε := by ring
  have hlim_all : ∀ x : α, ∃ y ∈ S, Tendsto (fun n => f (idx n) x) atTop (𝓝 y) := by
    intro x
    exact hS.isComplete (Filter.map (fun n => f (idx n) x) atTop) (hcauchy x)
      (Filter.le_principal_iff.mpr
        (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => hfS (idx n) x)))
  let g : α → M := fun x => Classical.choose (hlim_all x)
  have hgS : ∀ x, g x ∈ S := fun x => (Classical.choose_spec (hlim_all x)).1
  have hg_conv : ∀ x, Tendsto (fun n => f (idx n) x) atTop (𝓝 (g x)) :=
    fun x => (Classical.choose_spec (hlim_all x)).2
  have hg_lip : ∀ x y, dist (g x) (g y) ≤ K * dist x y := by
    intro x y
    exact le_of_tendsto_of_tendsto' ((hg_conv x).dist (hg_conv y)) tendsto_const_nhds
      (fun n => hf (idx n) x y)
  have hunif : TendstoUniformly (f ∘ idx) g atTop :=
    tendstoUniformly_of_lipschitz_of_dense hK (fun n => hf (idx n)) hg_lip
      dense_univ (fun x _ => hg_conv x)
  exact ⟨idx, g, hidx_strict, hgS, hg_lip, hunif⟩

/-- If minimizing curves `γ n` with converging endpoints stay eventually inside a compact set `S`,
then they admit a uniformly convergent subsequence whose limit is minimizing. -/
lemma exists_subseq_minimizing_of_compact
    {γ : ℕ → Interval → M} {p q : M}
    (hmin : ∀ n, minimizing (γ n leftEnd) (γ n rightEnd) (γ n))
    (hp : Tendsto (fun n => γ n leftEnd) atTop (𝓝 p))
    (hq : Tendsto (fun n => γ n rightEnd) atTop (𝓝 q))
    {S : Set M} (hS : IsCompact S)
    (hstay : ∃ N : ℕ, ∀ n ≥ N, ∀ t : Interval, γ n t ∈ S) :
    ∃ (indices : ℕ → ℕ) (limit : Interval → M), StrictMono indices ∧
      minimizing p q limit ∧ TendstoUniformly (γ ∘ indices) limit atTop := by
  obtain ⟨N₀, hN₀⟩ := hstay
  have hdist_lim : Tendsto (fun n => dist (γ n leftEnd) (γ n rightEnd)) atTop (𝓝 (dist p q)) :=
    hp.dist hq
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdist_lim 1 zero_lt_one
  let N := max N₀ N₁
  let K : ℝ := dist p q + 1
  have hK : 0 ≤ K := by linarith [dist_nonneg (x := p) (y := q)]
  let f : ℕ → Interval → M := fun n => γ (n + N)
  have hf_lip : ∀ n (s t : Interval), dist (f n s) (f n t) ≤ K * dist s t := by
    intro n s t
    rw [(hmin (n + N)).2.2 s t, mul_comm]
    have hn1 : N₁ ≤ n + N := by omega
    have hlt := hN₁ (n + N) hn1
    rw [Real.dist_eq] at hlt
    have hle : dist (γ (n + N) leftEnd) (γ (n + N) rightEnd) ≤ K := by
      dsimp [K]; linarith [(abs_lt.mp hlt).2]
    exact mul_le_mul_of_nonneg_right hle dist_nonneg
  have hfS : ∀ n t, f n t ∈ S := fun n t => hN₀ (n + N) (by omega) t
  obtain ⟨idx0, lim, hidx0, _, _, hunif⟩ :=
    exists_subseq_tendstoUniformly_of_compact hK hf_lip hS hfS
  let idx : ℕ → ℕ := fun n => idx0 n + N
  have hidx_strict : StrictMono idx := fun a b hab => Nat.add_lt_add_right (hidx0 hab) N
  have hcomp : γ ∘ idx = f ∘ idx0 := rfl
  have hpt : ∀ t : Interval, Tendsto (fun n => γ (idx n) t) atTop (𝓝 (lim t)) := fun t => by
    rw [show (fun n => γ (idx n) t) = (fun n => (f ∘ idx0) n t) from rfl]
    exact hunif.tendsto_at t
  have hlim0 : lim leftEnd = p :=
    tendsto_nhds_unique (hpt leftEnd) (hp.comp hidx_strict.tendsto_atTop)
  have hlim1 : lim rightEnd = q :=
    tendsto_nhds_unique (hpt rightEnd) (hq.comp hidx_strict.tendsto_atTop)
  have hlim_dist : ∀ s t : Interval, dist (lim s) (lim t) = dist (s : ℝ) (t : ℝ) * dist p q := by
    intro s t
    have h1 : Tendsto (fun n => dist (γ (idx n) s) (γ (idx n) t)) atTop
        (𝓝 (dist (lim s) (lim t))) := (hpt s).dist (hpt t)
    have h2 : Tendsto (fun n => dist (s : ℝ) (t : ℝ) *
        dist (γ (idx n) leftEnd) (γ (idx n) rightEnd))
        atTop (𝓝 (dist (s : ℝ) (t : ℝ) * dist p q)) :=
      (hdist_lim.comp hidx_strict.tendsto_atTop).const_mul _
    have heq : (fun n => dist (γ (idx n) s) (γ (idx n) t)) =
        (fun n => dist (s : ℝ) (t : ℝ) * dist (γ (idx n) leftEnd) (γ (idx n) rightEnd)) := by
      ext n; exact (hmin (idx n)).2.2 s t
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  exact ⟨idx, lim, hidx_strict, ⟨hlim0, hlim1, hlim_dist⟩, by rwa [hcomp]⟩

end ArzelaAscoli

section Part2Reduction

variable {M : Type*} [MetricSpace M]

/-- Local non-branching of same-speed minimizing curves: if two minimizing curves starting at `p`
with equal positive length agree up to an interior parameter `t₀ ∈ (0, 1)`, they agree slightly
beyond `t₀`. -/
def LocalNonBranching (M : Type*) [MetricSpace M] : Prop :=
  ∀ (p q₁ q₂ : M) (γ₁ γ₂ : Interval → M),
    0 < dist p q₁ → dist p q₁ = dist p q₂ →
    minimizing p q₁ γ₁ → minimizing p q₂ γ₂ →
    ∀ t₀ : Interval, (0 : ℝ) < t₀ → (t₀ : ℝ) < 1 →
    (∀ s : Interval, (s : ℝ) ≤ t₀ → γ₁ s = γ₂ s) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Interval, (s : ℝ) ≤ (t₀ : ℝ) + δ → γ₁ s = γ₂ s

/-- Compact tube around the image of a continuous curve `σ : Interval → M` in a locally compact
metric space. -/
private lemma exists_compact_tube [LocallyCompactSpace M] {σ : Interval → M}
    (hσ : Continuous σ) :
    ∃ (W : Set M) (r : ℝ), IsCompact W ∧ 0 < r ∧
      ∀ (y : M) (t : Interval), dist y (σ t) < r → y ∈ W := by
  classical
  have hcomp : IsCompact (Set.range σ) := isCompact_range hσ
  have hloc : ∀ x ∈ Set.range σ, ∃ (K : Set M) (rx : ℝ),
      IsCompact K ∧ 0 < rx ∧ Metric.ball x (2 * rx) ⊆ K := by
    intro x _
    obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨R, hRpos, hRsub⟩ := Metric.mem_nhds_iff.mp hKnhds
    refine ⟨K, R / 2, hKcomp, half_pos hRpos, ?_⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hRsub
  choose K rx hKcomp hrxpos hKsub using hloc
  have hcov : Set.range σ ⊆ ⋃ x : Set.range σ, Metric.ball x.1 (rx x.1 x.2) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hrxpos y hy)⟩
  obtain ⟨F, hFcov⟩ := hcomp.elim_finite_subcover
    (fun x : Set.range σ => Metric.ball x.1 (rx x.1 x.2))
    (fun x => Metric.isOpen_ball) hcov
  have hFne : F.Nonempty := by
    by_contra hFempty
    rw [Finset.not_nonempty_iff_eq_empty] at hFempty
    have hmem : σ leftEnd ∈ Set.range σ := Set.mem_range_self leftEnd
    have := hFcov hmem
    simp [hFempty] at this
  let W : Set M := ⋃ x ∈ F, K x.1 x.2
  have hWcomp : IsCompact W := F.isCompact_biUnion (fun x _ => hKcomp x.1 x.2)
  let r : ℝ := F.inf' hFne (fun x => rx x.1 x.2)
  have hrpos : 0 < r := (Finset.lt_inf'_iff hFne).mpr (fun x _ => hrxpos x.1 x.2)
  refine ⟨W, r, hWcomp, hrpos, ?_⟩
  intro y t hyt
  have hmem : σ t ∈ ⋃ x ∈ F, Metric.ball x.1 (rx x.1 x.2) := hFcov (Set.mem_range_self t)
  obtain ⟨x, hxF, hxball⟩ := Set.mem_iUnion₂.mp hmem
  rw [Metric.mem_ball] at hxball
  have hrle : r ≤ rx x.1 x.2 := Finset.inf'_le (fun x : Set.range σ => rx x.1 x.2) hxF
  have hyball : y ∈ Metric.ball x.1 (2 * rx x.1 x.2) := by
    rw [Metric.mem_ball]
    calc dist y x.1 ≤ dist y (σ t) + dist (σ t) x.1 := dist_triangle _ _ _
      _ < r + rx x.1 x.2 := add_lt_add hyt hxball
      _ ≤ 2 * rx x.1 x.2 := by linarith
  exact Set.mem_biUnion hxF (hKsub x.1 x.2 hyball)

/-- Main Part 2 Metric Reduction: any locally compact geodesically convex metric space with
local non-branching satisfies `minimalLimitProperty`. -/
theorem minimalLimitProperty_of_geodesicallyConvex_of_localNonBranching
    [LocallyCompactSpace M]
    (hconv : geodesicallyConvex M) (hnb : LocalNonBranching M) :
    minimalLimitProperty M := by
  classical
  intro γ p q hmin hp hq
  -- Case 1: p = q is immediate (all curves shrink uniformly to p)
  by_cases hpq : p = q
  · subst hpq
    refine ⟨id, fun _ => p, strictMono_id, ?_, ?_⟩
    · refine ⟨rfl, rfl, fun s t => by simp⟩
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hp.dist hq) (ε / 2) (half_pos hε)
      rw [Filter.eventually_atTop]
      refine ⟨max N₁ N₂, fun n hn t => ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hd1 : dist (γ n leftEnd) p < ε / 2 := hN₁ n hn1
      have hd2 : dist (γ n leftEnd) (γ n rightEnd) < ε / 2 := by
        simpa [dist_self] using hN₂ n hn2
      have hdt : dist (γ n leftEnd) (γ n t) ≤ dist (γ n leftEnd) (γ n rightEnd) := by
        rw [(hmin n).2.2 leftEnd t, Real.dist_eq]
        have habs : |(0 : ℝ) - (t : ℝ)| ≤ 1 := by
          rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]; exact t.2.2
        calc |(0 : ℝ) - (t : ℝ)| * dist (γ n leftEnd) (γ n rightEnd)
            ≤ 1 * dist (γ n leftEnd) (γ n rightEnd) :=
              mul_le_mul_of_nonneg_right habs dist_nonneg
          _ = dist (γ n leftEnd) (γ n rightEnd) := one_mul _
      calc dist p (γ n t)
          ≤ dist p (γ n leftEnd) + dist (γ n leftEnd) (γ n t) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm p]; linarith
        _ = ε := add_halves ε
  -- Case 2: p ≠ q, so L := dist p q > 0
  have hLpos : 0 < dist p q := dist_pos.mpr hpq
  let L : ℝ := dist p q
  have hdist_lim : Tendsto (fun n => dist (γ n leftEnd) (γ n rightEnd)) atTop (𝓝 L) := hp.dist hq
  -- Shift by N₀ so f n = γ (n + N₀) is uniformly K-Lipschitz (K = L + 1)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdist_lim 1 zero_lt_one
  let K : ℝ := L + 1
  have hKpos : 0 < K := by dsimp [K]; linarith
  let f : ℕ → Interval → M := fun n => γ (n + N₀)
  have hf_min : ∀ n, minimizing (f n leftEnd) (f n rightEnd) (f n) := fun n => hmin (n + N₀)
  have hf_p : Tendsto (fun n => f n leftEnd) atTop (𝓝 p) :=
    hp.comp (tendsto_add_atTop_nat N₀)
  have hf_q : Tendsto (fun n => f n rightEnd) atTop (𝓝 q) :=
    hq.comp (tendsto_add_atTop_nat N₀)
  have hf_dist : Tendsto (fun n => dist (f n leftEnd) (f n rightEnd)) atTop (𝓝 L) :=
    hf_p.dist hf_q
  have hf_lip : ∀ n (s t : Interval), dist (f n s) (f n t) ≤ K * dist s t := by
    intro n s t
    rw [(hf_min n).2.2 s t, mul_comm]
    have hlt := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    rw [Real.dist_eq] at hlt
    have hle : dist (f n leftEnd) (f n rightEnd) ≤ K := by
      dsimp [K, f]; linarith [(abs_lt.mp hlt).2]
    exact mul_le_mul_of_nonneg_right hle dist_nonneg
  -- Step 1: Compact neighborhood of p -> extract subsequence converging uniformly on [0, ε]
  obtain ⟨Sp, hSp_comp, hSp_nhds⟩ := exists_compact_mem_nhds p
  obtain ⟨rp, hrp_pos, hrp_sub⟩ := Metric.mem_nhds_iff.mp hSp_nhds
  let ε : ℝ := min (1 / 2) (rp / (3 * K))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hKε : K * ε ≤ rp / 3 := by
    have h1 : ε ≤ rp / (3 * K) := min_le_right _ _
    calc K * ε ≤ K * (rp / (3 * K)) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = rp / 3 := by field_simp [hKpos.ne']
  obtain ⟨Np, hNp⟩ := Metric.tendsto_atTop.mp hf_p (rp / 2) (half_pos hrp_pos)
  have : Nonempty (Set.Icc (0 : ℝ) ε) := ⟨⟨0, le_rfl, hε0.le⟩⟩
  let g_init : ℕ → Set.Icc (0 : ℝ) ε → M :=
    fun n t => f (n + Np) ⟨t.1, t.2.1, t.2.2.trans hε1.le⟩
  have hg_init_lip : ∀ n (s t : Set.Icc (0 : ℝ) ε), dist (g_init n s) (g_init n t) ≤ K * dist s t :=
    fun n s t => hf_lip (n + Np) _ _
  have hg_init_mem : ∀ n (t : Set.Icc (0 : ℝ) ε), g_init n t ∈ Sp := by
    intro n t
    apply hrp_sub
    rw [Metric.mem_ball]
    have h1 : dist (f (n + Np) ⟨t.1, t.2.1, t.2.2.trans hε1.le⟩) (f (n + Np) leftEnd) ≤ K * ε := by
      calc dist (f (n + Np) ⟨t.1, t.2.1, t.2.2.trans hε1.le⟩) (f (n + Np) leftEnd)
          ≤ K * dist (⟨t.1, t.2.1, t.2.2.trans hε1.le⟩ : Interval) leftEnd := hf_lip (n + Np) _ _
        _ = K * t.1 := by
            change K * dist t.1 (0 : ℝ) = K * t.1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
        _ ≤ K * ε := mul_le_mul_of_nonneg_left t.2.2 hKpos.le
    have h2 : dist (f (n + Np) leftEnd) p < rp / 2 := hNp (n + Np) (Nat.le_add_left Np n)
    calc dist (g_init n t) p
        ≤ dist (g_init n t) (f (n + Np) leftEnd) + dist (f (n + Np) leftEnd) p :=
          dist_triangle _ _ _
      _ < rp / 3 + rp / 2 := by linarith
      _ < rp := by linarith
  obtain ⟨idx₀, g₀, hidx₀, _, _, hg₀_unif⟩ :=
    exists_subseq_tendstoUniformly_of_compact hKpos.le hg_init_lip hSp_comp hg_init_mem
  let idx₁ : ℕ → ℕ := fun n => idx₀ n + Np
  have hidx₁ : StrictMono idx₁ := fun a b hab => Nat.add_lt_add_right (hidx₀ hab) Np
  have hg₀_pt : ∀ t : Set.Icc (0 : ℝ) ε,
      Tendsto (fun n => f (idx₁ n) ⟨t.1, t.2.1, t.2.2.trans hε1.le⟩) atTop (𝓝 (g₀ t)) :=
    fun t => hg₀_unif.tendsto_at t
  have hg₀_0 : g₀ ⟨0, le_rfl, hε0.le⟩ = p :=
    tendsto_nhds_unique (hg₀_pt ⟨0, le_rfl, hε0.le⟩) (hf_p.comp hidx₁.tendsto_atTop)
  have hg₀_dist : ∀ s t : Set.Icc (0 : ℝ) ε, dist (g₀ s) (g₀ t) = |(s : ℝ) - (t : ℝ)| * L := by
    intro s t
    have h1 := (hg₀_pt s).dist (hg₀_pt t)
    have h2 := (hf_dist.comp hidx₁.tendsto_atTop).const_mul |(s : ℝ) - (t : ℝ)|
    have heq : (fun n => dist (f (idx₁ n) ⟨s.1, s.2.1, s.2.2.trans hε1.le⟩)
        (f (idx₁ n) ⟨t.1, t.2.1, t.2.2.trans hε1.le⟩)) =
        (fun n => |(s : ℝ) - (t : ℝ)| * dist (f (idx₁ n) leftEnd) (f (idx₁ n) rightEnd)) := by
      ext n; exact minimizing_dist_eq (hf_min (idx₁ n)) _ _
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hg₀_q : dist (g₀ ⟨ε, hε0.le, le_rfl⟩) q = (1 - ε) * L := by
    have h1 : Tendsto (fun n => dist (f (idx₁ n) ⟨ε, hε0.le, hε1.le⟩) (f (idx₁ n) rightEnd))
        atTop (𝓝 (dist (g₀ ⟨ε, hε0.le, le_rfl⟩) q)) :=
      (hg₀_pt ⟨ε, hε0.le, le_rfl⟩).dist (hf_q.comp hidx₁.tendsto_atTop)
    have h2 : Tendsto (fun n => (1 - ε) * dist (f (idx₁ n) leftEnd) (f (idx₁ n) rightEnd))
        atTop (𝓝 ((1 - ε) * L)) :=
      (hf_dist.comp hidx₁.tendsto_atTop).const_mul (1 - ε)
    have heq : (fun n => dist (f (idx₁ n) ⟨ε, hε0.le, hε1.le⟩) (f (idx₁ n) rightEnd)) =
        (fun n => (1 - ε) * dist (f (idx₁ n) leftEnd) (f (idx₁ n) rightEnd)) := by
      ext n
      rw [minimizing_dist_eq (hf_min (idx₁ n))]
      change |ε - 1| * _ = _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hε1.le)]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  -- Step 2: Concatenate g₀ with a minimizing curve η from g₀ ε to q -> global minimizer σ
  obtain ⟨η, hη⟩ := hconv (g₀ ⟨ε, hε0.le, le_rfl⟩) q
  obtain ⟨σ, hσ, hσ_eq⟩ := exists_minimizing_concat hε0 hε1 hg₀_0 rfl hg₀_dist hη hg₀_q
  -- Step 3: Prove f ∘ idx₁ converges uniformly to σ on ALL of Interval!
  have h_unif_all : TendstoUniformly (f ∘ idx₁) σ atTop := by
    by_contra hnot
    obtain ⟨W, r, hWcomp, hrpos, hWtube⟩ := exists_compact_tube (minimizing_continuous hσ)
    rw [Metric.tendstoUniformly_iff] at hnot
    push Not at hnot
    obtain ⟨δ₁, hδ₁pos, hfreq⟩ := hnot
    let δ : ℝ := min δ₁ (r / 2)
    have hδpos : 0 < δ := lt_min hδ₁pos (half_pos hrpos)
    have hδ_le_r2 : δ ≤ r / 2 := min_le_right _ _
    -- Build a subsequence φ and points u k where dist (σ (u k)) (f (idx₁ (φ k)) (u k)) ≥ δ
    have hex_next : ∀ m : ℕ, ∃ n ≥ m, ∃ t : Interval, δ ≤ dist (σ t) (f (idx₁ n) t) := by
      intro m
      rw [Filter.frequently_atTop] at hfreq
      obtain ⟨n, hnm, t, ht⟩ := hfreq m
      exact ⟨n, hnm, t, le_trans (min_le_left _ _) ht⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex_next 0))
      (fun _ prev => Classical.choose (hex_next (prev + 1)))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (Classical.choose_spec (hex_next (φ k + 1))).1
    have hφ_bad : ∀ k, ∃ t : Interval, δ ≤ dist (σ t) (f (idx₁ (φ k)) t) := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hex_next 0)).2
      | succ k => exact (Classical.choose_spec (hex_next (φ k + 1))).2
    -- Since f (idx₁ (φ k)) → σ uniformly on [0, ε], after some K₀ every t ≤ ε has dist < δ / 2
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hφ_strict.tendsto_atTop.eventually
        (Metric.tendstoUniformly_iff.mp hg₀_unif (δ / 2) (half_pos hδpos)))
    -- For k ≥ K₀, let s k be the FIRST hitting time in Interval where dist (σ t) (f₂ k t) ≥ δ
    let f₂ : ℕ → Interval → M := fun k => f (idx₁ (φ (k + K₀)))
    have hf₂_small : ∀ k (t : Interval), (t : ℝ) ≤ ε → dist (σ t) (f₂ k t) < δ / 2 := by
      intro k t ht
      rw [hσ_eq t ht]
      exact hK₀ (k + K₀) (Nat.le_add_left K₀ k) ⟨t.1, t.2.1, ht⟩
    have hf₂_bad : ∀ k, ∃ t : Interval, δ ≤ dist (σ t) (f₂ k t) := fun k => hφ_bad (k + K₀)
    have hs_ex : ∀ k, ∃ s : Interval, ε ≤ (s : ℝ) ∧ dist (σ s) (f₂ k s) = δ ∧
        ∀ t : Interval, (t : ℝ) ≤ s → dist (σ t) (f₂ k t) ≤ δ := by
      intro k
      let h : Interval → ℝ := fun t => dist (σ t) (f₂ k t)
      have hh_cont : Continuous h := (minimizing_continuous hσ).dist
        (minimizing_continuous (hf_min (idx₁ (φ (k + K₀)))))
      let A : Set ℝ := { x : ℝ | ∃ hx : x ∈ Interval, δ ≤ h ⟨x, hx⟩ }
      have hA_ne : A.Nonempty := by
        obtain ⟨t, ht⟩ := hf₂_bad k; exact ⟨t.1, t.2, ht⟩
      have hA_lb : ∀ x ∈ A, ε ≤ x := by
        intro x ⟨hx, hδx⟩
        by_contra hlt
        have h1 := hf₂_small k ⟨x, hx⟩ (not_le.mp hlt).le
        linarith
      have hA_closed : IsClosed A := by
        have hcompA : IsCompact (Subtype.val '' { t : Interval | δ ≤ h t }) :=
          (isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hh_cont)
            (Set.subset_univ _)).image continuous_subtype_val
        have heqA : A = Subtype.val '' { t : Interval | δ ≤ h t } := by
          ext x; constructor
          · rintro ⟨hx, hδx⟩; exact ⟨⟨x, hx⟩, hδx, rfl⟩
          · rintro ⟨t, hδt, rfl⟩; exact ⟨t.2, hδt⟩
        rw [heqA]
        exact hcompA.isClosed
      let s0 : ℝ := sInf A
      have hs0_mem : s0 ∈ A := hA_closed.csInf_mem hA_ne ⟨ε, hA_lb⟩
      obtain ⟨hs0_I, hs0_ge_δ⟩ := hs0_mem
      have hs0_ge_ε : ε ≤ s0 := hA_lb s0 ⟨hs0_I, hs0_ge_δ⟩
      have hlt_lt : ∀ t : Interval, (t : ℝ) < s0 → h t < δ := by
        intro t ht
        by_contra hge
        have hmem : (t : ℝ) ∈ A := ⟨t.2, not_lt.mp hge⟩
        exact not_le.mpr ht (csInf_le ⟨ε, hA_lb⟩ hmem)
      have hs0_le_δ : h ⟨s0, hs0_I⟩ ≤ δ := by
        -- Approach s0 from below via x_n = s0 - s0 / (n + 2) ∈ [0, s0)
        have hs0_pos : 0 < s0 := lt_of_lt_of_le hε0 hs0_ge_ε
        let u : ℕ → Interval := fun n => ⟨s0 * (1 - 1 / ((n : ℝ) + 2)), by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hinv0 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
          have hinv1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          constructor
          · exact mul_nonneg hs0_pos.le (sub_nonneg.mpr hinv1)
          · calc s0 * (1 - 1 / ((n : ℝ) + 2)) ≤ s0 * 1 :=
                mul_le_mul_of_nonneg_left (by linarith) hs0_pos.le
              _ ≤ 1 := by rw [mul_one]; exact hs0_I.2⟩
        have hu_lt : ∀ n, (u n : ℝ) < s0 := by
          intro n
          have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
          change s0 * (1 - 1 / ((n : ℝ) + 2)) < s0
          nlinarith
        have hu_tend : Tendsto u atTop (𝓝 ⟨s0, hs0_I⟩) := by
          rw [tendsto_subtype_rng]
          have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            exact ht.congr fun n => by
              simp only [Function.comp_apply]
              push_cast
              ring
          have h1 : Tendsto (fun n : ℕ => s0 * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (s0 * (1 - 0))) :=
            (tendsto_const_nhds.sub hinv).const_mul s0
          simpa [u] using h1
        exact le_of_tendsto (hh_cont.continuousAt.tendsto.comp hu_tend)
          (Filter.Eventually.of_forall fun n => (hlt_lt (u n) (hu_lt n)).le)
      refine ⟨⟨s0, hs0_I⟩, hs0_ge_ε, le_antisymm hs0_le_δ hs0_ge_δ, fun t ht => ?_⟩
      rcases lt_or_eq_of_le ht with hlt | heq
      · exact (hlt_lt t hlt).le
      · have hteq : t = ⟨s0, hs0_I⟩ := Subtype.ext heq
        rw [hteq]; exact hs0_le_δ
    choose s hs_ge_ε hs_eq_δ hs_le_δ using hs_ex
    -- Extract convergent subsequence s (ψ k) → s* ∈ Interval
    obtain ⟨sstar, hsstar_mem, ψ, hψ_strict, hs_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (s k))
    have hsstar_ge_ε : ε ≤ (sstar : ℝ) :=
      ge_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp hs_tend)
        (Filter.Eventually.of_forall fun k => hs_ge_ε (ψ k))
    -- For sufficiently large k, f₂ (ψ k) maps [0, s*] into the compact tube W!
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp
      (continuous_subtype_val.continuousAt.tendsto.comp hs_tend) (r / (8 * K)) (by positivity)
    let f₃ : ℕ → Interval → M := fun k => f₂ (ψ (k + K₁))
    have : Nonempty (Set.Icc (0 : ℝ) sstar) := ⟨⟨0, le_rfl, sstar.2.1⟩⟩
    let g_mid : ℕ → Set.Icc (0 : ℝ) sstar → M :=
      fun k t => f₃ k ⟨t.1, t.2.1, t.2.2.trans sstar.2.2⟩
    have hg_mid_lip : ∀ k (u v : Set.Icc (0 : ℝ) sstar),
        dist (g_mid k u) (g_mid k v) ≤ K * dist u v :=
      fun k u v => hf_lip _ _ _
    have hg_mid_mem : ∀ k (t : Set.Icc (0 : ℝ) sstar), g_mid k t ∈ W := by
      intro k t
      let tI : Interval := ⟨t.1, t.2.1, t.2.2.trans sstar.2.2⟩
      apply hWtube _ tI
      let sk : Interval := s (ψ (k + K₁))
      by_cases hle : (tI : ℝ) ≤ sk
      · have h1 := hs_le_δ (ψ (k + K₁)) tI hle
        rw [dist_comm] at h1
        linarith
      · have hgt : (sk : ℝ) < tI := not_le.mp hle
        have hsk_close : |(sk : ℝ) - (sstar : ℝ)| < r / (8 * K) := by
          simpa [Real.dist_eq] using hK₁ (k + K₁) (Nat.le_add_left K₁ k)
        have hdiff_lt : (tI : ℝ) - (sk : ℝ) < r / (8 * K) := by
          have h1 : (tI : ℝ) - (sk : ℝ) ≤ (sstar : ℝ) - (sk : ℝ) := by
            have : (tI : ℝ) ≤ sstar := t.2.2; linarith
          have h2 : (sstar : ℝ) - (sk : ℝ) ≤ |(sk : ℝ) - (sstar : ℝ)| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have h1 : dist (f₃ k tI) (f₃ k sk) ≤ K * ((tI : ℝ) - (sk : ℝ)) := by
          have hlip := hf_lip (idx₁ (φ (ψ (k + K₁) + K₀))) tI sk
          change dist (f₃ k tI) (f₃ k sk) ≤ K * dist (tI : ℝ) (sk : ℝ) at hlip
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hlip
          exact hlip
        have h2 : dist (f₃ k sk) (σ sk) = δ := by
          rw [dist_comm]; exact hs_eq_δ (ψ (k + K₁))
        have h3 : dist (σ sk) (σ tI) ≤ K * ((tI : ℝ) - (sk : ℝ)) := by
          rw [minimizing_dist_eq hσ, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
          have hLK : L ≤ K := by dsimp [K]; linarith
          calc ((tI : ℝ) - (sk : ℝ)) * L ≤ ((tI : ℝ) - (sk : ℝ)) * K :=
                mul_le_mul_of_nonneg_left hLK (sub_nonneg.mpr hgt.le)
            _ = K * ((tI : ℝ) - (sk : ℝ)) := mul_comm _ _
        have hKmul : K * ((tI : ℝ) - (sk : ℝ)) < r / 8 := by
          calc K * ((tI : ℝ) - (sk : ℝ)) < K * (r / (8 * K)) :=
                mul_lt_mul_of_pos_left hdiff_lt hKpos
            _ = r / 8 := by field_simp [hKpos.ne']
        calc dist (f₃ k tI) (σ tI)
            ≤ dist (f₃ k tI) (f₃ k sk) + dist (f₃ k sk) (σ tI) := dist_triangle _ _ _
          _ ≤ dist (f₃ k tI) (f₃ k sk) + (dist (f₃ k sk) (σ sk) + dist (σ sk) (σ tI)) := by
              gcongr; exact dist_triangle _ _ _
          _ < r / 8 + (r / 2 + r / 8) := by linarith
          _ < r := by linarith
    -- Apply Arzelà-Ascoli on [0, s*] to obtain limit curve τ
    obtain ⟨ρ, τ, hρ_strict, _, _, hτ_unif⟩ :=
      exists_subseq_tendstoUniformly_of_compact hKpos.le hg_mid_lip hWcomp hg_mid_mem
    let idx₄ : ℕ → ℕ := fun k => idx₁ (φ (ψ (ρ k + K₁) + K₀))
    have hidx₄ : StrictMono idx₄ := fun a b hab =>
      hidx₁ (hφ_strict
        (Nat.add_lt_add_right (hψ_strict (Nat.add_lt_add_right (hρ_strict hab) K₁)) K₀))
    have hτ_pt : ∀ t : Set.Icc (0 : ℝ) sstar,
        Tendsto (fun k => f (idx₄ k) ⟨t.1, t.2.1, t.2.2.trans sstar.2.2⟩) atTop (𝓝 (τ t)) :=
      fun t => hτ_unif.tendsto_at t
    -- Show dist (σ s*) (τ s*) = δ
    have hdist_sstar : dist (σ sstar) (τ ⟨sstar, sstar.2.1, le_rfl⟩) = δ := by
      let sk : ℕ → Interval := fun k => s (ψ (ρ k + K₁))
      have hρ_shift : StrictMono (fun k => ρ k + K₁) := fun a b hab =>
        Nat.add_lt_add_right (hρ_strict hab) K₁
      have hsk_tend : Tendsto sk atTop (𝓝 sstar) := hs_tend.comp hρ_shift.tendsto_atTop
      have hσ_sk : Tendsto (fun k => σ (sk k)) atTop (𝓝 (σ sstar)) :=
        (minimizing_continuous hσ).continuousAt.tendsto.comp hsk_tend
      have hf_sk : Tendsto (fun k => f (idx₄ k) (sk k)) atTop
          (𝓝 (τ ⟨sstar, sstar.2.1, le_rfl⟩)) := by
        rw [Metric.tendsto_atTop]
        intro η' hη'
        obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (hτ_pt ⟨sstar, sstar.2.1, le_rfl⟩)
          (η' / 2) (half_pos hη')
        obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hsk_tend (η' / (2 * K)) (by positivity)
        refine ⟨max M₁ M₂, fun k hk => ?_⟩
        have h1 : dist (f (idx₄ k) (sk k)) (f (idx₄ k) sstar) < η' / 2 := by
          have hlip := hf_lip (idx₄ k) (sk k) sstar
          have hlt := hM₂ k (le_trans (le_max_right _ _) hk)
          calc dist (f (idx₄ k) (sk k)) (f (idx₄ k) sstar)
              ≤ K * dist (sk k) sstar := hlip
            _ < K * (η' / (2 * K)) := mul_lt_mul_of_pos_left hlt hKpos
            _ = η' / 2 := by field_simp [hKpos.ne']
        have h2 : dist (f (idx₄ k) sstar) (τ ⟨sstar, sstar.2.1, le_rfl⟩) < η' / 2 :=
          hM₁ k (le_trans (le_max_left _ _) hk)
        calc dist (f (idx₄ k) (sk k)) (τ ⟨sstar, sstar.2.1, le_rfl⟩)
            ≤ dist (f (idx₄ k) (sk k)) (f (idx₄ k) sstar) +
              dist (f (idx₄ k) sstar) (τ ⟨sstar, sstar.2.1, le_rfl⟩) := dist_triangle _ _ _
          _ < η' / 2 + η' / 2 := add_lt_add h1 h2
          _ = η' := add_halves η'
      have hlim := hσ_sk.dist hf_sk
      have heq : (fun k => dist (σ (sk k)) (f (idx₄ k) (sk k))) = fun _ => δ := by
        ext k; exact hs_eq_δ (ψ (ρ k + K₁))
      rw [heq] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    -- Deduce s* < 1 (if s* = 1, then τ 1 = q = σ 1, contradicting δ > 0)
    have hsstar_lt1 : (sstar : ℝ) < 1 := by
      by_contra hge1
      have hs1 : sstar = rightEnd := Subtype.ext (le_antisymm sstar.2.2 (not_lt.mp hge1))
      have hτ1 : τ ⟨sstar, sstar.2.1, le_rfl⟩ = q := by
        have h1 := hτ_pt ⟨sstar, sstar.2.1, le_rfl⟩
        have h2 := hf_q.comp hidx₄.tendsto_atTop
        have heq : (⟨sstar.1, sstar.2.1, le_rfl.trans sstar.2.2⟩ : Interval) = rightEnd := hs1
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      have hσ1 : σ sstar = q := by rw [hs1]; exact hσ.2.1
      rw [hσ1, hτ1, dist_self] at hdist_sstar
      linarith
    have hsstar_pos : 0 < (sstar : ℝ) := lt_of_lt_of_le hε0 hsstar_ge_ε
    -- Extend τ to a global minimizing curve τ_ext from p to q
    have hτ0 : τ ⟨0, le_rfl, hsstar_pos.le⟩ = p :=
      tendsto_nhds_unique (hτ_pt ⟨0, le_rfl, hsstar_pos.le⟩) (hf_p.comp hidx₄.tendsto_atTop)
    have hτ_dist : ∀ u v : Set.Icc (0 : ℝ) sstar, dist (τ u) (τ v) = |(u : ℝ) - (v : ℝ)| * L := by
      intro u v
      have h1 := (hτ_pt u).dist (hτ_pt v)
      have h2 := (hf_dist.comp hidx₄.tendsto_atTop).const_mul |(u : ℝ) - (v : ℝ)|
      have heq : (fun k => dist (f (idx₄ k) ⟨u.1, u.2.1, u.2.2.trans sstar.2.2⟩)
          (f (idx₄ k) ⟨v.1, v.2.1, v.2.2.trans sstar.2.2⟩)) =
          (fun k => |(u : ℝ) - (v : ℝ)| * dist (f (idx₄ k) leftEnd) (f (idx₄ k) rightEnd)) := by
        ext k; exact minimizing_dist_eq (hf_min (idx₄ k)) _ _
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hτ_q : dist (τ ⟨sstar, hsstar_pos.le, le_rfl⟩) q = (1 - (sstar : ℝ)) * L := by
      have h1 : Tendsto (fun k => dist (f (idx₄ k) sstar) (f (idx₄ k) rightEnd))
          atTop (𝓝 (dist (τ ⟨sstar, hsstar_pos.le, le_rfl⟩) q)) :=
        (hτ_pt ⟨sstar, hsstar_pos.le, le_rfl⟩).dist (hf_q.comp hidx₄.tendsto_atTop)
      have h2 : Tendsto (fun k => (1 - (sstar : ℝ)) *
          dist (f (idx₄ k) leftEnd) (f (idx₄ k) rightEnd))
          atTop (𝓝 ((1 - (sstar : ℝ)) * L)) :=
        (hf_dist.comp hidx₄.tendsto_atTop).const_mul (1 - (sstar : ℝ))
      have heq : (fun k => dist (f (idx₄ k) sstar) (f (idx₄ k) rightEnd)) =
          (fun k => (1 - (sstar : ℝ)) * dist (f (idx₄ k) leftEnd) (f (idx₄ k) rightEnd)) := by
        ext k
        rw [minimizing_dist_eq (hf_min (idx₄ k))]
        change |(sstar : ℝ) - 1| * _ = _
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr sstar.2.2)]
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    obtain ⟨η₂, hη₂⟩ := hconv (τ ⟨sstar, hsstar_pos.le, le_rfl⟩) q
    obtain ⟨τ_ext, hτ_ext, hτ_ext_eq⟩ :=
      exists_minimizing_concat hsstar_pos hsstar_lt1 hτ0 rfl hτ_dist hη₂ hτ_q
    -- Both σ and τ_ext agree on [0, ε] but disagree at s* ∈ [ε, 1) -> contradict LocalNonBranching!
    have h_agree_ε : ∀ t : Interval, (t : ℝ) ≤ ε → σ t = τ_ext t := by
      intro t ht
      rw [hσ_eq t ht, hτ_ext_eq t (ht.trans hsstar_ge_ε)]
      have hsub_idx : StrictMono (fun k => φ (ψ (ρ k + K₁) + K₀)) := fun a b hab =>
        hφ_strict (Nat.add_lt_add_right (hψ_strict (Nat.add_lt_add_right (hρ_strict hab) K₁)) K₀)
      have h1 := (hg₀_pt ⟨t.1, t.2.1, ht⟩).comp hsub_idx.tendsto_atTop
      have h2 := hτ_pt ⟨t.1, t.2.1, ht.trans hsstar_ge_ε⟩
      exact tendsto_nhds_unique h1 h2
    have h_ne_sstar : σ sstar ≠ τ_ext sstar := by
      intro heq
      rw [hτ_ext_eq sstar le_rfl] at heq
      rw [heq, dist_self] at hdist_sstar
      linarith
    let E : Set ℝ := { x : ℝ | ∃ _ : x ∈ Interval, ∀ u : Interval, (u : ℝ) ≤ x → σ u = τ_ext u }
    have hE_ne : E.Nonempty := ⟨ε, ⟨hε0.le, hε1.le⟩, h_agree_ε⟩
    have hE_ub : ∀ x ∈ E, x ≤ (sstar : ℝ) := by
      intro x ⟨_, hx⟩
      by_contra hlt
      exact h_ne_sstar (hx sstar (not_le.mp hlt).le)
    let t₀ : ℝ := sSup E
    have ht₀_ge_ε : ε ≤ t₀ := le_csSup ⟨sstar, hE_ub⟩ ⟨⟨hε0.le, hε1.le⟩, h_agree_ε⟩
    have ht₀_le_sstar : t₀ ≤ (sstar : ℝ) := csSup_le hE_ne hE_ub
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hε0 ht₀_ge_ε
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt ht₀_le_sstar hsstar_lt1
    let t₀I : Interval := ⟨t₀, ht₀_pos.le, ht₀_lt1.le⟩
    have h_agree_t₀ : ∀ u : Interval, (u : ℝ) ≤ t₀I → σ u = τ_ext u := by
      intro u hu
      rcases lt_or_eq_of_le hu with hlt | heq
      · obtain ⟨x, hxE, hux⟩ := exists_lt_of_lt_csSup hE_ne hlt
        exact hxE.2 u hux.le
      · -- u = t₀I: approximate from below by u_n < t₀
        let v : ℕ → Interval := fun n => ⟨t₀ * (1 - 1 / ((n : ℝ) + 2)), by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hinv1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          constructor
          · exact mul_nonneg ht₀_pos.le (sub_nonneg.mpr hinv1)
          · have hinv0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
            calc t₀ * (1 - 1 / ((n : ℝ) + 2)) ≤ t₀ * 1 :=
                mul_le_mul_of_nonneg_left (by linarith) ht₀_pos.le
              _ ≤ 1 := by rw [mul_one]; exact ht₀_lt1.le⟩
        have hv_lt : ∀ n, (v n : ℝ) < t₀ := by
          intro n
          have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
          change t₀ * (1 - 1 / ((n : ℝ) + 2)) < t₀
          nlinarith
        have hv_eq : ∀ n, σ (v n) = τ_ext (v n) := by
          intro n
          obtain ⟨x, hxE, hvx⟩ := exists_lt_of_lt_csSup hE_ne (hv_lt n)
          exact hxE.2 (v n) hvx.le
        have hv_tend : Tendsto v atTop (𝓝 u) := by
          rw [tendsto_subtype_rng, heq]
          have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            exact ht.congr fun n => by
              simp only [Function.comp_apply]
              push_cast
              ring
          have h1 : Tendsto (fun n : ℕ => t₀ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (t₀ * (1 - 0))) :=
            (tendsto_const_nhds.sub hinv).const_mul t₀
          simpa [v] using h1
        have hσ_v : Tendsto (fun n => σ (v n)) atTop (𝓝 (σ u)) :=
          (minimizing_continuous hσ).continuousAt.tendsto.comp hv_tend
        have hτ_v : Tendsto (fun n => τ_ext (v n)) atTop (𝓝 (τ_ext u)) :=
          (minimizing_continuous hτ_ext).continuousAt.tendsto.comp hv_tend
        simp_rw [hv_eq] at hσ_v
        exact tendsto_nhds_unique hσ_v hτ_v
    obtain ⟨δ', hδ'pos, h_agree_more⟩ :=
      hnb p q q σ τ_ext hLpos rfl hσ hτ_ext t₀I ht₀_pos ht₀_lt1 h_agree_t₀
    let t₁ : ℝ := min 1 (t₀ + δ')
    have ht₁_mem : t₁ ∈ E := ⟨⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩,
      fun u hu => h_agree_more u (hu.trans (min_le_right _ _))⟩
    have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
    exact not_le.mpr ht₀_lt_t₁ (le_csSup ⟨sstar, hE_ub⟩ ht₁_mem)
  -- Final assembly: shift indices by N₀ to return a subsequence of γ!
  refine ⟨fun n => idx₁ n + N₀, σ, fun a b hab => Nat.add_lt_add_right (hidx₁ hab) N₀, hσ, ?_⟩
  exact h_unif_all

end Part2Reduction

end OMA.P_mo_386537

/-!
# Section 2: Single-Chart Smooth Planar Counterexample (Part 1 of `mo-386537`)

We construct a 2-dimensional connected, second-countable smooth Riemannian manifold `CatenoidPlane`
(topologically and smoothly `Coord 2 = ℝ²`, with Riemannian metric
`ds² = 4 e^{4u} du² + 4 e^{2u} dy²`, which is the pullback of the half-plane catenoid metric
`ds² = 4 x² (dx² + dy²)` under `(u, y) ↦ (e^u, y)`) and prove:
1. `hasSmoothRiemannianStructure 2 CatenoidPlane`,
2. `¬ geodesicallyConvex CatenoidPlane` (no minimizing curve joins `(0, 0)` to `(0, 16)`),
3. `minimalLimitProperty CatenoidPlane` (every sequence of minimizing curves with converging
   endpoints stays in a compact box and hence admits a uniformly convergent subsequence).
-/

namespace OMA.P_mo_386537

open Filter Topology Set Metric MeasureTheory Manifold Bundle
open OMA.S_mo_386537
open scoped Manifold ContDiff Topology ENNReal

/-- Shortcut normed instances for nested multilinear operators on `Coord d`,
definitionally equal to `ContinuousLinearMap.toNormedAddCommGroup` / `.toNormedSpace`
so typeclass synthesis resolves at default `maxSynthPendingDepth`. -/
noncomputable instance instNACGLin (d : ℕ) : NormedAddCommGroup (Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable instance instNSLin (d : ℕ) : NormedSpace ℝ (Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable instance instNACGBilin (d : ℕ) :
    NormedAddCommGroup (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable instance instNSBilin (d : ℕ) :
    NormedSpace ℝ (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable instance instNACGTrilin (d : ℕ) :
    NormedAddCommGroup (Coord d →L[ℝ] Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable instance instNSTrilin (d : ℕ) :
    NormedSpace ℝ (Coord d →L[ℝ] Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

section CatenoidManifold

/-- The underlying manifold for Part 1: `ℝ²` (`Coord 2`), carrying a smooth conformal catenoid
Riemannian metric `ds² = 4 e^{4u} du² + 4 e^{2u} dy²`. -/
def CatenoidPlane : Type := Coord 2

namespace CatenoidPlane

/-- View a point of `CatenoidPlane` as an element of `Coord 2`. -/
def toCoord (p : CatenoidPlane) : Coord 2 := p

/-- View an element of `Coord 2` as a point of `CatenoidPlane`. -/
def ofCoord (p : Coord 2) : CatenoidPlane := p

/-- Construct a point `(u, y)` in `CatenoidPlane`. -/
noncomputable def mkPt (u y : ℝ) : CatenoidPlane :=
  ofCoord (WithLp.toLp 2 ![u, y])

/-- First coordinate `u`. -/
noncomputable def uCoord (p : CatenoidPlane) : ℝ := p.toCoord 0

/-- Second coordinate `y`. -/
noncomputable def yCoord (p : CatenoidPlane) : ℝ := p.toCoord 1

/-- Positive radial coordinate `x = e^u > 0`. -/
noncomputable def xCoord (p : CatenoidPlane) : ℝ := Real.exp (uCoord p)

lemma xCoord_pos (p : CatenoidPlane) : 0 < xCoord p := Real.exp_pos _

@[simp] lemma uCoord_mkPt (u y : ℝ) : uCoord (mkPt u y) = u := rfl
@[simp] lemma yCoord_mkPt (u y : ℝ) : yCoord (mkPt u y) = y := rfl
@[simp] lemma xCoord_mkPt (u y : ℝ) : xCoord (mkPt u y) = Real.exp u := rfl

lemma ext_coords {p q : CatenoidPlane} (hu : uCoord p = uCoord q) (hy : yCoord p = yCoord q) :
    p = q := by
  have h : p.toCoord = q.toCoord := by
    ext i
    fin_cases i
    · exact hu
    · exact hy
  exact h

instance : TopologicalSpace CatenoidPlane := inferInstanceAs (TopologicalSpace (Coord 2))
instance : ChartedSpace (Coord 2) CatenoidPlane := chartedSpaceSelf (Coord 2)
instance : IsManifold 𝓘(ℝ, Coord 2) ∞ CatenoidPlane :=
  inferInstanceAs (IsManifold 𝓘(ℝ, Coord 2) ∞ (Coord 2))
instance : ConnectedSpace CatenoidPlane := inferInstanceAs (ConnectedSpace (Coord 2))
instance : SecondCountableTopology CatenoidPlane :=
  inferInstanceAs (SecondCountableTopology (Coord 2))
instance : T3Space CatenoidPlane := inferInstanceAs (T3Space (Coord 2))

/-- Coordinate projections on `Coord 2`. -/
noncomputable def proj0 : Coord 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
noncomputable def proj1 : Coord 2 →L[ℝ] ℝ := EuclideanSpace.proj 1

/-- Constant bilinear forms `v₀ w₀` and `v₁ w₁` on `Coord 2`. -/
noncomputable def bil0 : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ := proj0.smulRight proj0
noncomputable def bil1 : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ := proj1.smulRight proj1

@[simp] lemma bil0_apply (v w : Coord 2) : bil0 v w = v 0 * w 0 := by
  simp [bil0, proj0, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

@[simp] lemma bil1_apply (v w : Coord 2) : bil1 v w = v 1 * w 1 := by
  simp [bil1, proj1, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- The bilinear metric tensor at `p = (u, y)`: `4 e^{4u} v₀ w₀ + 4 e^{2u} v₁ w₁`. -/
noncomputable def metricTensor (p : CatenoidPlane) : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ :=
  (4 * Real.exp (4 * uCoord p)) • bil0 + (4 * Real.exp (2 * uCoord p)) • bil1

lemma metricTensor_apply (p : CatenoidPlane) (v w : Coord 2) :
    metricTensor p v w =
      4 * Real.exp (4 * uCoord p) * (v 0 * w 0) + 4 * Real.exp (2 * uCoord p) * (v 1 * w 1) := by
  simp [metricTensor, smul_eq_mul]

/-- `metricTensor p` typed directly on `TangentSpace 𝓘(ℝ, Coord 2) p` so fiber-bundle
elaboration sees the exact `TangentSpace` instances without unfolding. -/
noncomputable def metricTensorTangent (p : CatenoidPlane) :
    TangentSpace 𝓘(ℝ, Coord 2) p →L[ℝ] TangentSpace 𝓘(ℝ, Coord 2) p →L[ℝ] ℝ :=
  metricTensor p

/-- The smooth Riemannian metric on `CatenoidPlane`. -/
noncomputable def catenoidMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Coord 2) ∞ (Coord 2)
      (fun x : CatenoidPlane => TangentSpace 𝓘(ℝ, Coord 2) x) where
  inner p := metricTensorTangent p
  symm p v w := by
    let v' : Coord 2 := v
    let w' : Coord 2 := w
    change metricTensor p v' w' = metricTensor p w' v'
    simp only [metricTensor_apply]
    ring
  pos p v hv := by
    let v' : Coord 2 := v
    change 0 < metricTensor p v' v'
    rw [metricTensor_apply]
    have h0 : 0 < 4 * Real.exp (4 * uCoord p) := by positivity
    have h1 : 0 < 4 * Real.exp (2 * uCoord p) := by positivity
    have hne : v' 0 ≠ 0 ∨ v' 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      change v' = 0
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with hne0 | hne1
    · have hp0 : 0 < v' 0 * v' 0 := mul_self_pos.mpr hne0
      have hn1 : 0 ≤ v' 1 * v' 1 := mul_self_nonneg _
      nlinarith
    · have hn0 : 0 ≤ v' 0 * v' 0 := mul_self_nonneg _
      have hp1 : 0 < v' 1 * v' 1 := mul_self_pos.mpr hne1
      nlinarith
  isVonNBounded p := by
    change Bornology.IsVonNBounded ℝ {v : Coord 2 | metricTensor p v v < 1}
    let m : ℝ := min (4 * Real.exp (4 * uCoord p)) (4 * Real.exp (2 * uCoord p))
    have hm : 0 < m := lt_min (by positivity) (by positivity)
    have hsub : {v : Coord 2 | metricTensor p v v < 1} ⊆
        Metric.ball (0 : Coord 2) (1 / Real.sqrt m) := by
      intro v hv
      simp only [Set.mem_ofPred_eq, metricTensor_apply] at hv
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      have hm0 : m ≤ 4 * Real.exp (4 * uCoord p) := min_le_left _ _
      have hm1 : m ≤ 4 * Real.exp (2 * uCoord p) := min_le_right _ _
      have hle : m * ‖v‖ ^ 2 < 1 := by
        rw [hsq]
        have h0s : 0 ≤ v 0 * v 0 := mul_self_nonneg _
        have h1s : 0 ≤ v 1 * v 1 := mul_self_nonneg _
        nlinarith [sq (v 0), sq (v 1)]
      have hnorm_sq : ‖v‖ ^ 2 < (1 / Real.sqrt m) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hm.le]
        exact (lt_div_iff₀ hm).mpr (by linarith)
      have hpos_r : 0 < 1 / Real.sqrt m := by positivity
      nlinarith [norm_nonneg v]
    exact (NormedSpace.isVonNBounded_ball ℝ (Coord 2) (1 / Real.sqrt m)).subset hsub
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    have hcd : ContDiff ℝ ∞ (fun q : Coord 2 =>
        (4 * Real.exp (4 * proj0 q)) • bil0 + (4 * Real.exp (2 * proj0 q)) • bil1) := by
      have h1 : ContDiff ℝ ∞ (fun q : Coord 2 => 4 * Real.exp (4 * proj0 q)) := by fun_prop
      have h2 : ContDiff ℝ ∞ (fun q : Coord 2 => 4 * Real.exp (2 * proj0 q)) := by fun_prop
      exact (h1.smul contDiff_const).add (h2.smul contDiff_const)
    have hcmd : ContMDiffAt 𝓘(ℝ, Coord 2) 𝓘(ℝ, Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ) ∞
        (fun q : CatenoidPlane =>
          (4 * Real.exp (4 * proj0 q.toCoord)) • bil0 +
            (4 * Real.exp (2 * proj0 q.toCoord)) • bil1) p := hcd.contMDiff.contMDiffAt
    have htriv : (fun x : CatenoidPlane =>
        (trivializationAt (Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ)
          (fun x : CatenoidPlane =>
            TangentSpace 𝓘(ℝ, Coord 2) x →L[ℝ] TangentSpace 𝓘(ℝ, Coord 2) x →L[ℝ] ℝ) p
          ⟨x, metricTensorTangent x⟩).2) =
        fun q : CatenoidPlane =>
          (4 * Real.exp (4 * proj0 q.toCoord)) • bil0 +
            (4 * Real.exp (2 * proj0 q.toCoord)) • bil1 := by
      funext q
      ext v w
      change ContinuousLinearMap.inCoordinates (Coord 2) (TangentSpace 𝓘(ℝ, Coord 2))
          (Coord 2 →L[ℝ] ℝ) (fun x : CatenoidPlane => TangentSpace 𝓘(ℝ, Coord 2) x →L[ℝ] ℝ)
          p q p q (metricTensorTangent q) v w = _
      have hbase : q ∈ (trivializationAt (Coord 2) (TangentSpace 𝓘(ℝ, Coord 2)) p).baseSet :=
        mem_univ q
      rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : CatenoidPlane => ℝ)
        hbase hbase (mem_univ q)]
      have hsymm : ∀ u : Coord 2,
          (trivializationAt (Coord 2) (TangentSpace 𝓘(ℝ, Coord 2)) p).symm q u =
            (u : TangentSpace 𝓘(ℝ, Coord 2) q) := by
        intro u
        rw [← Trivialization.symmL_apply (R := ℝ) _ hbase,
          TangentBundle.symmL_trivializationAt_eq_core (mem_univ q)]
        change (tangentBundleCore 𝓘(ℝ, Coord 2) (Coord 2)).coordChange
          (achart (Coord 2) p.toCoord) (achart (Coord 2) q.toCoord) q.toCoord u = u
        rw [TangentBundle.coordChange_model_space]
        rfl
      have hbaseR : q ∈ (trivializationAt ℝ (fun _ : CatenoidPlane => ℝ) p).baseSet := mem_univ q
      rw [hsymm v, hsymm w, Trivialization.linearMapAt_apply, if_pos hbaseR]
      change metricTensor q v w = _
      simp [metricTensor, uCoord, toCoord, proj0]
    exact hcmd.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun htriv))

noncomputable instance instRiemannianBundle :
    RiemannianBundle (fun x : CatenoidPlane => TangentSpace 𝓘(ℝ, Coord 2) x) :=
  ⟨catenoidMetric.toRiemannianMetric⟩

instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (Coord 2)
      (fun x : CatenoidPlane => TangentSpace 𝓘(ℝ, Coord 2) x) :=
  ⟨catenoidMetric.toContinuousRiemannianMetric.inner,
    catenoidMetric.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩

/-- Exact formula for the Riemannian norm of a tangent vector at `p`. -/
lemma tangent_norm_eq (p : CatenoidPlane) (v : TangentSpace 𝓘(ℝ, Coord 2) p) (v' : Coord 2)
    (hv : (let w : Coord 2 := v; w) = v') :
    ‖v‖ = Real.sqrt ((2 * Real.exp (2 * uCoord p) * v' 0) ^ 2 +
      (2 * Real.exp (uCoord p) * v' 1) ^ 2) := by
  rw [norm_eq_sqrt_real_inner]
  change Real.sqrt (metricTensor p (let w : Coord 2 := v; w) (let w : Coord 2 := v; w)) = _
  rw [hv, metricTensor_apply]
  congr 1
  have h4 : Real.exp (2 * uCoord p) ^ 2 = Real.exp (4 * uCoord p) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (uCoord p) ^ 2 = Real.exp (2 * uCoord p) := by
    rw [sq, ← Real.exp_add]; ring_nf
  linear_combination
    -4 * (v' 0) ^ 2 * h4 - 4 * (v' 1) ^ 2 * h2

/-- Pointwise catenoid speed of a curve `γ : ℝ → CatenoidPlane` at `t`. -/
noncomputable def catenoidSpeed (γ : ℝ → CatenoidPlane) (t : ℝ) : ℝ :=
  Real.sqrt ((2 * Real.exp (2 * uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t) ^ 2 +
    (2 * Real.exp (uCoord (γ t)) * deriv (fun s => yCoord (γ s)) t) ^ 2)

lemma catenoidSpeed_nonneg (γ : ℝ → CatenoidPlane) (t : ℝ) : 0 ≤ catenoidSpeed γ t :=
  Real.sqrt_nonneg _

/-- For a curve `γ : ℝ → CatenoidPlane`, `‖mfderiv% γ t 1‖` equals `catenoidSpeed γ t` wherever
`γ` is differentiable as a map `ℝ → Coord 2`. -/
lemma norm_mfderiv_eq_catenoidSpeed {γ : ℝ → CatenoidPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s => (γ s).toCoord) t) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 2) γ t 1‖ = catenoidSpeed γ t := by
  have hmf : (let v' : Coord 2 := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 2) γ t 1; v') =
      deriv (fun s => (γ s).toCoord) t := by
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 2) (fun s => (γ s).toCoord) t 1) = _
    rw [mfderiv_eq_fderiv]; rfl
  rw [tangent_norm_eq (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 2) γ t 1) _ hmf, catenoidSpeed]
  have h0 : (deriv (fun s => (γ s).toCoord) t) 0 = deriv (fun s => uCoord (γ s)) t := by
    have hd := (proj0.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
    simpa [proj0, uCoord, Function.comp_def] using hd.symm
  have h1 : (deriv (fun s => (γ s).toCoord) t) 1 = deriv (fun s => yCoord (γ s)) t := by
    have hd := (proj1.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
    simpa [proj1, yCoord, Function.comp_def] using hd.symm
  rw [h0, h1]

/-- For a `C^1` path `γ : ℝ → CatenoidPlane` on `[a, b]` (`a ≤ b`), `pathELength` equals
`ENNReal.ofReal (∫ t in a..b, catenoidSpeed γ t)`. -/
lemma pathELength_eq_ofReal_integral {γ : ℝ → CatenoidPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b)) :
    pathELength 𝓘(ℝ, Coord 2) γ a b = ENNReal.ofReal (∫ t in a..b, catenoidSpeed γ t) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont_deriv : ContinuousOn (derivWithin (fun s => (γ s).toCoord) (Icc a b)) (Icc a b) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  let speedWithin : ℝ → ℝ := fun t =>
    Real.sqrt ((2 * Real.exp (2 * uCoord (γ t)) *
        proj0 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t)) ^ 2 +
      (2 * Real.exp (uCoord (γ t)) *
        proj1 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t)) ^ 2)
  have hsw_cont : ContinuousOn speedWithin (Icc a b) := by
    have hu_cont : ContinuousOn (fun t => uCoord (γ t)) (Icc a b) :=
      proj0.continuous.comp_continuousOn hγ.continuousOn
    have h0 : ContinuousOn (fun t => proj0 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t))
        (Icc a b) := proj0.continuous.comp_continuousOn hcont_deriv
    have h1 : ContinuousOn (fun t => proj1 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t))
        (Icc a b) := proj1.continuous.comp_continuousOn hcont_deriv
    unfold speedWithin
    fun_prop
  have hsw_eq : EqOn speedWithin (catenoidSpeed γ) (Ioo a b) := by
    intro t ht
    have hdiff : DifferentiableAt ℝ (fun s => (γ s).toCoord) t :=
      (hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    have heq : derivWithin (fun s => (γ s).toCoord) (Icc a b) t =
        deriv (fun s => (γ s).toCoord) t :=
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    have h0 : proj0 (deriv (fun s => (γ s).toCoord) t) = deriv (fun s => uCoord (γ s)) t :=
      ((proj0.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv).symm
    have h1 : proj1 (deriv (fun s => (γ s).toCoord) t) = deriv (fun s => yCoord (γ s)) t :=
      ((proj1.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv).symm
    simp only [speedWithin, catenoidSpeed, heq, h0, h1]
  have hsw_int : IntegrableOn speedWithin (Ioo a b) volume :=
    (hsw_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsp_int : IntegrableOn (catenoidSpeed γ) (Ioo a b) volume :=
    hsw_int.congr_fun hsw_eq measurableSet_Ioo
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have hcongr_lin : ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 2) γ t 1‖ₑ =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (catenoidSpeed γ t) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    have hdiff : DifferentiableAt ℝ (fun s => (γ s).toCoord) t :=
      (hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
      norm_mfderiv_eq_catenoidSpeed hdiff]
  rw [hcongr_lin, ← ofReal_integral_eq_lintegral_ofReal hsp_int
    (ae_of_all _ fun t => catenoidSpeed_nonneg γ t)]
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc,
    ← restrict_Ioo_eq_restrict_Icc]

/-- Every pair of points in `CatenoidPlane` has finite Riemannian `edist`
(via the straight segment). -/
lemma riemannianEDist_ne_top (p q : CatenoidPlane) :
    riemannianEDist 𝓘(ℝ, Coord 2) p q ≠ ⊤ := by
  let γ : ℝ → CatenoidPlane := fun t =>
    ofCoord ((1 - t) • p.toCoord + t • q.toCoord)
  have hγ_cd : ContDiff ℝ ∞ (fun t => (γ t).toCoord) := by
    change ContDiff ℝ ∞ (fun t : ℝ => (1 - t) • p.toCoord + t • q.toCoord)
    fun_prop
  have hγ_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 2) 1 γ (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mpr ((hγ_cd.of_le (by simp)).contDiffOn)
  have hγ0 : γ 0 = p := by
    change (1 - (0 : ℝ)) • p.toCoord + (0 : ℝ) • q.toCoord = p.toCoord
    simp
  have hγ1 : γ 1 = q := by
    change (1 - (1 : ℝ)) • p.toCoord + (1 : ℝ) • q.toCoord = q.toCoord
    simp
  have hle : riemannianEDist 𝓘(ℝ, Coord 2) p q ≤ pathELength 𝓘(ℝ, Coord 2) γ 0 1 :=
    riemannianEDist_le_pathELength hγ_md hγ0 hγ1 zero_le_one
  rw [pathELength_eq_ofReal_integral zero_le_one (hγ_cd.of_le (by simp)).contDiffOn] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- The genuine `MetricSpace` structure on `CatenoidPlane` induced by its Riemannian distance,
preserving `instTopologicalSpace` definitionally! -/
noncomputable instance instMetricSpace : MetricSpace CatenoidPlane :=
  ((EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Coord 2) CatenoidPlane).toMetricSpace
    riemannianEDist_ne_top).replaceTopology rfl

instance instIsRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, Coord 2) CatenoidPlane :=
  ⟨fun _ _ => rfl⟩

lemma dist_eq_toReal_riemannianEDist (p q : CatenoidPlane) :
    dist p q = (riemannianEDist 𝓘(ℝ, Coord 2) p q).toReal := rfl

lemma hasSmoothRiemannianStructure_catenoid :
    hasSmoothRiemannianStructure 2 CatenoidPlane := by
  refine ⟨inferInstance, inferInstance, instRiemannianBundle, ?_, instIsRiemannianManifold⟩
  exact ⟨catenoidMetric.inner, catenoidMetric.contMDiff, fun _ _ _ => rfl⟩

lemma dist_le_integral_of_contDiffOn {γ : ℝ → CatenoidPlane} {p q : CatenoidPlane}
    {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b))
    (ha : γ a = p) (hb : γ b = q) :
    dist p q ≤ ∫ t in a..b, catenoidSpeed γ t := by
  have hmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 2) 1 γ (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mpr hγ
  have hle : riemannianEDist 𝓘(ℝ, Coord 2) p q ≤ pathELength 𝓘(ℝ, Coord 2) γ a b :=
    riemannianEDist_le_pathELength hmd ha hb hab
  rw [pathELength_eq_ofReal_integral hab hγ] at hle
  have hint_nn : 0 ≤ ∫ t in a..b, catenoidSpeed γ t :=
    intervalIntegral.integral_nonneg hab (fun t _ => catenoidSpeed_nonneg γ t)
  rw [dist_eq_toReal_riemannianEDist, ← ENNReal.toReal_ofReal hint_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Any real lower bound `c` holding for all `C^1` paths from `p` to `q` on `[0, 1]` bounds
`dist p q` from below. -/
lemma le_dist_of_forall_path {p q : CatenoidPlane} {c : ℝ}
    (h : ∀ γ : ℝ → CatenoidPlane,
      γ 0 = p → γ 1 = q → ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc 0 1) →
      c ≤ ∫ t in (0 : ℝ)..1, catenoidSpeed γ t) :
    c ≤ dist p q := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hdist_r, hr_c⟩ := exists_between hlt
  have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hdist_r
  have hedist_lt : riemannianEDist 𝓘(ℝ, Coord 2) p q < ENNReal.ofReal r := by
    rw [dist_eq_toReal_riemannianEDist] at hdist_r
    rw [← ENNReal.ofReal_toReal (riemannianEDist_ne_top p q)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hdist_r
  obtain ⟨γ, hγ0, hγ1, hγ_sm, hγ_len⟩ := exists_lt_of_riemannianEDist_lt hedist_lt
  have hγ_cd : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp hγ_sm
  rw [pathELength_eq_ofReal_integral zero_le_one hγ_cd] at hγ_len
  have hlen_lt : ∫ t in (0 : ℝ)..1, catenoidSpeed γ t < r :=
    (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hγ_len
  linarith [h γ hγ0 hγ1 hγ_cd]

/-! ### Elementary Upper Bounds on `dist` -/

lemma dist_mkPt_horizontal_le (u₁ u₂ y : ℝ) :
    dist (mkPt u₁ y) (mkPt u₂ y) ≤ |Real.exp (2 * u₂) - Real.exp (2 * u₁)| := by
  let γ : ℝ → CatenoidPlane := fun t => mkPt (u₁ + t * (u₂ - u₁)) y
  have hγ_cd : ContDiff ℝ ∞ (fun t => (γ t).toCoord) := by
    have heq : (fun t => (γ t).toCoord) =
        fun t => (1 - t) • (mkPt u₁ y).toCoord + t • (mkPt u₂ y).toCoord := by
      ext t i
      fin_cases i <;> simp [γ, mkPt, ofCoord, toCoord] <;> ring
    rw [heq]; fun_prop
  have hle := dist_le_integral_of_contDiffOn (p := mkPt u₁ y) (q := mkPt u₂ y) zero_le_one
    (hγ_cd.of_le (by simp)).contDiffOn (by simp [γ]) (by simp [γ])
  have hspeed : ∀ t : ℝ, catenoidSpeed γ t =
      2 * Real.exp (2 * (u₁ + t * (u₂ - u₁))) * |u₂ - u₁| := by
    intro t
    have hdu : deriv (fun s => uCoord (γ s)) t = u₂ - u₁ := by
      simp [γ, uCoord_mkPt]
    have hdy : deriv (fun s => yCoord (γ s)) t = 0 := by
      simp [γ, yCoord_mkPt]
    rw [catenoidSpeed, hdu, hdy]
    simp only [γ, uCoord_mkPt, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (show (0 : ℝ) < 2 * Real.exp (2 * (u₁ + t * (u₂ - u₁))) by positivity)]
  have hint : ∫ t in (0 : ℝ)..1, catenoidSpeed γ t = |Real.exp (2 * u₂) - Real.exp (2 * u₁)| := by
    simp_rw [hspeed]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.exp (2 * (u₁ + s * (u₂ - u₁))))
          (2 * Real.exp (2 * (u₁ + t * (u₂ - u₁))) * (u₂ - u₁)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => 2 * (u₁ + s * (u₂ - u₁))) (2 * (u₂ - u₁)) t := by
        have := (((hasDerivAt_id t).mul_const (u₂ - u₁)).const_add u₁).const_mul 2
        simpa using this
      convert h1.exp using 1; ring
    have hint_signed : ∫ t in (0 : ℝ)..1, 2 * Real.exp (2 * (u₁ + t * (u₂ - u₁))) * (u₂ - u₁) =
        Real.exp (2 * u₂) - Real.exp (2 * u₁) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
      · simp
      · apply Continuous.intervalIntegrable; fun_prop
    rcases le_total u₁ u₂ with h12 | h21
    · have hsub : 0 ≤ u₂ - u₁ := sub_nonneg.mpr h12
      have hexp : 0 ≤ Real.exp (2 * u₂) - Real.exp (2 * u₁) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
      simp only [abs_of_nonneg hsub, abs_of_nonneg hexp]
      exact hint_signed
    · have hsub : u₂ - u₁ ≤ 0 := sub_nonpos.mpr h21
      have hexp : Real.exp (2 * u₂) - Real.exp (2 * u₁) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
      rw [abs_of_nonpos hsub, abs_of_nonpos hexp]
      calc ∫ t in (0 : ℝ)..1, 2 * Real.exp (2 * (u₁ + t * (u₂ - u₁))) * -(u₂ - u₁)
          = -(∫ t in (0 : ℝ)..1, 2 * Real.exp (2 * (u₁ + t * (u₂ - u₁))) * (u₂ - u₁)) := by
            simp_rw [mul_neg, intervalIntegral.integral_neg]
        _ = -(Real.exp (2 * u₂) - Real.exp (2 * u₁)) := by rw [hint_signed]
  linarith

lemma dist_mkPt_vertical_le (u y₁ y₂ : ℝ) :
    dist (mkPt u y₁) (mkPt u y₂) ≤ 2 * Real.exp u * |y₂ - y₁| := by
  let γ : ℝ → CatenoidPlane := fun t => mkPt u (y₁ + t * (y₂ - y₁))
  have hγ_cd : ContDiff ℝ ∞ (fun t => (γ t).toCoord) := by
    have heq : (fun t => (γ t).toCoord) =
        fun t => (1 - t) • (mkPt u y₁).toCoord + t • (mkPt u y₂).toCoord := by
      ext t i
      fin_cases i <;> simp [γ, mkPt, ofCoord, toCoord] <;> ring
    rw [heq]; fun_prop
  have hle := dist_le_integral_of_contDiffOn (p := mkPt u y₁) (q := mkPt u y₂) zero_le_one
    (hγ_cd.of_le (by simp)).contDiffOn (by simp [γ]) (by simp [γ])
  have hspeed : ∀ t : ℝ, catenoidSpeed γ t = 2 * Real.exp u * |y₂ - y₁| := by
    intro t
    have hdu : deriv (fun s => uCoord (γ s)) t = 0 := by
      simp [γ, uCoord_mkPt]
    have hdy : deriv (fun s => yCoord (γ s)) t = y₂ - y₁ := by
      simp [γ, yCoord_mkPt]
    rw [catenoidSpeed, hdu, hdy]
    simp only [γ, uCoord_mkPt, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (show (0 : ℝ) < 2 * Real.exp u by positivity)]
  simp_rw [hspeed] at hle
  simpa using hle

/-- **Goldschmidt upper bound**: `dist p q ≤ x(p)² + x(q)²`. -/
lemma dist_le_goldschmidt (p q : CatenoidPlane) :
    dist p q ≤ (xCoord p) ^ 2 + (xCoord q) ^ 2 := by
  have hbound : ∀ u₀ : ℝ,
      dist p q ≤ |Real.exp (2 * u₀) - Real.exp (2 * uCoord p)| +
        2 * Real.exp u₀ * |yCoord q - yCoord p| +
        |Real.exp (2 * uCoord q) - Real.exp (2 * u₀)| := by
    intro u₀
    have hp : p = mkPt (uCoord p) (yCoord p) := ext_coords rfl rfl
    have hq : q = mkPt (uCoord q) (yCoord q) := ext_coords rfl rfl
    calc dist p q
        ≤ dist p (mkPt u₀ (yCoord p)) + dist (mkPt u₀ (yCoord p)) q := dist_triangle _ _ _
      _ ≤ dist p (mkPt u₀ (yCoord p)) +
            (dist (mkPt u₀ (yCoord p)) (mkPt u₀ (yCoord q)) +
             dist (mkPt u₀ (yCoord q)) q) := by gcongr; exact dist_triangle _ _ _
      _ ≤ |Real.exp (2 * u₀) - Real.exp (2 * uCoord p)| +
            (2 * Real.exp u₀ * |yCoord q - yCoord p| +
             |Real.exp (2 * uCoord q) - Real.exp (2 * u₀)|) := by
          gcongr
          · rw [hp]; exact dist_mkPt_horizontal_le _ _ _
          · exact dist_mkPt_vertical_le _ _ _
          · rw [hq]; exact dist_mkPt_horizontal_le _ _ _
      _ = _ := by ring
  -- Take u₀ = -n as n → ∞
  have hlim_exp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlim_exp2 : Tendsto (fun n : ℕ => Real.exp (2 * -(n : ℝ))) atTop (𝓝 0) := by
    have : (fun n : ℕ => Real.exp (2 * -(n : ℝ))) = fun n : ℕ => Real.exp (-(n : ℝ)) ^ 2 := by
      ext n; rw [sq, ← Real.exp_add]; ring_nf
    rw [this]
    simpa using hlim_exp.pow 2
  have hlim_rhs : Tendsto (fun n : ℕ =>
      |Real.exp (2 * -(n : ℝ)) - Real.exp (2 * uCoord p)| +
      2 * Real.exp (-(n : ℝ)) * |yCoord q - yCoord p| +
      |Real.exp (2 * uCoord q) - Real.exp (2 * -(n : ℝ))|)
      atTop (𝓝 (|0 - Real.exp (2 * uCoord p)| + 2 * 0 * |yCoord q - yCoord p| +
        |Real.exp (2 * uCoord q) - 0|)) := by
    exact (((hlim_exp2.sub tendsto_const_nhds).abs).add
      ((hlim_exp.const_mul 2).mul tendsto_const_nhds)).add
      ((tendsto_const_nhds.sub hlim_exp2).abs)
  have hle_lim : dist p q ≤ |0 - Real.exp (2 * uCoord p)| + 2 * 0 * |yCoord q - yCoord p| +
      |Real.exp (2 * uCoord q) - 0| :=
    ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall fun n => hbound (-(n : ℝ)))
  have hp2 : (xCoord p) ^ 2 = Real.exp (2 * uCoord p) := by
    rw [xCoord, sq, ← Real.exp_add]; ring_nf
  have hq2 : (xCoord q) ^ 2 = Real.exp (2 * uCoord q) := by
    rw [xCoord, sq, ← Real.exp_add]; ring_nf
  rw [zero_sub, abs_neg, abs_of_pos (Real.exp_pos _), sub_zero, abs_of_pos (Real.exp_pos _),
    mul_zero, zero_mul, add_zero, ← hp2, ← hq2] at hle_lim
  exact hle_lim

/-- **L-shaped upper bound**:
`dist p q ≤ |x(q)² - x(p)²| + 2 * min (x(p)) (x(q)) * |y(q) - y(p)|`. -/
lemma dist_le_L_shape (p q : CatenoidPlane) :
    dist p q ≤ |(xCoord q) ^ 2 - (xCoord p) ^ 2| +
      2 * min (xCoord p) (xCoord q) * |yCoord q - yCoord p| := by
  have hp : p = mkPt (uCoord p) (yCoord p) := ext_coords rfl rfl
  have hq : q = mkPt (uCoord q) (yCoord q) := ext_coords rfl rfl
  have hp2 : (xCoord p) ^ 2 = Real.exp (2 * uCoord p) := by
    rw [xCoord, sq, ← Real.exp_add]; ring_nf
  have hq2 : (xCoord q) ^ 2 = Real.exp (2 * uCoord q) := by
    rw [xCoord, sq, ← Real.exp_add]; ring_nf
  rw [hp2, hq2]
  rcases le_total (xCoord p) (xCoord q) with hpq | hqp
  · rw [min_eq_left hpq]
    calc dist p q
        ≤ dist p (mkPt (uCoord p) (yCoord q)) + dist (mkPt (uCoord p) (yCoord q)) q :=
          dist_triangle _ _ _
      _ ≤ 2 * Real.exp (uCoord p) * |yCoord q - yCoord p| +
            |Real.exp (2 * uCoord q) - Real.exp (2 * uCoord p)| := by
          gcongr
          · rw [hp]; exact dist_mkPt_vertical_le _ _ _
          · rw [hq]; exact dist_mkPt_horizontal_le _ _ _
      _ = _ := by rw [xCoord]; ring
  · rw [min_eq_right hqp]
    calc dist p q
        ≤ dist p (mkPt (uCoord q) (yCoord p)) + dist (mkPt (uCoord q) (yCoord p)) q :=
          dist_triangle _ _ _
      _ ≤ |Real.exp (2 * uCoord q) - Real.exp (2 * uCoord p)| +
            2 * Real.exp (uCoord q) * |yCoord q - yCoord p| := by
          gcongr
          · rw [hp]; exact dist_mkPt_horizontal_le _ _ _
          · rw [hq]; exact dist_mkPt_vertical_le _ _ _
      _ = _ := by rw [xCoord]

/-! ### Elementary Lower Bounds on Path Lengths and `dist` -/

/-- Helper: FTC lower bound for `∫ t in a..b, |deriv (f ∘ u) t|` on a `C^1` curve. -/
private lemma sub_le_integral_deriv_comp {γ : ℝ → CatenoidPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b))
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f') :
    |f (uCoord (γ b)) - f (uCoord (γ a))| ≤
      ∫ t in a..b, |f' (uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let u : ℝ → ℝ := fun s => uCoord (γ s)
  have hu_cd : ContDiffOn ℝ 1 u (Icc a b) :=
    proj0.contDiff.comp_contDiffOn hγ
  have hu_cont : ContinuousOn u (Icc a b) := hu_cd.continuousOn
  have hdu_within : ContinuousOn (derivWithin u (Icc a b)) (Icc a b) := by
    have := hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    exact this
  let g : ℝ → ℝ := fun t => f' (u t) * derivWithin u (Icc a b) t
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hf'_cont.comp_continuousOn hu_cont).mul hdu_within
  have hF : ∀ t ∈ Ioo a b, HasDerivAt (fun s => f (u s)) (g t) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ u t :=
      (hu_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    have h1 := (hf (u t)).comp t hdiff.hasDerivAt
    have heq : derivWithin u (Icc a b) t = deriv u t :=
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    simpa [g, heq, Function.comp_def] using h1
  have hftc : ∫ t in a..b, g t = f (u b) - f (u a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    · exact (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).comp_continuousOn hu_cont
    · exact hF
    · exact hg_cont.intervalIntegrable_of_Icc hab
  have habs_le : |∫ t in a..b, g t| ≤ ∫ t in a..b, |g t| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  rw [hftc] at habs_le
  have hcongr : ∫ t in a..b, |g t| = ∫ t in a..b, |f' (u t) * deriv u t| := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have heq : derivWithin u (Icc a b) t = deriv u t :=
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    simp [g, heq]
  linarith

/-- Helper: FTC lower bound for `|y(γ b) - y(γ a)| ≤ ∫ t in a..b, |y'(t)|`. -/
private lemma abs_sub_yCoord_le_integral {γ : ℝ → CatenoidPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b)) :
    |yCoord (γ b) - yCoord (γ a)| ≤ ∫ t in a..b, |deriv (fun s => yCoord (γ s)) t| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let y : ℝ → ℝ := fun s => yCoord (γ s)
  have hy_cd : ContDiffOn ℝ 1 y (Icc a b) := proj1.contDiff.comp_contDiffOn hγ
  have hdy_within : ContinuousOn (derivWithin y (Icc a b)) (Icc a b) :=
    hy_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hF : ∀ t ∈ Ioo a b, HasDerivAt y (derivWithin y (Icc a b) t) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ y t :=
      (hy_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hdiff.hasDerivAt
  have hftc : ∫ t in a..b, derivWithin y (Icc a b) t = y b - y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hy_cd.continuousOn hF
      (hdy_within.intervalIntegrable_of_Icc hab)
  have habs_le : |∫ t in a..b, derivWithin y (Icc a b) t| ≤
      ∫ t in a..b, |derivWithin y (Icc a b) t| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  rw [hftc] at habs_le
  have hcongr : ∫ t in a..b, |derivWithin y (Icc a b) t| = ∫ t in a..b, |deriv y t| := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  linarith

/-- Helper: `catenoidSpeed γ` is interval-integrable on `[a, b]` for `C^1` paths on `[a, b]`. -/
private lemma intervalIntegrable_catenoidSpeed {γ : ℝ → CatenoidPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b)) :
    IntervalIntegrable (catenoidSpeed γ) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have hcont_deriv : ContinuousOn (derivWithin (fun s => (γ s).toCoord) (Icc a b)) (Icc a b) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  let speedWithin : ℝ → ℝ := fun t =>
    Real.sqrt ((2 * Real.exp (2 * uCoord (γ t)) *
        proj0 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t)) ^ 2 +
      (2 * Real.exp (uCoord (γ t)) *
        proj1 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t)) ^ 2)
  have hsw_cont : ContinuousOn speedWithin (Icc a b) := by
    have hu_cont : ContinuousOn (fun t => uCoord (γ t)) (Icc a b) :=
      proj0.continuous.comp_continuousOn hγ.continuousOn
    have h0 : ContinuousOn (fun t => proj0 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t))
        (Icc a b) := proj0.continuous.comp_continuousOn hcont_deriv
    have h1 : ContinuousOn (fun t => proj1 (derivWithin (fun s => (γ s).toCoord) (Icc a b) t))
        (Icc a b) := proj1.continuous.comp_continuousOn hcont_deriv
    unfold speedWithin; fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine (hsw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro t ht
  have hdiff : DifferentiableAt ℝ (fun s => (γ s).toCoord) t :=
    (hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have heq : derivWithin (fun s => (γ s).toCoord) (Icc a b) t =
      deriv (fun s => (γ s).toCoord) t := derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have h0 : proj0 (deriv (fun s => (γ s).toCoord) t) = deriv (fun s => uCoord (γ s)) t :=
    ((proj0.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv).symm
  have h1 : proj1 (deriv (fun s => (γ s).toCoord) t) = deriv (fun s => yCoord (γ s)) t :=
    ((proj1.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv).symm
  simp only [speedWithin, catenoidSpeed, heq, h0, h1]

private lemma intervalIntegrable_abs_deriv_u {γ : ℝ → CatenoidPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b))
    {f' : ℝ → ℝ} (hf'_cont : Continuous f') :
    IntervalIntegrable (fun t => |f' (uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t|)
      volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  let u : ℝ → ℝ := fun s => uCoord (γ s)
  have hu_cd : ContDiffOn ℝ 1 u (Icc a b) := proj0.contDiff.comp_contDiffOn hγ
  have hg_cont : ContinuousOn (fun t => |f' (u t) * derivWithin u (Icc a b) t|) (Icc a b) :=
    ((hf'_cont.comp_continuousOn hu_cd.continuousOn).mul
      (hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)).abs
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro t ht
  simp [u, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private lemma intervalIntegrable_abs_deriv_y {γ : ℝ → CatenoidPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b)) :
    IntervalIntegrable (fun t => |deriv (fun s => yCoord (γ s)) t|) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  let y : ℝ → ℝ := fun s => yCoord (γ s)
  have hy_cd : ContDiffOn ℝ 1 y (Icc a b) := proj1.contDiff.comp_contDiffOn hγ
  have hg_cont : ContinuousOn (fun t => |derivWithin y (Icc a b) t|) (Icc a b) :=
    (hy_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).abs
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro t ht
  simp [y, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- **Radial lower bound on any subinterval**: `|x(γ b)² - x(γ a)²| ≤ ∫_a^b speed(γ)`. -/
lemma radial_lower_bound_sub {γ : ℝ → CatenoidPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b)) :
    |(xCoord (γ b)) ^ 2 - (xCoord (γ a)) ^ 2| ≤ ∫ t in a..b, catenoidSpeed γ t := by
  have hf : ∀ x : ℝ, HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * x)) x := fun x => by
    have h1 : HasDerivAt (fun s => 2 * s) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    convert h1.exp using 1; ring
  have h1 := sub_le_integral_deriv_comp hab hγ hf (by fun_prop)
  have h2 : ∫ t in a..b, |2 * Real.exp (2 * uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t| ≤
      ∫ t in a..b, catenoidSpeed γ t := by
    apply intervalIntegral.integral_mono_on hab
      (intervalIntegrable_abs_deriv_u hab hγ (f' := fun x => 2 * Real.exp (2 * x)) (by fun_prop))
      (intervalIntegrable_catenoidSpeed hab hγ)
    intro t _
    unfold catenoidSpeed
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith [sq_nonneg (2 * Real.exp (uCoord (γ t)) * deriv (fun s => yCoord (γ s)) t)]
  have hsq : ∀ p : CatenoidPlane, (xCoord p) ^ 2 = Real.exp (2 * uCoord p) := fun p => by
    rw [xCoord, sq, ← Real.exp_add]; ring_nf
  rw [hsq, hsq]
  linarith

/-- **Radial lower bound on `dist`**: `|x(q)² - x(p)²| ≤ dist p q`. -/
lemma abs_sub_sq_xCoord_le_dist (p q : CatenoidPlane) :
    |(xCoord q) ^ 2 - (xCoord p) ^ 2| ≤ dist p q := by
  apply le_dist_of_forall_path
  intro γ h0 h1 hcd
  rw [← h0, ← h1]
  exact radial_lower_bound_sub zero_le_one hcd

/-- **Pythagorean lower bound when `x(γ t) ≥ m₀` everywhere**:
`√((x(q)² - x(p)²)² + (2 m₀ |y(q) - y(p)|)²) ≤ ∫_0^1 speed(γ)`. -/
lemma pythagoras_lower_bound {γ : ℝ → CatenoidPlane}
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc 0 1))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hge : ∀ t ∈ Icc (0 : ℝ) 1, m₀ ≤ xCoord (γ t)) :
    Real.sqrt (((xCoord (γ 1)) ^ 2 - (xCoord (γ 0)) ^ 2) ^ 2 +
      (2 * m₀ * |yCoord (γ 1) - yCoord (γ 0)|) ^ 2) ≤
      ∫ t in (0 : ℝ)..1, catenoidSpeed γ t := by
  let A : ℝ := |(xCoord (γ 1)) ^ 2 - (xCoord (γ 0)) ^ 2|
  let B : ℝ := 2 * m₀ * |yCoord (γ 1) - yCoord (γ 0)|
  let R : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hReq : Real.sqrt (((xCoord (γ 1)) ^ 2 - (xCoord (γ 0)) ^ 2) ^ 2 +
      (2 * m₀ * |yCoord (γ 1) - yCoord (γ 0)|) ^ 2) = R := by
    simp [R, A, B, sq_abs]
  rw [hReq]
  by_cases hR0 : R = 0
  · rw [hR0]
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => catenoidSpeed_nonneg γ t)
  have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
  let a : ℝ := A / R
  let b : ℝ := B / R
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hRpos.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) hRpos.le
  have hab1 : a ^ 2 + b ^ 2 = 1 := by
    have hRsq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [a, b]
    rw [div_pow, div_pow, ← add_div, ← hRsq, div_self (pow_ne_zero 2 hRpos.ne')]
  have hf : ∀ x : ℝ, HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * x)) x := fun x => by
    have h1 : HasDerivAt (fun s => 2 * s) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    convert h1.exp using 1; ring
  have hA : A ≤ ∫ t in (0 : ℝ)..1,
      |2 * Real.exp (2 * uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t| := by
    have hsq : ∀ p : CatenoidPlane, (xCoord p) ^ 2 = Real.exp (2 * uCoord p) := fun p => by
      rw [xCoord, sq, ← Real.exp_add]; ring_nf
    dsimp [A]; rw [hsq, hsq]
    exact sub_le_integral_deriv_comp zero_le_one hγ hf (by fun_prop)
  have hB : B ≤ ∫ t in (0 : ℝ)..1, 2 * m₀ * |deriv (fun s => yCoord (γ s)) t| := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_yCoord_le_integral zero_le_one hγ) (by linarith)
  have hintA := intervalIntegrable_abs_deriv_u zero_le_one hγ (f' := fun x => 2 * Real.exp (2 * x))
    (by fun_prop)
  have hintB := (intervalIntegrable_abs_deriv_y zero_le_one hγ).const_mul (2 * m₀)
  have hR_eq : R = a * A + b * B := by
    have hRsq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [a, b]
    field_simp [hRpos.ne']
    linarith
  calc R = a * A + b * B := hR_eq
    _ ≤ a * (∫ t in (0 : ℝ)..1,
          |2 * Real.exp (2 * uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t|) +
        b * (∫ t in (0 : ℝ)..1, 2 * m₀ * |deriv (fun s => yCoord (γ s)) t|) := by
          gcongr
    _ = ∫ t in (0 : ℝ)..1,
          (a * |2 * Real.exp (2 * uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t| +
           b * (2 * m₀ * |deriv (fun s => yCoord (γ s)) t|)) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hintA.const_mul a) (hintB.const_mul b)]
    _ ≤ ∫ t in (0 : ℝ)..1, catenoidSpeed γ t := by
          apply intervalIntegral.integral_mono_on zero_le_one
            ((hintA.const_mul a).add (hintB.const_mul b))
            (intervalIntegrable_catenoidSpeed zero_le_one hγ)
          intro t ht
          unfold catenoidSpeed
          apply Real.le_sqrt_of_sq_le
          set X := |2 * Real.exp (2 * uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t|
          set Y := 2 * m₀ * |deriv (fun s => yCoord (γ t)) t|
          -- Wait: rewrite Y using actual deriv at t
          have hY_le : 2 * m₀ * |deriv (fun s => yCoord (γ s)) t| ≤
              |2 * Real.exp (uCoord (γ t)) * deriv (fun s => yCoord (γ s)) t| := by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.exp (uCoord (γ t)) by positivity)]
            have hm_le : m₀ ≤ Real.exp (uCoord (γ t)) := hge t ht
            exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          set Y' := |2 * Real.exp (uCoord (γ t)) * deriv (fun s => yCoord (γ s)) t|
          have hcs : (a * X + b * Y') ^ 2 ≤ (a ^ 2 + b ^ 2) * (X ^ 2 + Y' ^ 2) := by
            nlinarith [sq_nonneg (a * Y' - b * X)]
          have hmono : a * X + b * (2 * m₀ * |deriv (fun s => yCoord (γ s)) t|) ≤
              a * X + b * Y' := by gcongr
          have hnn : 0 ≤ a * X + b * (2 * m₀ * |deriv (fun s => yCoord (γ s)) t|) := by positivity
          have hsq_le : (a * X + b * (2 * m₀ * |deriv (fun s => yCoord (γ s)) t|)) ^ 2 ≤
              (a * X + b * Y') ^ 2 := by nlinarith
          have hXsq : X ^ 2 =
              (2 * Real.exp (2 * uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t) ^ 2 :=
            sq_abs _
          have hYsq : Y' ^ 2 =
              (2 * Real.exp (uCoord (γ t)) * deriv (fun s => yCoord (γ s)) t) ^ 2 :=
            sq_abs _
          rw [hab1, one_mul, hXsq, hYsq] at hcs
          linarith

/-- **Key 1-Line Calibration Inequality**: for any `u ≥ u_m` (i.e. `e^u ≥ m = e^{u_m}`),
`2 (e^{2u} - m²) |u'| + 2 m |y'| ≤ √((2 e^{2u} u')² + (2 e^u y')²)`. -/
lemma calibration_pointwise {u u_m du dy : ℝ} (hu : u_m ≤ u) :
    2 * (Real.exp (2 * u) - Real.exp (2 * u_m)) * |du| + 2 * Real.exp u_m * |dy| ≤
      Real.sqrt ((2 * Real.exp (2 * u) * du) ^ 2 + (2 * Real.exp u * dy) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  let c : ℝ := Real.exp u_m / Real.exp u
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := (div_le_one (Real.exp_pos u)).mpr (Real.exp_le_exp.mpr hu)
  have hA : 2 * (Real.exp (2 * u) - Real.exp (2 * u_m)) * |du| =
      (1 - c ^ 2) * (2 * Real.exp (2 * u) * |du|) := by
    dsimp [c]
    have he2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have hm2 : Real.exp (2 * u_m) = Real.exp u_m ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [he2, hm2]
    have hne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    field_simp [hne]
  have hB : 2 * Real.exp u_m * |dy| = c * (2 * Real.exp u * |dy|) := by
    dsimp [c]
    have hne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    field_simp [hne]
  rw [hA, hB]
  set A := 2 * Real.exp (2 * u) * |du|
  set B := 2 * Real.exp u * |dy|
  have hcs : ((1 - c ^ 2) * A + c * B) ^ 2 ≤ ((1 - c ^ 2) ^ 2 + c ^ 2) * (A ^ 2 + B ^ 2) := by
    nlinarith [sq_nonneg ((1 - c ^ 2) * B - c * A)]
  have hcoeff : (1 - c ^ 2) ^ 2 + c ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) (sub_nonneg.mpr (show c ^ 2 ≤ 1 by nlinarith))]
  have hAsq : A ^ 2 = (2 * Real.exp (2 * u) * du) ^ 2 := by
    dsimp [A]; rw [mul_pow, sq_abs, ← mul_pow]
  have hBsq : B ^ 2 = (2 * Real.exp u * dy) ^ 2 := by
    dsimp [B]; rw [mul_pow, sq_abs, ← mul_pow]
  rw [hAsq, hBsq] at hcs
  have hABnn : 0 ≤ (2 * Real.exp (2 * u) * du) ^ 2 + (2 * Real.exp u * dy) ^ 2 := by positivity
  nlinarith

/-- **Calibration lower bound on a `C^1` path**: if `m = e^{u_m}` is the minimum of `x(γ t)` on
`[0, 1]`, attained at `t_m ∈ [0, 1]`, then
`x(p)² + x(q)² + 2 m (|y(q) - y(p)| - m - 2 √m (√x(p) + √x(q))) ≤ ∫_0^1 speed(γ)`. -/
lemma calibration_lower_bound {γ : ℝ → CatenoidPlane}
    (hγ : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc 0 1)) :
    ∃ t_m ∈ Icc (0 : ℝ) 1,
      let m := xCoord (γ t_m)
      (∀ t ∈ Icc (0 : ℝ) 1, m ≤ xCoord (γ t)) ∧
      (xCoord (γ 0)) ^ 2 + (xCoord (γ 1)) ^ 2 +
        2 * m * (|yCoord (γ 1) - yCoord (γ 0)| - m -
          2 * Real.sqrt m * (Real.sqrt (xCoord (γ 0)) + Real.sqrt (xCoord (γ 1)))) ≤
        ∫ t in (0 : ℝ)..1, catenoidSpeed γ t := by
  have hu_cont : ContinuousOn (fun t => uCoord (γ t)) (Icc 0 1) :=
    proj0.continuous.comp_continuousOn hγ.continuousOn
  obtain ⟨t_m, ht_m, hmin_u⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hu_cont
  let u_m : ℝ := uCoord (γ t_m)
  let m : ℝ := Real.exp u_m
  have hm_pos : 0 < m := Real.exp_pos u_m
  refine ⟨t_m, ht_m, fun t ht => Real.exp_le_exp.mpr (hmin_u ht), ?_⟩
  -- Antiderivative h(u) = e^{2u} - 2 m² u, derivative h'(u) = 2 (e^{2u} - m²) ≥ 0 for u ≥ u_m
  let h : ℝ → ℝ := fun u => Real.exp (2 * u) - 2 * Real.exp (2 * u_m) * u
  let h' : ℝ → ℝ := fun u => 2 * (Real.exp (2 * u) - Real.exp (2 * u_m))
  have hh_deriv : ∀ u, HasDerivAt h (h' u) u := fun u => by
    have h1 : HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * u)) u := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      convert hlin.exp using 1; ring
    have h2 : HasDerivAt (fun s => 2 * Real.exp (2 * u_m) * s) (2 * Real.exp (2 * u_m)) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.exp (2 * u_m))
    have h3 : 2 * Real.exp (2 * u) - 2 * Real.exp (2 * u_m) = h' u := by
      dsimp [h']; ring
    rw [← h3]
    exact h1.sub h2
  -- Helper on any subinterval [a, b] ⊆ [0, 1]
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |h (uCoord (γ b)) - h (uCoord (γ a))| + 2 * m * |yCoord (γ b) - yCoord (γ a)| ≤
        ∫ t in a..b, catenoidSpeed γ t := by
    intro a b ha0 hab hb1
    have hγ_sub : ContDiffOn ℝ 1 (fun s => (γ s).toCoord) (Icc a b) :=
      hγ.mono (Icc_subset_Icc ha0 hb1)
    have h1 := sub_le_integral_deriv_comp hab hγ_sub hh_deriv (by unfold h'; fun_prop)
    have h2 : 2 * m * |yCoord (γ b) - yCoord (γ a)| ≤
        ∫ t in a..b, 2 * m * |deriv (fun s => yCoord (γ s)) t| := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_yCoord_le_integral hab hγ_sub) (by linarith)
    have hint1 := intervalIntegrable_abs_deriv_u hab hγ_sub (f' := h') (by unfold h'; fun_prop)
    have hint2 := (intervalIntegrable_abs_deriv_y hab hγ_sub).const_mul (2 * m)
    have hsum : (∫ t in a..b, |h' (uCoord (γ t)) * deriv (fun s => uCoord (γ s)) t|) +
        (∫ t in a..b, 2 * m * |deriv (fun s => yCoord (γ s)) t|) ≤
        ∫ t in a..b, catenoidSpeed γ t := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      apply intervalIntegral.integral_mono_on hab (hint1.add hint2)
        (intervalIntegrable_catenoidSpeed hab hγ_sub)
      intro t ht
      have htu : u_m ≤ uCoord (γ t) := hmin_u ⟨ha0.trans ht.1, ht.2.trans hb1⟩
      have hh'_nn : 0 ≤ h' (uCoord (γ t)) := by
        dsimp [h']
        have := Real.exp_le_exp.mpr (show 2 * u_m ≤ 2 * uCoord (γ t) by linarith)
        linarith
      rw [abs_mul, abs_of_nonneg hh'_nn]
      exact calibration_pointwise htu
    linarith
  have hleft := hsub 0 t_m le_rfl ht_m.1 ht_m.2
  have hright := hsub t_m 1 ht_m.1 ht_m.2 le_rfl
  have hsplit : (∫ t in (0 : ℝ)..t_m, catenoidSpeed γ t) +
      (∫ t in t_m..1, catenoidSpeed γ t) = ∫ t in (0 : ℝ)..1, catenoidSpeed γ t :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_catenoidSpeed ht_m.1 (hγ.mono (Icc_subset_Icc le_rfl ht_m.2)))
      (intervalIntegrable_catenoidSpeed ht_m.2 (hγ.mono (Icc_subset_Icc ht_m.1 le_rfl)))
  -- Bound |h(u_m) - h(u₀)| ≥ h(u₀) - h(u_m) and |h(u₁) - h(u_m)| ≥ h(u₁) - h(u_m)
  have hl_h : h (uCoord (γ 0)) - h u_m ≤ |h u_m - h (uCoord (γ 0))| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hr_h : h (uCoord (γ 1)) - h u_m ≤ |h (uCoord (γ 1)) - h u_m| := le_abs_self _
  -- Triangle inequality on y
  have hy_tri : |yCoord (γ 1) - yCoord (γ 0)| ≤
      |yCoord (γ t_m) - yCoord (γ 0)| + |yCoord (γ 1) - yCoord (γ t_m)| := by
    have : yCoord (γ 1) - yCoord (γ 0) =
        (yCoord (γ t_m) - yCoord (γ 0)) + (yCoord (γ 1) - yCoord (γ t_m)) := by ring
    rw [this]; exact abs_add_le _ _
  -- Bound m * (u - u_m) ≤ 2 * √m * √(e^u) using a ≤ e^a for a = (u - u_m) / 2!
  have hlog_bound : ∀ u : ℝ, u_m ≤ u →
      2 * Real.exp (2 * u_m) * (u - u_m) ≤ 4 * m * Real.sqrt m * Real.sqrt (Real.exp u) := by
    intro u _
    have hexp_ge : (u - u_m) / 2 ≤ Real.exp ((u - u_m) / 2) := by
      linarith [Real.add_one_le_exp ((u - u_m) / 2)]
    have hsqrt_eq : Real.sqrt m * Real.sqrt (Real.exp u) = m * Real.exp ((u - u_m) / 2) := by
      have h1 : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
        rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
          ← Real.exp_add]; ring_nf
      have h2 : Real.sqrt m = Real.exp (u_m / 2) := by
        dsimp [m]
        rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
      rw [h1, h2]
      dsimp [m]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hm2 : Real.exp (2 * u_m) = m ^ 2 := by
      dsimp [m]; rw [sq, ← Real.exp_add]; ring_nf
    rw [hm2, mul_assoc (4 * m), hsqrt_eq]
    nlinarith [sq_nonneg m]
  have hb0 := hlog_bound (uCoord (γ 0)) (hmin_u ⟨le_rfl, zero_le_one⟩)
  have hb1 := hlog_bound (uCoord (γ 1)) (hmin_u ⟨zero_le_one, le_rfl⟩)
  have hm2 : Real.exp (2 * u_m) = m ^ 2 := by
    dsimp [m]; rw [sq, ← Real.exp_add]; ring_nf
  have hx0 : (xCoord (γ 0)) ^ 2 = Real.exp (2 * uCoord (γ 0)) := by
    rw [xCoord, sq, ← Real.exp_add]; ring_nf
  have hx1 : (xCoord (γ 1)) ^ 2 = Real.exp (2 * uCoord (γ 1)) := by
    rw [xCoord, sq, ← Real.exp_add]; ring_nf
  have hdiff0 : h (uCoord (γ 0)) - h u_m =
      (xCoord (γ 0)) ^ 2 - m ^ 2 - 2 * Real.exp (2 * u_m) * (uCoord (γ 0) - u_m) := by
    dsimp [h]; rw [hx0, hm2]; ring
  have hdiff1 : h (uCoord (γ 1)) - h u_m =
      (xCoord (γ 1)) ^ 2 - m ^ 2 - 2 * Real.exp (2 * u_m) * (uCoord (γ 1) - u_m) := by
    dsimp [h]; rw [hx1, hm2]; ring
  have hcomb : (h (uCoord (γ 0)) - h u_m) + (h (uCoord (γ 1)) - h u_m) +
      2 * m * |yCoord (γ 1) - yCoord (γ 0)| ≤ ∫ t in (0 : ℝ)..1, catenoidSpeed γ t := by
    have : 2 * m * |yCoord (γ 1) - yCoord (γ 0)| ≤
        2 * m * |yCoord (γ t_m) - yCoord (γ 0)| + 2 * m * |yCoord (γ 1) - yCoord (γ t_m)| := by
      nlinarith
    linarith
  rw [hdiff0, hdiff1] at hcomb
  change (xCoord (γ 0)) ^ 2 + (xCoord (γ 1)) ^ 2 +
    2 * m * (|yCoord (γ 1) - yCoord (γ 0)| - m -
      2 * Real.sqrt m * (Real.sqrt (xCoord (γ 0)) + Real.sqrt (xCoord (γ 1)))) ≤ _
  dsimp [xCoord] at hcomb hb0 hb1 ⊢
  linarith

/-- **Calibration corollary for `dist`**: if `min (x(p)) (x(q)) ≤ m₀` and
`m₀ + 2 √m₀ (√x(p) + √x(q)) ≤ |y(q) - y(p)|`, then `x(p)² + x(q)² ≤ dist p q`. -/
lemma calibration_dist_lower_bound {p q : CatenoidPlane} {m₀ : ℝ}
    (hmin_le : min (xCoord p) (xCoord q) ≤ m₀)
    (hgap : m₀ + 2 * Real.sqrt m₀ * (Real.sqrt (xCoord p) + Real.sqrt (xCoord q)) ≤
      |yCoord q - yCoord p|) :
    (xCoord p) ^ 2 + (xCoord q) ^ 2 ≤ dist p q := by
  apply le_dist_of_forall_path
  intro γ h0 h1 hcd
  obtain ⟨t_m, ht_m, hmin_m, hcal⟩ := calibration_lower_bound hcd
  rw [h0, h1] at hcal
  set m := xCoord (γ t_m)
  have hm_pos : 0 < m := xCoord_pos _
  have hm_le_m₀ : m ≤ m₀ := by
    have hmp : m ≤ xCoord p := by rw [← h0]; exact hmin_m 0 ⟨le_rfl, zero_le_one⟩
    have hmq : m ≤ xCoord q := by rw [← h1]; exact hmin_m 1 ⟨zero_le_one, le_rfl⟩
    exact (le_min hmp hmq).trans hmin_le
  have hsqrt_le : Real.sqrt m ≤ Real.sqrt m₀ := Real.sqrt_le_sqrt hm_le_m₀
  have hsum_nn : 0 ≤ Real.sqrt (xCoord p) + Real.sqrt (xCoord q) := by positivity
  have hterm : 0 ≤ |yCoord q - yCoord p| - m -
      2 * Real.sqrt m * (Real.sqrt (xCoord p) + Real.sqrt (xCoord q)) := by
    nlinarith
  have hmul : 0 ≤ 2 * m * (|yCoord q - yCoord p| - m -
      2 * Real.sqrt m * (Real.sqrt (xCoord p) + Real.sqrt (xCoord q))) :=
    mul_nonneg (by linarith) hterm
  linarith

/-! ### Non-Existence of Minimizing Curves (Part 1a: `¬ geodesicallyConvex`) -/

/-- `CatenoidPlane` is NOT geodesically convex: no minimizing curve joins `(0, 0)` to `(0, 16)`. -/
theorem not_geodesicallyConvex_catenoid : ¬ geodesicallyConvex CatenoidPlane := by
  intro hconv
  let p : CatenoidPlane := mkPt 0 0
  let q : CatenoidPlane := mkPt 0 16
  obtain ⟨γ, hγ⟩ := hconv p q
  have hcont : Continuous (fun t : ℝ => yCoord (γ (Set.projIcc 0 1 zero_le_one t))) :=
    proj1.continuous.comp ((minimizing_continuous hγ).comp continuous_projIcc)
  -- By IVT, γ crosses the midline y = 8 at some t_* ∈ [0, 1]
  have h0 : yCoord (γ (Set.projIcc 0 1 zero_le_one 0)) = 0 := by
    have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = leftEnd := Subtype.ext (by simp [leftEnd])
    rw [this, hγ.1]; simp [p]
  have h1 : yCoord (γ (Set.projIcc 0 1 zero_le_one 1)) = 16 := by
    have : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = rightEnd := Subtype.ext (by simp [rightEnd])
    rw [this, hγ.2.1]; simp [q]
  have hmem : (8 : ℝ) ∈ Set.Icc (yCoord (γ (Set.projIcc 0 1 zero_le_one 0)))
      (yCoord (γ (Set.projIcc 0 1 zero_le_one 1))) := by rw [h0, h1]; norm_num
  obtain ⟨t_r, ht_r, hyt⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  let t : Interval := ⟨t_r, ht_r⟩
  let w : CatenoidPlane := γ t
  have hyw : yCoord w = 8 := by
    simpa [w, t, Set.projIcc_of_mem zero_le_one ht_r] using hyt
  -- Minimizing additivity: dist p w + dist w q = dist p q ≤ 2
  have hadd : dist p w + dist w q = dist p q := by
    rw [← hγ.1, ← hγ.2.1]
    change dist (γ leftEnd) (γ t) + dist (γ t) (γ rightEnd) = dist (γ leftEnd) (γ rightEnd)
    rw [minimizing_dist_eq hγ leftEnd t, minimizing_dist_eq hγ t rightEnd, hγ.1, hγ.2.1]
    have h1' : |(0 : ℝ) - (t : ℝ)| = (t : ℝ) := by
      rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
    have h2' : |(t : ℝ) - 1| = 1 - (t : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    change |(0 : ℝ) - (t : ℝ)| * dist p q + |(t : ℝ) - 1| * dist p q = dist p q
    rw [h1', h2']; ring
  have hgold : dist p q ≤ 2 := by
    have := dist_le_goldschmidt p q
    simp [p, q] at this
    linarith
  have hxw_pos : 0 < xCoord w := xCoord_pos w
  by_cases hbig : 2 < xCoord w
  · -- Radial bound gives dist p w ≥ x(w)² - 1 > 3 > 2
    have hrad : |(xCoord w) ^ 2 - (xCoord p) ^ 2| ≤ dist p w := abs_sub_sq_xCoord_le_dist p w
    have hxp : xCoord p = 1 := by simp [p]
    rw [hxp] at hrad
    have hgt : 3 < dist p w := by
      have : 3 < (xCoord w) ^ 2 - 1 ^ 2 := by nlinarith
      linarith [le_abs_self ((xCoord w) ^ 2 - 1 ^ 2)]
    linarith [dist_nonneg (x := w) (y := q)]
  · push Not at hbig
    -- Calibration on p → w and w → q with m₀ = 1!
    have hxp : xCoord p = 1 := by simp [p]
    have hxq : xCoord q = 1 := by simp [q]
    have hsqrt_w : Real.sqrt (xCoord w) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hpw : 1 + (xCoord w) ^ 2 ≤ dist p w := by
      have hcal := calibration_dist_lower_bound (p := p) (q := w) (m₀ := 1)
        (by rw [hxp]; exact min_le_left _ _)
        (by
          rw [hxp, Real.sqrt_one, hyw]
          have : yCoord p = 0 := by simp [p]
          rw [this, sub_zero, abs_of_pos (by norm_num)]
          linarith)
      rw [hxp] at hcal; linarith
    have hwq : (xCoord w) ^ 2 + 1 ≤ dist w q := by
      have hcal := calibration_dist_lower_bound (p := w) (q := q) (m₀ := 1)
        (by rw [hxq]; exact min_le_right _ _)
        (by
          rw [hxq, Real.sqrt_one, hyw]
          have : yCoord q = 16 := by simp [q]
          rw [this, show (16 : ℝ) - 8 = 8 by norm_num, abs_of_pos (by norm_num)]
          linarith)
      rw [hxq] at hcal; linarith
    have : 0 < (xCoord w) ^ 2 := sq_pos_of_pos hxw_pos
    linarith

/-! ### Key Barrier Lemma & Minimal Limit Property (Part 1b) -/

/-- **Small-`x` Barrier Lemma**: For fixed `X_max ≥ 1` and `D > 0`, there exists `m₀ > 0` such that
NO minimizing curve joins any point `p'` with `x(p') ≤ X_max` to any point `z` with `x(z) ≤ m₀`
and `|y(z) - y(p')| ≥ D`. -/
lemma exists_small_x_barrier {X_max D : ℝ} (hX : 1 ≤ X_max) (hD : 0 < D) :
    ∃ m₀ : ℝ, 0 < m₀ ∧
      ∀ (p' z : CatenoidPlane), xCoord p' ≤ X_max → xCoord z ≤ m₀ → D ≤ |yCoord z - yCoord p'| →
        ¬ ∃ γ : Interval → CatenoidPlane, minimizing p' z γ := by
  let S : ℝ := 1 + 4 * Real.sqrt (2 * X_max)
  have hS_pos : 0 < S := by positivity
  let s : ℝ := min (1 / 2) (D / (4 * S))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le1 : s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let m₀ : ℝ := s ^ 2
  have hm₀_pos : 0 < m₀ := sq_pos_of_pos hs_pos
  have hm₀_le_X2 : m₀ ≤ X_max / 2 := by
    have : s ^ 2 ≤ 1 / 4 := by nlinarith [min_le_left (1 / 2) (D / (4 * S))]
    linarith
  have hsqrt_m₀ : Real.sqrt m₀ = s := Real.sqrt_sq hs_pos.le
  have hcal_gap : m₀ + 2 * Real.sqrt m₀ * (2 * Real.sqrt (2 * X_max)) ≤ D / 2 := by
    rw [hsqrt_m₀]
    have hs_le_D : s ≤ D / (4 * S) := min_le_right _ _
    have hmul : s * S ≤ D / 4 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).mp hs_le_D
      linarith
    have hm₀_le_s : m₀ ≤ s := by dsimp [m₀]; nlinarith
    have : m₀ + 2 * s * (2 * Real.sqrt (2 * X_max)) ≤ s * S := by
      dsimp [S]; linarith
    linarith
  refine ⟨m₀, hm₀_pos, ?_⟩
  intro p' z hxp' hxz hdy ⟨γ, hγ⟩
  -- Midline y_mid = (y(p') + y(z)) / 2
  let y_mid : ℝ := (yCoord p' + yCoord z) / 2
  have hcont : Continuous (fun t : ℝ => yCoord (γ (Set.projIcc 0 1 zero_le_one t))) :=
    proj1.continuous.comp ((minimizing_continuous hγ).comp continuous_projIcc)
  have h0 : yCoord (γ (Set.projIcc 0 1 zero_le_one 0)) = yCoord p' := by
    have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = leftEnd := Subtype.ext (by simp [leftEnd])
    rw [this, hγ.1]
  have h1 : yCoord (γ (Set.projIcc 0 1 zero_le_one 1)) = yCoord z := by
    have : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = rightEnd := Subtype.ext (by simp [rightEnd])
    rw [this, hγ.2.1]
  obtain ⟨t_r, ht_r, hyt⟩ : ∃ t_r ∈ Icc (0 : ℝ) 1,
      yCoord (γ (Set.projIcc 0 1 zero_le_one t_r)) = y_mid := by
    rcases le_total (yCoord p') (yCoord z) with hy_le | hy_ge
    · apply intermediate_value_Icc zero_le_one hcont.continuousOn
      rw [h0, h1]; constructor <;> dsimp [y_mid] <;> linarith
    · apply intermediate_value_Icc' zero_le_one hcont.continuousOn
      rw [h0, h1]; constructor <;> dsimp [y_mid] <;> linarith
  let t : Interval := ⟨t_r, ht_r⟩
  let w : CatenoidPlane := γ t
  have hyw : yCoord w = y_mid := by
    simpa [w, t, Set.projIcc_of_mem zero_le_one ht_r] using hyt
  have hdy1 : D / 2 ≤ |yCoord w - yCoord p'| := by
    rw [hyw]
    have : y_mid - yCoord p' = (yCoord z - yCoord p') / 2 := by dsimp [y_mid]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hdy2 : D / 2 ≤ |yCoord z - yCoord w| := by
    rw [hyw]
    have : yCoord z - y_mid = (yCoord z - yCoord p') / 2 := by dsimp [y_mid]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hadd : dist p' w + dist w z = dist p' z := by
    rw [← hγ.1, ← hγ.2.1]
    change dist (γ leftEnd) (γ t) + dist (γ t) (γ rightEnd) = dist (γ leftEnd) (γ rightEnd)
    rw [minimizing_dist_eq hγ leftEnd t, minimizing_dist_eq hγ t rightEnd, hγ.1, hγ.2.1]
    have h1' : |(0 : ℝ) - (t : ℝ)| = (t : ℝ) := by
      rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
    have h2' : |(t : ℝ) - 1| = 1 - (t : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    change |(0 : ℝ) - (t : ℝ)| * dist p' z + |(t : ℝ) - 1| * dist p' z = dist p' z
    rw [h1', h2']; ring
  have hgold : dist p' z ≤ (xCoord p') ^ 2 + (xCoord z) ^ 2 := dist_le_goldschmidt p' z
  have hxw_pos : 0 < xCoord w := xCoord_pos w
  have hxp'_pos : 0 < xCoord p' := xCoord_pos p'
  have hxz_pos : 0 < xCoord z := xCoord_pos z
  -- Case 1: x(w) > √2 * X_max (radial bound alone beats Goldschmidt)
  by_cases hbig : Real.sqrt 2 * X_max < xCoord w
  · have hxw_sq : 2 * X_max ^ 2 < (xCoord w) ^ 2 := by
      have h1 : (Real.sqrt 2 * X_max) ^ 2 = 2 * X_max ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hnn : 0 ≤ Real.sqrt 2 * X_max := mul_nonneg (Real.sqrt_nonneg 2) (by linarith)
      nlinarith only [hbig, h1, hnn, hxw_pos]
    have hrad := abs_sub_sq_xCoord_le_dist w z
    have hrad' : (xCoord w) ^ 2 - (xCoord z) ^ 2 ≤ dist w z := by
      have := le_abs_self ((xCoord w) ^ 2 - (xCoord z) ^ 2)
      rw [abs_sub_comm] at hrad; linarith
    have hxp_sq : (xCoord p') ^ 2 ≤ X_max ^ 2 := by nlinarith only [hxp', hxp'_pos]
    have hxz_sq : (xCoord z) ^ 2 ≤ X_max ^ 2 / 4 := by
      have : xCoord z ≤ X_max / 2 := hxz.trans hm₀_le_X2
      nlinarith only [this, hxz_pos]
    have hX2_pos : 0 < X_max ^ 2 := by positivity
    linarith [dist_nonneg (x := p') (y := w)]
  push Not at hbig
  have hxw_le2X : xCoord w ≤ 2 * X_max := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hxp_le2X : xCoord p' ≤ 2 * X_max := by linarith
  have hxz_le2X : xCoord z ≤ 2 * X_max := by linarith
  -- Calibration ALWAYS applies to w → z (since x(z) ≤ m₀ and both endpoints ≤ 2 X_max)!
  have hwz : (xCoord w) ^ 2 + (xCoord z) ^ 2 ≤ dist w z := by
    apply calibration_dist_lower_bound (m₀ := m₀) (le_trans (min_le_right _ _) hxz)
    have h1 : Real.sqrt (xCoord w) ≤ Real.sqrt (2 * X_max) := Real.sqrt_le_sqrt hxw_le2X
    have h2 : Real.sqrt (xCoord z) ≤ Real.sqrt (2 * X_max) := Real.sqrt_le_sqrt hxz_le2X
    have : Real.sqrt (xCoord w) + Real.sqrt (xCoord z) ≤ 2 * Real.sqrt (2 * X_max) := by linarith
    nlinarith [Real.sqrt_nonneg m₀]
  -- Case 2: x(w) ≤ m₀ (calibration also applies to p' → w)
  by_cases hsmall : xCoord w ≤ m₀
  · have hpw : (xCoord p') ^ 2 + (xCoord w) ^ 2 ≤ dist p' w := by
      apply calibration_dist_lower_bound (m₀ := m₀) (le_trans (min_le_right _ _) hsmall)
      have h1 : Real.sqrt (xCoord p') ≤ Real.sqrt (2 * X_max) := Real.sqrt_le_sqrt hxp_le2X
      have h2 : Real.sqrt (xCoord w) ≤ Real.sqrt (2 * X_max) := Real.sqrt_le_sqrt hxw_le2X
      have : Real.sqrt (xCoord p') + Real.sqrt (xCoord w) ≤ 2 * Real.sqrt (2 * X_max) := by linarith
      nlinarith [Real.sqrt_nonneg m₀]
    have : 0 < (xCoord w) ^ 2 := sq_pos_of_pos hxw_pos
    linarith
  -- Case 3: m₀ < x(w) ≤ √2 * X_max -> show dist p' w ≥ x(p')² - x(w)² + δ for a strict δ > 0!
  push Not at hsmall
  let c : ℝ := min (m₀ * D) (2 * X_max ^ 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let δ : ℝ := min (2 * m₀ ^ 2) (c ^ 2 / (5 * X_max ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hpw_strict : (xCoord p') ^ 2 - (xCoord w) ^ 2 + δ ≤ dist p' w := by
    apply le_dist_of_forall_path
    intro α hα0 hα1 hα_cd
    obtain ⟨t_m, ht_m, hmin_m, hcal⟩ := calibration_lower_bound hα_cd
    rw [hα0, hα1] at hcal
    set m₁ := xCoord (α t_m)
    by_cases hm₁ : m₁ ≤ m₀
    · -- Calibration beats x(p')² + x(w)² = (x(p')² - x(w)²) + 2 x(w)² ≥ ... + 2 m₀²
      have h1 : Real.sqrt (xCoord p') ≤ Real.sqrt (2 * X_max) := Real.sqrt_le_sqrt hxp_le2X
      have h2 : Real.sqrt (xCoord w) ≤ Real.sqrt (2 * X_max) := Real.sqrt_le_sqrt hxw_le2X
      have hsqrt_le : Real.sqrt m₁ ≤ Real.sqrt m₀ := Real.sqrt_le_sqrt hm₁
      have hterm : 0 ≤ |yCoord w - yCoord p'| - m₁ -
          2 * Real.sqrt m₁ * (Real.sqrt (xCoord p') + Real.sqrt (xCoord w)) := by
        have hsum_le : Real.sqrt (xCoord p') + Real.sqrt (xCoord w) ≤
            2 * Real.sqrt (2 * X_max) := by
          linarith only [h1, h2]
        have hsum_nn : 0 ≤ Real.sqrt (xCoord p') + Real.sqrt (xCoord w) := by positivity
        have hm₁_nn : 0 ≤ Real.sqrt m₁ := Real.sqrt_nonneg m₁
        have hm₀_nn : 0 ≤ Real.sqrt m₀ := Real.sqrt_nonneg m₀
        have hprod : Real.sqrt m₁ * (Real.sqrt (xCoord p') + Real.sqrt (xCoord w)) ≤
            Real.sqrt m₀ * (2 * Real.sqrt (2 * X_max)) :=
          mul_le_mul hsqrt_le hsum_le hsum_nn hm₀_nn
        linarith only [hdy1, hm₁, hcal_gap, hprod]
      have hcal' : (xCoord p') ^ 2 + (xCoord w) ^ 2 ≤ ∫ s in (0 : ℝ)..1, catenoidSpeed α s := by
        have hm₁_pos : 0 < m₁ := xCoord_pos (α t_m)
        have hmul_nn : 0 ≤ 2 * m₁ * (|yCoord w - yCoord p'| - m₁ -
            2 * Real.sqrt m₁ * (Real.sqrt (xCoord p') + Real.sqrt (xCoord w))) :=
          mul_nonneg (by linarith only [hm₁_pos]) hterm
        linarith only [hcal, hmul_nn]
      have hδ_le : δ ≤ 2 * m₀ ^ 2 := min_le_left _ _
      have : m₀ ^ 2 ≤ (xCoord w) ^ 2 := by nlinarith only [hsmall, hm₀_pos]
      linarith only [hcal', hδ_le, this]
    · -- All x(α s) ≥ m₁ > m₀ -> Pythagoras lower bound!
      push Not at hm₁
      have hpyth := pythagoras_lower_bound hα_cd hm₀_pos
        (fun s hs => le_trans hm₁.le (hmin_m s hs))
      rw [hα0, hα1] at hpyth
      set A := |(xCoord w) ^ 2 - (xCoord p') ^ 2|
      have hA_le : A ≤ 2 * X_max ^ 2 := by
        have hxw_sq : (xCoord w) ^ 2 ≤ 2 * X_max ^ 2 := by
          have h1 : (Real.sqrt 2 * X_max) ^ 2 = 2 * X_max ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have hnn : 0 ≤ Real.sqrt 2 * X_max :=
            mul_nonneg (Real.sqrt_nonneg 2) (by linarith only [hX])
          nlinarith only [hbig, h1, hnn, hxw_pos]
        have hxp_sq : (xCoord p') ^ 2 ≤ X_max ^ 2 := by nlinarith only [hxp', hxp'_pos]
        have hxws_nn : 0 ≤ (xCoord w) ^ 2 := sq_nonneg _
        have hxps_nn : 0 ≤ (xCoord p') ^ 2 := sq_nonneg _
        dsimp [A]; rw [abs_le]
        constructor <;> linarith only [hxw_sq, hxp_sq, hxws_nn, hxps_nn]
      have hB_ge : c ≤ 2 * m₀ * |yCoord w - yCoord p'| := by
        have h1 : c ≤ m₀ * D := min_le_left _ _
        have h2 := mul_le_mul_of_nonneg_left hdy1 (show (0 : ℝ) ≤ 2 * m₀ by linarith only [hm₀_pos])
        linarith only [h1, h2]
      have hc_le : c ≤ 2 * X_max ^ 2 := min_le_right _ _
      have hδ_le : δ ≤ c ^ 2 / (5 * X_max ^ 2) := min_le_right _ _
      -- Show A + c² / (5 X_max²) ≤ √(A² + c²)
      have hsq_ineq : (A + c ^ 2 / (5 * X_max ^ 2)) ^ 2 ≤ A ^ 2 + c ^ 2 := by
        have hX2pos : 0 < 5 * X_max ^ 2 := by positivity
        have hterm1 : 2 * A * (c ^ 2 / (5 * X_max ^ 2)) ≤ 4 / 5 * c ^ 2 := by
          have : 2 * A * c ^ 2 ≤ 4 * X_max ^ 2 * c ^ 2 := by nlinarith only [hA_le, sq_nonneg c]
          rw [mul_div_assoc', div_le_iff₀ hX2pos]; linarith only [this]
        have hterm2 : (c ^ 2 / (5 * X_max ^ 2)) ^ 2 ≤ 4 / 25 * c ^ 2 := by
          have hc2 : c ^ 2 ≤ 4 * X_max ^ 4 := by nlinarith only [hc_le, hc_pos]
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hX2pos)]
          nlinarith only [hc2, sq_nonneg c]
        have hexp : (A + c ^ 2 / (5 * X_max ^ 2)) ^ 2 =
            A ^ 2 + 2 * A * (c ^ 2 / (5 * X_max ^ 2)) + (c ^ 2 / (5 * X_max ^ 2)) ^ 2 := by ring
        linarith only [hexp, hterm1, hterm2, sq_nonneg c]
      have hA_plus : A + c ^ 2 / (5 * X_max ^ 2) ≤
          Real.sqrt (((xCoord w) ^ 2 - (xCoord p') ^ 2) ^ 2 +
            (2 * m₀ * |yCoord w - yCoord p'|) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        have hAsq : A ^ 2 = ((xCoord w) ^ 2 - (xCoord p') ^ 2) ^ 2 := sq_abs _
        have hBsq : c ^ 2 ≤ (2 * m₀ * |yCoord w - yCoord p'|) ^ 2 := by
          nlinarith only [hB_ge, hc_pos]
        linarith only [hsq_ineq, hAsq, hBsq]
      have hA_ge : (xCoord p') ^ 2 - (xCoord w) ^ 2 ≤ A := by
        dsimp [A]; rw [abs_sub_comm]; exact le_abs_self _
      linarith only [hA_ge, hδ_le, hA_plus, hpyth]
  linarith

/-- `CatenoidPlane` satisfies `minimalLimitProperty`: minimizing curves with converging endpoints
remain inside a uniform compact box `[u_min, u_max] × [-Y_max, Y_max]`. -/
theorem minimalLimitProperty_catenoid : minimalLimitProperty CatenoidPlane := by
  intro γ p q hmin hp hq
  -- Coordinate convergence
  have hpu : Tendsto (fun n => uCoord (γ n leftEnd)) atTop (𝓝 (uCoord p)) :=
    proj0.continuous.continuousAt.tendsto.comp hp
  have hpy : Tendsto (fun n => yCoord (γ n leftEnd)) atTop (𝓝 (yCoord p)) :=
    proj1.continuous.continuousAt.tendsto.comp hp
  have hqu : Tendsto (fun n => uCoord (γ n rightEnd)) atTop (𝓝 (uCoord q)) :=
    proj0.continuous.continuousAt.tendsto.comp hq
  have hqy : Tendsto (fun n => yCoord (γ n rightEnd)) atTop (𝓝 (yCoord q)) :=
    proj1.continuous.continuousAt.tendsto.comp hq
  have hpx : Tendsto (fun n => xCoord (γ n leftEnd)) atTop (𝓝 (xCoord p)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hpu
  have hqx : Tendsto (fun n => xCoord (γ n rightEnd)) atTop (𝓝 (xCoord q)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hqu
  have hdist_lim : Tendsto (fun n => dist (γ n leftEnd) (γ n rightEnd)) atTop (𝓝 (dist p q)) :=
    hp.dist hq
  -- Step 1: Uniform positive lower bound m_low > 0 on x(γ n t) for all sufficiently large n!
  have h_lower : ∃ (m_low : ℝ) (N₁ : ℕ), 0 < m_low ∧
      ∀ n ≥ N₁, ∀ t : Interval, m_low ≤ xCoord (γ n t) := by
    by_cases hyeq : yCoord p = yCoord q
    · -- Case y(p) = y(q): L-shaped bound beats any curve dipping below x₀ / 2!
      let x₀ : ℝ := min (xCoord p) (xCoord q)
      have hx₀_pos : 0 < x₀ := lt_min (xCoord_pos p) (xCoord_pos q)
      -- Eventually x(p_n) ≥ 3/4 x₀, x(q_n) ≥ 3/4 x₀, x(p_n) ≤ x(p)+1, x(q_n) ≤ x(q)+1,
      -- and 2 * min(x(p_n), x(q_n)) * |y(q_n) - y(p_n)| < x₀² / 8
      have h_ev1 : ∀ᶠ n in atTop, (3 / 4 : ℝ) * x₀ ≤ xCoord (γ n leftEnd) ∧
          (3 / 4 : ℝ) * x₀ ≤ xCoord (γ n rightEnd) := by
        have hp1 : ∀ᶠ n in atTop, (3 / 4 : ℝ) * x₀ < xCoord (γ n leftEnd) :=
          hpx.eventually (Ioi_mem_nhds (by linarith [min_le_left (xCoord p) (xCoord q)]))
        have hq1 : ∀ᶠ n in atTop, (3 / 4 : ℝ) * x₀ < xCoord (γ n rightEnd) :=
          hqx.eventually (Ioi_mem_nhds (by linarith [min_le_right (xCoord p) (xCoord q)]))
        filter_upwards [hp1, hq1] with n h1 h2 using ⟨h1.le, h2.le⟩
      have h_ev2 : ∀ᶠ n in atTop,
          2 * min (xCoord (γ n leftEnd)) (xCoord (γ n rightEnd)) *
            |yCoord (γ n rightEnd) - yCoord (γ n leftEnd)| < x₀ ^ 2 / 4 := by
        have hlim0 : Tendsto (fun n =>
            2 * min (xCoord (γ n leftEnd)) (xCoord (γ n rightEnd)) *
              |yCoord (γ n rightEnd) - yCoord (γ n leftEnd)|) atTop (𝓝 0) := by
          have h1 := ((hpx.min hqx).const_mul 2).mul ((hqy.sub hpy).abs)
          simpa [hyeq] using h1
        exact hlim0.eventually (Iio_mem_nhds (by positivity))
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (h_ev1.and h_ev2)
      refine ⟨x₀ / 2, N₁, half_pos hx₀_pos, fun n hn t => ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨⟨hpx_ge, hqx_ge⟩, hL_small⟩ := hN₁ n hn
      let p_n := γ n leftEnd
      let q_n := γ n rightEnd
      let z := γ n t
      have hL : dist p_n q_n < |(xCoord q_n) ^ 2 - (xCoord p_n) ^ 2| + x₀ ^ 2 / 4 :=
        lt_of_le_of_lt (dist_le_L_shape p_n q_n) (by linarith)
      have hadd : dist p_n z + dist z q_n = dist p_n q_n := by
        rw [(hmin n).2.2 leftEnd t, (hmin n).2.2 t rightEnd, Real.dist_eq, Real.dist_eq]
        have h1' : |(0 : ℝ) - (t : ℝ)| = (t : ℝ) := by
          rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
        have h2' : |(t : ℝ) - 1| = 1 - (t : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
        change |(0 : ℝ) - (t : ℝ)| * dist p_n q_n + |(t : ℝ) - 1| * dist p_n q_n = dist p_n q_n
        rw [h1', h2']; ring
      have hrad1 : (xCoord p_n) ^ 2 - (xCoord z) ^ 2 ≤ dist p_n z := by
        have := abs_sub_sq_xCoord_le_dist p_n z
        rw [abs_sub_comm] at this
        exact le_trans (le_abs_self _) this
      have hrad2 : (xCoord q_n) ^ 2 - (xCoord z) ^ 2 ≤ dist z q_n :=
        le_trans (le_abs_self _) (abs_sub_sq_xCoord_le_dist z q_n)
      -- Compare: (x_p² + x_q² - 2 x_z²) > |x_q² - x_p²| + x₀²/4!
      -- Indeed x_p² + x_q² - |x_q² - x_p²| = 2 min(x_p², x_q²) ≥ 2 * (9/16) x₀² = (9/8) x₀²,
      -- while 2 x_z² + x₀²/4 < 2 * (1/4) x₀² + x₀²/4 = (3/4) x₀²!
      have hxz_sq : (xCoord z) ^ 2 < x₀ ^ 2 / 4 := by
        have := xCoord_pos z; nlinarith
      have hxp_sq : (9 / 16 : ℝ) * x₀ ^ 2 ≤ (xCoord p_n) ^ 2 := by nlinarith
      have hxq_sq : (9 / 16 : ℝ) * x₀ ^ 2 ≤ (xCoord q_n) ^ 2 := by nlinarith
      have hx₀_sq : 0 < x₀ ^ 2 := sq_pos_of_pos hx₀_pos
      rcases le_total ((xCoord p_n) ^ 2) ((xCoord q_n) ^ 2) with hle | hge
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hL; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hL; linarith
    · -- Case y(p) ≠ y(q): apply small-x barrier on subsegments p_n → z or z → q_n!
      let d : ℝ := |yCoord q - yCoord p|
      have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hyeq))
      let X_max : ℝ := max 1 (max (xCoord p) (xCoord q) + 1)
      have hX_ge1 : 1 ≤ X_max := le_max_left _ _
      obtain ⟨m₀, hm₀_pos, hbar⟩ :=
        exists_small_x_barrier hX_ge1 (show (0 : ℝ) < d / 4 by positivity)
      have h_ev : ∀ᶠ n in atTop,
          xCoord (γ n leftEnd) ≤ X_max ∧ xCoord (γ n rightEnd) ≤ X_max ∧
          d / 2 ≤ |yCoord (γ n rightEnd) - yCoord (γ n leftEnd)| := by
        have h1 : ∀ᶠ n in atTop, xCoord (γ n leftEnd) < X_max :=
          hpx.eventually (Iio_mem_nhds
            (lt_of_lt_of_le (by linarith [le_max_left (xCoord p) (xCoord q)]) (le_max_right 1 _)))
        have h2 : ∀ᶠ n in atTop, xCoord (γ n rightEnd) < X_max :=
          hqx.eventually (Iio_mem_nhds
            (lt_of_lt_of_le (by linarith [le_max_right (xCoord p) (xCoord q)]) (le_max_right 1 _)))
        have h3 : ∀ᶠ n in atTop, d / 2 < |yCoord (γ n rightEnd) - yCoord (γ n leftEnd)| :=
          ((hqy.sub hpy).abs).eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 using ⟨hn1.le, hn2.le, hn3.le⟩
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h_ev
      refine ⟨m₀, N₁, hm₀_pos, fun n hn t => ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨hpx_le, hqx_le, hdy_ge⟩ := hN₁ n hn
      -- Triangle inequality on y: either |y(z) - y(p_n)| ≥ d/4 or |y(q_n) - y(z)| ≥ d/4
      have htri : |yCoord (γ n rightEnd) - yCoord (γ n leftEnd)| ≤
          |yCoord (γ n t) - yCoord (γ n leftEnd)| +
          |yCoord (γ n rightEnd) - yCoord (γ n t)| := by
        have : yCoord (γ n rightEnd) - yCoord (γ n leftEnd) =
            (yCoord (γ n t) - yCoord (γ n leftEnd)) +
            (yCoord (γ n rightEnd) - yCoord (γ n t)) := by ring
        rw [this]; exact abs_add_le _ _
      by_cases hleft_dy : d / 4 ≤ |yCoord (γ n t) - yCoord (γ n leftEnd)|
      · exact hbar (γ n leftEnd) (γ n t) hpx_le hlt.le hleft_dy
          ⟨restrictSeg (γ n) leftEnd t t.2.1, minimizing_restrictSeg (hmin n) leftEnd t t.2.1⟩
      · have hright_dy : d / 4 ≤ |yCoord (γ n t) - yCoord (γ n rightEnd)| := by
          rw [abs_sub_comm]; linarith
        -- Reverse the subsegment from t to rightEnd to go from q_n to γ n t!
        let seg := restrictSeg (γ n) t rightEnd t.2.2
        have hseg : minimizing (γ n t) (γ n rightEnd) seg :=
          minimizing_restrictSeg (hmin n) t rightEnd t.2.2
        let rev : Interval → CatenoidPlane := fun s => seg ⟨1 - (s : ℝ), by
          constructor <;> linarith [s.2.1, s.2.2]⟩
        have hrev : minimizing (γ n rightEnd) (γ n t) rev := by
          refine ⟨?_, ?_, ?_⟩
          · have h1 : (⟨1 - (leftEnd : ℝ), by simp [leftEnd]⟩ : Interval) = rightEnd :=
              Subtype.ext (by simp [leftEnd, rightEnd])
            change seg ⟨1 - (leftEnd : ℝ), _⟩ = γ n rightEnd
            rw [h1, hseg.2.1]
          · have h1 : (⟨1 - (rightEnd : ℝ), by simp [rightEnd]⟩ : Interval) = leftEnd :=
              Subtype.ext (by simp [leftEnd, rightEnd])
            change seg ⟨1 - (rightEnd : ℝ), _⟩ = γ n t
            rw [h1, hseg.1]
          · intro s₁ s₂
            dsimp [rev]
            rw [hseg.2.2, dist_comm (γ n rightEnd)]
            simp only [Real.dist_eq]
            congr 1
            have : (1 - (s₁ : ℝ)) - (1 - (s₂ : ℝ)) = -((s₁ : ℝ) - (s₂ : ℝ)) := by ring
            rw [this, abs_neg]
        exact hbar (γ n rightEnd) (γ n t) hqx_le hlt.le hright_dy ⟨rev, hrev⟩
  obtain ⟨m_low, N₁, hm_low_pos, h_low⟩ := h_lower
  -- Step 2: Uniform upper bounds on x(γ n t) and |y(γ n t)| for large n!
  have h_ev_bd : ∀ᶠ n in atTop,
      xCoord (γ n leftEnd) ≤ xCoord p + 1 ∧
      |yCoord (γ n leftEnd)| ≤ |yCoord p| + 1 ∧
      dist (γ n leftEnd) (γ n rightEnd) ≤ dist p q + 1 := by
    have h1 := hpx.eventually (Iio_mem_nhds (lt_add_one (xCoord p)))
    have h2 := hpy.abs.eventually (Iio_mem_nhds (lt_add_one |yCoord p|))
    have h3 := hdist_lim.eventually (Iio_mem_nhds (lt_add_one (dist p q)))
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 using ⟨hn1.le, hn2.le, hn3.le⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h_ev_bd
  let N := max N₁ N₂
  let L_max : ℝ := dist p q + 1
  have hL_max_nn : 0 ≤ L_max := by linarith [dist_nonneg (x := p) (y := q)]
  let X_hi : ℝ := Real.sqrt ((xCoord p + 1) ^ 2 + L_max)
  have hX_hi_pos : 0 < X_hi := Real.sqrt_pos.mpr (by positivity)
  let u_lo : ℝ := Real.log m_low
  let u_hi : ℝ := Real.log X_hi
  -- Vertical bound via midline calibration: no minimizing curve with endpoints x ≤ X_hi can span
  -- vertical displacement ≥ D_big!
  let D_big : ℝ := 2 * (X_hi + 4 * Real.sqrt X_hi * Real.sqrt (2 * X_hi) + 1)
  have h_no_long_y : ∀ (a b : CatenoidPlane),
      xCoord a ≤ X_hi → xCoord b ≤ X_hi → D_big ≤ |yCoord b - yCoord a| →
      ¬ ∃ σ : Interval → CatenoidPlane, minimizing a b σ := by
    intro a b hxa hxb hdy ⟨σ, hσ⟩
    let y_mid : ℝ := (yCoord a + yCoord b) / 2
    have hcont : Continuous (fun t : ℝ => yCoord (σ (Set.projIcc 0 1 zero_le_one t))) :=
      proj1.continuous.comp ((minimizing_continuous hσ).comp continuous_projIcc)
    have h0 : yCoord (σ (Set.projIcc 0 1 zero_le_one 0)) = yCoord a := by
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = leftEnd := Subtype.ext (by simp [leftEnd])
      rw [this, hσ.1]
    have h1 : yCoord (σ (Set.projIcc 0 1 zero_le_one 1)) = yCoord b := by
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = rightEnd := Subtype.ext (by simp [rightEnd])
      rw [this, hσ.2.1]
    obtain ⟨t_r, ht_r, hyt⟩ : ∃ t_r ∈ Icc (0 : ℝ) 1,
        yCoord (σ (Set.projIcc 0 1 zero_le_one t_r)) = y_mid := by
      rcases le_total (yCoord a) (yCoord b) with hy_le | hy_ge
      · apply intermediate_value_Icc zero_le_one hcont.continuousOn
        rw [h0, h1]; constructor <;> dsimp [y_mid] <;> linarith
      · apply intermediate_value_Icc' zero_le_one hcont.continuousOn
        rw [h0, h1]; constructor <;> dsimp [y_mid] <;> linarith
    let t : Interval := ⟨t_r, ht_r⟩
    let w : CatenoidPlane := σ t
    have hyw : yCoord w = y_mid := by
      simpa [w, t, Set.projIcc_of_mem zero_le_one ht_r] using hyt
    have hadd : dist a w + dist w b = dist a b := by
      rw [← hσ.1, ← hσ.2.1]
      change dist (σ leftEnd) (σ t) + dist (σ t) (σ rightEnd) = dist (σ leftEnd) (σ rightEnd)
      rw [minimizing_dist_eq hσ leftEnd t, minimizing_dist_eq hσ t rightEnd, hσ.1, hσ.2.1]
      have h1' : |(0 : ℝ) - (t : ℝ)| = (t : ℝ) := by
        rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
      have h2' : |(t : ℝ) - 1| = 1 - (t : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      change |(0 : ℝ) - (t : ℝ)| * dist a b + |(t : ℝ) - 1| * dist a b = dist a b
      rw [h1', h2']; ring
    have hgold : dist a b ≤ (xCoord a) ^ 2 + (xCoord b) ^ 2 := dist_le_goldschmidt a b
    by_cases hbig : Real.sqrt 2 * X_hi < xCoord w
    · have hxw_sq : 2 * X_hi ^ 2 < (xCoord w) ^ 2 := by
        have h1 : (Real.sqrt 2 * X_hi) ^ 2 = 2 * X_hi ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hnn : 0 ≤ Real.sqrt 2 * X_hi := mul_nonneg (Real.sqrt_nonneg 2) hX_hi_pos.le
        nlinarith only [hbig, h1, hnn, xCoord_pos w]
      have hrad1 : (xCoord w) ^ 2 - (xCoord a) ^ 2 ≤ dist a w :=
        le_trans (le_abs_self _) (abs_sub_sq_xCoord_le_dist a w)
      have hrad2 : (xCoord w) ^ 2 - (xCoord b) ^ 2 ≤ dist w b := by
        have := abs_sub_sq_xCoord_le_dist w b
        rw [abs_sub_comm] at this
        exact le_trans (le_abs_self _) this
      have hxa_sq : (xCoord a) ^ 2 ≤ X_hi ^ 2 := by nlinarith [xCoord_pos a]
      have hxb_sq : (xCoord b) ^ 2 ≤ X_hi ^ 2 := by nlinarith [xCoord_pos b]
      linarith
    · push Not at hbig
      have hxw_le : xCoord w ≤ 2 * X_hi := by
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith
      have hdy1 : D_big / 2 ≤ |yCoord w - yCoord a| := by
        rw [hyw]
        have : y_mid - yCoord a = (yCoord b - yCoord a) / 2 := by dsimp [y_mid]; ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hdy2 : D_big / 2 ≤ |yCoord b - yCoord w| := by
        rw [hyw]
        have : yCoord b - y_mid = (yCoord b - yCoord a) / 2 := by dsimp [y_mid]; ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have haw : (xCoord a) ^ 2 + (xCoord w) ^ 2 ≤ dist a w := by
        apply calibration_dist_lower_bound (m₀ := X_hi) (le_trans (min_le_left _ _) hxa)
        have h1 : Real.sqrt (xCoord a) ≤ Real.sqrt (2 * X_hi) := Real.sqrt_le_sqrt (by linarith)
        have h2 : Real.sqrt (xCoord w) ≤ Real.sqrt (2 * X_hi) := Real.sqrt_le_sqrt hxw_le
        dsimp [D_big] at hdy1
        nlinarith [Real.sqrt_nonneg X_hi]
      have hwb : (xCoord w) ^ 2 + (xCoord b) ^ 2 ≤ dist w b := by
        apply calibration_dist_lower_bound (m₀ := X_hi) (le_trans (min_le_right _ _) hxb)
        have h1 : Real.sqrt (xCoord w) ≤ Real.sqrt (2 * X_hi) := Real.sqrt_le_sqrt hxw_le
        have h2 : Real.sqrt (xCoord b) ≤ Real.sqrt (2 * X_hi) := Real.sqrt_le_sqrt (by linarith)
        dsimp [D_big] at hdy2
        nlinarith [Real.sqrt_nonneg X_hi]
      have : 0 < (xCoord w) ^ 2 := sq_pos_of_pos (xCoord_pos w)
      linarith
  -- Step 3: Build compact box S = { z | u_lo ≤ u(z) ≤ u_hi ∧ |y(z)| ≤ Y_hi }
  let Y_hi : ℝ := |yCoord p| + 1 + D_big
  let S : Set CatenoidPlane := { z | uCoord z ∈ Icc u_lo u_hi ∧ yCoord z ∈ Icc (-Y_hi) Y_hi }
  have hS_comp : IsCompact S := by
    let e : Coord 2 ≃ₜ (ℝ × ℝ) :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun xy => WithLp.toLp 2 ![xy.1, xy.2]
        left_inv := fun v => by ext i; fin_cases i <;> rfl
        right_inv := fun xy => by cases xy; rfl
        continuous_toFun := proj0.continuous.prodMk proj1.continuous
        continuous_invFun := by
          have : (fun xy : ℝ × ℝ => (WithLp.toLp 2 ![xy.1, xy.2] : Coord 2)) =
              fun xy => xy.1 • WithLp.toLp 2 ![1, 0] + xy.2 • WithLp.toLp 2 ![0, 1] := by
            ext ⟨a, b⟩ i; fin_cases i <;> simp
          rw [this]; fun_prop }
    have hSeq : S = e.symm '' (Icc u_lo u_hi ×ˢ Icc (-Y_hi) Y_hi) := by
      ext z
      constructor
      · rintro ⟨hu, hy⟩
        refine ⟨(uCoord z, yCoord z), ⟨hu, hy⟩, ?_⟩
        apply ext_coords <;> rfl
      · rintro ⟨⟨a, b⟩, ⟨hu, hy⟩, rfl⟩
        exact ⟨hu, hy⟩
    rw [hSeq]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  -- Show ∀ n ≥ N, ∀ t, γ n t ∈ S
  have hstay : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t : Interval, γ n t ∈ S := by
    refine ⟨N, fun n hn t => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hpx_le, hpy_le, hdist_le⟩ := hN₂ n hn2
    have hx_low : m_low ≤ xCoord (γ n t) := h_low n hn1 t
    -- Upper bound x(γ n t) ≤ X_hi via radial bound from γ n leftEnd
    have hdist_pt : dist (γ n leftEnd) (γ n t) ≤ L_max := by
      rw [minimizing_dist_eq (hmin n) leftEnd t]
      have habs : |(0 : ℝ) - (t : ℝ)| ≤ 1 := by
        rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]; exact t.2.2
      calc |(0 : ℝ) - (t : ℝ)| * dist (γ n leftEnd) (γ n rightEnd)
          ≤ 1 * L_max := mul_le_mul habs hdist_le dist_nonneg zero_le_one
        _ = L_max := one_mul _
    have hx_hi : xCoord (γ n t) ≤ X_hi := by
      have hrad : (xCoord (γ n t)) ^ 2 - (xCoord (γ n leftEnd)) ^ 2 ≤
          dist (γ n leftEnd) (γ n t) :=
        le_trans (le_abs_self _) (abs_sub_sq_xCoord_le_dist (γ n leftEnd) (γ n t))
      have hsq : (xCoord (γ n t)) ^ 2 ≤ (xCoord p + 1) ^ 2 + L_max := by
        have : (xCoord (γ n leftEnd)) ^ 2 ≤ (xCoord p + 1) ^ 2 := by
          nlinarith [xCoord_pos (γ n leftEnd)]
        linarith
      exact Real.le_sqrt_of_sq_le hsq
    have hpx_hi : xCoord (γ n leftEnd) ≤ X_hi := by
      apply Real.le_sqrt_of_sq_le
      have : (xCoord (γ n leftEnd)) ^ 2 ≤ (xCoord p + 1) ^ 2 := by
        nlinarith [xCoord_pos (γ n leftEnd)]
      linarith
    -- Upper bound |y(γ n t) - y(γ n leftEnd)| < D_big via h_no_long_y!
    have hdy_lt : |yCoord (γ n t) - yCoord (γ n leftEnd)| < D_big := by
      by_contra hge
      push Not at hge
      exact h_no_long_y (γ n leftEnd) (γ n t) hpx_hi hx_hi hge
        ⟨restrictSeg (γ n) leftEnd t t.2.1, minimizing_restrictSeg (hmin n) leftEnd t t.2.1⟩
    constructor
    · constructor
      · exact (Real.log_le_iff_le_exp hm_low_pos).mpr hx_low
      · exact (Real.le_log_iff_exp_le hX_hi_pos).mpr hx_hi |> fun _ =>
          by rw [← Real.log_exp (uCoord (γ n t))]; exact Real.log_le_log (xCoord_pos _) hx_hi
    · have hy_abs : |yCoord (γ n t)| ≤ Y_hi := by
        have htri : |yCoord (γ n t)| ≤ |yCoord (γ n leftEnd)| +
            |yCoord (γ n t) - yCoord (γ n leftEnd)| := by
          have : yCoord (γ n t) =
              yCoord (γ n leftEnd) + (yCoord (γ n t) - yCoord (γ n leftEnd)) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        dsimp [Y_hi]; linarith
      exact abs_le.mp hy_abs
  -- Step 4: Arzelà-Ascoli on the compact box S!
  exact exists_subseq_minimizing_of_compact hmin hp hq hS_comp hstay

/-- Complete Part 1 of `OMA.S_mo_386537.main`! -/
theorem part1_counterexample :
    ∃ (M : Type) (metric : MetricSpace M),
      letI := metric
      ConnectedSpace M ∧ SecondCountableTopology M ∧
        hasSmoothRiemannianStructure 2 M ∧ minimalLimitProperty M ∧
        ¬ geodesicallyConvex M :=
  ⟨CatenoidPlane, instMetricSpace, inferInstance, inferInstance,
    hasSmoothRiemannianStructure_catenoid, minimalLimitProperty_catenoid,
    not_geodesicallyConvex_catenoid⟩

end CatenoidPlane

end CatenoidManifold

end OMA.P_mo_386537

/-!
# Section 3: Local Geodesic ODE Flow, Differentiability, and Exponential Diffeomorphism

This module develops local Riemannian geometry on an open ball `B(z₀, R₀) ⊂ Coord d` endowed
with a smooth positive-definite symmetric bilinear metric tensor `g`:
1. Generic `C¹` differentiability of autonomous ODE flows for `C²` vector fields using
   `IsPicardLindelof` and Grönwall's inequality (`norm_le_gronwallBound_of_norm_deriv_right_le`).
2. Smooth inverse metric `Ginv` (via Riesz representation + `analyticAt_inverse`) and
   symmetric Koszul Christoffel bilinear map `Γ(x)(u, v)`.
3. Local geodesic flow `geoFlow p v t` on `[0, 1]`, constant speed `g(c)(c', c') = g(p)(v, v)`,
   homogeneity `geoFlow p (s • v) t = geoFlow p v (s * t)`, and `HasFDerivAt` in `(p, v)`.
4. Local diffeomorphism theorem for `(p, v) ↦ (p, exp p v)` near `(z₀, 0)` via
   `HasStrictFDerivAt.toOpenPartialHomeomorph`, yielding a uniform normal-ball radius `ρ > 0`.
-/

namespace OMA.P_mo_386537

open Filter Topology Set Metric
open OMA.S_mo_386537
open scoped ContDiff Topology NNReal

/-! ### Part 3A: Generic `C¹` Flow Differentiability for `C²` Autonomous ODEs -/

section GenericODEFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Taylor bound from Lipschitz continuity of `fderiv`:
if `fderiv ℝ F` is `K₂`-Lipschitz on convex `S` and `F` is differentiable on `S`, then
`‖F b - F a - fderiv ℝ F a (b - a)‖ ≤ K₂ * ‖b - a‖ ^ 2`. -/
lemma norm_taylor_remainder_le {F : E → E} {S : Set E} (hS : Convex ℝ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ F x)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hDF_lip : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K₂ * ‖x - y‖)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
    ‖F b - F a - fderiv ℝ F a (b - a)‖ ≤ K₂ * ‖b - a‖ ^ 2 := by
  let g : ℝ → E := fun t => F (a + t • (b - a)) - t • fderiv ℝ F a (b - a)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ∈ S := by
    intro t ht
    have heq : a + t • (b - a) = (1 - t) • a + t • b := by module
    rw [heq]
    exact hS ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ F (a + t • (b - a)) - fderiv ℝ F a) (b - a)) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ => a + s • (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    have h1 := (hdiff _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ F a (b - a)) (fderiv ℝ F a (b - a)) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F a (b - a))
    have hsub := h1.sub h2
    rw [sub_apply]
    simpa only [g, Function.comp_def, Pi.sub_def] using hsub
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ F (a + t • (b - a)) - fderiv ℝ F a) (b - a)‖ ≤ K₂ * ‖b - a‖ ^ 2 := by
    intro t ht
    have h1 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ F (a + t • (b - a)) - fderiv ℝ F a) (b - a)
    have h2 := hDF_lip _ (hmem t ht) _ ha
    have hsub : (a + t • (b - a)) - a = t • (b - a) := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at h2
    have ht1 : t * ‖b - a‖ ≤ ‖b - a‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h3 : ‖fderiv ℝ F (a + t • (b - a)) - fderiv ℝ F a‖ ≤ K₂ * ‖b - a‖ :=
      h2.trans (mul_le_mul_of_nonneg_left ht1 hK₂)
    calc ‖(fderiv ℝ F (a + t • (b - a)) - fderiv ℝ F a) (b - a)‖
        ≤ ‖fderiv ℝ F (a + t • (b - a)) - fderiv ℝ F a‖ * ‖b - a‖ := h1
      _ ≤ (K₂ * ‖b - a‖) * ‖b - a‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = K₂ * ‖b - a‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => (fderiv ℝ F (a + t • (b - a)) - fderiv ℝ F a) (b - a))
    (C := K₂ * ‖b - a‖ ^ 2)
    (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
    hg_bound
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [g, sub_sub, add_comm] using hmvt

/-- Helper: restrict `HasDerivWithinAt` on `Icc 0 T` to `Ici t` for `t ∈ Ico 0 T`. -/
private lemma hasDerivWithinAt_Ici_of_Icc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {f' : G} {T t : ℝ} (ht : t ∈ Ico (0 : ℝ) T)
    (hf : HasDerivWithinAt f f' (Icc 0 T) t) :
    HasDerivWithinAt f f' (Ici t) t := by
  have h1 : HasDerivWithinAt f f' (Icc t T) t := hf.mono (Icc_subset_Icc_left ht.1)
  have hnhds : Icc t T ∈ 𝓝[Ici t] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio T, Iio_mem_nhds ht.2, ?_⟩
    intro x ⟨hx1, hx2⟩
    exact ⟨hx2, hx1.le⟩
  exact h1.mono_of_mem_nhdsWithin hnhds

/-- For a `C²` vector field `F` on `ball y₀ R`, construct the local flow `φ : E → ℝ → E` on
`closedBall y₀ r × [0, T]` together with its Fréchet derivative flow `Z : E → ℝ → (E →L[ℝ] E)`
satisfying the variational ODE `Z'(t) = DF(φ y t) ∘ Z(t)`, `Z(0) = id`, and prove
`HasFDerivAt (fun y => φ y t) (Z y t) y` and continuity of `y ↦ Z y t` on `ball y₀ r`. -/
theorem exists_local_flow_hasFDerivAt [CompleteSpace E]
    {F : E → E} {y₀ : E} {R : ℝ} (hR : 0 < R)
    (hF : ContDiffOn ℝ 2 F (ball y₀ R)) :
    ∃ (r T : ℝ) (φ : E → ℝ → E) (Z : E → ℝ → (E →L[ℝ] E)),
      0 < r ∧ r < R ∧ 0 < T ∧ T ≤ 1 ∧
      (∀ y ∈ closedBall y₀ r, ∀ t ∈ Icc (0 : ℝ) T, φ y t ∈ ball y₀ (R / 2)) ∧
      (∀ y ∈ closedBall y₀ r, φ y 0 = y ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (φ y) (F (φ y t)) (Icc 0 T) t) ∧
      (∀ y ∈ ball y₀ r, Z y 0 = ContinuousLinearMap.id ℝ E ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt (Z y) ((fderiv ℝ F (φ y t)).comp (Z y t)) (Icc 0 T) t) ∧
      (∀ y ∈ ball y₀ r, ∀ t ∈ Icc (0 : ℝ) T, HasFDerivAt (fun x => φ x t) (Z y t) y) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun y => Z y t) (ball y₀ r)) := by
  classical
  -- Step 1: Bound F, DF, D²F on a closed ball closedBall y₀ a ⊆ ball y₀ (R / 2)
  have hF_at : ContDiffAt ℝ 2 F y₀ := hF.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hDF_cd : ContDiffOn ℝ 1 (fderiv ℝ F) (ball y₀ R) := by
    have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ F (ball y₀ R)) (ball y₀ R) :=
      ((contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn).mp hF).2.2
    exact h1.congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
  have hD2F_cont : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (ball y₀ R) := by
    have h1 : ContDiffOn ℝ 0 (fderivWithin ℝ (fderiv ℝ F) (ball y₀ R)) (ball y₀ R) :=
      ((contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn).mp hDF_cd).2.2
    exact (contDiffOn_zero.mp h1).congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
  have hF_cont : ContinuousAt F y₀ := hF_at.continuousAt
  have hDF_cont : ContinuousAt (fderiv ℝ F) y₀ :=
    hDF_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hD2F_at : ContinuousAt (fderiv ℝ (fderiv ℝ F)) y₀ :=
    hD2F_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have h_ev_bd : ∀ᶠ x in 𝓝 y₀,
      x ∈ ball y₀ (R / 2) ∧
      ‖F x‖ ≤ ‖F y₀‖ + 1 ∧
      ‖fderiv ℝ F x‖ ≤ ‖fderiv ℝ F y₀‖ + 1 ∧
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ ‖fderiv ℝ (fderiv ℝ F) y₀‖ + 1 := by
    have h1 : ∀ᶠ x in 𝓝 y₀, x ∈ ball y₀ (R / 2) := ball_mem_nhds y₀ (half_pos hR)
    have h2 : ∀ᶠ x in 𝓝 y₀, ‖F x‖ < ‖F y₀‖ + 1 :=
      (continuous_norm.continuousAt.comp hF_cont).eventually (Iio_mem_nhds (lt_add_one _))
    have h3 : ∀ᶠ x in 𝓝 y₀, ‖fderiv ℝ F x‖ < ‖fderiv ℝ F y₀‖ + 1 :=
      (continuous_norm.continuousAt.comp hDF_cont).eventually (Iio_mem_nhds (lt_add_one _))
    have h4 : ∀ᶠ x in 𝓝 y₀, ‖fderiv ℝ (fderiv ℝ F) x‖ < ‖fderiv ℝ (fderiv ℝ F) y₀‖ + 1 :=
      (continuous_norm.continuousAt.comp hD2F_at).eventually (Iio_mem_nhds (lt_add_one _))
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2.le, hx3.le, hx4.le⟩
  obtain ⟨a₀, ha₀_pos, ha₀_sub⟩ := Metric.mem_nhds_iff.mp h_ev_bd
  let a : ℝ := min (a₀ / 2) (R / 4)
  have ha_pos : 0 < a := lt_min (half_pos ha₀_pos) (by positivity)
  have ha_lt_a₀ : a < a₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha₀_pos)
  have hcb_sub_ball : closedBall y₀ a ⊆ ball y₀ (R / 2) := fun x hx =>
    (ha₀_sub (closedBall_subset_ball ha_lt_a₀ hx)).1
  have hcb_sub_R : closedBall y₀ a ⊆ ball y₀ R :=
    hcb_sub_ball.trans (ball_subset_ball (by linarith))
  let L_val : ℝ := ‖F y₀‖ + 1
  let K₁_val : ℝ := ‖fderiv ℝ F y₀‖ + 1
  let K₂_val : ℝ := ‖fderiv ℝ (fderiv ℝ F) y₀‖ + 1
  have hL_pos : 0 < L_val := by dsimp [L_val]; linarith [norm_nonneg (F y₀)]
  have hK₁_pos : 0 < K₁_val := by dsimp [K₁_val]; linarith [norm_nonneg (fderiv ℝ F y₀)]
  have hK₂_pos : 0 < K₂_val := by
    dsimp [K₂_val]; linarith [norm_nonneg (fderiv ℝ (fderiv ℝ F) y₀)]
  have hF_bd : ∀ x ∈ closedBall y₀ a, ‖F x‖ ≤ L_val :=
    fun x hx => (ha₀_sub (closedBall_subset_ball ha_lt_a₀ hx)).2.1
  have hDF_bd : ∀ x ∈ closedBall y₀ a, ‖fderiv ℝ F x‖ ≤ K₁_val :=
    fun x hx => (ha₀_sub (closedBall_subset_ball ha_lt_a₀ hx)).2.2.1
  have hD2F_bd : ∀ x ∈ closedBall y₀ a, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂_val :=
    fun x hx => (ha₀_sub (closedBall_subset_ball ha_lt_a₀ hx)).2.2.2
  have hF_diff : ∀ x ∈ closedBall y₀ a, DifferentiableAt ℝ F x := fun x hx =>
    (hF.differentiableOn (by norm_num) x (hcb_sub_R hx)).differentiableAt
      (isOpen_ball.mem_nhds (hcb_sub_R hx))
  have hDF_diff : ∀ x ∈ closedBall y₀ a, DifferentiableAt ℝ (fderiv ℝ F) x := fun x hx =>
    (hDF_cd.differentiableOn one_ne_zero x (hcb_sub_R hx)).differentiableAt
      (isOpen_ball.mem_nhds (hcb_sub_R hx))
  let Lnn : ℝ≥0 := ⟨L_val, hL_pos.le⟩
  let K₁nn : ℝ≥0 := ⟨K₁_val, hK₁_pos.le⟩
  let ann : ℝ≥0 := ⟨a, ha_pos.le⟩
  let r : ℝ := a / 2
  have hr_pos : 0 < r := half_pos ha_pos
  have hr_lt_R : r < R := by
    have : a ≤ R / 4 := min_le_right _ _
    dsimp [r]; linarith
  let rnn : ℝ≥0 := ⟨r, hr_pos.le⟩
  -- Choose T small enough for BOTH the flow (L_val * T ≤ r / 2) AND variational ODE (K₁ * T ≤ 1/2)
  let T : ℝ := min 1 (min (r / (2 * L_val)) (1 / (2 * K₁_val)))
  have hT_pos : 0 < T := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hT_le1 : T ≤ 1 := min_le_left _ _
  have hLT : L_val * T ≤ r / 2 := by
    have h1 : T ≤ r / (2 * L_val) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc L_val * T ≤ L_val * (r / (2 * L_val)) := mul_le_mul_of_nonneg_left h1 hL_pos.le
      _ = r / 2 := by field_simp [hL_pos.ne']
  have hK₁T : K₁_val * T ≤ 1 / 2 := by
    have h1 : T ≤ 1 / (2 * K₁_val) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc K₁_val * T ≤ K₁_val * (1 / (2 * K₁_val)) := mul_le_mul_of_nonneg_left h1 hK₁_pos.le
      _ = 1 / 2 := by field_simp [hK₁_pos.ne']
  have hF_lip : LipschitzOnWith K₁nn F (closedBall y₀ ann) :=
    (convex_closedBall y₀ a).lipschitzOnWith_of_nnnorm_fderiv_le hF_diff
      (fun x hx => by exact_mod_cast hDF_bd x hx)
  have hDF_lip : ∀ x ∈ closedBall y₀ a, ∀ y ∈ closedBall y₀ a,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K₂_val * ‖x - y‖ := fun x hx y hy => by
    simpa [dist_eq_norm] using (convex_closedBall y₀ a).norm_image_sub_le_of_norm_fderiv_le
      hDF_diff hD2F_bd hy hx
  -- Step 2: Picard-Lindelöf for φ'(t) = F (φ t) on closedBall y₀ r × [0, T]
  have hPL : IsPicardLindelof (fun (_ : ℝ) x => F x)
      (⟨0, le_rfl, hT_pos.le⟩ : Icc (0 : ℝ) T) y₀ ann rnn Lnn K₁nn :=
    { lipschitzOnWith := fun _ _ => hF_lip
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x hx => hF_bd x hx
      mul_max_le := by
        simp only [sub_zero, max_eq_left hT_pos.le]
        change L_val * T ≤ a - r
        dsimp [r] at hLT ⊢
        linarith }
  obtain ⟨φ, hφ_sol, M_lip, hφ_lip⟩ :=
    hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  -- Verify φ y t stays inside closedBall y₀ a (and hence ball y₀ (R / 2)) via first-exit time
  have hφ_mem_a : ∀ y ∈ closedBall y₀ r, ∀ t ∈ Icc (0 : ℝ) T, φ y t ∈ closedBall y₀ a := by
    intro y hy
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, hbad⟩ := hnot
    rw [mem_closedBall] at hbad
    push Not at hbad
    have hφ_cont : ContinuousOn (φ y) (Icc 0 T) :=
      fun s hs => ((hφ_sol y hy).2 s hs).continuousWithinAt
    let B : Set ℝ := { s ∈ Icc (0 : ℝ) T | a ≤ dist (φ y s) y₀ }
    have hB_ne : B.Nonempty := ⟨t_bad, ht_bad, hbad.le⟩
    have hB_closed : IsClosed B := by
      have hsub : ContinuousOn (fun s => dist (φ y s) y₀) (Icc 0 T) :=
        continuous_dist.comp_continuousOn (hφ_cont.prodMk continuousOn_const)
      exact hsub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sInf B
    have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem hB_ne ⟨0, fun s hs => hs.1.1⟩
    have ht₁_I : t₁ ∈ Icc (0 : ℝ) T := ht₁_mem.1
    have ht₁_ge : a ≤ dist (φ y t₁) y₀ := ht₁_mem.2
    have h_before : ∀ s ∈ Icc (0 : ℝ) t₁, φ y s ∈ closedBall y₀ a := by
      intro s hs
      rw [mem_closedBall]
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · by_contra hge
        have hmem : s ∈ B := ⟨⟨hs.1, hlt.le.trans ht₁_I.2⟩, le_of_not_ge hge⟩
        exact not_le.mpr hlt (csInf_le ⟨0, fun u hu => hu.1.1⟩ hmem)
      · -- s = t₁: if t₁ = 0 then dist y y₀ ≤ r < a; if t₁ > 0 approach from below
        rcases ht₁_I.1.eq_or_lt with h0 | ht1_pos
        · rw [← h0, (hφ_sol y hy).1]
          have : dist y y₀ ≤ r := mem_closedBall.mp hy
          have hra : r ≤ a := by dsimp [r]; linarith
          linarith
        · let u : ℕ → ℝ := fun n => t₁ * (1 - 1 / ((n : ℝ) + 2))
          have hu_mem : ∀ n, u n ∈ Icc (0 : ℝ) t₁ ∧ u n < t₁ := by
            intro n
            have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
            have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            refine ⟨⟨mul_nonneg ht1_pos.le (sub_nonneg.mpr hle1), ?_⟩, ?_⟩ <;>
              dsimp [u] <;> nlinarith
          have hu_tend : Tendsto u atTop (𝓝[Icc (0 : ℝ) T] t₁) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun n =>
              ⟨(hu_mem n).1.1, (hu_mem n).1.2.trans ht₁_I.2⟩⟩
            have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)).congr
                fun n => by simp only [Function.comp_apply]; push_cast; ring
            have h1 : Tendsto (fun n : ℕ => t₁ * (1 - 1 / ((n : ℝ) + 2))) atTop
                (𝓝 (t₁ * (1 - 0))) := (tendsto_const_nhds.sub hinv).const_mul t₁
            simpa [u] using h1
          have hdist_tend : Tendsto (fun n => dist (φ y (u n)) y₀) atTop
              (𝓝 (dist (φ y t₁) y₀)) :=
            ((hφ_cont t₁ ht₁_I).dist (continuousWithinAt_const (b := y₀))).comp hu_tend
          refine le_of_tendsto hdist_tend (Filter.Eventually.of_forall fun n => ?_)
          by_contra hge
          have hmem : u n ∈ B := ⟨⟨(hu_mem n).1.1, (hu_mem n).1.2.trans ht₁_I.2⟩, le_of_not_ge hge⟩
          exact not_le.mpr (hu_mem n).2 (csInf_le ⟨0, fun v hv => hv.1.1⟩ hmem)
    -- MVT on [0, t₁]: dist (φ y t₁) y ≤ L_val * t₁ ≤ r / 2, contradicting a ≤ dist (φ y t₁) y₀!
    have hmv := (convex_Icc (0 : ℝ) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ y) (f' := fun s => F (φ y s)) (C := L_val)
      (fun s hs => ((hφ_sol y hy).2 s (Icc_subset_Icc le_rfl ht₁_I.2 hs)).mono
        (Icc_subset_Icc le_rfl ht₁_I.2))
      (fun s hs => hF_bd _ (h_before s hs))
      ⟨le_rfl, ht₁_I.1⟩ ⟨ht₁_I.1, le_rfl⟩
    rw [(hφ_sol y hy).1, sub_zero, Real.norm_of_nonneg ht₁_I.1] at hmv
    have hdist_y : dist (φ y t₁) y ≤ r / 2 := by
      rw [dist_eq_norm]
      calc ‖φ y t₁ - y‖ ≤ L_val * t₁ := hmv
        _ ≤ L_val * T := mul_le_mul_of_nonneg_left ht₁_I.2 hL_pos.le
        _ ≤ r / 2 := hLT
    have hy_le : dist y y₀ ≤ r := mem_closedBall.mp hy
    have htri := dist_triangle (φ y t₁) y y₀
    dsimp [r] at hdist_y hy_le
    linarith
  have hφ_mem_ball : ∀ y ∈ closedBall y₀ r, ∀ t ∈ Icc (0 : ℝ) T, φ y t ∈ ball y₀ (R / 2) :=
    fun y hy t ht => hcb_sub_ball (hφ_mem_a y hy t ht)
  -- Step 3: Solve the variational linear ODE Z'(t) = DF(φ y t) ∘ Z(t), Z(0) = id on [0, T]
  have hZ_ex : ∀ y ∈ ball y₀ r, ∃ Zy : ℝ → (E →L[ℝ] E),
      Zy 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt Zy ((fderiv ℝ F (φ y t)).comp (Zy t)) (Icc 0 T) t := by
    intro y hy
    have hy_cb : y ∈ closedBall y₀ r := ball_subset_closedBall hy
    let V : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) := fun t M => (fderiv ℝ F (φ y t)).comp M
    let aZ : ℝ≥0 := 2
    let LZ : ℝ≥0 := ⟨3 * K₁_val, by positivity⟩
    have hV_pl : IsPicardLindelof V (⟨0, le_rfl, hT_pos.le⟩ : Icc (0 : ℝ) T)
        (ContinuousLinearMap.id ℝ E) aZ 0 LZ K₁nn :=
      { lipschitzOnWith := by
          intro t ht
          refine LipschitzOnWith.of_dist_le_mul fun M₁ _ M₂ _ => ?_
          rw [dist_eq_norm, dist_eq_norm]
          have hsub : V t M₁ - V t M₂ = (fderiv ℝ F (φ y t)).comp (M₁ - M₂) := by
            ext v; simp [V]
          rw [hsub]
          calc ‖(fderiv ℝ F (φ y t)).comp (M₁ - M₂)‖
              ≤ ‖fderiv ℝ F (φ y t)‖ * ‖M₁ - M₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ K₁_val * ‖M₁ - M₂‖ :=
                mul_le_mul_of_nonneg_right (hDF_bd _ (hφ_mem_a y hy_cb t ht)) (norm_nonneg _)
        continuousOn := by
          intro M _
          have hφ_cont : ContinuousOn (φ y) (Icc 0 T) :=
            fun t ht => ((hφ_sol y hy_cb).2 t ht).continuousWithinAt
          have hDF_t : ContinuousOn (fun t => fderiv ℝ F (φ y t)) (Icc 0 T) :=
            hDF_cd.continuousOn.comp hφ_cont (fun t ht => hcb_sub_R (hφ_mem_a y hy_cb t ht))
          exact ((ContinuousLinearMap.compL ℝ E E E).flip M).continuous.comp_continuousOn hDF_t
        norm_le := by
          intro t ht M hM
          rw [mem_closedBall, dist_eq_norm] at hM
          have hM_norm : ‖M‖ ≤ 3 := by
            have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
            have htri := norm_le_insert' M (ContinuousLinearMap.id ℝ E)
            change ‖M - ContinuousLinearMap.id ℝ E‖ ≤ (2 : ℝ) at hM
            linarith
          calc ‖V t M‖ ≤ ‖fderiv ℝ F (φ y t)‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ K₁_val * 3 := mul_le_mul (hDF_bd _ (hφ_mem_a y hy_cb t ht)) hM_norm
                (norm_nonneg _) hK₁_pos.le
            _ = 3 * K₁_val := by ring
        mul_max_le := by
          simp only [sub_zero, max_eq_left hT_pos.le]
          change (3 * K₁_val) * T ≤ (2 : ℝ) - 0
          linarith }
    exact hV_pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let Z' : E → ℝ → (E →L[ℝ] E) := fun y =>
    if hy : y ∈ ball y₀ r then Classical.choose (hZ_ex y hy) else fun _ => 0
  have hZ'_0 : ∀ y ∈ ball y₀ r, Z' y 0 = ContinuousLinearMap.id ℝ E := fun y hy => by
    simp only [Z', dif_pos hy]; exact (Classical.choose_spec (hZ_ex y hy)).1
  have hZ'_deriv : ∀ y ∈ ball y₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (Z' y) ((fderiv ℝ F (φ y t)).comp (Z' y t)) (Icc 0 T) t := fun y hy => by
    simp only [Z', dif_pos hy]; exact (Classical.choose_spec (hZ_ex y hy)).2
  -- Uniform norm bound on Z' y t via Grönwall: ‖Z' y t‖ ≤ exp (K₁_val * T)
  have hZ'_norm : ∀ y ∈ ball y₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      ‖Z' y t‖ ≤ Real.exp (K₁_val * T) := by
    intro y hy t ht
    have hcont : ContinuousOn (Z' y) (Icc 0 T) :=
      fun s hs => (hZ'_deriv y hy s hs).continuousWithinAt
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := Z' y) (f' := fun s => (fderiv ℝ F (φ y s)).comp (Z' y s))
      (δ := 1) (K := K₁_val) (ε := 0) (a := 0) (b := T)
      hcont
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hZ'_deriv y hy s ⟨hs.1, hs.2.le⟩))
      (by rw [hZ'_0 y hy]; exact ContinuousLinearMap.norm_id_le)
      (fun s hs => by
        rw [add_zero]
        calc ‖(fderiv ℝ F (φ y s)).comp (Z' y s)‖
            ≤ ‖fderiv ℝ F (φ y s)‖ * ‖Z' y s‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K₁_val * ‖Z' y s‖ :=
              mul_le_mul_of_nonneg_right
                (hDF_bd _ (hφ_mem_a y (ball_subset_closedBall hy) s ⟨hs.1, hs.2.le⟩))
                (norm_nonneg _))
      t ht
    rw [sub_zero, gronwallBound_ε0, one_mul] at hgr
    exact hgr.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK₁_pos.le))
  -- Step 4: HasFDerivAt (fun x => φ x t) (Z' y t) y via Grönwall + Taylor remainder!
  have hφ_fderiv : ∀ y ∈ ball y₀ r, ∀ t ∈ Icc (0 : ℝ) T,
      HasFDerivAt (fun x => φ x t) (Z' y t) y := by
    intro y hy t ht
    obtain ⟨δ_y, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
    let C₁ : ℝ := (K₂_val * (M_lip : ℝ) ^ 2) / K₁_val * (Real.exp (K₁_val * T) - 1)
    have hC₁_nn : 0 ≤ C₁ := by
      have h1 : 0 ≤ Real.exp (K₁_val * T) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by positivity))
      positivity
    have herr : ∀ x ∈ ball y δ_y, ‖φ x t - φ y t - Z' y t (x - y)‖ ≤ C₁ * ‖x - y‖ ^ 2 := by
      intro x hx
      have hx_cb : x ∈ closedBall y₀ r := ball_subset_closedBall (hδ_sub hx)
      have hy_cb : y ∈ closedBall y₀ r := ball_subset_closedBall hy
      let e : ℝ → E := fun s => φ x s - φ y s - Z' y s (x - y)
      have he_deriv : ∀ s ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt e
            (F (φ x s) - F (φ y s) - fderiv ℝ F (φ y s) (Z' y s (x - y))) (Icc 0 T) s := by
        intro s hs
        have h1 := (hφ_sol x hx_cb).2 s hs
        have h2 := (hφ_sol y hy_cb).2 s hs
        have h3 := (ContinuousLinearMap.apply ℝ E (x - y)).hasFDerivAt.comp_hasDerivWithinAt s
          (hZ'_deriv y hy s hs)
        have hsub := (h1.sub h2).sub h3
        simpa only [e, Function.comp_def, Pi.sub_def, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.comp_apply] using hsub
      have he_cont : ContinuousOn e (Icc 0 T) :=
        fun s hs => (he_deriv s hs).continuousWithinAt
      have he0 : ‖e 0‖ ≤ 0 := by
        simp [e, (hφ_sol x hx_cb).1, (hφ_sol y hy_cb).1, hZ'_0 y hy]
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := e) (f' := fun s => F (φ x s) - F (φ y s) - fderiv ℝ F (φ y s) (Z' y s (x - y)))
        (δ := 0) (K := K₁_val) (ε := (K₂_val * (M_lip : ℝ) ^ 2) * ‖x - y‖ ^ 2)
        (a := 0) (b := T)
        he_cont
        (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (he_deriv s ⟨hs.1, hs.2.le⟩))
        he0
        (fun s hs => by
          have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
          have hsplit : F (φ x s) - F (φ y s) - fderiv ℝ F (φ y s) (Z' y s (x - y)) =
              (F (φ x s) - F (φ y s) - fderiv ℝ F (φ y s) (φ x s - φ y s)) +
              fderiv ℝ F (φ y s) (e s) := by
            dsimp [e]; simp only [map_sub]; abel
          rw [hsplit]
          have h1 := norm_taylor_remainder_le (convex_closedBall y₀ a) hF_diff hK₂_pos.le hDF_lip
            (hφ_mem_a y hy_cb s hsI) (hφ_mem_a x hx_cb s hsI)
          have hlip_s : ‖φ x s - φ y s‖ ≤ (M_lip : ℝ) * ‖x - y‖ := by
            simpa [dist_eq_norm] using (hφ_lip s hsI).dist_le_mul x hx_cb y hy_cb
          have h1' : ‖F (φ x s) - F (φ y s) - fderiv ℝ F (φ y s) (φ x s - φ y s)‖ ≤
              (K₂_val * (M_lip : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by
            have hsq : ‖φ x s - φ y s‖ ^ 2 ≤ ((M_lip : ℝ) * ‖x - y‖) ^ 2 := by
              nlinarith [norm_nonneg (φ x s - φ y s)]
            calc _ ≤ K₂_val * ‖φ x s - φ y s‖ ^ 2 := h1
              _ ≤ K₂_val * ((M_lip : ℝ) * ‖x - y‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq hK₂_pos.le
              _ = (K₂_val * (M_lip : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by ring
          have h2 : ‖fderiv ℝ F (φ y s) (e s)‖ ≤ K₁_val * ‖e s‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hDF_bd _ (hφ_mem_a y hy_cb s hsI)) (norm_nonneg _))
          calc _ ≤ ‖F (φ x s) - F (φ y s) - fderiv ℝ F (φ y s) (φ x s - φ y s)‖ +
                  ‖fderiv ℝ F (φ y s) (e s)‖ := norm_add_le _ _
            _ ≤ K₁_val * ‖e s‖ + (K₂_val * (M_lip : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by linarith)
        t ht
      rw [sub_zero, gronwallBound_of_K_ne_0 hK₁_pos.ne'] at hgr
      dsimp only at hgr
      rw [zero_mul, zero_add] at hgr
      have hexp_mono : Real.exp (K₁_val * t) - 1 ≤ Real.exp (K₁_val * T) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK₁_pos.le)) 1
      have hdiv_nn : 0 ≤ (K₂_val * (M_lip : ℝ) ^ 2) * ‖x - y‖ ^ 2 / K₁_val := by positivity
      calc ‖e t‖
          ≤ (K₂_val * (M_lip : ℝ) ^ 2) * ‖x - y‖ ^ 2 / K₁_val * (Real.exp (K₁_val * t) - 1) := hgr
        _ ≤ (K₂_val * (M_lip : ℝ) ^ 2) * ‖x - y‖ ^ 2 / K₁_val * (Real.exp (K₁_val * T) - 1) :=
            mul_le_mul_of_nonneg_left hexp_mono hdiv_nn
        _ = C₁ * ‖x - y‖ ^ 2 := by dsimp [C₁]; ring
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hnhds : ball (0 : E) (min δ_y (c / (C₁ + 1))) ∈ 𝓝 (0 : E) :=
      ball_mem_nhds 0 (lt_min hδ_pos (by positivity))
    filter_upwards [hnhds] with h hh
    rw [mem_ball, dist_zero_right] at hh
    have hh_δ : y + h ∈ ball y δ_y := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hh (min_le_left _ _)
    have hh_c : ‖h‖ < c / (C₁ + 1) := lt_of_lt_of_le hh (min_le_right _ _)
    have h1 := herr (y + h) hh_δ
    rw [add_sub_cancel_left] at h1
    have hC_mul : C₁ * ‖h‖ ≤ c := by
      have h2 : (C₁ + 1) * ‖h‖ < c := (lt_div_iff₀ (by linarith)).mp hh_c |> fun h' => by linarith
      nlinarith [norm_nonneg h]
    calc ‖φ (y + h) t - φ y t - Z' y t h‖
        ≤ C₁ * ‖h‖ ^ 2 := h1
      _ = (C₁ * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hC_mul (norm_nonneg h)
  -- Step 5: Continuity (Lipschitzness) of y ↦ Z' y t on ball y₀ r via Grönwall!
  have hZ'_cont : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun y => Z' y t) (ball y₀ r) := by
    intro t ht
    let C₂ : ℝ := (K₂_val * (M_lip : ℝ) * Real.exp (K₁_val * T)) / K₁_val *
      (Real.exp (K₁_val * T) - 1)
    have hC₂_nn : 0 ≤ C₂ := by
      have h1 : 0 ≤ Real.exp (K₁_val * T) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by positivity))
      positivity
    have hlipZ : LipschitzOnWith ⟨C₂, hC₂_nn⟩ (fun y => Z' y t) (ball y₀ r) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      let D : ℝ → (E →L[ℝ] E) := fun s => Z' y₁ s - Z' y₂ s
      have hD_deriv : ∀ s ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt D
            ((fderiv ℝ F (φ y₁ s)).comp (Z' y₁ s) - (fderiv ℝ F (φ y₂ s)).comp (Z' y₂ s))
            (Icc 0 T) s :=
        fun s hs => (hZ'_deriv y₁ hy₁ s hs).sub (hZ'_deriv y₂ hy₂ s hs)
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := D)
        (f' := fun s => (fderiv ℝ F (φ y₁ s)).comp (Z' y₁ s) -
          (fderiv ℝ F (φ y₂ s)).comp (Z' y₂ s))
        (δ := 0) (K := K₁_val)
        (ε := K₂_val * (M_lip : ℝ) * Real.exp (K₁_val * T) * ‖y₁ - y₂‖)
        (a := 0) (b := T)
        (fun s hs => (hD_deriv s hs).continuousWithinAt)
        (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hD_deriv s ⟨hs.1, hs.2.le⟩))
        (by simp [D, hZ'_0 y₁ hy₁, hZ'_0 y₂ hy₂])
        (fun s hs => by
          have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
          have hsplit : (fderiv ℝ F (φ y₁ s)).comp (Z' y₁ s) -
              (fderiv ℝ F (φ y₂ s)).comp (Z' y₂ s) =
              (fderiv ℝ F (φ y₁ s)).comp (D s) +
              (fderiv ℝ F (φ y₁ s) - fderiv ℝ F (φ y₂ s)).comp (Z' y₂ s) := by
            ext v; simp [D]
          rw [hsplit]
          have h1 : ‖(fderiv ℝ F (φ y₁ s)).comp (D s)‖ ≤ K₁_val * ‖D s‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right
                (hDF_bd _ (hφ_mem_a y₁ (ball_subset_closedBall hy₁) s hsI)) (norm_nonneg _))
          have h2 : ‖fderiv ℝ F (φ y₁ s) - fderiv ℝ F (φ y₂ s)‖ ≤
              K₂_val * ((M_lip : ℝ) * ‖y₁ - y₂‖) := by
            have hd := hDF_lip _ (hφ_mem_a y₁ (ball_subset_closedBall hy₁) s hsI)
              _ (hφ_mem_a y₂ (ball_subset_closedBall hy₂) s hsI)
            have hφd : ‖φ y₁ s - φ y₂ s‖ ≤ (M_lip : ℝ) * ‖y₁ - y₂‖ := by
              simpa [dist_eq_norm] using (hφ_lip s hsI).dist_le_mul y₁
                (ball_subset_closedBall hy₁) y₂ (ball_subset_closedBall hy₂)
            exact hd.trans (mul_le_mul_of_nonneg_left hφd hK₂_pos.le)
          have h3 : ‖(fderiv ℝ F (φ y₁ s) - fderiv ℝ F (φ y₂ s)).comp (Z' y₂ s)‖ ≤
              K₂_val * (M_lip : ℝ) * Real.exp (K₁_val * T) * ‖y₁ - y₂‖ := by
            calc _ ≤ ‖fderiv ℝ F (φ y₁ s) - fderiv ℝ F (φ y₂ s)‖ * ‖Z' y₂ s‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ (K₂_val * ((M_lip : ℝ) * ‖y₁ - y₂‖)) * Real.exp (K₁_val * T) :=
                  mul_le_mul h2 (hZ'_norm y₂ hy₂ s hsI) (norm_nonneg _) (by positivity)
              _ = _ := by ring
          calc _ ≤ ‖(fderiv ℝ F (φ y₁ s)).comp (D s)‖ +
                  ‖(fderiv ℝ F (φ y₁ s) - fderiv ℝ F (φ y₂ s)).comp (Z' y₂ s)‖ := norm_add_le _ _
            _ ≤ K₁_val * ‖D s‖ + K₂_val * (M_lip : ℝ) * Real.exp (K₁_val * T) * ‖y₁ - y₂‖ := by
                linarith)
        t ht
      rw [sub_zero, gronwallBound_of_K_ne_0 hK₁_pos.ne'] at hgr
      dsimp only at hgr
      rw [zero_mul, zero_add] at hgr
      have hexp_mono : Real.exp (K₁_val * t) - 1 ≤ Real.exp (K₁_val * T) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK₁_pos.le)) 1
      have hdiv_nn : 0 ≤ K₂_val * (M_lip : ℝ) * Real.exp (K₁_val * T) * ‖y₁ - y₂‖ / K₁_val := by
        positivity
      calc ‖D t‖
          ≤ K₂_val * (M_lip : ℝ) * Real.exp (K₁_val * T) * ‖y₁ - y₂‖ / K₁_val *
              (Real.exp (K₁_val * t) - 1) := hgr
        _ ≤ K₂_val * (M_lip : ℝ) * Real.exp (K₁_val * T) * ‖y₁ - y₂‖ / K₁_val *
              (Real.exp (K₁_val * T) - 1) := mul_le_mul_of_nonneg_left hexp_mono hdiv_nn
        _ = C₂ * ‖y₁ - y₂‖ := by dsimp [C₂]; ring
    exact hlipZ.continuousOn
  exact ⟨r, T, φ, Z', hr_pos, hr_lt_R, hT_pos, hT_le1, hφ_mem_ball, hφ_sol,
    fun y hy => ⟨hZ'_0 y hy, hZ'_deriv y hy⟩, hφ_fderiv, hZ'_cont⟩

end GenericODEFlow

/-! ### Part 3B: Smooth Local Riemannian Metric, Christoffel Symbols & Exponential Map -/

section LocalRiemannianMetric

/-- A smooth Riemannian metric tensor on an open ball `ball center rad ⊂ Coord d`. -/
structure LocalMetric (d : ℕ) where
  center : Coord d
  rad : ℝ
  rad_pos : 0 < rad
  g : Coord d → (Coord d →L[ℝ] Coord d →L[ℝ] ℝ)
  smooth : ContDiffOn ℝ ∞ g (ball center rad)
  symm : ∀ x ∈ ball center rad, ∀ u v, g x u v = g x v u
  pos : ∀ x ∈ ball center rad, ∀ v, v ≠ 0 → 0 < g x v v

namespace LocalMetric

variable {d : ℕ} (M : LocalMetric d)

/-- Positive-semidefinite quadratic form `0 ≤ g x v v` on `ball center rad`. -/
lemma nonneg {x : Coord d} (hx : x ∈ ball M.center M.rad) (v : Coord d) : 0 ≤ M.g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (M.pos x hx v hv).le

/-- Riemannian norm induced by `M.g x` on tangent vectors `v : Coord d`. -/
noncomputable def normAt (x v : Coord d) : ℝ := Real.sqrt (M.g x v v)

lemma normAt_nonneg (x v : Coord d) : 0 ≤ M.normAt x v := Real.sqrt_nonneg _

lemma normAt_sq {x : Coord d} (hx : x ∈ ball M.center M.rad) (v : Coord d) :
    M.normAt x v ^ 2 = M.g x v v := Real.sq_sqrt (M.nonneg hx v)

lemma normAt_pos {x : Coord d} (hx : x ∈ ball M.center M.rad) {v : Coord d} (hv : v ≠ 0) :
    0 < M.normAt x v := Real.sqrt_pos.mpr (M.pos x hx v hv)

lemma normAt_smul {x : Coord d} (_hx : x ∈ ball M.center M.rad) (a : ℝ) (v : Coord d) :
    M.normAt x (a • v) = |a| * M.normAt x v := by
  simp only [normAt, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- Symmetry of the directional derivative `Dg x w u v = Dg x w v u` on `ball center rad`. -/
lemma fderiv_g_symm {x : Coord d} (hx : x ∈ ball M.center M.rad) (w u v : Coord d) :
    fderiv ℝ M.g x w u v = fderiv ℝ M.g x w v u := by
  let ev : (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Coord d →L[ℝ] ℝ) u) -
    (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (Coord d →L[ℝ] ℝ) v)
  have hzero : (fun y => ev (M.g y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp only [ev, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, M.symm y hy u v, sub_self]
  have hdiff : DifferentiableAt ℝ M.g x :=
    (M.smooth.differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hd : HasFDerivAt (fun y => ev (M.g y)) (ev.comp (fderiv ℝ M.g x)) x :=
    ev.hasFDerivAt.comp x hdiff.hasFDerivAt
  have hd0 : HasFDerivAt (fun y => ev (M.g y)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hzero
  have heq := hd.unique hd0
  have hval : (ev.comp (fderiv ℝ M.g x)) w = 0 := by rw [heq]; rfl
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.apply_apply, ev] at hval
  linarith

/-- Euclidean Riesz representation `Coord d ≃L[ℝ] (Coord d →L[ℝ] ℝ)`. -/
noncomputable def riesz (d : ℕ) : Coord d ≃L[ℝ] (Coord d →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ (Coord d)).toContinuousLinearEquiv

/-- The symmetric linear operator `G x : Coord d →L[ℝ] Coord d` representing `g x`:
`inner ℝ (G x u) v = g x u v`. -/
noncomputable def metricOp (x : Coord d) : Coord d →L[ℝ] Coord d :=
  (riesz d).symm.toContinuousLinearMap.comp (M.g x)

lemma inner_metricOp (x u v : Coord d) : inner ℝ (M.metricOp x u) v = M.g x u v := by
  change inner ℝ ((InnerProductSpace.toDual ℝ (Coord d)).symm (M.g x u)) v = M.g x u v
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

lemma metricOp_smooth : ContDiffOn ℝ ∞ M.metricOp (ball M.center M.rad) := by
  let L : (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) →L[ℝ] (Coord d →L[ℝ] Coord d) :=
    ContinuousLinearMap.compL ℝ (Coord d) (Coord d →L[ℝ] ℝ) (Coord d)
      (riesz d).symm.toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn M.smooth

lemma metricOp_isUnit {x : Coord d} (hx : x ∈ ball M.center M.rad) : IsUnit (M.metricOp x) := by
  have hinj : Function.Injective (M.metricOp x).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := M.pos x hx v hne
    rw [← M.inner_metricOp x v v] at hpos
    change inner ℝ ((M.metricOp x).toLinearMap v) v > 0 at hpos
    rw [hv, inner_zero_left] at hpos
    linarith
  have hbij : Function.Bijective (M.metricOp x).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : Coord d ≃ₗ[ℝ] Coord d := LinearEquiv.ofBijective (M.metricOp x).toLinearMap hbij
  let invCLM : Coord d →L[ℝ] Coord d := e.symm.toLinearMap.toContinuousLinearMap
  have hmul1 : M.metricOp x * invCLM = 1 := by
    ext1 v; exact e.apply_symm_apply v
  have hmul2 : invCLM * M.metricOp x = 1 := by
    ext1 v; exact e.symm_apply_apply v
  exact ⟨⟨M.metricOp x, invCLM, hmul1, hmul2⟩, rfl⟩

/-- Smooth inverse metric operator `Ginv x = (G x)⁻¹` on `ball center rad`. -/
noncomputable def metricOpInv (x : Coord d) : Coord d →L[ℝ] Coord d :=
  Ring.inverse (M.metricOp x)

lemma metricOp_mul_inv {x : Coord d} (hx : x ∈ ball M.center M.rad) (v : Coord d) :
    M.metricOp x (M.metricOpInv x v) = v := by
  have h1 : M.metricOp x * M.metricOpInv x = 1 :=
    Ring.mul_inverse_cancel _ (M.metricOp_isUnit hx)
  exact congrArg (fun f : Coord d →L[ℝ] Coord d => f v) h1

lemma metricOpInv_smooth : ContDiffOn ℝ ∞ M.metricOpInv (ball M.center M.rad) := by
  intro x hx
  have hinv_an : AnalyticAt ℝ Ring.inverse (M.metricOp x) :=
    analyticAt_inverse (M.metricOp_isUnit hx).unit
  have hinv_cd : ContDiffAt ℝ ∞ Ring.inverse (M.metricOp x) := hinv_an.contDiffAt
  have hG_cd : ContDiffAt ℝ ∞ M.metricOp x :=
    M.metricOp_smooth.contDiffAt (isOpen_ball.mem_nhds hx)
  exact (hinv_cd.comp x hG_cd).contDiffWithinAt

/-- Koszul covector: `w ↦ (1/2) (Dg(x) u v w + Dg(x) v u w - Dg(x) w u v)`. -/
noncomputable def koszulDual (x u v : Coord d) : Coord d →L[ℝ] ℝ :=
  let Dg := fderiv ℝ M.g x
  let evUV : (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Coord d →L[ℝ] ℝ) u)
  (1 / 2 : ℝ) • (Dg u v + Dg v u - evUV.comp Dg)

@[simp] lemma koszulDual_apply (x u v w : Coord d) :
    M.koszulDual x u v w =
      (1 / 2 : ℝ) * (fderiv ℝ M.g x u v w + fderiv ℝ M.g x v u w - fderiv ℝ M.g x w u v) := by
  simp [koszulDual, smul_eq_mul]

/-- Christoffel bilinear map `Γ(x)(u, v) = G(x)⁻¹ (koszulDual x u v)`. -/
noncomputable def christoffel (x u v : Coord d) : Coord d :=
  M.metricOpInv x ((riesz d).symm (M.koszulDual x u v))

/-- Key Koszul identity: `g(x)(Γ(x)(u, v), w) = (1/2)(Dg u v w + Dg v u w - Dg w u v)`. -/
lemma g_christoffel {x : Coord d} (hx : x ∈ ball M.center M.rad) (u v w : Coord d) :
    M.g x (M.christoffel x u v) w =
      (1 / 2 : ℝ) * (fderiv ℝ M.g x u v w + fderiv ℝ M.g x v u w - fderiv ℝ M.g x w u v) := by
  rw [← M.inner_metricOp, christoffel, M.metricOp_mul_inv hx]
  change inner ℝ ((InnerProductSpace.toDual ℝ (Coord d)).symm (M.koszulDual x u v)) w = _
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
    koszulDual_apply]

/-- Symmetry of Christoffel symbols: `Γ(x)(u, v) = Γ(x)(v, u)`. -/
lemma christoffel_symm {x : Coord d} (hx : x ∈ ball M.center M.rad) (u v : Coord d) :
    M.christoffel x u v = M.christoffel x v u := by
  unfold christoffel
  congr 2
  ext w
  rw [koszulDual_apply, koszulDual_apply, M.fderiv_g_symm hx w u v]
  ring

/-- Quadratic homogeneity of `Γ(x)(w, w)` in `w`. -/
lemma christoffel_smul (x : Coord d) (a : ℝ) (u v : Coord d) :
    M.christoffel x (a • u) (a • v) = (a * a) • M.christoffel x u v := by
  have hkd : M.koszulDual x (a • u) (a • v) = (a * a) • M.koszulDual x u v := by
    ext w
    simp only [koszulDual_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  simp [christoffel, hkd, map_smul]

/-- The geodesic spray vector field on `Coord d × Coord d`: `F(x, w) = (w, -Γ(x)(w, w))`. -/
noncomputable def geoField (y : Coord d × Coord d) : Coord d × Coord d :=
  (y.2, -M.christoffel y.1 y.2 y.2)

/-- Smoothness (`C^∞`) of the geodesic spray vector field on `ball center rad ×ˢ univ`. -/
lemma geoField_smooth :
    ContDiffOn ℝ ∞ M.geoField (ball M.center M.rad ×ˢ (Set.univ : Set (Coord d))) := by
  have hDg_cd : ContDiffOn ℝ ∞ (fderiv ℝ M.g) (ball M.center M.rad) := by
    have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ M.g (ball M.center M.rad)) (ball M.center M.rad) := by
      have hsucc : ContDiffOn ℝ (∞ + 1) M.g (ball M.center M.rad) := by simpa using M.smooth
      exact ((contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn).mp hsucc).2.2
    exact h1.congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
  have h1 : ContDiffOn ℝ ∞ (fun y : Coord d × Coord d => y.2)
      (ball M.center M.rad ×ˢ Set.univ) := contDiff_snd.contDiffOn
  have hDg_y : ContDiffOn ℝ ∞ (fun y : Coord d × Coord d => fderiv ℝ M.g y.1)
      (ball M.center M.rad ×ˢ Set.univ) :=
    hDg_cd.comp contDiff_fst.contDiffOn (fun y hy => hy.1)
  have hGinv_y : ContDiffOn ℝ ∞ (fun y : Coord d × Coord d => M.metricOpInv y.1)
      (ball M.center M.rad ×ˢ Set.univ) :=
    M.metricOpInv_smooth.comp contDiff_fst.contDiffOn (fun y hy => hy.1)
  -- Show (y ↦ koszulDual y.1 y.2 y.2) is smooth!
  have hterm1 : ContDiffOn ℝ ∞ (fun y : Coord d × Coord d => fderiv ℝ M.g y.1 y.2 y.2)
      (ball M.center M.rad ×ˢ Set.univ) :=
    (hDg_y.clm_apply h1).clm_apply h1
  -- For the third term (w ↦ Dg y.1 w y.2 y.2), expand in the finite basis of Coord d!
  have hterm3 : ContDiffOn ℝ ∞
      (fun y : Coord d × Coord d =>
        ((ContinuousLinearMap.apply ℝ ℝ y.2).comp
          (ContinuousLinearMap.apply ℝ (Coord d →L[ℝ] ℝ) y.2)).comp (fderiv ℝ M.g y.1))
      (ball M.center M.rad ×ˢ Set.univ) := by
    have heq : (fun y : Coord d × Coord d =>
        ((ContinuousLinearMap.apply ℝ ℝ y.2).comp
          (ContinuousLinearMap.apply ℝ (Coord d →L[ℝ] ℝ) y.2)).comp (fderiv ℝ M.g y.1)) =
        fun y => ∑ i : Fin d,
          (fderiv ℝ M.g y.1 (EuclideanSpace.single i (1 : ℝ)) y.2 y.2) •
            (EuclideanSpace.proj i : Coord d →L[ℝ] ℝ) := by
      ext y w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
      have hw : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq]
    refine ContDiffOn.sum fun i _ => ?_
    have hcoeff : ContDiffOn ℝ ∞
        (fun y : Coord d × Coord d => fderiv ℝ M.g y.1 (EuclideanSpace.single i (1 : ℝ)) y.2 y.2)
        (ball M.center M.rad ×ˢ Set.univ) :=
      ((hDg_y.clm_apply contDiffOn_const).clm_apply h1).clm_apply h1
    exact hcoeff.smul contDiffOn_const
  have hkd : ContDiffOn ℝ ∞ (fun y : Coord d × Coord d => M.koszulDual y.1 y.2 y.2)
      (ball M.center M.rad ×ˢ Set.univ) := by
    change ContDiffOn ℝ ∞ (fun y : Coord d × Coord d =>
      (1 / 2 : ℝ) • (fderiv ℝ M.g y.1 y.2 y.2 + fderiv ℝ M.g y.1 y.2 y.2 -
        ((ContinuousLinearMap.apply ℝ ℝ y.2).comp
          (ContinuousLinearMap.apply ℝ (Coord d →L[ℝ] ℝ) y.2)).comp (fderiv ℝ M.g y.1)))
      (ball M.center M.rad ×ˢ Set.univ)
    exact ((hterm1.add hterm1).sub hterm3).const_smul (1 / 2 : ℝ)
  have hchr : ContDiffOn ℝ ∞ (fun y : Coord d × Coord d => -M.christoffel y.1 y.2 y.2)
      (ball M.center M.rad ×ˢ Set.univ) := by
    have hvec : ContDiffOn ℝ ∞
        (fun y : Coord d × Coord d => (riesz d).symm (M.koszulDual y.1 y.2 y.2))
        (ball M.center M.rad ×ˢ Set.univ) :=
      (riesz d).symm.contDiff.comp_contDiffOn hkd
    exact (hGinv_y.clm_apply hvec).neg
  exact h1.prodMk hchr

/-- Smoothness (`C^∞`) of `fderiv ℝ M.geoField` on `ball center rad ×ˢ univ`. -/
lemma fderiv_geoField_smooth :
    ContDiffOn ℝ ∞ (fderiv ℝ M.geoField) (ball M.center M.rad ×ˢ (Set.univ : Set (Coord d))) := by
  have hopen : IsOpen (ball M.center M.rad ×ˢ (Set.univ : Set (Coord d))) :=
    isOpen_ball.prod isOpen_univ
  have hsucc : ContDiffOn ℝ (∞ + 1) M.geoField (ball M.center M.rad ×ˢ Set.univ) := by
    simpa using M.geoField_smooth
  have h1 := ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
  exact h1.congr fun y hy => (fderivWithin_of_isOpen hopen hy).symm

/-- Product rule for differentiating `t ↦ g (c t) (U t) (V t)` along `C^1` curves. -/
lemma hasDerivWithinAt_g {c U V : ℝ → Coord d} {c' U' V' : Coord d} {s : Set ℝ} {t : ℝ}
    (hc_mem : c t ∈ ball M.center M.rad)
    (hc : HasDerivWithinAt c c' s t) (hU : HasDerivWithinAt U U' s t)
    (hV : HasDerivWithinAt V V' s t) :
    HasDerivWithinAt (fun τ => M.g (c τ) (U τ) (V τ))
      (fderiv ℝ M.g (c t) c' (U t) (V t) + M.g (c t) U' (V t) + M.g (c t) (U t) V') s t := by
  have hg_diff : DifferentiableAt ℝ M.g (c t) :=
    (M.smooth.differentiableOn (by simp) (c t) hc_mem).differentiableAt
      (isOpen_ball.mem_nhds hc_mem)
  have hgc : HasDerivWithinAt (fun τ => M.g (c τ)) (fderiv ℝ M.g (c t) c') s t :=
    hg_diff.hasFDerivAt.comp_hasDerivWithinAt t hc
  have hgcU : HasDerivWithinAt (fun τ => M.g (c τ) (U τ))
      (fderiv ℝ M.g (c t) c' (U t) + M.g (c t) U') s t := by
    simpa [add_comm] using hgc.clm_apply hU
  have hgcUV : HasDerivWithinAt (fun τ => M.g (c τ) (U τ) (V τ))
      ((fderiv ℝ M.g (c t) c' (U t) + M.g (c t) U') (V t) + M.g (c t) (U t) V') s t := by
    simpa [add_comm] using hgcU.clm_apply hV
  simpa using hgcUV

/-- Derivative of `(M.geoField ·).2` at `(x, 0)` vanishes because `-Γ(x)(w, w)` is quadratic. -/
private lemma hasFDerivAt_geoField_snd_zero {x : Coord d} (hx : x ∈ ball M.center M.rad) :
    HasFDerivAt (fun y : Coord d × Coord d => (M.geoField y).2)
      (0 : Coord d × Coord d →L[ℝ] Coord d) (x, 0) := by
  have hopen : IsOpen (ball M.center M.rad ×ˢ (Set.univ : Set (Coord d))) :=
    isOpen_ball.prod isOpen_univ
  have hdiff_F : ∀ w : Coord d, DifferentiableAt ℝ M.geoField (x, w) := fun w =>
    (M.geoField_smooth.differentiableOn (by simp) (x, w) ⟨hx, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨hx, trivial⟩)
  let L0 : Coord d × Coord d →L[ℝ] Coord d :=
    (ContinuousLinearMap.snd ℝ (Coord d) (Coord d)).comp (fderiv ℝ M.geoField (x, 0))
  have hdiff0 : HasFDerivAt (fun y : Coord d × Coord d => (M.geoField y).2) L0 (x, 0) :=
    hasFDerivAt_snd.comp (x, 0) (hdiff_F 0).hasFDerivAt
  have hval : L0 = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dw⟩
    have hline : HasDerivAt (fun t : ℝ => (x + t • dx, t • dw)) (dx, dw) 0 := by
      have ha : HasDerivAt (fun t : ℝ => x + t • dx) dx 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x
      have hb : HasDerivAt (fun t : ℝ => t • dw) dw 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const dw
      exact ha.prodMk hb
    have h0' : HasFDerivAt (fun y : Coord d × Coord d => (M.geoField y).2) L0
        (x + (0 : ℝ) • dx, (0 : ℝ) • dw) := by
      rw [zero_smul, zero_smul, add_zero]; exact hdiff0
    have hcomp := h0'.comp_hasDerivAt 0 hline
    have hzero : HasDerivAt (fun t : ℝ => (M.geoField (x + t • dx, t • dw)).2) 0 0 := by
      have heq : (fun t : ℝ => (M.geoField (x + t • dx, t • dw)).2) =
          fun t => (t * t) • (M.geoField (x + t • dx, dw)).2 := by
        ext t; simp only [geoField, M.christoffel_smul, smul_neg]
      rw [heq]
      have hline_c : HasDerivAt (fun t : ℝ => (x + t • dx, dw)) (dx, 0) 0 := by
        have ha : HasDerivAt (fun t : ℝ => x + t • dx) dx 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x
        exact ha.prodMk (hasDerivAt_const (0 : ℝ) dw)
      have hdw' : HasFDerivAt (fun y : Coord d × Coord d => (M.geoField y).2)
          ((ContinuousLinearMap.snd ℝ (Coord d) (Coord d)).comp (fderiv ℝ M.geoField (x, dw)))
          (x + (0 : ℝ) • dx, dw) := by
        rw [zero_smul, add_zero]
        exact hasFDerivAt_snd.comp (x, dw) (hdiff_F dw).hasFDerivAt
      have hf_d := hdw'.comp_hasDerivAt 0 hline_c
      have hsq : HasDerivAt (fun t : ℝ => t * t) (0 : ℝ) 0 := by
        have h := (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))
        rw [Pi.mul_def, mul_zero, zero_mul, add_zero] at h
        exact h
      have hprod := hsq.smul hf_d
      rw [zero_smul, zero_mul, zero_smul, add_zero] at hprod
      exact hprod
    exact hcomp.unique hzero
  rwa [hval] at hdiff0

/-- Derivative of `geoField` at `(x, 0)` is `(dx, dw) ↦ (dw, 0)`. -/
lemma hasFDerivAt_geoField_zero {x : Coord d} (hx : x ∈ ball M.center M.rad) :
    HasFDerivAt M.geoField
      ((ContinuousLinearMap.snd ℝ (Coord d) (Coord d)).prod (0 : Coord d × Coord d →L[ℝ] Coord d))
      (x, 0) := by
  have heq : M.geoField = fun y : Coord d × Coord d => (y.2, (M.geoField y).2) := by
    ext y <;> rfl
  rw [heq]
  exact hasFDerivAt_snd.prodMk (M.hasFDerivAt_geoField_snd_zero hx)

/-- Packaged local exponential map data around `M.center`:
- `geoFlow p v t` solves the geodesic ODE on `[0, 1]` for `p ∈ ball center r_p`, `v ∈ ball 0 r_v`,
- `exp p v = geoFlow p v 1`,
- `D_v (geoFlow p v t)` exists and is continuous,
- `(p, v) ↦ (p, exp p v)` is a diffeomorphism on an open neighborhood of `(center, 0)`. -/
structure LocalExpData (M : LocalMetric d) where
  r_p : ℝ
  r_v : ℝ
  r_p_pos : 0 < r_p
  r_v_pos : 0 < r_v
  r_p_lt : r_p < M.rad
  geoFlow : Coord d → Coord d → ℝ → Coord d
  geoVel : Coord d → Coord d → ℝ → Coord d
  jacPos : Coord d → Coord d → ℝ → (Coord d →L[ℝ] Coord d)
  jacVel : Coord d → Coord d → ℝ → (Coord d →L[ℝ] Coord d)
  mem_ball : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v,
    ∀ t ∈ Icc (0 : ℝ) 1, geoFlow p v t ∈ ball M.center (M.rad / 2)
  init_pos : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, geoFlow p v 0 = p
  init_vel : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, geoVel p v 0 = v
  deriv_pos : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (geoFlow p v) (geoVel p v t) (Icc 0 1) t
  deriv_vel : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (geoVel p v)
      (-M.christoffel (geoFlow p v t) (geoVel p v t) (geoVel p v t)) (Icc 0 1) t
  const_speed : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, ∀ t ∈ Icc (0 : ℝ) 1,
    M.g (geoFlow p v t) (geoVel p v t) (geoVel p v t) = M.g p v v
  rescale : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      geoFlow p (s • v) t = geoFlow p v (s * t)
  jac_init_pos : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, jacPos p v 0 = 0
  jac_init_vel : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v,
    jacVel p v 0 = ContinuousLinearMap.id ℝ (Coord d)
  fderiv_pos : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, ∀ t ∈ Icc (0 : ℝ) 1,
    HasFDerivAt (fun w => geoFlow p w t) (jacPos p v t) v
  fderiv_vel : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, ∀ t ∈ Icc (0 : ℝ) 1,
    HasFDerivAt (fun w => geoVel p w t) (jacVel p v t) v
  jac_deriv_pos : ∀ p ∈ ball M.center r_p, ∀ v ∈ ball (0 : Coord d) r_v, ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ h : Coord d, HasDerivWithinAt (fun τ => jacPos p v τ h) (jacVel p v t h) (Icc 0 1) t
  jac_cont : ∀ p ∈ ball M.center r_p,
    ContinuousOn (fun w => jacPos p w 1) (ball (0 : Coord d) r_v)
  exp_diffeo : OpenPartialHomeomorph (Coord d × Coord d) (Coord d × Coord d)
  exp_diffeo_toFun : ∀ pv, exp_diffeo pv = (pv.1, geoFlow pv.1 pv.2 1)
  exp_diffeo_mem_source : (M.center, 0) ∈ exp_diffeo.source
  exp_diffeo_source_sub : exp_diffeo.source ⊆ ball M.center r_p ×ˢ ball (0 : Coord d) r_v
  exp_diffeo_contDiff_inv : ∀ p ∈ ball M.center r_p,
    ∀ q, (p, q) ∈ exp_diffeo.target →
      DifferentiableAt ℝ (fun y => (exp_diffeo.symm (p, y)).2) q

/-- Internal container for the raw Picard–Lindelöf geodesic flow on `[0, T]`, avoiding
deep nested `Classical.choose` terms and splitting `buildLocalExpData` into small lemmas. -/
private structure RawGeoFlow (M : LocalMetric d) where
  r : ℝ
  T : ℝ
  φ : (Coord d × Coord d) → ℝ → (Coord d × Coord d)
  Z : (Coord d × Coord d) → ℝ → ((Coord d × Coord d) →L[ℝ] (Coord d × Coord d))
  hr_pos : 0 < r
  hr_lt : r < M.rad
  hT_pos : 0 < T
  hT_le1 : T ≤ 1
  hφ_ball : ∀ y ∈ closedBall (M.center, (0 : Coord d)) r, ∀ t ∈ Icc (0 : ℝ) T,
    φ y t ∈ ball (M.center, (0 : Coord d)) (M.rad / 2)
  hφ_sol : ∀ y ∈ closedBall (M.center, (0 : Coord d)) r,
    φ y 0 = y ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (φ y) (M.geoField (φ y t)) (Icc 0 T) t
  hZ_sol : ∀ y ∈ ball (M.center, (0 : Coord d)) r,
    Z y 0 = ContinuousLinearMap.id ℝ (Coord d × Coord d) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (Z y) ((fderiv ℝ M.geoField (φ y t)).comp (Z y t))
      (Icc 0 T) t
  hφ_fd : ∀ y ∈ ball (M.center, (0 : Coord d)) r, ∀ t ∈ Icc (0 : ℝ) T,
    HasFDerivAt (fun x => φ x t) (Z y t) y
  hZ_cont : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun y => Z y t) (ball (M.center, (0 : Coord d)) r)

private lemma exists_rawGeoFlow (M : LocalMetric d) : Nonempty (RawGeoFlow M) := by
  have hball_sub : ball (M.center, (0 : Coord d)) M.rad ⊆
      ball M.center M.rad ×ˢ (Set.univ : Set (Coord d)) := fun y hy =>
    ⟨by simpa [Prod.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hy, trivial⟩
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by
    have h2 : (2 : WithTop ℕ∞) = ((2 : ℕ∞) : WithTop ℕ∞) := by norm_cast
    rw [h2]
    exact WithTop.coe_le_coe.mpr le_top
  have hF_c2 : ContDiffOn ℝ 2 M.geoField (ball (M.center, (0 : Coord d)) M.rad) :=
    (M.geoField_smooth.mono hball_sub).of_le h2le
  obtain ⟨r, T, φ, Z, hr_pos, hr_lt, hT_pos, hT_le1, hφ_ball, hφ_sol, hZ_sol, hφ_fd, hZ_cont⟩ :=
    exists_local_flow_hasFDerivAt M.rad_pos hF_c2
  exact ⟨⟨r, T, φ, Z, hr_pos, hr_lt, hT_pos, hT_le1, hφ_ball, hφ_sol, hZ_sol, hφ_fd, hZ_cont⟩⟩

namespace RawGeoFlow

noncomputable section

variable {M : LocalMetric d} (G : RawGeoFlow M)

private def r_v : ℝ := G.T * G.r
private lemma r_v_pos : 0 < G.r_v := mul_pos G.hT_pos G.hr_pos

private def embed (p v : Coord d) : Coord d × Coord d := (p, G.T⁻¹ • v)
private def geoFlow (p v : Coord d) (t : ℝ) : Coord d := (G.φ (G.embed p v) (G.T * t)).1
private def geoVel (p v : Coord d) (t : ℝ) : Coord d := G.T • (G.φ (G.embed p v) (G.T * t)).2

private def inR : Coord d →L[ℝ] Coord d × Coord d :=
  (0 : Coord d →L[ℝ] Coord d).prod (G.T⁻¹ • ContinuousLinearMap.id ℝ (Coord d))
private def out2 : Coord d × Coord d →L[ℝ] Coord d :=
  G.T • ContinuousLinearMap.snd ℝ (Coord d) (Coord d)
private def jacPos (p v : Coord d) (t : ℝ) : Coord d →L[ℝ] Coord d :=
  ((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp (G.Z (G.embed p v) (G.T * t))).comp G.inR
private def jacVel (p v : Coord d) (t : ℝ) : Coord d →L[ℝ] Coord d :=
  (G.out2.comp (G.Z (G.embed p v) (G.T * t))).comp G.inR

private lemma embed_mem {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) : G.embed p v ∈ ball (M.center, (0 : Coord d)) G.r := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨hp, ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hv
  dsimp [embed]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr G.hT_pos.le)]
  calc G.T⁻¹ * ‖v‖ < G.T⁻¹ * (G.T * G.r) := mul_lt_mul_of_pos_left hv (inv_pos.mpr G.hT_pos)
    _ = G.r := inv_mul_cancel_left₀ G.hT_pos.ne' G.r

private lemma mem_ball {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    G.geoFlow p v t ∈ ball M.center (M.rad / 2) := by
  have h1 := G.hφ_ball (G.embed p v) (ball_subset_closedBall (G.embed_mem hp hv)) (G.T * t)
    ⟨mul_nonneg G.hT_pos.le ht.1, mul_le_of_le_one_right G.hT_pos.le ht.2⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at h1
  exact h1.1

private lemma init_pos {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) : G.geoFlow p v 0 = p := by
  rw [geoFlow, mul_zero, (G.hφ_sol _ (ball_subset_closedBall (G.embed_mem hp hv))).1]
  rfl

private lemma init_vel {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) : G.geoVel p v 0 = v := by
  rw [geoVel, mul_zero, (G.hφ_sol _ (ball_subset_closedBall (G.embed_mem hp hv))).1]
  simp [embed, smul_smul, mul_inv_cancel₀ G.hT_pos.ne']

private lemma deriv_pos {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (G.geoFlow p v) (G.geoVel p v t) (Icc 0 1) t := by
  have htT : G.T * t ∈ Icc (0 : ℝ) G.T :=
    ⟨mul_nonneg G.hT_pos.le ht.1, mul_le_of_le_one_right G.hT_pos.le ht.2⟩
  have hφd := (G.hφ_sol _ (ball_subset_closedBall (G.embed_mem hp hv))).2 (G.T * t) htT
  have hmul : HasDerivWithinAt (fun τ : ℝ => G.T * τ) G.T (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 1)).const_mul G.T
  have hcomp := hφd.scomp t hmul (fun τ hτ => ⟨mul_nonneg G.hT_pos.le hτ.1,
    mul_le_of_le_one_right G.hT_pos.le hτ.2⟩)
  exact hasFDerivAt_fst.comp_hasDerivWithinAt t hcomp

private lemma deriv_vel {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (G.geoVel p v)
      (-M.christoffel (G.geoFlow p v t) (G.geoVel p v t) (G.geoVel p v t)) (Icc 0 1) t := by
  have htT : G.T * t ∈ Icc (0 : ℝ) G.T :=
    ⟨mul_nonneg G.hT_pos.le ht.1, mul_le_of_le_one_right G.hT_pos.le ht.2⟩
  have hφd := (G.hφ_sol _ (ball_subset_closedBall (G.embed_mem hp hv))).2 (G.T * t) htT
  have hmul : HasDerivWithinAt (fun τ : ℝ => G.T * τ) G.T (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 1)).const_mul G.T
  have hcomp := hφd.scomp t hmul (fun τ hτ => ⟨mul_nonneg G.hT_pos.le hτ.1,
    mul_le_of_le_one_right G.hT_pos.le hτ.2⟩)
  have hsnd : HasDerivWithinAt (G.geoVel p v)
      (G.T • (G.T • (M.geoField (G.φ (G.embed p v) (G.T * t))).2)) (Icc 0 1) t :=
    (hasFDerivAt_snd.comp_hasDerivWithinAt t hcomp).const_smul G.T
  have heq : G.T • (G.T • (M.geoField (G.φ (G.embed p v) (G.T * t))).2) =
      -M.christoffel (G.geoFlow p v t) (G.geoVel p v t) (G.geoVel p v t) := by
    simp only [geoFlow, geoVel, geoField, M.christoffel_smul, smul_neg, smul_smul]
  rwa [heq] at hsnd

private lemma const_speed {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    M.g (G.geoFlow p v t) (G.geoVel p v t) (G.geoVel p v t) = M.g p v v := by
  let E_fn : ℝ → ℝ := fun τ => M.g (G.geoFlow p v τ) (G.geoVel p v τ) (G.geoVel p v τ)
  have hderiv0 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt E_fn 0 (Icc 0 1) τ := by
    intro τ hτ
    have hmem : G.geoFlow p v τ ∈ ball M.center M.rad :=
      ball_subset_ball (by linarith [M.rad_pos]) (G.mem_ball hp hv hτ)
    have hd := M.hasDerivWithinAt_g hmem (G.deriv_pos hp hv hτ)
      (G.deriv_vel hp hv hτ) (G.deriv_vel hp hv hτ)
    convert hd using 1
    have hsym := M.symm _ hmem (G.geoVel p v τ)
      (-M.christoffel (G.geoFlow p v τ) (G.geoVel p v τ) (G.geoVel p v τ))
    rw [hsym]
    simp only [map_neg, neg_apply, M.g_christoffel hmem]
    ring
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun τ hτ => (hderiv0 τ hτ).differentiableWithinAt)
    (fun τ hτ => by
      have hfd := (hderiv0 τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
      rw [hfd]; ext; simp)
    ⟨le_rfl, zero_le_one⟩ ht
  simpa [E_fn, G.init_pos hp hv, G.init_vel hp hv] using hconst.symm

private lemma rescale {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : G.geoFlow p (s • v) t = G.geoFlow p v (s * t) := by
  have hsv : s • v ∈ ball (0 : Coord d) G.r_v := by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
      _ < G.r_v := by linarith
  let α : ℝ → Coord d × Coord d := fun τ => (G.geoFlow p (s • v) τ, G.geoVel p (s • v) τ)
  let β : ℝ → Coord d × Coord d := fun τ => (G.geoFlow p v (s * τ), s • G.geoVel p v (s * τ))
  have hα_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (M.geoField (α τ)) (Icc 0 1) τ :=
    fun τ hτ => (G.deriv_pos hp hsv hτ).prodMk (G.deriv_vel hp hsv hτ)
  have hβ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt β (M.geoField (β τ)) (Icc 0 1) τ := by
    intro τ hτ
    have hsτ : s * τ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hτ.1, mul_le_one₀ hs.2 hτ.1 hτ.2⟩
    have hmul : HasDerivWithinAt (fun u : ℝ => s * u) s (Icc 0 1) τ := by
      simpa using (hasDerivWithinAt_id τ (Icc 0 1)).const_mul s
    have h1 : HasDerivWithinAt (fun u => G.geoFlow p v (s * u))
        (s • G.geoVel p v (s * τ)) (Icc 0 1) τ :=
      (G.deriv_pos hp hv hsτ).scomp τ hmul
        (fun u hu => ⟨mul_nonneg hs.1 hu.1, mul_le_one₀ hs.2 hu.1 hu.2⟩)
    have h2 : HasDerivWithinAt (fun u => s • G.geoVel p v (s * u))
        (s • (s • (-M.christoffel (G.geoFlow p v (s * τ)) (G.geoVel p v (s * τ))
          (G.geoVel p v (s * τ))))) (Icc 0 1) τ :=
      ((G.deriv_vel hp hv hsτ).scomp τ hmul
        (fun u hu => ⟨mul_nonneg hs.1 hu.1, mul_le_one₀ hs.2 hu.1 hu.2⟩)).const_smul s
    have h2' : HasDerivWithinAt (fun u => s • G.geoVel p v (s * u))
        (-M.christoffel (G.geoFlow p v (s * τ)) (s • G.geoVel p v (s * τ))
          (s • G.geoVel p v (s * τ))) (Icc 0 1) τ := by
      convert h2 using 1
      simp only [M.christoffel_smul, smul_neg, smul_smul]
    exact h1.prodMk h2'
  have hα_cont : ContinuousOn α (Icc 0 1) := fun τ hτ => (hα_deriv τ hτ).continuousWithinAt
  have hβ_cont : ContinuousOn β (Icc 0 1) := fun τ hτ => (hβ_deriv τ hτ).continuousWithinAt
  have hV_comp : IsCompact ((fun τ => ‖(α τ).2‖) '' Icc 0 1 ∪ (fun τ => ‖(β τ).2‖) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn (continuous_snd.comp_continuousOn hα_cont))).union
      (isCompact_Icc.image_of_continuousOn
        (continuous_norm.comp_continuousOn (continuous_snd.comp_continuousOn hβ_cont)))
  obtain ⟨B_vel, hB_vel⟩ := hV_comp.isBounded.subset_closedBall (0 : ℝ)
  let R_vel : ℝ := max 1 B_vel
  let S_box : Set (Coord d × Coord d) := closedBall M.center (M.rad / 2) ×ˢ closedBall 0 R_vel
  have hS_comp : IsCompact S_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hS_conv : Convex ℝ S_box := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hS_sub : S_box ⊆ ball M.center M.rad ×ˢ Set.univ := fun y hy =>
    ⟨closedBall_subset_ball (half_lt_self M.rad_pos) hy.1, trivial⟩
  have hDF_cont : ContinuousOn (fun y => ‖fderiv ℝ M.geoField y‖) S_box :=
    continuous_norm.comp_continuousOn (M.fderiv_geoField_smooth.continuousOn.mono hS_sub)
  obtain ⟨K_box, hK_box⟩ :=
    (hS_comp.image_of_continuousOn hDF_cont).isBounded.subset_closedBall (0 : ℝ)
  let K_nn : ℝ≥0 := ⟨max 0 K_box, le_max_left _ _⟩
  have hF_lip_box : LipschitzOnWith K_nn M.geoField S_box :=
    hS_conv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (M.geoField_smooth.differentiableOn (by simp) y (hS_sub hy)).differentiableAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds (hS_sub hy)))
      (fun y hy => by
        have hm := hK_box (mem_image_of_mem _ hy)
        rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hm
        exact_mod_cast le_trans hm (le_max_right 0 K_box))
  have hα_mem : ∀ τ ∈ Icc (0 : ℝ) 1, α τ ∈ S_box := by
    intro τ hτ
    refine ⟨ball_subset_closedBall (G.mem_ball hp hsv hτ), ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hm := hB_vel (Or.inl (mem_image_of_mem _ hτ))
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (le_max_right 1 B_vel)
  have hβ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, β τ ∈ S_box := by
    intro τ hτ
    have hsτ : s * τ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hτ.1, mul_le_one₀ hs.2 hτ.1 hτ.2⟩
    refine ⟨ball_subset_closedBall (G.mem_ball hp hv hsτ), ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hm := hB_vel (Or.inr (mem_image_of_mem _ hτ))
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (le_max_right 1 B_vel)
  have hdist0 : dist (α 0) (β 0) ≤ 0 := by
    simp [α, β, G.init_pos hp hsv, G.init_pos hp hv, G.init_vel hp hsv, G.init_vel hp hv]
  have hgr := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => M.geoField) (s := fun _ => S_box) (K := K_nn)
    (fun _ _ => hF_lip_box)
    hα_cont (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ (hα_deriv τ ⟨hτ.1, hτ.2.le⟩))
    (fun τ hτ => hα_mem τ ⟨hτ.1, hτ.2.le⟩)
    hβ_cont (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ (hβ_deriv τ ⟨hτ.1, hτ.2.le⟩))
    (fun τ hτ => hβ_mem τ ⟨hτ.1, hτ.2.le⟩)
    hdist0 t ht
  rw [zero_mul] at hgr
  have heq : α t = β t := dist_le_zero.mp hgr
  simpa [α, β] using congrArg Prod.fst heq

private lemma jac_init_pos {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) : G.jacPos p v 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro h
  simp [jacPos, inR, (G.hZ_sol _ (G.embed_mem hp hv)).1]

private lemma jac_init_vel {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) : G.jacVel p v 0 = ContinuousLinearMap.id ℝ (Coord d) := by
  apply ContinuousLinearMap.ext
  intro h
  simp [jacVel, out2, inR, (G.hZ_sol _ (G.embed_mem hp hv)).1, smul_smul,
    mul_inv_cancel₀ G.hT_pos.ne']

private lemma fderiv_pos {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (fun w => G.geoFlow p w t) (G.jacPos p v t) v := by
  have htT : G.T * t ∈ Icc (0 : ℝ) G.T :=
    ⟨mul_nonneg G.hT_pos.le ht.1, mul_le_of_le_one_right G.hT_pos.le ht.2⟩
  have h1 : HasFDerivAt (fun w => G.embed p w) G.inR v :=
    (hasFDerivAt_const p v).prodMk ((hasFDerivAt_id v).const_smul G.T⁻¹)
  have h2 := G.hφ_fd (G.embed p v) (G.embed_mem hp hv) (G.T * t) htT
  exact (ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).hasFDerivAt.comp v (h2.comp v h1)

private lemma fderiv_vel {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (fun w => G.geoVel p w t) (G.jacVel p v t) v := by
  have htT : G.T * t ∈ Icc (0 : ℝ) G.T :=
    ⟨mul_nonneg G.hT_pos.le ht.1, mul_le_of_le_one_right G.hT_pos.le ht.2⟩
  have h1 : HasFDerivAt (fun w => G.embed p w) G.inR v :=
    (hasFDerivAt_const p v).prodMk ((hasFDerivAt_id v).const_smul G.T⁻¹)
  have h2 := G.hφ_fd (G.embed p v) (G.embed_mem hp hv) (G.T * t) htT
  exact G.out2.hasFDerivAt.comp v (h2.comp v h1)

private lemma jac_deriv_pos {p v : Coord d} (hp : p ∈ ball M.center G.r)
    (hv : v ∈ ball (0 : Coord d) G.r_v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : Coord d) :
    HasDerivWithinAt (fun τ => G.jacPos p v τ h) (G.jacVel p v t h) (Icc 0 1) t := by
  have htT : G.T * t ∈ Icc (0 : ℝ) G.T :=
    ⟨mul_nonneg G.hT_pos.le ht.1, mul_le_of_le_one_right G.hT_pos.le ht.2⟩
  have hZd := (G.hZ_sol _ (G.embed_mem hp hv)).2 (G.T * t) htT
  have hmul : HasDerivWithinAt (fun τ : ℝ => G.T * τ) G.T (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 1)).const_mul G.T
  have hcomp := hZd.scomp t hmul
    (fun τ hτ => ⟨mul_nonneg G.hT_pos.le hτ.1, mul_le_of_le_one_right G.hT_pos.le hτ.2⟩)
  let L_ev : (Coord d × Coord d →L[ℝ] Coord d × Coord d) →L[ℝ] Coord d :=
    (ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp
      (ContinuousLinearMap.apply ℝ (Coord d × Coord d) (G.inR h))
  have heval : HasDerivWithinAt (fun τ => G.jacPos p v τ h)
      (L_ev (G.T • ((fderiv ℝ M.geoField (G.φ (G.embed p v) (G.T * t))).comp
        (G.Z (G.embed p v) (G.T * t))))) (Icc 0 1) t :=
    L_ev.hasFDerivAt.comp_hasDerivWithinAt t hcomp
  have hfst_DF : ∀ y ∈ ball (M.center, (0 : Coord d)) M.rad, ∀ u : Coord d × Coord d,
      (fderiv ℝ M.geoField y u).1 = u.2 := by
    intro y hy u
    have hy' : y ∈ ball M.center M.rad ×ˢ (Set.univ : Set (Coord d)) :=
      ⟨by simpa [Prod.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hy, trivial⟩
    have hdiff : DifferentiableAt ℝ M.geoField y :=
      (M.geoField_smooth.differentiableOn (by simp) y hy').differentiableAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds hy')
    have h1 := hasFDerivAt_fst.comp y hdiff.hasFDerivAt
    have h2 : HasFDerivAt (fun z : Coord d × Coord d => (M.geoField z).1)
        (ContinuousLinearMap.snd ℝ (Coord d) (Coord d)) y := hasFDerivAt_snd
    exact congrArg (fun L => L u) (h1.unique h2)
  have hφ_in_R : G.φ (G.embed p v) (G.T * t) ∈ ball (M.center, (0 : Coord d)) M.rad :=
    ball_subset_ball (half_lt_self M.rad_pos).le
      (G.hφ_ball _ (ball_subset_closedBall (G.embed_mem hp hv)) (G.T * t) htT)
  have hderiv_eq : L_ev (G.T • ((fderiv ℝ M.geoField (G.φ (G.embed p v) (G.T * t))).comp
      (G.Z (G.embed p v) (G.T * t)))) = G.jacVel p v t h := by
    simp only [L_ev, jacVel, out2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      map_smul, smul_apply]
    change G.T • ((fderiv ℝ M.geoField (G.φ (G.embed p v) (G.T * t)))
      ((G.Z (G.embed p v) (G.T * t)) (G.inR h))).1 =
      G.T • ((G.Z (G.embed p v) (G.T * t)) (G.inR h)).2
    rw [hfst_DF _ hφ_in_R]
  rwa [hderiv_eq] at heval

private lemma jac_cont {p : Coord d} (hp : p ∈ ball M.center G.r) :
    ContinuousOn (fun w => G.jacPos p w 1) (ball (0 : Coord d) G.r_v) := by
  have hem : ContinuousOn (fun w => G.embed p w) (ball (0 : Coord d) G.r_v) :=
    (continuous_const.prodMk ((continuous_const (y := G.T⁻¹)).smul continuous_id)).continuousOn
  have hZ1 : ContinuousOn (fun w => G.Z (G.embed p w) G.T) (ball (0 : Coord d) G.r_v) :=
    (G.hZ_cont G.T ⟨G.hT_pos.le, le_rfl⟩).comp hem (fun w hw => G.embed_mem hp hw)
  have hL : Continuous (fun A : (Coord d × Coord d →L[ℝ] Coord d × Coord d) =>
      ((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp A).comp G.inR) := by
    let compR := (ContinuousLinearMap.compL ℝ (Coord d) (Coord d × Coord d) (Coord d)).flip G.inR
    let compL := ContinuousLinearMap.compL ℝ (Coord d × Coord d) (Coord d × Coord d) (Coord d)
      (ContinuousLinearMap.fst ℝ (Coord d) (Coord d))
    exact compR.continuous.comp compL.continuous
  simpa only [jacPos, mul_one, Function.comp_def] using hL.comp_continuousOn hZ1

private lemma phi_const_center {t : ℝ} (ht : t ∈ Icc (0 : ℝ) G.T) :
    G.φ (M.center, 0) t = (M.center, 0) := by
  have h0 : (M.center, (0 : Coord d)) ∈ closedBall (M.center, (0 : Coord d)) G.r :=
    mem_closedBall_self G.hr_pos.le
  have hconst_sol : ∀ τ ∈ Icc (0 : ℝ) G.T,
      HasDerivWithinAt (fun _ : ℝ => (M.center, (0 : Coord d)))
        (M.geoField (M.center, 0)) (Icc 0 G.T) τ := by
    intro τ _
    have hF0 : M.geoField (M.center, 0) = 0 := by simp [geoField, christoffel, koszulDual]
    rw [hF0]
    exact hasDerivWithinAt_const τ (Icc 0 G.T) (M.center, 0)
  let S_c := closedBall (M.center, (0 : Coord d)) (M.rad / 2)
  have hS_sub : S_c ⊆ ball M.center M.rad ×ˢ (Set.univ : Set (Coord d)) := fun y hy =>
    ⟨by simpa [Prod.dist_eq] using
      lt_of_le_of_lt (le_max_left _ _) (closedBall_subset_ball (half_lt_self M.rad_pos) hy),
     trivial⟩
  have hDF_c : ContinuousOn (fun y => ‖fderiv ℝ M.geoField y‖) S_c :=
    continuous_norm.comp_continuousOn (M.fderiv_geoField_smooth.continuousOn.mono hS_sub)
  obtain ⟨Kc, hKc⟩ :=
    ((isCompact_closedBall _ _).image_of_continuousOn hDF_c).isBounded.subset_closedBall (0 : ℝ)
  let Kcnn : ℝ≥0 := ⟨max 0 Kc, le_max_left _ _⟩
  have hlip_c : LipschitzOnWith Kcnn M.geoField S_c :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (M.geoField_smooth.differentiableOn (by simp) y (hS_sub hy)).differentiableAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds (hS_sub hy)))
      (fun y hy => by
        have hm := hKc (mem_image_of_mem _ hy)
        rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hm
        exact_mod_cast le_trans hm (le_max_right 0 Kc))
  have hgr := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => M.geoField) (s := fun _ => S_c) (K := Kcnn)
    (fun _ _ => hlip_c)
    (fun τ hτ => ((G.hφ_sol _ h0).2 τ hτ).continuousWithinAt)
    (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ ((G.hφ_sol _ h0).2 τ ⟨hτ.1, hτ.2.le⟩))
    (fun τ hτ => ball_subset_closedBall (G.hφ_ball _ h0 τ ⟨hτ.1, hτ.2.le⟩))
    continuousOn_const
    (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ (hconst_sol τ ⟨hτ.1, hτ.2.le⟩))
    (fun _ _ => mem_closedBall_self (half_pos M.rad_pos).le)
    (by rw [(G.hφ_sol _ h0).1, dist_self]) t ht
  rw [zero_mul] at hgr
  exact dist_le_zero.mp hgr

private lemma Z_center {t : ℝ} (ht : t ∈ Icc (0 : ℝ) G.T) (dp dv : Coord d) :
    G.Z (M.center, 0) t (dp, dv) = (dp + t • dv, dv) := by
  have hDF0 : fderiv ℝ M.geoField (M.center, 0) =
      (ContinuousLinearMap.snd ℝ (Coord d) (Coord d)).prod
        (0 : Coord d × Coord d →L[ℝ] Coord d) :=
    (M.hasFDerivAt_geoField_zero (mem_ball_self M.rad_pos)).fderiv
  let target : ℝ → Coord d × Coord d := fun τ => (dp + τ • dv, dv)
  let actual : ℝ → Coord d × Coord d := fun τ => G.Z (M.center, 0) τ (dp, dv)
  have hact_d : ∀ τ ∈ Icc (0 : ℝ) G.T,
      HasDerivWithinAt actual ((actual τ).2, 0) (Icc 0 G.T) τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt actual
        ((fderiv ℝ M.geoField (G.φ (M.center, 0) τ)) (G.Z (M.center, 0) τ (dp, dv)))
        (Icc 0 G.T) τ :=
      (ContinuousLinearMap.apply ℝ (Coord d × Coord d) (dp, dv)).hasFDerivAt
        |>.comp_hasDerivWithinAt τ ((G.hZ_sol _ (mem_ball_self G.hr_pos)).2 τ hτ)
    rw [G.phi_const_center hτ, hDF0] at h1
    exact h1
  have htar_d : ∀ τ ∈ Icc (0 : ℝ) G.T,
      HasDerivWithinAt target ((target τ).2, 0) (Icc 0 G.T) τ := by
    intro τ _
    have h1 : HasDerivWithinAt (fun u : ℝ => dp + u • dv) dv (Icc 0 G.T) τ := by
      simpa using ((hasDerivWithinAt_id τ (Icc 0 G.T)).smul_const dv).const_add dp
    exact h1.prodMk (hasDerivWithinAt_const τ (Icc 0 G.T) dv)
  have hdist0 : dist (actual 0) (target 0) ≤ 0 := by
    simp [actual, target, (G.hZ_sol _ (mem_ball_self G.hr_pos)).1]
  have hgr := dist_le_of_trajectories_ODE
    (v := fun (_ : ℝ) (u : Coord d × Coord d) => (u.2, (0 : Coord d))) (K := 1)
    (fun _ => LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
      simp only [Prod.mk_sub_mk, sub_self, norm_zero, max_eq_left (norm_nonneg _),
        NNReal.coe_one, one_mul]
      exact le_max_right _ _)
    (fun τ hτ => (hact_d τ hτ).continuousWithinAt)
    (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ (hact_d τ ⟨hτ.1, hτ.2.le⟩))
    (fun τ hτ => (htar_d τ hτ).continuousWithinAt)
    (fun τ hτ => hasDerivWithinAt_Ici_of_Icc hτ (htar_d τ ⟨hτ.1, hτ.2.le⟩))
    hdist0 t ht
  rw [zero_mul] at hgr
  exact dist_le_zero.mp hgr

private def Φ (pv : Coord d × Coord d) : Coord d × Coord d := (pv.1, G.geoFlow pv.1 pv.2 1)

private def scaleL : Coord d × Coord d →L[ℝ] Coord d × Coord d :=
  (ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).prod
    (G.T⁻¹ • ContinuousLinearMap.snd ℝ (Coord d) (Coord d))

private def DΦ (pv : Coord d × Coord d) : Coord d × Coord d →L[ℝ] Coord d × Coord d :=
  (ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).prod
    (((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp
      (G.Z (G.embed pv.1 pv.2) G.T)).comp G.scaleL)

private lemma hasFDerivAt_Φ {pv : Coord d × Coord d}
    (hpv : pv ∈ ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) :
    HasFDerivAt G.Φ (G.DΦ pv) pv := by
  rcases pv with ⟨p, v⟩
  rcases hpv with ⟨hp, hv⟩
  have h1 : HasFDerivAt (fun pv : Coord d × Coord d => pv.1)
      (ContinuousLinearMap.fst ℝ (Coord d) (Coord d)) (p, v) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun pv : Coord d × Coord d => G.embed pv.1 pv.2) G.scaleL (p, v) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul G.T⁻¹)
  have h3 := G.hφ_fd (G.embed p v) (G.embed_mem hp hv) G.T ⟨G.hT_pos.le, le_rfl⟩
  have h4 : HasFDerivAt (fun pv : Coord d × Coord d => G.geoFlow pv.1 pv.2 1)
      (((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp
        (G.Z (G.embed p v) G.T)).comp G.scaleL) (p, v) := by
    have heq : (fun pv : Coord d × Coord d => G.geoFlow pv.1 pv.2 1) =
        fun pv => (G.φ (G.embed pv.1 pv.2) G.T).1 := by
      ext pv; simp [geoFlow]
    rw [heq]
    exact (ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).hasFDerivAt.comp (p, v)
      (h3.comp (p, v) h2)
  exact h1.prodMk h4

private lemma continuousOn_DΦ :
    ContinuousOn G.DΦ (ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) := by
  have hem_cont : ContinuousOn (fun pv : Coord d × Coord d => G.embed pv.1 pv.2)
      (ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) :=
    (continuous_fst.prodMk ((continuous_const (y := G.T⁻¹)).smul continuous_snd)).continuousOn
  have hZ_comp : ContinuousOn (fun pv : Coord d × Coord d => G.Z (G.embed pv.1 pv.2) G.T)
      (ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) :=
    (G.hZ_cont G.T ⟨G.hT_pos.le, le_rfl⟩).comp hem_cont
      (fun pv hpv => G.embed_mem hpv.1 hpv.2)
  have hL1 : Continuous (fun A : (Coord d × Coord d →L[ℝ] Coord d × Coord d) =>
      ((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp A).comp G.scaleL) := by
    let compR := (ContinuousLinearMap.compL ℝ (Coord d × Coord d) (Coord d × Coord d)
      (Coord d)).flip G.scaleL
    let compL := ContinuousLinearMap.compL ℝ (Coord d × Coord d) (Coord d × Coord d)
      (Coord d) (ContinuousLinearMap.fst ℝ (Coord d) (Coord d))
    exact compR.continuous.comp compL.continuous
  have h2 : ContinuousOn (fun pv => ((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp
      (G.Z (G.embed pv.1 pv.2) G.T)).comp G.scaleL)
      (ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) := hL1.comp_continuousOn hZ_comp
  let prodCLM : (Coord d × Coord d →L[ℝ] Coord d) →L[ℝ]
      (Coord d × Coord d →L[ℝ] Coord d × Coord d) :=
    { toFun := fun B => (0 : Coord d × Coord d →L[ℝ] Coord d).prod B
      map_add' := fun _ _ => by apply ContinuousLinearMap.ext; intro x; simp
      map_smul' := fun _ _ => by apply ContinuousLinearMap.ext; intro x; simp
      cont := by
        refine continuous_iff_continuousAt.mpr fun B => ?_
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun B' hB' => ?_⟩
        rw [dist_eq_norm] at hB' ⊢
        have hle : ‖(0 : Coord d × Coord d →L[ℝ] Coord d).prod B' -
            (0 : Coord d × Coord d →L[ℝ] Coord d).prod B‖ ≤ ‖B' - B‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
          have hsub : ((0 : Coord d × Coord d →L[ℝ] Coord d).prod B' -
              (0 : Coord d × Coord d →L[ℝ] Coord d).prod B) x = (0, (B' - B) x) := by simp
          rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
          exact ContinuousLinearMap.le_opNorm (B' - B) x
        exact lt_of_le_of_lt hle hB' }
  have hDΦ_eq : G.DΦ = fun pv =>
      ((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).prod 0) +
      prodCLM (((ContinuousLinearMap.fst ℝ (Coord d) (Coord d)).comp
        (G.Z (G.embed pv.1 pv.2) G.T)).comp G.scaleL) := by
    funext pv; apply ContinuousLinearMap.ext; intro x; simp [DΦ, prodCLM]
  rw [hDΦ_eq]
  exact continuousOn_const.add (prodCLM.continuous.comp_continuousOn h2)

private def toLocalExpData : LocalExpData M := by
  let DΦ0_equiv : (Coord d × Coord d) ≃L[ℝ] (Coord d × Coord d) :=
    { toFun := fun u => (u.1, u.1 + u.2)
      invFun := fun u => (u.1, u.2 - u.1)
      map_add' := fun u v => by ext <;> simp [add_comm, add_left_comm]
      map_smul' := fun c u => by ext <;> simp [smul_add]
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
  have hDΦ_eq0 : G.DΦ (M.center, 0) = (DΦ0_equiv : Coord d × Coord d →L[ℝ] Coord d × Coord d) := by
    apply ContinuousLinearMap.ext
    rintro ⟨dp, dv⟩
    refine Prod.ext rfl ?_
    change ((G.Z (M.center, G.T⁻¹ • (0 : Coord d)) G.T) (dp, G.T⁻¹ • dv)).1 = dp + dv
    rw [smul_zero, G.Z_center ⟨G.hT_pos.le, le_rfl⟩ dp (G.T⁻¹ • dv), smul_smul,
      mul_inv_cancel₀ G.hT_pos.ne', one_smul]
  have hΦ_strict : HasStrictFDerivAt G.Φ (DΦ0_equiv : Coord d × Coord d →L[ℝ] Coord d × Coord d)
      (M.center, 0) := by
    rw [← hDΦ_eq0]
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_self G.hr_pos, mem_ball_self G.r_v_pos⟩) (fun _ hpv => G.hasFDerivAt_Φ hpv))
      (G.continuousOn_DΦ.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_self G.hr_pos, mem_ball_self G.r_v_pos⟩))
  let raw := hΦ_strict.toOpenPartialHomeomorph G.Φ
  let goodOpen : Set (Coord d × Coord d) :=
    raw.source ∩ (ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) ∩
      { pv | IsUnit (G.DΦ pv) }
  have hgood_open : IsOpen goodOpen := by
    have hpre : IsOpen ((ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) ∩
        { pv | IsUnit (G.DΦ pv) }) :=
      G.continuousOn_DΦ.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) Units.isOpen
    have heq : goodOpen = raw.source ∩
        ((ball M.center G.r ×ˢ ball (0 : Coord d) G.r_v) ∩ { pv | IsUnit (G.DΦ pv) }) := by
      ext x; simp [goodOpen, and_assoc]
    rw [heq]
    exact raw.open_source.inter hpre
  have hcenter_good : (M.center, (0 : Coord d)) ∈ goodOpen := by
    refine ⟨⟨hΦ_strict.mem_toOpenPartialHomeomorph_source,
      ⟨mem_ball_self G.hr_pos, mem_ball_self G.r_v_pos⟩⟩, ?_⟩
    rw [Set.mem_ofPred_eq, hDΦ_eq0]
    exact ⟨⟨DΦ0_equiv.toContinuousLinearMap, DΦ0_equiv.symm.toContinuousLinearMap,
      by apply ContinuousLinearMap.ext; intro x; exact DΦ0_equiv.apply_symm_apply x,
      by apply ContinuousLinearMap.ext; intro x; exact DΦ0_equiv.symm_apply_apply x⟩, rfl⟩
  let restricted := raw.restrOpen goodOpen hgood_open
  have hinv_diff : ∀ p ∈ ball M.center G.r, ∀ q, (p, q) ∈ restricted.target →
      DifferentiableAt ℝ (fun y => (restricted.symm (p, y)).2) q := by
    intro p _ q hpq
    let pv := restricted.symm (p, q)
    have hpv_src : pv ∈ restricted.source := restricted.map_target hpq
    have hpv_good : pv ∈ goodOpen := hpv_src.2
    obtain ⟨u, hu⟩ := hpv_good.2
    let equiv_pv : (Coord d × Coord d) ≃L[ℝ] (Coord d × Coord d) :=
      { toFun := u.val
        invFun := u.inv
        map_add' := u.val.map_add
        map_smul' := u.val.map_smul
        left_inv := fun x => congrArg (fun f : _ →L[ℝ] _ => f x) u.inv_mul
        right_inv := fun x => congrArg (fun f : _ →L[ℝ] _ => f x) u.mul_inv
        continuous_toFun := u.val.continuous
        continuous_invFun := u.inv.continuous }
    have hstrict_pv : HasStrictFDerivAt G.Φ
        (equiv_pv : Coord d × Coord d →L[ℝ] Coord d × Coord d) pv := by
      have heq : (equiv_pv : Coord d × Coord d →L[ℝ] Coord d × Coord d) = G.DΦ pv := by
        apply ContinuousLinearMap.ext; intro x
        exact congrArg (fun f : _ →L[ℝ] _ => f x) hu
      rw [heq]
      exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (Filter.eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hpv_good.1.2)
          (fun _ hpv => G.hasFDerivAt_Φ hpv))
        (G.continuousOn_DΦ.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hpv_good.1.2))
    have hsymm_eq : restricted.symm =ᶠ[𝓝 (G.Φ pv)] hstrict_pv.localInverse G.Φ equiv_pv pv := by
      have hΦpv : G.Φ pv = (p, q) := restricted.right_inv hpq
      have hsymm_pv : restricted.symm (G.Φ pv) = pv := by rw [hΦpv]
      have h_ev_tgt : ∀ᶠ z in 𝓝 (G.Φ pv),
          z ∈ restricted.target ∧
          restricted.symm z ∈ (hstrict_pv.toOpenPartialHomeomorph G.Φ).source := by
        have h1 : restricted.target ∈ 𝓝 (G.Φ pv) :=
          restricted.open_target.mem_nhds (by rwa [hΦpv])
        have h2 : restricted.symm ⁻¹' (hstrict_pv.toOpenPartialHomeomorph G.Φ).source ∈
            𝓝 (G.Φ pv) :=
          (restricted.continuousAt_symm (by rwa [hΦpv])).preimage_mem_nhds
            (by rw [hsymm_pv]
                exact (hstrict_pv.toOpenPartialHomeomorph G.Φ).open_source.mem_nhds
                  hstrict_pv.mem_toOpenPartialHomeomorph_source)
        exact Filter.inter_mem h1 h2
      filter_upwards [h_ev_tgt] with z ⟨hz_tgt, hz_src⟩
      have h1 : G.Φ (restricted.symm z) = z := restricted.right_inv hz_tgt
      have h2 := (hstrict_pv.toOpenPartialHomeomorph G.Φ).left_inv hz_src
      change hstrict_pv.localInverse G.Φ equiv_pv pv (G.Φ (restricted.symm z)) =
        restricted.symm z at h2
      rw [h1] at h2
      exact h2.symm
    have hΦpv : G.Φ pv = (p, q) := restricted.right_inv hpq
    have hsymm_fd : HasStrictFDerivAt restricted.symm
        (equiv_pv.symm : Coord d × Coord d →L[ℝ] Coord d × Coord d) (p, q) := by
      rw [← hΦpv]
      exact hstrict_pv.to_localInverse.congr_of_eventuallyEq hsymm_eq.symm
    have hcomp := (hasFDerivAt_snd.comp (p, q) hsymm_fd.hasFDerivAt).comp q
      ((hasFDerivAt_const p q).prodMk (hasFDerivAt_id q))
    exact hcomp.differentiableAt
  exact
    { r_p := G.r
      r_v := G.r_v
      r_p_pos := G.hr_pos
      r_v_pos := G.r_v_pos
      r_p_lt := G.hr_lt
      geoFlow := G.geoFlow
      geoVel := G.geoVel
      jacPos := G.jacPos
      jacVel := G.jacVel
      mem_ball := fun _ hp _ hv _ ht => G.mem_ball hp hv ht
      init_pos := fun _ hp _ hv => G.init_pos hp hv
      init_vel := fun _ hp _ hv => G.init_vel hp hv
      deriv_pos := fun _ hp _ hv _ ht => G.deriv_pos hp hv ht
      deriv_vel := fun _ hp _ hv _ ht => G.deriv_vel hp hv ht
      const_speed := fun _ hp _ hv _ ht => G.const_speed hp hv ht
      rescale := fun _ hp _ hv _ hs _ ht => G.rescale hp hv hs ht
      jac_init_pos := fun _ hp _ hv => G.jac_init_pos hp hv
      jac_init_vel := fun _ hp _ hv => G.jac_init_vel hp hv
      fderiv_pos := fun _ hp _ hv _ ht => G.fderiv_pos hp hv ht
      fderiv_vel := fun _ hp _ hv _ ht => G.fderiv_vel hp hv ht
      jac_deriv_pos := fun _ hp _ hv _ ht h => G.jac_deriv_pos hp hv ht h
      jac_cont := fun _ hp => G.jac_cont hp
      exp_diffeo := restricted
      exp_diffeo_toFun := fun _ => rfl
      exp_diffeo_mem_source := ⟨hΦ_strict.mem_toOpenPartialHomeomorph_source, hcenter_good⟩
      exp_diffeo_source_sub := fun _ h => h.2.1.2
      exp_diffeo_contDiff_inv := hinv_diff }

end

end RawGeoFlow

/-- Construct `LocalExpData M` for any smooth `LocalMetric M`! -/
noncomputable def buildLocalExpData : LocalExpData M :=
  (Classical.choice (exists_rawGeoFlow M)).toLocalExpData

end LocalMetric

end LocalRiemannianMetric

end OMA.P_mo_386537

/-!
# Section 4: Gauss's Lemma, Local Non-Branching, and Complete Proof of `mo-386537`

This module completes Part 2 of `mo-386537` and assembles the full theorem:
1. **Gauss's Lemma** (`gauss_lemma`): for `p ∈ ball center r_p`, `v ∈ ball 0 r_v`, `h : Coord d`,
   `g(exp_p v)(D exp_p v v, D exp_p v h) = g(p)(v, h)` (proved by differentiating constant speed
   in `w` and substituting the Koszul identity).
2. **Radial & Angular Length Lower Bounds** inside a uniform normal neighborhood
   `W_p = exp_p(B_g(0, ρ))`:
   - `abs_sub_normAt_le_local_integral`: any `C¹` path in `W_p \ {p}` from `exp_p u` to `exp_p v`
     has local length `≥ |‖v‖_{g(p)} - ‖u‖_{g(p)}|`.
   - `annulus_pythagoras_local_integral`: on a compact annulus, any `C¹` path has length
     `≥ √((r_1 - r_0)² + (κ r_lo ‖e_1 - e_0‖)²)`.
3. **Pullback of any smooth Riemannian manifold `M` into a chart**:
   pulls `RiemannianBundle` + `IsContMDiffRiemannianBundle` back to a `LocalMetric d` around any
   `z : M`, proves `chart_dist_from_p` and `chart_midpoint_collinear`, and deduces
   `localNonBranching_of_smoothRiemannian`.
4. **Complete Part 2 & Full Assembly** (`part2_convex_implies_minimalLimit`, `mo_386537_solution`).
-/

namespace OMA.P_mo_386537

open Filter Topology Set Metric MeasureTheory Manifold Bundle
open OMA.S_mo_386537
open scoped Manifold ContDiff Topology ENNReal NNReal

/-! ### Part 4A: Gauss's Lemma & Local Normal-Ball Uniqueness in `(M : LocalMetric d)` -/

section GaussLemma

variable {d : ℕ} (M : LocalMetric d)

namespace LocalMetric.LocalExpData

variable {M} (E : M.LocalExpData)

/-- Convenience notation for the exponential map `exp_p(v) = geoFlow p v 1`. -/
noncomputable def exp (p v : Coord d) : Coord d := E.geoFlow p v 1

/-- Convenience notation for `D_v (exp_p)(v) = jacPos p v 1`. -/
noncomputable def dexp (p v : Coord d) : Coord d →L[ℝ] Coord d := E.jacPos p v 1

lemma hasFDerivAt_exp {p v : Coord d} (hp : p ∈ ball M.center E.r_p)
    (hv : v ∈ ball (0 : Coord d) E.r_v) :
    HasFDerivAt (fun w => E.exp p w) (E.dexp p v) v :=
  E.fderiv_pos p hp v hv 1 ⟨zero_le_one, le_rfl⟩

/-- Differentiating `geoFlow p (s • v) 1 = geoFlow p v s` at `s = 1` gives
`dexp p v v = geoVel p v 1`. -/
lemma dexp_self {p v : Coord d} (hp : p ∈ ball M.center E.r_p)
    (hv : v ∈ ball (0 : Coord d) E.r_v) :
    E.dexp p v v = E.geoVel p v 1 := by
  have h1 : HasDerivWithinAt (fun s : ℝ => E.geoFlow p (s • v) 1) (E.dexp p v v) (Icc 0 1) 1 := by
    have hsmul : HasDerivWithinAt (fun s : ℝ => s • v) v (Icc 0 1) 1 := by
      simpa using (hasDerivWithinAt_id (1 : ℝ) (Icc 0 1)).smul_const v
    have hfd : HasFDerivAt (fun w => E.exp p w) (E.dexp p v) ((1 : ℝ) • v) := by
      rw [one_smul]; exact E.hasFDerivAt_exp hp hv
    exact hfd.comp_hasDerivWithinAt 1 hsmul
  have h2 : HasDerivWithinAt (fun s : ℝ => E.geoFlow p v s) (E.geoVel p v 1) (Icc 0 1) 1 :=
    E.deriv_pos p hp v hv 1 ⟨zero_le_one, le_rfl⟩
  have heq : Set.EqOn (fun s : ℝ => E.geoFlow p (s • v) 1) (fun s : ℝ => E.geoFlow p v s)
      (Icc 0 1) := by
    intro s hs
    simpa [mul_one] using E.rescale p hp v hv s hs 1 ⟨zero_le_one, le_rfl⟩
  have h1' : HasDerivWithinAt (fun s : ℝ => E.geoFlow p v s) (E.dexp p v v) (Icc 0 1) 1 :=
    h1.congr heq.symm (heq.symm ⟨zero_le_one, le_rfl⟩)
  have hU := uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩
  exact (h1'.derivWithin hU).symm.trans (h2.derivWithin hU)

/-- **Gauss's Lemma**: along any geodesic `c(t) = geoFlow p v t`,
`g(c(t))(c'(t), J(t)) = t * g(p)(v, h)`. -/
theorem gauss_lemma_time {p v : Coord d} (hp : p ∈ ball M.center E.r_p)
    (hv : v ∈ ball (0 : Coord d) E.r_v) (h : Coord d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    M.g (E.geoFlow p v t) (E.geoVel p v t) (E.jacPos p v t h) = t * M.g p v h := by
  let f : ℝ → ℝ := fun τ => M.g (E.geoFlow p v τ) (E.geoVel p v τ) (E.jacPos p v τ h)
  have hvar : ∀ τ ∈ Icc (0 : ℝ) 1,
      fderiv ℝ M.g (E.geoFlow p v τ) (E.jacPos p v τ h) (E.geoVel p v τ) (E.geoVel p v τ) +
        2 * M.g (E.geoFlow p v τ) (E.geoVel p v τ) (E.jacVel p v τ h) = 2 * M.g p v h := by
    intro τ hτ
    have hmem : E.geoFlow p v τ ∈ ball M.center M.rad :=
      ball_subset_ball (half_lt_self M.rad_pos).le (E.mem_ball p hp v hv τ hτ)
    have hpmem : p ∈ ball M.center M.rad := ball_subset_ball E.r_p_lt.le hp
    have hline : HasDerivAt (fun s : ℝ => v + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add v
    have hpos_d : HasDerivAt (fun s : ℝ => E.geoFlow p (v + s • h) τ) (E.jacPos p v τ h) 0 := by
      have hfd : HasFDerivAt (fun w => E.geoFlow p w τ) (E.jacPos p v τ) (v + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]; exact E.fderiv_pos p hp v hv τ hτ
      exact hfd.comp_hasDerivAt 0 hline
    have hvel_d : HasDerivAt (fun s : ℝ => E.geoVel p (v + s • h) τ) (E.jacVel p v τ h) 0 := by
      have hfd : HasFDerivAt (fun w => E.geoVel p w τ) (E.jacVel p v τ) (v + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]; exact E.fderiv_vel p hp v hv τ hτ
      exact hfd.comp_hasDerivAt 0 hline
    have hLHS : HasDerivAt
        (fun s : ℝ => M.g (E.geoFlow p (v + s • h) τ)
          (E.geoVel p (v + s • h) τ) (E.geoVel p (v + s • h) τ))
        (fderiv ℝ M.g (E.geoFlow p v τ) (E.jacPos p v τ h) (E.geoVel p v τ) (E.geoVel p v τ) +
          M.g (E.geoFlow p v τ) (E.jacVel p v τ h) (E.geoVel p v τ) +
          M.g (E.geoFlow p v τ) (E.geoVel p v τ) (E.jacVel p v τ h)) 0 := by
      have hd := M.hasDerivWithinAt_g (s := Set.univ) (t := 0)
        (by simpa using hmem)
        hpos_d.hasDerivWithinAt hvel_d.hasDerivWithinAt hvel_d.hasDerivWithinAt
      rw [hasDerivWithinAt_univ, zero_smul, add_zero] at hd
      exact hd
    have hRHS : HasDerivAt (fun s : ℝ => M.g p (v + s • h) (v + s • h))
        (M.g p h v + M.g p v h) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => M.g p (v + s • h)) (M.g p h) 0 :=
        (M.g p).hasFDerivAt.comp_hasDerivAt 0 hline
      have h2 := h1.clm_apply hline
      rw [zero_smul, add_zero] at h2
      exact h2
    have hev : (fun s : ℝ => M.g (E.geoFlow p (v + s • h) τ)
          (E.geoVel p (v + s • h) τ) (E.geoVel p (v + s • h) τ)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => M.g p (v + s • h) (v + s • h)) := by
      have hnhds : (fun s : ℝ => v + s • h) ⁻¹' ball (0 : Coord d) E.r_v ∈ 𝓝 (0 : ℝ) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa using hv))
      filter_upwards [hnhds] with s hs
      exact E.const_speed p hp (v + s • h) hs τ hτ
    have heq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
    have hsym1 := M.symm _ hmem (E.jacVel p v τ h) (E.geoVel p v τ)
    have hsym2 := M.symm p hpmem h v
    linarith
  have hf_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (M.g p v h) (Icc 0 1) τ := by
    intro τ hτ
    have hmem : E.geoFlow p v τ ∈ ball M.center M.rad :=
      ball_subset_ball (half_lt_self M.rad_pos).le (E.mem_ball p hp v hv τ hτ)
    have hd := M.hasDerivWithinAt_g hmem
      (E.deriv_pos p hp v hv τ hτ) (E.deriv_vel p hp v hv τ hτ)
      (E.jac_deriv_pos p hp v hv τ hτ h)
    have heq : fderiv ℝ M.g (E.geoFlow p v τ) (E.geoVel p v τ) (E.geoVel p v τ)
          (E.jacPos p v τ h) +
        M.g (E.geoFlow p v τ) (-M.christoffel (E.geoFlow p v τ) (E.geoVel p v τ) (E.geoVel p v τ))
          (E.jacPos p v τ h) +
        M.g (E.geoFlow p v τ) (E.geoVel p v τ) (E.jacVel p v τ h) = M.g p v h := by
      simp only [map_neg, neg_apply, M.g_christoffel hmem]
      linarith [hvar τ hτ]
    rwa [heq] at hd
  let g_diff : ℝ → ℝ := fun τ => f τ - τ * M.g p v h
  have hg_d0 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g_diff 0 (Icc 0 1) τ := by
    intro τ hτ
    have hlin : HasDerivWithinAt (fun u : ℝ => u * M.g p v h) (M.g p v h) (Icc 0 1) τ := by
      simpa using (hasDerivWithinAt_id τ (Icc 0 1)).mul_const (M.g p v h)
    have hsub := (hf_deriv τ hτ).sub hlin
    rw [Pi.sub_def, sub_self] at hsub
    exact hsub
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun τ hτ => (hg_d0 τ hτ).differentiableWithinAt)
    (fun τ hτ => by
      have hfd := (hg_d0 τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
      rw [hfd]; ext; simp)
    ⟨le_rfl, zero_le_one⟩ ht
  have hf0 : f 0 = 0 := by simp [f, E.jac_init_pos p hp v hv]
  dsimp [g_diff] at hconst
  rw [hf0, zero_mul, sub_zero] at hconst
  linarith

/-- **Gauss's Lemma at `t = 1`**: `g(exp_p v)(D exp_p v v, D exp_p v h) = g(p)(v, h)`. -/
theorem gauss_lemma {p v : Coord d} (hp : p ∈ ball M.center E.r_p)
    (hv : v ∈ ball (0 : Coord d) E.r_v) (h : Coord d) :
    M.g (E.exp p v) (E.dexp p v v) (E.dexp p v h) = M.g p v h := by
  rw [E.dexp_self hp hv]
  simpa [exp, dexp] using E.gauss_lemma_time hp hv h ⟨zero_le_one, le_rfl⟩

/-- Uniform coercivity constants `0 < c_low ≤ C_hi` for `M.normAt` on a closed ball
`closedBall M.center R₁ ⊆ ball M.center M.rad`. -/
lemma exists_uniform_coercivity {R₁ : ℝ} (hR₁_pos : 0 < R₁) (hR₁_lt : R₁ < M.rad) :
    ∃ (c_low C_hi : ℝ), 0 < c_low ∧ c_low ≤ C_hi ∧
      ∀ x ∈ closedBall M.center R₁, ∀ v : Coord d,
        c_low * ‖v‖ ≤ M.normAt x v ∧ M.normAt x v ≤ C_hi * ‖v‖ := by
  by_cases hd0 : d = 0
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun x _ v => ?_⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 (hd0 ▸ i)
    simp [hv0, LocalMetric.normAt]
  · have hS_ne : (sphere (0 : Coord d) 1).Nonempty := by
      have hpos : 0 < d := Nat.pos_of_ne_zero hd0
      refine ⟨EuclideanSpace.single ⟨0, hpos⟩ 1, ?_⟩
      rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp
    let K : Set (Coord d × Coord d) := closedBall M.center R₁ ×ˢ sphere (0 : Coord d) 1
    have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hK_ne : K.Nonempty := (nonempty_closedBall.mpr hR₁_pos.le).prod hS_ne
    have hcont : ContinuousOn (fun xv : Coord d × Coord d => M.g xv.1 xv.2 xv.2) K := by
      have hg_cont : ContinuousOn (fun xv : Coord d × Coord d => M.g xv.1) K :=
        (M.smooth.continuousOn.mono (closedBall_subset_ball hR₁_lt)).comp
          continuous_fst.continuousOn (fun xv hxv => hxv.1)
      exact (hg_cont.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
    obtain ⟨p_min, hp_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
    obtain ⟨p_max, hp_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
    have hp_min_ne : p_min.2 ≠ 0 := by
      intro h0
      have := hp_min.2
      rw [mem_sphere, dist_zero_right, h0, norm_zero] at this
      norm_num at this
    have hmin_pos : 0 < M.g p_min.1 p_min.2 p_min.2 :=
      M.pos p_min.1 (closedBall_subset_ball hR₁_lt hp_min.1) p_min.2 hp_min_ne
    have hmax_ge : M.g p_min.1 p_min.2 p_min.2 ≤ M.g p_max.1 p_max.2 p_max.2 := hmax hp_min
    let c_low : ℝ := Real.sqrt (M.g p_min.1 p_min.2 p_min.2)
    let C_hi : ℝ := Real.sqrt (M.g p_max.1 p_max.2 p_max.2)
    refine ⟨c_low, C_hi, Real.sqrt_pos.mpr hmin_pos, Real.sqrt_le_sqrt hmax_ge, fun x hx v => ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0, LocalMetric.normAt]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : Coord d := ‖v‖⁻¹ • v
      have hu : u ∈ sphere (0 : Coord d) 1 := by
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
          inv_mul_cancel₀ hvn.ne']
      have hgu_lo : M.g p_min.1 p_min.2 p_min.2 ≤ M.g x u u := hmin (Set.mk_mem_prod hx hu)
      have hgu_hi : M.g x u u ≤ M.g p_max.1 p_max.2 p_max.2 := hmax (Set.mk_mem_prod hx hu)
      have hv_eq : v = ‖v‖ • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
      have hx_ball : x ∈ ball M.center M.rad := closedBall_subset_ball hR₁_lt hx
      have hnu : M.normAt x v = Real.sqrt (M.g x u u) * ‖v‖ := by
        conv_lhs => rw [hv_eq]
        rw [M.normAt_smul hx_ball ‖v‖ u, abs_of_pos hvn, mul_comm]
        rfl
      rw [hnu]
      exact ⟨mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgu_lo) hvn.le,
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgu_hi) hvn.le⟩

/-- Pointwise orthogonal decomposition from Gauss's Lemma:
for `p ∈ ball center r_p`, `v ∈ ball 0 r_v` (`v ≠ 0`), and any tangent vector `w : Coord d`,
writing `r = M.normAt p v > 0`, `r' = M.g p v w / r`, and `w_⊥ = w - (r' / r) • v`:
`M.g (exp p v) (dexp p v w) (dexp p v w) = r' ^ 2 + M.g (exp p v) (dexp p v w_⊥) (dexp p v w_⊥)`. -/
lemma gauss_pythagoras {p v : Coord d} (hp : p ∈ ball M.center E.r_p)
    (hv : v ∈ ball (0 : Coord d) E.r_v) (hv0 : v ≠ 0) (w : Coord d) :
    let r := M.normAt p v
    let lam := M.g p v w / M.g p v v
    let w_perp := w - lam • v
    M.g (E.exp p v) (E.dexp p v w) (E.dexp p v w) =
      (M.g p v w / r) ^ 2 + M.g (E.exp p v) (E.dexp p v w_perp) (E.dexp p v w_perp) := by
  intro r lam w_perp
  have hpmem : p ∈ ball M.center M.rad := ball_subset_ball E.r_p_lt.le hp
  have hexp_mem : E.exp p v ∈ ball M.center M.rad :=
    ball_subset_ball (half_lt_self M.rad_pos).le (E.mem_ball p hp v hv 1 ⟨zero_le_one, le_rfl⟩)
  have hgvv_pos : 0 < M.g p v v := M.pos p hpmem v hv0
  have hr_sq : r ^ 2 = M.g p v v := M.normAt_sq hpmem v
  have hw_eq : w = lam • v + w_perp := by dsimp [w_perp]; abel
  have horth_p : M.g p v w_perp = 0 := by
    dsimp [w_perp, lam]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hgvv_pos.ne', sub_self]
  have horth_e : M.g (E.exp p v) (E.dexp p v v) (E.dexp p v w_perp) = 0 := by
    rw [E.gauss_lemma hp hv w_perp, horth_p]
  have hdiag_e : M.g (E.exp p v) (E.dexp p v v) (E.dexp p v v) = M.g p v v :=
    E.gauss_lemma hp hv v
  conv_lhs => rw [hw_eq]
  rw [map_add, map_smul]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [M.symm _ hexp_mem (E.dexp p v w_perp) (E.dexp p v v), horth_e, hdiag_e]
  have hterm : lam * (lam * M.g p v v) = (M.g p v w / r) ^ 2 := by
    dsimp [lam]
    rw [div_pow, hr_sq]
    field_simp [hgvv_pos.ne']
  linarith

end LocalMetric.LocalExpData

end GaussLemma

/-! ### Part 4B: Radial and Annular Integral Lower Bounds -/

section LocalIntegralBounds

/-- Helper: if `β : ℝ → Coord d` is differentiable at `t` with `β t ≠ 0`, then
`r(τ) = M.normAt p (β τ)` has derivative `M.g p (β t) β' / r(t)`. -/
private lemma hasDerivAt_normAt {d : ℕ} (M : LocalMetric d) {p : Coord d}
    (hp : p ∈ ball M.center M.rad) {β : ℝ → Coord d} {β' : Coord d} {t : ℝ}
    (hβ : HasDerivAt β β' t) (hβ0 : β t ≠ 0) :
    HasDerivAt (fun τ => M.normAt p (β τ)) (M.g p (β t) β' / M.normAt p (β t)) t := by
  have hq : HasDerivAt (fun τ => M.g p (β τ) (β τ)) (2 * M.g p (β t) β') t := by
    have h1 : HasDerivAt (fun τ => M.g p (β τ)) (M.g p β') t :=
      (M.g p).hasFDerivAt.comp_hasDerivAt t hβ
    have h2 := h1.clm_apply hβ
    have heq : M.g p β' (β t) + M.g p (β t) β' = 2 * M.g p (β t) β' := by
      rw [M.symm p hp β' (β t)]; ring
    rwa [heq] at h2
  have hpos : M.g p (β t) (β t) ≠ 0 := (M.pos p hp (β t) hβ0).ne'
  have hsq := hq.sqrt hpos
  have heq2 : 2 * M.g p (β t) β' / (2 * Real.sqrt (M.g p (β t) (β t))) =
      M.g p (β t) β' / M.normAt p (β t) := by
    dsimp [LocalMetric.normAt]
    field_simp [(M.normAt_pos hp hβ0).ne']
  rwa [heq2] at hsq

/-- FTC lower bound for `|r(b) - r(a)|` along a `C¹` curve `α` inside `W_p \ {p}` on `[a, b]`. -/
private lemma abs_sub_normAt_le_local_integral {d : ℕ} {M : LocalMetric d}
    (E : M.LocalExpData) {p : Coord d} (hp : p ∈ ball M.center E.r_p)
    {α : ℝ → Coord d} {a b : ℝ} (hab : a ≤ b)
    (hα_cd : ContDiffOn ℝ 1 α (Icc a b))
    (hα_tgt : ∀ t ∈ Icc a b, (p, α t) ∈ E.exp_diffeo.target)
    (hβ_ne : ∀ t ∈ Icc a b, (E.exp_diffeo.symm (p, α t)).2 ≠ 0) :
    |M.normAt p (E.exp_diffeo.symm (p, α b)).2 - M.normAt p (E.exp_diffeo.symm (p, α a)).2| ≤
      ∫ t in a..b, M.normAt (α t) (deriv α t) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpmem : p ∈ ball M.center M.rad := ball_subset_ball E.r_p_lt.le hp
  let β : ℝ → Coord d := fun t => (E.exp_diffeo.symm (p, α t)).2
  have hβ_mem : ∀ t ∈ Icc a b, β t ∈ ball (0 : Coord d) E.r_v := fun t ht =>
    (E.exp_diffeo_source_sub (E.exp_diffeo.map_target (hα_tgt t ht))).2
  have hα_eq_exp : ∀ t ∈ Icc a b, E.exp p (β t) = α t := by
    intro t ht
    have hinv := E.exp_diffeo.right_inv (hα_tgt t ht)
    have h1 := E.exp_diffeo_toFun (E.exp_diffeo.symm (p, α t))
    rw [hinv] at h1
    have hf1 : (E.exp_diffeo.symm (p, α t)).1 = p := (congrArg Prod.fst h1).symm
    have hf2 : E.geoFlow (E.exp_diffeo.symm (p, α t)).1 (β t) 1 = α t := (congrArg Prod.snd h1).symm
    rw [hf1] at hf2
    exact hf2
  have hα_cont : ContinuousOn α (Icc a b) := hα_cd.continuousOn
  have hβ_cont : ContinuousOn β (Icc a b) := by
    intro t ht
    have h1 : ContinuousAt (fun y => (E.exp_diffeo.symm (p, y)).2) (α t) :=
      (E.exp_diffeo_contDiff_inv p hp (α t) (hα_tgt t ht)).continuousAt
    exact h1.comp_continuousWithinAt (hα_cont t ht)
  have hderiv_β : ∀ t ∈ Ioo a b, DifferentiableAt ℝ β t := by
    intro t ht
    have hα_diff : DifferentiableAt ℝ α t :=
      (hα_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    exact (E.exp_diffeo_contDiff_inv p hp (α t) (hα_tgt t (Ioo_subset_Icc_self ht))).comp t hα_diff
  have hr_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun τ => M.normAt p (β τ)) (M.g p (β t) (deriv β t) / M.normAt p (β t)) t :=
    fun t ht => hasDerivAt_normAt M hpmem (hderiv_β t ht).hasDerivAt
      (hβ_ne t (Ioo_subset_Icc_self ht))
  have hpt_le : ∀ t ∈ Ioo a b,
      |M.g p (β t) (deriv β t) / M.normAt p (β t)| ≤ M.normAt (α t) (deriv α t) := by
    intro t ht
    have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hα_diff : DifferentiableAt ℝ α t :=
      (hα_cd.differentiableOn one_ne_zero t htI).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hchain : deriv α t = E.dexp p (β t) (deriv β t) := by
      have h1 : HasDerivAt (fun τ => E.exp p (β τ)) (E.dexp p (β t) (deriv β t)) t :=
        (E.hasFDerivAt_exp hp (hβ_mem t htI)).comp_hasDerivAt t (hderiv_β t ht).hasDerivAt
      have hev : (fun τ => E.exp p (β τ)) =ᶠ[𝓝 t] α := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ using hα_eq_exp τ hτ
      exact ((h1.congr_of_eventuallyEq hev.symm).unique hα_diff.hasDerivAt).symm
    have hpyth := E.gauss_pythagoras hp (hβ_mem t htI) (hβ_ne t htI) (deriv β t)
    dsimp only at hpyth
    rw [hα_eq_exp t htI] at hpyth
    have hα_mem : α t ∈ ball M.center M.rad := by
      rw [← hα_eq_exp t htI]
      exact ball_subset_ball (half_lt_self M.rad_pos).le
        (E.mem_ball p hp (β t) (hβ_mem t htI) 1 ⟨zero_le_one, le_rfl⟩)
    rw [hchain]
    have hperp_nn : 0 ≤ M.g (α t)
        (E.dexp p (β t) (deriv β t - (M.g p (β t) (deriv β t) / M.g p (β t) (β t)) • β t))
        (E.dexp p (β t) (deriv β t - (M.g p (β t) (deriv β t) / M.g p (β t) (β t)) • β t)) :=
      M.nonneg hα_mem _
    unfold LocalMetric.normAt at hpyth ⊢
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith
  have hα_mem_all : ∀ t ∈ Icc a b, α t ∈ ball M.center M.rad := fun t ht => by
    rw [← hα_eq_exp t ht]
    exact ball_subset_ball (half_lt_self M.rad_pos).le
      (E.mem_ball p hp (β t) (hβ_mem t ht) 1 ⟨zero_le_one, le_rfl⟩)
  have hspeed_int : IntervalIntegrable (fun t => M.normAt (α t) (deriv α t)) volume a b := by
    have hdw : ContinuousOn (derivWithin α (Icc a b)) (Icc a b) :=
      hα_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    let sw : ℝ → ℝ := fun t => M.normAt (α t) (derivWithin α (Icc a b) t)
    have hsw_cont : ContinuousOn sw (Icc a b) := by
      have hg : ContinuousOn (fun t => M.g (α t)) (Icc a b) :=
        M.smooth.continuousOn.comp hα_cont hα_mem_all
      exact Real.continuous_sqrt.comp_continuousOn ((hg.clm_apply hdw).clm_apply hdw)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine (hsw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp [sw, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hr'_int : IntervalIntegrable
      (fun t => M.g p (β t) (deriv β t) / M.normAt p (β t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have hmeas : AEStronglyMeasurable
        (fun t => M.g p (β t) (deriv β t) / M.normAt p (β t)) (volume.restrict (Ioo a b)) := by
      have hderiv_meas : Measurable (deriv (fun τ => M.normAt p (β τ))) := measurable_deriv _
      refine hderiv_meas.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hr_deriv t ht).deriv
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hspeed_int)
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact hpt_le t ht
  have hr_cont : ContinuousOn (fun t => M.normAt p (β t)) (Icc a b) := by
    have h1 : ContinuousOn (fun t => M.g p (β t) (β t)) (Icc a b) :=
      ((M.g p).continuous.comp_continuousOn hβ_cont).clm_apply hβ_cont
    exact Real.continuous_sqrt.comp_continuousOn h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hr_cont hr_deriv hr'_int
  have habs_int : |∫ t in a..b, M.g p (β t) (deriv β t) / M.normAt p (β t)| ≤
      ∫ t in a..b, |M.g p (β t) (deriv β t) / M.normAt p (β t)| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  rw [hftc] at habs_int
  have hmono : ∫ t in a..b, |M.g p (β t) (deriv β t) / M.normAt p (β t)| ≤
      ∫ t in a..b, M.normAt (α t) (deriv α t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hr'_int.abs)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hspeed_int)
      measurableSet_Ioo (fun t ht => hpt_le t ht)
  linarith

/-- Strengthened Pythagoras lower bound on a curve `α` staying inside a compact annulus
`r_lo ≤ M.normAt p (β t)` where `M.normAt (exp p w) (dexp p w ξ) ≥ κ * ‖ξ‖`. -/
private lemma annulus_pythagoras_local_integral {d : ℕ} {M : LocalMetric d}
    (E : M.LocalExpData) {p : Coord d} (hp : p ∈ ball M.center E.r_p)
    {α : ℝ → Coord d} (hα_cd : ContDiffOn ℝ 1 α (Icc 0 1))
    (hα_tgt : ∀ t ∈ Icc (0 : ℝ) 1, (p, α t) ∈ E.exp_diffeo.target)
    {r_lo κ : ℝ} (hr_lo : 0 < r_lo) (hκ : 0 < κ)
    (hlo : ∀ t ∈ Icc (0 : ℝ) 1, r_lo ≤ M.normAt p (E.exp_diffeo.symm (p, α t)).2)
    (hcoerc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ : Coord d,
      κ * ‖ξ‖ ≤ M.normAt (α t) (E.dexp p (E.exp_diffeo.symm (p, α t)).2 ξ)) :
    let β := fun t => (E.exp_diffeo.symm (p, α t)).2
    let e := fun t => (M.normAt p (β t))⁻¹ • β t
    Real.sqrt ((M.normAt p (β 1) - M.normAt p (β 0)) ^ 2 +
      (κ * r_lo * ‖e 1 - e 0‖) ^ 2) ≤
      ∫ t in (0 : ℝ)..1, M.normAt (α t) (deriv α t) := by
  intro β e
  have hpmem : p ∈ ball M.center M.rad := ball_subset_ball E.r_p_lt.le hp
  have hβ_ne : ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0 := by
    intro t ht h0
    have h1 := hlo t ht
    simp [β, h0, LocalMetric.normAt] at h1
    linarith
  have hβ_mem : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ ball (0 : Coord d) E.r_v := fun t ht =>
    (E.exp_diffeo_source_sub (E.exp_diffeo.map_target (hα_tgt t ht))).2
  have hα_eq_exp : ∀ t ∈ Icc (0 : ℝ) 1, E.exp p (β t) = α t := by
    intro t ht
    have hinv := E.exp_diffeo.right_inv (hα_tgt t ht)
    have h1 := E.exp_diffeo_toFun (E.exp_diffeo.symm (p, α t))
    rw [hinv] at h1
    have hf1 : (E.exp_diffeo.symm (p, α t)).1 = p := (congrArg Prod.fst h1).symm
    have hf2 : E.geoFlow (E.exp_diffeo.symm (p, α t)).1 (β t) 1 = α t := (congrArg Prod.snd h1).symm
    rw [hf1] at hf2
    exact hf2
  let A : ℝ := |M.normAt p (β 1) - M.normAt p (β 0)|
  let B : ℝ := κ * r_lo * ‖e 1 - e 0‖
  let R : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hReq : Real.sqrt ((M.normAt p (β 1) - M.normAt p (β 0)) ^ 2 +
      (κ * r_lo * ‖e 1 - e 0‖) ^ 2) = R := by simp [R, A, B, sq_abs]
  rw [hReq]
  by_cases hR0 : R = 0
  · rw [hR0]
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => M.normAt_nonneg _ _)
  have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
  -- Explicit unit dual functional on the Hilbert space Coord d realizing ‖e 1 - e 0‖!
  let φ_dir : Coord d →L[ℝ] ℝ :=
    if e 1 - e 0 = 0 then 0 else innerSL ℝ (‖e 1 - e 0‖⁻¹ • (e 1 - e 0))
  have hφ_norm : ‖φ_dir‖ ≤ 1 := by
    dsimp [φ_dir]
    split_ifs with h0
    · simp
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
      calc |inner ℝ (‖e 1 - e 0‖⁻¹ • (e 1 - e 0)) x|
          ≤ ‖‖e 1 - e 0‖⁻¹ • (e 1 - e 0)‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]
  have hφ_val : φ_dir (e 1 - e 0) = ‖e 1 - e 0‖ := by
    dsimp [φ_dir]
    split_ifs with h0
    · simp [h0]
    · rw [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr h0]
  let a : ℝ := A / R
  let b : ℝ := B / R
  have ha_nn : 0 ≤ a := div_nonneg (abs_nonneg _) hRpos.le
  have hb_nn : 0 ≤ b := div_nonneg (by positivity) hRpos.le
  have hab1 : a ^ 2 + b ^ 2 = 1 := by
    have hRsq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [a, b]
    rw [div_pow, div_pow, ← add_div, ← hRsq, div_self (pow_ne_zero 2 hRpos.ne')]
  have hα_cont : ContinuousOn α (Icc 0 1) := hα_cd.continuousOn
  have hβ_cont : ContinuousOn β (Icc 0 1) := fun t ht =>
    (E.exp_diffeo_contDiff_inv p hp (α t) (hα_tgt t ht)).continuousAt.comp_continuousWithinAt
      (hα_cont t ht)
  have hr_cont : ContinuousOn (fun t => M.normAt p (β t)) (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn
      (((M.g p).continuous.comp_continuousOn hβ_cont).clm_apply hβ_cont)
  have he_cont : ContinuousOn e (Icc 0 1) :=
    (hr_cont.inv₀ (fun t ht => (M.normAt_pos hpmem (hβ_ne t ht)).ne')).smul hβ_cont
  have hderiv_β : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ β t := fun t ht =>
    (E.exp_diffeo_contDiff_inv p hp (α t) (hα_tgt t (Ioo_subset_Icc_self ht))).comp t
      ((hα_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2))
  let r' : ℝ → ℝ := fun t => M.g p (β t) (deriv β t) / M.normAt p (β t)
  let e' : ℝ → Coord d := fun t =>
    (M.normAt p (β t))⁻¹ • (deriv β t - (M.g p (β t) (deriv β t) / M.g p (β t) (β t)) • β t)
  have hr_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun τ => M.normAt p (β τ)) (r' t) t :=
    fun t ht =>
      hasDerivAt_normAt M hpmem (hderiv_β t ht).hasDerivAt (hβ_ne t (Ioo_subset_Icc_self ht))
  have he_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt e (e' t) t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hr_pos : 0 < M.normAt p (β t) := M.normAt_pos hpmem (hβ_ne t htI)
    have hinv_d : HasDerivAt (fun τ => (M.normAt p (β τ))⁻¹)
        (-(r' t) / (M.normAt p (β t)) ^ 2) t := (hr_deriv t ht).inv hr_pos.ne'
    have hsm := hinv_d.smul (hderiv_β t ht).hasDerivAt
    have heq_e' : (M.normAt p (β t))⁻¹ • deriv β t + (-(r' t) / M.normAt p (β t) ^ 2) • β t =
        e' t := by
      have hrsq : M.normAt p (β t) ^ 2 = M.g p (β t) (β t) := M.normAt_sq hpmem (β t)
      dsimp [e', r']
      rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      rw [← hrsq]
      field_simp [hr_pos.ne']
    rw [heq_e'] at hsm
    exact hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      a * |r' t| + b * (κ * r_lo * |φ_dir (e' t)|) ≤ M.normAt (α t) (deriv α t) := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hα_diff : DifferentiableAt ℝ α t :=
      (hα_cd.differentiableOn one_ne_zero t htI).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hchain : deriv α t = E.dexp p (β t) (deriv β t) := by
      have h1 : HasDerivAt (fun τ => E.exp p (β τ)) (E.dexp p (β t) (deriv β t)) t :=
        (E.hasFDerivAt_exp hp (hβ_mem t htI)).comp_hasDerivAt t (hderiv_β t ht).hasDerivAt
      have hev : (fun τ => E.exp p (β τ)) =ᶠ[𝓝 t] α := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ using hα_eq_exp τ hτ
      exact ((h1.congr_of_eventuallyEq hev.symm).unique hα_diff.hasDerivAt).symm
    have hpyth := E.gauss_pythagoras hp (hβ_mem t htI) (hβ_ne t htI) (deriv β t)
    dsimp only at hpyth
    rw [hα_eq_exp t htI] at hpyth
    let w_perp := deriv β t - (M.g p (β t) (deriv β t) / M.g p (β t) (β t)) • β t
    have hw_eq : w_perp = M.normAt p (β t) • e' t := by
      dsimp [w_perp, e']
      rw [smul_smul, mul_inv_cancel₀ (M.normAt_pos hpmem (hβ_ne t htI)).ne', one_smul]
    have hφ_le : |φ_dir (e' t)| ≤ ‖e' t‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm φ_dir (e' t)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)
    have hperp_ge : κ * r_lo * |φ_dir (e' t)| ≤ M.normAt (α t) (E.dexp p (β t) w_perp) := by
      have h1 := hcoerc t htI w_perp
      have hwn : ‖w_perp‖ = M.normAt p (β t) * ‖e' t‖ := by
        rw [hw_eq, norm_smul, Real.norm_of_nonneg (M.normAt_nonneg _ _)]
      rw [hwn] at h1
      have h2 : r_lo * |φ_dir (e' t)| ≤ M.normAt p (β t) * ‖e' t‖ :=
        mul_le_mul (hlo t htI) hφ_le (abs_nonneg _) (M.normAt_nonneg _ _)
      have h3 : κ * r_lo * |φ_dir (e' t)| ≤ κ * (M.normAt p (β t) * ‖e' t‖) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hκ.le
      exact h3.trans h1
    have hα_mem : α t ∈ ball M.center M.rad := by
      rw [← hα_eq_exp t htI]
      exact ball_subset_ball (half_lt_self M.rad_pos).le
        (E.mem_ball p hp (β t) (hβ_mem t htI) 1 ⟨zero_le_one, le_rfl⟩)
    rw [hchain]
    apply Real.le_sqrt_of_sq_le
    rw [hpyth, ← M.normAt_sq hα_mem]
    set X := |r' t|
    set Y := M.normAt (α t) (E.dexp p (β t) w_perp)
    have hcs : (a * X + b * Y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (X ^ 2 + Y ^ 2) := by
      nlinarith [sq_nonneg (a * Y - b * X)]
    rw [hab1, one_mul] at hcs
    have hXsq : X ^ 2 = (M.g p (β t) (deriv β t) / M.normAt p (β t)) ^ 2 := sq_abs _
    have hmono : a * X + b * (κ * r_lo * |φ_dir (e' t)|) ≤ a * X + b * Y := by gcongr
    have hnn : 0 ≤ a * X + b * (κ * r_lo * |φ_dir (e' t)|) := by positivity
    nlinarith
  have hα_mem_all : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ ball M.center M.rad := fun t ht => by
    rw [← hα_eq_exp t ht]
    exact ball_subset_ball (half_lt_self M.rad_pos).le
      (E.mem_ball p hp (β t) (hβ_mem t ht) 1 ⟨zero_le_one, le_rfl⟩)
  have hspeed_int : IntervalIntegrable (fun t => M.normAt (α t) (deriv α t)) volume 0 1 := by
    have hdw : ContinuousOn (derivWithin α (Icc 0 1)) (Icc 0 1) :=
      hα_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    let sw : ℝ → ℝ := fun t => M.normAt (α t) (derivWithin α (Icc 0 1) t)
    have hsw_cont : ContinuousOn sw (Icc 0 1) :=
      Real.continuous_sqrt.comp_continuousOn
        (((M.smooth.continuousOn.comp hα_cont hα_mem_all).clm_apply hdw).clm_apply hdw)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine (hsw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht; simp [sw, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hr'_int : IntervalIntegrable r' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable r' (volume.restrict (Ioo 0 1)) :=
      (measurable_deriv (fun τ => M.normAt p (β τ))).aestronglyMeasurable.congr
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact (hr_deriv t ht).deriv)
    refine Integrable.mono'
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hspeed_int) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hα_diff : DifferentiableAt ℝ α t :=
      (hα_cd.differentiableOn one_ne_zero t htI).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hchain : deriv α t = E.dexp p (β t) (deriv β t) := by
      have h1 : HasDerivAt (fun τ => E.exp p (β τ)) (E.dexp p (β t) (deriv β t)) t :=
        (E.hasFDerivAt_exp hp (hβ_mem t htI)).comp_hasDerivAt t (hderiv_β t ht).hasDerivAt
      have hev : (fun τ => E.exp p (β τ)) =ᶠ[𝓝 t] α := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ using hα_eq_exp τ hτ
      exact ((h1.congr_of_eventuallyEq hev.symm).unique hα_diff.hasDerivAt).symm
    have hpyth := E.gauss_pythagoras hp (hβ_mem t htI) (hβ_ne t htI) (deriv β t)
    dsimp only at hpyth; rw [hα_eq_exp t htI] at hpyth
    rw [Real.norm_eq_abs, hchain]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, hpyth]
    linarith [M.nonneg (hα_mem_all t htI) (E.dexp p (β t)
      (deriv β t - (M.g p (β t) (deriv β t) / M.g p (β t) (β t)) • β t))]
  have he'_int : IntervalIntegrable (fun t => φ_dir (e' t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable (fun t => φ_dir (e' t)) (volume.restrict (Ioo 0 1)) :=
      (measurable_deriv (fun τ => φ_dir (e τ))).aestronglyMeasurable.congr
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact (φ_dir.hasFDerivAt.comp_hasDerivAt t (he_deriv t ht)).deriv)
    have hdom : IntegrableOn (fun t => (κ * r_lo)⁻¹ * M.normAt (α t) (deriv α t))
        (Ioo 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hspeed_int).const_mul _
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hα_diff : DifferentiableAt ℝ α t :=
      (hα_cd.differentiableOn one_ne_zero t htI).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hchain : deriv α t = E.dexp p (β t) (deriv β t) := by
      have h1 : HasDerivAt (fun τ => E.exp p (β τ)) (E.dexp p (β t) (deriv β t)) t :=
        (E.hasFDerivAt_exp hp (hβ_mem t htI)).comp_hasDerivAt t (hderiv_β t ht).hasDerivAt
      have hev : (fun τ => E.exp p (β τ)) =ᶠ[𝓝 t] α := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ using hα_eq_exp τ hτ
      exact ((h1.congr_of_eventuallyEq hev.symm).unique hα_diff.hasDerivAt).symm
    have hpyth := E.gauss_pythagoras hp (hβ_mem t htI) (hβ_ne t htI) (deriv β t)
    dsimp only at hpyth; rw [hα_eq_exp t htI] at hpyth
    let w_perp := deriv β t - (M.g p (β t) (deriv β t) / M.g p (β t) (β t)) • β t
    have hw_eq : w_perp = M.normAt p (β t) • e' t := by
      dsimp [w_perp, e']
      rw [smul_smul, mul_inv_cancel₀ (M.normAt_pos hpmem (hβ_ne t htI)).ne', one_smul]
    have hφ_le : |φ_dir (e' t)| ≤ ‖e' t‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm φ_dir (e' t)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)
    have h1 := hcoerc t htI w_perp
    have hwn : ‖w_perp‖ = M.normAt p (β t) * ‖e' t‖ := by
      rw [hw_eq, norm_smul, Real.norm_of_nonneg (M.normAt_nonneg _ _)]
    rw [hwn] at h1
    have h2 : κ * r_lo * |φ_dir (e' t)| ≤ M.normAt (α t) (E.dexp p (β t) w_perp) := by
      have h2' : r_lo * |φ_dir (e' t)| ≤ M.normAt p (β t) * ‖e' t‖ :=
        mul_le_mul (hlo t htI) hφ_le (abs_nonneg _) (M.normAt_nonneg _ _)
      have h2a : κ * r_lo * |φ_dir (e' t)| ≤ κ * (M.normAt p (β t) * ‖e' t‖) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2' hκ.le
      exact h2a.trans h1
    have h3 : M.normAt (α t) (E.dexp p (β t) w_perp) ≤ M.normAt (α t) (deriv α t) := by
      rw [hchain]
      unfold LocalMetric.normAt
      apply Real.sqrt_le_sqrt
      rw [hpyth]
      linarith [sq_nonneg (M.g p (β t) (deriv β t) / M.normAt p (β t))]
    have h4 : κ * r_lo * |φ_dir (e' t)| ≤ M.normAt (α t) (deriv α t) := h2.trans h3
    have hkr : 0 < κ * r_lo := mul_pos hκ hr_lo
    rw [← div_eq_inv_mul, le_div_iff₀' hkr]
    exact h4
  have hA : A ≤ ∫ t in (0 : ℝ)..1, |r' t| := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hr_cont
      hr_deriv hr'_int
    have habs := intervalIntegral.abs_integral_le_integral_abs (f := r') (μ := volume) zero_le_one
    rw [hftc] at habs; exact habs
  have hB : B ≤ ∫ t in (0 : ℝ)..1, κ * r_lo * |φ_dir (e' t)| := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (φ_dir.continuous.comp_continuousOn he_cont)
      (fun t ht => φ_dir.hasFDerivAt.comp_hasDerivAt t (he_deriv t ht)) he'_int
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (f := fun t => φ_dir (e' t)) (μ := volume) zero_le_one
    rw [hftc, Function.comp_apply, Function.comp_apply, ← map_sub, hφ_val,
      abs_of_nonneg (norm_nonneg _)] at habs
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left habs (by positivity)
  have hR_eq : R = a * A + b * B := by
    have hRsq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [a, b]; field_simp [hRpos.ne']; linarith
  calc R = a * A + b * B := hR_eq
    _ ≤ a * (∫ t in (0 : ℝ)..1, |r' t|) + b * (∫ t in (0 : ℝ)..1, κ * r_lo * |φ_dir (e' t)|) := by
        gcongr
    _ = ∫ t in (0 : ℝ)..1, (a * |r' t| + b * (κ * r_lo * |φ_dir (e' t)|)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hr'_int.abs.const_mul a)
            ((he'_int.abs.const_mul (κ * r_lo)).const_mul b)]
    _ ≤ ∫ t in (0 : ℝ)..1, M.normAt (α t) (deriv α t) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
        exact setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
            ((hr'_int.abs.const_mul a).add ((he'_int.abs.const_mul (κ * r_lo)).const_mul b)))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hspeed_int)
          measurableSet_Ioo (fun t ht => hpt t ht)

end LocalIntegralBounds

/-! ### Part 4C: Chart Pullback & Local Non-Branching of Smooth Riemannian Manifolds -/

section SmoothLocalNonBranching

/-- Bundled local chart pullback and uniform normal-ball data around a point `z : M` of a smooth
Riemannian manifold. Splitting this into a structure keeps every downstream lemma small and fast. -/
private structure ChartLocalData {d : ℕ} (M : Type) [MetricSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coord d) M] (z : M) where
  R₀ : ℝ
  hR₀_pos : 0 < R₀
  hR₀_sub : ball (extChartAt 𝓘(ℝ, Coord d) z z) R₀ ⊆ (extChartAt 𝓘(ℝ, Coord d) z).target
  LM : LocalMetric d
  hLM_center : LM.center = extChartAt 𝓘(ℝ, Coord d) z z
  hLM_rad : LM.rad = R₀
  hLM_apply : ∀ x u v, LM.g x u v =
    inner ℝ (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (extChartAt 𝓘(ℝ, Coord d) z).symm x u)
      (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (extChartAt 𝓘(ℝ, Coord d) z).symm x v)
  E : LM.LocalExpData
  r_p' : ℝ
  hr_p'_pos : 0 < r_p'
  hr_p'_lt_R₀ : r_p' < R₀
  hr_p'_le_rp : r_p' ≤ E.r_p
  c_low : ℝ
  hc_low_pos : 0 < c_low
  hcoerc_p : ∀ x ∈ closedBall (extChartAt 𝓘(ℝ, Coord d) z z) r_p', ∀ v : Coord d,
    c_low * ‖v‖ ≤ LM.normAt x v
  ρ : ℝ
  hρ_pos : 0 < ρ
  hBg_sub_src : ∀ p ∈ ball (extChartAt 𝓘(ℝ, Coord d) z z) r_p', ∀ v : Coord d,
    LM.normAt p v < ρ → (p, v) ∈ E.exp_diffeo.source
  r_sm : ℝ
  hr_sm_pos : 0 < r_sm
  hr_sm_sub : ball (extChartAt 𝓘(ℝ, Coord d) z z, extChartAt 𝓘(ℝ, Coord d) z z) r_sm ⊆
    E.exp_diffeo.target ∩
      (ball (extChartAt 𝓘(ℝ, Coord d) z z) r_p' ×ˢ ball (extChartAt 𝓘(ℝ, Coord d) z z) r_p') ∩
      { pq | LM.normAt pq.1 (E.exp_diffeo.symm pq).2 < ρ / 2 }

/-- Step 1: Pull back a smooth Riemannian metric around `z : M` into a `LocalMetric d`. -/
private lemma exists_chartLocalMetric {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [hCont : IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)] (z : M) :
    ∃ (R₀ : ℝ) (_ : 0 < R₀) (LM : LocalMetric d),
      ball (extChartAt 𝓘(ℝ, Coord d) z z) R₀ ⊆ (extChartAt 𝓘(ℝ, Coord d) z).target ∧
      LM.center = extChartAt 𝓘(ℝ, Coord d) z z ∧ LM.rad = R₀ ∧
      ∀ x u v, LM.g x u v =
        inner ℝ (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (extChartAt 𝓘(ℝ, Coord d) z).symm x u)
          (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) (extChartAt 𝓘(ℝ, Coord d) z).symm x v) := by
  let φ := extChartAt 𝓘(ℝ, Coord d) z
  let z₀ : Coord d := φ z
  have hz₀_tgt : z₀ ∈ φ.target := mem_extChartAt_target z
  have hφ_open_tgt : IsOpen φ.target := isOpen_extChartAt_target z
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hφ_open_tgt z₀ hz₀_tgt
  obtain ⟨g_M, _, hgM_eq⟩ := hCont.exists_contMDiff
  let g_loc : Coord d → (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) := fun x =>
    ((g_M (φ.symm x)).comp (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x)).flip.comp
      (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x)
  have hg_loc_apply : ∀ x u v, g_loc x u v =
      inner ℝ (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x u)
        (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x v) := by
    intro x u v
    change g_M (φ.symm x) (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x v)
      (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x u) = _
    rw [← hgM_eq, real_inner_comm]
  have hg_loc_symm : ∀ x ∈ ball z₀ R₀, ∀ u v, g_loc x u v = g_loc x v u := fun x _ u v => by
    rw [hg_loc_apply, hg_loc_apply, real_inner_comm]
  have hg_loc_pos : ∀ x ∈ ball z₀ R₀, ∀ v, v ≠ 0 → 0 < g_loc x v v := by
    intro x hx v hv
    rw [hg_loc_apply]
    apply real_inner_self_pos.mpr
    intro h0
    have hx_tgt : x ∈ φ.target := hR₀_sub hx
    have hinv_id : (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ (φ.symm x)).comp
        (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x) = ContinuousLinearMap.id ℝ (Coord d) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x :=
        (mdifferentiableOn_extChartAt_symm x hx_tgt).mdifferentiableAt
          (hφ_open_tgt.mem_nhds hx_tgt)
      have h2 : MDifferentiableAt 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ (φ.symm x) :=
        mdifferentiableAt_extChartAt (by simpa [φ] using φ.map_target hx_tgt)
      have hcomp := mfderiv_comp x h2 h1
      have hev : (φ ∘ φ.symm) =ᶠ[𝓝 x] id := by
        filter_upwards [hφ_open_tgt.mem_nhds hx_tgt] with y hy using φ.right_inv hy
      rw [← hcomp, hev.mfderiv_eq]
      exact mfderiv_id
    have hv' : v = 0 := by
      have h := congrArg (fun f : Coord d →L[ℝ] Coord d => f v) hinv_id
      change mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ (φ.symm x)
        (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x v) = v at h
      rw [h0, map_zero] at h
      exact h.symm
    exact hv hv'
  have hg_loc_smooth : ContDiffOn ℝ ∞ g_loc (ball z₀ R₀) := by
    have hscalar : ∀ u v : Coord d, ContDiffOn ℝ ∞ (fun x => g_loc x u v) (ball z₀ R₀) := by
      intro u v
      have hφs : ContMDiffOn 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) ∞ φ.symm (ball z₀ R₀) :=
        (contMDiffOn_extChartAt_symm z).mono hR₀_sub
      have htm : ContMDiffOn (𝓘(ℝ, Coord d).prod 𝓘(ℝ, Coord d))
          (𝓘(ℝ, Coord d).prod 𝓘(ℝ, Coord d)) ∞
          (tangentMapWithin 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm (ball z₀ R₀))
          (Bundle.TotalSpace.proj ⁻¹' ball z₀ R₀) :=
        hφs.contMDiffOn_tangentMapWithin (by simp) isOpen_ball.uniqueMDiffOn
      have hsec : ∀ w : Coord d,
          ContMDiffOn 𝓘(ℝ, Coord d) (𝓘(ℝ, Coord d).prod 𝓘(ℝ, Coord d)) ∞
            (fun x : Coord d =>
              TotalSpace.mk' (Coord d) (φ.symm x)
                (mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm x w))
            (ball z₀ R₀) := by
        intro w
        let s_w : ∀ x : Coord d, TangentSpace 𝓘(ℝ, Coord d) x := fun _ => w
        have hin : ContMDiffOn 𝓘(ℝ, Coord d) (𝓘(ℝ, Coord d).prod 𝓘(ℝ, Coord d)) ∞
            (fun x : Coord d =>
              TotalSpace.mk' (Coord d) (E := TangentSpace 𝓘(ℝ, Coord d)) x (s_w x))
            (ball z₀ R₀) := by
          intro x _
          rw [contMDiffWithinAt_section]
          have htriv : (fun y : Coord d =>
              (trivializationAt (Coord d) (TangentSpace 𝓘(ℝ, Coord d)) x
                (TotalSpace.mk' (Coord d) (E := TangentSpace 𝓘(ℝ, Coord d)) y (s_w y))).2) =
              fun _ => w := by
            ext y
            simp [s_w]
          rw [htriv]
          exact contMDiffWithinAt_const (I := 𝓘(ℝ, Coord d)) (I' := 𝓘(ℝ, Coord d))
        have hcomp := htm.comp hin (fun x hx => hx)
        refine hcomp.congr fun x hx => ?_
        symm
        simp only [Function.comp_apply, tangentMapWithin, TotalSpace.mk',
          mfderivWithin_of_isOpen isOpen_ball hx]
        rfl
      have hinner := (hsec u).inner_bundle (hsec v)
      rw [← contMDiffOn_iff_contDiffOn]
      exact hinner.congr fun x _ => hg_loc_apply x u v
    have heq : g_loc = fun x => ∑ i : Fin d, ∑ j : Fin d,
        (g_loc x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
          ((EuclideanSpace.proj i : Coord d →L[ℝ] ℝ).smulRight
            (EuclideanSpace.proj j : Coord d →L[ℝ] ℝ)) := by
      ext x u v
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, PiLp.proj_apply]
      have hu : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hu, hv]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hscalar _ _).smul contDiffOn_const
  exact ⟨R₀, hR₀_pos, ⟨z₀, R₀, hR₀_pos, g_loc, hg_loc_smooth, hg_loc_symm, hg_loc_pos⟩,
    hR₀_sub, rfl, rfl, hg_loc_apply⟩

/-- Step 2: Build `ChartLocalData M z` from `exists_chartLocalMetric` and `buildLocalExpData`. -/
private lemma exists_chartLocalData {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coord d) M] (z : M) :
    Nonempty (ChartLocalData (d := d) M z) := by
  let φ := extChartAt 𝓘(ℝ, Coord d) z
  let z₀ : Coord d := φ z
  obtain ⟨R₀, hR₀_pos, LM, hR₀_sub, hLM_center, hLM_rad, hLM_apply⟩ :=
    exists_chartLocalMetric (d := d) z
  let E : LM.LocalExpData := LM.buildLocalExpData
  have hmem_src : (z₀, (0 : Coord d)) ∈ E.exp_diffeo.source := by
    dsimp only [z₀, φ]; rw [← hLM_center]; exact E.exp_diffeo_mem_source
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp E.exp_diffeo.open_source (z₀, 0) hmem_src
  let r_p' : ℝ := min (r₁ / 2) (min (E.r_p / 2) (R₀ / 4))
  have hr_p'_pos : 0 < r_p' :=
    lt_min (half_pos hr₁_pos) (lt_min (half_pos E.r_p_pos) (by positivity))
  have hr_p'_lt_R₀ : r_p' < R₀ := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hr_p'_le_rp : r_p' ≤ E.r_p := le_trans (min_le_right _ _)
    (le_trans (min_le_left _ _) (half_lt_self E.r_p_pos).le)
  obtain ⟨c_low, _, hc_low_pos, _, hcoerc_p⟩ :=
    LocalMetric.LocalExpData.exists_uniform_coercivity (M := LM) hr_p'_pos (by rwa [hLM_rad])
  let ρ : ℝ := c_low * (r₁ / 2)
  have hρ_pos : 0 < ρ := mul_pos hc_low_pos (half_pos hr₁_pos)
  have hBg_sub_src : ∀ p ∈ ball z₀ r_p', ∀ v : Coord d, LM.normAt p v < ρ →
      (p, v) ∈ E.exp_diffeo.source := by
    intro p hp v hv
    apply hr₁_sub
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_lt_of_le hp (le_trans (min_le_left _ _) (half_lt_self hr₁_pos).le), ?_⟩
    rw [dist_zero_right]
    have hp_cb : p ∈ closedBall LM.center r_p' := by
      rw [hLM_center]; exact ball_subset_closedBall hp
    have h1 := (hcoerc_p p hp_cb v).1
    have h2 : c_low * ‖v‖ < c_low * (r₁ / 2) := lt_of_le_of_lt h1 hv
    have h3 : ‖v‖ < r₁ / 2 := (mul_lt_mul_iff_right₀ hc_low_pos).mp h2
    exact lt_trans h3 (half_lt_self hr₁_pos)
  have h0_img : E.exp_diffeo (z₀, 0) = (z₀, z₀) := by
    rw [E.exp_diffeo_toFun]
    have hsrc := E.exp_diffeo_source_sub hmem_src
    have hres := E.rescale z₀ hsrc.1 0 hsrc.2 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_smul, zero_mul, E.init_pos z₀ hsrc.1 0 hsrc.2] at hres
    exact Prod.ext rfl hres
  have hz₀_pair_tgt : (z₀, z₀) ∈ E.exp_diffeo.target := by
    rw [← h0_img]; exact E.exp_diffeo.map_source hmem_src
  have hsymm_cont_z₀ : ContinuousAt (fun pq : Coord d × Coord d =>
      LM.normAt pq.1 (E.exp_diffeo.symm pq).2) (z₀, z₀) := by
    have hs := E.exp_diffeo.continuousAt_symm hz₀_pair_tgt
    have hz₀_b : z₀ ∈ ball LM.center LM.rad := by
      rw [hLM_center, hLM_rad]; exact mem_ball_self hR₀_pos
    have hg : ContinuousAt (fun pq : Coord d × Coord d => LM.g pq.1) (z₀, z₀) :=
      ContinuousAt.comp (g := LM.g) (f := Prod.fst)
        (LM.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀_b))
        continuous_fst.continuousAt
    have hv : ContinuousAt (fun pq : Coord d × Coord d => (E.exp_diffeo.symm pq).2) (z₀, z₀) :=
      continuous_snd.continuousAt.comp hs
    exact Real.continuous_sqrt.continuousAt.comp ((hg.clm_apply hv).clm_apply hv)
  have hsymm_val_z₀ : LM.normAt z₀ (E.exp_diffeo.symm (z₀, z₀)).2 = 0 := by
    have hli : E.exp_diffeo.symm (z₀, z₀) = (z₀, 0) := by
      rw [← h0_img]; exact E.exp_diffeo.left_inv hmem_src
    rw [hli]; simp [LocalMetric.normAt]
  have h_small_nhds : (E.exp_diffeo.target ∩ (ball z₀ r_p' ×ˢ ball z₀ r_p') ∩
      { pq | LM.normAt pq.1 (E.exp_diffeo.symm pq).2 < ρ / 2 }) ∈ 𝓝 (z₀, z₀) := by
    refine Filter.inter_mem (Filter.inter_mem (E.exp_diffeo.open_target.mem_nhds hz₀_pair_tgt)
      ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_self hr_p'_pos, mem_ball_self hr_p'_pos⟩)) ?_
    exact hsymm_cont_z₀.eventually
      (Iio_mem_nhds (by dsimp only; rw [hsymm_val_z₀]; exact half_pos hρ_pos))
  obtain ⟨r_sm, hr_sm_pos, hr_sm_sub⟩ := Metric.mem_nhds_iff.mp h_small_nhds
  exact ⟨{
    R₀ := R₀
    hR₀_pos := hR₀_pos
    hR₀_sub := hR₀_sub
    LM := LM
    hLM_center := hLM_center
    hLM_rad := hLM_rad
    hLM_apply := hLM_apply
    E := E
    r_p' := r_p'
    hr_p'_pos := hr_p'_pos
    hr_p'_lt_R₀ := hr_p'_lt_R₀
    hr_p'_le_rp := hr_p'_le_rp
    c_low := c_low
    hc_low_pos := hc_low_pos
    hcoerc_p := fun x hx v => (hcoerc_p x (by rwa [hLM_center]) v).1
    ρ := ρ
    hρ_pos := hρ_pos
    hBg_sub_src := hBg_sub_src
    r_sm := r_sm
    hr_sm_pos := hr_sm_pos
    hr_sm_sub := hr_sm_sub }⟩

/-- Step 3: Match `pathELength` on `M` with the local coordinate integral in `ChartLocalData`. -/
private lemma chart_pathELength_eq {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coord d) M] {z : M} (C : ChartLocalData M z)
    (α_M : ℝ → M) {a b : ℝ} (hab : a ≤ b)
    (hα_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord d) 1 α_M (Icc a b))
    (hα_mem : ∀ t ∈ Icc a b,
      α_M t ∈ (extChartAt 𝓘(ℝ, Coord d) z).source ∧
      extChartAt 𝓘(ℝ, Coord d) z (α_M t) ∈ ball (extChartAt 𝓘(ℝ, Coord d) z z) C.R₀) :
    pathELength 𝓘(ℝ, Coord d) α_M a b =
      ENNReal.ofReal (∫ t in a..b,
        C.LM.normAt (extChartAt 𝓘(ℝ, Coord d) z (α_M t))
          (deriv (fun s => extChartAt 𝓘(ℝ, Coord d) z (α_M s)) t)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let φ := extChartAt 𝓘(ℝ, Coord d) z
  let z₀ : Coord d := φ z
  have hφ_open_tgt : IsOpen φ.target := isOpen_extChartAt_target z
  let α : ℝ → Coord d := fun t => φ (α_M t)
  have hα_cd : ContDiffOn ℝ 1 α (Icc a b) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp hα_sm
      (fun t ht => by simpa [φ, extChartAt_source] using (hα_mem t ht).1)
  have hdw : ContinuousOn (derivWithin α (Icc a b)) (Icc a b) :=
    hα_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  let sw : ℝ → ℝ := fun t => C.LM.normAt (α t) (derivWithin α (Icc a b) t)
  have hsw_cont : ContinuousOn sw (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn
      (((C.LM.smooth.continuousOn.comp hα_cd.continuousOn (fun t ht => by
        rw [C.hLM_center, C.hLM_rad]; exact (hα_mem t ht).2)).clm_apply hdw).clm_apply hdw)
  have hsp_int : IntegrableOn (fun t => C.LM.normAt (α t) (deriv α t)) (Ioo a b) volume :=
    (hsw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => by simp [sw, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]) measurableSet_Ioo
  have hcongr_path : pathELength 𝓘(ℝ, Coord d) α_M a b =
      pathELength 𝓘(ℝ, Coord d) (φ.symm ∘ α) a b :=
    pathELength_congr fun t ht => (φ.left_inv (hα_mem t ht).1).symm
  rw [hcongr_path, pathELength_eq_lintegral_mfderiv_Ioo]
  have hcongr : ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord d) (φ.symm ∘ α) t 1‖ₑ =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (C.LM.normAt (α t) (deriv α t)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hα_diff : DifferentiableAt ℝ α t :=
      (hα_cd.differentiableOn one_ne_zero t htI).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord d) α t :=
      mdifferentiableAt_iff_differentiableAt.mpr hα_diff
    have hmd2 : MDifferentiableAt 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm (α t) :=
      (mdifferentiableOn_extChartAt_symm (α t) (C.hR₀_sub (hα_mem t htI).2)).mdifferentiableAt
        (hφ_open_tgt.mem_nhds (C.hR₀_sub (hα_mem t htI).2))
    have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord d) (φ.symm ∘ α) t 1 =
        mfderiv 𝓘(ℝ, Coord d) 𝓘(ℝ, Coord d) φ.symm (α t) (deriv α t) := by
      rw [mfderiv_comp t hmd2 hmd1, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      rfl
    rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, norm_eq_sqrt_real_inner, hchain]
    congr 1
    change Real.sqrt _ = Real.sqrt (C.LM.g (α t) (deriv α t) (deriv α t))
    rw [C.hLM_apply]
    rfl
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsp_int
    (ae_of_all _ fun t => C.LM.normAt_nonneg _ _),
    intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc,
    ← restrict_Ioo_eq_restrict_Icc]

/-- Step 4: Radial distance identity `dist (φ⁻¹ p) (φ⁻¹ (exp p v)) = LM.normAt p v` inside
the uniform normal neighborhood `B_g(p, ρ)`. -/
private lemma chart_dist_from_p {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [hRiem : IsRiemannianManifold 𝓘(ℝ, Coord d) M] {z : M} (C : ChartLocalData M z)
    {p : Coord d} (hp : p ∈ ball (extChartAt 𝓘(ℝ, Coord d) z z) C.r_p')
    {v : Coord d} (hv_lt : C.LM.normAt p v < C.ρ) :
    dist ((extChartAt 𝓘(ℝ, Coord d) z).symm p)
      ((extChartAt 𝓘(ℝ, Coord d) z).symm (C.E.exp p v)) = C.LM.normAt p v := by
  let φ := extChartAt 𝓘(ℝ, Coord d) z
  let z₀ : Coord d := φ z
  have hp_rp : p ∈ ball C.LM.center C.E.r_p := by
    rw [C.hLM_center]; exact ball_subset_ball C.hr_p'_le_rp hp
  have hp_rad : p ∈ ball C.LM.center C.LM.rad := by
    rw [C.hLM_center, C.hLM_rad]; exact ball_subset_ball C.hr_p'_lt_R₀.le hp
  have hv_src : (p, v) ∈ C.E.exp_diffeo.source := C.hBg_sub_src p hp v hv_lt
  have hv_rv : v ∈ ball (0 : Coord d) C.E.r_v := (C.E.exp_diffeo_source_sub hv_src).2
  -- Upper bound via the radial geodesic t ↦ φ.symm (geoFlow p v t) on [0, 1]
  have hupper : dist (φ.symm p) (φ.symm (C.E.exp p v)) ≤ C.LM.normAt p v := by
    let γ_loc : ℝ → Coord d := fun t => C.E.geoFlow p v t
    let γ_M : ℝ → M := fun t => φ.symm (γ_loc t)
    have hγ_loc_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_loc t ∈ ball z₀ C.R₀ := fun t ht => by
      have hm := C.E.mem_ball p hp_rp v hv_rv t ht
      rw [C.hLM_center, C.hLM_rad] at hm
      exact ball_subset_ball (half_lt_self C.hR₀_pos).le hm
    have hγ_loc_cd : ContDiffOn ℝ 1 γ_loc (Icc 0 1) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun t ht => (C.E.deriv_pos p hp_rp v hv_rv t ht).differentiableWithinAt, ?_⟩
      have hvel_cont : ContinuousOn (C.E.geoVel p v) (Icc 0 1) :=
        fun t ht => (C.E.deriv_vel p hp_rp v hv_rv t ht).continuousWithinAt
      exact hvel_cont.congr fun t ht =>
        (C.E.deriv_pos p hp_rp v hv_rv t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have h1le : (1 : WithTop ℕ∞) ≤ (∞ : ℕ∞ω) := by
      have h1 : (1 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) := by norm_cast
      rw [h1]; exact WithTop.coe_le_coe.mpr le_top
    have hγM_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord d) 1 γ_M (Icc 0 1) :=
      (((contMDiffOn_extChartAt_symm (n := (∞ : ℕ∞ω)) z).mono C.hR₀_sub).of_le h1le).comp
        (contMDiffOn_iff_contDiffOn.mpr hγ_loc_cd) hγ_loc_mem
    have hlen : pathELength 𝓘(ℝ, Coord d) γ_M 0 1 = ENNReal.ofReal (C.LM.normAt p v) := by
      have hpe := chart_pathELength_eq C γ_M zero_le_one hγM_sm (fun t ht => by
        have hm := hγ_loc_mem t ht
        refine ⟨φ.map_target (C.hR₀_sub hm), ?_⟩
        rw [show extChartAt 𝓘(ℝ, Coord d) z (γ_M t) = γ_loc t from φ.right_inv (C.hR₀_sub hm)]
        exact hm)
      rw [hpe]
      congr 1
      have hint : ∫ t in (0 : ℝ)..1,
            C.LM.normAt (φ (γ_M t)) (deriv (fun s => φ (γ_M s)) t) =
          ∫ _ in (0 : ℝ)..1, C.LM.normAt p v := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp only
        have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        have hφ_eq : (fun s => φ (γ_M s)) =ᶠ[𝓝 t] γ_loc := by
          filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
          exact φ.right_inv (C.hR₀_sub (hγ_loc_mem s hs))
        rw [hφ_eq.deriv_eq, φ.right_inv (C.hR₀_sub (hγ_loc_mem t htI))]
        have hdt : deriv γ_loc t = C.E.geoVel p v t :=
          ((C.E.deriv_pos p hp_rp v hv_rv t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
        rw [hdt]
        unfold LocalMetric.normAt
        rw [C.E.const_speed p hp_rp v hv_rv t htI]
      rw [hint]
      simp
    have hed : edist (φ.symm p) (φ.symm (C.E.exp p v)) ≤ pathELength 𝓘(ℝ, Coord d) γ_M 0 1 := by
      rw [hRiem.out]
      exact riemannianEDist_le_pathELength hγM_sm
        (by simp [γ_M, γ_loc, C.E.init_pos p hp_rp v hv_rv]) rfl zero_le_one
    rw [hlen] at hed
    rw [dist_edist, ← ENNReal.toReal_ofReal (C.LM.normAt_nonneg p v)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  -- Lower bound via first exit from W_p(normAt p v) + last zero + abs_sub_normAt_le_local_integral
  have hlower : C.LM.normAt p v ≤ dist (φ.symm p) (φ.symm (C.E.exp p v)) := by
    by_cases hv0 : v = 0
    · simp [hv0, LocalMetric.normAt, dist_nonneg]
    by_contra hlt
    push Not at hlt
    obtain ⟨L_r, hdist_Lr, hLr_v⟩ := exists_between hlt
    have hLr_pos : 0 < L_r := lt_of_le_of_lt dist_nonneg hdist_Lr
    have hed_lt : riemannianEDist 𝓘(ℝ, Coord d) (φ.symm p) (φ.symm (C.E.exp p v)) <
        ENNReal.ofReal L_r := by
      rw [← hRiem.out, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hLr_pos).mpr hdist_Lr
    obtain ⟨α_M, hα0, hα1, hα_sm, hα_len⟩ := exists_lt_of_riemannianEDist_lt hed_lt
    let U_cap : Set M := { x : M | x ∈ φ.source ∧ (p, φ x) ∈ C.E.exp_diffeo.target ∧
      C.LM.normAt p (C.E.exp_diffeo.symm (p, φ x)).2 < C.LM.normAt p v }
    have hφ_cont : ContinuousOn φ φ.source := by
      have hc := (contMDiffOn_extChartAt (I := 𝓘(ℝ, Coord d))
        (n := (∞ : ℕ∞ω)) (x := z)).continuousOn
      rwa [← extChartAt_source (I := 𝓘(ℝ, Coord d))] at hc
    have hU_open : IsOpen U_cap := by
      have h1 : IsOpen (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) :=
        hφ_cont.isOpen_inter_preimage (isOpen_extChartAt_source z)
          (C.E.exp_diffeo.open_target.preimage (continuous_const.prodMk continuous_id))
      let f_rad : M → ℝ := fun x => C.LM.normAt p (C.E.exp_diffeo.symm (p, φ x)).2
      have hf_cont : ContinuousOn f_rad
          (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) := by
        intro x ⟨hx_s, hx_t⟩
        have hφc : ContinuousWithinAt φ
            (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) x :=
          (hφ_cont x hx_s).mono inter_subset_left
        have hsc : ContinuousAt (fun y => (C.E.exp_diffeo.symm (p, y)).2) (φ x) :=
          (C.E.exp_diffeo_contDiff_inv p hp_rp (φ x) hx_t).continuousAt
        have hgc : Continuous (fun w : Coord d => C.LM.normAt p w) :=
          Real.continuous_sqrt.comp ((C.LM.g p).continuous.clm_apply continuous_id)
        exact (hgc.continuousAt.comp hsc).comp_continuousWithinAt hφc
      have heqU : U_cap = (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) ∩
          f_rad ⁻¹' Iio (C.LM.normAt p v) := by
        ext x
        simp only [U_cap, f_rad, mem_inter_iff, mem_preimage, mem_Iio, Set.mem_ofPred_eq]
        tauto
      rw [heqU]
      exact hf_cont.isOpen_inter_preimage h1 isOpen_Iio
    have hsrc0 : (p, (0 : Coord d)) ∈ C.E.exp_diffeo.source :=
      C.hBg_sub_src p hp 0 (by simp [LocalMetric.normAt, C.hρ_pos])
    have h0_eq : C.E.exp_diffeo (p, 0) = (p, p) := by
      rw [C.E.exp_diffeo_toFun]
      have hres := C.E.rescale p hp_rp 0 (C.E.exp_diffeo_source_sub hsrc0).2 0
        ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
      simp only [zero_smul, zero_mul,
        C.E.init_pos p hp_rp 0 (C.E.exp_diffeo_source_sub hsrc0).2] at hres
      exact Prod.ext rfl hres
    have h0_mem : α_M 0 ∈ U_cap := by
      rw [hα0]
      have hp_tgt : p ∈ φ.target := C.hR₀_sub (ball_subset_ball C.hr_p'_lt_R₀.le hp)
      refine ⟨φ.map_target hp_tgt, ?_, ?_⟩
      · rw [φ.right_inv hp_tgt, ← h0_eq]; exact C.E.exp_diffeo.map_source hsrc0
      · rw [φ.right_inv hp_tgt, ← h0_eq, C.E.exp_diffeo.left_inv hsrc0]
        simpa [LocalMetric.normAt] using C.LM.normAt_pos hp_rad hv0
    have h1_nmem : α_M 1 ∉ U_cap := by
      rw [hα1]
      rintro ⟨_, _, hlt_r⟩
      have hexp_b : C.E.exp p v ∈ ball z₀ C.R₀ := by
        have hm := C.E.mem_ball p hp_rp v hv_rv 1 ⟨zero_le_one, le_rfl⟩
        rw [C.hLM_center, C.hLM_rad] at hm
        exact ball_subset_ball (half_lt_self C.hR₀_pos).le hm
      rw [φ.right_inv (C.hR₀_sub hexp_b)] at hlt_r
      have heq_pv : C.E.exp_diffeo.symm (p, C.E.exp p v) = (p, v) := by
        have := C.E.exp_diffeo.left_inv hv_src; rwa [C.E.exp_diffeo_toFun] at this
      rw [heq_pv] at hlt_r
      exact lt_irrefl _ hlt_r
    let B_exit : Set ℝ := { t ∈ Icc (0 : ℝ) 1 | α_M t ∉ U_cap }
    have hB_closed : IsClosed B_exit :=
      hα_sm.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hU_open.isClosed_compl
    let t_hi : ℝ := sInf B_exit
    have ht_hi_mem : t_hi ∈ B_exit :=
      hB_closed.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, h1_nmem⟩ ⟨0, fun t ht => ht.1.1⟩
    have ht_hi_pos : 0 < t_hi := by
      by_contra h0
      have heq0 : t_hi = 0 := le_antisymm (not_lt.mp h0) ht_hi_mem.1.1
      rw [heq0] at ht_hi_mem
      exact ht_hi_mem.2 h0_mem
    have hK_bar_comp : IsCompact ({p} ×ˢ { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v }) := by
      refine isCompact_singleton.prod ?_
      have hclosed : IsClosed { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v } :=
        isClosed_le (Real.continuous_sqrt.comp ((C.LM.g p).continuous.clm_apply continuous_id))
          continuous_const
      have hsub : { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v } ⊆
          closedBall (0 : Coord d) (C.LM.normAt p v / C.c_low) := fun w hw => by
        rw [mem_closedBall, dist_zero_right]
        exact (le_div_iff₀' C.hc_low_pos).mpr
          ((C.hcoerc_p p (ball_subset_closedBall hp) w).trans hw)
      exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
    have hK_bar_sub : ({p} ×ˢ { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v }) ⊆
        C.E.exp_diffeo.source := fun ⟨p', w⟩ ⟨hp', hw⟩ => by
      have hp'_eq : p' = p := mem_singleton_iff.mp hp'
      subst p'
      exact C.hBg_sub_src p hp w (lt_of_le_of_lt hw hv_lt)
    have hK_img_comp : IsCompact ((fun pq : Coord d × Coord d => φ.symm pq.2) ''
        (C.E.exp_diffeo '' ({p} ×ˢ { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v }))) := by
      have h1 := hK_bar_comp.image_of_continuousOn
        (C.E.exp_diffeo.continuousOn_toFun.mono hK_bar_sub)
      refine h1.image_of_continuousOn
        ((continuousOn_extChartAt_symm z).comp continuous_snd.continuousOn ?_)
      rintro _ ⟨⟨p', w⟩, ⟨hp', hw⟩, rfl⟩
      have hp'_eq : p' = p := mem_singleton_iff.mp hp'
      subst p'
      change (C.E.exp_diffeo (p, w)).2 ∈ φ.target
      rw [C.E.exp_diffeo_toFun]
      have hw_rv := (C.E.exp_diffeo_source_sub (C.hBg_sub_src p hp w (lt_of_le_of_lt hw hv_lt))).2
      have hm := C.E.mem_ball p hp_rp w hw_rv 1 ⟨zero_le_one, le_rfl⟩
      rw [C.hLM_center, C.hLM_rad] at hm
      exact C.hR₀_sub (ball_subset_ball (half_lt_self C.hR₀_pos).le hm)
    have hbefore_K : ∀ t ∈ Ico (0 : ℝ) t_hi,
        α_M t ∈ (fun pq : Coord d × Coord d => φ.symm pq.2) ''
          (C.E.exp_diffeo '' ({p} ×ˢ { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v })) := by
      intro t ht
      have htU : α_M t ∈ U_cap := by
        by_contra hnot
        exact not_le.mpr ht.2 (csInf_le ⟨0, fun s hs => hs.1.1⟩
          ⟨⟨ht.1, ht.2.le.trans ht_hi_mem.1.2⟩, hnot⟩)
      obtain ⟨hs, htgt, hlt_r⟩ := htU
      let w := (C.E.exp_diffeo.symm (p, φ (α_M t))).2
      have hp_eq : (C.E.exp_diffeo.symm (p, φ (α_M t))).1 = p := by
        have h1 := C.E.exp_diffeo_toFun (C.E.exp_diffeo.symm (p, φ (α_M t)))
        rw [C.E.exp_diffeo.right_inv htgt] at h1
        exact (congrArg Prod.fst h1).symm
      refine ⟨(p, φ (α_M t)), ⟨(p, w), ⟨rfl, hlt_r.le⟩, ?_⟩, φ.left_inv hs⟩
      have hpair : (p, w) = C.E.exp_diffeo.symm (p, φ (α_M t)) := Prod.ext hp_eq.symm rfl
      rw [hpair, C.E.exp_diffeo.right_inv htgt]
    have ht_hi_K : α_M t_hi ∈ (fun pq : Coord d × Coord d => φ.symm pq.2) ''
        (C.E.exp_diffeo '' ({p} ×ˢ { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v })) := by
      let u : ℕ → ℝ := fun n => t_hi * (1 - 1 / ((n : ℝ) + 2))
      have hu_Ico : ∀ n, u n ∈ Ico (0 : ℝ) t_hi := fun n => by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact ⟨mul_nonneg ht_hi_pos.le (sub_nonneg.mpr hle1), by dsimp [u]; nlinarith⟩
      have hu_tend : Tendsto u atTop (𝓝[Icc (0 : ℝ) 1] t_hi) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n =>
          ⟨(hu_Ico n).1, (hu_Ico n).2.le.trans ht_hi_mem.1.2⟩⟩
        have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n => by
              simp only [Function.comp_apply]; push_cast; ring
        simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul t_hi
      exact hK_img_comp.isClosed.mem_of_tendsto
        ((hα_sm.continuousOn t_hi ht_hi_mem.1).tendsto.comp hu_tend)
        (Filter.Eventually.of_forall fun n => hbefore_K (u n) (hu_Ico n))
    have hall_tgt : ∀ t ∈ Icc (0 : ℝ) t_hi,
        α_M t ∈ φ.source ∧ φ (α_M t) ∈ ball z₀ C.R₀ ∧ (p, φ (α_M t)) ∈ C.E.exp_diffeo.target := by
      intro t ht
      have htK : α_M t ∈ (fun pq : Coord d × Coord d => φ.symm pq.2) ''
          (C.E.exp_diffeo '' ({p} ×ˢ { w : Coord d | C.LM.normAt p w ≤ C.LM.normAt p v })) := by
        rcases lt_or_eq_of_le ht.2 with hlt' | rfl
        · exact hbefore_K t ⟨ht.1, hlt'⟩
        · exact ht_hi_K
      rcases htK with ⟨_, ⟨⟨p', w⟩, ⟨hp', hw⟩, rfl⟩, hα_eq⟩
      have hp'_eq : p' = p := mem_singleton_iff.mp hp'
      subst p'
      have hw_src := C.hBg_sub_src p hp w (lt_of_le_of_lt hw hv_lt)
      have hw_rv := (C.E.exp_diffeo_source_sub hw_src).2
      have hball : C.E.exp p w ∈ ball z₀ C.R₀ := by
        have hm := C.E.mem_ball p hp_rp w hw_rv 1 ⟨zero_le_one, le_rfl⟩
        rw [C.hLM_center, C.hLM_rad] at hm
        exact ball_subset_ball (half_lt_self C.hR₀_pos).le hm
      have hEq_pt : α_M t = φ.symm (C.E.exp p w) := by
        rw [← hα_eq, C.E.exp_diffeo_toFun]; rfl
      rw [hEq_pt]
      refine ⟨φ.map_target (C.hR₀_sub hball), ?_, ?_⟩
      · rwa [φ.right_inv (C.hR₀_sub hball)]
      · rw [φ.right_inv (C.hR₀_sub hball)]
        have hm := C.E.exp_diffeo.map_source hw_src
        rwa [C.E.exp_diffeo_toFun] at hm
    have hr_t_hi : C.LM.normAt p (C.E.exp_diffeo.symm (p, φ (α_M t_hi))).2 = C.LM.normAt p v := by
      rcases ht_hi_K with ⟨_, ⟨⟨p', w⟩, ⟨hp', hw⟩, rfl⟩, hα_eq⟩
      have hp'_eq : p' = p := mem_singleton_iff.mp hp'
      subst p'
      have hw_src := C.hBg_sub_src p hp w (lt_of_le_of_lt hw hv_lt)
      have hw_rv := (C.E.exp_diffeo_source_sub hw_src).2
      have hball : C.E.exp p w ∈ ball z₀ C.R₀ := by
        have hm := C.E.mem_ball p hp_rp w hw_rv 1 ⟨zero_le_one, le_rfl⟩
        rw [C.hLM_center, C.hLM_rad] at hm
        exact ball_subset_ball (half_lt_self C.hR₀_pos).le hm
      have hEq_pt : α_M t_hi = φ.symm (C.E.exp p w) := by
        rw [← hα_eq, C.E.exp_diffeo_toFun]; rfl
      have hφt : φ (α_M t_hi) = C.E.exp p w := by rw [hEq_pt, φ.right_inv (C.hR₀_sub hball)]
      have hli : C.E.exp_diffeo.symm (p, φ (α_M t_hi)) = (p, w) := by
        rw [hφt]
        have := C.E.exp_diffeo.left_inv hw_src
        rwa [C.E.exp_diffeo_toFun] at this
      rw [hli]
      refine le_antisymm hw ?_
      by_contra hlt_w
      exact ht_hi_mem.2 ⟨(hall_tgt t_hi ⟨ht_hi_pos.le, le_rfl⟩).1,
        (hall_tgt t_hi ⟨ht_hi_pos.le, le_rfl⟩).2.2, by rw [hli]; exact not_le.mp hlt_w⟩
    let β_cur : ℝ → Coord d := fun t => (C.E.exp_diffeo.symm (p, φ (α_M t))).2
    have hα_cd : ContDiffOn ℝ 1 (fun t => φ (α_M t)) (Icc 0 t_hi) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact contMDiffOn_extChartAt.comp (hα_sm.mono (Icc_subset_Icc_right ht_hi_mem.1.2))
        (fun t ht => by simpa [φ, extChartAt_source] using (hall_tgt t ht).1)
    have hβ_cont : ContinuousOn β_cur (Icc 0 t_hi) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt
        (g := fun y => (C.E.exp_diffeo.symm (p, y)).2) (f := fun s => φ (α_M s))
        (C.E.exp_diffeo_contDiff_inv p hp_rp (φ (α_M t)) (hall_tgt t ht).2.2).continuousAt
        (hα_cd.continuousOn t ht)
    let Z_set : Set ℝ := { t ∈ Icc (0 : ℝ) t_hi | β_cur t = 0 }
    have h0_Z : (0 : ℝ) ∈ Z_set := by
      refine ⟨⟨le_rfl, ht_hi_pos.le⟩, ?_⟩
      dsimp [β_cur]; rw [hα0]
      have hp_tgt : p ∈ φ.target := C.hR₀_sub (ball_subset_ball C.hr_p'_lt_R₀.le hp)
      rw [φ.right_inv hp_tgt, ← h0_eq, C.E.exp_diffeo.left_inv hsrc0]
    have hZ_closed : IsClosed Z_set :=
      hβ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let t_lo : ℝ := sSup Z_set
    have ht_lo_mem : t_lo ∈ Z_set :=
      hZ_closed.csSup_mem ⟨0, h0_Z⟩ ⟨t_hi, fun t ht => ht.1.2⟩
    have ht_lo_lt : t_lo < t_hi := by
      refine lt_of_le_of_ne ht_lo_mem.1.2 ?_
      intro heq
      have h0' : C.LM.normAt p (β_cur t_hi) = 0 := by
        rw [← heq, ht_lo_mem.2]; simp [LocalMetric.normAt]
      have hpos' : 0 < C.LM.normAt p v := C.LM.normAt_pos hp_rad hv0
      linarith [hr_t_hi]
    have hgap_pos : 0 < (C.LM.normAt p v - L_r) / 2 := half_pos (sub_pos.mpr hLr_v)
    have hr_cont_cur : ContinuousOn (fun t => C.LM.normAt p (β_cur t)) (Icc 0 t_hi) :=
      Real.continuous_sqrt.comp_continuousOn
        (((C.LM.g p).continuous.comp_continuousOn hβ_cont).clm_apply hβ_cont)
    have h0_at_lo : C.LM.normAt p (β_cur t_lo) = 0 := by
      rw [ht_lo_mem.2]; simp [LocalMetric.normAt]
    have hnhds_lo : (fun t => C.LM.normAt p (β_cur t)) ⁻¹' Iio ((C.LM.normAt p v - L_r) / 2) ∈
        𝓝[Icc (0 : ℝ) t_hi] t_lo :=
      (hr_cont_cur t_lo ht_lo_mem.1).preimage_mem_nhdsWithin (Iio_mem_nhds (by rwa [h0_at_lo]))
    obtain ⟨δ_lo, hδ_lo_pos, hδ_lo_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds_lo
    let t_a : ℝ := min ((t_lo + t_hi) / 2) (t_lo + δ_lo / 2)
    have hta_gt : t_lo < t_a := lt_min (by linarith) (by linarith)
    have hta_lt : t_a < t_hi := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hta_I : t_a ∈ Icc (0 : ℝ) t_hi := ⟨ht_lo_mem.1.1.trans hta_gt.le, hta_lt.le⟩
    have hta_small : C.LM.normAt p (β_cur t_a) < (C.LM.normAt p v - L_r) / 2 := by
      apply hδ_lo_sub
      refine ⟨?_, hta_I⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hta_gt)]
      have : t_a ≤ t_lo + δ_lo / 2 := min_le_right _ _
      linarith
    have hβ_ne_sub : ∀ t ∈ Icc t_a t_hi, β_cur t ≠ 0 := by
      intro t ht h0
      have hmem : t ∈ Z_set := ⟨⟨ht_lo_mem.1.1.trans (hta_gt.le.trans ht.1), ht.2⟩, h0⟩
      have hle := le_csSup ⟨t_hi, fun s hs => hs.1.2⟩ hmem
      linarith [ht.1]
    have hrad_int := abs_sub_normAt_le_local_integral C.E hp_rp hta_lt.le
      (hα_cd.mono (Icc_subset_Icc_left hta_I.1))
      (fun t ht => (hall_tgt t ⟨hta_I.1.trans ht.1, ht.2⟩).2.2)
      hβ_ne_sub
    have hsub_len : ∫ t in t_a..t_hi,
        C.LM.normAt (φ (α_M t)) (deriv (fun s => φ (α_M s)) t) < L_r := by
      have hmono_el : pathELength 𝓘(ℝ, Coord d) α_M t_a t_hi ≤
          pathELength 𝓘(ℝ, Coord d) α_M 0 1 :=
        pathELength_mono hta_I.1 ht_hi_mem.1.2
      have hpe := chart_pathELength_eq C α_M hta_lt.le
        (hα_sm.mono (Icc_subset_Icc hta_I.1 ht_hi_mem.1.2))
        (fun t ht => ⟨(hall_tgt t ⟨hta_I.1.trans ht.1, ht.2⟩).1,
          (hall_tgt t ⟨hta_I.1.trans ht.1, ht.2⟩).2.1⟩)
      rw [hpe] at hmono_el
      exact (ENNReal.ofReal_lt_ofReal_iff hLr_pos).mp (lt_of_le_of_lt hmono_el hα_len)
    have hge := le_abs_self (C.LM.normAt p (β_cur t_hi) - C.LM.normAt p (β_cur t_a))
    change |C.LM.normAt p (β_cur t_hi) - C.LM.normAt p (β_cur t_a)| ≤ _ at hrad_int
    rw [hr_t_hi] at hge hrad_int
    linarith
  exact le_antisymm hupper hlower

/-- Step 5: Uniform lower coercivity `κ > 0` of `dexp p w` on a compact annulus `K_ann`. -/
private lemma chart_annulus_coercivity {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coord d) M] {z : M} (C : ChartLocalData M z)
    (hd0 : d ≠ 0) {p : Coord d} (hp : p ∈ ball (extChartAt 𝓘(ℝ, Coord d) z z) C.r_p')
    {r_lo r_hi : ℝ} (hK_ne : ({ w : Coord d | r_lo ≤ C.LM.normAt p w ∧
      C.LM.normAt p w ≤ r_hi }).Nonempty) (hr_hi_lt_ρ : r_hi < C.ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : Coord d, r_lo ≤ C.LM.normAt p w → C.LM.normAt p w ≤ r_hi →
      ∀ ξ : Coord d, κ * ‖ξ‖ ≤ C.LM.normAt (C.E.exp p w) (C.E.dexp p w ξ) := by
  have hp_rp : p ∈ ball C.LM.center C.E.r_p := by
    rw [C.hLM_center]; exact ball_subset_ball C.hr_p'_le_rp hp
  let K_ann : Set (Coord d) := { w : Coord d | r_lo ≤ C.LM.normAt p w ∧ C.LM.normAt p w ≤ r_hi }
  have hK_ann_comp : IsCompact K_ann := by
    have hcont_r : Continuous (fun w : Coord d => C.LM.normAt p w) :=
      Real.continuous_sqrt.comp ((C.LM.g p).continuous.clm_apply continuous_id)
    have hcl : IsClosed K_ann := (isClosed_le continuous_const hcont_r).inter
      (isClosed_le hcont_r continuous_const)
    have hsub : K_ann ⊆ closedBall (0 : Coord d) (r_hi / C.c_low) := fun w hw => by
      rw [mem_closedBall, dist_zero_right]
      exact (le_div_iff₀' C.hc_low_pos).mpr
        ((C.hcoerc_p p (ball_subset_closedBall hp) w).trans hw.2)
    exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
  have hS_ne : (sphere (0 : Coord d) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1, ?_⟩
    rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp
  let P : Set (Coord d × Coord d) := K_ann ×ˢ sphere (0 : Coord d) 1
  have hP_comp : IsCompact P := hK_ann_comp.prod (isCompact_sphere _ _)
  have hK_sub_rv : K_ann ⊆ ball (0 : Coord d) C.E.r_v := fun w hw =>
    (C.E.exp_diffeo_source_sub (C.hBg_sub_src p hp w (lt_of_le_of_lt hw.2 hr_hi_lt_ρ))).2
  have hexp_cont : ContinuousOn (fun w => C.E.exp p w) K_ann := fun w hw =>
    (C.E.hasFDerivAt_exp hp_rp (hK_sub_rv hw)).continuousAt.continuousWithinAt
  have hdexp_cont : ContinuousOn (fun w => C.E.dexp p w) K_ann :=
    (C.E.jac_cont p hp_rp).mono hK_sub_rv
  have hcont_P : ContinuousOn
      (fun wξ : Coord d × Coord d =>
        C.LM.g (C.E.exp p wξ.1) (C.E.dexp p wξ.1 wξ.2) (C.E.dexp p wξ.1 wξ.2)) P := by
    have hg_P : ContinuousOn (fun wξ : Coord d × Coord d => C.LM.g (C.E.exp p wξ.1)) P :=
      C.LM.smooth.continuousOn.comp (hexp_cont.comp continuous_fst.continuousOn (fun _ h => h.1))
        (fun wξ hwξ => ball_subset_ball (half_lt_self C.LM.rad_pos).le
          (C.E.mem_ball p hp_rp wξ.1 (hK_sub_rv hwξ.1) 1 ⟨zero_le_one, le_rfl⟩))
    have hv_P : ContinuousOn (fun wξ : Coord d × Coord d => C.E.dexp p wξ.1 wξ.2) P :=
      (hdexp_cont.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
        continuous_snd.continuousOn
    exact (hg_P.clm_apply hv_P).clm_apply hv_P
  obtain ⟨q_min, hq_min, hmin_P⟩ := hP_comp.exists_isMinOn (hK_ne.prod hS_ne) hcont_P
  have hq_ξ_ne : q_min.2 ≠ 0 := by
    intro h0
    have := hq_min.2
    rw [mem_sphere, dist_zero_right, h0, norm_zero] at this
    norm_num at this
  have hdexp_ne : C.E.dexp p q_min.1 q_min.2 ≠ 0 := by
    intro h0
    have hsrc := C.hBg_sub_src p hp q_min.1 (lt_of_le_of_lt hq_min.1.2 hr_hi_lt_ρ)
    have htgt : (p, C.E.exp p q_min.1) ∈ C.E.exp_diffeo.target := by
      have := C.E.exp_diffeo.map_source hsrc; rwa [C.E.exp_diffeo_toFun] at this
    have hinv_d := C.E.exp_diffeo_contDiff_inv p hp_rp (C.E.exp p q_min.1) htgt
    have hcomp := hinv_d.hasFDerivAt.comp q_min.1 (C.E.hasFDerivAt_exp hp_rp (hK_sub_rv hq_min.1))
    have hev : (fun w => (C.E.exp_diffeo.symm (p, C.E.exp p w)).2) =ᶠ[𝓝 q_min.1] id := by
      have hnhds : (fun w => (p, w)) ⁻¹' C.E.exp_diffeo.source ∈ 𝓝 q_min.1 :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (C.E.exp_diffeo.open_source.mem_nhds hsrc)
      filter_upwards [hnhds] with w hw
      have hli := C.E.exp_diffeo.left_inv hw
      rw [C.E.exp_diffeo_toFun] at hli
      exact congrArg Prod.snd hli
    have hid_eq := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id q_min.1)
    have hval := congrArg (fun L : Coord d →L[ℝ] Coord d => L q_min.2) hid_eq
    change (fderiv ℝ (fun y => (C.E.exp_diffeo.symm (p, y)).2) (C.E.exp p q_min.1))
      (C.E.dexp p q_min.1 q_min.2) = q_min.2 at hval
    rw [h0, map_zero] at hval
    exact hq_ξ_ne hval.symm
  have hq_exp_mem : C.E.exp p q_min.1 ∈ ball C.LM.center C.LM.rad :=
    ball_subset_ball (half_lt_self C.LM.rad_pos).le
      (C.E.mem_ball p hp_rp q_min.1 (hK_sub_rv hq_min.1) 1 ⟨zero_le_one, le_rfl⟩)
  have hmin_pos : 0 < C.LM.g (C.E.exp p q_min.1) (C.E.dexp p q_min.1 q_min.2)
      (C.E.dexp p q_min.1 q_min.2) := C.LM.pos _ hq_exp_mem _ hdexp_ne
  let κ : ℝ := Real.sqrt (C.LM.g (C.E.exp p q_min.1) (C.E.dexp p q_min.1 q_min.2)
    (C.E.dexp p q_min.1 q_min.2))
  refine ⟨κ, Real.sqrt_pos.mpr hmin_pos, fun w hw1 hw2 ξ => ?_⟩
  by_cases hξ0 : ξ = 0
  · simp [hξ0, LocalMetric.normAt]
  · have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    let uξ : Coord d := ‖ξ‖⁻¹ • ξ
    have huξ : uξ ∈ sphere (0 : Coord d) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξn.le),
        inv_mul_cancel₀ hξn.ne']
    have hge := hmin_P (Set.mk_mem_prod ⟨hw1, hw2⟩ huξ)
    have hξ_eq : ξ = ‖ξ‖ • uξ := by
      dsimp [uξ]; rw [smul_smul, mul_inv_cancel₀ hξn.ne', one_smul]
    have hw_mem : C.E.exp p w ∈ ball C.LM.center C.LM.rad :=
      ball_subset_ball (half_lt_self C.LM.rad_pos).le
        (C.E.mem_ball p hp_rp w (hK_sub_rv ⟨hw1, hw2⟩) 1 ⟨zero_le_one, le_rfl⟩)
    have hnu : C.LM.normAt (C.E.exp p w) (C.E.dexp p w ξ) =
        Real.sqrt (C.LM.g (C.E.exp p w) (C.E.dexp p w uξ) (C.E.dexp p w uξ)) * ‖ξ‖ := by
      conv_lhs => rw [hξ_eq]
      rw [map_smul, C.LM.normAt_smul hw_mem ‖ξ‖ (C.E.dexp p w uξ), abs_of_pos hξn, mul_comm]
      rfl
    rw [hnu]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hge) hξn.le

/-- Step 6: Midpoint collinearity in normal coordinates: if `0 < r_u < r_v < ρ` and
`dist p (exp_p u) + dist (exp_p u) (exp_p v) = dist p (exp_p v)`, then `u = (r_u / r_v) • v`. -/
private lemma chart_midpoint_collinear {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Coord d) M]
    [IsManifold 𝓘(ℝ, Coord d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x)]
    [hRiem : IsRiemannianManifold 𝓘(ℝ, Coord d) M] {z : M} (C : ChartLocalData M z)
    (hd0 : d ≠ 0) {p : Coord d} (hp : p ∈ ball (extChartAt 𝓘(ℝ, Coord d) z z) C.r_p')
    {u v : Coord d} (hru_pos : 0 < C.LM.normAt p u)
    (hru_lt_rv : C.LM.normAt p u < C.LM.normAt p v) (hrv_lt_ρ : C.LM.normAt p v < C.ρ)
    (hadd : dist ((extChartAt 𝓘(ℝ, Coord d) z).symm p)
        ((extChartAt 𝓘(ℝ, Coord d) z).symm (C.E.exp p u)) +
      dist ((extChartAt 𝓘(ℝ, Coord d) z).symm (C.E.exp p u))
        ((extChartAt 𝓘(ℝ, Coord d) z).symm (C.E.exp p v)) =
      dist ((extChartAt 𝓘(ℝ, Coord d) z).symm p)
        ((extChartAt 𝓘(ℝ, Coord d) z).symm (C.E.exp p v))) :
    u = (C.LM.normAt p u / C.LM.normAt p v) • v := by
  let φ := extChartAt 𝓘(ℝ, Coord d) z
  let z₀ : Coord d := φ z
  have hp_rp : p ∈ ball C.LM.center C.E.r_p := by
    rw [C.hLM_center]; exact ball_subset_ball C.hr_p'_le_rp hp
  have hru_lt_ρ : C.LM.normAt p u < C.ρ := hru_lt_rv.trans hrv_lt_ρ
  rw [chart_dist_from_p C hp hru_lt_ρ, chart_dist_from_p C hp hrv_lt_ρ] at hadd
  have hdist_uv : dist (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p v)) =
      C.LM.normAt p v - C.LM.normAt p u := by linarith
  let r_u : ℝ := C.LM.normAt p u
  let r_v : ℝ := C.LM.normAt p v
  let e_u : Coord d := r_u⁻¹ • u
  let e_v : Coord d := r_v⁻¹ • v
  by_contra hne_col
  have he_ne : e_u ≠ e_v := by
    intro heq
    apply hne_col
    have h1 : u = r_u • e_u := by
      dsimp [e_u]; rw [smul_smul, mul_inv_cancel₀ hru_pos.ne', one_smul]
    conv_lhs => rw [h1, heq]
    dsimp [e_v, r_u, r_v]
    rw [smul_smul, div_eq_mul_inv]
  have hdir_pos : 0 < ‖e_v - e_u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he_ne))
  let r_lo : ℝ := r_u / 2
  let r_hi : ℝ := (r_v + C.ρ) / 2
  have hr_lo_pos : 0 < r_lo := half_pos hru_pos
  have hr_hi_lt_ρ : r_hi < C.ρ := by dsimp [r_hi]; linarith
  let K_ann : Set (Coord d) := { w : Coord d | r_lo ≤ C.LM.normAt p w ∧ C.LM.normAt p w ≤ r_hi }
  have hK_ann_comp : IsCompact K_ann := by
    have hcont_r : Continuous (fun w : Coord d => C.LM.normAt p w) :=
      Real.continuous_sqrt.comp ((C.LM.g p).continuous.clm_apply continuous_id)
    have hcl : IsClosed K_ann := (isClosed_le continuous_const hcont_r).inter
      (isClosed_le hcont_r continuous_const)
    have hsub : K_ann ⊆ closedBall (0 : Coord d) (r_hi / C.c_low) := fun w hw => by
      rw [mem_closedBall, dist_zero_right]
      exact (le_div_iff₀' C.hc_low_pos).mpr
        ((C.hcoerc_p p (ball_subset_closedBall hp) w).trans hw.2)
    exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
  obtain ⟨κ, hκ_pos, hκ_bd⟩ := chart_annulus_coercivity C hd0 hp (r_lo := r_lo) (r_hi := r_hi)
    ⟨u, by dsimp [r_lo, r_hi, r_u, r_v]; constructor <;> linarith⟩ hr_hi_lt_ρ
  let B_ang : ℝ := κ * r_lo * ‖e_v - e_u‖
  have hB_pos : 0 < B_ang := by positivity
  let gap : ℝ := min (min (r_u / 2) ((C.ρ - r_v) / 2))
    (Real.sqrt ((r_v - r_u) ^ 2 + B_ang ^ 2) - (r_v - r_u))
  have hgap_pos : 0 < gap := by
    refine lt_min (lt_min (half_pos hru_pos) (half_pos (sub_pos.mpr hrv_lt_ρ))) ?_
    have hsq_lt : (r_v - r_u) ^ 2 < (r_v - r_u) ^ 2 + B_ang ^ 2 := by nlinarith
    have : r_v - r_u < Real.sqrt ((r_v - r_u) ^ 2 + B_ang ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (sub_nonneg.mpr hru_lt_rv.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith
  have hdist_gt : r_v - r_u + gap ≤ dist (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p v)) := by
    by_contra hlt_d
    push Not at hlt_d
    have hpos_r : 0 < r_v - r_u + gap := by linarith
    have hed_lt : riemannianEDist 𝓘(ℝ, Coord d) (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p v)) <
        ENNReal.ofReal (r_v - r_u + gap) := by
      rw [← hRiem.out, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mpr hlt_d
    obtain ⟨α_M, hα0, hα1, hα_sm, hα_len⟩ := exists_lt_of_riemannianEDist_lt hed_lt
    let U_ann : Set M := { x : M | x ∈ φ.source ∧ (p, φ x) ∈ C.E.exp_diffeo.target ∧
      r_lo < C.LM.normAt p (C.E.exp_diffeo.symm (p, φ x)).2 ∧
      C.LM.normAt p (C.E.exp_diffeo.symm (p, φ x)).2 < r_hi }
    have hφ_cont : ContinuousOn φ φ.source := by
      have hc := (contMDiffOn_extChartAt (I := 𝓘(ℝ, Coord d))
        (n := (∞ : ℕ∞ω)) (x := z)).continuousOn
      rwa [← extChartAt_source (I := 𝓘(ℝ, Coord d))] at hc
    have hU_ann_open : IsOpen U_ann := by
      have h1 : IsOpen (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) :=
        hφ_cont.isOpen_inter_preimage (isOpen_extChartAt_source z)
          (C.E.exp_diffeo.open_target.preimage (continuous_const.prodMk continuous_id))
      let f_rad : M → ℝ := fun x => C.LM.normAt p (C.E.exp_diffeo.symm (p, φ x)).2
      have hf_cont : ContinuousOn f_rad
          (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) := by
        intro x ⟨hx_s, hx_t⟩
        have hφc : ContinuousWithinAt φ
            (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) x :=
          (hφ_cont x hx_s).mono inter_subset_left
        have hsc : ContinuousAt (fun y => (C.E.exp_diffeo.symm (p, y)).2) (φ x) :=
          (C.E.exp_diffeo_contDiff_inv p hp_rp (φ x) hx_t).continuousAt
        have hgc : Continuous (fun w : Coord d => C.LM.normAt p w) :=
          Real.continuous_sqrt.comp ((C.LM.g p).continuous.clm_apply continuous_id)
        exact (hgc.continuousAt.comp hsc).comp_continuousWithinAt hφc
      have heqU : U_ann = (φ.source ∩ φ ⁻¹' { y : Coord d | (p, y) ∈ C.E.exp_diffeo.target }) ∩
          f_rad ⁻¹' Ioo r_lo r_hi := by
        ext x
        simp only [U_ann, f_rad, mem_inter_iff, mem_preimage, mem_Ioo, Set.mem_ofPred_eq]
        tauto
      rw [heqU]
      exact hf_cont.isOpen_inter_preimage h1 isOpen_Ioo
    by_cases hstay : ∀ t ∈ Icc (0 : ℝ) 1, α_M t ∈ U_ann
    · have hα_cd : ContDiffOn ℝ 1 (fun t => φ (α_M t)) (Icc 0 1) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact contMDiffOn_extChartAt.comp hα_sm
          (fun t ht => by simpa [φ, extChartAt_source] using (hstay t ht).1)
      have hpyth := annulus_pythagoras_local_integral C.E hp_rp hα_cd
        (fun t ht => (hstay t ht).2.1) hr_lo_pos hκ_pos
        (fun t ht => (hstay t ht).2.2.1.le)
        (fun t ht ξ => by
          let w := (C.E.exp_diffeo.symm (p, φ (α_M t))).2
          have h1 := C.E.exp_diffeo_toFun (C.E.exp_diffeo.symm (p, φ (α_M t)))
          rw [C.E.exp_diffeo.right_inv (hstay t ht).2.1] at h1
          have hp_eq : (C.E.exp_diffeo.symm (p, φ (α_M t))).1 = p := (congrArg Prod.fst h1).symm
          have hα_eq : C.E.exp p w = φ (α_M t) := by
            have h2 := (congrArg Prod.snd h1).symm
            change C.E.geoFlow (C.E.exp_diffeo.symm (p, φ (α_M t))).1 w 1 = φ (α_M t) at h2
            rw [hp_eq] at h2; exact h2
          have hbd := hκ_bd w (hstay t ht).2.2.1.le (hstay t ht).2.2.2.le ξ
          rwa [hα_eq] at hbd)
      have hβ0 : (C.E.exp_diffeo.symm (p, φ (α_M 0))).2 = u := by
        rw [hα0]
        have hu_src := C.hBg_sub_src p hp u hru_lt_ρ
        have hu_rv := (C.E.exp_diffeo_source_sub hu_src).2
        have hm : C.E.exp p u ∈ ball z₀ (C.R₀ / 2) := by
          have := C.E.mem_ball p hp_rp u hu_rv 1 ⟨zero_le_one, le_rfl⟩
          rwa [C.hLM_center, C.hLM_rad] at this
        rw [φ.right_inv (C.hR₀_sub (ball_subset_ball (half_lt_self C.hR₀_pos).le hm))]
        have hli := C.E.exp_diffeo.left_inv hu_src
        rw [C.E.exp_diffeo_toFun] at hli
        exact congrArg Prod.snd hli
      have hβ1 : (C.E.exp_diffeo.symm (p, φ (α_M 1))).2 = v := by
        rw [hα1]
        have hv_src := C.hBg_sub_src p hp v hrv_lt_ρ
        have hv_rv := (C.E.exp_diffeo_source_sub hv_src).2
        have hm : C.E.exp p v ∈ ball z₀ (C.R₀ / 2) := by
          have := C.E.mem_ball p hp_rp v hv_rv 1 ⟨zero_le_one, le_rfl⟩
          rwa [C.hLM_center, C.hLM_rad] at this
        rw [φ.right_inv (C.hR₀_sub (ball_subset_ball (half_lt_self C.hR₀_pos).le hm))]
        have hli := C.E.exp_diffeo.left_inv hv_src
        rw [C.E.exp_diffeo_toFun] at hli
        exact congrArg Prod.snd hli
      dsimp only at hpyth
      rw [hβ0, hβ1] at hpyth
      have hlen_lt : ∫ t in (0 : ℝ)..1,
          C.LM.normAt (φ (α_M t)) (deriv (fun s => φ (α_M s)) t) < r_v - r_u + gap := by
        have hpe := chart_pathELength_eq C α_M zero_le_one hα_sm (fun t ht => by
          refine ⟨(hstay t ht).1, ?_⟩
          let w := (C.E.exp_diffeo.symm (p, φ (α_M t))).2
          have hw_src := C.hBg_sub_src p hp w (lt_of_lt_of_le (hstay t ht).2.2.2 hr_hi_lt_ρ.le)
          have hw_rv := (C.E.exp_diffeo_source_sub hw_src).2
          have h1 := C.E.exp_diffeo_toFun (C.E.exp_diffeo.symm (p, φ (α_M t)))
          rw [C.E.exp_diffeo.right_inv (hstay t ht).2.1] at h1
          have hα_eq : C.E.exp p w = φ (α_M t) := by
            have h2 := (congrArg Prod.snd h1).symm
            change C.E.geoFlow (C.E.exp_diffeo.symm (p, φ (α_M t))).1 w 1 = φ (α_M t) at h2
            rw [(congrArg Prod.fst h1).symm] at h2; exact h2
          have hm := C.E.mem_ball p hp_rp w hw_rv 1 ⟨zero_le_one, le_rfl⟩
          rw [C.hLM_center, C.hLM_rad] at hm
          rw [← hα_eq]
          exact ball_subset_ball (half_lt_self C.hR₀_pos).le hm)
        rw [hpe] at hα_len
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mp hα_len
      have hgap_le : gap ≤ Real.sqrt ((r_v - r_u) ^ 2 + B_ang ^ 2) - (r_v - r_u) := min_le_right _ _
      dsimp [r_u, r_v, e_u, e_v, B_ang] at hgap_le hlen_lt hpyth
      linarith
    · push Not at hstay
      obtain ⟨t_bad, ht_bad, hbad⟩ := hstay
      let B_ex : Set ℝ := { t ∈ Icc (0 : ℝ) 1 | α_M t ∉ U_ann }
      have hB_closed : IsClosed B_ex :=
        hα_sm.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hU_ann_open.isClosed_compl
      let t_ex : ℝ := sInf B_ex
      have ht_ex_mem : t_ex ∈ B_ex :=
        hB_closed.csInf_mem ⟨t_bad, ht_bad, hbad⟩ ⟨0, fun t ht => ht.1.1⟩
      have h0_ann : α_M 0 ∈ U_ann := by
        rw [hα0]
        have hu_src := C.hBg_sub_src p hp u hru_lt_ρ
        have hu_rv := (C.E.exp_diffeo_source_sub hu_src).2
        have hm : C.E.exp p u ∈ ball z₀ (C.R₀ / 2) := by
          have := C.E.mem_ball p hp_rp u hu_rv 1 ⟨zero_le_one, le_rfl⟩
          rwa [C.hLM_center, C.hLM_rad] at this
        have hball : C.E.exp p u ∈ ball z₀ C.R₀ := ball_subset_ball (half_lt_self C.hR₀_pos).le hm
        have hli : C.E.exp_diffeo.symm (p, C.E.exp p u) = (p, u) := by
          have := C.E.exp_diffeo.left_inv hu_src; rwa [C.E.exp_diffeo_toFun] at this
        refine ⟨φ.map_target (C.hR₀_sub hball), ?_, ?_, ?_⟩
        · rw [φ.right_inv (C.hR₀_sub hball)]
          have := C.E.exp_diffeo.map_source hu_src; rwa [C.E.exp_diffeo_toFun] at this
        · rw [φ.right_inv (C.hR₀_sub hball), hli]; dsimp [r_lo, r_u]; linarith
        · rw [φ.right_inv (C.hR₀_sub hball), hli]; dsimp [r_hi, r_v]; linarith
      have ht_ex_pos : 0 < t_ex := by
        by_contra h0
        have heq0 : t_ex = 0 := le_antisymm (not_lt.mp h0) ht_ex_mem.1.1
        rw [heq0] at ht_ex_mem; exact ht_ex_mem.2 h0_ann
      have hK_img_comp : IsCompact ((fun pq : Coord d × Coord d => φ.symm pq.2) ''
          (C.E.exp_diffeo '' ({p} ×ˢ K_ann))) := by
        have hsub : {p} ×ˢ K_ann ⊆ C.E.exp_diffeo.source := fun ⟨p', w⟩ ⟨hp', hw⟩ => by
          have hp'_eq : p' = p := mem_singleton_iff.mp hp'
          subst p'
          exact C.hBg_sub_src p hp w (lt_of_le_of_lt hw.2 hr_hi_lt_ρ)
        have h1 := (isCompact_singleton.prod hK_ann_comp).image_of_continuousOn
          (C.E.exp_diffeo.continuousOn_toFun.mono hsub)
        refine h1.image_of_continuousOn
          ((continuousOn_extChartAt_symm z).comp continuous_snd.continuousOn ?_)
        rintro _ ⟨⟨p', w⟩, ⟨hp', hw⟩, rfl⟩
        have hp'_eq : p' = p := mem_singleton_iff.mp hp'
        subst p'
        change (C.E.exp_diffeo (p, w)).2 ∈ φ.target
        rw [C.E.exp_diffeo_toFun]
        have hw_rv := (C.E.exp_diffeo_source_sub
          (C.hBg_sub_src p hp w (lt_of_le_of_lt hw.2 hr_hi_lt_ρ))).2
        have hm := C.E.mem_ball p hp_rp w hw_rv 1 ⟨zero_le_one, le_rfl⟩
        rw [C.hLM_center, C.hLM_rad] at hm
        exact C.hR₀_sub (ball_subset_ball (half_lt_self C.hR₀_pos).le hm)
      have hbefore_K : ∀ t ∈ Ico (0 : ℝ) t_ex, α_M t ∈
          (fun pq : Coord d × Coord d => φ.symm pq.2) '' (C.E.exp_diffeo '' ({p} ×ˢ K_ann)) := by
        intro t ht
        have htU : α_M t ∈ U_ann := by
          by_contra hnot
          exact not_le.mpr ht.2 (csInf_le ⟨0, fun s hs => hs.1.1⟩
            ⟨⟨ht.1, ht.2.le.trans ht_ex_mem.1.2⟩, hnot⟩)
        let w := (C.E.exp_diffeo.symm (p, φ (α_M t))).2
        have hp_eq : (C.E.exp_diffeo.symm (p, φ (α_M t))).1 = p := by
          have h1 := C.E.exp_diffeo_toFun (C.E.exp_diffeo.symm (p, φ (α_M t)))
          rw [C.E.exp_diffeo.right_inv htU.2.1] at h1
          exact (congrArg Prod.fst h1).symm
        refine ⟨(p, φ (α_M t)), ⟨(p, w), ⟨rfl, htU.2.2.1.le, htU.2.2.2.le⟩, ?_⟩, φ.left_inv htU.1⟩
        have hpair : (p, w) = C.E.exp_diffeo.symm (p, φ (α_M t)) := Prod.ext hp_eq.symm rfl
        rw [hpair, C.E.exp_diffeo.right_inv htU.2.1]
      have ht_ex_K : α_M t_ex ∈
          (fun pq : Coord d × Coord d => φ.symm pq.2) '' (C.E.exp_diffeo '' ({p} ×ˢ K_ann)) := by
        let u_seq : ℕ → ℝ := fun n => t_ex * (1 - 1 / ((n : ℝ) + 2))
        have hu_Ico : ∀ n, u_seq n ∈ Ico (0 : ℝ) t_ex := fun n => by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
          have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          exact ⟨mul_nonneg ht_ex_pos.le (sub_nonneg.mpr hle1), by dsimp [u_seq]; nlinarith⟩
        have hu_tend : Tendsto u_seq atTop (𝓝[Icc (0 : ℝ) 1] t_ex) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall fun n =>
            ⟨(hu_Ico n).1, (hu_Ico n).2.le.trans ht_ex_mem.1.2⟩⟩
          have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)).congr fun n => by
                simp only [Function.comp_apply]; push_cast; ring
          simpa [u_seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul t_ex
        exact hK_img_comp.isClosed.mem_of_tendsto
          ((hα_sm.continuousOn t_ex ht_ex_mem.1).tendsto.comp hu_tend)
          (Filter.Eventually.of_forall fun n => hbefore_K (u_seq n) (hu_Ico n))
      rcases ht_ex_K with ⟨_, ⟨⟨p', w_ex⟩, ⟨hp', hw_ex⟩, rfl⟩, hα_ex_eq⟩
      have hp'_eq : p' = p := mem_singleton_iff.mp hp'
      subst p'
      have hw_src := C.hBg_sub_src p hp w_ex (lt_of_le_of_lt hw_ex.2 hr_hi_lt_ρ)
      have hw_rv := (C.E.exp_diffeo_source_sub hw_src).2
      have hm_ex : C.E.exp p w_ex ∈ ball z₀ (C.R₀ / 2) := by
        have := C.E.mem_ball p hp_rp w_ex hw_rv 1 ⟨zero_le_one, le_rfl⟩
        rwa [C.hLM_center, C.hLM_rad] at this
      have hball_ex : C.E.exp p w_ex ∈ ball z₀ C.R₀ :=
        ball_subset_ball (half_lt_self C.hR₀_pos).le hm_ex
      have hα_ex : α_M t_ex = φ.symm (C.E.exp p w_ex) := by
        rw [← hα_ex_eq, C.E.exp_diffeo_toFun]; rfl
      have hr_ex_bd : C.LM.normAt p w_ex = r_lo ∨ C.LM.normAt p w_ex = r_hi := by
        rcases lt_or_eq_of_le hw_ex.1 with h1 | h1
        · rcases lt_or_eq_of_le hw_ex.2 with h2 | h2
          · exfalso
            apply ht_ex_mem.2
            rw [hα_ex]
            have hli : C.E.exp_diffeo.symm (p, C.E.exp p w_ex) = (p, w_ex) := by
              have := C.E.exp_diffeo.left_inv hw_src; rwa [C.E.exp_diffeo_toFun] at this
            refine ⟨φ.map_target (C.hR₀_sub hball_ex), ?_, ?_, ?_⟩
            · rw [φ.right_inv (C.hR₀_sub hball_ex)]
              have := C.E.exp_diffeo.map_source hw_src; rwa [C.E.exp_diffeo_toFun] at this
            · rw [φ.right_inv (C.hR₀_sub hball_ex), hli]; exact h1
            · rw [φ.right_inv (C.hR₀_sub hball_ex), hli]; exact h2
          · exact Or.inr h2
        · exact Or.inl h1.symm
      have htri_len : dist (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p w_ex)) +
          dist (φ.symm (C.E.exp p w_ex)) (φ.symm (C.E.exp p v)) < r_v - r_u + gap := by
        have h1 : edist (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p w_ex)) ≤
            pathELength 𝓘(ℝ, Coord d) α_M 0 t_ex := by
          rw [hRiem.out]
          exact riemannianEDist_le_pathELength (hα_sm.mono (Icc_subset_Icc_right ht_ex_mem.1.2))
            hα0 hα_ex ht_ex_mem.1.1
        have h2 : edist (φ.symm (C.E.exp p w_ex)) (φ.symm (C.E.exp p v)) ≤
            pathELength 𝓘(ℝ, Coord d) α_M t_ex 1 := by
          rw [hRiem.out]
          exact riemannianEDist_le_pathELength (hα_sm.mono (Icc_subset_Icc_left ht_ex_mem.1.1))
            hα_ex hα1 ht_ex_mem.1.2
        have hsum_ed : edist (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p w_ex)) +
            edist (φ.symm (C.E.exp p w_ex)) (φ.symm (C.E.exp p v)) <
            ENNReal.ofReal (r_v - r_u + gap) := by
          calc _ ≤ pathELength 𝓘(ℝ, Coord d) α_M 0 t_ex + pathELength 𝓘(ℝ, Coord d) α_M t_ex 1 :=
                add_le_add h1 h2
            _ = pathELength 𝓘(ℝ, Coord d) α_M 0 1 := pathELength_add ht_ex_mem.1.1 ht_ex_mem.1.2
            _ < ENNReal.ofReal (r_v - r_u + gap) := hα_len
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsum_ed
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mp hsum_ed
      have hd_p_u := chart_dist_from_p C hp hru_lt_ρ
      have hd_p_v := chart_dist_from_p C hp hrv_lt_ρ
      have hd_p_w := chart_dist_from_p C hp (lt_of_le_of_lt hw_ex.2 hr_hi_lt_ρ)
      have hgap1 : gap ≤ r_u / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hgap2 : gap ≤ (C.ρ - r_v) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      rcases hr_ex_bd with hlo_eq | hhi_eq
      · have ht1 : r_u - r_lo ≤ dist (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p w_ex)) := by
          have := dist_triangle (φ.symm p) (φ.symm (C.E.exp p w_ex)) (φ.symm (C.E.exp p u))
          rw [dist_comm (φ.symm (C.E.exp p w_ex))] at this
          rw [hd_p_u, hd_p_w, hlo_eq] at this; dsimp [r_u]; linarith
        have ht2 : r_v - r_lo ≤ dist (φ.symm (C.E.exp p w_ex)) (φ.symm (C.E.exp p v)) := by
          have := dist_triangle (φ.symm p) (φ.symm (C.E.exp p w_ex)) (φ.symm (C.E.exp p v))
          rw [hd_p_v, hd_p_w, hlo_eq] at this; dsimp [r_v]; linarith
        dsimp [r_lo] at ht1 ht2; linarith
      · have ht1 : r_hi - r_u ≤ dist (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p w_ex)) := by
          have := dist_triangle (φ.symm p) (φ.symm (C.E.exp p u)) (φ.symm (C.E.exp p w_ex))
          rw [hd_p_u, hd_p_w, hhi_eq] at this; dsimp [r_u]; linarith
        have ht2 : r_hi - r_v ≤ dist (φ.symm (C.E.exp p w_ex)) (φ.symm (C.E.exp p v)) := by
          have := dist_triangle (φ.symm p) (φ.symm (C.E.exp p v)) (φ.symm (C.E.exp p w_ex))
          rw [dist_comm (φ.symm (C.E.exp p v))] at this
          rw [hd_p_v, hd_p_w, hhi_eq] at this; dsimp [r_v]; linarith
        dsimp [r_hi] at ht1 ht2; linarith
  linarith

/-- **Local Non-Branching of Smooth Riemannian Manifolds**:
every `d`-dimensional smooth Riemannian manifold `M` satisfies `LocalNonBranching M`. -/
theorem localNonBranching_of_smoothRiemannian {d : ℕ} (M : Type) [MetricSpace M]
    (hstr : hasSmoothRiemannianStructure d M) : LocalNonBranching M := by
  classical
  rcases hstr with ⟨charts, smooth, gB, hCont, hRiem⟩
  let _ : ChartedSpace (Coord d) M := charts
  let _ : IsManifold 𝓘(ℝ, Coord d) ∞ M := smooth
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x) := gB
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Coord d) ∞ (Coord d)
      (fun x : M => TangentSpace 𝓘(ℝ, Coord d) x) := hCont
  have _ : IsRiemannianManifold 𝓘(ℝ, Coord d) M := hRiem
  intro p₀ q₁ q₂ γ₁ γ₂ hLpos hLeq hγ₁ hγ₂ t₀ ht₀_pos ht₀_lt1 h_agree
  by_cases hd0 : d = 0
  · subst hd0
    let z : M := γ₁ t₀
    have hopen : IsOpen ((chartAt (Coord 0) z).source) := (chartAt (Coord 0) z).open_source
    have hz_mem : z ∈ (chartAt (Coord 0) z).source := mem_chart_source _ z
    have hsub : ∀ x ∈ (chartAt (Coord 0) z).source, x = z := fun x hx =>
      (chartAt (Coord 0) z).injOn hx hz_mem (Subsingleton.elim _ _)
    have hpre : γ₁ ⁻¹' (chartAt (Coord 0) z).source ∈ 𝓝 t₀ :=
      (minimizing_continuous hγ₁).continuousAt.preimage_mem_nhds (hopen.mem_nhds hz_mem)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
    let s_val : ℝ := min 1 ((t₀ : ℝ) + δ / 2)
    let s : Interval := ⟨s_val, le_min zero_le_one (by linarith [t₀.2.1]), min_le_left _ _⟩
    have hs_ball : s ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball]
      change |s_val - (t₀ : ℝ)| < δ
      have hgt : (t₀ : ℝ) < s_val := lt_min ht₀_lt1 (by linarith)
      rw [abs_of_pos (sub_pos.mpr hgt)]
      have hle : s_val ≤ (t₀ : ℝ) + δ / 2 := min_le_right _ _
      linarith
    have hEq : γ₁ s = z := hsub (γ₁ s) (hδ_sub hs_ball)
    have hd := minimizing_dist_eq hγ₁ t₀ s
    rw [hEq, dist_self] at hd
    have hpos : 0 < |(t₀ : ℝ) - s_val| * dist p₀ q₁ :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt (lt_min ht₀_lt1 (by linarith))))) hLpos
    linarith
  let z : M := γ₁ t₀
  let φ := extChartAt 𝓘(ℝ, Coord d) z
  let z₀ : Coord d := φ z
  obtain ⟨C⟩ := exists_chartLocalData (d := d) z
  have hφ_cont : ContinuousOn φ φ.source := by
    have hc := (contMDiffOn_extChartAt (I := 𝓘(ℝ, Coord d)) (n := (∞ : ℕ∞ω)) (x := z)).continuousOn
    rwa [← extChartAt_source (I := 𝓘(ℝ, Coord d))] at hc
  have hpre_open : IsOpen (φ.source ∩ φ ⁻¹' ball z₀ C.r_sm) :=
    hφ_cont.isOpen_inter_preimage (isOpen_extChartAt_source z) isOpen_ball
  have hz_in_open : z ∈ φ.source ∩ φ ⁻¹' ball z₀ C.r_sm :=
    ⟨mem_extChartAt_source z, mem_ball_self C.hr_sm_pos⟩
  have hnhds1 : γ₁ ⁻¹' (φ.source ∩ φ ⁻¹' ball z₀ C.r_sm) ∈ 𝓝 t₀ :=
    (minimizing_continuous hγ₁).continuousAt.preimage_mem_nhds (hpre_open.mem_nhds hz_in_open)
  have hnhds2 : γ₂ ⁻¹' (φ.source ∩ φ ⁻¹' ball z₀ C.r_sm) ∈ 𝓝 t₀ := by
    have hγ₂t₀ : γ₂ t₀ = z := (h_agree t₀ le_rfl).symm
    exact (minimizing_continuous hγ₂).continuousAt.preimage_mem_nhds
      (hpre_open.mem_nhds (by rwa [hγ₂t₀]))
  obtain ⟨δ_t, hδ_t_pos, hδ_t_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
  let η : ℝ := min (min (t₀ : ℝ) (1 - (t₀ : ℝ))) (min (δ_t / 2) (C.ρ / (8 * dist p₀ q₁)))
  have hη_pos : 0 < η := lt_min (lt_min ht₀_pos (sub_pos.mpr ht₀_lt1))
    (lt_min (half_pos hδ_t_pos) (div_pos C.hρ_pos (by positivity)))
  have hη_le_t0 : η ≤ (t₀ : ℝ) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_le_1t0 : η ≤ 1 - (t₀ : ℝ) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_lt_δt : η < δ_t := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    (half_lt_self hδ_t_pos)
  have hη_L : 2 * η * dist p₀ q₁ < C.ρ / 2 := by
    have h1 : η ≤ C.ρ / (8 * dist p₀ q₁) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc 2 * η * dist p₀ q₁ ≤ 2 * (C.ρ / (8 * dist p₀ q₁)) * dist p₀ q₁ := by gcongr
      _ = C.ρ / 4 := by field_simp [hLpos.ne']; ring
      _ < C.ρ / 2 := by linarith [C.hρ_pos]
  let t_loI : Interval := ⟨(t₀ : ℝ) - η, by linarith, by linarith [t₀.2.2]⟩
  let t_hiI : Interval := ⟨(t₀ : ℝ) + η, by linarith [t₀.2.1], by linarith⟩
  have hmem_both : ∀ s : Interval, |(s : ℝ) - (t₀ : ℝ)| ≤ η →
      γ₁ s ∈ φ.source ∩ φ ⁻¹' ball z₀ C.r_sm ∧ γ₂ s ∈ φ.source ∩ φ ⁻¹' ball z₀ C.r_sm := by
    intro s hs
    exact hδ_t_sub (by rw [Metric.mem_ball]; exact lt_of_le_of_lt hs hη_lt_δt)
  let p_loc : Coord d := φ (γ₁ t_loI)
  have hp_sm : p_loc ∈ ball z₀ C.r_sm := (hmem_both t_loI (by simp [t_loI, abs_of_pos hη_pos])).1.2
  have hp_r_p' : p_loc ∈ ball z₀ C.r_p' := by
    have hmem := C.hr_sm_sub (show (p_loc, p_loc) ∈ ball (z₀, z₀) C.r_sm by
      rw [mem_ball, Prod.dist_eq, max_self]; exact hp_sm)
    exact hmem.1.2.1
  have hp_symm : φ.symm p_loc = γ₁ t_loI :=
    φ.left_inv (hmem_both t_loI (by simp [t_loI, abs_of_pos hη_pos])).1.1
  have hγ₁_eq_γ₂_lo : γ₁ t_loI = γ₂ t_loI :=
    h_agree t_loI (by change (t₀ : ℝ) - η ≤ t₀; linarith)
  have hlift : ∀ x : M, x ∈ φ.source ∩ φ ⁻¹' ball z₀ C.r_sm →
      ∃ w : Coord d, C.LM.normAt p_loc w < C.ρ / 2 ∧ φ.symm (C.E.exp p_loc w) = x := by
    intro x ⟨hx_s, hx_b⟩
    have hpq_mem : (p_loc, φ x) ∈ ball (z₀, z₀) C.r_sm := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hp_sm, hx_b⟩
    have hgood := C.hr_sm_sub hpq_mem
    let w : Coord d := (C.E.exp_diffeo.symm (p_loc, φ x)).2
    refine ⟨w, hgood.2, ?_⟩
    have h1 := C.E.exp_diffeo_toFun (C.E.exp_diffeo.symm (p_loc, φ x))
    rw [C.E.exp_diffeo.right_inv hgood.1.1] at h1
    have h2 : C.E.exp p_loc w = φ x := by
      have hsnd := (congrArg Prod.snd h1).symm
      change C.E.geoFlow (C.E.exp_diffeo.symm (p_loc, φ x)).1 w 1 = φ x at hsnd
      rw [(congrArg Prod.fst h1).symm] at hsnd; exact hsnd
    rw [h2, φ.left_inv hx_s]
  obtain ⟨u, hu_lt, hu_eq⟩ := hlift z hz_in_open
  obtain ⟨v₁, hv₁_lt, hv₁_eq⟩ :=
    hlift (γ₁ t_hiI) (hmem_both t_hiI (by simp [t_hiI, abs_of_pos hη_pos])).1
  obtain ⟨v₂, hv₂_lt, hv₂_eq⟩ :=
    hlift (γ₂ t_hiI) (hmem_both t_hiI (by simp [t_hiI, abs_of_pos hη_pos])).2
  have hru : C.LM.normAt p_loc u = η * dist p₀ q₁ := by
    rw [← chart_dist_from_p C hp_r_p' (by linarith [C.hρ_pos]), hp_symm, hu_eq]
    have hd := minimizing_dist_eq hγ₁ t_loI t₀
    change dist (γ₁ t_loI) z = _ at hd
    rw [hd]; simp [t_loI, abs_of_pos hη_pos]
  have hrv₁ : C.LM.normAt p_loc v₁ = 2 * η * dist p₀ q₁ := by
    rw [← chart_dist_from_p C hp_r_p' (by linarith [C.hρ_pos]), hp_symm, hv₁_eq]
    rw [minimizing_dist_eq hγ₁ t_loI t_hiI]
    change |((t₀ : ℝ) - η) - ((t₀ : ℝ) + η)| * dist p₀ q₁ = _
    rw [show ((t₀ : ℝ) - η) - ((t₀ : ℝ) + η) = -(2 * η) by ring, abs_neg,
      abs_of_pos (by linarith)]
  have hrv₂ : C.LM.normAt p_loc v₂ = 2 * η * dist p₀ q₁ := by
    rw [← chart_dist_from_p C hp_r_p' (by linarith [C.hρ_pos]), hp_symm, hγ₁_eq_γ₂_lo, hv₂_eq]
    rw [minimizing_dist_eq hγ₂ t_loI t_hiI, ← hLeq]
    change |((t₀ : ℝ) - η) - ((t₀ : ℝ) + η)| * dist p₀ q₁ = _
    rw [show ((t₀ : ℝ) - η) - ((t₀ : ℝ) + η) = -(2 * η) by ring, abs_neg,
      abs_of_pos (by linarith)]
  have huv₁ : u = (C.LM.normAt p_loc u / C.LM.normAt p_loc v₁) • v₁ := by
    apply chart_midpoint_collinear C hd0 hp_r_p' (by rw [hru]; positivity)
      (by rw [hru, hrv₁]; nlinarith) (by linarith [C.hρ_pos])
    rw [hp_symm, hu_eq, hv₁_eq, minimizing_dist_eq hγ₁ t_loI t₀, minimizing_dist_eq hγ₁ t₀ t_hiI,
      minimizing_dist_eq hγ₁ t_loI t_hiI]
    change |((t₀ : ℝ) - η) - (t₀ : ℝ)| * dist p₀ q₁ +
        |(t₀ : ℝ) - ((t₀ : ℝ) + η)| * dist p₀ q₁ =
      |((t₀ : ℝ) - η) - ((t₀ : ℝ) + η)| * dist p₀ q₁
    rw [show ((t₀ : ℝ) - η) - (t₀ : ℝ) = -η by ring,
      show (t₀ : ℝ) - ((t₀ : ℝ) + η) = -η by ring,
      show ((t₀ : ℝ) - η) - ((t₀ : ℝ) + η) = -(2 * η) by ring,
      abs_neg, abs_neg, abs_of_pos hη_pos, abs_of_pos (by linarith)]
    ring
  have huv₂ : u = (C.LM.normAt p_loc u / C.LM.normAt p_loc v₂) • v₂ := by
    apply chart_midpoint_collinear C hd0 hp_r_p' (by rw [hru]; positivity)
      (by rw [hru, hrv₂]; nlinarith) (by linarith [C.hρ_pos])
    rw [hp_symm, hγ₁_eq_γ₂_lo, hu_eq, hv₂_eq]
    have hz2 : γ₂ t₀ = z := (h_agree t₀ le_rfl).symm
    rw [← hz2, minimizing_dist_eq hγ₂ t_loI t₀, minimizing_dist_eq hγ₂ t₀ t_hiI,
      minimizing_dist_eq hγ₂ t_loI t_hiI]
    change |((t₀ : ℝ) - η) - (t₀ : ℝ)| * dist p₀ q₂ +
        |(t₀ : ℝ) - ((t₀ : ℝ) + η)| * dist p₀ q₂ =
      |((t₀ : ℝ) - η) - ((t₀ : ℝ) + η)| * dist p₀ q₂
    rw [show ((t₀ : ℝ) - η) - (t₀ : ℝ) = -η by ring,
      show (t₀ : ℝ) - ((t₀ : ℝ) + η) = -η by ring,
      show ((t₀ : ℝ) - η) - ((t₀ : ℝ) + η) = -(2 * η) by ring,
      abs_neg, abs_neg, abs_of_pos hη_pos, abs_of_pos (by linarith)]
    ring
  have hv₁_eq_v₂ : v₁ = v₂ := by
    have hratio : C.LM.normAt p_loc u / C.LM.normAt p_loc v₁ = 1 / 2 := by
      rw [hru, hrv₁]; field_simp [hη_pos.ne', hLpos.ne']
    have hratio2 : C.LM.normAt p_loc u / C.LM.normAt p_loc v₂ = 1 / 2 := by
      rw [hru, hrv₂]; field_simp [hη_pos.ne', hLpos.ne']
    rw [hratio] at huv₁
    rw [hratio2] at huv₂
    have h1 : (2 : ℝ) • u = v₁ := by rw [huv₁, smul_smul]; norm_num
    have h2 : (2 : ℝ) • u = v₂ := by rw [huv₂, smul_smul]; norm_num
    rw [← h1, h2]
  refine ⟨η, hη_pos, fun s hs => ?_⟩
  by_cases hs_le : (s : ℝ) ≤ t₀
  · exact h_agree s hs_le
  by_cases hs_eq : (s : ℝ) = (t₀ : ℝ) + η
  · have hsi : s = t_hiI := Subtype.ext hs_eq
    rw [hsi, ← hv₁_eq, ← hv₂_eq, hv₁_eq_v₂]
  have hs_gt : (t₀ : ℝ) < s := not_le.mp hs_le
  have hs_lt : (s : ℝ) < (t₀ : ℝ) + η := lt_of_le_of_ne hs hs_eq
  have hs_abs : |(s : ℝ) - (t₀ : ℝ)| ≤ η := by
    rw [abs_of_pos (sub_pos.mpr hs_gt)]; linarith
  obtain ⟨w₁, hw₁_lt, hw₁_eq⟩ := hlift (γ₁ s) (hmem_both s hs_abs).1
  obtain ⟨w₂, hw₂_lt, hw₂_eq⟩ := hlift (γ₂ s) (hmem_both s hs_abs).2
  have hrw₁ : C.LM.normAt p_loc w₁ = ((s : ℝ) - ((t₀ : ℝ) - η)) * dist p₀ q₁ := by
    rw [← chart_dist_from_p C hp_r_p' (by linarith [C.hρ_pos]), hp_symm, hw₁_eq,
      minimizing_dist_eq hγ₁ t_loI s]
    change |((t₀ : ℝ) - η) - (s : ℝ)| * dist p₀ q₁ = _
    rw [abs_sub_comm, abs_of_pos (by linarith)]
  have hrw₂ : C.LM.normAt p_loc w₂ = ((s : ℝ) - ((t₀ : ℝ) - η)) * dist p₀ q₁ := by
    rw [← chart_dist_from_p C hp_r_p' (by linarith [C.hρ_pos]), hp_symm, hγ₁_eq_γ₂_lo, hw₂_eq,
      minimizing_dist_eq hγ₂ t_loI s, ← hLeq]
    change |((t₀ : ℝ) - η) - (s : ℝ)| * dist p₀ q₁ = _
    rw [abs_sub_comm, abs_of_pos (by linarith)]
  have hw₁_col : w₁ = (C.LM.normAt p_loc w₁ / C.LM.normAt p_loc v₁) • v₁ := by
    apply chart_midpoint_collinear C hd0 hp_r_p' (by rw [hrw₁]; nlinarith)
      (by rw [hrw₁, hrv₁]; nlinarith) (by linarith [C.hρ_pos])
    rw [hp_symm, hw₁_eq, hv₁_eq, minimizing_dist_eq hγ₁ t_loI s, minimizing_dist_eq hγ₁ s t_hiI,
      minimizing_dist_eq hγ₁ t_loI t_hiI]
    change |((t₀ : ℝ) - η) - (s : ℝ)| * dist p₀ q₁ + |(s : ℝ) - ((t₀ : ℝ) + η)| * dist p₀ q₁ =
      |((t₀ : ℝ) - η) - ((t₀ : ℝ) + η)| * dist p₀ q₁
    rw [abs_sub_comm ((t₀ : ℝ) - η) (s : ℝ), abs_of_pos (by linarith),
      abs_sub_comm (s : ℝ) ((t₀ : ℝ) + η), abs_of_pos (by linarith),
      show ((t₀ : ℝ) - η) - ((t₀ : ℝ) + η) = -(2 * η) by ring, abs_neg, abs_of_pos (by linarith)]
    ring
  have hw₂_col : w₂ = (C.LM.normAt p_loc w₂ / C.LM.normAt p_loc v₂) • v₂ := by
    apply chart_midpoint_collinear C hd0 hp_r_p' (by rw [hrw₂]; nlinarith)
      (by rw [hrw₂, hrv₂]; nlinarith) (by linarith [C.hρ_pos])
    rw [hp_symm, hγ₁_eq_γ₂_lo, hw₂_eq, hv₂_eq, minimizing_dist_eq hγ₂ t_loI s,
      minimizing_dist_eq hγ₂ s t_hiI, minimizing_dist_eq hγ₂ t_loI t_hiI]
    change |((t₀ : ℝ) - η) - (s : ℝ)| * dist p₀ q₂ + |(s : ℝ) - ((t₀ : ℝ) + η)| * dist p₀ q₂ =
      |((t₀ : ℝ) - η) - ((t₀ : ℝ) + η)| * dist p₀ q₂
    rw [abs_sub_comm ((t₀ : ℝ) - η) (s : ℝ), abs_of_pos (by linarith),
      abs_sub_comm (s : ℝ) ((t₀ : ℝ) + η), abs_of_pos (by linarith),
      show ((t₀ : ℝ) - η) - ((t₀ : ℝ) + η) = -(2 * η) by ring, abs_neg, abs_of_pos (by linarith)]
    ring
  have hw_eq : w₁ = w₂ := by
    rw [hw₁_col, hw₂_col, hrw₁, hrw₂, hrv₁, hrv₂, hv₁_eq_v₂]
  rw [← hw₁_eq, ← hw₂_eq, hw_eq]

/-- Complete Part 2 of `OMA.S_mo_386537.main`:
every connected, second-countable smooth Riemannian manifold that is geodesically convex
satisfies `minimalLimitProperty`. -/
theorem part2_convex_implies_minimalLimit :
    ∀ (d : ℕ) (M : Type) [MetricSpace M] [ConnectedSpace M]
      [SecondCountableTopology M], hasSmoothRiemannianStructure d M →
        geodesicallyConvex M → minimalLimitProperty M := by
  intro d M _ _ _ hstr hconv
  have _ : LocallyCompactSpace M := by
    rcases hstr with ⟨charts, _, _, _, _⟩
    let _ : ChartedSpace (Coord d) M := charts
    exact ChartedSpace.locallyCompactSpace (Coord d) M
  exact minimalLimitProperty_of_geodesicallyConvex_of_localNonBranching hconv
    (localNonBranching_of_smoothRiemannian M hstr)

/-- Complete solution of `OMA.S_mo_386537.main`. -/
theorem mo_386537_solution :
    (∃ (M : Type) (metric : MetricSpace M),
      letI := metric
      ConnectedSpace M ∧ SecondCountableTopology M ∧
        hasSmoothRiemannianStructure 2 M ∧ minimalLimitProperty M ∧
        ¬ geodesicallyConvex M) ∧
    (∀ (d : ℕ) (M : Type) [MetricSpace M] [ConnectedSpace M]
      [SecondCountableTopology M], hasSmoothRiemannianStructure d M →
        geodesicallyConvex M → minimalLimitProperty M) :=
  ⟨CatenoidPlane.part1_counterexample, part2_convex_implies_minimalLimit⟩

end SmoothLocalNonBranching

end OMA.P_mo_386537

theorem OMA.solution : type_of% @OMA.S_mo_386537.main :=
  OMA.P_mo_386537.mo_386537_solution
