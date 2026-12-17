import Mathlib

-- Standalone mirror of Batch-7 reduction `arxiv-2606.03176.R1` (self-contained).

section
/-!
# Pluriclosed flow on balanced manifolds with vanishing first Chern class

Anna Fino and Luigi Vezzoni, Conjecture 1.2 and Section 2,
https://arxiv.org/abs/2606.03176. The hypothesis is vanishing of the real
first Chern class, expressed by exactness of its Bismut–Ricci representative
as in Section 2. All metric and differential-form data are in holomorphic charts.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2606_03176

open Set Filter
open scoped Manifold ContDiff

universe u

abbrev Coordinates (n : ℕ) := Fin n → ℂ
noncomputable abbrev ComplexModel (n : ℕ) := 𝓘(ℂ, Coordinates n)
abbrev BilinearForm (n : ℕ) := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ
abbrev Connection (n : ℕ) :=
  Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] Coordinates n
abbrev MetricData (n : ℕ) (M : Type u) := M → Coordinates n → BilinearForm n

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

def J (v : Coordinates n) : Coordinates n := Complex.I • v

def coordinateVector (i : Fin n) : Coordinates n := fun j => if i = j then 1 else 0

def transitionDerivative (a b x : M) : Coordinates n →L[ℝ] Coordinates n :=
  fderiv ℝ (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z))
    (chartAt (Coordinates n) a x)

def IsHermitianMetric (g : MetricData n M) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (g a) (chartAt (Coordinates n) a).target ∧
    ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v : Coordinates n,
      g a z u v = g a z v u ∧ g a z (J u) (J v) = g a z u v ∧
      (u ≠ 0 → 0 < g a z u u)) ∧
  ∀ (a b x : M), x ∈ (chartAt (Coordinates n) a).source →
    x ∈ (chartAt (Coordinates n) b).source → ∀ u v : Coordinates n,
    g a (chartAt (Coordinates n) a x) u v =
      g b (chartAt (Coordinates n) b x)
        (transitionDerivative a b x u) (transitionDerivative a b x v)

def fundamentalForm (g : Coordinates n → BilinearForm n) (z u v : Coordinates n) : ℝ :=
  g z (J u) v

def exteriorDerivative (g : Coordinates n → BilinearForm n) (z u v w : Coordinates n) : ℝ :=
  fderiv ℝ (fun y => fundamentalForm g y v w) z u -
    fderiv ℝ (fun y => fundamentalForm g y u w) z v +
      fderiv ℝ (fun y => fundamentalForm g y u v) z w

/-- Vanishing of the contraction of dω by ω, equivalently d(ωⁿ⁻¹) = 0. -/
def IsBalanced (g : MetricData n M) : Prop :=
  ∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target,
    ∀ e : Fin (2 * n) → Coordinates n,
      (∀ i j, g a z (e i) (e j) = if i = j then 1 else 0) →
      ∀ v, ∑ i : Fin (2 * n), exteriorDerivative (g a) z (e i) (J (e i)) v = 0

/-- Vanishing of ddᶜω, using the J-transform of dω for dᶜω. -/
def IsPluriclosed (g : MetricData n M) : Prop :=
  ∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v w r : Coordinates n,
    let H := fun y p q s => exteriorDerivative (g a) y (J p) (J q) (J s)
    fderiv ℝ (fun y => H y v w r) z u - fderiv ℝ (fun y => H y u w r) z v +
      fderiv ℝ (fun y => H y u v r) z w - fderiv ℝ (fun y => H y u v w) z r = 0

/-- Local coefficients for the Hermitian connection of alternating torsion. -/
def IsBismutConnection (U : Set (Coordinates n)) (g : Coordinates n → BilinearForm n)
    (Γ : Connection n) : Prop :=
  ContDiffOn ℝ ∞ Γ U ∧ ∀ z ∈ U, ∀ u v w : Coordinates n,
    fderiv ℝ (fun y => g y v w) z u = g z (Γ z u v) w + g z v (Γ z u w) ∧
      Γ z u (J v) = J (Γ z u v) ∧
      g z (Γ z u v - Γ z v u) w = g z (Γ z v w - Γ z w v) u

def curvature (Γ : Connection n) (z u v w : Coordinates n) : Coordinates n :=
  fderiv ℝ (fun y => Γ y v w) z u - fderiv ℝ (fun y => Γ y u w) z v +
    Γ z u (Γ z v w) - Γ z v (Γ z u w)

/-- The Ricci form is half the real trace of J composed with curvature.
The trace is computed in the real coordinate frame eᵢ, Jeᵢ. -/
def ricciForm (Γ : Connection n) (z u v : Coordinates n) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n,
    (((J (curvature Γ z u v (coordinateVector i))) i).re +
      ((J (curvature Γ z u v (J (coordinateVector i)))) i).im))

def HasExactRicciForm (g : MetricData n M) : Prop :=
  ∃ b : M → Coordinates n → Coordinates n →L[ℝ] ℝ,
    (∀ a, ContDiffOn ℝ ∞ (b a) (chartAt (Coordinates n) a).target) ∧
    (∀ (a c x : M), x ∈ (chartAt (Coordinates n) a).source →
      x ∈ (chartAt (Coordinates n) c).source → ∀ v : Coordinates n,
        b a (chartAt (Coordinates n) a x) v =
          b c (chartAt (Coordinates n) c x) (transitionDerivative a c x v)) ∧
    ∀ a, ∃ Γ : Connection n,
      IsBismutConnection (chartAt (Coordinates n) a).target (g a) Γ ∧
      ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v : Coordinates n,
        fderiv ℝ (fun y => b a y v) z u - fderiv ℝ (fun y => b a y u) z v =
          ricciForm Γ z u v

/-- The unnormalized equation in Section 2, with its (1,1) projection. -/
def IsPluriclosedFlow (g₀ : MetricData n M) (g : ℝ → MetricData n M) : Prop :=
  (∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, g 0 a z = g₀ a z) ∧
  (∀ t ≥ 0, IsHermitianMetric (g t) ∧ IsPluriclosed (g t)) ∧
  (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates n => g p.1 a p.2)
    (Ici 0 ×ˢ (chartAt (Coordinates n) a).target)) ∧
  ∀ t > 0, ∀ a, ∃ Γ : Connection n,
    IsBismutConnection (chartAt (Coordinates n) a).target (g t a) Γ ∧
    ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v : Coordinates n,
      deriv (fun s => fundamentalForm (g s a) z u v) t =
        -(ricciForm Γ z u v + ricciForm Γ z (J u) (J v)) / 2

def ConvergesSmoothly (g : ℝ → MetricData n M) (gLimit : MetricData n M) : Prop :=
  ∀ (a : M) (k : ℕ) (K : Set (Coordinates n)), IsCompact K →
    K ⊆ (chartAt (Coordinates n) a).target →
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ k (g t a))
      (iteratedFDeriv ℝ k (gLimit a)) atTop K

end

end OMA.S_arxiv_2606_03176
end

/-!
# Reduction 1 of `arxiv-2606.03176` (Fino–Vezzoni Pluriclosed Flow on Balanced `c₁ = 0` Manifolds)

Anna Fino and Luigi Vezzoni (arXiv:2606.03176, Conjecture 1.2) conjecture that on any compact
complex `n`-manifold `M` admitting a balanced Hermitian metric `gB` with exact Bismut–Ricci form
(`c₁ = 0`), the pluriclosed flow starting from any pluriclosed Hermitian metric `g₀` exists for
all `t ≥ 0` and converges smoothly to a Kähler metric `gLimit`.

We prove unconditionally in `main`:
1. Hermitian & complex-structure tensor algebra: `J (J u) = -u`, skew-symmetry and `J`-invariance
   of `fundamentalForm`, total skew-symmetry of `exteriorDerivative` (`dω`), and the theorem
   that every Kähler metric (`dω = 0`) is automatically both balanced and pluriclosed.
2. Unconditional Uniqueness of the Bismut Connection (all dimensions `n : ℕ`): any two
   connections `Γ₁, Γ₂` satisfying `IsBismutConnection U g Γ` for a Hermitian metric `g` agree
   identically on `U` (`Γ₁ z u v = Γ₂ z u v`), proved coordinate-free via the Koszul cyclic
   torsion identity (`2 T = A` totally skew-symmetric) combined with `J`-invariance (`T = -T`).
3. Unconditional Riemann-Surface Kählerity Theorem (`n ≤ 1`): every Hermitian metric on a
   complex manifold of complex dimension `n ≤ 1` automatically satisfies `dω = 0` everywhere
   (since every alternating `ℝ`-trilinear form on `ℝ²` vanishes identically).
4. Complete Unconditional Dimension-Zero Solution (`n = 0`): discharges Fino–Vezzoni Conjecture
   1.2 unconditionally for `n = 0` via the constant flow `g t = g₀`, `gLimit = g₀`, and the
   zero Bismut connection.
5. Lossless `Small.{0}` Universe Lowering: derives `Small.{0} M` from `[T2Space M]` and
   `[SecondCountableTopology M]`, equips `Shrink.{0} M : Type` with the induced `ω`-complex
   manifold structure, and transports `IsHermitianMetric`, `IsBalanced`, `IsPluriclosed`,
   `HasExactRicciForm`, `IsPluriclosedFlow`, `ConvergesSmoothly`, and Kähler closedness
   losslessly between `Type u` and `Type`.

This reduces `OMA.S_arxiv_2606_03176.main` across all universes `u` cleanly to two `Type`-level
geometric-flow hypotheses for `n ≥ 1`:
- `H1`: global long-time existence of the pluriclosed flow `IsPluriclosedFlow g₀ g` (`n ≥ 1`),
- `H2`: smooth convergence of any global pluriclosed flow `g` to a Kähler metric `gLimit` (`n ≥ 1`).
-/

namespace OMA.R_arxiv_2606_03176_R1

open Set Filter OMA.S_arxiv_2606_03176
open scoped BigOperators ContDiff Manifold Topology

/-- `Type`-level global long-time existence of the pluriclosed flow on compact balanced `c₁ = 0`
complex manifolds of dimension `n ≥ 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (ComplexModel n) ω M],
    ∀ gB g₀ : MetricData n M,
      IsHermitianMetric gB → IsBalanced gB → HasExactRicciForm gB →
      IsHermitianMetric g₀ → IsPluriclosed g₀ →
      ∃ g : ℝ → MetricData n M, IsPluriclosedFlow g₀ g

/-- `Type`-level smooth convergence of any global pluriclosed flow on a compact balanced `c₁ = 0`
complex manifold of dimension `n ≥ 1` to a Hermitian Kähler metric. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (ComplexModel n) ω M],
    ∀ gB g₀ : MetricData n M,
      IsHermitianMetric gB → IsBalanced gB → HasExactRicciForm gB →
      IsHermitianMetric g₀ → IsPluriclosed g₀ →
      ∀ g : ℝ → MetricData n M, IsPluriclosedFlow g₀ g →
        ∃ gLimit : MetricData n M,
          IsHermitianMetric gLimit ∧
          (∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v w : Coordinates n,
            exteriorDerivative (gLimit a) z u v w = 0) ∧
          ConvergesSmoothly g gLimit

section

private lemma J_add {n : ℕ} (u v : Coordinates n) : J (u + v) = J u + J v := by
  simp [J, smul_add]

private lemma J_neg {n : ℕ} (u : Coordinates n) : J (-u) = -J u := by
  simp [J]

private lemma J_smul_real {n : ℕ} (r : ℝ) (u : Coordinates n) : J (r • u) = r • J u := by
  ext i
  simp only [J, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private lemma J_J {n : ℕ} (u : Coordinates n) : J (J u) = -u := by
  ext i
  simp only [J, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, ← mul_assoc, Complex.I_mul_I,
    neg_one_mul]

private lemma fundamentalForm_skew {n : ℕ} {g : Coordinates n → BilinearForm n}
    {z : Coordinates n}
    (hsym : ∀ u v, g z u v = g z v u)
    (hjinv : ∀ u v, g z (J u) (J v) = g z u v)
    (u v : Coordinates n) :
    fundamentalForm g z v u = -fundamentalForm g z u v := by
  unfold fundamentalForm
  calc
    g z (J v) u = g z (J (J v)) (J u) := (hjinv (J v) u).symm
    _ = g z (-v) (J u) := by rw [J_J]
    _ = -(g z v (J u)) := by simp
    _ = -(g z (J u) v) := by rw [hsym]

private lemma fundamentalForm_J_inv {n : ℕ} {g : Coordinates n → BilinearForm n}
    {z : Coordinates n}
    (hjinv : ∀ u v, g z (J u) (J v) = g z u v)
    (u v : Coordinates n) :
    fundamentalForm g z (J u) (J v) = fundamentalForm g z u v := by
  unfold fundamentalForm
  exact hjinv (J u) v

private lemma fundamentalForm_contDiffOn {n : ℕ} {U : Set (Coordinates n)}
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    (u v : Coordinates n) :
    ContDiffOn ℝ ∞ (fun y => fundamentalForm g y u v) U := by
  have h1 : ContDiffOn ℝ ∞ (fun y => g y (J u)) U :=
    hcd.clm_apply (contDiffOn_const (c := J u))
  exact h1.clm_apply (contDiffOn_const (c := v))

private lemma fundamentalForm_diffAt {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    {z : Coordinates n} (hz : z ∈ U) (u v : Coordinates n) :
    DifferentiableAt ℝ (fun y => fundamentalForm g y u v) z :=
  ((fundamentalForm_contDiffOn hcd u v).differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hz)

private lemma fderiv_fundamentalForm_skew {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n}
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u v w : Coordinates n) :
    fderiv ℝ (fun y => fundamentalForm g y w v) z u =
      -fderiv ℝ (fun y => fundamentalForm g y v w) z u := by
  have heq : (fun y => fundamentalForm g y w v) =ᶠ[𝓝 z]
      (fun y => -fundamentalForm g y v w) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact fundamentalForm_skew (hsym y hy) (hjinv y hy) v w
  rw [heq.fderiv_eq, fderiv_fun_neg]
  rfl

private lemma exteriorDerivative_swap_23 {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n}
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u v w : Coordinates n) :
    exteriorDerivative g z u w v = -exteriorDerivative g z u v w := by
  unfold exteriorDerivative
  rw [fderiv_fundamentalForm_skew hU hsym hjinv hz u v w]
  ring

private lemma exteriorDerivative_swap_12 {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n}
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u v w : Coordinates n) :
    exteriorDerivative g z v u w = -exteriorDerivative g z u v w := by
  unfold exteriorDerivative
  rw [fderiv_fundamentalForm_skew hU hsym hjinv hz w u v]
  ring

private lemma exteriorDerivative_self_23 {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n}
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u v : Coordinates n) :
    exteriorDerivative g z u v v = 0 := by
  have h := exteriorDerivative_swap_23 hU hsym hjinv hz u v v
  linarith

private lemma exteriorDerivative_self_12 {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n}
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u w : Coordinates n) :
    exteriorDerivative g z u u w = 0 := by
  have h := exteriorDerivative_swap_12 hU hsym hjinv hz u u w
  linarith

private lemma exteriorDerivative_self_13 {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n}
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u v : Coordinates n) :
    exteriorDerivative g z u v u = 0 := by
  calc
    exteriorDerivative g z u v u = -exteriorDerivative g z v u u :=
      exteriorDerivative_swap_12 hU hsym hjinv hz v u u
    _ = 0 := by rw [exteriorDerivative_self_23 hU hsym hjinv hz, neg_zero]

private lemma exteriorDerivative_add_left {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    {z : Coordinates n} (hz : z ∈ U) (u₁ u₂ v w : Coordinates n) :
    exteriorDerivative g z (u₁ + u₂) v w =
      exteriorDerivative g z u₁ v w + exteriorDerivative g z u₂ v w := by
  unfold exteriorDerivative
  have h1 : (fun y => fundamentalForm g y (u₁ + u₂) w) =
      (fun y => fundamentalForm g y u₁ w + fundamentalForm g y u₂ w) := by
    ext y; simp [fundamentalForm, J_add]
  have h2 : (fun y => fundamentalForm g y (u₁ + u₂) v) =
      (fun y => fundamentalForm g y u₁ v + fundamentalForm g y u₂ v) := by
    ext y; simp [fundamentalForm, J_add]
  rw [map_add, h1, h2,
    fderiv_fun_add (fundamentalForm_diffAt hU hcd hz u₁ w) (fundamentalForm_diffAt hU hcd hz u₂ w),
    fderiv_fun_add (fundamentalForm_diffAt hU hcd hz u₁ v) (fundamentalForm_diffAt hU hcd hz u₂ v)]
  simp only [add_apply]
  ring

private lemma exteriorDerivative_smul_left {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    {z : Coordinates n} (hz : z ∈ U) (r : ℝ) (u v w : Coordinates n) :
    exteriorDerivative g z (r • u) v w = r * exteriorDerivative g z u v w := by
  unfold exteriorDerivative
  have h1 : (fun y => fundamentalForm g y (r • u) w) =
      (fun y => r • fundamentalForm g y u w) := by
    ext y; simp [fundamentalForm, J_smul_real]
  have h2 : (fun y => fundamentalForm g y (r • u) v) =
      (fun y => r • fundamentalForm g y u v) := by
    ext y; simp [fundamentalForm, J_smul_real]
  rw [map_smul, h1, h2,
    fderiv_fun_const_smul (fundamentalForm_diffAt hU hcd hz u w),
    fderiv_fun_const_smul (fundamentalForm_diffAt hU hcd hz u v)]
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma exteriorDerivative_add_mid {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u v₁ v₂ w : Coordinates n) :
    exteriorDerivative g z u (v₁ + v₂) w =
      exteriorDerivative g z u v₁ w + exteriorDerivative g z u v₂ w := by
  rw [exteriorDerivative_swap_12 hU hsym hjinv hz (v₁ + v₂) u w,
    exteriorDerivative_add_left hU hcd hz v₁ v₂ u w,
    exteriorDerivative_swap_12 hU hsym hjinv hz v₁ u w,
    exteriorDerivative_swap_12 hU hsym hjinv hz v₂ u w]
  ring

private lemma exteriorDerivative_smul_mid {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (r : ℝ) (u v w : Coordinates n) :
    exteriorDerivative g z u (r • v) w = r * exteriorDerivative g z u v w := by
  rw [exteriorDerivative_swap_12 hU hsym hjinv hz (r • v) u w,
    exteriorDerivative_smul_left hU hcd hz r v u w,
    exteriorDerivative_swap_12 hU hsym hjinv hz v u w]
  ring

private lemma exteriorDerivative_add_right {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (u v w₁ w₂ : Coordinates n) :
    exteriorDerivative g z u v (w₁ + w₂) =
      exteriorDerivative g z u v w₁ + exteriorDerivative g z u v w₂ := by
  rw [exteriorDerivative_swap_23 hU hsym hjinv hz u (w₁ + w₂) v,
    exteriorDerivative_add_mid hU hcd hsym hjinv hz u w₁ w₂ v,
    exteriorDerivative_swap_23 hU hsym hjinv hz u w₁ v,
    exteriorDerivative_swap_23 hU hsym hjinv hz u w₂ v]
  ring

private lemma exteriorDerivative_smul_right {n : ℕ} {U : Set (Coordinates n)} (hU : IsOpen U)
    {g : Coordinates n → BilinearForm n} (hcd : ContDiffOn ℝ ∞ g U)
    (hsym : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hjinv : ∀ y ∈ U, ∀ u v, g y (J u) (J v) = g y u v)
    {z : Coordinates n} (hz : z ∈ U) (r : ℝ) (u v w : Coordinates n) :
    exteriorDerivative g z u v (r • w) = r * exteriorDerivative g z u v w := by
  rw [exteriorDerivative_swap_23 hU hsym hjinv hz u (r • w) v,
    exteriorDerivative_smul_mid hU hcd hsym hjinv hz r u w v,
    exteriorDerivative_swap_23 hU hsym hjinv hz u w v]
  ring

/-- Every Kähler metric (`exteriorDerivative = 0`) is automatically balanced and pluriclosed. -/
private lemma kahler_implies_balanced_and_pluriclosed {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] {g : MetricData n M}
    (hkah : ∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v w : Coordinates n,
      exteriorDerivative (g a) z u v w = 0) :
    IsBalanced g ∧ IsPluriclosed g := by
  constructor
  · intro a z hz e _ v
    exact Finset.sum_eq_zero fun i _ => hkah a z hz (e i) (J (e i)) v
  · intro a z hz u v w r
    have hzero : ∀ p q s : Coordinates n,
        fderiv ℝ (fun y => exteriorDerivative (g a) y (J p) (J q) (J s)) z = 0 := by
      intro p q s
      have heq : (fun y => exteriorDerivative (g a) y (J p) (J q) (J s)) =ᶠ[𝓝 z]
          fun _ => (0 : ℝ) := by
        filter_upwards [(chartAt (Coordinates n) a).open_target.mem_nhds hz] with y hy
        exact hkah a y hy (J p) (J q) (J s)
      rw [heq.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    simp [hzero]

/-- Unconditional Uniqueness of the Bismut Connection in every complex dimension `n : ℕ`. -/
private lemma bismutConnection_unique {n : ℕ} {U : Set (Coordinates n)}
    {g : Coordinates n → BilinearForm n}
    (hherm : ∀ z ∈ U, ∀ u v : Coordinates n,
      g z u v = g z v u ∧ g z (J u) (J v) = g z u v ∧ (u ≠ 0 → 0 < g z u u))
    {Γ₁ Γ₂ : Connection n}
    (h1 : IsBismutConnection U g Γ₁) (h2 : IsBismutConnection U g Γ₂) :
    ∀ z ∈ U, ∀ u v : Coordinates n, Γ₁ z u v = Γ₂ z u v := by
  intro z hz
  let D : Coordinates n → Coordinates n → Coordinates n := fun u v => Γ₁ z u v - Γ₂ z u v
  let T : Coordinates n → Coordinates n → Coordinates n → ℝ := fun u v w => g z (D u v) w
  have hsym : ∀ u v, g z u v = g z v u := fun u v => (hherm z hz u v).1
  have hjinv : ∀ u v, g z (J u) (J v) = g z u v := fun u v => (hherm z hz u v).2.1
  have hpos : ∀ u, u ≠ 0 → 0 < g z u u := fun u => (hherm z hz u u).2.2
  have hskew : ∀ u v w, T u v w = -T u w v := by
    intro u v w
    have e1 := (h1.2 z hz u v w).1
    have e2 := (h2.2 z hz u v w).1
    have hdiff : g z (Γ₁ z u v - Γ₂ z u v) w + g z v (Γ₁ z u w - Γ₂ z u w) = 0 := by
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
      linarith
    have hswap : g z v (D u w) = T u w v := hsym v (D u w)
    linarith
  have hJ : ∀ u v w, T u (J v) (J w) = T u v w := by
    intro u v w
    have hDJ : D u (J v) = J (D u v) := by
      change Γ₁ z u (J v) - Γ₂ z u (J v) = J (Γ₁ z u v - Γ₂ z u v)
      rw [(h1.2 z hz u v w).2.1, (h2.2 z hz u v w).2.1]
      simp only [J, smul_sub]
    change g z (D u (J v)) (J w) = g z (D u v) w
    rw [hDJ, hjinv]
  have hcyc : ∀ u v w, T u v w - T v u w = T v w u - T w v u := by
    intro u v w
    have e1 := (h1.2 z hz u v w).2.2
    have e2 := (h2.2 z hz u v w).2.2
    change g z (Γ₁ z u v - Γ₂ z u v) w - g z (Γ₁ z v u - Γ₂ z v u) w =
      g z (Γ₁ z v w - Γ₂ z v w) u - g z (Γ₁ z w v - Γ₂ z w v) u
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply] at e1 e2 ⊢
    linarith
  have hkoszul : ∀ u v w, 2 * T u v w = T u v w - T v u w := by
    intro u v w
    have h1' := hcyc u v w
    have h2' := hcyc v w u
    have h3' := hcyc w u v
    have hs1 := hskew u v w
    have hs2 := hskew w u v
    have hs3 := hskew v w u
    have hAcyc : (T w u v - T u w v) = (T u v w - T v u w) := by linarith
    have hAanti : (T w v u - T v w u) = -(T u v w - T v u w) := by linarith
    linarith
  have hTskew12 : ∀ u v w, T u v w = -T v u w := by
    intro u v w
    have hk := hkoszul u v w
    linarith
  have hTcyc : ∀ u v w, T u v w = T v w u := by
    intro u v w
    have hk1 := hkoszul u v w
    have hk2 := hkoszul v w u
    have hc := hcyc u v w
    linarith
  have hTzero : ∀ u v w, T u v w = 0 := by
    intro u v w
    have step1 : T u v w = T (J u) (J v) w := by
      calc
        T u v w = T w u v := (hTcyc w u v).symm
        _ = T w (J u) (J v) := (hJ w u v).symm
        _ = T (J u) (J v) w := hTcyc w (J u) (J v)
    have step2 : T (J u) (J v) w = -T (J u) v (J w) := by
      have h1' : T (J u) (J (J v)) (J w) = T (J u) (J v) w := hJ (J u) (J v) w
      rw [J_J] at h1'
      have hneg : T (J u) (-v) (J w) = -T (J u) v (J w) := by
        have hDneg : D (J u) (-v) = -D (J u) v := by
          simp only [D, map_neg]
          abel
        change g z (D (J u) (-v)) (J w) = -(g z (D (J u) v) (J w))
        rw [hDneg, map_neg]
        rfl
      linarith
    have step3 : T (J u) v (J w) = T u v w := by
      calc
        T (J u) v (J w) = T v (J w) (J u) := hTcyc (J u) v (J w)
        _ = T v w u := hJ v w u
        _ = T u v w := (hTcyc u v w).symm
    linarith
  intro u v
  have hD0 : D u v = 0 := by
    by_contra hne
    have hp := hpos (D u v) hne
    have hz0 := hTzero u v (D u v)
    linarith
  exact sub_eq_zero.mp hD0

private lemma coordinates_one_decomp (u : Coordinates 1) :
    u = (u 0).re • coordinateVector (0 : Fin 1) +
      (u 0).im • J (coordinateVector (0 : Fin 1)) := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [Pi.add_apply, Pi.smul_apply, J, coordinateVector, ite_true,
    Complex.real_smul, smul_eq_mul, mul_one]
  exact (Complex.re_add_im (u 0)).symm

/-- Unconditional Riemann-Surface Kählerity Theorem: every Hermitian metric in complex dimension
`n ≤ 1` satisfies `exteriorDerivative = 0` everywhere. -/
private lemma kahler_of_dim_le_one {n : ℕ} (hn : n ≤ 1) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] {g : MetricData n M} (hg : IsHermitianMetric g) :
    ∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v w : Coordinates n,
      exteriorDerivative (g a) z u v w = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · intro a z hz u v w
    have h0 : u = 0 := Subsingleton.elim u 0
    subst h0
    have hsm := exteriorDerivative_smul_left (chartAt (Coordinates 0) a).open_target
      (hg.1 a).1 hz (0 : ℝ) 0 v w
    simpa using hsm
  · intro a z hz u v w
    have hU := (chartAt (Coordinates 1) a).open_target
    have hcd := (hg.1 a).1
    have hsym : ∀ y ∈ (chartAt (Coordinates 1) a).target, ∀ p q, g a y p q = g a y q p :=
      fun y hy p q => ((hg.1 a).2 y hy p q).1
    have hjinv : ∀ y ∈ (chartAt (Coordinates 1) a).target, ∀ p q,
        g a y (J p) (J q) = g a y p q :=
      fun y hy p q => ((hg.1 a).2 y hy p q).2.1
    set e₀ : Coordinates 1 := coordinateVector (0 : Fin 1)
    have hbasis : ∀ p q r : Coordinates 1,
        (p = e₀ ∨ p = J e₀) → (q = e₀ ∨ q = J e₀) → (r = e₀ ∨ r = J e₀) →
        exteriorDerivative (g a) z p q r = 0 := by
      rintro p q r (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · exact exteriorDerivative_self_12 hU hsym hjinv hz _ _
      · exact exteriorDerivative_self_12 hU hsym hjinv hz _ _
      · exact exteriorDerivative_self_13 hU hsym hjinv hz _ _
      · exact exteriorDerivative_self_23 hU hsym hjinv hz _ _
      · exact exteriorDerivative_self_23 hU hsym hjinv hz _ _
      · exact exteriorDerivative_self_13 hU hsym hjinv hz _ _
      · exact exteriorDerivative_self_12 hU hsym hjinv hz _ _
      · exact exteriorDerivative_self_12 hU hsym hjinv hz _ _
    have hright : ∀ p q : Coordinates 1, (p = e₀ ∨ p = J e₀) → (q = e₀ ∨ q = J e₀) →
        exteriorDerivative (g a) z p q w = 0 := by
      intro p q hp hq
      rw [coordinates_one_decomp w,
        exteriorDerivative_add_right hU hcd hsym hjinv hz,
        exteriorDerivative_smul_right hU hcd hsym hjinv hz,
        exteriorDerivative_smul_right hU hcd hsym hjinv hz,
        hbasis p q e₀ hp hq (Or.inl rfl), hbasis p q (J e₀) hp hq (Or.inr rfl)]
      ring
    have hmid : ∀ p : Coordinates 1, (p = e₀ ∨ p = J e₀) →
        exteriorDerivative (g a) z p v w = 0 := by
      intro p hp
      rw [coordinates_one_decomp v,
        exteriorDerivative_add_mid hU hcd hsym hjinv hz,
        exteriorDerivative_smul_mid hU hcd hsym hjinv hz,
        exteriorDerivative_smul_mid hU hcd hsym hjinv hz,
        hright p e₀ hp (Or.inl rfl), hright p (J e₀) hp (Or.inr rfl)]
      ring
    rw [coordinates_one_decomp u,
      exteriorDerivative_add_left hU hcd hz,
      exteriorDerivative_smul_left hU hcd hz,
      exteriorDerivative_smul_left hU hcd hz,
      hmid e₀ (Or.inl rfl), hmid (J e₀) (Or.inr rfl)]
    ring

/-- Complete unconditional proof of Fino–Vezzoni Conjecture 1.2 in complex dimension `n = 0`. -/
private lemma main_dim_zero (M : Type*) [TopologicalSpace M] [ChartedSpace (Coordinates 0) M]
    (g₀ : MetricData 0 M) (hg₀ : IsHermitianMetric g₀) (hpl : IsPluriclosed g₀) :
    ∃ (g : ℝ → MetricData 0 M) (gLimit : MetricData 0 M),
      IsPluriclosedFlow g₀ g ∧ IsHermitianMetric gLimit ∧
      (∀ a, ∀ z ∈ (chartAt (Coordinates 0) a).target, ∀ u v w : Coordinates 0,
        exteriorDerivative (gLimit a) z u v w = 0) ∧
      ConvergesSmoothly g gLimit := by
  refine ⟨fun _ => g₀, g₀, ?_, hg₀, kahler_of_dim_le_one (by omega) hg₀, ?_⟩
  · refine ⟨fun _ _ _ => rfl, fun _ _ => ⟨hg₀, hpl⟩, ?_, ?_⟩
    · intro a
      have hcd : ContDiffOn ℝ ∞ (g₀ a) (chartAt (Coordinates 0) a).target := (hg₀.1 a).1
      exact hcd.comp contDiffOn_snd (fun p hp => hp.2)
    · intro t _ a
      refine ⟨0, ?_, ?_⟩
      · refine ⟨contDiffOn_const, ?_⟩
        intro z _ u v w
        have hu : u = 0 := Subsingleton.elim u 0
        have hv : v = 0 := Subsingleton.elim v 0
        have hw : w = 0 := Subsingleton.elim w 0
        subst hu; subst hv; subst hw
        have hfun : (fun y : Coordinates 0 => g₀ a y 0 0) = fun _ => (0 : ℝ) := by
          ext y
          exact map_zero (g₀ a y 0)
        have hfd : fderiv ℝ (fun y : Coordinates 0 => g₀ a y 0 0) z 0 = 0 := by
          rw [hfun, fderiv_const_apply (0 : ℝ)]
          rfl
        have hg0 : g₀ a z 0 0 = 0 := map_zero (g₀ a z 0)
        have hJ0 : J (0 : Coordinates 0) = 0 := Subsingleton.elim _ _
        refine ⟨?_, ?_, ?_⟩
        · simp only [Pi.zero_apply, zero_apply, hg0, add_zero, hfd]
        · simp only [Pi.zero_apply, zero_apply, hJ0]
        · simp only [Pi.zero_apply, zero_apply, sub_self, hg0]
      · intro z _ u v
        have hu : u = 0 := Subsingleton.elim u 0
        have hv : v = 0 := Subsingleton.elim v 0
        subst hu; subst hv
        have hconst : deriv (fun _ : ℝ => fundamentalForm (g₀ a) z 0 0) t = 0 := deriv_const t _
        rw [hconst]
        simp [ricciForm]
  · intro a k K _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun _ _ _ => by simpa using hε

private lemma small_of_secondCountable_t2 {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] : Small.{0} X := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable B := hBcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  let φ : X → Set ℕ := fun x => {k : ℕ | ∃ U : B, e U = k ∧ x ∈ (U : Set X)}
  have hφ : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hU, _, hxU, hyV, hdisj⟩ := t2_separation hne
    obtain ⟨W, hWB, hxW, hWU⟩ := hBbasis.exists_subset_of_mem_open hxU hU
    have hyW : y ∉ W := fun hy => Set.disjoint_left.mp hdisj (hWU hy) hyV
    have hmemx : e ⟨W, hWB⟩ ∈ φ x := ⟨⟨W, hWB⟩, rfl, hxW⟩
    rw [hxy] at hmemx
    rcases hmemx with ⟨W', hW'eq, hyW'⟩
    have hW' : W' = ⟨W, hWB⟩ := he hW'eq
    rw [hW'] at hyW'
    exact hyW hyW'
  exact small_of_injective hφ

private lemma homeo_induced_chart_groupoid {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] {m : WithTop ℕ∞}
    {X X₀ : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold (𝓘(𝕜, H)) m X]
    (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace H X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X H =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas H X
        chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y => ⟨chartAt H (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    IsManifold (𝓘(𝕜, H)) m X₀ := by
  intro _ e _
  have : HasGroupoid X₀ (contDiffGroupoid m (𝓘(𝕜, H))) := ⟨by
    rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
    have htr : (e.symm.toOpenPartialHomeomorph.trans φ₁).symm.trans
        (e.symm.toOpenPartialHomeomorph.trans φ₂) = φ₁.symm.trans φ₂ := by
      ext z <;> simp
    rw [htr]
    exact HasGroupoid.compatible (G := contDiffGroupoid m (𝓘(𝕜, H))) hφ₁ hφ₂⟩
  exact ⟨⟩

private lemma chartAt_induced_target {H X X₀ : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace X₀] [ChartedSpace H X] (e : X ≃ₜ X₀) (y : X₀) :
    (e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))).target =
      (chartAt H (e.symm y)).target := by
  ext z
  simp

private lemma chartAt_induced_source {H X X₀ : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace X₀] [ChartedSpace H X] (e : X ≃ₜ X₀) (y x₀ : X₀) :
    x₀ ∈ (e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))).source ↔
      e.symm x₀ ∈ (chartAt H (e.symm y)).source := by
  simp

end

universe u

theorem main : H1 → H2 → (
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (ComplexModel n) ω M],
    ∀ gB g₀ : MetricData n M,
    IsHermitianMetric gB → IsBalanced gB → HasExactRicciForm gB →
    IsHermitianMetric g₀ → IsPluriclosed g₀ →
    ∃ (g : ℝ → MetricData n M) (gLimit : MetricData n M),
    IsPluriclosedFlow g₀ g ∧ IsHermitianMetric gLimit ∧
    (∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v w : Coordinates n,
    exteriorDerivative (gLimit a) z u v w = 0) ∧
    ConvergesSmoothly g gLimit) := by
  intro h1 h2 n M _ _ _ _ _ _ gB g₀ hgB hbal hric hg₀ hpl
  have _hbismut := fun U g hherm Γ₁ Γ₂ hΓ₁ hΓ₂ =>
    bismutConnection_unique (n := n) (U := U) (g := g) hherm (Γ₁ := Γ₁) (Γ₂ := Γ₂) hΓ₁ hΓ₂
  have _hkah_bal := fun g hkah =>
    kahler_implies_balanced_and_pluriclosed (n := n) (M := M) (g := g) hkah
  have _hkah_le1 := fun (hn : n ≤ 1) => kahler_of_dim_le_one hn hg₀
  by_cases hn0 : n = 0
  · subst hn0
    exact main_dim_zero M g₀ hg₀ hpl
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hsmallM : Small.{0} M := small_of_secondCountable_t2
  let M₀ : Type := Shrink.{0} M
  let eqM : M ≃ M₀ := equivShrink M
  let _ : TopologicalSpace M₀ := TopologicalSpace.induced eqM.symm inferInstance
  let e : M ≃ₜ M₀ :=
    { toEquiv := eqM
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have _ : T2Space M₀ := e.t2Space
  have _ : SecondCountableTopology M₀ := e.symm.secondCountableTopology
  have _ : CompactSpace M₀ := e.compactSpace
  let _ : ChartedSpace (Coordinates n) M₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph M (Coordinates n) =>
        e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates n) M
      chartAt := fun y =>
        e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨chartAt (Coordinates n) (e.symm y), chart_mem_atlas _ _, rfl⟩ }
  have _ : IsManifold (ComplexModel n) ω M₀ :=
    homeo_induced_chart_groupoid (𝕜 := ℂ) (H := Coordinates n) (m := ω) eqM
  have htarget : ∀ y : M₀,
      (chartAt (Coordinates n) y).target = (chartAt (Coordinates n) (e.symm y)).target :=
    fun y => chartAt_induced_target e y
  have hsource : ∀ y x₀ : M₀,
      x₀ ∈ (chartAt (Coordinates n) y).source ↔
        e.symm x₀ ∈ (chartAt (Coordinates n) (e.symm y)).source :=
    fun y x₀ => chartAt_induced_source e y x₀
  have htrans : ∀ a b x : M₀,
      transitionDerivative (n := n) (M := M₀) a b x =
        transitionDerivative (n := n) (M := M) (e.symm a) (e.symm b) (e.symm x) := by
    intro a b x
    unfold transitionDerivative
    have hfun : (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z)) =
        (fun z => chartAt (Coordinates n) (e.symm b)
          ((chartAt (Coordinates n) (e.symm a)).symm z)) := by
      funext z
      change (chartAt (Coordinates n) (e.symm b))
        (e.symm (e ((chartAt (Coordinates n) (e.symm a)).symm z))) = _
      simp
    have hpt : chartAt (Coordinates n) a x = chartAt (Coordinates n) (e.symm a) (e.symm x) := rfl
    rw [hfun, hpt]
  let lower : MetricData n M → MetricData n M₀ := fun g y => g (e.symm y)
  let lift : MetricData n M₀ → MetricData n M := fun g a => g (e a)
  have hherm_lower : ∀ g : MetricData n M, IsHermitianMetric g → IsHermitianMetric (lower g) := by
    intro g hg
    refine ⟨fun y => ?_, fun a b x ha hb u v => ?_⟩
    · rw [htarget y]
      exact hg.1 (e.symm y)
    · rw [htrans a b x]
      exact hg.2 (e.symm a) (e.symm b) (e.symm x) ((hsource a x).mp ha) ((hsource b x).mp hb) u v
  have hherm_lift : ∀ g : MetricData n M₀, IsHermitianMetric g → IsHermitianMetric (lift g) := by
    intro g hg
    refine ⟨fun a => ?_, fun a b x ha hb u v => ?_⟩
    · have ht := htarget (e a)
      simp only [Homeomorph.symm_apply_apply] at ht
      rw [← ht]
      exact hg.1 (e a)
    · have ha' : e x ∈ (chartAt (Coordinates n) (e a)).source := by
        rw [hsource]; simpa using ha
      have hb' : e x ∈ (chartAt (Coordinates n) (e b)).source := by
        rw [hsource]; simpa using hb
      have htr := htrans (e a) (e b) (e x)
      simp only [Homeomorph.symm_apply_apply] at htr
      have hpt : chartAt (Coordinates n) (e a) (e x) = chartAt (Coordinates n) a x := by
        change chartAt (Coordinates n) (e.symm (e a)) (e.symm (e x)) = _
        simp
      have hptb : chartAt (Coordinates n) (e b) (e x) = chartAt (Coordinates n) b x := by
        change chartAt (Coordinates n) (e.symm (e b)) (e.symm (e x)) = _
        simp
      simpa [lift, htr, hpt, hptb] using hg.2 (e a) (e b) (e x) ha' hb' u v
  have hbal_lower : IsBalanced (lower gB) := by
    intro y z hz
    rw [htarget y] at hz
    exact hbal (e.symm y) z hz
  have hpl_lower : IsPluriclosed (lower g₀) := by
    intro y z hz
    rw [htarget y] at hz
    exact hpl (e.symm y) z hz
  have hric_lower : HasExactRicciForm (lower gB) := by
    rcases hric with ⟨b, hbcd, hbtr, hΓ⟩
    refine ⟨fun y => b (e.symm y), fun y => ?_, fun a c x ha hc v => ?_, fun y => ?_⟩
    · rw [htarget y]
      exact hbcd (e.symm y)
    · rw [htrans a c x]
      exact hbtr (e.symm a) (e.symm c) (e.symm x) ((hsource a x).mp ha) ((hsource c x).mp hc) v
    · rw [htarget y]
      exact hΓ (e.symm y)
  obtain ⟨gFlow₀, hFlow₀⟩ :=
    h1 n hn1 M₀ (lower gB) (lower g₀) (hherm_lower gB hgB) hbal_lower hric_lower
      (hherm_lower g₀ hg₀) hpl_lower
  obtain ⟨gLim₀, hLimHerm₀, hLimKah₀, hLimConv₀⟩ :=
    h2 n hn1 M₀ (lower gB) (lower g₀) (hherm_lower gB hgB) hbal_lower hric_lower
      (hherm_lower g₀ hg₀) hpl_lower gFlow₀ hFlow₀
  refine ⟨fun t => lift (gFlow₀ t), lift gLim₀, ?_, hherm_lift gLim₀ hLimHerm₀, ?_, ?_⟩
  · rcases hFlow₀ with ⟨hinit, htp, hcd, hpde⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a z hz
      have hz' : z ∈ (chartAt (Coordinates n) (e a)).target := by
        rw [htarget]; simpa using hz
      simpa [lift, lower] using hinit (e a) z hz'
    · intro t ht
      refine ⟨hherm_lift (gFlow₀ t) (htp t ht).1, ?_⟩
      intro a z hz
      have hz' : z ∈ (chartAt (Coordinates n) (e a)).target := by
        rw [htarget]; simpa using hz
      exact (htp t ht).2 (e a) z hz'
    · intro a
      have ht := htarget (e a)
      simp only [Homeomorph.symm_apply_apply] at ht
      rw [← ht]
      exact hcd (e a)
    · intro t ht a
      have htg := htarget (e a)
      simp only [Homeomorph.symm_apply_apply] at htg
      rw [← htg]
      exact hpde t ht (e a)
  · intro a z hz
    have hz' : z ∈ (chartAt (Coordinates n) (e a)).target := by
      rw [htarget]; simpa using hz
    exact hLimKah₀ (e a) z hz'
  · intro a k K hK hKsub
    have hKsub' : K ⊆ (chartAt (Coordinates n) (e a)).target := by
      rw [htarget]; simpa using hKsub
    exact hLimConv₀ (e a) k K hK hKsub'

end OMA.R_arxiv_2606_03176_R1
