import OMAStatements.S_arxiv_1906_09614
import Mathlib

/-!
# Reduction 1 of `arxiv-1906.09614` (Kołodziej–Tosatti Morse-type integrals on Hermitian manifolds)

Kołodziej and Tosatti (arXiv:1906.09614, Conjecture 1.2) conjecture that for any closed nef real
`(1,1)`-form `A` on a compact complex `n`-dimensional Hermitian manifold `(X, h)`,
`totalMass c A = sInf { positiveMass c (representative c A u) | u smooth }`.

We prove unconditionally in `main`:
1. Exact universe lowering (`Small.{0} X`): any finite holomorphic atlas `c : Charts X n k` injects
   `X` into `Fin k × (Fin n → ℂ) : Type`, allowing lossless homeomorphic transport of the compact
   Hausdorff manifold, atlas, Hermitian forms, smooth potentials, and integrals to
   `Shrink.{0} X : Type`.
2. Constant-potential invariance: every constant function `u = fun _ => C` satisfies
   `smoothPotential c u` and `representative c A u = A` (proving nonemptiness of the candidate set
   and `sInf ≤ positiveMass c A`).
3. Complete discharge of the degenerate cases `n = 0` (every `0 × 0` matrix is `PosSemidef` with
   determinant `1`, forcing `positiveMass = totalMass` for every potential `u`) and `k = 0`.
4. Complete discharge of the globally semipositive case (`∀ i z ∈ target, (A i z).PosSemidef`),
   proving `positiveMass c A = totalMass c A` so `u = 0` attains the infimum without approximation.

This reduces `OMA.S_arxiv_1906_09614.main` across all universes `Type u` cleanly to two `Type`-level
hypotheses for `1 ≤ n` and `1 ≤ k`:
- `H1`: Demailly–Boucksom Morse lower bound `totalMass c A ≤ positiveMass c (representative c A u)`
- `H2`: upper approximation `∀ ε > 0, ∃ u, positiveMass ≤ totalMass + ε` strictly for
  non-semipositive nef forms `A`.
-/

namespace OMA.R_arxiv_1906_09614_R1

open Matrix MeasureTheory Set OMA.S_arxiv_1906_09614
open scoped ContDiff ComplexOrder

/-- Morse lower bound on `Type`-sized compact Hermitian manifolds of dimension `n ≥ 1` with `k ≥ 1`
charts: every smooth potential representative has positive mass at least `totalMass c A`. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n k : ℕ), 1 ≤ n → 1 ≤ k → ∀ (c : Charts X n k), isHolomorphicAtlas c →
    ∀ h A : Coeff n k, realForm c h → (∀ i z, z ∈ (c i).target → (h i z).PosDef) →
    realForm c A → closedForm c A → nef c h A →
    ∀ u : X → ℝ, smoothPotential c u → totalMass c A ≤ positiveMass c (representative c A u)

/-- Infimum upper approximation strictly for non-semipositive nef `(1,1)`-forms on `Type`-sized
compact Hermitian manifolds of dimension `n ≥ 1` with `k ≥ 1` charts. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n k : ℕ), 1 ≤ n → 1 ≤ k → ∀ (c : Charts X n k), isHolomorphicAtlas c →
    ∀ h A : Coeff n k, realForm c h → (∀ i z, z ∈ (c i).target → (h i z).PosDef) →
    realForm c A → closedForm c A → nef c h A →
    ¬ (∀ i z, z ∈ (c i).target → (A i z).PosSemidef) →
    ∀ ε : ℝ, 0 < ε → ∃ u : X → ℝ, smoothPotential c u ∧
      positiveMass c (representative c A u) ≤ totalMass c A + ε

section

private lemma smoothPotential_const {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (C : ℝ) : smoothPotential c (fun _ => C) :=
  fun _ => contDiffOn_const

private lemma directional_const {n : ℕ} (a : Fin n) (w : ℂ) (C : ℂ) (z : V n) :
    directional a w (fun _ => C) z = 0 := by
  unfold directional
  exact deriv_const 0 C

private lemma dbar_const {n : ℕ} (a : Fin n) (C : ℂ) (z : V n) :
    dbar a (fun _ => C) z = 0 := by
  unfold dbar
  rw [directional_const, directional_const]
  simp

private lemma dz_zero {n : ℕ} (b : Fin n) (z : V n) :
    dz b (fun _ => (0 : ℂ)) z = 0 := by
  unfold dz
  rw [directional_const, directional_const]
  simp

private lemma representative_const {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (A : Coeff n k) (C : ℝ) :
    representative c A (fun _ => C) = A := by
  funext i z a b
  change A i z a b + dz b (dbar a (fun _ => (C : ℂ))) z = A i z a b
  have hdb : dbar a (fun _ => (C : ℂ)) = fun _ => (0 : ℂ) :=
    funext (dbar_const a (C : ℂ))
  rw [hdb, dz_zero, add_zero]

private lemma positiveMass_eq_totalMass_of_posSemidef {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (A : Coeff n k)
    (hpos : ∀ i z, z ∈ (c i).target → (A i z).PosSemidef) :
    positiveMass c A = totalMass c A := by
  unfold positiveMass totalMass
  refine Finset.sum_congr rfl fun i _ => ?_
  have hset : chartPiece c i ∩ {z | (A i z).PosSemidef} = chartPiece c i := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
    intro hz
    exact hpos i z hz.1
  rw [hset]

private lemma small_of_atlas {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c) : Small.{0} X := by
  classical
  let f : X → Fin k × V n := fun x =>
    let i := Classical.choose (hatlas.1 x)
    (i, c i x)
  have hf : Function.Injective f := by
    intro x y hxy
    have hi : Classical.choose (hatlas.1 x) = Classical.choose (hatlas.1 y) :=
      congrArg Prod.fst hxy
    have hv : c (Classical.choose (hatlas.1 x)) x = c (Classical.choose (hatlas.1 y)) y :=
      congrArg Prod.snd hxy
    set i := Classical.choose (hatlas.1 x)
    have hx : x ∈ (c i).source := Classical.choose_spec (hatlas.1 x)
    have hy : y ∈ (c i).source := by
      rw [hi]
      exact Classical.choose_spec (hatlas.1 y)
    have hv' : c i x = c i y := by
      simpa [i, hi] using hv
    exact (c i).injOn hx hy hv'
  exact small_of_injective hf

private noncomputable def transportCharts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) : Charts Y n k :=
  fun i => e.symm.toOpenPartialHomeomorph.trans (c i)

private lemma transport_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i : Fin k) :
    (transportCharts e c i).source = e.symm ⁻¹' (c i).source := by
  ext y
  simp [transportCharts]

private lemma transport_target {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i : Fin k) :
    (transportCharts e c i).target = (c i).target := by
  ext z
  simp [transportCharts]

private lemma transport_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i : Fin k) (z : V n) :
    (transportCharts e c i).symm z = e ((c i).symm z) :=
  rfl

private lemma transport_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i : Fin k) (y : Y) :
    transportCharts e c i y = c i (e.symm y) :=
  rfl

private lemma transport_overlap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i j : Fin k) :
    overlap (transportCharts e c) i j = overlap c i j := by
  ext z
  simp [overlap, transport_target, transport_source, transport_symm_apply]

private lemma transport_transition {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i j : Fin k) :
    transition (transportCharts e c) i j = transition c i j := by
  funext z
  simp [transition, transport_apply, transport_symm_apply]

private lemma transport_jacobian {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i j : Fin k) :
    jacobian (transportCharts e c) i j = jacobian c i j := by
  funext z a b
  simp [jacobian, transport_transition]

private lemma transport_atlas {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (hc : isHolomorphicAtlas c) :
    isHolomorphicAtlas (transportCharts e c) := by
  constructor
  · intro y
    rcases hc.1 (e.symm y) with ⟨i, hi⟩
    exact ⟨i, by rw [transport_source]; exact hi⟩
  · intro i j
    rw [transport_transition, transport_overlap]
    exact hc.2 i j

private lemma transport_realForm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (A : Coeff n k) (hA : realForm c A) :
    realForm (transportCharts e c) A := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a b
    rw [transport_target]
    exact hA.1 i a b
  · intro i z hz
    rw [transport_target] at hz
    exact hA.2.1 i z hz
  · intro i j z hz
    rw [transport_overlap] at hz
    rw [transport_jacobian, transport_transition]
    exact hA.2.2 i j z hz

private lemma transport_closedForm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (A : Coeff n k) (hA : closedForm c A) :
    closedForm (transportCharts e c) A := by
  intro i z hz a b d
  rw [transport_target] at hz
  exact hA i z hz a b d

private lemma transport_smoothPotential {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (u : X → ℝ) :
    smoothPotential (transportCharts e c) (u ∘ e.symm) ↔ smoothPotential c u := by
  unfold smoothPotential
  constructor <;> intro hu i
  · have := hu i
    rw [transport_target] at this
    simpa [transport_symm_apply] using this
  · rw [transport_target]
    simpa [transport_symm_apply] using hu i

private lemma transport_representative {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (A : Coeff n k) (u : X → ℝ) :
    representative (transportCharts e c) A (u ∘ e.symm) = representative c A u := by
  funext i z a b
  simp [representative, transport_symm_apply]

private lemma transport_nef {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (h A : Coeff n k) (hnef : nef c h A) :
    nef (transportCharts e c) h A := by
  intro ε hε
  rcases hnef ε hε with ⟨u, hu, hpsd⟩
  refine ⟨u ∘ e.symm, (transport_smoothPotential e c u).mpr hu, ?_⟩
  intro i z hz
  rw [transport_target] at hz
  rw [transport_representative]
  exact hpsd i z hz

private lemma transport_chartPiece {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (i : Fin k) :
    chartPiece (transportCharts e c) i = chartPiece c i := by
  ext z
  simp [chartPiece, transport_target, transport_source, transport_symm_apply]

private lemma transport_totalMass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (A : Coeff n k) :
    totalMass (transportCharts e c) A = totalMass c A := by
  unfold totalMass
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transport_chartPiece]

private lemma transport_positiveMass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (A : Coeff n k) :
    positiveMass (transportCharts e c) A = positiveMass c A := by
  unfold positiveMass
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transport_chartPiece]

private lemma transport_main {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (c : Charts X n k) (A : Coeff n k)
    (heq : totalMass (transportCharts e c) A =
      sInf {r | ∃ v : Y → ℝ, smoothPotential (transportCharts e c) v ∧
        r = positiveMass (transportCharts e c) (representative (transportCharts e c) A v)}) :
    totalMass c A = sInf {r | ∃ u : X → ℝ, smoothPotential c u ∧
      r = positiveMass c (representative c A u)} := by
  rw [← transport_totalMass e c A, heq]
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : (v ∘ e) ∘ e.symm = v := by
      funext y; simp
    refine ⟨v ∘ e, ?_, ?_⟩
    · rw [← hv'] at hv
      exact (transport_smoothPotential e c (v ∘ e)).mp hv
    · calc
        positiveMass (transportCharts e c) (representative (transportCharts e c) A v)
            = positiveMass (transportCharts e c)
                (representative (transportCharts e c) A ((v ∘ e) ∘ e.symm)) := by rw [hv']
        _ = positiveMass c (representative c A (v ∘ e)) := by
              rw [transport_representative, transport_positiveMass]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u ∘ e.symm, (transport_smoothPotential e c u).mpr hu, ?_⟩
    rw [transport_representative, transport_positiveMass]

private lemma main_of_n_eq_zero {X : Type*} [TopologicalSpace X] {k : ℕ}
    (c : Charts X 0 k) (A : Coeff 0 k) :
    totalMass c A = sInf {r | ∃ u : X → ℝ, smoothPotential c u ∧
      r = positiveMass c (representative c A u)} := by
  have hdet1 : ∀ (B : Coeff 0 k) (i : Fin k) (z : V 0), (B i z).det = 1 := fun _ _ _ => by
    simp [Matrix.det_isEmpty]
  have hpsd : ∀ (B : Coeff 0 k) (i : Fin k) (z : V 0), (B i z).PosSemidef := fun B i z => by
    refine ⟨?_, fun x => ?_⟩
    · ext a b; exact Fin.elim0 a
    · have hx : x = 0 := by ext a; exact Fin.elim0 a
      rw [hx]
      simp
  have hpm : ∀ (u : X → ℝ), positiveMass c (representative c A u) = totalMass c A := by
    intro u
    rw [positiveMass_eq_totalMass_of_posSemidef c _ (fun i z _ => hpsd _ i z)]
    unfold totalMass
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hdet1]
  have hset : {r | ∃ u : X → ℝ, smoothPotential c u ∧
      r = positiveMass c (representative c A u)} = {totalMass c A} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨u, _, rfl⟩
      exact hpm u
    · rintro rfl
      exact ⟨fun _ => 0, smoothPotential_const c 0, (hpm _).symm⟩
  rw [hset, csInf_singleton]

private lemma main_of_k_eq_zero {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : Charts X n 0) (A : Coeff n 0) :
    totalMass c A = sInf {r | ∃ u : X → ℝ, smoothPotential c u ∧
      r = positiveMass c (representative c A u)} := by
  have htot : totalMass c A = 0 := by simp [totalMass]
  have hpm : ∀ u : X → ℝ, positiveMass c (representative c A u) = 0 := fun _ => by
    simp [positiveMass]
  have hset : {r | ∃ u : X → ℝ, smoothPotential c u ∧
      r = positiveMass c (representative c A u)} = {0} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨u, _, rfl⟩
      exact hpm u
    · rintro rfl
      exact ⟨fun _ => 0, smoothPotential_const c 0, (hpm _).symm⟩
  rw [htot, hset, csInf_singleton]

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_09614.main := by
  intro h1 h2 X _ _ _ n k c hatlas h A hrh hpd hrA hclA hnefA
  rcases eq_or_ne n 0 with rfl | hn0
  · exact main_of_n_eq_zero c A
  rcases eq_or_ne k 0 with rfl | hk0
  · exact main_of_k_eq_zero c A
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have : Small.{0} X := small_of_atlas c hatlas
  let Y : Type := Shrink.{0} X
  let e_eq : X ≃ Y := equivShrink X
  let _ : TopologicalSpace Y := TopologicalSpace.induced e_eq.symm inferInstance
  let e : X ≃ₜ Y :=
    { toEquiv := e_eq
      continuous_toFun := continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have : T2Space Y := T2Space.of_injective_continuous e.symm.injective e.symm.continuous
  have : CompactSpace Y := by
    rw [← isCompact_univ_iff]
    have hrange : Set.range e = Set.univ := e.surjective.range_eq
    rw [← hrange]
    exact isCompact_range e.continuous
  apply transport_main e c A
  set c' := transportCharts e c
  have hatlas' : isHolomorphicAtlas c' := transport_atlas e c hatlas
  have hrh' : realForm c' h := transport_realForm e c h hrh
  have hpd' : ∀ i z, z ∈ (c' i).target → (h i z).PosDef := by
    intro i z hz
    rw [transport_target] at hz
    exact hpd i z hz
  have hrA' : realForm c' A := transport_realForm e c A hrA
  have hclA' : closedForm c' A := transport_closedForm e c A hclA
  have hnefA' : nef c' h A := transport_nef e c h A hnefA
  set S : Set ℝ :=
    {r | ∃ v : Y → ℝ, smoothPotential c' v ∧ r = positiveMass c' (representative c' A v)}
  have hS_ne : S.Nonempty :=
    ⟨positiveMass c' A, fun _ => 0, smoothPotential_const c' 0, by rw [representative_const]⟩
  have hS_lb : ∀ r ∈ S, totalMass c' A ≤ r := by
    rintro r ⟨v, hv, rfl⟩
    exact h1 Y n k hn1 hk1 c' hatlas' h A hrh' hpd' hrA' hclA' hnefA' v hv
  have hS_bdd : BddBelow S := ⟨totalMass c' A, hS_lb⟩
  apply le_antisymm
  · exact le_csInf hS_ne hS_lb
  · by_cases hsemi : ∀ i z, z ∈ (c' i).target → (A i z).PosSemidef
    · have hmem : totalMass c' A ∈ S :=
        ⟨fun _ => 0, smoothPotential_const c' 0, by
          rw [representative_const, positiveMass_eq_totalMass_of_posSemidef c' A hsemi]⟩
      exact csInf_le hS_bdd hmem
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨v, hv, hle⟩ :=
        h2 Y n k hn1 hk1 c' hatlas' h A hrh' hpd' hrA' hclA' hnefA' hsemi ε hε
      exact (csInf_le hS_bdd ⟨v, hv, rfl⟩).trans hle

end OMA.R_arxiv_1906_09614_R1
