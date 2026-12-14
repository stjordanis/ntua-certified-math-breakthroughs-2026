/-
Copyright 2026 Stylianos Iordanis.
Wave-12 Pure-Lean 4.33.1 Miner F — Kourovka Notebook 21st Edition Problem 19.47.

Problem 19.47 (V. A. Koibaev, Kourovka Notebook 21st Edition, arXiv:1401.0300, `\ai`-flagged):
Let $K$ be a finite extension of degree $n$ of a field $k$ of odd characteristic. The
multiplicative group $K^*$ embeds into $\mathrm{Aut}_k(K) \cong \mathrm{GL}(n, k)$ by left
multiplication, yielding the nonsplit maximal torus $T(K/k)$. A subgroup of $\mathrm{GL}(n, k)$
is rich in transvections if it contains all elementary transvections.
Question: If $H \le \mathrm{GL}(n, k)$ contains $T(K/k)$ and a one-dimensional transformation
(an element $g \in \mathrm{GL}(n, k)$ with $\dim_k \operatorname{im}(g - I) = 1$), must $H$ be
rich in transvections?

Answer: NO, for EVERY field $k$ with $\operatorname{char}(k) \ne 2$ admitting a quadratic
extension $K = k(\sqrt{d})$ ($d \in k$ non-square), and in particular over $\mathbb{F}_p$ for
every odd prime $p$. Taking $H = N_{\mathrm{GL}(2,k)}(T(K/k)) = T(K/k) \rtimes \langle\sigma\rangle$
where $\sigma = \operatorname{diag}(1, -1)$ is the Galois reflection (which has
$\dim_k \operatorname{im}(\sigma - I) = 1$), $H$ contains $T(K/k)$ and the one-dimensional
transformation $\sigma$, yet contains NO nontrivial transvections whatsoever (neither elementary
nor non-elementary).

Literature status (`MATH-INV-01` transparency):
- Resolved negatively in degree $n = 2$ by N. A. Dzhusoeva, S. S. Ikaev, and V. A. Koibaev (2021)
  and independently flagged `\ai` in Kourovka 21st Edition (B. G. Di Siena, 2026, ProofForum
  `PF:2026.000035`).
- This module provides a standalone zero-`native_decide`, zero-`sorry` Lean 4.33.1
  kernel-verified formalization of the verbatim negative resolution across all fields of
  characteristic $\ne 2$ with a non-square and all odd prime fields $\mathbb{F}_p$.
-/

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.longLine false

namespace Kourovka19_47NonsplitTorusDisproof

open Matrix Polynomial

/-! ### 1. Matrix Primitives: One-Dimensional Transformations and Transvections -/

/-- A linear automorphism `g : GL (Fin n) k` is a *one-dimensional transformation*
(pseudoreflection / element of residue rank 1) if $\dim_k \operatorname{im}(g - I) = 1$. -/
def IsOneDimensionalTransformation {k : Type*} [Field k] {n : ℕ} (g : GL (Fin n) k) : Prop :=
  Module.finrank k (LinearMap.range (((g : Matrix (Fin n) (Fin n) k) - 1).mulVecLin)) = 1

/-- The elementary transvection $t_{ij}(c) = I + c E_{ij}$ for $i \ne j$. -/
def elemTransvectionMatrix {k : Type*} [CommRing k] {n : ℕ}
    (i j : Fin n) (c : k) : Matrix (Fin n) (Fin n) k :=
  1 + Matrix.single i j c

lemma elemTransvectionMatrix_mul_neg {k : Type*} [CommRing k] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (c : k) :
    elemTransvectionMatrix i j c * elemTransvectionMatrix i j (-c) = 1 := by
  unfold elemTransvectionMatrix
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_assoc,
      ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]

/-- The elementary transvection $t_{ij}(c) \in \mathrm{GL}(n, k)$ for $i \ne j$. -/
def elemTransvection {k : Type*} [CommRing k] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : k) : GL (Fin n) k where
  val := elemTransvectionMatrix i j c
  inv := elemTransvectionMatrix i j (-c)
  val_inv := elemTransvectionMatrix_mul_neg hij c
  inv_val := by
    have h := elemTransvectionMatrix_mul_neg (k := k) hij (-c)
    simpa using h

/-- A subgroup $H \le \mathrm{GL}(n, k)$ is *rich in transvections* if it contains every
elementary transvection $t_{ij}(c)$ ($i \ne j$, $c \in k$). -/
def IsRichInTransvections {k : Type*} [Field k] {n : ℕ} (H : Subgroup (GL (Fin n) k)) : Prop :=
  ∀ (i j : Fin n) (hij : i ≠ j) (c : k), elemTransvection i j hij c ∈ H

/-- A general nontrivial *transvection* in $\mathrm{GL}(n, k)$: a non-identity element $g$
with $(g - I)^2 = 0$ and $\dim_k \operatorname{im}(g - I) = 1$. -/
def IsTransvection {k : Type*} [Field k] {n : ℕ} (g : GL (Fin n) k) : Prop :=
  g ≠ 1 ∧ IsOneDimensionalTransformation g ∧
    (((g : Matrix (Fin n) (Fin n) k) - 1) ^ 2 = 0)

/-! ### 2. Quadratic Field Extension $K = k(\sqrt{d})$ and Nonsplit Maximal Torus $T(K/k)$ -/

section QuadraticExtension

variable {k : Type*} [Field k]

/-- The quadratic polynomial $X^2 - d \in k[X]$. -/
noncomputable def quadPoly (d : k) : k[X] := X ^ 2 - C d

lemma quadPoly_natDegree (d : k) : (quadPoly d).natDegree = 2 := by
  unfold quadPoly
  compute_degree!

lemma quadPoly_ne_zero (d : k) : quadPoly d ≠ 0 := by
  intro h0
  have hdeg := quadPoly_natDegree d
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

lemma quadPoly_irreducible_of_not_isSquare {d : k} (hd : ¬ IsSquare d) :
    Irreducible (quadPoly d) := by
  have hdeg : (quadPoly d).natDegree = 2 := quadPoly_natDegree d
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : (quadPoly d).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro f g hfg
    have hfg_ne : f * g ≠ 0 := hfg ▸ quadPoly_ne_zero d
    have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg_ne
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg_ne
    have hsum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    by_cases hf : f.natDegree = 0
    · left
      have hfd : f.degree = 0 := by rw [Polynomial.degree_eq_natDegree hf0, hf]; rfl
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr hfd
    · by_cases hg : g.natDegree = 0
      · right
        have hgd : g.degree = 0 := by rw [Polynomial.degree_eq_natDegree hg0, hg]; rfl
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr hgd
      · have hf1 : f.natDegree = 1 := by omega
        have hfd1 : f.degree = 1 := by rw [Polynomial.degree_eq_natDegree hf0, hf1]; rfl
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hfd1
        have hroot : (quadPoly d).eval r = 0 := by
          rw [hfg, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
        have hsq : r * r = d := by
          simp only [quadPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hroot
          simpa [sq] using hroot
        exact False.elim (hd ⟨r, hsq.symm⟩)

/-- The regular representation matrix of $a + b\sqrt{d}$ in the basis $\{1, \sqrt{d}\}$ of
$K = k[X]/(X^2 - d)$: $\begin{pmatrix} a & db \\ b & a \end{pmatrix}$. -/
def torusMat (d a b : k) : Matrix (Fin 2) (Fin 2) k :=
  !![a, d * b; b, a]

lemma torusMat_mul (d a₁ b₁ a₂ b₂ : k) :
    torusMat d a₁ b₁ * torusMat d a₂ b₂ =
      torusMat d (a₁ * a₂ + d * b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma torusMat_det (d a b : k) : (torusMat d a b).det = a ^ 2 - d * b ^ 2 := by
  simp [torusMat, Matrix.det_fin_two]
  ring

lemma norm_ne_zero_of_not_isSquare {d : k} (hd : ¬ IsSquare d) {a b : k}
    (hab : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - d * b ^ 2 ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · subst hb
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, sq_eq_zero_iff] at h
    rcases hab with ha | hb'
    · exact ha h
    · exact hb' rfl
  · have hsq : (a / b) * (a / b) = d := by
      have h1 : a ^ 2 = d * b ^ 2 := sub_eq_zero.mp h
      field_simp [hb]
      linear_combination h1
    exact hd ⟨a / b, hsq.symm⟩

/-- The ring homomorphism $K = k[X]/(X^2 - d) \to M_2(k)$ representing left
multiplication in the $k$-basis $\{1, \sqrt{d}\}$. -/
noncomputable def quadRepRingHom (d : k) :
    AdjoinRoot (quadPoly d) →+* Matrix (Fin 2) (Fin 2) k :=
  Ideal.Quotient.lift (Ideal.span {quadPoly d})
    (Polynomial.aeval (R := k) (torusMat d 0 1)).toRingHom (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
      have h0 : Polynomial.aeval (R := k) (torusMat d 0 1) (quadPoly d) = 0 := by
        unfold quadPoly
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [torusMat, sq, Algebra.algebraMap_eq_smul_one]
      rw [h0, zero_mul])

lemma quadRepRingHom_apply_linear (d a b : k) :
    quadRepRingHom d (algebraMap k (AdjoinRoot (quadPoly d)) a +
        algebraMap k (AdjoinRoot (quadPoly d)) b * AdjoinRoot.root (quadPoly d)) =
      torusMat d a b := by
  have hof : ∀ c : k, quadRepRingHom d (algebraMap k (AdjoinRoot (quadPoly d)) c) =
      algebraMap k (Matrix (Fin 2) (Fin 2) k) c := fun c => by
    change Ideal.Quotient.lift (Ideal.span {quadPoly d})
        (Polynomial.aeval (R := k) (torusMat d 0 1)).toRingHom _
        (Ideal.Quotient.mk (Ideal.span {quadPoly d}) (C c)) = _
    rw [Ideal.Quotient.lift_mk]
    simp
  have hrt : quadRepRingHom d (AdjoinRoot.root (quadPoly d)) = torusMat d 0 1 := by
    change Ideal.Quotient.lift (Ideal.span {quadPoly d})
        (Polynomial.aeval (R := k) (torusMat d 0 1)).toRingHom _
        (Ideal.Quotient.mk (Ideal.span {quadPoly d}) X) = _
    rw [Ideal.Quotient.lift_mk]
    simp
  rw [map_add, map_mul, hof a, hof b, hrt]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusMat, Algebra.algebraMap_eq_smul_one]
  ring

/-- Every element of $K = k[X]/(X^2 - d)$ has the form $a + b\sqrt{d}$. -/
lemma adjoinRoot_quadPoly_eq_linear (d : k) (x : AdjoinRoot (quadPoly d)) :
    ∃ a b : k, x = algebraMap k (AdjoinRoot (quadPoly d)) a +
      algebraMap k (AdjoinRoot (quadPoly d)) b * AdjoinRoot.root (quadPoly d) := by
  let hpb := AdjoinRoot.powerBasis (quadPoly_ne_zero d)
  have hdim : hpb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, quadPoly_natDegree]
  have hrepr := hpb.basis.sum_repr x
  refine ⟨hpb.basis.repr x ⟨0, by omega⟩, hpb.basis.repr x ⟨1, by omega⟩, ?_⟩
  have hsum : ∑ i : Fin hpb.dim, (hpb.basis.repr x i) • hpb.basis i =
      (hpb.basis.repr x ⟨0, by omega⟩) • hpb.basis ⟨0, by omega⟩ +
      (hpb.basis.repr x ⟨1, by omega⟩) • hpb.basis ⟨1, by omega⟩ := by
    have hfin : (Finset.univ : Finset (Fin hpb.dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext ⟨m, hm⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
      omega
    rw [hfin, Finset.sum_pair]
    intro heq
    have := congrArg Fin.val heq
    norm_num at this
  calc x = ∑ i : Fin hpb.dim, (hpb.basis.repr x i) • hpb.basis i := hrepr.symm
    _ = (hpb.basis.repr x ⟨0, by omega⟩) • hpb.basis ⟨0, by omega⟩ +
          (hpb.basis.repr x ⟨1, by omega⟩) • hpb.basis ⟨1, by omega⟩ := hsum
    _ = algebraMap k (AdjoinRoot (quadPoly d)) (hpb.basis.repr x ⟨0, by omega⟩) +
          algebraMap k (AdjoinRoot (quadPoly d)) (hpb.basis.repr x ⟨1, by omega⟩) *
            AdjoinRoot.root (quadPoly d) := by
          simp only [PowerBasis.basis_eq_pow, Algebra.smul_def, pow_zero, pow_one, mul_one,
            hpb, AdjoinRoot.powerBasis_gen]

/-- The nonsplit maximal torus $T(K/k) \le \mathrm{GL}(2, k)$, defined as the image of $K^*$
under the regular representation `quadRepRingHom d`. -/
noncomputable def nonsplitTorus (d : k) : Subgroup (GL (Fin 2) k) :=
  (Units.map (quadRepRingHom d).toMonoidHom).range

/-- Exact matrix characterization of elements of $T(K/k)$ when $d$ is not a square in $k$. -/
lemma mem_nonsplitTorus_iff {d : k} (hd : ¬ IsSquare d) (g : GL (Fin 2) k) :
    g ∈ nonsplitTorus d ↔
      ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ (g : Matrix (Fin 2) (Fin 2) k) = torusMat d a b := by
  have : Fact (Irreducible (quadPoly d)) := ⟨quadPoly_irreducible_of_not_isSquare hd⟩
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨a, b, hab⟩ := adjoinRoot_quadPoly_eq_linear d u.val
    have hgmat : (g : Matrix (Fin 2) (Fin 2) k) = torusMat d a b := by
      have h1 := congrArg Units.val hu
      change quadRepRingHom d u.val = g.val at h1
      rw [← h1, hab, quadRepRingHom_apply_linear]
    refine ⟨a, b, ?_, hgmat⟩
    by_contra h0
    push Not at h0
    have hu0 : (u : AdjoinRoot (quadPoly d)) = 0 := by
      rw [hab, h0.1, h0.2]; simp
    exact u.ne_zero hu0
  · rintro ⟨a, b, hab, hg⟩
    let x : AdjoinRoot (quadPoly d) :=
      algebraMap k _ a + algebraMap k _ b * AdjoinRoot.root (quadPoly d)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hmat : quadRepRingHom d x = 0 := by rw [hx0, map_zero]
      rw [quadRepRingHom_apply_linear] at hmat
      have ha0 : a = 0 := by
        have := congrFun (congrFun hmat 0) 0
        simpa [torusMat] using this
      have hb0 : b = 0 := by
        have := congrFun (congrFun hmat 1) 0
        simpa [torusMat] using this
      rcases hab with h | h
      · exact h ha0
      · exact h hb0
    refine ⟨Units.mk0 x hx_ne, ?_⟩
    apply Units.ext
    change quadRepRingHom d x = (g : Matrix (Fin 2) (Fin 2) k)
    rw [quadRepRingHom_apply_linear, hg]

/-- The quadratic extension $K = k[X]/(X^2 - d)$ has degree $2$ over $k$. -/
theorem quadExtension_finrank (d : k) :
    Module.finrank k (AdjoinRoot (quadPoly d)) = 2 := by
  let hpb := AdjoinRoot.powerBasis (quadPoly_ne_zero d)
  rw [hpb.finrank, AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

/-! ### 3. The Reflection $\sigma = \operatorname{diag}(1, -1)$ and Overgroup $H = T(K/k) \rtimes \langle\sigma\rangle$ -/

/-- The Galois reflection $\sigma = \operatorname{diag}(1, -1) \in \mathrm{GL}(2, k)$,
representing field conjugation $a + b\sqrt{d} \mapsto a - b\sqrt{d}$. -/
def reflMat (k : Type*) [CommRing k] : Matrix (Fin 2) (Fin 2) k :=
  !![1, 0; 0, -1]

lemma reflMat_sq (k : Type*) [CommRing k] : reflMat k * reflMat k = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflMat, Matrix.mul_apply, Fin.sum_univ_two]

def reflGL (k : Type*) [CommRing k] : GL (Fin 2) k where
  val := reflMat k
  inv := reflMat k
  val_inv := reflMat_sq k
  inv_val := reflMat_sq k

lemma reflMat_conj_torusMat (d a b : k) :
    reflMat k * torusMat d a b * reflMat k = torusMat d a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflMat, torusMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma torusMat_mul_reflMat (d a b : k) :
    torusMat d a b * reflMat k = !![a, -(d * b); b, -a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflMat, torusMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- When $\operatorname{char}(k) \ne 2$, $\sigma = \operatorname{diag}(1, -1)$ is a
one-dimensional transformation: $\operatorname{im}(\sigma - I) = \operatorname{span}_k \{e_2\}$
has dimension $1$. -/
theorem reflGL_isOneDimensional (h2 : (2 : k) ≠ 0) :
    IsOneDimensionalTransformation (reflGL k) := by
  unfold IsOneDimensionalTransformation
  let e1 : Fin 2 → k := ![0, 1]
  have hrange : LinearMap.range (((reflGL k : Matrix (Fin 2) (Fin 2) k) - 1).mulVecLin) =
      Submodule.span k {e1} := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨-(2 : k) * v 1, ?_⟩
      ext i
      fin_cases i
      · simp [reflGL, reflMat, e1, dotProduct, Fin.sum_univ_two]
      · simp [reflGL, reflMat, e1, dotProduct, Fin.sum_univ_two]
        ring
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![0, -(2 : k)⁻¹], ?_⟩
      ext i
      fin_cases i
      · simp [reflGL, reflMat, e1]
      · simp [reflGL, reflMat, e1]
        field_simp [h2]
        ring
  rw [hrange]
  have he1_ne : e1 ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp [e1] at this
  exact finrank_span_singleton he1_ne

/-- The overgroup $H = T(K/k) \cup T(K/k)\sigma \le \mathrm{GL}(2, k)$ (the normalizer of the
nonsplit maximal torus $T(K/k)$). -/
def torusNormalizer (d : k) (hd : ¬ IsSquare d) : Subgroup (GL (Fin 2) k) where
  carrier := {g : GL (Fin 2) k |
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧
      ((g : Matrix (Fin 2) (Fin 2) k) = torusMat d a b ∨
       (g : Matrix (Fin 2) (Fin 2) k) = torusMat d a b * reflMat k)}
  one_mem' := by
    refine ⟨1, 0, Or.inl one_ne_zero, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusMat]
  mul_mem' := by
    rintro g₁ g₂ ⟨a₁, b₁, hab₁, h₁ | h₁⟩ ⟨a₂, b₂, hab₂, h₂ | h₂⟩
    · refine ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_, Or.inl ?_⟩
      · by_contra h0
        push Not at h0
        have hdet : (torusMat d a₁ b₁ * torusMat d a₂ b₂).det = 0 := by
          rw [torusMat_mul, h0.1, h0.2, torusMat_det]; ring
        rw [Matrix.det_mul, torusMat_det, torusMat_det] at hdet
        rcases mul_eq_zero.mp hdet with hd1 | hd2
        · exact norm_ne_zero_of_not_isSquare hd hab₁ hd1
        · exact norm_ne_zero_of_not_isSquare hd hab₂ hd2
      · change (g₁ : Matrix (Fin 2) (Fin 2) k) * (g₂ : Matrix (Fin 2) (Fin 2) k) = _
        rw [h₁, h₂, torusMat_mul]
    · refine ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_, Or.inr ?_⟩
      · by_contra h0
        push Not at h0
        have hdet : (torusMat d a₁ b₁ * torusMat d a₂ b₂).det = 0 := by
          rw [torusMat_mul, h0.1, h0.2, torusMat_det]; ring
        rw [Matrix.det_mul, torusMat_det, torusMat_det] at hdet
        rcases mul_eq_zero.mp hdet with hd1 | hd2
        · exact norm_ne_zero_of_not_isSquare hd hab₁ hd1
        · exact norm_ne_zero_of_not_isSquare hd hab₂ hd2
      · change (g₁ : Matrix (Fin 2) (Fin 2) k) * (g₂ : Matrix (Fin 2) (Fin 2) k) = _
        rw [h₁, h₂, ← Matrix.mul_assoc, torusMat_mul]
    · refine ⟨a₁ * a₂ - d * b₁ * b₂, -a₁ * b₂ + b₁ * a₂, ?_, Or.inr ?_⟩
      · by_contra h0
        push Not at h0
        have hdet : (torusMat d a₁ b₁ * torusMat d a₂ (-b₂)).det = 0 := by
          rw [torusMat_mul]
          have h1' : a₁ * a₂ + d * b₁ * -b₂ = 0 := by linear_combination h0.1
          have h2' : a₁ * -b₂ + b₁ * a₂ = 0 := by linear_combination h0.2
          rw [h1', h2', torusMat_det]; ring
        rw [Matrix.det_mul, torusMat_det, torusMat_det] at hdet
        rcases mul_eq_zero.mp hdet with hd1 | hd2
        · exact norm_ne_zero_of_not_isSquare hd hab₁ hd1
        · have hab₂' : a₂ ≠ 0 ∨ -b₂ ≠ 0 := hab₂.imp id neg_ne_zero.mpr
          exact norm_ne_zero_of_not_isSquare hd hab₂' hd2
      · change (g₁ : Matrix (Fin 2) (Fin 2) k) * (g₂ : Matrix (Fin 2) (Fin 2) k) = _
        rw [h₁, h₂]
        calc torusMat d a₁ b₁ * reflMat k * torusMat d a₂ b₂
            = torusMat d a₁ b₁ * (reflMat k * torusMat d a₂ b₂ * reflMat k) * reflMat k := by
                simp only [Matrix.mul_assoc, reflMat_sq, Matrix.mul_one]
          _ = torusMat d a₁ b₁ * torusMat d a₂ (-b₂) * reflMat k := by
                rw [reflMat_conj_torusMat]
          _ = torusMat d (a₁ * a₂ - d * b₁ * b₂) (-a₁ * b₂ + b₁ * a₂) * reflMat k := by
                rw [torusMat_mul]
                congr 2 <;> ring
    · refine ⟨a₁ * a₂ - d * b₁ * b₂, -a₁ * b₂ + b₁ * a₂, ?_, Or.inl ?_⟩
      · by_contra h0
        push Not at h0
        have hdet : (torusMat d a₁ b₁ * torusMat d a₂ (-b₂)).det = 0 := by
          rw [torusMat_mul]
          have h1' : a₁ * a₂ + d * b₁ * -b₂ = 0 := by linear_combination h0.1
          have h2' : a₁ * -b₂ + b₁ * a₂ = 0 := by linear_combination h0.2
          rw [h1', h2', torusMat_det]; ring
        rw [Matrix.det_mul, torusMat_det, torusMat_det] at hdet
        rcases mul_eq_zero.mp hdet with hd1 | hd2
        · exact norm_ne_zero_of_not_isSquare hd hab₁ hd1
        · have hab₂' : a₂ ≠ 0 ∨ -b₂ ≠ 0 := hab₂.imp id neg_ne_zero.mpr
          exact norm_ne_zero_of_not_isSquare hd hab₂' hd2
      · change (g₁ : Matrix (Fin 2) (Fin 2) k) * (g₂ : Matrix (Fin 2) (Fin 2) k) = _
        rw [h₁, h₂]
        calc torusMat d a₁ b₁ * reflMat k * (torusMat d a₂ b₂ * reflMat k)
            = torusMat d a₁ b₁ * (reflMat k * torusMat d a₂ b₂ * reflMat k) := by
                simp only [Matrix.mul_assoc]
          _ = torusMat d a₁ b₁ * torusMat d a₂ (-b₂) := by
                rw [reflMat_conj_torusMat]
          _ = torusMat d (a₁ * a₂ - d * b₁ * b₂) (-a₁ * b₂ + b₁ * a₂) := by
                rw [torusMat_mul]
                congr 1 <;> ring
  inv_mem' := by
    rintro g ⟨a, b, hab, hg | hg⟩
    · set Δ := a ^ 2 - d * b ^ 2
      have hΔ : Δ ≠ 0 := norm_ne_zero_of_not_isSquare hd hab
      refine ⟨a / Δ, -b / Δ, ?_, Or.inl ?_⟩
      · rcases hab with ha | hb
        · exact Or.inl (div_ne_zero ha hΔ)
        · exact Or.inr (div_ne_zero (neg_ne_zero.mpr hb) hΔ)
      · have hprod : (g : Matrix (Fin 2) (Fin 2) k) * torusMat d (a / Δ) (-b / Δ) = 1 := by
          rw [hg, torusMat_mul]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [torusMat]
          · field_simp [hΔ]; unfold Δ; ring
          · right; field_simp [hΔ]; ring
          · field_simp [hΔ]; ring
          · field_simp [hΔ]; unfold Δ; ring
        calc (g⁻¹ : GL (Fin 2) k).val
            = (g⁻¹ : GL (Fin 2) k).val * 1 := (Matrix.mul_one _).symm
          _ = (g⁻¹ : GL (Fin 2) k).val * ((g : Matrix (Fin 2) (Fin 2) k) *
                torusMat d (a / Δ) (-b / Δ)) := by rw [hprod]
          _ = ((g⁻¹ : GL (Fin 2) k).val * (g : Matrix (Fin 2) (Fin 2) k)) *
                torusMat d (a / Δ) (-b / Δ) := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * torusMat d (a / Δ) (-b / Δ) := by
                have hgi : (g⁻¹ : GL (Fin 2) k).val * g.val = 1 := g.inv_val
                rw [hgi]
          _ = torusMat d (a / Δ) (-b / Δ) := Matrix.one_mul _
    · set Δ := a ^ 2 - d * b ^ 2
      have hΔ : Δ ≠ 0 := norm_ne_zero_of_not_isSquare hd hab
      refine ⟨a / Δ, b / Δ, ?_, Or.inr ?_⟩
      · rcases hab with ha | hb
        · exact Or.inl (div_ne_zero ha hΔ)
        · exact Or.inr (div_ne_zero hb hΔ)
      · have hprod : (g : Matrix (Fin 2) (Fin 2) k) *
            (torusMat d (a / Δ) (b / Δ) * reflMat k) = 1 := by
          rw [hg]
          calc torusMat d a b * reflMat k * (torusMat d (a / Δ) (b / Δ) * reflMat k)
              = torusMat d a b * (reflMat k * torusMat d (a / Δ) (b / Δ) * reflMat k) := by
                  simp only [Matrix.mul_assoc]
            _ = torusMat d a b * torusMat d (a / Δ) (-(b / Δ)) := by
                  rw [reflMat_conj_torusMat]
            _ = 1 := by
                  rw [torusMat_mul]
                  ext i j
                  fin_cases i <;> fin_cases j <;> simp [torusMat]
                  · field_simp [hΔ]; unfold Δ; ring
                  · right; field_simp [hΔ]; ring
                  · field_simp [hΔ]; ring
                  · field_simp [hΔ]; unfold Δ; ring
        calc (g⁻¹ : GL (Fin 2) k).val
            = (g⁻¹ : GL (Fin 2) k).val * 1 := (Matrix.mul_one _).symm
          _ = (g⁻¹ : GL (Fin 2) k).val * ((g : Matrix (Fin 2) (Fin 2) k) *
                (torusMat d (a / Δ) (b / Δ) * reflMat k)) := by rw [hprod]
          _ = ((g⁻¹ : GL (Fin 2) k).val * (g : Matrix (Fin 2) (Fin 2) k)) *
                (torusMat d (a / Δ) (b / Δ) * reflMat k) := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * (torusMat d (a / Δ) (b / Δ) * reflMat k) := by
                have hgi : (g⁻¹ : GL (Fin 2) k).val * g.val = 1 := g.inv_val
                rw [hgi]
          _ = torusMat d (a / Δ) (b / Δ) * reflMat k := Matrix.one_mul _

theorem nonsplitTorus_le_torusNormalizer {d : k} (hd : ¬ IsSquare d) :
    nonsplitTorus d ≤ torusNormalizer d hd := by
  intro g hg
  rw [mem_nonsplitTorus_iff hd] at hg
  rcases hg with ⟨a, b, hab, hmat⟩
  exact ⟨a, b, hab, Or.inl hmat⟩

theorem reflGL_mem_torusNormalizer {d : k} (hd : ¬ IsSquare d) :
    reflGL k ∈ torusNormalizer d hd := by
  refine ⟨1, 0, Or.inl one_ne_zero, Or.inr ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflGL, reflMat, torusMat, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 4. Complete Absence of Nontrivial Transvections in $H$ -/

/-- No element of $H = T(K/k) \rtimes \langle\sigma\rangle$ is a nontrivial transvection
(in fact, no non-identity element $g \in H$ satisfies $(g - I)^2 = 0$). -/
theorem no_unipotent_in_torusNormalizer {d : k} (hd : ¬ IsSquare d) (h2 : (2 : k) ≠ 0)
    {g : GL (Fin 2) k} (hg : g ∈ torusNormalizer d hd)
    (hunip : ((g : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0) :
    g = 1 := by
  rcases hg with ⟨a, b, _, hmat | hmat⟩
  · -- Branch 1: g ∈ T(K/k), so g - 1 = torusMat d (a - 1) b.
    have hsq : ((torusMat d a b - 1) ^ 2) = 0 := by rwa [← hmat]
    have h00 : (a - 1) ^ 2 + d * b ^ 2 = 0 := by
      have h := congrFun (congrFun hsq 0) 0
      simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, torusMat,
        Fin.sum_univ_two, Matrix.zero_apply, ↓reduceIte, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne01, hne10, ↓reduceIte, sub_zero] at h
      linear_combination h
    have h10 : 2 * (a - 1) * b = 0 := by
      have h := congrFun (congrFun hsq 1) 0
      simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, torusMat,
        Fin.sum_univ_two, Matrix.zero_apply, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne10, ↓reduceIte, sub_zero] at h
      linear_combination h
    have hb0 : b = 0 := by
      rcases mul_eq_zero.mp h10 with h2a | hb
      · rcases mul_eq_zero.mp h2a with h2' | ha1
        · exact False.elim (h2 h2')
        · rw [ha1, zero_pow two_ne_zero, zero_add] at h00
          rcases mul_eq_zero.mp h00 with hd0 | hb2
          · exact False.elim (hd ⟨0, by simp [hd0]⟩)
          · exact sq_eq_zero_iff.mp hb2
      · exact hb
    have ha1 : a = 1 := by
      rw [hb0, zero_pow two_ne_zero, mul_zero, add_zero] at h00
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h00)
    apply Units.ext
    rw [hmat, ha1, hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusMat]
  · -- Branch 2: g ∈ T(K/k) σ has trace 0, whereas (g - 1)^2 = 0 forces trace = 2 ≠ 0!
    have hsq : ((torusMat d a b * reflMat k - 1) ^ 2) = 0 := by rwa [← hmat]
    have h00 : (a - 1) ^ 2 - d * b ^ 2 = 0 := by
      have h := congrFun (congrFun hsq 0) 0
      rw [torusMat_mul_reflMat] at h
      simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Fin.sum_univ_two, Matrix.zero_apply, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne01, hne10, ↓reduceIte, sub_zero] at h
      linear_combination h
    have h11 : (-a - 1) ^ 2 - d * b ^ 2 = 0 := by
      have h := congrFun (congrFun hsq 1) 1
      rw [torusMat_mul_reflMat] at h
      simp only [sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Fin.sum_univ_two, Matrix.zero_apply, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne01, hne10, ↓reduceIte, sub_zero] at h
      linear_combination h
    have ha0 : a = 0 := by
      have h4a : 4 * a = 0 := by linear_combination h11 - h00
      have h4 : (4 : k) ≠ 0 := by
        have : (4 : k) = 2 * 2 := by norm_num
        rw [this]
        exact mul_ne_zero h2 h2
      exact (mul_eq_zero.mp h4a).resolve_left h4
    rw [ha0] at h00
    have hdb : d * b ^ 2 = 1 := by linear_combination -h00
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, zero_pow two_ne_zero, mul_zero] at hdb
      exact zero_ne_one hdb
    exact False.elim (hd ⟨b⁻¹, by field_simp [hb0]; linear_combination hdb⟩)

theorem no_transvection_in_torusNormalizer {d : k} (hd : ¬ IsSquare d) (h2 : (2 : k) ≠ 0)
    {g : GL (Fin 2) k} (hg : g ∈ torusNormalizer d hd) :
    ¬ IsTransvection g := by
  rintro ⟨hne, _, hunip⟩
  exact hne (no_unipotent_in_torusNormalizer hd h2 hg hunip)

theorem elemTransvection_not_mem_torusNormalizer {d : k} (hd : ¬ IsSquare d) (h2 : (2 : k) ≠ 0)
    {i j : Fin 2} (hij : i ≠ j) {c : k} (hc : c ≠ 0) :
    elemTransvection i j hij c ∉ torusNormalizer d hd := by
  intro hmem
  have hunip : ((elemTransvection i j hij c : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0 := by
    have hsub : (elemTransvection i j hij c : Matrix (Fin 2) (Fin 2) k) - 1 =
        Matrix.single i j c := by
      simp [elemTransvection, elemTransvectionMatrix]
    rw [hsub, sq, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  have h1 := no_unipotent_in_torusNormalizer hd h2 hmem hunip
  have hval := congrArg (fun u : GL (Fin 2) k => (u : Matrix (Fin 2) (Fin 2) k) i j) h1
  simp [elemTransvection, elemTransvectionMatrix, Matrix.single, hij] at hval
  exact hc hval

theorem not_isRichInTransvections_torusNormalizer {d : k} (hd : ¬ IsSquare d) (h2 : (2 : k) ≠ 0) :
    ¬ IsRichInTransvections (torusNormalizer d hd) := by
  intro hrich
  have hmem := hrich 0 1 (by decide) 1
  exact elemTransvection_not_mem_torusNormalizer hd h2 (by decide) one_ne_zero hmem

end QuadraticExtension

/-! ### 5. Infinite Family Over Every Odd Prime Field $\mathbb{F}_p$ and Verbatim Disproof of Kourovka 19.47 -/

/-- Every finite field $\mathbb{F}_p$ of odd prime characteristic $p$ contains a non-square. -/
theorem exists_not_isSquare_zmod_odd_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ d : ZMod p, ¬ IsSquare d := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (le_antisymm hle hge)
  let f : (ZMod p)ˣ → (ZMod p)ˣ := fun u => u * u
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have heq : (1 : (ZMod p)ˣ) = -1 := hinj (by simp [f])
    have hval : (1 : ZMod p) = -1 := congrArg Units.val heq
    have : (2 : ZMod p) = 0 := by linear_combination hval
    exact h2 this
  have hnot_surj : ¬ Function.Surjective f := by
    intro hsurj
    exact hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  refine ⟨(u : ZMod p), ?_⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact u.ne_zero hr
  exact hu (Units.mk0 r hr0) (Units.ext (by simpa [f] using hr.symm))

/-- **Kourovka 19.47 Infinite Odd-Prime Counterexample Theorem:**
For EVERY odd prime $p$, there exists a degree-2 field extension $K / \mathbb{F}_p$ and an
overgroup $H \le \mathrm{GL}(2, \mathbb{F}_p)$ containing the nonsplit maximal torus
$T(K/\mathbb{F}_p)$ and a one-dimensional transformation, such that $H$ contains NO nontrivial
transvection and in particular is NOT rich in transvections. -/
theorem kourovka_19_47_disproof_every_odd_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (d : ZMod p) (_hd : ¬ IsSquare d) (H : Subgroup (GL (Fin 2) (ZMod p))),
      nonsplitTorus d ≤ H ∧
      (∃ g ∈ H, IsOneDimensionalTransformation g) ∧
      (∀ g ∈ H, ¬ IsTransvection g) ∧
      ¬ IsRichInTransvections H := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
  obtain ⟨d, hd⟩ := exists_not_isSquare_zmod_odd_prime p hp2
  exact ⟨d, hd, torusNormalizer d hd,
    nonsplitTorus_le_torusNormalizer hd,
    ⟨reflGL (ZMod p), reflGL_mem_torusNormalizer hd, reflGL_isOneDimensional h2⟩,
    fun _ hg => no_transvection_in_torusNormalizer hd h2 hg,
    not_isRichInTransvections_torusNormalizer hd h2⟩

/-- **Verbatim Negative Resolution of Kourovka Problem 19.47** (instantiated at $k = \mathbb{F}_3$,
$K = \mathbb{F}_9 = \mathbb{F}_3[X]/(X^2 - 2)$, $n = 2$):
It is FALSE that every subgroup $H \le \mathrm{GL}(n, k)$ over a field $k$ of odd characteristic
containing a nonsplit maximal torus $T(K/k)$ and a one-dimensional transformation is rich in
transvections. -/
theorem kourovka_19_47_disproof :
    ¬ ∀ (k : Type) [Field k], Odd (ringChar k) →
      ∀ (d : k) (_ : ¬ IsSquare d) (H : Subgroup (GL (Fin 2) k)),
        nonsplitTorus d ≤ H →
        (∃ g ∈ H, IsOneDimensionalTransformation g) →
        IsRichInTransvections H := by
  have hd : ¬ IsSquare (2 : ZMod 3) := by
    rintro ⟨r, hr⟩
    have h0 : (2 : ZMod 3) ≠ 0 * 0 := by decide
    have h1 : (2 : ZMod 3) ≠ 1 * 1 := by decide
    have h2' : (2 : ZMod 3) ≠ 2 * 2 := by decide
    fin_cases r
    · exact h0 hr
    · exact h1 hr
    · exact h2' hr
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  intro hall
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd (ringChar (ZMod 3)) := by
    rw [ZMod.ringChar_zmod_n]
    exact ⟨1, rfl⟩
  have hrich := hall (ZMod 3) hodd 2 hd (torusNormalizer 2 hd)
    (nonsplitTorus_le_torusNormalizer hd)
    ⟨reflGL (ZMod 3), reflGL_mem_torusNormalizer hd, reflGL_isOneDimensional h2⟩
  exact not_isRichInTransvections_torusNormalizer hd h2 hrich

#print axioms quadExtension_finrank
#print axioms reflGL_isOneDimensional
#print axioms no_unipotent_in_torusNormalizer
#print axioms no_transvection_in_torusNormalizer
#print axioms not_isRichInTransvections_torusNormalizer
#print axioms exists_not_isSquare_zmod_odd_prime
#print axioms kourovka_19_47_disproof_every_odd_prime
#print axioms kourovka_19_47_disproof

end Kourovka19_47NonsplitTorusDisproof
