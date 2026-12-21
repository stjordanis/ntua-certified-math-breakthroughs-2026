import Mathlib

/-!
# Tier-1 Proof of `mo-389948`: Generic Rank of Proper Pushforward of the Trivial Line Bundle

We construct an explicit 1-dimensional abelian variety over `K = AlgebraicClosure (ULift ℚ)`,
namely the smooth projective Fermat/Hesse cubic curve
`E = Proj (K[X, Y, Z] / (X^3 + Y^3 + Z^3))` with identity `O = [1 : -1 : 0]`, inverse
`[X : Y : Z] ↦ [Y : X : Z]`, and complete 2-formula bihomogeneous addition law, proving
`GrpObj`, `IsProper`, `Smooth`, `IsIntegral`, and `0 < topologicalKrullDim E`.
-/

namespace MathResearch.Wave18Tier1Closer.Mo389948

open CategoryTheory Limits AlgebraicGeometry MvPolynomial DirectSum

universe u

section Algebra

noncomputable local instance (R : Type*) [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  MvPolynomial.gradedAlgebra

/-- The base algebraically closed characteristic-zero field in universe `u`. -/
abbrev BaseField : Type u := AlgebraicClosure (ULift.{u} ℚ)

instance : CharZero (ULift.{u} ℚ) :=
  ⟨fun a b h ↦ Nat.cast_injective (R := ℚ) (by simpa [ULift.ext_iff] using congrArg ULift.down h)⟩

instance : CharZero BaseField.{u} :=
  ⟨fun a b h ↦ by
    have hinj := (algebraMap (ULift.{u} ℚ) BaseField.{u}).injective
    exact Nat.cast_injective (R := ULift.{u} ℚ) (hinj (by simpa [map_natCast] using h))⟩

/-! ### Fermat/Hesse cubic polynomial and graded coordinate ring -/

variable (L : Type u) [Field L]

/-- The homogeneous polynomial ring `L[X, Y, Z]`. -/
abbrev HessePoly : Type u := MvPolynomial (Fin 3) L

/-- The Fermat/Hesse cubic `X₀³ + X₁³ + X₂³`. -/
noncomputable def hesseCubic : HessePoly L :=
  X (0 : Fin 3) ^ 3 + X (1 : Fin 3) ^ 3 + X (2 : Fin 3) ^ 3

lemma hesseCubic_isHomogeneous : (hesseCubic L).IsHomogeneous 3 := by
  unfold hesseCubic
  have h0 : (X (0 : Fin 3) ^ 3 : HessePoly L).IsHomogeneous 3 := by
    simpa only [one_mul] using (isHomogeneous_X L (0 : Fin 3)).pow 3
  have h1 : (X (1 : Fin 3) ^ 3 : HessePoly L).IsHomogeneous 3 := by
    simpa only [one_mul] using (isHomogeneous_X L (1 : Fin 3)).pow 3
  have h2 : (X (2 : Fin 3) ^ 3 : HessePoly L).IsHomogeneous 3 := by
    simpa only [one_mul] using (isHomogeneous_X L (2 : Fin 3)).pow 3
  exact (h0.add h1).add h2

/-- The ideal `(X₀³ + X₁³ + X₂³)` in `L[X, Y, Z]`. -/
noncomputable def hesseIdeal : Ideal (HessePoly L) :=
  Ideal.span {hesseCubic L}

lemma hesseIdeal_isHomogeneous :
    (hesseIdeal L).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) L) := by
  rw [hesseIdeal]
  exact Ideal.homogeneous_span _ _ fun p hp ↦ by
    rw [Set.mem_singleton_iff] at hp
    exact ⟨3, hp ▸ hesseCubic_isHomogeneous L⟩

/-- The homogeneous coordinate ring `L[X, Y, Z] / (X₀³ + X₁³ + X₂³)`. -/
abbrev HesseRing : Type u := HessePoly L ⧸ hesseIdeal L

/-- Canonical quotient map `L[X, Y, Z] →+* HesseRing L`. -/
noncomputable abbrev hesseMk : HessePoly L →+* HesseRing L :=
  Ideal.Quotient.mk (hesseIdeal L)

/-- The `n`-th graded piece of `HesseRing L` as an `L`-submodule. -/
noncomputable def hesseGraded (n : ℕ) : Submodule L (HesseRing L) :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) L n).map
    (Ideal.Quotient.mkₐ L (hesseIdeal L)).toLinearMap

lemma mem_hesseGraded_iff (n : ℕ) (a : HesseRing L) :
    a ∈ hesseGraded L n ↔ ∃ p : HessePoly L, p.IsHomogeneous n ∧ hesseMk L p = a := by
  simp [hesseGraded, MvPolynomial.mem_homogeneousSubmodule]

noncomputable instance : SetLike.GradedMonoid (hesseGraded L) where
  one_mem := ⟨1, isHomogeneous_one (Fin 3) L, map_one (hesseMk L)⟩
  mul_mem i j a b ha hb := by
    rw [mem_hesseGraded_iff] at ha hb ⊢
    rcases ha with ⟨p, hp, rfl⟩
    rcases hb with ⟨q, hq, rfl⟩
    exact ⟨p * q, hp.mul hq, map_mul (hesseMk L) p q⟩

/-- Homogeneous component projection on `HesseRing L`, descending from `MvPolynomial`. -/
noncomputable def hesseDecomposeFun (a : HesseRing L) : ⨁ i : ℕ, hesseGraded L i :=
  Quotient.liftOn' a
    (fun p ↦ DirectSum.map
      (fun i ↦ LinearMap.restrict (Ideal.Quotient.mkₐ L (hesseIdeal L)).toLinearMap
        (p := MvPolynomial.homogeneousSubmodule (Fin 3) L i)
        (q := hesseGraded L i)
        (fun x hx ↦ Submodule.mem_map_of_mem hx))
      (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L) p))
    (fun p q hpq ↦ by
      have hsub : p - q ∈ hesseIdeal L := (Submodule.quotientRel_def _).mp hpq
      have hhom := hesseIdeal_isHomogeneous L
      ext i
      simp only [DirectSum.map_apply]
      change hesseMk L (DirectSum.decomposeAddEquiv
          (MvPolynomial.homogeneousSubmodule (Fin 3) L) p i : HessePoly L) =
        hesseMk L (DirectSum.decomposeAddEquiv
          (MvPolynomial.homogeneousSubmodule (Fin 3) L) q i : HessePoly L)
      have hi : ((DirectSum.decomposeAddEquiv
          (MvPolynomial.homogeneousSubmodule (Fin 3) L) (p - q) i) : HessePoly L) ∈
          hesseIdeal L := hhom i hsub
      rw [map_sub] at hi
      have hsub_val : ((DirectSum.decomposeAddEquiv
          (MvPolynomial.homogeneousSubmodule (Fin 3) L) p -
          DirectSum.decomposeAddEquiv
          (MvPolynomial.homogeneousSubmodule (Fin 3) L) q) i : HessePoly L) =
          (DirectSum.decomposeAddEquiv
            (MvPolynomial.homogeneousSubmodule (Fin 3) L) p i : HessePoly L) -
          (DirectSum.decomposeAddEquiv
            (MvPolynomial.homogeneousSubmodule (Fin 3) L) q i : HessePoly L) := rfl
      rw [hsub_val] at hi
      have hzero : hesseMk L ((DirectSum.decomposeAddEquiv
            (MvPolynomial.homogeneousSubmodule (Fin 3) L) p i : HessePoly L) -
          (DirectSum.decomposeAddEquiv
            (MvPolynomial.homogeneousSubmodule (Fin 3) L) q i : HessePoly L)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hi
      rw [map_sub, sub_eq_zero] at hzero
      exact hzero)

noncomputable instance : DirectSum.Decomposition (hesseGraded L) where
  decompose' := hesseDecomposeFun L
  left_inv a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change DirectSum.coeAddMonoidHom (hesseGraded L) (hesseDecomposeFun L (hesseMk L p)) =
      hesseMk L p
    have h1 : hesseDecomposeFun L (hesseMk L p) =
        DirectSum.map
          (fun i ↦ LinearMap.restrict (Ideal.Quotient.mkₐ L (hesseIdeal L)).toLinearMap
            (p := MvPolynomial.homogeneousSubmodule (Fin 3) L i)
            (q := hesseGraded L i)
            (fun x hx ↦ Submodule.mem_map_of_mem hx))
          (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L) p) := rfl
    rw [h1]
    have hcomm : ∀ x : ⨁ i : ℕ, MvPolynomial.homogeneousSubmodule (Fin 3) L i,
        DirectSum.coeAddMonoidHom (hesseGraded L)
          (DirectSum.map (fun i ↦ LinearMap.restrict
            (Ideal.Quotient.mkₐ L (hesseIdeal L)).toLinearMap
            (p := MvPolynomial.homogeneousSubmodule (Fin 3) L i)
            (q := hesseGraded L i)
            (fun y hy ↦ Submodule.mem_map_of_mem hy)) x) =
        hesseMk L (DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule (Fin 3) L) x) := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i m =>
        rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hcomm]
    congr 1
    exact DirectSum.Decomposition.left_inv p
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      change hesseDecomposeFun L (hesseMk L 0) = 0
      change DirectSum.map _
        (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L) 0) = 0
      simp
    | of i m =>
      rcases (mem_hesseGraded_iff L i m.1).mp m.2 with ⟨p, hp, hpeq⟩
      have hmk : DirectSum.coeAddMonoidHom (hesseGraded L)
          (DirectSum.of (fun j ↦ hesseGraded L j) i m) = hesseMk L p := by
        simp [hpeq]
      rw [hmk]
      change DirectSum.map _
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p) =
        DirectSum.of (fun j ↦ hesseGraded L j) i m
      rw [DirectSum.decompose_of_mem (MvPolynomial.homogeneousSubmodule (Fin 3) L) hp]
      rw [DirectSum.map_of]
      congr 1
      ext
      exact hpeq
    | add x y hx hy =>
      have hadd : ∀ a b : HesseRing L,
          hesseDecomposeFun L (a + b) = hesseDecomposeFun L a + hesseDecomposeFun L b := by
        intro a b
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
        change DirectSum.map _
          (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L) (p + q)) =
          DirectSum.map _
            (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L) p) +
          DirectSum.map _
            (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L) q)
        rw [map_add, map_add]
      rw [map_add, hadd, hx, hy]

noncomputable instance : GradedRing (hesseGraded L) where

/-! ### Irreducibility of `X₀³ + X₁³ + X₂³` and `IsDomain (HesseRing L)` -/

lemma hesseCubic_irreducible [CharZero L] : Irreducible (hesseCubic L) := by
  let e : MvPolynomial (Fin 3) L ≃ₐ[L] Polynomial (MvPolynomial (Fin 2) L) :=
    MvPolynomial.finSuccEquiv L 2
  rw [← MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv]
  have hmap : e (hesseCubic L) =
      Polynomial.X ^ 3 + Polynomial.C (X (0 : Fin 2) ^ 3 + X (1 : Fin 2) ^ 3) := by
    have hX0 : e (X (0 : Fin 3)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hX1 : e (X (1 : Fin 3)) = Polynomial.C (X (0 : Fin 2)) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 2))
    have hX2 : e (X (2 : Fin 3)) = Polynomial.C (X (1 : Fin 2)) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
    simp only [hesseCubic, map_add, map_pow, hX0, hX1, hX2, add_assoc]
  change Irreducible (e (hesseCubic L))
  rw [hmap]
  set q : MvPolynomial (Fin 2) L := X (0 : Fin 2) + X (1 : Fin 2)
  set P : Ideal (MvPolynomial (Fin 2) L) := Ideal.span {q}
  have hq_irred : Irreducible q := by
    let e2 : MvPolynomial (Fin 2) L ≃ₐ[L] Polynomial (MvPolynomial (Fin 1) L) :=
      MvPolynomial.finSuccEquiv L 1
    rw [← MulEquiv.irreducible_iff e2.toRingEquiv.toMulEquiv]
    change Irreducible (e2 q)
    have hX0 : e2 (X (0 : Fin 2)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hX1 : e2 (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
    have hq2 : e2 q = Polynomial.X - Polynomial.C (-X (0 : Fin 1)) := by
      simp only [q, map_add, map_neg, hX0, hX1, sub_neg_eq_add]
    rw [hq2]
    exact Polynomial.irreducible_X_sub_C (-X (0 : Fin 1))
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
  set f : Polynomial (MvPolynomial (Fin 2) L) :=
    Polynomial.X ^ 3 + Polynomial.C (X (0 : Fin 2) ^ 3 + X (1 : Fin 2) ^ 3)
  have hdeg : f.natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
      decide
  have hmonic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_C, OfNat.ofNat_ne_zero, add_zero]
  refine Polynomial.irreducible_of_eisenstein_criterion (P := P) hP_prime ?_ ?_ ?_ ?_ ?_
  · rw [hmonic.leadingCoeff]
    exact fun h ↦ hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  · intro n hn
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg] at hn
    have hn3 : n < 3 := WithBot.coe_lt_coe.mp hn
    have hcoeff : f.coeff n = if n = 0 then X (0 : Fin 2) ^ 3 + X (1 : Fin 2) ^ 3 else 0 := by
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hne3 : n ≠ 3 := Nat.ne_of_lt hn3
      simp [hne3]
    rw [hcoeff]
    split_ifs with h0
    · dsimp only [P]
      rw [Ideal.mem_span_singleton]
      refine ⟨X (0 : Fin 2) ^ 2 - X (0 : Fin 2) * X (1 : Fin 2) + X (1 : Fin 2) ^ 2, ?_⟩
      simp only [q]
      ring
    · exact P.zero_mem
  · rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
    decide
  · have hc0 : f.coeff 0 = X (0 : Fin 2) ^ 3 + X (1 : Fin 2) ^ 3 := by
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
        Polynomial.coeff_C_zero, zero_add]
    rw [hc0, pow_two]
    dsimp only [P]
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hfac : q * (X (0 : Fin 2) ^ 2 - X (0 : Fin 2) * X (1 : Fin 2) + X (1 : Fin 2) ^ 2) =
        q * (q * r) := by
      have h1 : X (0 : Fin 2) ^ 3 + X (1 : Fin 2) ^ 3 =
          q * (X (0 : Fin 2) ^ 2 - X (0 : Fin 2) * X (1 : Fin 2) + X (1 : Fin 2) ^ 2) := by
        simp only [q]; ring
      rw [← h1, hr, mul_assoc]
    have hcancel := mul_left_cancel₀ hq_prime.ne_zero hfac
    have heval := congr_arg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (-1 : L) else 1))
      hcancel
    simp only [q, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, Fin.isValue,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, neg_add_cancel, zero_mul] at heval
    have h3 : (3 : L) = 0 := by linear_combination heval
    exact (by norm_num : (3 : L) ≠ 0) h3
  · exact hmonic.isPrimitive

lemma hesseIdeal_isPrime [CharZero L] : (hesseIdeal L).IsPrime := by
  have hp : Prime (hesseCubic L) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hesseCubic_irreducible L)
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

instance hesseRing_isDomain [CharZero L] : IsDomain (HesseRing L) := by
  have := hesseIdeal_isPrime L
  exact Ideal.Quotient.isDomain (hesseIdeal L)

/-- The canonical generators `x, y, z` of `HesseRing L`. -/
noncomputable def hesseVar (i : Fin 3) : HesseRing L :=
  hesseMk L (X i)

lemma hesseVar_mem_one (i : Fin 3) : hesseVar L i ∈ hesseGraded L 1 :=
  ⟨X i, isHomogeneous_X L i, rfl⟩

lemma hesseVar_cubic : hesseVar L 0 ^ 3 + hesseVar L 1 ^ 3 + hesseVar L 2 ^ 3 = 0 := by
  have h : hesseMk L (hesseCubic L) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa [hesseVar, hesseCubic] using h

lemma hesseVar_ne_zero (i : Fin 3) : hesseVar L i ≠ 0 := by
  intro h0
  have hmem : X i ∈ hesseIdeal L := Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [hesseIdeal, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hev := congr_arg (MvPolynomial.aeval (fun j : Fin 3 ↦
    if j = i then (Polynomial.X : Polynomial L) else 0)) hq
  have hcub : MvPolynomial.aeval (fun j : Fin 3 ↦
      if j = i then (Polynomial.X : Polynomial L) else 0) (hesseCubic L) = Polynomial.X ^ 3 := by
    fin_cases i <;> simp [hesseCubic]
  rw [map_mul, MvPolynomial.aeval_X, if_pos rfl, hcub] at hev
  have hdvd : (Polynomial.X ^ 3 : Polynomial L) ∣ Polynomial.X := ⟨_, hev⟩
  have hle := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
  simp at hle

lemma hesseIdeal_inter_deg0 (a : L) (ha : C a ∈ hesseIdeal L) : a = 0 := by
  rw [hesseIdeal, Ideal.mem_span_singleton] at ha
  rcases ha with ⟨q, hq⟩
  have hv := congr_arg (MvPolynomial.eval (fun _ : Fin 3 ↦ (0 : L))) hq
  simpa [hesseCubic] using hv

lemma isHomogeneous_zero_eq_C (p : HessePoly L) (hp : p.IsHomogeneous 0) : p = C (p.coeff 0) := by
  ext d
  rw [coeff_C]
  split_ifs with hd
  · subst hd; rfl
  · by_contra hne
    have hdeg := hp hne
    have hzero : d = 0 := by
      ext i
      have hsum : ∑ j ∈ d.support, d j = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum] using hdeg
      have hmem := (Finset.sum_eq_zero_iff.mp hsum)
      by_cases hi : i ∈ d.support
      · exact hmem i hi
      · exact Finsupp.notMem_support_iff.mp hi
    exact hd hzero.symm

/-- The degree-0 subring of `HesseRing L` is isomorphic to `L`. -/
noncomputable def hesseDegZeroEquiv : hesseGraded L 0 ≃+* L :=
  RingEquiv.symm
    { toFun := fun a ↦ ⟨hesseMk L (C a), ⟨C a, isHomogeneous_C (Fin 3) a, rfl⟩⟩
      invFun := fun x ↦
        (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
          (Quotient.out x.1) 0 : HessePoly L).coeff 0
      left_inv := fun a ↦ by
        simp only
        have hmk : Quotient.out (hesseMk L (C a)) - C a ∈ hesseIdeal L := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          exact Ideal.Quotient.mk_out (hesseMk L (C a))
        have h0 : (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
            (Quotient.out (hesseMk L (C a)) - C a) 0 : HessePoly L) ∈ hesseIdeal L :=
          (hesseIdeal_isHomogeneous L) 0 hmk
        have hdec : (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
            (Quotient.out (hesseMk L (C a)) - C a) 0 : HessePoly L) =
            (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (Quotient.out (hesseMk L (C a))) 0 : HessePoly L) - C a := by
          rw [map_sub]
          change ((DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (Quotient.out (hesseMk L (C a))) 0 : HessePoly L) -
            (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (C a) 0 : HessePoly L)) = _
          congr 1
          exact DirectSum.decompose_of_mem_same _ (isHomogeneous_C (Fin 3) a)
        rw [hdec] at h0
        set c := ((DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
          (Quotient.out (hesseMk L (C a))) 0 : HessePoly L)).coeff 0
        have heqC : (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
            (Quotient.out (hesseMk L (C a))) 0 : HessePoly L) = C c :=
          isHomogeneous_zero_eq_C L _ (DirectSum.decomposeAddEquiv
            (MvPolynomial.homogeneousSubmodule (Fin 3) L) (Quotient.out (hesseMk L (C a))) 0).2
        rw [heqC, ← map_sub] at h0
        exact sub_eq_zero.mp (hesseIdeal_inter_deg0 L (c - a) h0)
      right_inv := fun x ↦ by
        rcases (mem_hesseGraded_iff L 0 x.1).mp x.2 with ⟨p, hp, hpeq⟩
        have hpC : p = C (p.coeff 0) := isHomogeneous_zero_eq_C L p hp
        ext
        dsimp only
        have hmk : Quotient.out x.1 - C (p.coeff 0) ∈ hesseIdeal L := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
            Ideal.Quotient.mk_out, ← hpC, hpeq]
        have h0 : (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
            (Quotient.out x.1 - C (p.coeff 0)) 0 : HessePoly L) ∈ hesseIdeal L :=
          (hesseIdeal_isHomogeneous L) 0 hmk
        have hdec : (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
            (Quotient.out x.1 - C (p.coeff 0)) 0 : HessePoly L) =
            (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (Quotient.out x.1) 0 : HessePoly L) - C (p.coeff 0) := by
          rw [map_sub]
          change ((DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (Quotient.out x.1) 0 : HessePoly L) -
            (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (C (p.coeff 0)) 0 : HessePoly L)) = _
          congr 1
          exact DirectSum.decompose_of_mem_same _ (isHomogeneous_C (Fin 3) _)
        rw [hdec] at h0
        have heqC : (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
            (Quotient.out x.1) 0 : HessePoly L) =
            C ((DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (Quotient.out x.1) 0 : HessePoly L).coeff 0) :=
          isHomogeneous_zero_eq_C L _
            (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)
              (Quotient.out x.1) 0).2
        rw [heqC, ← map_sub] at h0
        have heq := sub_eq_zero.mp (hesseIdeal_inter_deg0 L _ h0)
        rw [heq, ← hpC, hpeq]
      map_mul' := fun a b ↦ by ext; simp [map_mul]
      map_add' := fun a b ↦ by ext; simp [map_add] }

instance hesseRing_finiteType : Algebra.FiniteType (hesseGraded L 0) (HesseRing L) := by
  classical
  refine ⟨⟨{hesseVar L 0, hesseVar L 1, hesseVar L 2}, ?_⟩⟩
  rw [eq_top_iff]
  intro a ha
  clear ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : hesseMk L (C c) =
        algebraMap (hesseGraded L 0) (HesseRing L)
          ⟨hesseMk L (C c), ⟨C c, isHomogeneous_C (Fin 3) c, rfl⟩⟩ := rfl
    rw [hc]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
    fin_cases i <;> simp [hesseVar]

lemma hesse_irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (hesseGraded L)).toIdeal ≤
      Ideal.span (Set.range (hesseVar L)) := by
  classical
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp0 : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p 0 :
      HessePoly L).coeff 0) = 0 := by
    have h0 : (DirectSum.decompose (hesseGraded L) (hesseMk L p) 0 : HesseRing L) = 0 := by
      change hesseMk L p ∈ HomogeneousIdeal.irrelevant (hesseGraded L) at ha
      rw [HomogeneousIdeal.mem_irrelevant_iff] at ha
      exact ha
    have hmk : hesseMk L (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p 0) =
        0 := by
      have hEq : (DirectSum.decompose (hesseGraded L) (hesseMk L p) 0 : HesseRing L) =
          hesseMk L (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p 0) := rfl
      rw [← hEq]
      exact h0
    have hmem : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p 0 :
        HessePoly L) ∈ hesseIdeal L := Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have heqC := isHomogeneous_zero_eq_C L _
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p 0).2
    rw [heqC] at hmem
    exact hesseIdeal_inter_deg0 L _ hmem
  have hconst : p.coeff 0 = 0 := by
    have hdec := congr_arg (fun q : HessePoly L ↦ q.coeff 0)
      (DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p)
    rw [MvPolynomial.coeff_sum] at hdec
    have hsum : ∑ i ∈ (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p).support,
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p i : HessePoly L).coeff
          0 = (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p 0 :
            HessePoly L).coeff 0 := by
      by_cases h0 : (0 : ℕ) ∈
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p).support
      · rw [Finset.sum_eq_single 0]
        · intro b _ hb0
          by_contra hne
          have hdeg := (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p b).2 hne
          simp [Finsupp.weight_apply] at hdeg
          exact hb0 hdeg.symm
        · intro hnot; exact (hnot h0).elim
      · have hzero : DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p 0 = 0 :=
          DFinsupp.notMem_support_iff.mp h0
        rw [hzero, Submodule.coe_zero, coeff_zero]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ hb)
        by_contra hne
        have hdeg :=
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p b).2 hne
        simp [Finsupp.weight_apply] at hdeg
        exact hb0 hdeg.symm
    rw [← hdec, hsum, hp0]
  rw [MvPolynomial.as_sum p, map_sum]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by
    intro h; subst h
    exact (MvPolynomial.mem_support_iff.mp hd) hconst
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd0 (Finsupp.ext h)
  have hexp : (d - Finsupp.single i 1) + Finsupp.single i 1 = d := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]
      omega
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d) * X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hexp]
  rw [hmon, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-! ### Complete 2-formula Hesse addition law identities -/

section HesseFormulas

variable {R : Type*} [CommRing R]

/-- Formula `A₁` for Hesse cubic addition `P + Q`. -/
def hesseA1 (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R × R × R :=
  (y₁ ^ 2 * x₂ * z₂ - x₁ * z₁ * y₂ ^ 2,
   x₁ ^ 2 * y₂ * z₂ - y₁ * z₁ * x₂ ^ 2,
   z₁ ^ 2 * x₂ * y₂ - x₁ * y₁ * z₂ ^ 2)

/-- Formula `A₂(P, Q) = τ⁻¹(A₁(τ(P), Q))` for Hesse cubic addition `P + Q`. -/
def hesseA2 (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R × R × R :=
  let t := hesseA1 y₁ z₁ x₁ x₂ y₂ z₂
  (t.2.2, t.1, t.2.1)

lemma hesseA1_on_curve {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    let t := hesseA1 x₁ y₁ z₁ x₂ y₂ z₂
    t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = 0 := by
  dsimp only [hesseA1]
  linear_combination
    (x₁ ^ 3 * y₂ ^ 3 * z₂ ^ 3 - 3 * x₁ * x₂ ^ 2 * y₁ * y₂ ^ 2 * z₁ * z₂ ^ 2 -
      y₁ ^ 3 * y₂ ^ 3 * z₂ ^ 3 - y₁ ^ 3 * z₂ ^ 6 - y₂ ^ 6 * z₁ ^ 3 -
      y₂ ^ 3 * z₁ ^ 3 * z₂ ^ 3) * h₁ +
    (3 * x₁ ^ 2 * x₂ * y₁ ^ 2 * y₂ * z₁ ^ 2 * z₂ - x₂ ^ 3 * y₁ ^ 3 * z₁ ^ 3 +
      y₁ ^ 6 * z₂ ^ 3 + y₁ ^ 3 * y₂ ^ 3 * z₁ ^ 3 + y₁ ^ 3 * z₁ ^ 3 * z₂ ^ 3 +
      y₂ ^ 3 * z₁ ^ 6) * h₂

lemma hesseA2_on_curve {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    let t := hesseA2 x₁ y₁ z₁ x₂ y₂ z₂
    t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = 0 := by
  dsimp only [hesseA2]
  have h₁' : y₁ ^ 3 + z₁ ^ 3 + x₁ ^ 3 = 0 := by linear_combination h₁
  have h := hesseA1_on_curve h₁' h₂
  linear_combination h

lemma hesseA1_A2_prop_01 {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.1 =
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).1 := by
  dsimp only [hesseA1, hesseA2]
  linear_combination
    (-x₁ * x₂ * y₂ ^ 2 * z₂) * h₁ + (x₁ ^ 2 * y₁ * y₂ * z₁) * h₂

lemma hesseA1_A2_prop_02 {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.2 =
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.2 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).1 := by
  dsimp only [hesseA1, hesseA2]
  linear_combination
    (x₂ * y₁ * y₂ * z₂ ^ 2) * h₁ + (-x₁ * y₁ ^ 2 * z₁ * z₂) * h₂

lemma hesseA1_A2_prop_12 {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0) :
    (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.1 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.2 =
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.2 * (hesseA2 x₁ y₁ z₁ x₂ y₂ z₂).2.1 := by
  dsimp only [hesseA1, hesseA2]
  linear_combination
    (-x₂ ^ 2 * y₂ * z₁ * z₂) * h₁ + (x₁ * x₂ * y₁ * z₁ ^ 2) * h₂

/-- Over any field of characteristic 0, `A₁` and `A₂` never simultaneously vanish on `E × E`. -/
lemma hesseA1_A2_not_both_zero {F : Type*} [Field F] [CharZero F]
    {x₁ y₁ z₁ x₂ y₂ z₂ : F}
    (hn₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 ∨ z₁ ≠ 0) (hn₂ : x₂ ≠ 0 ∨ y₂ ≠ 0 ∨ z₂ ≠ 0)
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0)
    (ha₁ : hesseA1 x₁ y₁ z₁ x₂ y₂ z₂ = (0, 0, 0))
    (ha₂ : hesseA2 x₁ y₁ z₁ x₂ y₂ z₂ = (0, 0, 0)) : False := by
  simp only [hesseA1, hesseA2, Prod.mk.injEq] at ha₁ ha₂
  obtain ⟨e1, e2, e3⟩ := ha₁
  obtain ⟨e6, e4, e5⟩ := ha₂
  have eq1 : y₁ ^ 2 * x₂ * z₂ = x₁ * z₁ * y₂ ^ 2 := sub_eq_zero.mp e1
  have eq2 : x₁ ^ 2 * y₂ * z₂ = y₁ * z₁ * x₂ ^ 2 := sub_eq_zero.mp e2
  have eq3 : z₁ ^ 2 * x₂ * y₂ = x₁ * y₁ * z₂ ^ 2 := sub_eq_zero.mp e3
  have eq4 : z₁ ^ 2 * x₂ * z₂ = y₁ * x₁ * y₂ ^ 2 := sub_eq_zero.mp e4
  have eq5 : y₁ ^ 2 * y₂ * z₂ = z₁ * x₁ * x₂ ^ 2 := sub_eq_zero.mp e5
  have eq6 : x₁ ^ 2 * x₂ * y₂ = y₁ * z₁ * z₂ ^ 2 := sub_eq_zero.mp e6
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    have hy₁ : y₁ ≠ 0 := by
      intro hy; subst hy; simp only [zero_pow (by decide : 3 ≠ 0), zero_add] at h₁
      have hz := eq_zero_of_pow_eq_zero h₁; subst hz
      rcases hn₁ with h | h | h <;> exact h rfl
    have hz₁ : z₁ ≠ 0 := by
      intro hz; subst hz; simp only [zero_pow (by decide : 3 ≠ 0), zero_add, add_zero] at h₁
      exact hy₁ (eq_zero_of_pow_eq_zero h₁)
    have hz₂ : z₂ = 0 := by
      have : y₁ * z₁ * z₂ ^ 2 = 0 := by linear_combination -eq6
      rcases mul_eq_zero.mp this with h | h
      · exact False.elim ((mul_ne_zero hy₁ hz₁) h)
      · exact eq_zero_of_pow_eq_zero h
    subst hz₂
    have hx₂ : x₂ ≠ 0 := by
      intro hx; subst hx; simp only [zero_pow (by decide : 3 ≠ 0), zero_add, add_zero] at h₂
      have hy := eq_zero_of_pow_eq_zero h₂; subst hy
      rcases hn₂ with h | h | h <;> exact h rfl
    have hy₂ : y₂ ≠ 0 := by
      intro hy; subst hy; simp only [zero_pow (by decide : 3 ≠ 0), add_zero] at h₂
      exact hx₂ (eq_zero_of_pow_eq_zero h₂)
    have h0 : z₁ ^ 2 * x₂ * y₂ = 0 := by linear_combination eq3
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz₁) hx₂) hy₂ h0
  · by_cases hy₁ : y₁ = 0
    · subst hy₁
      have hz₁ : z₁ ≠ 0 := by
        intro hz; subst hz; simp only [zero_pow (by decide : 3 ≠ 0), add_zero] at h₁
        exact hx₁ (eq_zero_of_pow_eq_zero h₁)
      have hx₂ : x₂ = 0 := by
        have : z₁ * x₁ * x₂ ^ 2 = 0 := by linear_combination -eq5
        rcases mul_eq_zero.mp this with h | h
        · exact False.elim ((mul_ne_zero hz₁ hx₁) h)
        · exact eq_zero_of_pow_eq_zero h
      subst hx₂
      have hy₂ : y₂ ≠ 0 := by
        intro hy; subst hy; simp only [zero_pow (by decide : 3 ≠ 0), zero_add] at h₂
        have hz := eq_zero_of_pow_eq_zero h₂; subst hz
        rcases hn₂ with h | h | h <;> exact h rfl
      have hz₂ : z₂ ≠ 0 := by
        intro hz; subst hz; simp only [zero_pow (by decide : 3 ≠ 0), zero_add, add_zero] at h₂
        exact hy₂ (eq_zero_of_pow_eq_zero h₂)
      have h0 : x₁ ^ 2 * y₂ * z₂ = 0 := by linear_combination eq2
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx₁) hy₂) hz₂ h0
    · by_cases hz₁ : z₁ = 0
      · subst hz₁
        have hy₂ : y₂ = 0 := by
          have : y₁ * x₁ * y₂ ^ 2 = 0 := by linear_combination -eq4
          rcases mul_eq_zero.mp this with h | h
          · exact False.elim ((mul_ne_zero hy₁ hx₁) h)
          · exact eq_zero_of_pow_eq_zero h
        subst hy₂
        have hx₂ : x₂ ≠ 0 := by
          intro hx; subst hx; simp only [zero_pow (by decide : 3 ≠ 0), zero_add] at h₂
          have hz := eq_zero_of_pow_eq_zero h₂; subst hz
          rcases hn₂ with h | h | h <;> exact h rfl
        have hz₂ : z₂ ≠ 0 := by
          intro hz; subst hz; simp only [zero_pow (by decide : 3 ≠ 0), add_zero] at h₂
          exact hx₂ (eq_zero_of_pow_eq_zero h₂)
        have h0 : y₁ ^ 2 * x₂ * z₂ = 0 := by linear_combination eq1
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy₁) hx₂) hz₂ h0
      · have hx₂ : x₂ ≠ 0 := by
          intro hx; subst hx
          have hy₂ : y₂ = 0 := by
            have : x₁ * z₁ * y₂ ^ 2 = 0 := by linear_combination -eq1
            rcases mul_eq_zero.mp this with h | h
            · exact False.elim ((mul_ne_zero hx₁ hz₁) h)
            · exact eq_zero_of_pow_eq_zero h
          subst hy₂
          have hz₂ : z₂ = 0 := by
            have : x₁ * y₁ * z₂ ^ 2 = 0 := by linear_combination -eq3
            rcases mul_eq_zero.mp this with h | h
            · exact False.elim ((mul_ne_zero hx₁ hy₁) h)
            · exact eq_zero_of_pow_eq_zero h
          subst hz₂
          rcases hn₂ with h | h | h <;> exact h rfl
        have hy₂ : y₂ ≠ 0 := by
          intro hy; subst hy
          have : y₁ * z₁ * x₂ ^ 2 = 0 := by linear_combination -eq2
          exact mul_ne_zero (mul_ne_zero hy₁ hz₁) (pow_ne_zero 2 hx₂) this
        have hzy : z₁ ^ 3 = y₁ ^ 3 := by
          have h0 : x₁ * y₂ ^ 2 * (z₁ ^ 3 - y₁ ^ 3) = 0 := by
            linear_combination -z₁ ^ 2 * eq1 + y₁ ^ 2 * eq4
          rcases mul_eq_zero.mp h0 with h | h
          · exact False.elim ((mul_ne_zero hx₁ (pow_ne_zero 2 hy₂)) h)
          · exact sub_eq_zero.mp h
        have hyx : y₁ ^ 3 = x₁ ^ 3 := by
          have h0 : z₁ * x₂ ^ 2 * (y₁ ^ 3 - x₁ ^ 3) = 0 := by
            linear_combination -y₁ ^ 2 * eq2 + x₁ ^ 2 * eq5
          rcases mul_eq_zero.mp h0 with h | h
          · exact False.elim ((mul_ne_zero hz₁ (pow_ne_zero 2 hx₂)) h)
          · exact sub_eq_zero.mp h
        have h3 : (3 : F) * x₁ ^ 3 = 0 := by linear_combination h₁ - hyx - (hzy.trans hyx)
        exact mul_ne_zero (by norm_num : (3 : F) ≠ 0) (pow_ne_zero 3 hx₁) h3

lemma hesseA1_assoc_02 {x₁ y₁ x₂ y₂ x₃ y₃ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + 1 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + 1 = 0)
    (h₃ : x₃ ^ 3 + y₃ ^ 3 + 1 = 0) :
    let p₁₂ := hesseA1 x₁ y₁ 1 x₂ y₂ 1
    let lhs := hesseA1 p₁₂.1 p₁₂.2.1 p₁₂.2.2 x₃ y₃ 1
    let p₂₃ := hesseA1 x₂ y₂ 1 x₃ y₃ 1
    let rhs := hesseA1 x₁ y₁ 1 p₂₃.1 p₂₃.2.1 p₂₃.2.2
    lhs.1 * rhs.2.2 = lhs.2.2 * rhs.1 := by
  dsimp only [hesseA1]
  linear_combination
    (-(x₂ * y₂ - x₃ * y₃) * (x₁ ^ 2 * x₂ * x₃ * y₁ * y₂ ^ 3 - x₁ ^ 2 * x₃ ^ 2 * y₁ * y₂ ^ 2 * y₃ -
      x₁ * x₂ ^ 3 * y₂ ^ 2 * y₃ ^ 2 + x₁ * x₂ * x₃ ^ 2 * y₂ ^ 3 * y₃ +
      x₂ ^ 4 * y₁ ^ 2 * y₃ ^ 2 - 2 * x₂ ^ 3 * x₃ * y₁ ^ 2 * y₂ ^ 2 +
      x₃ ^ 4 * y₁ ^ 2 * y₂ ^ 2 - x₃ * y₁ ^ 2 * y₂ ^ 5 + x₃ * y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 3)) * h₁ +
    (-x₁ ^ 2 * x₂ ^ 3 * y₁ * y₂ ^ 2 * y₃ ^ 2 + 2 * x₁ ^ 2 * x₃ ^ 3 * y₁ * y₂ ^ 2 * y₃ ^ 2 +
      x₁ ^ 2 * y₁ * y₂ ^ 2 * y₃ ^ 5 + x₁ ^ 2 * y₁ * y₂ ^ 2 * y₃ ^ 2 +
      x₁ * x₂ ^ 4 * y₁ ^ 3 * y₃ ^ 2 - x₁ * x₂ ^ 3 * x₃ * y₁ ^ 3 * y₂ ^ 2 +
      x₁ * x₂ ^ 3 * x₃ * y₂ ^ 2 * y₃ ^ 3 - x₁ * x₂ * x₃ ^ 3 * y₁ ^ 3 * y₃ ^ 2 -
      2 * x₁ * x₂ * x₃ ^ 3 * y₂ ^ 3 * y₃ ^ 2 - x₁ * x₂ * y₁ ^ 3 * y₃ ^ 5 -
      x₁ * x₂ * y₁ ^ 3 * y₃ ^ 2 - x₁ * x₂ * y₂ ^ 3 * y₃ ^ 5 - x₁ * x₂ * y₂ ^ 3 * y₃ ^ 2 +
      x₁ * x₃ ^ 4 * y₁ ^ 3 * y₂ ^ 2 + x₁ * x₃ * y₁ ^ 3 * y₂ ^ 2 * y₃ ^ 3 +
      x₁ * x₃ * y₁ ^ 3 * y₂ ^ 2 - x₂ ^ 4 * x₃ * y₁ ^ 2 * y₃ ^ 3 +
      x₂ ^ 3 * x₃ ^ 2 * y₁ ^ 2 * y₂ ^ 2 * y₃ + x₂ ^ 2 * x₃ ^ 3 * y₁ ^ 2 * y₂ * y₃ ^ 2 +
      x₂ ^ 2 * y₁ ^ 2 * y₂ * y₃ ^ 5 + x₂ ^ 2 * y₁ ^ 2 * y₂ * y₃ ^ 2 -
      x₂ * x₃ ^ 4 * y₁ ^ 2 * y₂ ^ 3 - x₂ * x₃ * y₁ ^ 5 * y₂ ^ 3 -
      x₂ * x₃ * y₁ ^ 2 * y₂ ^ 3 * y₃ ^ 3 - 2 * x₂ * x₃ * y₁ ^ 2 * y₂ ^ 3 +
      x₃ ^ 2 * y₁ ^ 5 * y₂ ^ 2 * y₃ + x₃ ^ 2 * y₁ ^ 2 * y₂ ^ 2 * y₃) * h₂ +
    (x₁ ^ 2 * x₂ ^ 2 * x₃ * y₁ * y₂ ^ 4 - 2 * x₁ ^ 2 * x₂ * x₃ ^ 2 * y₁ * y₂ ^ 3 * y₃ -
      x₁ ^ 2 * y₁ * y₂ ^ 5 * y₃ ^ 2 - x₁ ^ 2 * y₁ * y₂ ^ 2 * y₃ ^ 2 +
      x₁ * x₂ ^ 2 * x₃ ^ 2 * y₂ ^ 4 * y₃ + x₁ * x₂ * y₁ ^ 3 * y₂ ^ 3 * y₃ ^ 2 +
      x₁ * x₂ * y₁ ^ 3 * y₃ ^ 2 + x₁ * x₂ * y₂ ^ 6 * y₃ ^ 2 + x₁ * x₂ * y₂ ^ 3 * y₃ ^ 2 -
      x₁ * x₃ * y₁ ^ 3 * y₂ ^ 5 - x₁ * x₃ * y₁ ^ 3 * y₂ ^ 2 - x₂ ^ 2 * y₁ ^ 2 * y₂ ^ 4 * y₃ ^ 2 -
      x₂ ^ 2 * y₁ ^ 2 * y₂ * y₃ ^ 2 + x₂ * x₃ * y₁ ^ 5 * y₂ ^ 3 + x₂ * x₃ * y₁ ^ 2 * y₂ ^ 6 +
      2 * x₂ * x₃ * y₁ ^ 2 * y₂ ^ 3 - x₃ ^ 2 * y₁ ^ 5 * y₂ ^ 2 * y₃ -
      x₃ ^ 2 * y₁ ^ 2 * y₂ ^ 2 * y₃) * h₃

lemma hesseA1_assoc_12 {x₁ y₁ x₂ y₂ x₃ y₃ : R}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + 1 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + 1 = 0)
    (h₃ : x₃ ^ 3 + y₃ ^ 3 + 1 = 0) :
    let p₁₂ := hesseA1 x₁ y₁ 1 x₂ y₂ 1
    let lhs := hesseA1 p₁₂.1 p₁₂.2.1 p₁₂.2.2 x₃ y₃ 1
    let p₂₃ := hesseA1 x₂ y₂ 1 x₃ y₃ 1
    let rhs := hesseA1 x₁ y₁ 1 p₂₃.1 p₂₃.2.1 p₂₃.2.2
    lhs.2.1 * rhs.2.2 = lhs.2.2 * rhs.2.1 := by
  have h₁' : y₁ ^ 3 + x₁ ^ 3 + 1 = 0 := by linear_combination h₁
  have h₂' : y₂ ^ 3 + x₂ ^ 3 + 1 = 0 := by linear_combination h₂
  have h₃' : y₃ ^ 3 + x₃ ^ 3 + 1 = 0 := by linear_combination h₃
  have h := hesseA1_assoc_02 h₁' h₂' h₃'
  dsimp only [hesseA1] at h ⊢
  linear_combination h

end HesseFormulas

/-! ### Affine charts `AffHesseRing L ≃+* Away (hesseGraded L) (hesseVar L i)` -/

/-- Cyclic shift on `Fin 3` sending `2 ↦ i`, `0 ↦ i + 1`, `1 ↦ i + 2`. -/
def cycIdx (i j : Fin 3) : Fin 3 := j + i + 1

/-- The affine coordinate ring `L[u, v] / (u³ + v³ + 1)` of each standard chart of `E`. -/
abbrev AffHessePoly : Type u := MvPolynomial (Fin 2) L

noncomputable def affHesseCubic : AffHessePoly L :=
  X (0 : Fin 2) ^ 3 + X (1 : Fin 2) ^ 3 + 1

noncomputable def affHesseIdeal : Ideal (AffHessePoly L) :=
  Ideal.span {affHesseCubic L}

abbrev AffHesseRing : Type u := AffHessePoly L ⧸ affHesseIdeal L

noncomputable abbrev affHesseMk : AffHessePoly L →+* AffHesseRing L :=
  Ideal.Quotient.mk (affHesseIdeal L)

/-- Normalized coordinate `x_c / x_i` in the homogeneous localization `(HesseRing L)_{x_i, 0}`. -/
noncomputable def awayCoord (i c : Fin 3) :
    HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i) :=
  HomogeneousLocalization.Away.mk (hesseGraded L) (hesseVar_mem_one L i) 1 (hesseVar L c)
    (by simpa using hesseVar_mem_one L c)

lemma awayCoord_self (i : Fin 3) : awayCoord L i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [awayCoord, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  have h1 := Localization.mk_self (⟨hesseVar L i, ⟨1, pow_one _⟩⟩ :
    Submonoid.powers (hesseVar L i))
  simp only [pow_one]
  exact h1

lemma awayCoord_cubic (i : Fin 3) :
    awayCoord L i 0 ^ 3 + awayCoord L i 1 ^ 3 + awayCoord L i 2 ^ 3 = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply]
  simp only [map_add, map_pow, map_zero, HomogeneousLocalization.algebraMap_apply,
    awayCoord, HomogeneousLocalization.Away.val_mk, Localization.mk_pow,
    Localization.add_mk_self, pow_one]
  have hnum : hesseVar L 0 ^ 3 + hesseVar L 1 ^ 3 + hesseVar L 2 ^ 3 = 0 := hesseVar_cubic L
  change Localization.mk (hesseVar L 0 ^ 3 + hesseVar L 1 ^ 3 + hesseVar L 2 ^ 3) _ = 0
  rw [hnum, Localization.mk_zero]

/-- Structure map `L →+* Away (hesseGraded L) (hesseVar L i)` via `hesseDegZeroEquiv`. -/
noncomputable def awayOfBase (i : Fin 3) :
    L →+* HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i) :=
  (HomogeneousLocalization.fromZeroRingHom (hesseGraded L) _).comp
    (hesseDegZeroEquiv L).symm.toRingHom

lemma fromZeroRingHom_apply {x : Submonoid (HesseRing L)} (a : hesseGraded L 0) :
    HomogeneousLocalization.fromZeroRingHom (hesseGraded L) x a =
      HomogeneousLocalization.mk ⟨0, a, 1, Submonoid.one_mem _⟩ := rfl

lemma hesseDegZeroEquiv_symm_apply (c : L) :
    (hesseDegZeroEquiv L).symm c =
      ⟨hesseMk L (C c), ⟨C c, isHomogeneous_C (Fin 3) c, rfl⟩⟩ := rfl

lemma awayOfBase_apply (i : Fin 3) (c : L) :
    awayOfBase L i c =
      HomogeneousLocalization.mk (𝒜 := hesseGraded L) (x := Submonoid.powers (hesseVar L i))
        ⟨0, (hesseDegZeroEquiv L).symm c, 1, Submonoid.one_mem _⟩ := rfl

/-- Forward map `AffHesseRing L →+* Away (hesseGraded L) (hesseVar L i)`. -/
noncomputable def affToAway (i : Fin 3) :
    AffHesseRing L →+* HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i) :=
  Ideal.Quotient.lift (affHesseIdeal L)
    (MvPolynomial.eval₂Hom (awayOfBase L i) (fun j : Fin 2 ↦ awayCoord L i (cycIdx i j.castSucc)))
    (fun p hp ↦ by
      rw [affHesseIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      suffices h0 : MvPolynomial.eval₂Hom (awayOfBase L i)
          (fun j : Fin 2 ↦ awayCoord L i (cycIdx i j.castSucc)) (affHesseCubic L) = 0 by
        rw [h0, zero_mul]
      have hcub := awayCoord_cubic L i
      have hself := awayCoord_self L i
      simp only [affHesseCubic, map_add, map_pow, map_one, eval₂Hom_X']
      match i with
      | (0 : Fin 3) =>
        have h01 : cycIdx 0 (0 : Fin 2).castSucc = 1 := by decide
        have h02 : cycIdx 0 (1 : Fin 2).castSucc = 2 := by decide
        rw [h01, h02]
        linear_combination hcub - (by rw [hself]; ring : awayCoord L 0 0 ^ 3 - 1 = 0)
      | (1 : Fin 3) =>
        have h12 : cycIdx 1 (0 : Fin 2).castSucc = 2 := by decide
        have h10 : cycIdx 1 (1 : Fin 2).castSucc = 0 := by decide
        rw [h12, h10]
        linear_combination hcub - (by rw [hself]; ring : awayCoord L 1 1 ^ 3 - 1 = 0)
      | (2 : Fin 3) =>
        have h20 : cycIdx 2 (0 : Fin 2).castSucc = 0 := by decide
        have h21 : cycIdx 2 (1 : Fin 2).castSucc = 1 := by decide
        rw [h20, h21]
        linear_combination hcub - (by rw [hself]; ring : awayCoord L 2 2 ^ 3 - 1 = 0))

/-- Dehomogenization `HesseRing L →+* AffHesseRing L` setting `x_i = 1`. -/
noncomputable def dehomog (i : Fin 3) : HesseRing L →+* AffHesseRing L :=
  Ideal.Quotient.lift (hesseIdeal L)
    (MvPolynomial.eval₂Hom ((affHesseMk L).comp C) (fun k : Fin 3 ↦
      if k = i then 1
      else if k = cycIdx i 0 then affHesseMk L (X 0)
      else affHesseMk L (X 1)))
    (fun p hp ↦ by
      rw [hesseIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      suffices h0 : MvPolynomial.eval₂Hom ((affHesseMk L).comp C) (fun k : Fin 3 ↦
          if k = i then 1
          else if k = cycIdx i 0 then affHesseMk L (X 0)
          else affHesseMk L (X 1)) (hesseCubic L) = 0 by
        rw [h0, zero_mul]
      have haff : affHesseMk L (X (0 : Fin 2)) ^ 3 + affHesseMk L (X (1 : Fin 2)) ^ 3 + 1 = 0 := by
        have h : affHesseMk L (affHesseCubic L) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        simpa [affHesseCubic] using h
      simp only [hesseCubic, map_add, map_pow, eval₂Hom_X']
      match i with
      | (0 : Fin 3) =>
        have hc : cycIdx 0 0 = 1 := by decide
        rw [hc]; simp only [↓reduceIte, Fin.reduceEq]
        linear_combination haff
      | (1 : Fin 3) =>
        have hc : cycIdx 1 0 = 2 := by decide
        rw [hc]; simp only [↓reduceIte, Fin.reduceEq]
        linear_combination haff
      | (2 : Fin 3) =>
        have hc : cycIdx 2 0 = 0 := by decide
        rw [hc]; simp only [↓reduceIte, Fin.reduceEq]
        linear_combination haff)

lemma dehomog_hesseVar_self (i : Fin 3) : dehomog L i (hesseVar L i) = 1 := by
  simp [dehomog, hesseVar]

/-- Inverse map `Away (hesseGraded L) (hesseVar L i) →+* AffHesseRing L`. -/
noncomputable def awayToAff (i : Fin 3) :
    HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i) →+* AffHesseRing L :=
  (IsLocalization.Away.lift (x := hesseVar L i) (g := dehomog L i)
    (by rw [dehomog_hesseVar_self]; exact isUnit_one)).comp
    (algebraMap (HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i))
      (Localization.Away (hesseVar L i)))

lemma awayToAff_affToAway (i : Fin 3) (a : AffHesseRing L) :
    awayToAff L i (affToAway L i a) = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : affToAway L i (affHesseMk L (C c)) = awayOfBase L i c := by
      simp [affToAway]
    rw [h1]
    simp only [awayToAff, awayOfBase, RingHom.comp_apply,
      HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.fromZeroRingHom]
    change IsLocalization.Away.lift (x := hesseVar L i) (g := dehomog L i) _
      (Localization.mk (hesseMk L (C c)) 1) = affHesseMk L (C c)
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
    simp [dehomog]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    have h1 : affToAway L i (affHesseMk L (X j)) = awayCoord L i (cycIdx i j.castSucc) := by
      simp [affToAway]
    rw [h1]
    simp only [awayToAff, awayCoord, RingHom.comp_apply,
      HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk, pow_one]
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [dehomog_hesseVar_self]
    fin_cases i <;> fin_cases j <;> simp [dehomog, hesseVar, cycIdx]

lemma affToAway_awayToAff (i : Fin 3)
    (a : HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i)) :
    affToAway L i (awayToAff L i a) = a := by
  obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective a
  have hnd : n = d := by
    have hpow : hesseVar L i ^ n ∈ hesseGraded L n := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded n (hesseVar_mem_one L i)
    have hpowd : hesseVar L i ^ n ∈ hesseGraded L d := by simpa [hn] using hden
    by_contra hne
    have hzero : hesseVar L i ^ n = 0 := by
      have h1 := DirectSum.decompose_of_mem_ne (hesseGraded L) hpow hne
      have h2 := DirectSum.decompose_of_mem_same (hesseGraded L) hpowd
      simpa [h2] using h1
    have hv : hesseVar L i ^ n ≠ 0 := by
      intro hz
      have hmem : X i ^ n ∈ hesseIdeal L :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [hesseVar] using hz)
      rw [hesseIdeal, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      have hev2 := congr_arg (MvPolynomial.eval (fun j : Fin 3 ↦
        if j = i then (1 : L) else if j = cycIdx i 0 then (-1 : L) else 0)) hq
      have hcub2 : MvPolynomial.eval (fun j : Fin 3 ↦
          if j = i then (1 : L) else if j = cycIdx i 0 then (-1 : L) else 0)
          (hesseCubic L) = 0 := by
        fin_cases i <;> simp [hesseCubic, cycIdx] <;> ring
      have hX2 : MvPolynomial.eval (fun j : Fin 3 ↦
          if j = i then (1 : L) else if j = cycIdx i 0 then (-1 : L) else 0)
          (X i ^ n : HessePoly L) = 1 := by
        simp
      rw [map_mul, hX2, hcub2, zero_mul] at hev2
      exact one_ne_zero hev2
    exact hv hzero
  subst hnd
  rcases (mem_hesseGraded_iff L n num).mp hnum with ⟨p, hp, rfl⟩
  apply HomogeneousLocalization.val_injective
  have hden_eq : den = hesseVar L i ^ n := hn.symm
  have hlhs_val : awayToAff L i (HomogeneousLocalization.mk
      ⟨n, ⟨hesseMk L p, hnum⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩) = dehomog L i (hesseMk L p) := by
    simp only [awayToAff, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_mk]
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp [hden_eq, map_pow, dehomog_hesseVar_self]
  rw [hlhs_val, HomogeneousLocalization.val_mk]
  let powN : Submonoid.powers (hesseVar L i) := ⟨hesseVar L i ^ n, ⟨n, rfl⟩⟩
  have hmain : ∀ (q : HessePoly L), q.IsHomogeneous n →
      (affToAway L i (dehomog L i (hesseMk L q))).val = Localization.mk (hesseMk L q) powN := by
    intro q hq
    rw [MvPolynomial.as_sum q, map_sum, map_sum, map_sum,
      ← HomogeneousLocalization.algebraMap_apply, map_sum]
    have hmk_sum : Localization.mk (∑ s ∈ q.support, hesseMk L (monomial s (q.coeff s))) powN =
        ∑ s ∈ q.support, Localization.mk (hesseMk L (monomial s (q.coeff s))) powN := by
      classical
      induction q.support using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
    rw [hmk_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : s 0 + s 1 + s 2 = n := by
      have hd := hq (MvPolynomial.mem_support_iff.mp hs)
      have hsum : ∑ k : Fin 3, s k = n := by
        simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum_fintype] using hd
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hmon : monomial s (q.coeff s) =
        C (q.coeff s) * X (0 : Fin 3) ^ s 0 * X (1 : Fin 3) ^ s 1 * X (2 : Fin 3) ^ s 2 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      ring
    rw [hmon]
    simp only [map_mul, map_pow]
    have hC : algebraMap (HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i))
        (Localization.Away (hesseVar L i))
        (affToAway L i (dehomog L i (hesseMk L (C (q.coeff s))))) =
        Localization.mk (hesseMk L (C (q.coeff s))) 1 := by
      have h1 : dehomog L i (hesseMk L (C (q.coeff s))) = affHesseMk L (C (q.coeff s)) := by
        simp [dehomog]
      have h2 : affToAway L i (affHesseMk L (C (q.coeff s))) = awayOfBase L i (q.coeff s) := by
        simp [affToAway]
      rw [h1, h2]
      rfl
    let den1 (j : Fin 3) : Submonoid.powers (hesseVar L j) := ⟨hesseVar L j, ⟨1, pow_one _⟩⟩
    have hX : ∀ k : Fin 3,
        algebraMap (HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i))
          (Localization.Away (hesseVar L i))
          (affToAway L i (dehomog L i (hesseMk L (X k)))) =
        Localization.mk (hesseVar L k) (den1 i) := by
      intro k
      match i, k with
      | (0 : Fin 3), (0 : Fin 3) =>
        have h1 : dehomog L 0 (hesseMk L (X 0)) = 1 := dehomog_hesseVar_self L 0
        rw [h1, map_one, map_one]
        exact (Localization.mk_self (den1 0)).symm
      | (0 : Fin 3), (1 : Fin 3) =>
        have h1 : dehomog L 0 (hesseMk L (X 1)) = affHesseMk L (X 0) := by simp [dehomog, cycIdx]
        have h2 : affToAway L 0 (affHesseMk L (X 0)) = awayCoord L 0 1 := by
          simp [affToAway, cycIdx]
        rw [h1, h2, HomogeneousLocalization.algebraMap_apply, awayCoord,
          HomogeneousLocalization.Away.val_mk]
        simp [den1]
      | (0 : Fin 3), (2 : Fin 3) =>
        have h1 : dehomog L 0 (hesseMk L (X 2)) = affHesseMk L (X 1) := by simp [dehomog, cycIdx]
        have h2 : affToAway L 0 (affHesseMk L (X 1)) = awayCoord L 0 2 := by
          simp [affToAway, cycIdx]
        rw [h1, h2, HomogeneousLocalization.algebraMap_apply, awayCoord,
          HomogeneousLocalization.Away.val_mk]
        simp [den1]
      | (1 : Fin 3), (0 : Fin 3) =>
        have h1 : dehomog L 1 (hesseMk L (X 0)) = affHesseMk L (X 1) := by simp [dehomog, cycIdx]
        have h2 : affToAway L 1 (affHesseMk L (X 1)) = awayCoord L 1 0 := by
          simp [affToAway, cycIdx]
        rw [h1, h2, HomogeneousLocalization.algebraMap_apply, awayCoord,
          HomogeneousLocalization.Away.val_mk]
        simp [den1]
      | (1 : Fin 3), (1 : Fin 3) =>
        have h1 : dehomog L 1 (hesseMk L (X 1)) = 1 := dehomog_hesseVar_self L 1
        rw [h1, map_one, map_one]
        exact (Localization.mk_self (den1 1)).symm
      | (1 : Fin 3), (2 : Fin 3) =>
        have h1 : dehomog L 1 (hesseMk L (X 2)) = affHesseMk L (X 0) := by simp [dehomog, cycIdx]
        have h2 : affToAway L 1 (affHesseMk L (X 0)) = awayCoord L 1 2 := by
          simp [affToAway, cycIdx]
        rw [h1, h2, HomogeneousLocalization.algebraMap_apply, awayCoord,
          HomogeneousLocalization.Away.val_mk]
        simp [den1]
      | (2 : Fin 3), (0 : Fin 3) =>
        have h1 : dehomog L 2 (hesseMk L (X 0)) = affHesseMk L (X 0) := by simp [dehomog, cycIdx]
        have h2 : affToAway L 2 (affHesseMk L (X 0)) = awayCoord L 2 0 := by
          simp [affToAway, cycIdx]
        rw [h1, h2, HomogeneousLocalization.algebraMap_apply, awayCoord,
          HomogeneousLocalization.Away.val_mk]
        simp [den1]
      | (2 : Fin 3), (1 : Fin 3) =>
        have h1 : dehomog L 2 (hesseMk L (X 1)) = affHesseMk L (X 1) := by simp [dehomog, cycIdx]
        have h2 : affToAway L 2 (affHesseMk L (X 1)) = awayCoord L 2 1 := by
          simp [affToAway, cycIdx]
        rw [h1, h2, HomogeneousLocalization.algebraMap_apply, awayCoord,
          HomogeneousLocalization.Away.val_mk]
        simp [den1]
      | (2 : Fin 3), (2 : Fin 3) =>
        have h1 : dehomog L 2 (hesseMk L (X 2)) = 1 := dehomog_hesseVar_self L 2
        rw [h1, map_one, map_one]
        exact (Localization.mk_self (den1 2)).symm
    rw [hC, hX 0, hX 1, hX 2]
    simp only [Localization.mk_pow, Localization.mk_mul, one_mul]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
    simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
      powN, den1]
    rw [← pow_add, ← pow_add, hdeg]
    rfl
  have hres := hmain p hp
  rw [hres]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp [hden_eq, powN]

/-- Ring isomorphism `L[u, v]/(u³ + v³ + 1) ≃+* (HesseRing L)_{x_i, 0}` on each standard chart. -/
noncomputable def hesseAwayEquiv (i : Fin 3) :
    AffHesseRing L ≃+* HomogeneousLocalization.Away (hesseGraded L) (hesseVar L i) where
  toFun := affToAway L i
  invFun := awayToAff L i
  left_inv := awayToAff_affToAway L i
  right_inv := affToAway_awayToAff L i
  map_mul' := map_mul _
  map_add' := map_add _

lemma hesseAwayEquiv_C (i : Fin 3) (c : L) :
    hesseAwayEquiv L i (affHesseMk L (C c)) = awayOfBase L i c := by
  simp [hesseAwayEquiv, affToAway]

instance affHesseRing_isDomain [CharZero L] : IsDomain (AffHesseRing L) := by
  have hinj : Function.Injective
      ((algebraMap (HomogeneousLocalization.Away (hesseGraded L) (hesseVar L 0))
        (Localization.Away (hesseVar L 0))).comp (hesseAwayEquiv L 0).toRingHom) :=
    (HomogeneousLocalization.val_injective _).comp (hesseAwayEquiv L 0).injective
  have : IsDomain (Localization.Away (hesseVar L 0)) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (hesseVar L 0))
      (by
        rintro _ ⟨n, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (hesseVar_ne_zero L 0)))
  exact hinj.isDomain _

end Algebra

/-! ### Base change isomorphism `AffHesseRing K ⊗[K] L ≃+* AffHesseRing L` -/

/-- Base change of the affine Fermat cubic along any field homomorphism `φ : K →+* L`. -/
noncomputable def affHesseTensorEquiv {K L : Type u} [Field K] [Field L] (φ : K →+* L) :
    letI : Algebra K L := φ.toAlgebra
    TensorProduct K (AffHesseRing K) L ≃+* AffHesseRing L := by
  letI : CommRing (AffHesseRing K) := Ideal.Quotient.commRing (affHesseIdeal K)
  letI : CommRing (AffHesseRing L) := Ideal.Quotient.commRing (affHesseIdeal L)
  letI : Algebra K (AffHesseRing K) := Ideal.Quotient.algebra K
  letI : Algebra K L := φ.toAlgebra
  letI : Algebra K (AffHesseRing L) := Algebra.compHom (AffHesseRing L) φ
  haveI : IsScalarTower K K (AffHesseRing L) :=
    ⟨fun a b x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change affHesseMk L ((a * b) • p) = affHesseMk L (a • (b • p))
      rw [mul_smul]⟩
  let mapK : AffHesseRing K →ₐ[K] AffHesseRing L :=
    { toRingHom := Ideal.Quotient.lift (affHesseIdeal K)
        ((affHesseMk L).comp (MvPolynomial.map φ))
        (fun p hp ↦ by
          rw [affHesseIdeal, Ideal.mem_span_singleton] at hp
          rcases hp with ⟨q, rfl⟩
          rw [map_mul]
          have hc : (affHesseMk L) (MvPolynomial.map φ (affHesseCubic K)) = 0 := by
            have : MvPolynomial.map φ (affHesseCubic K) = affHesseCubic L := by
              simp [affHesseCubic]
            rw [this]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          change (affHesseMk L) (MvPolynomial.map φ (affHesseCubic K)) * _ = 0
          rw [hc, zero_mul])
      commutes' := fun c ↦ by
        change Ideal.Quotient.lift _ _ _ (affHesseMk K (C c)) = affHesseMk L (C (φ c))
        simp }
  let mapL : L →ₐ[K] AffHesseRing L :=
    { toRingHom := (affHesseMk L).comp C
      commutes' := fun c ↦ rfl }
  let toFun : TensorProduct K (AffHesseRing K) L →+* AffHesseRing L :=
    (Algebra.TensorProduct.lift mapK mapL (fun _ _ ↦ Commute.all _ _)).toRingHom
  let invFun : AffHesseRing L →+* TensorProduct K (AffHesseRing K) L :=
    Ideal.Quotient.lift (affHesseIdeal L)
      (MvPolynomial.eval₂Hom
        (Algebra.TensorProduct.includeRight (R := K) (A := AffHesseRing K) (B := L)).toRingHom
        (fun j : Fin 2 ↦ (affHesseMk K (X j)) ⊗ₜ[K] (1 : L)))
      (fun p hp ↦ by
        rw [affHesseIdeal, Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        rw [map_mul]
        have hc : MvPolynomial.eval₂Hom
            (Algebra.TensorProduct.includeRight (R := K) (A := AffHesseRing K) (B := L)).toRingHom
            (fun j : Fin 2 ↦ (affHesseMk K (X j)) ⊗ₜ[K] (1 : L))
            (affHesseCubic L) = 0 := by
          simp only [affHesseCubic, map_add, map_pow, map_one, eval₂Hom_X']
          have h0 : affHesseMk K (affHesseCubic K) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          have htmul : ((affHesseMk K (X (0 : Fin 2))) ⊗ₜ[K] (1 : L)) ^ 3 +
              ((affHesseMk K (X (1 : Fin 2))) ⊗ₜ[K] (1 : L)) ^ 3 + 1 =
              (affHesseMk K (affHesseCubic K)) ⊗ₜ[K] (1 : L) := by
            simp only [affHesseCubic, map_add, map_pow, map_one,
              Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.add_tmul]
            rfl
          rw [htmul, h0, TensorProduct.zero_tmul]
        rw [hc]
        exact @zero_mul (TensorProduct K (AffHesseRing K) L) _ _)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_
      map_mul' := map_mul toFun
      map_add' := map_add toFun }
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction p using MvPolynomial.induction_on with
      | C c =>
        have h1 : toFun ((affHesseMk K (C c)) ⊗ₜ[K] b) = affHesseMk L (C (φ c * b)) := by
          change (Algebra.TensorProduct.lift mapK mapL _) ((affHesseMk K (C c)) ⊗ₜ[K] b) = _
          rw [Algebra.TensorProduct.lift_tmul]
          have hK : mapK (affHesseMk K (C c)) = affHesseMk L (C (φ c)) := by simp [mapK]
          have hL : mapL b = affHesseMk L (C b) := rfl
          rw [hK, hL, ← map_mul, ← map_mul]
        rw [h1]
        have h2 : invFun (affHesseMk L (C (φ c * b))) = (1 : AffHesseRing K) ⊗ₜ[K] (φ c * b) := by
          change MvPolynomial.eval₂Hom
            (Algebra.TensorProduct.includeRight (R := K) (A := AffHesseRing K) (B := L)).toRingHom
            (fun j : Fin 2 ↦ (affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) (C (φ c * b)) = _
          rw [MvPolynomial.eval₂Hom_C]
          rfl
        rw [h2]
        have hsmul : c • (1 : AffHesseRing K) = affHesseMk K (C c) := by
          rw [Algebra.smul_def, mul_one]; rfl
        rw [← hsmul, TensorProduct.smul_tmul]
        rfl
      | add p q hp hq =>
        rw [map_add, TensorProduct.add_tmul, map_add, map_add, hp, hq]
      | mul_X p j hp =>
        have hmul : (affHesseMk K (p * X j)) ⊗ₜ[K] b =
            ((affHesseMk K p) ⊗ₜ[K] b) * ((affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]
        rw [hmul, map_mul, map_mul, hp]
        congr 1
        have hX : toFun ((affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) = affHesseMk L (X j) := by
          change (Algebra.TensorProduct.lift mapK mapL _) ((affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) = _
          rw [Algebra.TensorProduct.lift_tmul]
          simp [mapK, mapL]
        rw [hX]
        change MvPolynomial.eval₂Hom
          (Algebra.TensorProduct.includeRight (R := K) (A := AffHesseRing K) (B := L)).toRingHom
          (fun j : Fin 2 ↦ (affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) (X j) = _
        exact MvPolynomial.eval₂Hom_X' _ _ j
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : invFun (affHesseMk L (C c)) = (1 : AffHesseRing K) ⊗ₜ[K] c := by
        change MvPolynomial.eval₂Hom
          (Algebra.TensorProduct.includeRight (R := K) (A := AffHesseRing K) (B := L)).toRingHom
          (fun j : Fin 2 ↦ (affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) (C c) = _
        rw [MvPolynomial.eval₂Hom_C]
        rfl
      rw [h1]
      change (Algebra.TensorProduct.lift mapK mapL _) ((1 : AffHesseRing K) ⊗ₜ[K] c) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      have h1 : invFun (affHesseMk L (X j)) = (affHesseMk K (X j)) ⊗ₜ[K] (1 : L) := by
        change MvPolynomial.eval₂Hom
          (Algebra.TensorProduct.includeRight (R := K) (A := AffHesseRing K) (B := L)).toRingHom
          (fun j : Fin 2 ↦ (affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) (X j) = _
        exact MvPolynomial.eval₂Hom_X' _ _ j
      rw [h1]
      change (Algebra.TensorProduct.lift mapK mapL _) ((affHesseMk K (X j)) ⊗ₜ[K] (1 : L)) = _
      rw [Algebra.TensorProduct.lift_tmul]
      simp [mapK, mapL]

section Geometry

noncomputable local instance (R : Type*) [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  MvPolynomial.gradedAlgebra

variable (L : Type u) [Field L]

/-- The projective Fermat/Hesse cubic curve `E = Proj (L[X, Y, Z] / (X₀³ + X₁³ + X₂³))`. -/
noncomputable abbrev hesseCurve : Scheme.{u} :=
  Proj (hesseGraded L)

/-- The structure morphism `E ⟶ Spec L`. -/
noncomputable def hesseToSpec : hesseCurve L ⟶ Spec (.of L) :=
  Proj.toSpecZero (hesseGraded L) ≫
    Spec.map (CommRingCat.ofHom (hesseDegZeroEquiv L).symm.toRingHom)

instance hesseToSpec_isProper : IsProper (hesseToSpec L) := by
  unfold hesseToSpec
  have : IsIso (Spec.map (CommRingCat.ofHom (hesseDegZeroEquiv L).symm.toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (hesseDegZeroEquiv L).symm.toCommRingCatIso.op.hom))
  infer_instance

/-- The 3-chart affine open cover `{D₊(X), D₊(Y), D₊(Z)}` of `hesseCurve L`. -/
noncomputable def hesseCover : (hesseCurve L).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (hesseGraded L) (hesseVar L) (hesseVar_mem_one L)
    (fun _ ↦ Nat.zero_lt_one) (hesse_irrelevant_le_span L)

lemma hesseAwayι_comp_toSpec (i : Fin 3) :
    Proj.awayι (hesseGraded L) (hesseVar L i) (hesseVar_mem_one L i) Nat.zero_lt_one ≫
      hesseToSpec L = Spec.map (CommRingCat.ofHom (awayOfBase L i)) := by
  rw [hesseToSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

/-- Elementary topology: a finite open cover of irreducible sets with pairwise nonempty
intersections makes the total space irreducible. -/
lemma irreducibleSpace_of_openCover {X : Type*} [TopologicalSpace X] {ι : Type*} [Nonempty ι]
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hirred : ∀ i, IsIrreducible (U i))
    (hcov : ⋃ i, U i = Set.univ) (hinter : ∀ i j, (U i ∩ U j).Nonempty) :
    IrreducibleSpace X := by
  have hne : Nonempty X := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x, _⟩ := (hirred i).nonempty
    exact ⟨x⟩
  refine { toNonempty := hne, isPreirreducible_univ := ?_ }
  intro V W hV hW hVne hWne
  obtain ⟨x, -, hxV⟩ := hVne
  obtain ⟨y, -, hyW⟩ := hWne
  have hxU : x ∈ ⋃ i, U i := by rw [hcov]; trivial
  have hyU : y ∈ ⋃ i, U i := by rw [hcov]; trivial
  rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
  rcases Set.mem_iUnion.mp hyU with ⟨j, hyj⟩
  have h1 : (U i ∩ (V ∩ U j)).Nonempty :=
    (hirred i).isPreirreducible V (U j) hV (hopen j) ⟨x, hxi, hxV⟩ (hinter i j)
  obtain ⟨z, _, hzV, hzj⟩ := h1
  have h2 := (hirred j).isPreirreducible V W hV hW ⟨z, hzj, hzV⟩ ⟨y, hyj, hyW⟩
  obtain ⟨w, _, hwV, hwW⟩ := h2
  exact ⟨w, trivial, hwV, hwW⟩

instance hesseToSpec_geometricallyIntegral :
    GeometricallyIntegral (hesseToSpec BaseField.{u}) := by
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral :=
    ⟨fun {X Y} e _ ↦ by
      have : Nonempty Y := Nonempty.map e.hom inferInstance
      exact isIntegral_of_isOpenImmersion e.inv⟩
  rw [geometricallyIntegral_iff,
    AlgebraicGeometry.geometrically_iff_of_isClosedUnderIsomorphisms]
  intro L _ y
  let K := BaseField.{u}
  let φ : K →+* L := (Spec.preimage y).hom
  have hy : y = Spec.map (CommRingCat.ofHom φ) := (Spec.map_preimage y).symm
  have : CharZero L := ⟨fun a b h ↦ by
    have hφ : φ (a : K) = φ (b : K) := by rw [map_natCast, map_natCast]; exact h
    exact Nat.cast_injective (R := K) (φ.injective hφ)⟩
  let : Algebra K L := φ.toAlgebra
  let P := Limits.pullback (hesseToSpec K) y
  let 𝒱 := Scheme.Pullback.openCoverOfLeft (hesseCover K).openCover (hesseToSpec K) y
  -- Each patch `𝒱.X i` is isomorphic to `Spec (AffHesseRing L)`.
  have hpatch : ∀ i : Fin 3, Nonempty (𝒱.X i ≅ Spec (.of (AffHesseRing L))) := by
    intro i
    let : Algebra K (HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i)) :=
      (awayOfBase K i).toAlgebra
    have hf1 : (hesseCover K).openCover.f i ≫ hesseToSpec K =
        Spec.map (CommRingCat.ofHom (algebraMap K _)) := hesseAwayι_comp_toSpec K i
    have hy' : y = Spec.map (CommRingCat.ofHom (algebraMap K L)) := hy
    let iso1 : 𝒱.X i ≅ Spec (.of (TensorProduct K
        (HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i)) L)) :=
      (Limits.pullback.congrHom hf1 hy') ≪≫
        pullbackSpecIso K (HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i)) L
    let eAlg : AffHesseRing K ≃ₐ[K]
        HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i) :=
      { toRingEquiv := hesseAwayEquiv K i
        commutes' := fun c ↦ hesseAwayEquiv_C K i c }
    let eTen : TensorProduct K (HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i)) L ≃+*
        AffHesseRing L :=
      (Algebra.TensorProduct.congr eAlg.symm (AlgEquiv.refl : L ≃ₐ[K] L)).toRingEquiv.trans
        (affHesseTensorEquiv φ)
    exact ⟨iso1 ≪≫ Scheme.Spec.mapIso eTen.symm.toCommRingCatIso.op⟩
  have hIntPatch : ∀ i : Fin 3, AlgebraicGeometry.IsIntegral (𝒱.X i) := by
    intro i
    obtain ⟨e⟩ := hpatch i
    have : Nonempty (𝒱.X i) := Nonempty.map e.inv inferInstance
    exact isIntegral_of_isOpenImmersion e.hom
  have (i : Fin 3) : IsOpenImmersion (𝒱.f i) := 𝒱.map_prop i
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, ?_⟩
  · refine irreducibleSpace_of_openCover (fun i : Fin 3 ↦ (𝒱.f i).opensRange.1)
      (fun i ↦ (𝒱.f i).opensRange.2)
      (fun i ↦ by
        have := hIntPatch i
        simpa [Scheme.Hom.opensRange] using
          (IrreducibleSpace.isIrreducible_univ (𝒱.X i)).image (𝒱.f i)
            (𝒱.f i).continuous.continuousOn)
      (by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨i, z, rfl⟩ := 𝒱.exists_eq x
        exact ⟨i, z, rfl⟩)
      (fun i j ↦ ?_)
    have hpull_ne : Nonempty ↥(Limits.pullback (𝒱.f i) (𝒱.f j)) := by
      let mapBase : HesseRing K →+* HesseRing L :=
        Ideal.Quotient.lift (hesseIdeal K) ((hesseMk L).comp (MvPolynomial.map φ)) (fun p hp ↦ by
          rw [hesseIdeal, Ideal.mem_span_singleton] at hp
          rcases hp with ⟨q, rfl⟩
          rw [map_mul]
          have hc : (hesseMk L) (MvPolynomial.map φ (hesseCubic K)) = 0 := by
            have : MvPolynomial.map φ (hesseCubic K) = hesseCubic L := by simp [hesseCubic]
            rw [this]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          change (hesseMk L) (MvPolynomial.map φ (hesseCubic K)) * _ = 0
          rw [hc, zero_mul])
      let mapBaseG : hesseGraded K →+*ᵍ hesseGraded L :=
        { toRingHom := mapBase
          map_mem := fun {d} {a} ha ↦ by
            rcases (mem_hesseGraded_iff K d a).mp ha with ⟨p, hp, rfl⟩
            exact ⟨MvPolynomial.map φ p, hp.map φ, rfl⟩ }
      have hmapVar : ∀ k : Fin 3, mapBaseG (hesseVar K k) = hesseVar L k := fun k ↦ by
        simp [mapBaseG, mapBase, hesseVar]
      let xijK : HesseRing K := hesseVar K i * hesseVar K j
      let xijL : HesseRing L := mapBaseG xijK
      have hxijL_eq : xijL = mapBaseG (hesseVar K i) * mapBaseG (hesseVar K j) :=
        map_mul mapBaseG _ _
      have hxijL_ne : xijL ≠ 0 := by
        rw [hxijL_eq, hmapVar, hmapVar]
        exact mul_ne_zero (hesseVar_ne_zero L i) (hesseVar_ne_zero L j)
      have hdomL : IsDomain (HomogeneousLocalization.Away (hesseGraded L) xijL) := by
        have hinj : Function.Injective
            (algebraMap (HomogeneousLocalization.Away (hesseGraded L) xijL)
              (Localization.Away xijL)) :=
          HomogeneousLocalization.val_injective (𝒜 := hesseGraded L) (x := Submonoid.powers xijL)
        have : IsDomain (Localization.Away xijL) :=
          IsLocalization.isDomain_localization (M := Submonoid.powers xijL) (by
            rintro _ ⟨n, rfl⟩
            exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hxijL_ne))
        exact hinj.isDomain _
      let S := Spec (.of (HomogeneousLocalization.Away (hesseGraded L) xijL))
      let ψi : HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i) →+*
          HomogeneousLocalization.Away (hesseGraded L) xijL :=
        (HomogeneousLocalization.awayMap (hesseGraded L)
          (mapBaseG.map_mem (hesseVar_mem_one K j)) hxijL_eq).comp
          (HomogeneousLocalization.Away.map mapBaseG (hesseVar K i))
      let ψj : HomogeneousLocalization.Away (hesseGraded K) (hesseVar K j) →+*
          HomogeneousLocalization.Away (hesseGraded L) xijL :=
        (HomogeneousLocalization.awayMap (hesseGraded L)
          (mapBaseG.map_mem (hesseVar_mem_one K i)) (hxijL_eq.trans (mul_comm _ _))).comp
          (HomogeneousLocalization.Away.map mapBaseG (hesseVar K j))
      have hcomm_i : ψi =
          (HomogeneousLocalization.Away.map mapBaseG xijK).comp
            (HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K j) rfl) := by
        ext a
        obtain ⟨⟨d', num', ⟨den', hden'⟩, ⟨n', hn'⟩⟩, rfl⟩ :=
          HomogeneousLocalization.mk_surjective a
        have hden_eq : hesseVar K i ^ n' = den' := hn'
        subst hden_eq
        have hdenL : mapBaseG (hesseVar K i) ^ n' ∈ hesseGraded L d' := by
          rw [← map_pow]; exact mapBaseG.map_mem hden'
        have hlhs : (ψi (HomogeneousLocalization.mk
            ⟨d', num', ⟨hesseVar K i ^ n', hden'⟩, ⟨n', rfl⟩⟩)).val =
            Localization.mk (mapBaseG num'.1 * mapBaseG (hesseVar K j) ^ n')
              ⟨xijL ^ n', (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
          change (HomogeneousLocalization.awayMap (hesseGraded L)
              (mapBaseG.map_mem (hesseVar_mem_one K j)) hxijL_eq
              (HomogeneousLocalization.mk ⟨d', ⟨mapBaseG num'.1, mapBaseG.map_mem num'.2⟩,
                ⟨mapBaseG (hesseVar K i ^ n'), mapBaseG.map_mem hden'⟩,
                ⟨n', (map_pow mapBaseG (hesseVar K i) n').symm⟩⟩)).val = _
          have heq : HomogeneousLocalization.mk
              (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K i)))
              ⟨d', ⟨mapBaseG num'.1, mapBaseG.map_mem num'.2⟩,
                ⟨mapBaseG (hesseVar K i ^ n'), mapBaseG.map_mem hden'⟩,
                ⟨n', (map_pow mapBaseG (hesseVar K i) n').symm⟩⟩ =
              HomogeneousLocalization.mk
                (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K i)))
                ⟨d', ⟨mapBaseG num'.1, mapBaseG.map_mem num'.2⟩,
                  ⟨mapBaseG (hesseVar K i) ^ n', hdenL⟩,
                  (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            simp [HomogeneousLocalization.val_mk, map_pow]
          rw [heq, HomogeneousLocalization.val_awayMap_mk]
          rfl
        have hrhs : ((HomogeneousLocalization.Away.map mapBaseG xijK)
            (HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K j) rfl
              (HomogeneousLocalization.mk ⟨d', num', ⟨hesseVar K i ^ n', hden'⟩,
                ⟨n', rfl⟩⟩))).val =
            Localization.mk (mapBaseG num'.1 * mapBaseG (hesseVar K j) ^ n')
              ⟨xijL ^ n', (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
          have haw : HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K j) rfl
              (HomogeneousLocalization.mk ⟨d', num', ⟨hesseVar K i ^ n', hden'⟩, ⟨n', rfl⟩⟩) =
              HomogeneousLocalization.mk
                (𝒜 := hesseGraded K) (x := Submonoid.powers xijK)
                ⟨d' + n' • 1, ⟨num'.1 * hesseVar K j ^ n',
                  SetLike.mul_mem_graded num'.2 (SetLike.pow_mem_graded n' (hesseVar_mem_one K j))⟩,
                  ⟨xijK ^ n', by
                    have hmul : xijK ^ n' = hesseVar K i ^ n' * hesseVar K j ^ n' := by
                      simp [xijK, mul_pow]
                    rw [hmul]
                    exact SetLike.mul_mem_graded hden'
                      (SetLike.pow_mem_graded n' (hesseVar_mem_one K j))⟩,
                  (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_mk]
          rw [haw]
          change (HomogeneousLocalization.map mapBaseG _ (HomogeneousLocalization.mk _)).val = _
          rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
          simp only [map_mul, map_pow, xijL]
        exact hlhs.trans hrhs.symm
      have hcomm_j : ψj =
          (HomogeneousLocalization.Away.map mapBaseG xijK).comp
            (HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K i)
              (mul_comm _ _)) := by
        ext a
        obtain ⟨⟨d', num', ⟨den', hden'⟩, ⟨n', hn'⟩⟩, rfl⟩ :=
          HomogeneousLocalization.mk_surjective a
        have hden_eq : hesseVar K j ^ n' = den' := hn'
        subst hden_eq
        have hdenL : mapBaseG (hesseVar K j) ^ n' ∈ hesseGraded L d' := by
          rw [← map_pow]; exact mapBaseG.map_mem hden'
        have hlhs : (ψj (HomogeneousLocalization.mk
            ⟨d', num', ⟨hesseVar K j ^ n', hden'⟩, ⟨n', rfl⟩⟩)).val =
            Localization.mk (mapBaseG num'.1 * mapBaseG (hesseVar K i) ^ n')
              ⟨xijL ^ n', (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
          change (HomogeneousLocalization.awayMap (hesseGraded L)
              (mapBaseG.map_mem (hesseVar_mem_one K i)) (hxijL_eq.trans (mul_comm _ _))
              (HomogeneousLocalization.mk ⟨d', ⟨mapBaseG num'.1, mapBaseG.map_mem num'.2⟩,
                ⟨mapBaseG (hesseVar K j ^ n'), mapBaseG.map_mem hden'⟩,
                ⟨n', (map_pow mapBaseG (hesseVar K j) n').symm⟩⟩)).val = _
          have heq : HomogeneousLocalization.mk
              (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K j)))
              ⟨d', ⟨mapBaseG num'.1, mapBaseG.map_mem num'.2⟩,
                ⟨mapBaseG (hesseVar K j ^ n'), mapBaseG.map_mem hden'⟩,
                ⟨n', (map_pow mapBaseG (hesseVar K j) n').symm⟩⟩ =
              HomogeneousLocalization.mk
                (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K j)))
                ⟨d', ⟨mapBaseG num'.1, mapBaseG.map_mem num'.2⟩,
                  ⟨mapBaseG (hesseVar K j) ^ n', hdenL⟩,
                  (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            simp [HomogeneousLocalization.val_mk, map_pow]
          rw [heq, HomogeneousLocalization.val_awayMap_mk]
          rfl
        have hrhs : ((HomogeneousLocalization.Away.map mapBaseG xijK)
            (HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K i) (mul_comm _ _)
              (HomogeneousLocalization.mk ⟨d', num', ⟨hesseVar K j ^ n', hden'⟩,
                ⟨n', rfl⟩⟩))).val =
            Localization.mk (mapBaseG num'.1 * mapBaseG (hesseVar K i) ^ n')
              ⟨xijL ^ n', (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
          have haw : HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K i)
              (mul_comm _ _)
              (HomogeneousLocalization.mk ⟨d', num', ⟨hesseVar K j ^ n', hden'⟩, ⟨n', rfl⟩⟩) =
              HomogeneousLocalization.mk
                (𝒜 := hesseGraded K) (x := Submonoid.powers xijK)
                ⟨d' + n' • 1, ⟨num'.1 * hesseVar K i ^ n',
                  SetLike.mul_mem_graded num'.2 (SetLike.pow_mem_graded n' (hesseVar_mem_one K i))⟩,
                  ⟨xijK ^ n', by
                    have hmul : xijK ^ n' = hesseVar K j ^ n' * hesseVar K i ^ n' := by
                      simp [xijK, mul_comm, mul_pow]
                    rw [hmul]
                    exact SetLike.mul_mem_graded hden'
                      (SetLike.pow_mem_graded n' (hesseVar_mem_one K i))⟩,
                  (Submonoid.mem_powers_iff _ _).mpr ⟨n', rfl⟩⟩ := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_mk]
          rw [haw]
          change (HomogeneousLocalization.map mapBaseG _ (HomogeneousLocalization.mk _)).val = _
          rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
          simp only [map_mul, map_pow, xijL]
        exact hlhs.trans hrhs.symm
      have htoE_eq :
          Spec.map (CommRingCat.ofHom ψi) ≫ (hesseCover K).openCover.f i =
          Spec.map (CommRingCat.ofHom ψj) ≫ (hesseCover K).openCover.f j := by
        rw [hcomm_i, hcomm_j, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
          Spec.map_comp, Spec.map_comp]
        have hi := Proj.SpecMap_awayMap_awayι (hesseGraded K) (hesseVar_mem_one K i) Nat.zero_lt_one
          (hesseVar_mem_one K j) (x := xijK) rfl
        have hj := Proj.SpecMap_awayMap_awayι (hesseGraded K) (hesseVar_mem_one K j) Nat.zero_lt_one
          (hesseVar_mem_one K i) (x := xijK) (mul_comm _ _)
        change (Spec.map _ ≫ Spec.map _) ≫ Proj.awayι _ _ _ _ =
          (Spec.map _ ≫ Spec.map _) ≫ Proj.awayι _ _ _ _
        rw [Category.assoc, Category.assoc, hi, hj]
      let toL : S ⟶ Spec (.of L) :=
        Spec.map (CommRingCat.ofHom
          ((HomogeneousLocalization.fromZeroRingHom (hesseGraded L) _).comp
            (hesseDegZeroEquiv L).symm.toRingHom))
      have hsq_i : Spec.map (CommRingCat.ofHom ψi) ≫
          ((hesseCover K).openCover.f i ≫ hesseToSpec K) = toL ≫ y := by
        change Spec.map (CommRingCat.ofHom ψi) ≫
          (Proj.awayι (hesseGraded K) (hesseVar K i) (hesseVar_mem_one K i) Nat.zero_lt_one ≫
            hesseToSpec K) = toL ≫ y
        rw [hesseAwayι_comp_toSpec, hy, ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext c
        have hmk0 :
            HomogeneousLocalization.mk
              (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K i)))
              ⟨0, ⟨mapBaseG ((hesseDegZeroEquiv K).symm c : HesseRing K),
                  mapBaseG.map_mem ((hesseDegZeroEquiv K).symm c).2⟩,
                ⟨mapBaseG ((1 : hesseGraded K 0) : HesseRing K),
                  mapBaseG.map_mem (1 : hesseGraded K 0).2⟩,
                ⟨0, by simp⟩⟩ =
            HomogeneousLocalization.mk
              (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K i)))
              ⟨0, ⟨mapBaseG ((hesseDegZeroEquiv K).symm c : HesseRing K),
                  mapBaseG.map_mem ((hesseDegZeroEquiv K).symm c).2⟩,
                ⟨mapBaseG (hesseVar K i) ^ 0, by rw [pow_zero]; exact SetLike.one_mem_graded _⟩,
                (Submonoid.mem_powers_iff _ _).mpr ⟨0, rfl⟩⟩ :=
          HomogeneousLocalization.val_injective _ (by simp [HomogeneousLocalization.val_mk])
        simp only [ψi, RingHom.comp_apply, awayOfBase_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, fromZeroRingHom_apply,
          HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk]
        rw [hmk0, HomogeneousLocalization.val_awayMap_mk]
        simp [HomogeneousLocalization.val_mk, hesseDegZeroEquiv_symm_apply, mapBaseG, mapBase]
      have hsq_j : Spec.map (CommRingCat.ofHom ψj) ≫
          ((hesseCover K).openCover.f j ≫ hesseToSpec K) = toL ≫ y := by
        change Spec.map (CommRingCat.ofHom ψj) ≫
          (Proj.awayι (hesseGraded K) (hesseVar K j) (hesseVar_mem_one K j) Nat.zero_lt_one ≫
            hesseToSpec K) = toL ≫ y
        rw [hesseAwayι_comp_toSpec, hy, ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext c
        have hmk0 :
            HomogeneousLocalization.mk
              (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K j)))
              ⟨0, ⟨mapBaseG ((hesseDegZeroEquiv K).symm c : HesseRing K),
                  mapBaseG.map_mem ((hesseDegZeroEquiv K).symm c).2⟩,
                ⟨mapBaseG ((1 : hesseGraded K 0) : HesseRing K),
                  mapBaseG.map_mem (1 : hesseGraded K 0).2⟩,
                ⟨0, by simp⟩⟩ =
            HomogeneousLocalization.mk
              (𝒜 := hesseGraded L) (x := Submonoid.powers (mapBaseG (hesseVar K j)))
              ⟨0, ⟨mapBaseG ((hesseDegZeroEquiv K).symm c : HesseRing K),
                  mapBaseG.map_mem ((hesseDegZeroEquiv K).symm c).2⟩,
                ⟨mapBaseG (hesseVar K j) ^ 0, by rw [pow_zero]; exact SetLike.one_mem_graded _⟩,
                (Submonoid.mem_powers_iff _ _).mpr ⟨0, rfl⟩⟩ :=
          HomogeneousLocalization.val_injective _ (by simp [HomogeneousLocalization.val_mk])
        simp only [ψj, RingHom.comp_apply, awayOfBase_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, fromZeroRingHom_apply,
          HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk]
        rw [hmk0, HomogeneousLocalization.val_awayMap_mk]
        simp [HomogeneousLocalization.val_mk, hesseDegZeroEquiv_symm_apply, mapBaseG, mapBase]
      let g_i : S ⟶ 𝒱.X i := Limits.pullback.lift (Spec.map (CommRingCat.ofHom ψi)) toL hsq_i
      let g_j : S ⟶ 𝒱.X j := Limits.pullback.lift (Spec.map (CommRingCat.ofHom ψj)) toL hsq_j
      have hgg : g_i ≫ 𝒱.f i = g_j ≫ 𝒱.f j := by
        have hf_i : g_i ≫ Limits.pullback.fst ((hesseCover K).openCover.f i ≫ hesseToSpec K) y ≫
            (hesseCover K).openCover.f i =
            Spec.map (CommRingCat.ofHom ψi) ≫ (hesseCover K).openCover.f i :=
          Limits.pullback.lift_fst_assoc _ _ _ _
        have hf_j : g_j ≫ Limits.pullback.fst ((hesseCover K).openCover.f j ≫ hesseToSpec K) y ≫
            (hesseCover K).openCover.f j =
            Spec.map (CommRingCat.ofHom ψj) ≫ (hesseCover K).openCover.f j :=
          Limits.pullback.lift_fst_assoc _ _ _ _
        have hs_i : g_i ≫ Limits.pullback.snd ((hesseCover K).openCover.f i ≫ hesseToSpec K) y ≫
            𝟙 (Spec (.of L)) = toL ≫ 𝟙 (Spec (.of L)) :=
          Limits.pullback.lift_snd_assoc _ _ _ _
        have hs_j : g_j ≫ Limits.pullback.snd ((hesseCover K).openCover.f j ≫ hesseToSpec K) y ≫
            𝟙 (Spec (.of L)) = toL ≫ 𝟙 (Spec (.of L)) :=
          Limits.pullback.lift_snd_assoc _ _ _ _
        apply Limits.pullback.hom_ext
        · have h1 : 𝒱.f i ≫ Limits.pullback.fst (hesseToSpec K) y =
              Limits.pullback.fst _ y ≫ (hesseCover K).openCover.f i :=
            Limits.pullback.lift_fst _ _ _
          have h2 : 𝒱.f j ≫ Limits.pullback.fst (hesseToSpec K) y =
              Limits.pullback.fst _ y ≫ (hesseCover K).openCover.f j :=
            Limits.pullback.lift_fst _ _ _
          rw [Category.assoc, h1, Category.assoc, h2]
          exact (hf_i.trans htoE_eq).trans hf_j.symm
        · have h1 : 𝒱.f i ≫ Limits.pullback.snd (hesseToSpec K) y =
              Limits.pullback.snd _ y ≫ 𝟙 (Spec (.of L)) :=
            Limits.pullback.lift_snd _ _ _
          have h2 : 𝒱.f j ≫ Limits.pullback.snd (hesseToSpec K) y =
              Limits.pullback.snd _ y ≫ 𝟙 (Spec (.of L)) :=
            Limits.pullback.lift_snd _ _ _
          rw [Category.assoc, h1, Category.assoc, h2]
          exact hs_i.trans hs_j.symm
      let g : S ⟶ Limits.pullback (𝒱.f i) (𝒱.f j) := Limits.pullback.lift g_i g_j hgg
      have hneS : Nonempty S := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
      exact ⟨g (Classical.arbitrary S)⟩
    obtain ⟨p⟩ := hpull_ne
    refine ⟨(Limits.pullback.fst (𝒱.f i) (𝒱.f j) ≫ 𝒱.f i) p,
      ⟨(Limits.pullback.fst (𝒱.f i) (𝒱.f j)) p, rfl⟩, ?_⟩
    rw [Limits.pullback.condition]
    exact ⟨(Limits.pullback.snd (𝒱.f i) (𝒱.f j)) p, rfl⟩
  · have : ∀ i, IsReduced (𝒱.X i) := fun i ↦ have := hIntPatch i; inferInstance
    exact IsReduced.of_openCover (𝒰 := 𝒱)

instance hesseCurve_isIntegral : AlgebraicGeometry.IsIntegral (hesseCurve BaseField.{u}) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (hesseToSpec BaseField.{u})

/-! ### Identity section `O = [1 : -1 : 0]`, second point `P₀ = [-1 : 0 : 1]`, and `dim E > 0` -/

/-- Ring hom `AffHesseRing K →+* K` evaluating `(u, v)` at a solution of `u³ + v³ + 1 = 0`. -/
noncomputable def affEvalPoint {K : Type u} [Field K] (u v : K)
    (huv : u ^ 3 + v ^ 3 + 1 = 0) : AffHesseRing K →+* K :=
  Ideal.Quotient.lift (affHesseIdeal K)
    (MvPolynomial.eval₂Hom (RingHom.id K) (fun j : Fin 2 ↦ if j = 0 then u else v))
    (fun p hp ↦ by
      rw [affHesseIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom (RingHom.id K) (fun j : Fin 2 ↦ if j = 0 then u else v)
          (affHesseCubic K) = 0 := by
        simpa [affHesseCubic] using huv
      rw [h0, zero_mul])

/-- The `K`-point on `D₊(x_i)` corresponding to `(u, v)` with `u³ + v³ + 1 = 0`. -/
noncomputable def hesseChartPoint {K : Type u} [Field K] (i : Fin 3) (u v : K)
    (huv : u ^ 3 + v ^ 3 + 1 = 0) : Spec (.of K) ⟶ hesseCurve K :=
  Spec.map (CommRingCat.ofHom
    ((affEvalPoint u v huv).comp (hesseAwayEquiv K i).symm.toRingHom)) ≫
  Proj.awayι (hesseGraded K) (hesseVar K i) (hesseVar_mem_one K i) Nat.zero_lt_one

@[simp]
lemma hesseChartPoint_comp_toSpec {K : Type u} [Field K] (i : Fin 3) (u v : K)
    (huv : u ^ 3 + v ^ 3 + 1 = 0) :
    hesseChartPoint i u v huv ≫ hesseToSpec K = 𝟙 (Spec (.of K)) := by
  dsimp only [hesseChartPoint]
  rw [Category.assoc, hesseAwayι_comp_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : ((affEvalPoint u v huv).comp
      (hesseAwayEquiv K i).symm.toRingHom).comp (awayOfBase K i) = RingHom.id K := by
    ext c
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    rw [← hesseAwayEquiv_C K i c]
    change affEvalPoint u v huv
      ((hesseAwayEquiv K i).symm (hesseAwayEquiv K i (affHesseMk K (C c)))) = c
    rw [RingEquiv.symm_apply_apply]
    simp [affEvalPoint]
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]

/-- The identity section `O = [1 : -1 : 0]` in `D₊(X)` (`u = y/x = -1`, `v = z/x = 0`). -/
noncomputable def hesseOne (K : Type u) [Field K] : Spec (.of K) ⟶ hesseCurve K :=
  hesseChartPoint (0 : Fin 3) (-1 : K) 0 (by ring)

/-- A second point `P₀ = [-1 : 0 : 1]` in `D₊(Z)` (`u = x/z = -1`, `v = y/z = 0`). -/
noncomputable def hessePointZ (K : Type u) [Field K] : Spec (.of K) ⟶ hesseCurve K :=
  hesseChartPoint (2 : Fin 3) (-1 : K) 0 (by ring)

lemma hesseOne_ne_hessePointZ (K : Type u) [Field K] :
    hesseOne K (IsLocalRing.closedPoint K) ≠ hessePointZ K (IsLocalRing.closedPoint K) := by
  intro heq
  have hmemZ : hessePointZ K (IsLocalRing.closedPoint K) ∈
      Proj.basicOpen (hesseGraded K) (hesseVar K 2) := by
    rw [← Proj.opensRange_awayι (hesseGraded K) (hesseVar K 2)
      (hesseVar_mem_one K 2) Nat.zero_lt_one]
    exact ⟨_, rfl⟩
  rw [← heq] at hmemZ
  let φO : HomogeneousLocalization.Away (hesseGraded K) (hesseVar K 0) →+* K :=
    (affEvalPoint (-1 : K) 0 (by ring)).comp (hesseAwayEquiv K 0).symm.toRingHom
  have hpre : Spec.map (CommRingCat.ofHom φO) (IsLocalRing.closedPoint K) ∈
      Proj.awayι (hesseGraded K) (hesseVar K 0) (hesseVar_mem_one K 0) Nat.zero_lt_one ⁻¹ᵁ
        Proj.basicOpen (hesseGraded K) (hesseVar K 2) := hmemZ
  rw [Proj.awayι_preimage_basicOpen (hesseGraded K) (hesseVar_mem_one K 0) Nat.zero_lt_one
    (hesseVar_mem_one K 2) Nat.zero_lt_one] at hpre
  have hcoord : HomogeneousLocalization.Away.isLocalizationElem
      (hesseVar_mem_one K 0) (hesseVar_mem_one K 2) = awayCoord K 0 2 := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.isLocalizationElem, awayCoord,
      HomogeneousLocalization.Away.val_mk, pow_one]
  rw [hcoord] at hpre
  have hmap0 : φO (awayCoord K 0 2) = 0 := by
    have hX1 : hesseAwayEquiv K 0 (affHesseMk K (X 1)) = awayCoord K 0 2 := by
      simp [hesseAwayEquiv, affToAway, cycIdx]
    rw [← hX1]
    simp only [φO, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    simp [affEvalPoint]
  change awayCoord K 0 2 ∉ (IsLocalRing.closedPoint K).asIdeal.comap φO at hpre
  rw [Ideal.mem_comap, hmap0] at hpre
  exact hpre (Ideal.zero_mem _)

lemma hesseCurve_dim_pos :
    topologicalKrullDim (Spec (.of BaseField.{u})) <
      topologicalKrullDim (hesseCurve BaseField.{u}) := by
  have hspec : topologicalKrullDim (Spec (.of BaseField.{u})) ≤ 0 :=
    topologicalKrullDim_zero_of_discreteTopology _
  have h1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim (hesseCurve BaseField.{u}) := by
    have hclO : IsClosed ({hesseOne BaseField.{u} (IsLocalRing.closedPoint BaseField.{u})} :
        Set (hesseCurve BaseField.{u})) := by
      have : IsClosedImmersion (hesseOne BaseField.{u}) :=
        isClosedImmersion_of_comp_eq_id (hesseToSpec BaseField.{u}) (hesseOne BaseField.{u})
          (hesseChartPoint_comp_toSpec ..)
      have hrange := (hesseOne BaseField.{u}).isClosedEmbedding.isClosed_range
      have hreq : Set.range (hesseOne BaseField.{u}) =
          {hesseOne BaseField.{u} (IsLocalRing.closedPoint BaseField.{u})} :=
        Set.range_eq_singleton fun y ↦
          congrArg (hesseOne BaseField.{u}) (Subsingleton.elim y _)
      rwa [hreq] at hrange
    let c0 : TopologicalSpace.IrreducibleCloseds (hesseCurve BaseField.{u}) :=
      ⟨{hesseOne BaseField.{u} (IsLocalRing.closedPoint BaseField.{u})},
        isIrreducible_singleton, hclO⟩
    let c1 : TopologicalSpace.IrreducibleCloseds (hesseCurve BaseField.{u}) :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hlt : c0 < c1 := by
      refine lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ ?_
      have hmem : hessePointZ BaseField.{u} (IsLocalRing.closedPoint BaseField.{u}) ∈
          c0.carrier := by
        rw [show c0.carrier = c1.carrier from
          congrArg TopologicalSpace.IrreducibleCloseds.carrier heq]
        trivial
      exact hesseOne_ne_hessePointZ BaseField.{u} (Set.mem_singleton_iff.mp hmem).symm
    let s : LTSeries (TopologicalSpace.IrreducibleCloseds (hesseCurve BaseField.{u})) :=
      { length := 1
        toFun := fun i ↦ if i = 0 then c0 else c1
        step := fun i ↦ by
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          subst hi
          simpa using hlt }
    exact le_iSup (fun t : LTSeries
      (TopologicalSpace.IrreducibleCloseds (hesseCurve BaseField.{u})) ↦
      (t.length : WithBot ℕ∞)) s
  exact lt_of_le_of_lt hspec (lt_of_lt_of_le (by decide : (0 : WithBot ℕ∞) < 1) h1)

end Geometry

section GroupLaw

noncomputable local instance (R : Type*) [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  MvPolynomial.gradedAlgebra

open MonoidalCategory CartesianMonoidalCategory

/-! ### `K`-points via homogeneous coordinates `evalHesse` / `evalAway` -/

section Points

variable {K : Type u} [Field K]

/-- Ring hom `HesseRing K →+* K` evaluating `(X, Y, Z)` at `(a, b, c)` on `a³ + b³ + c³ = 0`. -/
noncomputable def evalHesse (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    HesseRing K →+* K :=
  Ideal.Quotient.lift (hesseIdeal K)
    (MvPolynomial.eval₂Hom (RingHom.id K) (![a, b, c]))
    (fun p hp ↦ by
      rw [hesseIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom (RingHom.id K) (![a, b, c]) (hesseCubic K) = 0 := by
        simpa [hesseCubic] using hcub
      rw [h0, zero_mul])

@[simp]
lemma evalHesse_var (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0) (k : Fin 3) :
    evalHesse a b c hcub (hesseVar K k) = ![a, b, c] k := by
  simp [evalHesse, hesseVar]

/-- Evaluation ring hom `(HesseRing K)_{x_i, 0} →+* K` at `[a : b : c]` when `![a, b, c] i ≠ 0`. -/
noncomputable def evalAway (i : Fin 3) (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) :
    HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i) →+* K :=
  (IsLocalization.Away.lift (x := hesseVar K i) (g := evalHesse a b c hcub)
    (by rw [evalHesse_var]; exact isUnit_iff_ne_zero.mpr hi)).comp
    (algebraMap (HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i))
      (Localization.Away (hesseVar K i)))

lemma evalAway_mk (i : Fin 3) (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) (d n : ℕ) (num : hesseGraded K d)
    (hden : hesseVar K i ^ n ∈ hesseGraded K d) :
    evalAway i a b c hcub hi
      (HomogeneousLocalization.mk ⟨d, num, ⟨hesseVar K i ^ n, hden⟩, ⟨n, rfl⟩⟩) =
      evalHesse a b c hcub num.1 / (![a, b, c] i) ^ n := by
  simp only [evalAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp only [map_pow, evalHesse_var]
  field_simp [pow_ne_zero n hi]

lemma evalAway_awayCoord (i k : Fin 3) (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) :
    evalAway i a b c hcub hi (awayCoord K i k) = ![a, b, c] k / ![a, b, c] i := by
  have h := evalAway_mk i a b c hcub hi 1 1 ⟨hesseVar K k, hesseVar_mem_one K k⟩
    (by simpa using hesseVar_mem_one K i)
  simpa [awayCoord, HomogeneousLocalization.Away.mk] using h

lemma evalAway_ofBase (i : Fin 3) (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) (r : K) :
    evalAway i a b c hcub hi (awayOfBase K i r) = r := by
  simp only [evalAway, awayOfBase, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.fromZeroRingHom]
  change IsLocalization.Away.lift (x := hesseVar K i) (g := evalHesse a b c hcub) _
    (Localization.mk (hesseMk K (C r)) 1) = r
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  simp [evalHesse]

/-- The `K`-point `[a : b : c]` of `hesseCurve K`, constructed on chart `D₊(x_i)`. -/
noncomputable def hessePointInChart (i : Fin 3) (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) : Spec (.of K) ⟶ hesseCurve K :=
  Spec.map (CommRingCat.ofHom (evalAway i a b c hcub hi)) ≫
    Proj.awayι (hesseGraded K) (hesseVar K i) (hesseVar_mem_one K i) Nat.zero_lt_one

lemma evalAway_congr {i : Fin 3} {a b c a' b' c' : K}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (h₁ : a ^ 3 + b ^ 3 + c ^ 3 = 0) (h₂ : a' ^ 3 + b' ^ 3 + c' ^ 3 = 0)
    (hi₁ : ![a, b, c] i ≠ 0) (hi₂ : ![a', b', c'] i ≠ 0) :
    evalAway i a b c h₁ hi₁ = evalAway i a' b' c' h₂ hi₂ := by
  subst ha hb hc
  rfl

@[simp]
lemma hessePointInChart_comp_toSpec (i : Fin 3) (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) :
    hessePointInChart i a b c hcub hi ≫ hesseToSpec K = 𝟙 (Spec (.of K)) := by
  rw [hessePointInChart, Category.assoc, hesseAwayι_comp_toSpec, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hid : (evalAway i a b c hcub hi).comp (awayOfBase K i) = RingHom.id K := by
    ext r; exact evalAway_ofBase i a b c hcub hi r
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]

lemma evalHesse_smul_of_homog {n : ℕ} {p : HessePoly K} (hp : p.IsHomogeneous n)
    (lam a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hcub' : (lam * a) ^ 3 + (lam * b) ^ 3 + (lam * c) ^ 3 = 0) :
    evalHesse (lam * a) (lam * b) (lam * c) hcub' (hesseMk K p) =
      lam ^ n * evalHesse a b c hcub (hesseMk K p) := by
  simp only [evalHesse, Ideal.Quotient.lift_mk]
  rw [MvPolynomial.as_sum p, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s 0 + s 1 + s 2 = n := by
    have hd := hp (MvPolynomial.mem_support_iff.mp hs)
    have hsum : ∑ k : Fin 3, s k = n := by
      simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum_fintype] using hd
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hmon : monomial s (p.coeff s) =
      C (p.coeff s) * X (0 : Fin 3) ^ s 0 * X (1 : Fin 3) ^ s 1 * X (2 : Fin 3) ^ s 2 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    ring
  rw [hmon]
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hdeg]
  ring

lemma evalAway_eq_of_smul (i : Fin 3) (lam a b c : K) (hlam : lam ≠ 0)
    (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hcub' : (lam * a) ^ 3 + (lam * b) ^ 3 + (lam * c) ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) (hi' : ![lam * a, lam * b, lam * c] i ≠ 0) :
    evalAway i (lam * a) (lam * b) (lam * c) hcub' hi' = evalAway i a b c hcub hi := by
  ext x
  obtain ⟨⟨d, num, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
  have hden_eq : hesseVar K i ^ n = den := hn
  subst hden_eq
  rw [evalAway_mk, evalAway_mk]
  have hnd : n = d := by
    have hpow : hesseVar K i ^ n ∈ hesseGraded K n := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded n (hesseVar_mem_one K i)
    by_contra hne
    have h1 := DirectSum.decompose_of_mem_ne (hesseGraded K) hpow hne
    have h2 := DirectSum.decompose_of_mem_same (hesseGraded K) hden
    have hzero : hesseVar K i ^ n = 0 := by simpa [h2] using h1
    have hv := congr_arg (evalHesse a b c hcub) hzero
    rw [map_pow, evalHesse_var, map_zero] at hv
    exact pow_ne_zero n hi hv
  subst hnd
  rcases (mem_hesseGraded_iff K n num.1).mp num.2 with ⟨p, hp, hpeq⟩
  rw [← hpeq, evalHesse_smul_of_homog hp lam a b c hcub hcub']
  have hvi : ![lam * a, lam * b, lam * c] i = lam * ![a, b, c] i := by
    fin_cases i <;> rfl
  rw [hvi, mul_pow]
  field_simp [pow_ne_zero n hlam, pow_ne_zero n hi]

lemma hessePointInChart_eq_chart (i j : Fin 3) (a b c : K) (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) (hj : ![a, b, c] j ≠ 0) :
    hessePointInChart i a b c hcub hi = hessePointInChart j a b c hcub hj := by
  let xij : HesseRing K := hesseVar K i * hesseVar K j
  have hxij_unit : IsUnit (evalHesse a b c hcub xij) := by
    rw [map_mul, evalHesse_var, evalHesse_var]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hi hj)
  let evIJ : HomogeneousLocalization.Away (hesseGraded K) xij →+* K :=
    (IsLocalization.Away.lift (x := xij) (g := evalHesse a b c hcub) hxij_unit).comp
      (algebraMap (HomogeneousLocalization.Away (hesseGraded K) xij) (Localization.Away xij))
  have hcomp_i : evIJ.comp
      (HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K j) (x := xij) rfl) =
      evalAway i a b c hcub hi := by
    ext z
    obtain ⟨⟨d, num, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    have hden_eq : hesseVar K i ^ n = den := hn
    subst hden_eq
    rw [RingHom.comp_apply, evalAway_mk]
    simp only [evIJ, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_awayMap_mk]
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [xij, map_mul, map_pow, evalHesse_var]
    field_simp [pow_ne_zero n hi, pow_ne_zero n hj]
    ring
  have hcomp_j : evIJ.comp
      (HomogeneousLocalization.awayMap (hesseGraded K) (hesseVar_mem_one K i)
        (x := xij) (mul_comm _ _)) = evalAway j a b c hcub hj := by
    ext z
    obtain ⟨⟨d, num, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    have hden_eq : hesseVar K j ^ n = den := hn
    subst hden_eq
    rw [RingHom.comp_apply, evalAway_mk]
    simp only [evIJ, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_awayMap_mk]
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [xij, map_mul, map_pow, evalHesse_var]
    field_simp [pow_ne_zero n hi, pow_ne_zero n hj]
    ring
  dsimp only [hessePointInChart]
  have hsplit : ∀ {R : Type u} [CommRing R]
      (f : R →+* HomogeneousLocalization.Away (hesseGraded K) xij),
      Spec.map (CommRingCat.ofHom (evIJ.comp f)) =
        Spec.map (CommRingCat.ofHom evIJ) ≫ Spec.map (CommRingCat.ofHom f) := fun f ↦ by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rw [← hcomp_i, ← hcomp_j, hsplit, hsplit, Category.assoc, Category.assoc]
  have hi_eq := Proj.SpecMap_awayMap_awayι (hesseGraded K) (hesseVar_mem_one K i) Nat.zero_lt_one
    (hesseVar_mem_one K j) (x := xij) rfl
  have hj_eq := Proj.SpecMap_awayMap_awayι (hesseGraded K) (hesseVar_mem_one K j) Nat.zero_lt_one
    (hesseVar_mem_one K i) (x := xij) (mul_comm _ _)
  rw [hi_eq, hj_eq]

/-- Two proportional nonzero curve points define the exact same `K`-point of `hesseCurve K`,
independent of which standard affine charts `i, j` are used. -/
lemma hessePointInChart_eq {i j : Fin 3} {a b c a' b' c' : K}
    (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0) (hcub' : a' ^ 3 + b' ^ 3 + c' ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) (hj' : ![a', b', c'] j ≠ 0)
    (h01 : a * b' = b * a') (h02 : a * c' = c * a') (h12 : b * c' = c * b') :
    hessePointInChart i a b c hcub hi = hessePointInChart j a' b' c' hcub' hj' := by
  have hprop : ∀ k l : Fin 3, ![a, b, c] k * ![a', b', c'] l = ![a, b, c] l * ![a', b', c'] k := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      first | rfl | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm |
        exact h12.symm
  have hi' : ![a', b', c'] i ≠ 0 := by
    intro h0
    have hmul : ![a, b, c] i * ![a', b', c'] j = 0 := by
      rw [hprop i j, h0, mul_zero]
    exact mul_ne_zero hi hj' hmul
  let lam : K := ![a', b', c'] i / ![a, b, c] i
  have hlam : lam ≠ 0 := div_ne_zero hi' hi
  have ha' : a' = lam * a := by
    have h := hprop i 0
    simp only [Matrix.cons_val_zero, lam] at h ⊢
    field_simp [hi]
    linear_combination h
  have hb' : b' = lam * b := by
    have h := hprop i 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, lam] at h ⊢
    field_simp [hi]
    linear_combination h
  have hc' : c' = lam * c := by
    have h := hprop i 2
    simp only [Matrix.cons_val, lam] at h ⊢
    field_simp [hi]
    linear_combination h
  rw [← hessePointInChart_eq_chart i j a' b' c' hcub' hi' hj']
  have hsm : evalAway i (lam * a) (lam * b) (lam * c) (by rw [← ha', ← hb', ← hc']; exact hcub')
      (by rw [← ha', ← hb', ← hc']; exact hi') = evalAway i a b c hcub hi :=
    evalAway_eq_of_smul i lam a b c hlam hcub _ hi _
  have heq_ev : evalAway i a' b' c' hcub' hi' = evalAway i a b c hcub hi := by
    convert hsm using 1
    congr!
  dsimp only [hessePointInChart]
  rw [heq_ev]

lemma vec3_apply_eq {α : Type*} (f : Fin 3 → α) (i : Fin 3) : ![f 0, f 1, f 2] i = f i := by
  fin_cases i <;> rfl

/-- Decoding a ring hom `Away (hesseGraded K) (hesseVar K i) →+* K` that fixes `K`: it is
necessarily `evalAway i` at its coordinate triple `(χ(x₀/x_i), χ(x₁/x_i), χ(x₂/x_i))`. -/
lemma ringHom_away_eq_evalAway (i : Fin 3)
    (χ : HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i) →+* K)
    (hχ : χ.comp (awayOfBase K i) = RingHom.id K) :
    let a := χ (awayCoord K i 0)
    let b := χ (awayCoord K i 1)
    let c := χ (awayCoord K i 2)
    have hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0 := by
      have h := congr_arg χ (awayCoord_cubic K i)
      simpa only [map_add, map_pow, map_zero] using h
    have hi : ![a, b, c] i ≠ 0 := by
      rw [vec3_apply_eq (fun k ↦ χ (awayCoord K i k)) i, awayCoord_self, map_one]
      exact one_ne_zero
    χ = evalAway i a b c hcub hi := by
  intro a b c hcub hi
  ext z
  obtain ⟨y, rfl⟩ := (hesseAwayEquiv K i).surjective z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [hesseAwayEquiv_C, evalAway_ofBase]
    exact congr_arg (fun f : K →+* K ↦ f r) hχ
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    have hX : hesseAwayEquiv K i (affHesseMk K (X k)) = awayCoord K i (cycIdx i k.castSucc) := by
      simp [hesseAwayEquiv, affToAway]
    rw [hX, evalAway_awayCoord]
    have hself : ![a, b, c] i = 1 := by
      rw [vec3_apply_eq (fun k ↦ χ (awayCoord K i k)) i, awayCoord_self, map_one]
    rw [hself, div_one]
    fin_cases i <;> fin_cases k <;> rfl

lemma hesseChartPoint_eq_pointInChart (i : Fin 3) (u v : K) (huv : u ^ 3 + v ^ 3 + 1 = 0) :
    let χ := (affEvalPoint u v huv).comp (hesseAwayEquiv K i).symm.toRingHom
    let a := χ (awayCoord K i 0)
    let b := χ (awayCoord K i 1)
    let c := χ (awayCoord K i 2)
    have hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0 := by
      have h := congr_arg χ (awayCoord_cubic K i)
      simpa only [map_add, map_pow, map_zero] using h
    have hi : ![a, b, c] i ≠ 0 := by
      rw [vec3_apply_eq (fun k ↦ χ (awayCoord K i k)) i, awayCoord_self, map_one]
      exact one_ne_zero
    hesseChartPoint i u v huv = hessePointInChart i a b c hcub hi := by
  intro χ a b c hcub hi
  have hχ : χ.comp (awayOfBase K i) = RingHom.id K := by
    ext r
    simp only [χ, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    rw [← hesseAwayEquiv_C K i r]
    change affEvalPoint u v huv
      ((hesseAwayEquiv K i).symm (hesseAwayEquiv K i (affHesseMk K (C r)))) = r
    rw [RingEquiv.symm_apply_apply]
    simp [affEvalPoint]
  dsimp only [hesseChartPoint, hessePointInChart]
  have hEq : (affEvalPoint u v huv).comp (hesseAwayEquiv K i).symm.toRingHom =
      evalAway i a b c hcub hi := ringHom_away_eq_evalAway i χ hχ
  rw [hEq]

lemma hesseOne_eq_pointInChart :
    hesseOne K = hessePointInChart (0 : Fin 3) (1 : K) (-1 : K) 0 (by ring) (by simp) := by
  rw [hesseOne, hesseChartPoint_eq_pointInChart]
  have h0 : ((affEvalPoint (-1 : K) 0 (by ring)).comp (hesseAwayEquiv K 0).symm.toRingHom)
      (awayCoord K 0 0) = 1 := by rw [awayCoord_self, map_one]
  have h1 : ((affEvalPoint (-1 : K) 0 (by ring)).comp (hesseAwayEquiv K 0).symm.toRingHom)
      (awayCoord K 0 1) = -1 := by
    have hx : hesseAwayEquiv K 0 (affHesseMk K (X 0)) = awayCoord K 0 1 := by
      simp [hesseAwayEquiv, affToAway, cycIdx]
    rw [← hx]
    simp [affEvalPoint]
  have h2 : ((affEvalPoint (-1 : K) 0 (by ring)).comp (hesseAwayEquiv K 0).symm.toRingHom)
      (awayCoord K 0 2) = 0 := by
    have hx : hesseAwayEquiv K 0 (affHesseMk K (X 1)) = awayCoord K 0 2 := by
      simp [hesseAwayEquiv, affToAway, cycIdx]
    rw [← hx]
    simp [affEvalPoint]
  refine hessePointInChart_eq _ (by ring) _ (by simp) ?_ ?_ ?_
  · rw [h0, h1]; ring
  · rw [h2]; ring
  · rw [h2]; ring

/-- If two `K`-points `hessePointInChart i a b c` and `hessePointInChart j a' b' c'` are equal,
then their homogeneous coordinate triples `(a, b, c)` and `(a', b', c')` are proportional. -/
lemma hessePointInChart_coords_prop {i j : Fin 3} {a b c a' b' c' : K}
    (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0) (hcub' : a' ^ 3 + b' ^ 3 + c' ^ 3 = 0)
    (hi : ![a, b, c] i ≠ 0) (hj' : ![a', b', c'] j ≠ 0)
    (heq : hessePointInChart i a b c hcub hi = hessePointInChart j a' b' c' hcub' hj') :
    a * b' = b * a' ∧ a * c' = c * a' ∧ b * c' = c * b' := by
  have hi' : ![a', b', c'] i ≠ 0 := by
    have hmem : hessePointInChart j a' b' c' hcub' hj' (IsLocalRing.closedPoint K) ∈
        Proj.basicOpen (hesseGraded K) (hesseVar K i) := by
      rw [← heq, ← Proj.opensRange_awayι (hesseGraded K) (hesseVar K i)
        (hesseVar_mem_one K i) Nat.zero_lt_one]
      exact ⟨_, rfl⟩
    have hpre : Spec.map (CommRingCat.ofHom (evalAway j a' b' c' hcub' hj'))
        (IsLocalRing.closedPoint K) ∈
        Proj.awayι (hesseGraded K) (hesseVar K j) (hesseVar_mem_one K j) Nat.zero_lt_one ⁻¹ᵁ
          Proj.basicOpen (hesseGraded K) (hesseVar K i) := hmem
    rw [Proj.awayι_preimage_basicOpen (hesseGraded K) (hesseVar_mem_one K j) Nat.zero_lt_one
      (hesseVar_mem_one K i) Nat.zero_lt_one] at hpre
    have hcoord : HomogeneousLocalization.Away.isLocalizationElem
        (hesseVar_mem_one K j) (hesseVar_mem_one K i) = awayCoord K j i := by
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.isLocalizationElem, awayCoord,
        HomogeneousLocalization.Away.val_mk, pow_one]
    rw [hcoord] at hpre
    intro h0
    change awayCoord K j i ∉ (IsLocalRing.closedPoint K).asIdeal.comap
      (evalAway j a' b' c' hcub' hj') at hpre
    rw [Ideal.mem_comap, evalAway_awayCoord, h0, zero_div] at hpre
    exact hpre (Ideal.zero_mem _)
  rw [← hessePointInChart_eq_chart i j a' b' c' hcub' hi' hj'] at heq
  have hspec : Spec.map (CommRingCat.ofHom (evalAway i a b c hcub hi)) =
      Spec.map (CommRingCat.ofHom (evalAway i a' b' c' hcub' hi')) :=
    (cancel_mono (Proj.awayι (hesseGraded K) (hesseVar K i)
      (hesseVar_mem_one K i) Nat.zero_lt_one)).mp heq
  have hhom : evalAway i a b c hcub hi = evalAway i a' b' c' hcub' hi' :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hrat : ∀ k : Fin 3, ![a, b, c] k / ![a, b, c] i = ![a', b', c'] k / ![a', b', c'] i := by
    intro k
    have hk := congr_arg (fun f ↦ f (awayCoord K i k)) hhom
    simpa only [evalAway_awayCoord] using hk
  have h0 := hrat 0
  have h1 := hrat 1
  have h2 := hrat 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have h0' : a * ![a', b', c'] i = a' * ![a, b, c] i := by
    field_simp [hi, hi'] at h0; linear_combination h0
  have h1' : b * ![a', b', c'] i = b' * ![a, b, c] i := by
    field_simp [hi, hi'] at h1; linear_combination h1
  have h2' : c * ![a', b', c'] i = c' * ![a, b, c] i := by
    field_simp [hi, hi'] at h2; linear_combination h2
  refine ⟨?_, ?_, ?_⟩
  · have hm : ![a', b', c'] i * (a * b' - b * a') = 0 := by
      linear_combination b' * h0' - a' * h1'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hi')
  · have hm : ![a', b', c'] i * (a * c' - c * a') = 0 := by
      linear_combination c' * h0' - a' * h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hi')
  · have hm : ![a', b', c'] i * (b * c' - c * b') = 0 := by
      linear_combination c' * h1' - b' * h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hi')

end Points

/-! ### Inversion involution `hesseInv : [X : Y : Z] ↦ [Y : X : Z]` -/

/-- The coordinate swap `X ↔ Y`, fixing `Z`, on `HesseRing K`. -/
noncomputable def invRingHom (K : Type u) [Field K] : HesseRing K →+* HesseRing K :=
  Ideal.Quotient.lift (hesseIdeal K)
    (MvPolynomial.eval₂Hom ((hesseMk K).comp C)
      (fun k : Fin 3 ↦
        if k = 0 then hesseVar K 1 else if k = 1 then hesseVar K 0 else hesseVar K 2))
    (fun p hp ↦ by
      rw [hesseIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom ((hesseMk K).comp C)
          (fun k : Fin 3 ↦
            if k = 0 then hesseVar K 1 else if k = 1 then hesseVar K 0 else hesseVar K 2)
          (hesseCubic K) = 0 := by
        simp only [hesseCubic, map_add, map_pow, eval₂Hom_X', ↓reduceIte, Fin.reduceEq]
        linear_combination hesseVar_cubic K
      rw [h0, zero_mul])

lemma invRingHom_var (K : Type u) [Field K] (k : Fin 3) :
    invRingHom K (hesseVar K k) =
      if k = 0 then hesseVar K 1 else if k = 1 then hesseVar K 0 else hesseVar K 2 := by
  simp [invRingHom, hesseVar]

lemma invRingHom_invol (K : Type u) [Field K] (a : HesseRing K) :
    invRingHom K (invRingHom K a) = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c => simp [invRingHom]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases k <;> simp [invRingHom, hesseVar]

/-- Graded ring endomorphism of `hesseGraded K` swapping `X ↔ Y`. -/
noncomputable def invGradedHom (K : Type u) [Field K] : hesseGraded K →+*ᵍ hesseGraded K where
  toRingHom := invRingHom K
  map_mem := by
    intro d a ha
    rcases (mem_hesseGraded_iff K d a).mp ha with ⟨p, hp, rfl⟩
    let swap : Fin 3 → Fin 3 := fun k ↦ if k = 0 then 1 else if k = 1 then 0 else 2
    refine (mem_hesseGraded_iff K d _).mpr ⟨MvPolynomial.rename swap p,
      hp.rename_isHomogeneous, ?_⟩
    clear hp ha
    induction p using MvPolynomial.induction_on with
    | C c => simp [invRingHom]
    | add p q hp' hq' => rw [map_add, map_add, map_add, map_add, hp', hq']
    | mul_X p k hp' =>
      rw [map_mul, map_mul, map_mul, map_mul, hp']
      congr 1
      fin_cases k <;> simp [swap, invRingHom, hesseVar]

lemma invGradedHom_irrelevant (K : Type u) [Field K] :
    (HomogeneousIdeal.irrelevant (hesseGraded K)).toIdeal ≤
      Ideal.map (invGradedHom K).toRingHom
        (HomogeneousIdeal.irrelevant (hesseGraded K)).toIdeal := by
  intro a ha
  change a ∈ HomogeneousIdeal.irrelevant (hesseGraded K) at ha
  have hinv : invRingHom K (invRingHom K a) = a := invRingHom_invol K a
  have hmem : invRingHom K a ∈ (HomogeneousIdeal.irrelevant (hesseGraded K)).toIdeal := by
    change invRingHom K a ∈ HomogeneousIdeal.irrelevant (hesseGraded K)
    rw [HomogeneousIdeal.mem_irrelevant_iff] at ha ⊢
    have hspan := hesse_irrelevant_le_span K ha
    have hmap : invRingHom K a ∈ Ideal.span (Set.range (hesseVar K)) := by
      have hle : Ideal.map (invRingHom K) (Ideal.span (Set.range (hesseVar K))) ≤
          Ideal.span (Set.range (hesseVar K)) := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        rw [invRingHom_var]
        fin_cases k
        · exact Ideal.subset_span ⟨1, rfl⟩
        · exact Ideal.subset_span ⟨0, rfl⟩
        · exact Ideal.subset_span ⟨2, rfl⟩
      exact hle (Ideal.mem_map_of_mem (invRingHom K) hspan)
    have hle_irr : Ideal.span (Set.range (hesseVar K)) ≤
        (HomogeneousIdeal.irrelevant (hesseGraded K)).toIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      change hesseVar K k ∈ HomogeneousIdeal.irrelevant (hesseGraded K)
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne (hesseGraded K) (hesseVar_mem_one K k) Nat.one_ne_zero
    exact (HomogeneousIdeal.mem_irrelevant_iff _ _).mp (hle_irr hmap)
  rw [← hinv]
  exact Ideal.mem_map_of_mem (invGradedHom K).toRingHom hmem

/-- The inversion morphism `ι : E ⟶ E` sending `[X : Y : Z] ↦ [Y : X : Z]`. -/
noncomputable def hesseInvHom (K : Type u) [Field K] : hesseCurve K ⟶ hesseCurve K :=
  Proj.map (invGradedHom K) (invGradedHom_irrelevant K)

noncomputable def awayCast {K : Type u} [Field K] {u v : HesseRing K} (h : u = v) :
    HomogeneousLocalization.Away (hesseGraded K) u ≃+*
      HomogeneousLocalization.Away (hesseGraded K) v :=
  h ▸ RingEquiv.refl _

lemma awayι_comp_invHom_of_eq {K : Type u} [Field K] {v : HesseRing K}
    (hv : v ∈ hesseGraded K 1) (j : Fin 3) (hEq : invGradedHom K (hesseVar K j) = v) :
    Proj.awayι (hesseGraded K) v hv Nat.zero_lt_one ≫ hesseInvHom K =
      Spec.map (CommRingCat.ofHom ((awayCast hEq).toRingHom.comp
        (HomogeneousLocalization.Away.map (invGradedHom K) (hesseVar K j)))) ≫
      Proj.awayι (hesseGraded K) (hesseVar K j) (hesseVar_mem_one K j) Nat.zero_lt_one := by
  subst hEq
  simpa [hesseInvHom, awayCast] using Proj.awayι_comp_map (invGradedHom K)
    (invGradedHom_irrelevant K) Nat.zero_lt_one (hesseVar K j) (hesseVar_mem_one K j)

@[simp]
lemma hesseInvHom_comp_toSpec (K : Type u) [Field K] :
    hesseInvHom K ≫ hesseToSpec K = hesseToSpec K := by
  refine (hesseCover K).openCover.hom_ext _ _ fun (i : Fin 3) ↦ ?_
  let j : Fin 3 := if i = 0 then 1 else if i = 1 then 0 else 2
  have hi_var : invGradedHom K (hesseVar K j) = hesseVar K i := by
    fin_cases i <;> simp [j, invGradedHom, invRingHom, hesseVar]
  change Proj.awayι (hesseGraded K) (hesseVar K i) (hesseVar_mem_one K i) Nat.zero_lt_one ≫
      hesseInvHom K ≫ hesseToSpec K =
    Proj.awayι (hesseGraded K) (hesseVar K i) (hesseVar_mem_one K i) Nat.zero_lt_one ≫
      hesseToSpec K
  rw [← Category.assoc, awayι_comp_invHom_of_eq (hesseVar_mem_one K i) j hi_var,
    Category.assoc, hesseAwayι_comp_toSpec, hesseAwayι_comp_toSpec,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  have hgen : ∀ (v : HesseRing K) (hEq : invGradedHom K (hesseVar K j) = v),
      ((awayCast hEq).toRingHom.comp
        (HomogeneousLocalization.Away.map (invGradedHom K) (hesseVar K j))).comp
        (awayOfBase K j) =
      (HomogeneousLocalization.fromZeroRingHom (hesseGraded K) (Submonoid.powers v)).comp
        (hesseDegZeroEquiv K).symm.toRingHom := by
    intro v hEq
    subst hEq
    ext c
    simp only [RingHom.comp_apply, awayCast, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.refl_apply, awayOfBase_apply, hesseDegZeroEquiv_symm_apply, fromZeroRingHom_apply,
      HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk]
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    simp [invGradedHom, invRingHom]
  exact hgen (hesseVar K i) hi_var

lemma hessePointInChart_comp_inv {K : Type u} [Field K] (a b c : K)
    (hcub : a ^ 3 + b ^ 3 + c ^ 3 = 0) (hc : c ≠ 0) :
    hessePointInChart (2 : Fin 3) a b c hcub (by simpa using hc) ≫ hesseInvHom K =
      hessePointInChart (2 : Fin 3) b a c (by linear_combination hcub) (by simpa using hc) := by
  have h2 : invGradedHom K (hesseVar K 2) = hesseVar K 2 := by
    simp [invGradedHom, invRingHom, hesseVar]
  dsimp only [hessePointInChart]
  rw [Category.assoc, awayι_comp_invHom_of_eq (hesseVar_mem_one K 2) 2 h2,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  -- Prove the ring hom equality for generalized `v` with `invGradedHom (hesseVar 2) = v`
  have hgen : ∀ (v : HesseRing K) (hEq : invGradedHom K (hesseVar K 2) = v)
      (ev : HomogeneousLocalization.Away (hesseGraded K) v →+* K),
      (∀ z, ev z = (IsLocalization.Away.lift (x := v) (g := evalHesse a b c hcub)
        (by
          have hv : v = hesseVar K 2 := hEq.symm.trans h2
          rw [hv, evalHesse_var]
          exact isUnit_iff_ne_zero.mpr (by simpa using hc))).comp
        (algebraMap (HomogeneousLocalization.Away (hesseGraded K) v)
          (Localization.Away v)) z) →
      ev.comp ((awayCast hEq).toRingHom.comp
        (HomogeneousLocalization.Away.map (invGradedHom K) (hesseVar K 2))) =
      evalAway (2 : Fin 3) b a c (by linear_combination hcub) (by simpa using hc) := by
    intro v hEq ev hev
    subst hEq
    ext z
    obtain ⟨⟨d, num, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    have hden_eq : hesseVar K 2 ^ n = den := hn
    subst hden_eq
    rw [RingHom.comp_apply, RingHom.comp_apply, evalAway_mk]
    simp only [awayCast, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.refl_apply, hev, RingHom.comp_apply,
      HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.map,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    have hcomp_ev : (evalHesse a b c hcub).comp (invRingHom K) =
        evalHesse b a c (by linear_combination hcub) := by
      refine RingHom.ext fun p ↦ ?_
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
      induction q using MvPolynomial.induction_on with
      | C r => simp [evalHesse, invRingHom]
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
      | mul_X p₁ k hp₁ =>
        rw [map_mul, map_mul, map_mul, hp₁]
        congr 1
        fin_cases k <;> simp [evalHesse, invRingHom, hesseVar]
    have hnum : evalHesse a b c hcub (invGradedHom K num.1) =
        evalHesse b a c (by linear_combination hcub) num.1 :=
      congr_arg (fun f ↦ f num.1) hcomp_ev
    have hdenv : evalHesse a b c hcub (invGradedHom K (hesseVar K 2 ^ n)) = c ^ n := by
      rw [map_pow]
      have hv2 : invGradedHom K (hesseVar K 2) = hesseVar K 2 := by
        simp [invGradedHom, invRingHom, hesseVar]
      rw [hv2, map_pow, evalHesse_var]; rfl
    rw [hnum, hdenv]
    simp only [Matrix.cons_val]
    field_simp [pow_ne_zero n hc]
  exact congrArg CommRingCat.ofHom
    (hgen (hesseVar K 2) h2 (evalAway (2 : Fin 3) a b c hcub (by simpa using hc)) (fun _ ↦ rfl))

/-! ### Complete 2-formula addition morphism `hesseMul : GX ⊗ GX ⟶ GX` -/

/-- Canonical `K`-algebra structure on the standard chart ring `(HesseRing K)_{x_i, 0}`. -/
noncomputable instance hesseAwayAlgebra (K : Type u) [Field K] (i : Fin 3) :
    Algebra K (HomogeneousLocalization.Away (hesseGraded K) (hesseVar K i)) :=
  (awayOfBase K i).toAlgebra

noncomputable abbrev HesseBase : Scheme.{u} := Spec (.of BaseField.{u})

noncomputable abbrev hesseGX : Over HesseBase.{u} :=
  Over.mk (hesseToSpec BaseField.{u})

instance : IsProper hesseGX.{u}.hom := inferInstanceAs (IsProper (hesseToSpec BaseField.{u}))

instance : AlgebraicGeometry.IsIntegral hesseGX.{u}.left :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral (hesseCurve BaseField.{u}))

instance : AlgebraicGeometry.IsReduced hesseGX.{u}.left :=
  inferInstanceAs (AlgebraicGeometry.IsReduced (hesseCurve BaseField.{u}))

instance : IrreducibleSpace hesseGX.{u}.left :=
  inferInstanceAs (IrreducibleSpace (hesseCurve BaseField.{u}))

instance : LocallyOfFiniteType (hesseToSpec BaseField.{u}) := inferInstance

instance : IsLocallyNoetherian (hesseCurve BaseField.{u}) :=
  LocallyOfFiniteType.isLocallyNoetherian (hesseToSpec BaseField.{u})

instance : AlgebraicGeometry.IsIntegral (hesseGX.{u} ⊗ hesseGX.{u}).left := by
  change AlgebraicGeometry.IsIntegral
    (Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}))
  infer_instance

instance : IsLocallyNoetherian (hesseGX.{u} ⊗ hesseGX.{u}).left := by
  change IsLocallyNoetherian
    (Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}))
  exact LocallyOfFiniteType.isLocallyNoetherian
    (Limits.pullback.fst (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}))

instance : AlgebraicGeometry.IsIntegral ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).left := by
  change AlgebraicGeometry.IsIntegral
    (Limits.pullback (hesseGX.{u} ⊗ hesseGX.{u}).hom (hesseToSpec BaseField.{u}))
  infer_instance

/-- The coordinate ring of the product affine chart `D₊(x_i) ×_K D₊(x_j)`. -/
noncomputable abbrev MulRing (i j : Fin 3) : Type u :=
  TensorProduct BaseField.{u}
    (HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i))
    (HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j))

/-- Normalized coordinates of the first factor on `D₊(x_i) ×_K D₊(x_j)`. -/
noncomputable def mulCoord1 (i j k : Fin 3) : MulRing.{u} i j :=
  (awayCoord BaseField.{u} i k) ⊗ₜ[BaseField.{u}] 1

/-- Normalized coordinates of the second factor on `D₊(x_i) ×_K D₊(x_j)`. -/
noncomputable def mulCoord2 (i j k : Fin 3) : MulRing.{u} i j :=
  1 ⊗ₜ[BaseField.{u}] (awayCoord BaseField.{u} j k)

lemma mulCoord1_cubic (i j : Fin 3) :
    mulCoord1.{u} i j 0 ^ 3 + mulCoord1.{u} i j 1 ^ 3 + mulCoord1.{u} i j 2 ^ 3 = 0 := by
  let f := Algebra.TensorProduct.includeLeftRingHom (R := BaseField.{u})
    (A := HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i))
    (B := HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j))
  have h := congr_arg f (awayCoord_cubic BaseField.{u} i)
  simpa only [map_add, map_pow, map_zero, f, mulCoord1,
    Algebra.TensorProduct.includeLeftRingHom_apply] using h

lemma mulCoord2_cubic (i j : Fin 3) :
    mulCoord2.{u} i j 0 ^ 3 + mulCoord2.{u} i j 1 ^ 3 + mulCoord2.{u} i j 2 ^ 3 = 0 := by
  let f := (Algebra.TensorProduct.includeRight (R := BaseField.{u})
    (A := HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i))
    (B := HomogeneousLocalization.Away (hesseGraded BaseField.{u})
      (hesseVar BaseField.{u} j))).toRingHom
  have h := congr_arg f (awayCoord_cubic BaseField.{u} j)
  simpa only [map_add, map_pow, map_zero, f, mulCoord2, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply] using h

lemma mulCoord1_self (i j : Fin 3) : mulCoord1.{u} i j i = 1 := by
  simp only [mulCoord1, awayCoord_self]; rfl

lemma mulCoord2_self (i j : Fin 3) : mulCoord2.{u} i j j = 1 := by
  simp only [mulCoord2, awayCoord_self]; rfl

/-- The two addition formula homomorphisms `φ₀` (`A₁`) and `φ₁` (`A₂`) into `MulRing i j`. -/
noncomputable def mulPhi (i j : Fin 3) (m : Fin 2) : HesseRing BaseField.{u} →+* MulRing.{u} i j :=
  let t :=
    if m = 0 then
      hesseA1 (mulCoord1 i j 0) (mulCoord1 i j 1) (mulCoord1 i j 2)
        (mulCoord2 i j 0) (mulCoord2 i j 1) (mulCoord2 i j 2)
    else
      hesseA2 (mulCoord1 i j 0) (mulCoord1 i j 1) (mulCoord1 i j 2)
        (mulCoord2 i j 0) (mulCoord2 i j 1) (mulCoord2 i j 2)
  Ideal.Quotient.lift (hesseIdeal BaseField.{u})
    (MvPolynomial.eval₂Hom (algebraMap BaseField.{u} (MulRing.{u} i j)) ![t.1, t.2.1, t.2.2])
    (fun p hp ↦ by
      rw [hesseIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom (algebraMap BaseField.{u} (MulRing.{u} i j))
          ![t.1, t.2.1, t.2.2] (hesseCubic BaseField.{u}) = 0 := by
        simp only [hesseCubic, map_add, map_pow, eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        by_cases hm : m = 0
        · simp only [t, hm, ↓reduceIte]
          exact hesseA1_on_curve (mulCoord1_cubic i j) (mulCoord2_cubic i j)
        · simp only [t, hm, ↓reduceIte]
          exact hesseA2_on_curve (mulCoord1_cubic i j) (mulCoord2_cubic i j)
      rw [h0, zero_mul])

/-- The 6 coordinate entries `a_{m, c}` on `D₊(x_i) ×_K D₊(x_j)`. -/
noncomputable def mulEntry (i j : Fin 3) (mc : Fin 2 × Fin 3) : MulRing.{u} i j :=
  mulPhi i j mc.1 (hesseVar BaseField.{u} mc.2)

@[simp]
lemma mulEntry_eq (i j : Fin 3) (m : Fin 2) (c : Fin 3) :
    mulEntry.{u} i j (m, c) =
      let t :=
        if m = 0 then
          hesseA1 (mulCoord1.{u} i j 0) (mulCoord1.{u} i j 1) (mulCoord1.{u} i j 2)
            (mulCoord2.{u} i j 0) (mulCoord2.{u} i j 1) (mulCoord2.{u} i j 2)
        else
          hesseA2 (mulCoord1.{u} i j 0) (mulCoord1.{u} i j 1) (mulCoord1.{u} i j 2)
            (mulCoord2.{u} i j 0) (mulCoord2.{u} i j 1) (mulCoord2.{u} i j 2)
      ![t.1, t.2.1, t.2.2] c := by
  dsimp only [mulEntry, mulPhi, hesseVar, hesseMk]
  rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']

lemma or3_ne_zero_of_vec3_ne_zero {α : Type*} [Zero α] {a b c : α} {k : Fin 3}
    (h : ![a, b, c] k ≠ 0) : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  fin_cases k <;> simp_all

/-- The 6 basic opens `D(a_{m, c})` cover `D₊(x_i) ×_K D₊(x_j)`. -/
lemma mulEntry_span_eq_top (i j : Fin 3) :
    Ideal.span (Set.range (mulEntry.{u} i j)) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
  let F := MulRing.{u} i j ⧸ 𝔪
  let π : MulRing.{u} i j →+* F := Ideal.Quotient.mk 𝔪
  let : Field F := Ideal.Quotient.field 𝔪
  have hchar : CharZero F := by
    let ιK : BaseField.{u} →+* F := π.comp (algebraMap BaseField.{u} (MulRing.{u} i j))
    exact ⟨fun a b h ↦ Nat.cast_injective (R := BaseField.{u})
      (ιK.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  have hzero : ∀ m : Fin 2, ∀ c : Fin 3, π (mulEntry i j (m, c)) = 0 := fun m c ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨(m, c), rfl⟩))
  have h1 : (π (mulCoord1 i j 0)) ^ 3 + (π (mulCoord1 i j 1)) ^ 3 +
      (π (mulCoord1 i j 2)) ^ 3 = 0 := by
    have h := congr_arg π (mulCoord1_cubic i j)
    simpa only [map_add, map_pow, map_zero] using h
  have h2 : (π (mulCoord2 i j 0)) ^ 3 + (π (mulCoord2 i j 1)) ^ 3 +
      (π (mulCoord2 i j 2)) ^ 3 = 0 := by
    have h := congr_arg π (mulCoord2_cubic i j)
    simpa only [map_add, map_pow, map_zero] using h
  have hn1 : π (mulCoord1.{u} i j 0) ≠ 0 ∨ π (mulCoord1.{u} i j 1) ≠ 0 ∨
      π (mulCoord1.{u} i j 2) ≠ 0 :=
    or3_ne_zero_of_vec3_ne_zero (k := i) (by
      rw [vec3_apply_eq (fun k ↦ π (mulCoord1.{u} i j k)) i, mulCoord1_self, map_one]
      exact one_ne_zero)
  have hn2 : π (mulCoord2.{u} i j 0) ≠ 0 ∨ π (mulCoord2.{u} i j 1) ≠ 0 ∨
      π (mulCoord2.{u} i j 2) ≠ 0 :=
    or3_ne_zero_of_vec3_ne_zero (k := j) (by
      rw [vec3_apply_eq (fun k ↦ π (mulCoord2.{u} i j k)) j, mulCoord2_self, map_one]
      exact one_ne_zero)
  have ha1 : hesseA1 (π (mulCoord1 i j 0)) (π (mulCoord1 i j 1)) (π (mulCoord1 i j 2))
      (π (mulCoord2 i j 0)) (π (mulCoord2 i j 1)) (π (mulCoord2 i j 2)) = (0, 0, 0) := by
    have e0 := hzero 0 0; have e1 := hzero 0 1; have e2 := hzero 0 2
    simp only [mulEntry_eq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hesseA1, map_sub, map_mul, map_pow] at e0 e1 e2
    exact Prod.ext e0 (Prod.ext e1 e2)
  have ha2 : hesseA2 (π (mulCoord1 i j 0)) (π (mulCoord1 i j 1)) (π (mulCoord1 i j 2))
      (π (mulCoord2 i j 0)) (π (mulCoord2 i j 1)) (π (mulCoord2 i j 2)) = (0, 0, 0) := by
    have e0 := hzero 1 0; have e1 := hzero 1 1; have e2 := hzero 1 2
    simp only [mulEntry_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hesseA2, hesseA1,
      map_sub, map_mul, map_pow] at e0 e1 e2
    exact Prod.ext e0 (Prod.ext e1 e2)
  exact hesseA1_A2_not_both_zero hn1 hn2 h1 h2 ha1 ha2

/-- The open immersion `Spec (MulRing i j) ⟶ E ×_K E`. -/
noncomputable def mulChartImm (i j : Fin 3) :
    Spec (.of (MulRing.{u} i j)) ⟶
      Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) :=
  (pullbackSpecIso BaseField.{u}
      (HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i))
      (HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j))).inv ≫
    Limits.pullback.map _ _ (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u})
      (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i)
        (hesseVar_mem_one BaseField.{u} i) Nat.zero_lt_one)
      (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j)
        (hesseVar_mem_one BaseField.{u} j) Nat.zero_lt_one)
      (𝟙 _)
      (by rw [Category.comp_id]; exact (hesseAwayι_comp_toSpec BaseField.{u} i).symm)
      (by rw [Category.comp_id]; exact (hesseAwayι_comp_toSpec BaseField.{u} j).symm)

instance (i j : Fin 3) : IsOpenImmersion (mulChartImm.{u} i j) := by
  unfold mulChartImm
  infer_instance

@[simp]
lemma mulChartImm_fst (i j : Fin 3) :
    mulChartImm.{u} i j ≫
        Limits.pullback.fst (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i)
          (hesseVar_mem_one BaseField.{u} i) Nat.zero_lt_one := by
  dsimp only [mulChartImm, Limits.pullback.map]
  rw [Category.assoc, Limits.pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]

@[simp]
lemma mulChartImm_fst_assoc (i j : Fin 3) {Z : Scheme.{u}} (h : hesseCurve BaseField.{u} ⟶ Z) :
    mulChartImm.{u} i j ≫
        Limits.pullback.fst (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) ≫ h =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i)
          (hesseVar_mem_one BaseField.{u} i) Nat.zero_lt_one ≫ h := by
  rw [← Category.assoc, mulChartImm_fst, Category.assoc]

@[simp]
lemma mulChartImm_snd (i j : Fin 3) :
    mulChartImm.{u} i j ≫
        Limits.pullback.snd (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
        Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j)
          (hesseVar_mem_one BaseField.{u} j) Nat.zero_lt_one := by
  dsimp only [mulChartImm, Limits.pullback.map]
  rw [Category.assoc, Limits.pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

/-- The 54 affine charts `Spec (Localization.Away (mulEntry i j (m, c))) ⟶ E ×_K E`. -/
noncomputable def hesseMulCoverHom (idx : Fin 3 × Fin 3 × Fin 2 × Fin 3) :
    Spec (.of (Localization.Away (mulEntry.{u} idx.1 idx.2.1 idx.2.2))) ⟶
      Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MulRing.{u} idx.1 idx.2.1)
    (Localization.Away (mulEntry.{u} idx.1 idx.2.1 idx.2.2)))) ≫
  mulChartImm.{u} idx.1 idx.2.1

instance (idx : Fin 3 × Fin 3 × Fin 2 × Fin 3) : IsOpenImmersion (hesseMulCoverHom.{u} idx) := by
  unfold hesseMulCoverHom
  infer_instance

lemma hesseMulCover_exists
    (x : ↥(Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}))) :
    ∃ idx : Fin 3 × Fin 3 × Fin 2 × Fin 3, x ∈ Set.range (hesseMulCoverHom.{u} idx) := by
  let 𝒰₂ := Scheme.Pullback.openCoverOfLeftRight
    (hesseCover BaseField.{u}).openCover (hesseCover BaseField.{u}).openCover
    (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u})
  obtain ⟨⟨(i : Fin 3), (j : Fin 3)⟩, y, hy⟩ := 𝒰₂.exists_eq x
  let e : 𝒰₂.X (i, j) ≅ Spec (.of (MulRing.{u} i j)) :=
    (Limits.pullback.congrHom
        (hesseAwayι_comp_toSpec BaseField.{u} i)
        (hesseAwayι_comp_toSpec BaseField.{u} j)) ≪≫
      pullbackSpecIso BaseField.{u}
        (HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i))
        (HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j))
  have hfac : e.hom ≫ mulChartImm.{u} i j = 𝒰₂.f (i, j) := by
    dsimp only [e, mulChartImm, Iso.trans]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    have hU_fst : 𝒰₂.f (i, j) ≫
        Limits.pullback.fst (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) =
        Limits.pullback.fst _ _ ≫ (hesseCover BaseField.{u}).openCover.f i :=
      Limits.pullback.lift_fst _ _ _
    have hU_snd : 𝒰₂.f (i, j) ≫
        Limits.pullback.snd (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) =
        Limits.pullback.snd _ _ ≫ (hesseCover BaseField.{u}).openCover.f j :=
      Limits.pullback.lift_snd _ _ _
    have hC_fst : (Limits.pullback.congrHom (hesseAwayι_comp_toSpec BaseField.{u} i)
          (hesseAwayι_comp_toSpec BaseField.{u} j)).hom ≫
          Limits.pullback.fst
            (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
              (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
                (hesseVar BaseField.{u} i)))))
            (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
              (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
                (hesseVar BaseField.{u} j))))) =
          Limits.pullback.fst _ _ :=
      (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have hC_snd : (Limits.pullback.congrHom (hesseAwayι_comp_toSpec BaseField.{u} i)
          (hesseAwayι_comp_toSpec BaseField.{u} j)).hom ≫
          Limits.pullback.snd
            (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
              (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
                (hesseVar BaseField.{u} i)))))
            (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
              (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
                (hesseVar BaseField.{u} j))))) =
          Limits.pullback.snd _ _ :=
      (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hM_fst : Limits.pullback.map
          (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
            (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
              (hesseVar BaseField.{u} i)))))
          (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
            (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
              (hesseVar BaseField.{u} j)))))
          (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u})
          (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i)
            (hesseVar_mem_one BaseField.{u} i) Nat.zero_lt_one)
          (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j)
            (hesseVar_mem_one BaseField.{u} j) Nat.zero_lt_one)
          (𝟙 _) (by rw [Category.comp_id]; exact (hesseAwayι_comp_toSpec BaseField.{u} i).symm)
          (by rw [Category.comp_id]; exact (hesseAwayι_comp_toSpec BaseField.{u} j).symm) ≫
          Limits.pullback.fst (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) =
        Limits.pullback.fst _ _ ≫
          Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i)
            (hesseVar_mem_one BaseField.{u} i) Nat.zero_lt_one :=
      Limits.pullback.lift_fst _ _ _
    have hM_snd : Limits.pullback.map
          (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
            (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
              (hesseVar BaseField.{u} i)))))
          (Spec.map (CommRingCat.ofHom (algebraMap BaseField.{u}
            (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
              (hesseVar BaseField.{u} j)))))
          (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u})
          (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i)
            (hesseVar_mem_one BaseField.{u} i) Nat.zero_lt_one)
          (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j)
            (hesseVar_mem_one BaseField.{u} j) Nat.zero_lt_one)
          (𝟙 _) (by rw [Category.comp_id]; exact (hesseAwayι_comp_toSpec BaseField.{u} i).symm)
          (by rw [Category.comp_id]; exact (hesseAwayι_comp_toSpec BaseField.{u} j).symm) ≫
          Limits.pullback.snd (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) =
        Limits.pullback.snd _ _ ≫
          Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j)
            (hesseVar_mem_one BaseField.{u} j) Nat.zero_lt_one :=
      Limits.pullback.lift_snd _ _ _
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hM_fst, ← Category.assoc]
      exact (congrArg (· ≫ _) hC_fst).trans hU_fst.symm
    · rw [Category.assoc, hM_snd, ← Category.assoc]
      exact (congrArg (· ≫ _) hC_snd).trans hU_snd.symm
  have hy' : mulChartImm i j (e.hom y) = x := by
    simpa [← Scheme.Hom.comp_apply, hfac] using hy
  let 𝒱 := Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (MulRing.{u} i j))
    (mulEntry i j) (mulEntry_span_eq_top i j)
  obtain ⟨mc, z, hz⟩ := 𝒱.openCover.exists_eq (e.hom y)
  refine ⟨(i, j, mc), z, ?_⟩
  change (𝒱.openCover.f mc ≫ mulChartImm i j) z = x
  rw [Scheme.Hom.comp_apply, hz, hy']

/-- The 54-chart affine open cover of `E ×_K E` indexed by `(i, j, m, c)`. -/
noncomputable def hesseMulCover :
    (Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u})).AffineOpenCover where
  I₀ := Fin 3 × Fin 3 × Fin 2 × Fin 3
  X idx := .of (Localization.Away (mulEntry.{u} idx.1 idx.2.1 idx.2.2))
  f := hesseMulCoverHom.{u}
  idx x := (hesseMulCover_exists.{u} x).choose
  covers x := (hesseMulCover_exists.{u} x).choose_spec

/-- Ring hom `Away (hesseVar c) →+* Localization.Away (mulEntry i j (m, c))` on patch
`(i,j,m,c)`. -/
noncomputable def mulPieceRingHom (i j : Fin 3) (m : Fin 2) (c : Fin 3) :
    HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} c) →+*
      Localization.Away (mulEntry.{u} i j (m, c)) :=
  let g : HesseRing BaseField.{u} →+* Localization.Away (mulEntry.{u} i j (m, c)) :=
    (algebraMap (MulRing.{u} i j) (Localization.Away (mulEntry.{u} i j (m, c)))).comp
      (mulPhi.{u} i j m)
  have hu : IsUnit (g (hesseVar BaseField.{u} c)) :=
    IsLocalization.Away.algebraMap_isUnit (mulEntry.{u} i j (m, c))
  (IsLocalization.Away.lift (S := Localization.Away (hesseVar BaseField.{u} c))
      (x := hesseVar BaseField.{u} c) (g := g) hu).comp
    (algebraMap (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
      (hesseVar BaseField.{u} c)) (Localization.Away (hesseVar BaseField.{u} c)))

lemma mulPieceRingHom_mk (i j : Fin 3) (m : Fin 2) (c : Fin 3)
    (d n : ℕ) (num : hesseGraded BaseField.{u} d)
    (hden : hesseVar BaseField.{u} c ^ n ∈ hesseGraded BaseField.{u} d) :
    mulPieceRingHom.{u} i j m c
        (HomogeneousLocalization.mk ⟨d, num, ⟨hesseVar BaseField.{u} c ^ n, hden⟩, ⟨n, rfl⟩⟩) =
      IsLocalization.mk' (M := Submonoid.powers (mulEntry.{u} i j (m, c)))
        (Localization.Away (mulEntry.{u} i j (m, c)))
        (mulPhi.{u} i j m num.1)
        ⟨mulEntry.{u} i j (m, c) ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩ := by
  let S := Localization.Away (mulEntry.{u} i j (m, c))
  let g : HesseRing BaseField.{u} →+* S :=
    (algebraMap (MulRing.{u} i j) S).comp (mulPhi.{u} i j m)
  have hu : IsUnit (g (hesseVar BaseField.{u} c)) :=
    IsLocalization.Away.algebraMap_isUnit (mulEntry.{u} i j (m, c))
  have hden_eq : g (hesseVar BaseField.{u} c ^ n) =
      algebraMap (MulRing.{u} i j) S (mulEntry.{u} i j (m, c) ^ n) := by
    simp only [g, RingHom.comp_apply, map_pow]; rfl
  have hunit : IsUnit (algebraMap (MulRing.{u} i j) S (mulEntry.{u} i j (m, c) ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (mulEntry.{u} i j (m, c))).pow n
  apply hunit.mul_left_cancel
  rw [IsLocalization.mk'_spec' (M := Submonoid.powers (mulEntry.{u} i j (m, c))) S
    (mulPhi.{u} i j m num.1)
    ⟨mulEntry.{u} i j (m, c) ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩]
  rw [← hden_eq]
  change g (hesseVar BaseField.{u} c ^ n) *
      IsLocalization.Away.lift (S := Localization.Away (hesseVar BaseField.{u} c))
        (x := hesseVar BaseField.{u} c) (g := g) hu
        (Localization.mk num.1 ⟨hesseVar BaseField.{u} c ^ n, ⟨n, rfl⟩⟩) = g num.1
  rw [Localization.mk_eq_mk',
    ← IsLocalization.Away.lift_eq (S := Localization.Away (hesseVar BaseField.{u} c))
      (x := hesseVar BaseField.{u} c) (g := g) hu (hesseVar BaseField.{u} c ^ n), ← map_mul]
  have hspec := IsLocalization.mk'_spec' (M := Submonoid.powers (hesseVar BaseField.{u} c))
    (Localization.Away (hesseVar BaseField.{u} c))
    num.1 ⟨hesseVar BaseField.{u} c ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩
  rw [hspec, IsLocalization.Away.lift_eq (S := Localization.Away (hesseVar BaseField.{u} c))
    (x := hesseVar BaseField.{u} c) (g := g) hu]

lemma spec_comp_apply {X Y : Scheme.{u}} (f : Spec (.of BaseField.{u}) ⟶ X) (g : X ⟶ Y)
    (x : PrimeSpectrum BaseField.{u}) : (f ≫ g) x = g (f x) :=
  Scheme.Hom.comp_apply f g x

/-- Local addition morphism on patch `(i, j, m, c)` into `E`. -/
noncomputable def mulPieceHom (idx : Fin 3 × Fin 3 × Fin 2 × Fin 3) :
    Spec (.of (Localization.Away (mulEntry.{u} idx.1 idx.2.1 idx.2.2))) ⟶
      hesseCurve BaseField.{u} :=
  Spec.map (CommRingCat.ofHom (mulPieceRingHom.{u} idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) ≫
    Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} idx.2.2.2)
      (hesseVar_mem_one BaseField.{u} idx.2.2.2) Nat.zero_lt_one

lemma mulPieceHom_comp_toSpec (idx : Fin 3 × Fin 3 × Fin 2 × Fin 3) :
    mulPieceHom.{u} idx ≫ hesseToSpec BaseField.{u} =
      hesseMulCoverHom.{u} idx ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom := by
  rw [mulPieceHom, Category.assoc, hesseAwayι_comp_toSpec, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hright : hesseMulCoverHom.{u} idx ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (MulRing.{u} idx.1 idx.2.1)
          (Localization.Away (mulEntry.{u} idx.1 idx.2.1 idx.2.2))).comp
          (algebraMap BaseField.{u} (MulRing.{u} idx.1 idx.2.1)))) := by
    change (Spec.map _ ≫ mulChartImm.{u} idx.1 idx.2.1) ≫
        Limits.pullback.fst (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) ≫
        hesseToSpec BaseField.{u} = _
    rw [Category.assoc, mulChartImm_fst_assoc, hesseAwayι_comp_toSpec, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rw [hright]
  congr 2
  ext r
  simp only [RingHom.coe_comp, Function.comp_apply, mulPieceRingHom, awayOfBase,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.fromZeroRingHom]
  change IsLocalization.Away.lift _ _ (Localization.mk (hesseMk BaseField.{u} (C r)) 1) = _
  dsimp only [IsLocalization.Away.lift]
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.lift_eq]
  simp [mulPhi]

lemma map_mulEntry {i j : Fin 3} (m : Fin 2) (c : Fin 3)
    (ρ : MulRing.{u} i j →+* BaseField.{u}) :
    let x₁ := ρ (mulCoord1.{u} i j 0)
    let y₁ := ρ (mulCoord1.{u} i j 1)
    let z₁ := ρ (mulCoord1.{u} i j 2)
    let x₂ := ρ (mulCoord2.{u} i j 0)
    let y₂ := ρ (mulCoord2.{u} i j 1)
    let z₂ := ρ (mulCoord2.{u} i j 2)
    let t := if m = 0 then hesseA1 x₁ y₁ z₁ x₂ y₂ z₂ else hesseA2 x₁ y₁ z₁ x₂ y₂ z₂
    ρ (mulEntry.{u} i j (m, c)) = ![t.1, t.2.1, t.2.2] c := by
  intro x₁ y₁ z₁ x₂ y₂ z₂ t
  rw [mulEntry_eq]
  dsimp only [t, x₁, y₁, z₁, x₂, y₂, z₂]
  by_cases hm : m = 0
  · subst hm
    fin_cases c <;>
      simp [hesseA1]
  · fin_cases c <;>
      simp [hm, hesseA2, hesseA1]

lemma mulPhi_comp_eq_evalHesse {i j : Fin 3} {m : Fin 2}
    (ρ : MulRing.{u} i j →+* BaseField.{u})
    (hρK : ρ.comp (algebraMap BaseField.{u} (MulRing.{u} i j)) = RingHom.id _)
    {t₁ t₂ t₃ : BaseField.{u}} (ht : t₁ ^ 3 + t₂ ^ 3 + t₃ ^ 3 = 0)
    (ht_eq : ∀ k : Fin 3, ρ (mulEntry.{u} i j (m, k)) = ![t₁, t₂, t₃] k) :
    ρ.comp (mulPhi.{u} i j m) = evalHesse t₁ t₂ t₃ ht := by
  refine RingHom.ext fun p ↦ ?_
  obtain ⟨q', rfl⟩ := Ideal.Quotient.mk_surjective p
  induction q' using MvPolynomial.induction_on with
  | C r =>
    have hr := congr_arg (fun f : BaseField.{u} →+* BaseField.{u} ↦ f r) hρK
    simpa [mulPhi, evalHesse] using hr
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
  | mul_X p₁ k hp₁ =>
    rw [map_mul, map_mul, map_mul, hp₁]
    congr 1
    change ρ (mulEntry.{u} i j (m, k)) = evalHesse t₁ t₂ t₃ ht (hesseVar BaseField.{u} k)
    rw [ht_eq k, evalHesse_var]

lemma mulPieceRingHom_comp_eval {i j : Fin 3} {m : Fin 2} {c : Fin 3}
    (χ : Localization.Away (mulEntry.{u} i j (m, c)) →+* BaseField.{u})
    (hρK : (χ.comp (algebraMap (MulRing.{u} i j) _)).comp
      (algebraMap BaseField.{u} (MulRing.{u} i j)) = RingHom.id _)
    {t₁ t₂ t₃ : BaseField.{u}} (ht : t₁ ^ 3 + t₂ ^ 3 + t₃ ^ 3 = 0)
    (hc : ![t₁, t₂, t₃] c ≠ 0)
    (ht_eq : ∀ k : Fin 3,
      (χ.comp (algebraMap (MulRing.{u} i j) _)) (mulEntry.{u} i j (m, k)) = ![t₁, t₂, t₃] k) :
    χ.comp (mulPieceRingHom.{u} i j m c) = evalAway c t₁ t₂ t₃ ht hc := by
  let ρ : MulRing.{u} i j →+* BaseField.{u} := χ.comp (algebraMap (MulRing.{u} i j) _)
  have hρphi : ρ.comp (mulPhi.{u} i j m) = evalHesse t₁ t₂ t₃ ht :=
    mulPhi_comp_eq_evalHesse.{u} ρ hρK ht ht_eq
  ext z
  obtain ⟨⟨d, num, ⟨den, hden⟩, ⟨n, hn⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  have hden_eq : hesseVar BaseField.{u} c ^ n = den := hn
  subst hden_eq
  rw [RingHom.comp_apply, evalAway_mk, mulPieceRingHom_mk]
  have hnum : ρ (mulPhi.{u} i j m num.1) = evalHesse t₁ t₂ t₃ ht num.1 :=
    congr_arg (fun f ↦ f num.1) hρphi
  have hunit : IsUnit (ρ (mulEntry.{u} i j (m, c)) ^ n) :=
    (isUnit_iff_ne_zero.mpr (by rw [ht_eq c]; exact hc)).pow n
  apply hunit.mul_left_cancel
  have hspec := congr_arg χ (IsLocalization.mk'_spec'
    (M := Submonoid.powers (mulEntry.{u} i j (m, c)))
    (Localization.Away (mulEntry.{u} i j (m, c)))
    (mulPhi.{u} i j m num.1)
    ⟨mulEntry.{u} i j (m, c) ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul] at hspec
  have hden_val : χ (algebraMap (MulRing.{u} i j) _ (mulEntry.{u} i j (m, c) ^ n)) =
      ρ (mulEntry.{u} i j (m, c)) ^ n := by
    rw [map_pow, map_pow]; rfl
  rw [hden_val] at hspec
  rw [hspec]
  change ρ (mulPhi.{u} i j m num.1) = _
  rw [hnum, ht_eq c]
  field_simp [pow_ne_zero n hc]

/-- Evaluating `mulPieceHom (i, j, m, c)` on any `K`-point `q` of patch `(i, j, m, c)`. -/
lemma mulPieceHom_eval_point (i j : Fin 3) (m : Fin 2) (c : Fin 3)
    (q : Spec (.of BaseField.{u}) ⟶
      Spec (.of (Localization.Away (mulEntry.{u} i j (m, c)))))
    (hq : q ≫ hesseMulCoverHom.{u} (i, j, m, c) ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom = 𝟙 _) :
    let χ : Localization.Away (mulEntry.{u} i j (m, c)) →+* BaseField.{u} :=
      (Spec.preimage q).hom
    let ρ : MulRing.{u} i j →+* BaseField.{u} :=
      χ.comp (algebraMap (MulRing.{u} i j) (Localization.Away (mulEntry.{u} i j (m, c))))
    let x₁ := ρ (mulCoord1.{u} i j 0)
    let y₁ := ρ (mulCoord1.{u} i j 1)
    let z₁ := ρ (mulCoord1.{u} i j 2)
    let x₂ := ρ (mulCoord2.{u} i j 0)
    let y₂ := ρ (mulCoord2.{u} i j 1)
    let z₂ := ρ (mulCoord2.{u} i j 2)
    let t := if m = 0 then hesseA1 x₁ y₁ z₁ x₂ y₂ z₂ else hesseA2 x₁ y₁ z₁ x₂ y₂ z₂
    have h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0 := by
      have h := congr_arg ρ (mulCoord1_cubic.{u} i j)
      simpa only [map_add, map_pow, map_zero] using h
    have h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0 := by
      have h := congr_arg ρ (mulCoord2_cubic.{u} i j)
      simpa only [map_add, map_pow, map_zero] using h
    have ht : t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = 0 := by
      by_cases hm : m = 0
      · simp only [t, hm, ↓reduceIte]; exact hesseA1_on_curve h₁ h₂
      · simp only [t, hm, ↓reduceIte]; exact hesseA2_on_curve h₁ h₂
    have hi₁ : ![x₁, y₁, z₁] i ≠ 0 := by
      rw [vec3_apply_eq (fun k ↦ ρ (mulCoord1.{u} i j k)) i, mulCoord1_self, map_one]
      exact one_ne_zero
    have hi₂ : ![x₂, y₂, z₂] j ≠ 0 := by
      rw [vec3_apply_eq (fun k ↦ ρ (mulCoord2.{u} i j k)) j, mulCoord2_self, map_one]
      exact one_ne_zero
    have hc : ![t.1, t.2.1, t.2.2] c ≠ 0 := by
      have hu : IsUnit (ρ (mulEntry.{u} i j (m, c))) :=
        (IsLocalization.Away.algebraMap_isUnit _).map χ
      rw [map_mulEntry m c ρ] at hu
      exact hu.ne_zero
    (q ≫ hesseMulCoverHom.{u} (i, j, m, c) ≫ Limits.pullback.fst _ _ =
        hessePointInChart i x₁ y₁ z₁ h₁ hi₁) ∧
    (q ≫ hesseMulCoverHom.{u} (i, j, m, c) ≫ Limits.pullback.snd _ _ =
        hessePointInChart j x₂ y₂ z₂ h₂ hi₂) ∧
    (q ≫ mulPieceHom.{u} (i, j, m, c) = hessePointInChart c t.1 t.2.1 t.2.2 ht hc) := by
  intro χ ρ x₁ y₁ z₁ x₂ y₂ z₂ t h₁ h₂ ht hi₁ hi₂ hc
  have hq_spec : q = Spec.map (CommRingCat.ofHom χ) := (Spec.map_preimage q).symm
  have hρK : ρ.comp (algebraMap BaseField.{u} (MulRing.{u} i j)) = RingHom.id _ := by
    have h1 : q ≫ hesseMulCoverHom.{u} (i, j, m, c) ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom =
        Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap BaseField.{u} (MulRing.{u} i j)))) := by
      rw [hq_spec]
      change Spec.map (CommRingCat.ofHom χ) ≫ (Spec.map _ ≫ mulChartImm.{u} i j) ≫
          Limits.pullback.fst _ _ ≫ hesseToSpec BaseField.{u} = _
      rw [Category.assoc, mulChartImm_fst_assoc, hesseAwayι_comp_toSpec,
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rw [hq] at h1
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h1.symm.trans (Spec.map_id _).symm))
  refine ⟨?_, ?_, ?_⟩
  · change q ≫ (Spec.map _ ≫ mulChartImm.{u} i j) ≫ Limits.pullback.fst _ _ = _
    rw [hq_spec, Category.assoc, mulChartImm_fst, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    dsimp only [hessePointInChart]
    congr 3
    have hbase : (ρ.comp Algebra.TensorProduct.includeLeftRingHom).comp
        (awayOfBase BaseField.{u} i) = RingHom.id _ := by
      ext r
      have hr := congr_arg (fun f : BaseField.{u} →+* BaseField.{u} ↦ f r) hρK
      simpa [awayOfBase, hesseAwayAlgebra, RingHom.algebraMap_toAlgebra,
        Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.algebraMap_apply] using hr
    exact (ringHom_away_eq_evalAway i (ρ.comp Algebra.TensorProduct.includeLeftRingHom) hbase).trans
      (evalAway_congr rfl rfl rfl _ _ _ _)
  · change q ≫ (Spec.map _ ≫ mulChartImm.{u} i j) ≫ Limits.pullback.snd _ _ = _
    rw [hq_spec, Category.assoc, mulChartImm_snd, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    dsimp only [hessePointInChart]
    congr 3
    have hbase : (ρ.comp Algebra.TensorProduct.includeRight.toRingHom).comp
        (awayOfBase BaseField.{u} j) = RingHom.id _ := by
      ext r
      have hr := congr_arg (fun f : BaseField.{u} →+* BaseField.{u} ↦ f r) hρK
      have htm :
          (1 : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i))
            ⊗ₜ[BaseField.{u}] (awayOfBase BaseField.{u} j r) =
          algebraMap BaseField.{u} (MulRing.{u} i j) r := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
        rfl
      simpa [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, htm] using hr
    exact (ringHom_away_eq_evalAway j
      (ρ.comp Algebra.TensorProduct.includeRight.toRingHom) hbase).trans
      (evalAway_congr rfl rfl rfl _ _ _ _)
  · rw [hq_spec, mulPieceHom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    dsimp only [hessePointInChart]
    congr 3
    exact mulPieceRingHom_comp_eval.{u} χ hρK ht hc (fun k ↦ map_mulEntry m k ρ)

lemma hesseA1_smul {R : Type*} [CommRing R] (l₁ l₂ x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    hesseA1 (l₁ * x₁) (l₁ * y₁) (l₁ * z₁) (l₂ * x₂) (l₂ * y₂) (l₂ * z₂) =
      let t := hesseA1 x₁ y₁ z₁ x₂ y₂ z₂
      (l₁ ^ 2 * l₂ ^ 2 * t.1, l₁ ^ 2 * l₂ ^ 2 * t.2.1, l₁ ^ 2 * l₂ ^ 2 * t.2.2) := by
  simp only [hesseA1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma hesseA2_smul {R : Type*} [CommRing R] (l₁ l₂ x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    hesseA2 (l₁ * x₁) (l₁ * y₁) (l₁ * z₁) (l₂ * x₂) (l₂ * y₂) (l₂ * z₂) =
      let t := hesseA2 x₁ y₁ z₁ x₂ y₂ z₂
      (l₁ ^ 2 * l₂ ^ 2 * t.1, l₁ ^ 2 * l₂ ^ 2 * t.2.1, l₁ ^ 2 * l₂ ^ 2 * t.2.2) := by
  simp only [hesseA2, hesseA1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Pure algebraic gluing lemma: if `(x₁',y₁',z₁') ~ (x₁,y₁,z₁)` and `(x₂',y₂',z₂') ~ (x₂,y₂,z₂)`
on `E`, then the outputs of `A_{mA}` and `A_{mB}` are proportional (defining the same point
of `E`). -/
lemma hesseMul_gluing_prop {iA jA : Fin 3} {mA mB : Fin 2}
    {x₁ y₁ z₁ x₂ y₂ z₂ x₁' y₁' z₁' x₂' y₂' z₂' : BaseField.{u}}
    (h1A : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h2A : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0)
    (hi1A : ![x₁, y₁, z₁] iA ≠ 0) (hi2A : ![x₂, y₂, z₂] jA ≠ 0)
    (hprop1 : x₁ * y₁' = y₁ * x₁' ∧ x₁ * z₁' = z₁ * x₁' ∧ y₁ * z₁' = z₁ * y₁')
    (hprop2 : x₂ * y₂' = y₂ * x₂' ∧ x₂ * z₂' = z₂ * x₂' ∧ y₂ * z₂' = z₂ * y₂') :
    let tA := if mA = 0 then hesseA1 x₁ y₁ z₁ x₂ y₂ z₂ else hesseA2 x₁ y₁ z₁ x₂ y₂ z₂
    let tB := if mB = 0 then hesseA1 x₁' y₁' z₁' x₂' y₂' z₂' else hesseA2 x₁' y₁' z₁' x₂' y₂' z₂'
    tA.1 * tB.2.1 = tA.2.1 * tB.1 ∧
    tA.1 * tB.2.2 = tA.2.2 * tB.1 ∧
    tA.2.1 * tB.2.2 = tA.2.2 * tB.2.1 := by
  intro tA tB
  have h1scale : ∃ l₁ : BaseField.{u}, x₁' = l₁ * x₁ ∧ y₁' = l₁ * y₁ ∧ z₁' = l₁ * z₁ := by
    rcases hprop1 with ⟨p01, p02, p12⟩
    refine ⟨![x₁', y₁', z₁'] iA / ![x₁, y₁, z₁] iA, ?_, ?_, ?_⟩
    · match iA with
      | 0 => simp at hi1A ⊢; field_simp [hi1A]
      | 1 => simp at hi1A ⊢; field_simp [hi1A]; linear_combination -p01
      | 2 => simp at hi1A ⊢; field_simp [hi1A]; linear_combination -p02
    · match iA with
      | 0 => simp at hi1A ⊢; field_simp [hi1A]; linear_combination p01
      | 1 => simp at hi1A ⊢; field_simp [hi1A]
      | 2 => simp at hi1A ⊢; field_simp [hi1A]; linear_combination -p12
    · match iA with
      | 0 => simp at hi1A ⊢; field_simp [hi1A]; linear_combination p02
      | 1 => simp at hi1A ⊢; field_simp [hi1A]; linear_combination p12
      | 2 => simp at hi1A ⊢; field_simp [hi1A]
  have h2scale : ∃ l₂ : BaseField.{u}, x₂' = l₂ * x₂ ∧ y₂' = l₂ * y₂ ∧ z₂' = l₂ * z₂ := by
    rcases hprop2 with ⟨p01, p02, p12⟩
    refine ⟨![x₂', y₂', z₂'] jA / ![x₂, y₂, z₂] jA, ?_, ?_, ?_⟩
    · match jA with
      | 0 => simp at hi2A ⊢; field_simp [hi2A]
      | 1 => simp at hi2A ⊢; field_simp [hi2A]; linear_combination -p01
      | 2 => simp at hi2A ⊢; field_simp [hi2A]; linear_combination -p02
    · match jA with
      | 0 => simp at hi2A ⊢; field_simp [hi2A]; linear_combination p01
      | 1 => simp at hi2A ⊢; field_simp [hi2A]
      | 2 => simp at hi2A ⊢; field_simp [hi2A]; linear_combination -p12
    · match jA with
      | 0 => simp at hi2A ⊢; field_simp [hi2A]; linear_combination p02
      | 1 => simp at hi2A ⊢; field_simp [hi2A]; linear_combination p12
      | 2 => simp at hi2A ⊢; field_simp [hi2A]
  rcases h1scale with ⟨l₁, hx₁', hy₁', hz₁'⟩
  rcases h2scale with ⟨l₂, hx₂', hy₂', hz₂'⟩
  dsimp only [tA, tB]
  rw [hx₁', hy₁', hz₁', hx₂', hy₂', hz₂']
  have hp01 := hesseA1_A2_prop_01 h1A h2A
  have hp02 := hesseA1_A2_prop_02 h1A h2A
  have hp12 := hesseA1_A2_prop_12 h1A h2A
  refine ⟨?_, ?_, ?_⟩
  · match mA, mB with
    | 0, 0 => simp only [↓reduceIte, hesseA1_smul]; ring
    | 0, 1 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA2_smul]
              linear_combination l₁ ^ 2 * l₂ ^ 2 * hp01
    | 1, 0 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA1_smul]
              linear_combination -l₁ ^ 2 * l₂ ^ 2 * hp01
    | 1, 1 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA2_smul]; ring
  · match mA, mB with
    | 0, 0 => simp only [↓reduceIte, hesseA1_smul]; ring
    | 0, 1 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA2_smul]
              linear_combination l₁ ^ 2 * l₂ ^ 2 * hp02
    | 1, 0 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA1_smul]
              linear_combination -l₁ ^ 2 * l₂ ^ 2 * hp02
    | 1, 1 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA2_smul]; ring
  · match mA, mB with
    | 0, 0 => simp only [↓reduceIte, hesseA1_smul]; ring
    | 0, 1 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA2_smul]
              linear_combination l₁ ^ 2 * l₂ ^ 2 * hp12
    | 1, 0 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA1_smul]
              linear_combination -l₁ ^ 2 * l₂ ^ 2 * hp12
    | 1, 1 => simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hesseA2_smul]; ring

lemma mulPieceHom_eval_point_ex (i j : Fin 3) (m : Fin 2) (c : Fin 3)
    (q : Spec (.of BaseField.{u}) ⟶
      Spec (.of (Localization.Away (mulEntry.{u} i j (m, c)))))
    (hq : q ≫ hesseMulCoverHom.{u} (i, j, m, c) ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom = 𝟙 _) :
    ∃ (x₁ y₁ z₁ x₂ y₂ z₂ : BaseField.{u})
      (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0)
      (hi₁ : ![x₁, y₁, z₁] i ≠ 0) (hi₂ : ![x₂, y₂, z₂] j ≠ 0),
      let t := if m = 0 then hesseA1 x₁ y₁ z₁ x₂ y₂ z₂ else hesseA2 x₁ y₁ z₁ x₂ y₂ z₂
      ∃ (ht : t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = 0) (hc : ![t.1, t.2.1, t.2.2] c ≠ 0),
        q ≫ hesseMulCoverHom.{u} (i, j, m, c) ≫ Limits.pullback.fst _ _ =
          hessePointInChart i x₁ y₁ z₁ h₁ hi₁ ∧
        q ≫ hesseMulCoverHom.{u} (i, j, m, c) ≫ Limits.pullback.snd _ _ =
          hessePointInChart j x₂ y₂ z₂ h₂ hi₂ ∧
        q ≫ mulPieceHom.{u} (i, j, m, c) =
          hessePointInChart c t.1 t.2.1 t.2.2 ht hc := by
  obtain ⟨h1, h2, hm⟩ := mulPieceHom_eval_point.{u} i j m c q hq
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, hm⟩

/-- Pointwise compatibility of two multiplication charts on their intersection. -/
lemma hesseMulHom_compat_at_point (iA jA : Fin 3) (mA : Fin 2) (cA : Fin 3)
    (iB jB : Fin 3) (mB : Fin 2) (cB : Fin 3)
    (q : Spec (.of BaseField.{u}) ⟶
      Limits.pullback (hesseMulCoverHom.{u} (iA, jA, mA, cA))
        (hesseMulCoverHom.{u} (iB, jB, mB, cB)))
    (hqα : (q ≫ Limits.pullback.fst (hesseMulCoverHom.{u} (iA, jA, mA, cA))
        (hesseMulCoverHom.{u} (iB, jB, mB, cB))) ≫
        hesseMulCoverHom.{u} (iA, jA, mA, cA) ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom = 𝟙 _) :
    q ≫ Limits.pullback.fst (hesseMulCoverHom.{u} (iA, jA, mA, cA))
        (hesseMulCoverHom.{u} (iB, jB, mB, cB)) ≫ mulPieceHom.{u} (iA, jA, mA, cA) =
      q ≫ Limits.pullback.snd (hesseMulCoverHom.{u} (iA, jA, mA, cA))
        (hesseMulCoverHom.{u} (iB, jB, mB, cB)) ≫ mulPieceHom.{u} (iB, jB, mB, cB) := by
  let fA := hesseMulCoverHom.{u} (iA, jA, mA, cA)
  let fB := hesseMulCoverHom.{u} (iB, jB, mB, cB)
  have hqβ : (q ≫ Limits.pullback.snd fA fB) ≫ fB ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom = 𝟙 _ := by
    dsimp only [fA, fB] at hqα ⊢
    rw [Category.assoc, ← Limits.pullback.condition_assoc, ← Category.assoc]
    exact hqα
  obtain ⟨x₁A, y₁A, z₁A, x₂A, y₂A, z₂A, h1A, h2A, hiA, hjA, htA, hcA, hA1, hA2, hAm⟩ :=
    mulPieceHom_eval_point_ex.{u} iA jA mA cA (q ≫ Limits.pullback.fst fA fB) hqα
  obtain ⟨x₁B, y₁B, z₁B, x₂B, y₂B, z₂B, h1B, h2B, hiB, hjB, htB, hcB, hB1, hB2, hBm⟩ :=
    mulPieceHom_eval_point_ex.{u} iB jB mB cB (q ≫ Limits.pullback.snd fA fB) hqβ
  have hP1 : (q ≫ Limits.pullback.fst fA fB) ≫ fA ≫ Limits.pullback.fst _ _ =
      (q ≫ Limits.pullback.snd fA fB) ≫ fB ≫ Limits.pullback.fst _ _ := by
    rw [Category.assoc, Category.assoc, Limits.pullback.condition_assoc]
  have hP2 : (q ≫ Limits.pullback.fst fA fB) ≫ fA ≫ Limits.pullback.snd _ _ =
      (q ≫ Limits.pullback.snd fA fB) ≫ fB ≫ Limits.pullback.snd _ _ := by
    rw [Category.assoc, Category.assoc, Limits.pullback.condition_assoc]
  rw [hA1, hB1] at hP1
  rw [hA2, hB2] at hP2
  have hprop1 := hessePointInChart_coords_prop h1A h1B hiA hiB hP1
  have hprop2 := hessePointInChart_coords_prop h2A h2B hjA hjB hP2
  rw [← Category.assoc, hAm, ← Category.assoc, hBm]
  have hgp := hesseMul_gluing_prop (iA := iA) (jA := jA) (mA := mA) (mB := mB)
    h1A h2A hiA hjA hprop1 hprop2
  exact hessePointInChart_eq htA htB hcA hcB hgp.1 hgp.2.1 hgp.2.2

lemma hesseMulHom_compat (α β : Fin 3 × Fin 3 × Fin 2 × Fin 3) :
    Limits.pullback.fst (hesseMulCover.{u}.openCover.f α) (hesseMulCover.{u}.openCover.f β) ≫
        mulPieceHom.{u} α =
      Limits.pullback.snd (hesseMulCover.{u}.openCover.f α) (hesseMulCover.{u}.openCover.f β) ≫
        mulPieceHom.{u} β := by
  rcases α with ⟨iA, jA, mA, cA⟩
  rcases β with ⟨iB, jB, mB, cB⟩
  let fA := hesseMulCoverHom.{u} (iA, jA, mA, cA)
  let fB := hesseMulCoverHom.{u} (iB, jB, mB, cB)
  change Limits.pullback.fst fA fB ≫ mulPieceHom.{u} (iA, jA, mA, cA) =
    Limits.pullback.snd fA fB ≫ mulPieceHom.{u} (iB, jB, mB, cB)
  have : IsReduced (Limits.pullback fA fB) :=
    isReduced_of_isOpenImmersion (Limits.pullback.fst fA fB ≫ fA)
  have hcomm :
      (Limits.pullback.fst fA fB ≫ mulPieceHom.{u} (iA, jA, mA, cA)) ≫
        hesseToSpec BaseField.{u} =
      (Limits.pullback.snd fA fB ≫ mulPieceHom.{u} (iB, jB, mB, cB)) ≫
        hesseToSpec BaseField.{u} := by
    rw [Category.assoc, Category.assoc, mulPieceHom_comp_toSpec, mulPieceHom_comp_toSpec,
      Limits.pullback.condition_assoc]
  have : LocallyOfFiniteType
      ((Limits.pullback.fst fA fB ≫ mulPieceHom.{u} (iA, jA, mA, cA)) ≫
        hesseToSpec BaseField.{u}) := by
    rw [Category.assoc, mulPieceHom_comp_toSpec, ← Category.assoc]
    have : LocallyOfFiniteType (hesseGX.{u} ⊗ hesseGX.{u}).hom := by dsimp; infer_instance
    infer_instance
  refine AlgebraicGeometry.ext_of_apply_eq (hesseToSpec BaseField.{u}) Set.univ
    isOpen_univ.isLocallyClosed dense_univ (fun x _ hx ↦ ?_) hcomm
  let q := pointOfClosedPoint
    ((Limits.pullback.fst fA fB ≫ mulPieceHom.{u} (iA, jA, mA, cA)) ≫
      hesseToSpec BaseField.{u}) x hx
  have hqα : (q ≫ Limits.pullback.fst fA fB) ≫ fA ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom = 𝟙 _ := by
    rw [Category.assoc, ← mulPieceHom_comp_toSpec, ← Category.assoc]
    exact pointOfClosedPoint_comp
      ((Limits.pullback.fst fA fB ≫ mulPieceHom.{u} (iA, jA, mA, cA)) ≫
        hesseToSpec BaseField.{u}) x hx
  have hpt_eq := hesseMulHom_compat_at_point.{u} iA jA mA cA iB jB mB cB q hqα
  have hq_pt : q (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
  have happ := congrArg (fun f ↦ f (IsLocalRing.closedPoint BaseField.{u})) hpt_eq
  rw [spec_comp_apply, spec_comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    hq_pt] at happ
  exact happ

/-- The global multiplication morphism `E ×_K E ⟶ E`, glued from the 54 affine charts. -/
noncomputable def hesseMulHom :
    Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) ⟶
      hesseCurve BaseField.{u} :=
  hesseMulCover.{u}.openCover.glueMorphisms mulPieceHom.{u} hesseMulHom_compat.{u}

@[simp]
lemma hesseMulHom_comp_toSpec :
    hesseMulHom.{u} ≫ hesseToSpec BaseField.{u} = (hesseGX.{u} ⊗ hesseGX.{u}).hom := by
  refine hesseMulCover.{u}.openCover.hom_ext _ _ fun (idx : Fin 3 × Fin 3 × Fin 2 × Fin 3) ↦ ?_
  rw [← Category.assoc]
  have hi : hesseMulCover.{u}.openCover.f idx ≫ hesseMulHom.{u} = mulPieceHom.{u} idx :=
    hesseMulCover.{u}.openCover.ι_glueMorphisms _ _ idx
  rw [hi]
  exact mulPieceHom_comp_toSpec.{u} idx

lemma hesseA1_div_scale {i j c : Fin 3} {x₁ y₁ z₁ x₂ y₂ z₂ : BaseField.{u}}
    (hi₁ : ![x₁, y₁, z₁] i ≠ 0) (hi₂ : ![x₂, y₂, z₂] j ≠ 0)
    (ρ : MulRing.{u} i j →+* BaseField.{u})
    (hρ1 : ∀ k, ρ (mulCoord1.{u} i j k) = ![x₁, y₁, z₁] k / ![x₁, y₁, z₁] i)
    (hρ2 : ∀ k, ρ (mulCoord2.{u} i j k) = ![x₂, y₂, z₂] k / ![x₂, y₂, z₂] j) :
    ρ (mulEntry.{u} i j (0, c)) =
      (![x₁, y₁, z₁] i)⁻¹ ^ 2 * (![x₂, y₂, z₂] j)⁻¹ ^ 2 *
        ![(hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).1, (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.1,
          (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.2] c := by
  rw [map_mulEntry 0 c ρ]
  have h10 := hρ1 0; have h11 := hρ1 1; have h12 := hρ1 2
  have h20 := hρ2 0; have h21 := hρ2 1; have h22 := hρ2 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h10 h11 h12 h20 h21 h22
  match c with
  | 0 =>
    simp only [↓reduceIte, Matrix.cons_val_zero, hesseA1, h10, h11, h12, h20, h21, h22]
    field_simp [hi₁, hi₂]
  | 1 =>
    simp only [↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, hesseA1,
      h10, h11, h12, h20, h21, h22]
    field_simp [hi₁, hi₂]
  | 2 =>
    simp only [↓reduceIte, Matrix.cons_val, hesseA1, h10, h11, h12, h20, h21, h22]
    field_simp [hi₁, hi₂]

/-- Evaluating `hesseMulHom` on any pair of `K`-points `(P₁, P₂)` whenever `A₁` has a nonzero
coordinate `c`. -/
lemma hesseMulHom_apply_A1 {i j c : Fin 3} {x₁ y₁ z₁ x₂ y₂ z₂ : BaseField.{u}}
    (h₁ : x₁ ^ 3 + y₁ ^ 3 + z₁ ^ 3 = 0) (h₂ : x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = 0)
    (hi₁ : ![x₁, y₁, z₁] i ≠ 0) (hi₂ : ![x₂, y₂, z₂] j ≠ 0)
    (hc : ![(hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).1, (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.1,
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.2] c ≠ 0) :
    Limits.pullback.lift
        (hessePointInChart i x₁ y₁ z₁ h₁ hi₁)
        (hessePointInChart j x₂ y₂ z₂ h₂ hi₂)
        (by rw [hessePointInChart_comp_toSpec, hessePointInChart_comp_toSpec]) ≫
      hesseMulHom.{u} =
    hessePointInChart c (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).1 (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.1
      (hesseA1 x₁ y₁ z₁ x₂ y₂ z₂).2.2 (hesseA1_on_curve h₁ h₂) hc := by
  let e1 : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} i) →ₐ[
      BaseField.{u}] BaseField.{u} :=
    { toRingHom := evalAway i x₁ y₁ z₁ h₁ hi₁
      commutes' := fun r ↦ evalAway_ofBase i x₁ y₁ z₁ h₁ hi₁ r }
  let e2 : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} j) →ₐ[
      BaseField.{u}] BaseField.{u} :=
    { toRingHom := evalAway j x₂ y₂ z₂ h₂ hi₂
      commutes' := fun r ↦ evalAway_ofBase j x₂ y₂ z₂ h₂ hi₂ r }
  let ρ : MulRing.{u} i j →+* BaseField.{u} :=
    (Algebra.TensorProduct.lift e1 e2 (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hρ1 : ∀ k, ρ (mulCoord1.{u} i j k) = ![x₁, y₁, z₁] k / ![x₁, y₁, z₁] i := fun k ↦ by
    change (Algebra.TensorProduct.lift e1 e2 _)
      ((awayCoord BaseField.{u} i k) ⊗ₜ[BaseField.{u}] 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact evalAway_awayCoord i k x₁ y₁ z₁ h₁ hi₁
  have hρ2 : ∀ k, ρ (mulCoord2.{u} i j k) = ![x₂, y₂, z₂] k / ![x₂, y₂, z₂] j := fun k ↦ by
    change (Algebra.TensorProduct.lift e1 e2 _)
      (1 ⊗ₜ[BaseField.{u}] (awayCoord BaseField.{u} j k)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact evalAway_awayCoord j k x₂ y₂ z₂ h₂ hi₂
  have hu : IsUnit (ρ (mulEntry.{u} i j (0, c))) := by
    rw [hesseA1_div_scale hi₁ hi₂ ρ hρ1 hρ2]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hi₁))
      (pow_ne_zero 2 (inv_ne_zero hi₂))) hc)
  let χ : Localization.Away (mulEntry.{u} i j (0, c)) →+* BaseField.{u} :=
    IsLocalization.Away.lift (x := mulEntry.{u} i j (0, c)) (g := ρ) hu
  let q : Spec (.of BaseField.{u}) ⟶ Spec (.of (Localization.Away (mulEntry.{u} i j (0, c)))) :=
    Spec.map (CommRingCat.ofHom χ)
  have hfac : q ≫ hesseMulCoverHom.{u} (i, j, 0, c) =
      Limits.pullback.lift (hessePointInChart i x₁ y₁ z₁ h₁ hi₁)
        (hessePointInChart j x₂ y₂ z₂ h₂ hi₂)
        (by rw [hessePointInChart_comp_toSpec, hessePointInChart_comp_toSpec]) := by
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst]
      change Spec.map (CommRingCat.ofHom χ) ≫ (Spec.map _ ≫ mulChartImm.{u} i j) ≫
          Limits.pullback.fst _ _ = _
      rw [Category.assoc, mulChartImm_fst, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      dsimp only [hessePointInChart]
      congr 3
      ext z
      simp only [RingHom.coe_comp, Function.comp_apply, χ, IsLocalization.Away.lift_eq]
      change (Algebra.TensorProduct.lift e1 e2 _) (z ⊗ₜ[BaseField.{u}] 1) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · rw [Limits.pullback.lift_snd]
      change Spec.map (CommRingCat.ofHom χ) ≫ (Spec.map _ ≫ mulChartImm.{u} i j) ≫
          Limits.pullback.snd _ _ = _
      rw [Category.assoc, mulChartImm_snd, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      dsimp only [hessePointInChart]
      congr 3
      ext z
      simp only [RingHom.coe_comp, Function.comp_apply, χ, IsLocalization.Away.lift_eq]
      change (Algebra.TensorProduct.lift e1 e2 _) (1 ⊗ₜ[BaseField.{u}] z) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
  have hglue : hesseMulCoverHom.{u} (i, j, 0, c) ≫ hesseMulHom.{u} = mulPieceHom.{u} (i, j, 0, c) :=
    hesseMulCover.{u}.openCover.ι_glueMorphisms _ _ (i, j, 0, c)
  rw [← hfac, Category.assoc, hglue]
  have hq : q ≫ hesseMulCoverHom.{u} (i, j, 0, c) ≫ (hesseGX.{u} ⊗ hesseGX.{u}).hom = 𝟙 _ := by
    rw [← Category.assoc, hfac]
    change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ hesseToSpec BaseField.{u} = 𝟙 _
    rw [Limits.pullback.lift_fst_assoc, hessePointInChart_comp_toSpec]
  have hev := (mulPieceHom_eval_point.{u} i j 0 c q hq).2.2
  rw [hev]
  have hpre : ((Spec.preimage q).hom.comp (algebraMap (MulRing.{u} i j) _)) = ρ := by
    have hp : Spec.preimage q = CommRingCat.ofHom χ := Spec.preimage_map _
    rw [hp]
    refine RingHom.ext fun a ↦ ?_
    simp [χ]
  have h10 := hρ1 0; have h11 := hρ1 1; have h12 := hρ1 2
  have h20 := hρ2 0; have h21 := hρ2 1; have h22 := hρ2 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h10 h11 h12 h20 h21 h22
  refine hessePointInChart_eq _ _ _ _ ?_ ?_ ?_ <;>
  · simp only [↓reduceIte, hpre, h10, h11, h12, h20, h21, h22, hesseA1]
    field_simp [hi₁, hi₂]

/-! ### `MonObj`, `GrpObj`, and `Smooth` for `hesseGX` -/

/-- Helper: any nonempty open set in an irreducible space is dense. -/
lemma dense_of_isOpen_nonempty {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : Dense U :=
  dense_iff_inter_open.mpr fun V hV hVne ↦ by
    obtain ⟨x, _, hxV, hxU⟩ := (IrreducibleSpace.isIrreducible_univ X).isPreirreducible V U hV hU
      (by simpa using hVne) (by simpa using hne)
    exact ⟨x, hxV, hxU⟩

/-- The unit, multiplication, and inverse morphisms of `hesseGX` in `Over HesseBase`. -/
noncomputable def hesseOneOver : 𝟙_ (Over HesseBase.{u}) ⟶ hesseGX.{u} :=
  Over.homMk (hesseOne BaseField.{u}) (by simp [hesseOne])

noncomputable def hesseInvOver : hesseGX.{u} ⟶ hesseGX.{u} :=
  Over.homMk (hesseInvHom BaseField.{u}) (hesseInvHom_comp_toSpec BaseField.{u})

noncomputable def hesseMulOver : hesseGX.{u} ⊗ hesseGX.{u} ⟶ hesseGX.{u} :=
  Over.homMk hesseMulHom.{u} hesseMulHom_comp_toSpec

/-- Helper: a `K`-point `P : Spec K ⟶ E` hitting `D₊(Z)` equals `hessePointInChart 2 x y 1`. -/
lemma hessePoint_in_DZ (P : Spec (.of BaseField.{u}) ⟶ hesseCurve BaseField.{u})
    (hP : P ≫ hesseToSpec BaseField.{u} = 𝟙 _)
    (hmem : P (IsLocalRing.closedPoint BaseField.{u}) ∈
      Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)) :
    ∃ (x y : BaseField.{u}) (hxy : x ^ 3 + y ^ 3 + 1 ^ 3 = 0),
      P = hessePointInChart (2 : Fin 3) x y 1 hxy (by simp) := by
  let ι2 := Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
    (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one
  have hrange : Set.range P ⊆ Set.range ι2 := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint BaseField.{u})]
    rwa [← Proj.opensRange_awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
      (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one] at hmem
  let P' : Spec (.of BaseField.{u}) ⟶
      Spec (.of (HomogeneousLocalization.Away (hesseGraded BaseField.{u})
        (hesseVar BaseField.{u} 2))) := IsOpenImmersion.lift ι2 P hrange
  have hP'_fac : P' ≫ ι2 = P := IsOpenImmersion.lift_fac ι2 P hrange
  let χ : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) →+*
      BaseField.{u} := (Spec.preimage P').hom
  have hχ : χ.comp (awayOfBase BaseField.{u} 2) = RingHom.id _ := by
    have h1 : Spec.map (CommRingCat.ofHom (χ.comp (awayOfBase BaseField.{u} 2))) = 𝟙 _ := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      change Spec.map (Spec.preimage P') ≫ _ = _
      rw [Spec.map_preimage, ← hesseAwayι_comp_toSpec, ← Category.assoc, hP'_fac, hP]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h1.trans (Spec.map_id _).symm))
  have hEq := ringHom_away_eq_evalAway (2 : Fin 3) χ hχ
  have h2 : χ (awayCoord BaseField.{u} 2 2) = 1 := by rw [awayCoord_self, map_one]
  have hxy : χ (awayCoord BaseField.{u} 2 0) ^ 3 + χ (awayCoord BaseField.{u} 2 1) ^ 3 +
      1 ^ 3 = 0 := by
    have h := congr_arg χ (awayCoord_cubic BaseField.{u} 2)
    simp only [map_add, map_pow, map_zero, h2] at h
    exact h
  refine ⟨χ (awayCoord BaseField.{u} 2 0), χ (awayCoord BaseField.{u} 2 1), hxy, ?_⟩
  rw [← hP'_fac, ← Spec.map_preimage P']
  dsimp only [hessePointInChart, ι2]
  congr 1
  change Spec.map (CommRingCat.ofHom χ) = Spec.map (CommRingCat.ofHom _)
  congr 2
  exact hEq.trans (evalAway_congr rfl rfl h2 _ _ _ _)

/-- The nonempty open set `V ⊆ E ×_K E` where `P₁, P₂ ∈ D₊(Z)` and `x₂*y₂ - x₁*y₁ ≠ 0`. -/
noncomputable def assocGoodPairOpen :
    Set ↥(Limits.pullback (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u})) :=
  let w : MulRing.{u} 2 2 :=
    mulCoord2.{u} 2 2 0 * mulCoord2.{u} 2 2 1 - mulCoord1.{u} 2 2 0 * mulCoord1.{u} 2 2 1
  (Spec.map (CommRingCat.ofHom (algebraMap (MulRing.{u} 2 2) (Localization.Away w))) ≫
    mulChartImm.{u} 2 2).opensRange.1

lemma assocGoodPairOpen_isOpen : IsOpen assocGoodPairOpen.{u} :=
  (Scheme.Hom.opensRange _).2

lemma mem_assocGoodPairOpen_iff (P₁ P₂ : Spec (.of BaseField.{u}) ⟶ hesseCurve BaseField.{u})
    (hP₁ : P₁ ≫ hesseToSpec BaseField.{u} = 𝟙 _) (hP₂ : P₂ ≫ hesseToSpec BaseField.{u} = 𝟙 _) :
    Limits.pullback.lift P₁ P₂ (by rw [hP₁, hP₂]) (IsLocalRing.closedPoint BaseField.{u}) ∈
      assocGoodPairOpen.{u} ↔
    ∃ (x₁ y₁ x₂ y₂ : BaseField.{u}) (h₁ : x₁ ^ 3 + y₁ ^ 3 + 1 ^ 3 = 0)
      (h₂ : x₂ ^ 3 + y₂ ^ 3 + 1 ^ 3 = 0),
      P₁ = hessePointInChart (2 : Fin 3) x₁ y₁ 1 h₁ (by simp) ∧
      P₂ = hessePointInChart (2 : Fin 3) x₂ y₂ 1 h₂ (by simp) ∧
      x₂ * y₂ - x₁ * y₁ ≠ 0 := by
  let w : MulRing.{u} 2 2 :=
    mulCoord2 2 2 0 * mulCoord2 2 2 1 - mulCoord1 2 2 0 * mulCoord1 2 2 1
  let ιw := Spec.map (CommRingCat.ofHom (algebraMap (MulRing.{u} 2 2) (Localization.Away w))) ≫
    mulChartImm 2 2
  constructor
  · intro hmem
    have hrange : Set.range (Limits.pullback.lift P₁ P₂ (by rw [hP₁, hP₂])) ⊆ Set.range ιw := by
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a (IsLocalRing.closedPoint BaseField.{u})]
      exact hmem
    let q := IsOpenImmersion.lift ιw (Limits.pullback.lift P₁ P₂ (by rw [hP₁, hP₂])) hrange
    have hq_fac : q ≫ ιw = Limits.pullback.lift P₁ P₂ (by rw [hP₁, hP₂]) :=
      IsOpenImmersion.lift_fac ..
    let χ : Localization.Away w →+* BaseField.{u} := (Spec.preimage q).hom
    let ρ : MulRing.{u} 2 2 →+* BaseField.{u} := χ.comp (algebraMap (MulRing.{u} 2 2) _)
    have hq_spec : q = Spec.map (CommRingCat.ofHom χ) := (Spec.map_preimage q).symm
    have hρK : ρ.comp (algebraMap BaseField.{u} (MulRing.{u} 2 2)) = RingHom.id _ := by
      have h1 : Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap BaseField.{u} (MulRing.{u} 2 2)))) =
          𝟙 _ := by
        have hcomp : q ≫ ιw ≫ Limits.pullback.fst _ _ ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
          rw [← Category.assoc, hq_fac, Limits.pullback.lift_fst_assoc, hP₁]
        rw [← hcomp, hq_spec]
        dsimp only [ιw]
        rw [Category.assoc, mulChartImm_fst_assoc, hesseAwayι_comp_toSpec,
          ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h1.trans (Spec.map_id _).symm))
    have h12 : ρ (mulCoord1.{u} 2 2 2) = 1 := by rw [mulCoord1_self, map_one]
    have h22 : ρ (mulCoord2.{u} 2 2 2) = 1 := by rw [mulCoord2_self, map_one]
    have h₁ : ρ (mulCoord1.{u} 2 2 0) ^ 3 + ρ (mulCoord1.{u} 2 2 1) ^ 3 + 1 ^ 3 = 0 := by
      have h := congr_arg ρ (mulCoord1_cubic.{u} 2 2)
      simp only [map_add, map_pow, map_zero, h12] at h; exact h
    have h₂ : ρ (mulCoord2.{u} 2 2 0) ^ 3 + ρ (mulCoord2.{u} 2 2 1) ^ 3 + 1 ^ 3 = 0 := by
      have h := congr_arg ρ (mulCoord2_cubic.{u} 2 2)
      simp only [map_add, map_pow, map_zero, h22] at h; exact h
    have hw_ne : ρ (mulCoord2.{u} 2 2 0) * ρ (mulCoord2.{u} 2 2 1) -
        ρ (mulCoord1.{u} 2 2 0) * ρ (mulCoord1.{u} 2 2 1) ≠ 0 := by
      have hu : IsUnit (ρ w) := (IsLocalization.Away.algebraMap_isUnit w).map χ
      simpa only [w, map_sub, map_mul] using hu.ne_zero
    refine ⟨ρ (mulCoord1.{u} 2 2 0), ρ (mulCoord1.{u} 2 2 1), ρ (mulCoord2.{u} 2 2 0),
      ρ (mulCoord2.{u} 2 2 1), h₁, h₂, ?_, ?_, hw_ne⟩
    · have hP1' : P₁ = q ≫ ιw ≫ Limits.pullback.fst _ _ := by
        rw [← Category.assoc, hq_fac, Limits.pullback.lift_fst]
      rw [hP1', hq_spec]
      dsimp only [ιw, hessePointInChart]
      rw [Category.assoc, mulChartImm_fst, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 3
      have hb : (ρ.comp Algebra.TensorProduct.includeLeftRingHom).comp
          (awayOfBase BaseField.{u} 2) = RingHom.id _ := by
        ext r
        have hr := congr_arg (fun f : BaseField.{u} →+* BaseField.{u} ↦ f r) hρK
        simpa [awayOfBase, hesseAwayAlgebra, RingHom.algebraMap_toAlgebra,
          Algebra.TensorProduct.includeLeftRingHom,
          Algebra.TensorProduct.algebraMap_apply] using hr
      have hEq := ringHom_away_eq_evalAway (2 : Fin 3)
        (ρ.comp Algebra.TensorProduct.includeLeftRingHom) hb
      exact hEq.trans (evalAway_congr rfl rfl h12 _ _ _ _)
    · have hP2' : P₂ = q ≫ ιw ≫ Limits.pullback.snd _ _ := by
        rw [← Category.assoc, hq_fac, Limits.pullback.lift_snd]
      rw [hP2', hq_spec]
      dsimp only [ιw, hessePointInChart]
      rw [Category.assoc, mulChartImm_snd, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 3
      have hb : (ρ.comp Algebra.TensorProduct.includeRight.toRingHom).comp
          (awayOfBase BaseField.{u} 2) = RingHom.id _ := by
        ext r
        have hr := congr_arg (fun f : BaseField.{u} →+* BaseField.{u} ↦ f r) hρK
        have htm : (1 : HomogeneousLocalization.Away (hesseGraded BaseField.{u})
            (hesseVar BaseField.{u} 2)) ⊗ₜ[BaseField.{u}] (awayOfBase BaseField.{u} 2 r) =
            algebraMap BaseField.{u} (MulRing.{u} 2 2) r := by
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
          rfl
        simpa [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, htm] using hr
      have hEq := ringHom_away_eq_evalAway (2 : Fin 3)
        (ρ.comp Algebra.TensorProduct.includeRight.toRingHom) hb
      exact hEq.trans (evalAway_congr rfl rfl h22 _ _ _ _)
  · rintro ⟨x₁, y₁, x₂, y₂, h₁, h₂, rfl, rfl, hw⟩
    let e1 : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) →ₐ[
        BaseField.{u}] BaseField.{u} :=
      { toRingHom := evalAway 2 x₁ y₁ 1 h₁ (by simp)
        commutes' := fun r ↦ evalAway_ofBase 2 x₁ y₁ 1 h₁ (by simp) r }
    let e2 : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) →ₐ[
        BaseField.{u}] BaseField.{u} :=
      { toRingHom := evalAway 2 x₂ y₂ 1 h₂ (by simp)
        commutes' := fun r ↦ evalAway_ofBase 2 x₂ y₂ 1 h₂ (by simp) r }
    let ρ : MulRing.{u} 2 2 →+* BaseField.{u} :=
      (Algebra.TensorProduct.lift e1 e2 (fun _ _ ↦ Commute.all _ _)).toRingHom
    have hρw : ρ w = x₂ * y₂ - x₁ * y₁ := by
      simp only [w, map_sub, map_mul]
      have c10 : ρ (mulCoord1.{u} 2 2 0) = x₁ := by
        change (Algebra.TensorProduct.lift e1 e2 _)
          ((awayCoord BaseField.{u} 2 0) ⊗ₜ[BaseField.{u}] 1) = x₁
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change evalAway 2 x₁ y₁ 1 h₁ (by simp) (awayCoord BaseField.{u} 2 0) = x₁
        simpa using evalAway_awayCoord 2 0 x₁ y₁ 1 h₁ (by simp)
      have c11 : ρ (mulCoord1.{u} 2 2 1) = y₁ := by
        change (Algebra.TensorProduct.lift e1 e2 _)
          ((awayCoord BaseField.{u} 2 1) ⊗ₜ[BaseField.{u}] 1) = y₁
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change evalAway 2 x₁ y₁ 1 h₁ (by simp) (awayCoord BaseField.{u} 2 1) = y₁
        simpa using evalAway_awayCoord 2 1 x₁ y₁ 1 h₁ (by simp)
      have c20 : ρ (mulCoord2.{u} 2 2 0) = x₂ := by
        change (Algebra.TensorProduct.lift e1 e2 _)
          (1 ⊗ₜ[BaseField.{u}] (awayCoord BaseField.{u} 2 0)) = x₂
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change evalAway 2 x₂ y₂ 1 h₂ (by simp) (awayCoord BaseField.{u} 2 0) = x₂
        simpa using evalAway_awayCoord 2 0 x₂ y₂ 1 h₂ (by simp)
      have c21 : ρ (mulCoord2.{u} 2 2 1) = y₂ := by
        change (Algebra.TensorProduct.lift e1 e2 _)
          (1 ⊗ₜ[BaseField.{u}] (awayCoord BaseField.{u} 2 1)) = y₂
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change evalAway 2 x₂ y₂ 1 h₂ (by simp) (awayCoord BaseField.{u} 2 1) = y₂
        simpa using evalAway_awayCoord 2 1 x₂ y₂ 1 h₂ (by simp)
      rw [c10, c11, c20, c21]
    let χ : Localization.Away w →+* BaseField.{u} :=
      IsLocalization.Away.lift (x := w) (g := ρ) (by rw [hρw]; exact isUnit_iff_ne_zero.mpr hw)
    have hfac : Spec.map (CommRingCat.ofHom χ) ≫ ιw =
        Limits.pullback.lift (f := hesseToSpec BaseField.{u}) (g := hesseToSpec BaseField.{u})
          (hessePointInChart 2 x₁ y₁ 1 h₁ (by simp))
          (hessePointInChart 2 x₂ y₂ 1 h₂ (by simp))
          ((hessePointInChart_comp_toSpec ..).trans (hessePointInChart_comp_toSpec ..).symm) := by
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]
        dsimp only [ιw, hessePointInChart]
        rw [Category.assoc, Category.assoc, mulChartImm_fst, ← Category.assoc, ← Category.assoc,
          ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 3
        ext z
        simp only [RingHom.coe_comp, Function.comp_apply, χ, IsLocalization.Away.lift_eq]
        change (Algebra.TensorProduct.lift e1 e2 _) (z ⊗ₜ[BaseField.{u}] 1) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
      · rw [Limits.pullback.lift_snd]
        dsimp only [ιw, hessePointInChart]
        rw [Category.assoc, Category.assoc, mulChartImm_snd, ← Category.assoc, ← Category.assoc,
          ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 3
        ext z
        simp only [RingHom.coe_comp, Function.comp_apply, χ, IsLocalization.Away.lift_eq]
        change (Algebra.TensorProduct.lift e1 e2 _) (1 ⊗ₜ[BaseField.{u}] z) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    refine ⟨Spec.map (CommRingCat.ofHom χ) (IsLocalRing.closedPoint BaseField.{u}), ?_⟩
    have happ := congrArg (fun f ↦ f (IsLocalRing.closedPoint BaseField.{u})) hfac
    dsimp only [ιw] at happ
    rw [spec_comp_apply, Scheme.Hom.comp_apply] at happ
    exact happ

lemma hessePointZ_mem_DZ :
    hessePointZ BaseField.{u} (IsLocalRing.closedPoint BaseField.{u}) ∈
      Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) := by
  rw [← Proj.opensRange_awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
    (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one]
  dsimp only [hessePointZ, hesseChartPoint]
  exact ⟨Spec.map (CommRingCat.ofHom
      ((affEvalPoint (-1 : BaseField.{u}) 0 (by ring)).comp
        (hesseAwayEquiv BaseField.{u} 2).symm.toRingHom))
      (IsLocalRing.closedPoint BaseField.{u}),
    (Scheme.Hom.comp_apply _ _ _).symm⟩

lemma pullback_lift_congr {X Y Z W : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a a' : W ⟶ X} {b b' : W ⟶ Y} {ha : a ≫ f = b ≫ g} {ha' : a' ≫ f = b' ≫ g}
    (h1 : a = a') (h2 : b = b') :
    Limits.pullback.lift a b ha = Limits.pullback.lift a' b' ha' := by
  subst h1; subst h2; rfl

lemma hesse_assoc_fst :
    (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
        Limits.pullback.fst hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom =
      Limits.pullback.fst (hesseGX.{u} ⊗ hesseGX.{u}).hom hesseGX.{u}.hom ≫
        Limits.pullback.fst hesseGX.{u}.hom hesseGX.{u}.hom :=
  Over.associator_hom_left_fst ..

lemma hesse_assoc_snd_fst :
    (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
        Limits.pullback.snd hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom ≫
        Limits.pullback.fst hesseGX.{u}.hom hesseGX.{u}.hom =
      Limits.pullback.fst (hesseGX.{u} ⊗ hesseGX.{u}).hom hesseGX.{u}.hom ≫
        Limits.pullback.snd hesseGX.{u}.hom hesseGX.{u}.hom :=
  Over.associator_hom_left_snd_fst ..

lemma hesse_assoc_snd_snd :
    (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
        Limits.pullback.snd hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom ≫
        Limits.pullback.snd hesseGX.{u}.hom hesseGX.{u}.hom =
      Limits.pullback.snd (hesseGX.{u} ⊗ hesseGX.{u}).hom hesseGX.{u}.hom :=
  Over.associator_hom_left_snd_snd ..

noncomputable instance hesseMonObj : MonObj hesseGX.{u} where
  one := hesseOneOver
  mul := hesseMulOver
  one_mul := by
    ext1
    let S : Set (𝟙_ (Over HesseBase.{u}) ⊗ hesseGX.{u}).left :=
      (λ_ hesseGX.{u}).hom.left ⁻¹'
        (Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)).1
    have hS_open : IsOpen S :=
      (Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)).2.preimage
        (λ_ hesseGX.{u}).hom.left.continuous
    have hS_ne : S.Nonempty := by
      let pt : Spec (.of BaseField.{u}) ⟶ (𝟙_ (Over HesseBase.{u}) ⊗ hesseGX.{u}).left :=
        hessePointZ BaseField.{u} ≫ (λ_ hesseGX.{u}).inv.left
      refine ⟨pt (IsLocalRing.closedPoint BaseField.{u}), ?_⟩
      change (λ_ hesseGX.{u}).hom.left (pt (IsLocalRing.closedPoint BaseField.{u})) ∈
        Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
      have hcomp : pt ≫ (λ_ hesseGX.{u}).hom.left = hessePointZ BaseField.{u} := by
        dsimp only [pt]
        rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
        exact Category.comp_id (hessePointZ BaseField.{u})
      rw [← spec_comp_apply, hcomp]
      exact hessePointZ_mem_DZ.{u}
    have hInt : AlgebraicGeometry.IsIntegral (𝟙_ (Over HesseBase.{u}) ⊗ hesseGX.{u}).left := by
      have e : (𝟙_ (Over HesseBase.{u}) ⊗ hesseGX.{u}).left ≅ hesseCurve BaseField.{u} :=
        (Over.forget _).mapIso (λ_ hesseGX.{u})
      have : Nonempty (𝟙_ (Over HesseBase.{u}) ⊗ hesseGX.{u}).left :=
        Nonempty.map e.inv inferInstance
      exact isIntegral_of_isOpenImmersion e.hom
    have : LocallyOfFiniteType
        ((hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) := by
      change LocallyOfFiniteType
        ((hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseGX.{u}.hom)
      rw [Over.w]; dsimp; infer_instance
    refine AlgebraicGeometry.ext_of_apply_eq (hesseToSpec BaseField.{u}) S
      hS_open.isLocallyClosed (dense_of_isOpen_nonempty hS_open hS_ne) (fun x hxS hx ↦ ?_)
      (by
        change (hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseGX.{u}.hom =
          (λ_ hesseGX.{u}).hom.left ≫ hesseGX.{u}.hom
        rw [Over.w, Over.w])
    let P := pointOfClosedPoint
      ((hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
    have hP_toSpec : (P ≫ (λ_ hesseGX.{u}).hom.left) ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
      have h := pointOfClosedPoint_comp
        ((hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
      have hw : (hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseGX.{u}.hom =
          (λ_ hesseGX.{u}).hom.left ≫ hesseGX.{u}.hom := by
        rw [Over.w, Over.w]
      change (P ≫ (λ_ hesseGX.{u}).hom.left) ≫ hesseGX.{u}.hom = 𝟙 _
      rw [Category.assoc, ← hw]
      exact h
    have hP_mem : (P ≫ (λ_ hesseGX.{u}).hom.left)
        (IsLocalRing.closedPoint BaseField.{u}) ∈
        Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) := by
      have hPx : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
      rw [spec_comp_apply, hPx]
      exact hxS
    obtain ⟨a, b, hab, hP2⟩ := hessePoint_in_DZ _ hP_toSpec hP_mem
    have hPtEq : P ≫ (hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left =
        P ≫ (λ_ hesseGX.{u}).hom.left := by
      have hL : P ≫ (hesseOneOver ▷ hesseGX.{u}).left =
          Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
            (hessePointInChart (0 : Fin 3) 1 (-1) 0 (by ring) (by simp))
            (hessePointInChart (2 : Fin 3) a b 1 hab (by simp))
            ((hessePointInChart_comp_toSpec ..).trans
              (hessePointInChart_comp_toSpec ..).symm) := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Over.whiskerRight_left_fst, Limits.pullback.lift_fst,
            ← hesseOne_eq_pointInChart]
          have hid : P ≫ Limits.pullback.fst (𝟙_ (Over HesseBase.{u})).hom hesseGX.{u}.hom =
              𝟙 HesseBase.{u} := by
            have h := pointOfClosedPoint_comp
              ((hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
            change P ≫ (hesseOneOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseGX.{u}.hom = 𝟙 _ at h
            rw [Over.w] at h
            have h2 : (𝟙_ (Over HesseBase.{u}) ⊗ hesseGX.{u}).hom =
                Limits.pullback.fst (𝟙_ (Over HesseBase.{u})).hom hesseGX.{u}.hom ≫
                  (𝟙_ (Over HesseBase.{u})).hom := rfl
            rw [h2] at h
            simpa [Category.assoc] using h
          rw [← Category.assoc, hid, Category.id_comp]; rfl
        · rw [Category.assoc, Over.whiskerRight_left_snd, Limits.pullback.lift_snd]
          exact hP2
      rw [Over.comp_left, ← Category.assoc, hL]
      change Limits.pullback.lift _ _ _ ≫ hesseMulHom.{u} = P ≫ (λ_ hesseGX.{u}).hom.left
      have hA1 := hesseMulHom_apply_A1 (i := 0) (j := 2) (c := 2)
        (x₁ := (1 : BaseField.{u})) (y₁ := (-1 : BaseField.{u})) (z₁ := (0 : BaseField.{u}))
        (x₂ := a) (y₂ := b) (z₂ := 1) (by ring) hab
        (by simp [Matrix.cons_val_zero]) (by simp [Matrix.cons_val])
        (by simp [hesseA1, Matrix.cons_val])
      rw [hA1, hP2]
      refine hessePointInChart_eq _ _ _ _ ?_ ?_ ?_ <;> (simp only [hesseA1]; ring)
    have hq_pt : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
    have happ := congrArg (fun f ↦ f (IsLocalRing.closedPoint BaseField.{u})) hPtEq
    rw [spec_comp_apply, spec_comp_apply, hq_pt] at happ
    exact happ
  mul_one := by
    ext1
    let S : Set (hesseGX.{u} ⊗ 𝟙_ (Over HesseBase.{u})).left :=
      (ρ_ hesseGX.{u}).hom.left ⁻¹'
        (Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)).1
    have hS_open : IsOpen S :=
      (Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)).2.preimage
        (ρ_ hesseGX.{u}).hom.left.continuous
    have hS_ne : S.Nonempty := by
      let pt : Spec (.of BaseField.{u}) ⟶ (hesseGX.{u} ⊗ 𝟙_ (Over HesseBase.{u})).left :=
        hessePointZ BaseField.{u} ≫ (ρ_ hesseGX.{u}).inv.left
      refine ⟨pt (IsLocalRing.closedPoint BaseField.{u}), ?_⟩
      change (ρ_ hesseGX.{u}).hom.left (pt (IsLocalRing.closedPoint BaseField.{u})) ∈
        Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
      have hcomp : pt ≫ (ρ_ hesseGX.{u}).hom.left = hessePointZ BaseField.{u} := by
        dsimp only [pt]
        rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
        exact Category.comp_id (hessePointZ BaseField.{u})
      rw [← spec_comp_apply, hcomp]
      exact hessePointZ_mem_DZ.{u}
    have hInt : AlgebraicGeometry.IsIntegral (hesseGX.{u} ⊗ 𝟙_ (Over HesseBase.{u})).left := by
      have e : (hesseGX.{u} ⊗ 𝟙_ (Over HesseBase.{u})).left ≅ hesseCurve BaseField.{u} :=
        (Over.forget _).mapIso (ρ_ hesseGX.{u})
      have : Nonempty (hesseGX.{u} ⊗ 𝟙_ (Over HesseBase.{u})).left :=
        Nonempty.map e.inv inferInstance
      exact isIntegral_of_isOpenImmersion e.hom
    have : LocallyOfFiniteType
        ((hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) := by
      change LocallyOfFiniteType
        ((hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseGX.{u}.hom)
      rw [Over.w]; dsimp; infer_instance
    refine AlgebraicGeometry.ext_of_apply_eq (hesseToSpec BaseField.{u}) S
      hS_open.isLocallyClosed (dense_of_isOpen_nonempty hS_open hS_ne) (fun x hxS hx ↦ ?_)
      (by
        change (hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseGX.{u}.hom =
          (ρ_ hesseGX.{u}).hom.left ≫ hesseGX.{u}.hom
        rw [Over.w, Over.w])
    let P := pointOfClosedPoint
      ((hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
    have hP_toSpec : (P ≫ (ρ_ hesseGX.{u}).hom.left) ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
      have h := pointOfClosedPoint_comp
        ((hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
      have hw : (hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseGX.{u}.hom =
          (ρ_ hesseGX.{u}).hom.left ≫ hesseGX.{u}.hom := by
        rw [Over.w, Over.w]
      change (P ≫ (ρ_ hesseGX.{u}).hom.left) ≫ hesseGX.{u}.hom = 𝟙 _
      rw [Category.assoc, ← hw]
      exact h
    have hP_mem : (P ≫ (ρ_ hesseGX.{u}).hom.left)
        (IsLocalRing.closedPoint BaseField.{u}) ∈
        Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) := by
      have hPx : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
      rw [spec_comp_apply, hPx]
      exact hxS
    obtain ⟨a, b, hab, hP1⟩ := hessePoint_in_DZ _ hP_toSpec hP_mem
    have hPtEq : P ≫ (hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left =
        P ≫ (ρ_ hesseGX.{u}).hom.left := by
      have hL : P ≫ (hesseGX.{u} ◁ hesseOneOver).left =
          Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
            (hessePointInChart (2 : Fin 3) a b 1 hab (by simp))
            (hessePointInChart (0 : Fin 3) 1 (-1) 0 (by ring) (by simp))
            ((hessePointInChart_comp_toSpec ..).trans
              (hessePointInChart_comp_toSpec ..).symm) := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Over.whiskerLeft_left_fst, Limits.pullback.lift_fst]
          exact hP1
        · rw [Category.assoc, Over.whiskerLeft_left_snd, Limits.pullback.lift_snd,
            ← hesseOne_eq_pointInChart]
          have hid : P ≫ Limits.pullback.snd hesseGX.{u}.hom (𝟙_ (Over HesseBase.{u})).hom =
              𝟙 HesseBase.{u} := by
            have h := pointOfClosedPoint_comp
              ((hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
            change P ≫ (hesseGX.{u} ◁ hesseOneOver ≫ hesseMulOver).left ≫ hesseGX.{u}.hom = 𝟙 _ at h
            rw [Over.w] at h
            have h2 : (hesseGX.{u} ⊗ 𝟙_ (Over HesseBase.{u})).hom =
                Limits.pullback.snd hesseGX.{u}.hom (𝟙_ (Over HesseBase.{u})).hom ≫
                  (𝟙_ (Over HesseBase.{u})).hom := Limits.pullback.condition
            rw [h2] at h
            simpa [Category.assoc] using h
          rw [← Category.assoc, hid, Category.id_comp]; rfl
      rw [Over.comp_left, ← Category.assoc, hL]
      change Limits.pullback.lift _ _ _ ≫ hesseMulHom.{u} = P ≫ (ρ_ hesseGX.{u}).hom.left
      have hA1 := hesseMulHom_apply_A1 (i := 2) (j := 0) (c := 2)
        (x₁ := a) (y₁ := b) (z₁ := 1)
        (x₂ := (1 : BaseField.{u})) (y₂ := (-1 : BaseField.{u})) (z₂ := (0 : BaseField.{u}))
        hab (by ring)
        (by simp [Matrix.cons_val]) (by simp [Matrix.cons_val_zero])
        (by simp [hesseA1, Matrix.cons_val])
      rw [hA1, hP1]
      refine hessePointInChart_eq _ _ _ _ ?_ ?_ ?_ <;> (simp only [hesseA1]; ring)
    have hq_pt : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
    have happ := congrArg (fun f ↦ f (IsLocalRing.closedPoint BaseField.{u})) hPtEq
    rw [spec_comp_apply, spec_comp_apply, hq_pt] at happ
    exact happ
  mul_assoc := by
    ext1
    let p12 : ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).left ⟶
        (hesseGX.{u} ⊗ hesseGX.{u}).left := (fst (hesseGX.{u} ⊗ hesseGX.{u}) hesseGX.{u}).left
    let p23 : ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).left ⟶
        (hesseGX.{u} ⊗ hesseGX.{u}).left :=
      ((α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom ≫
        snd hesseGX.{u} (hesseGX.{u} ⊗ hesseGX.{u})).left
    let p12_3 : ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).left ⟶
        (hesseGX.{u} ⊗ hesseGX.{u}).left := (hesseMulOver ▷ hesseGX.{u}).left
    let p1_23 : ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).left ⟶
        (hesseGX.{u} ⊗ hesseGX.{u}).left :=
      ((α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom ≫ (hesseGX.{u} ◁ hesseMulOver)).left
    let S : Set ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).left :=
      p12 ⁻¹' assocGoodPairOpen.{u} ∩ p23 ⁻¹' assocGoodPairOpen.{u} ∩
        p12_3 ⁻¹' assocGoodPairOpen.{u} ∩ p1_23 ⁻¹' assocGoodPairOpen.{u}
    have hS_open : IsOpen S :=
      (((assocGoodPairOpen_isOpen.preimage p12.continuous).inter
        (assocGoodPairOpen_isOpen.preimage p23.continuous)).inter
        (assocGoodPairOpen_isOpen.preimage p12_3.continuous)).inter
        (assocGoodPairOpen_isOpen.preimage p1_23.continuous)
    -- Exhibit concrete witness `((-1,0,1), (a,1,1), (-1,0,1))` with `a³ = -2` showing `S.Nonempty`
    have hS_ne : S.Nonempty := by
      have hdeg : (Polynomial.X ^ 3 + Polynomial.C (2 : BaseField.{u})).degree ≠ 0 := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · rw [Polynomial.degree_X_pow]; decide
        · rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdeg
      have ha3 : a ^ 3 + 1 ^ 3 + 1 ^ 3 = 0 := by
        have h : a ^ 3 + 2 = 0 := by simpa [Polynomial.IsRoot] using ha
        linear_combination h
      have ha_ne : a ≠ 0 := by
        intro h0; subst h0; norm_num at ha3
      let P1 := hessePointInChart (2 : Fin 3) (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
      let P2 := hessePointInChart (2 : Fin 3) a 1 1 ha3 (by simp)
      have hP1c : P1 ≫ hesseToSpec BaseField.{u} = 𝟙 _ := hessePointInChart_comp_toSpec ..
      have hP2c : P2 ≫ hesseToSpec BaseField.{u} = 𝟙 _ := hessePointInChart_comp_toSpec ..
      have ha_inv_cub : a⁻¹ ^ 3 + a⁻¹ ^ 3 + 1 ^ 3 = 0 := by
        field_simp [ha_ne]
        linear_combination ha3
      let P12 : Spec (.of BaseField.{u}) ⟶ (hesseGX.{u} ⊗ hesseGX.{u}).left :=
        Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
          P1 P2 (hP1c.trans hP2c.symm)
      let P123 : Spec (.of BaseField.{u}) ⟶ ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).left :=
        Limits.pullback.lift (f := (hesseGX.{u} ⊗ hesseGX.{u}).hom) (g := hesseGX.{u}.hom)
          P12 P1 (by
            change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫
              hesseToSpec BaseField.{u} = P1 ≫ hesseToSpec BaseField.{u}
            rw [Limits.pullback.lift_fst_assoc])
      refine ⟨P123 (IsLocalRing.closedPoint BaseField.{u}), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · -- `(P1, P2) ∈ assocGoodPairOpen` since `a*1 - (-1)*0 = a ≠ 0`
        change (P123 ≫ p12) (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u}
        have h : P123 ≫ p12 = P12 := Limits.pullback.lift_fst _ _ _
        rw [h]
        exact (mem_assocGoodPairOpen_iff P1 P2 hP1c hP2c).mpr
          ⟨-1, 0, a, 1, by ring, ha3, rfl, rfl, by simpa using ha_ne⟩
      · -- `(P2, P1) ∈ assocGoodPairOpen` since `(-1)*0 - a*1 = -a ≠ 0`
        change (P123 ≫ p23) (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u}
        have h : P123 ≫ p23 = Limits.pullback.lift (f := hesseGX.{u}.hom)
            (g := hesseGX.{u}.hom) P2 P1 (hP2c.trans hP1c.symm) := by
          apply Limits.pullback.hom_ext
          · dsimp only [P123, P12, p23]
            rw [Limits.pullback.lift_fst, Category.assoc, Over.comp_left, Category.assoc]
            change Limits.pullback.lift _ _ _ ≫
                (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
                Limits.pullback.snd hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom ≫
                Limits.pullback.fst hesseGX.{u}.hom hesseGX.{u}.hom = P2
            rw [hesse_assoc_snd_fst, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]
          · dsimp only [P123, P12, p23]
            rw [Limits.pullback.lift_snd, Category.assoc, Over.comp_left, Category.assoc]
            change Limits.pullback.lift _ _ _ ≫
                (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
                Limits.pullback.snd hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom ≫
                Limits.pullback.snd hesseGX.{u}.hom hesseGX.{u}.hom = P1
            rw [hesse_assoc_snd_snd, Limits.pullback.lift_snd]
        rw [h]
        exact (mem_assocGoodPairOpen_iff P2 P1 hP2c hP1c).mpr
          ⟨a, 1, -1, 0, ha3, by ring, rfl, rfl, by simpa using neg_ne_zero.mpr ha_ne⟩
      · -- `(P1 + P2, P1) ∈ assocGoodPairOpen`: `P1 + P2 = (1, 1, a) = (a⁻¹, a⁻¹, 1)`
        change (P123 ≫ p12_3) (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u}
        let Pa := hessePointInChart (2 : Fin 3) a⁻¹ a⁻¹ 1 ha_inv_cub (by simp)
        have hPac : Pa ≫ hesseToSpec BaseField.{u} = 𝟙 _ := hessePointInChart_comp_toSpec ..
        have hmul12 : P12 ≫ hesseMulHom.{u} = Pa := by
          rw [hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 2) (by ring) ha3 (by simp) (by simp)
            (by simpa [hesseA1] using ha_ne)]
          refine hessePointInChart_eq _ _ _ _ ?_ ?_ ?_ <;>
            simp only [hesseA1] <;> field_simp [ha_ne] <;> ring
        have h : P123 ≫ p12_3 = Limits.pullback.lift (f := hesseGX.{u}.hom)
            (g := hesseGX.{u}.hom) Pa P1 (hPac.trans hP1c.symm) := by
          apply Limits.pullback.hom_ext
          · rw [Limits.pullback.lift_fst, Category.assoc, Over.whiskerRight_left_fst,
              ← Category.assoc]
            change (P123 ≫ Limits.pullback.fst _ _) ≫ hesseMulHom.{u} = Pa
            rw [Limits.pullback.lift_fst]
            exact hmul12
          · rw [Limits.pullback.lift_snd, Category.assoc, Over.whiskerRight_left_snd]
            exact Limits.pullback.lift_snd _ _ _
        rw [h]
        exact (mem_assocGoodPairOpen_iff Pa P1 hPac hP1c).mpr
          ⟨a⁻¹, a⁻¹, -1, 0, ha_inv_cub, by ring, rfl, rfl, by
            simpa using neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha_ne) (inv_ne_zero ha_ne))⟩
      · -- `(P1, P2 + P1) ∈ assocGoodPairOpen`: `P2 + P1 = (-1, -1, -a) = (a⁻¹, a⁻¹, 1)`
        change (P123 ≫ p1_23) (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u}
        let Pa := hessePointInChart (2 : Fin 3) a⁻¹ a⁻¹ 1 ha_inv_cub (by simp)
        have hPac : Pa ≫ hesseToSpec BaseField.{u} = 𝟙 _ := hessePointInChart_comp_toSpec ..
        have hmul21 : Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
            P2 P1 (hP2c.trans hP1c.symm) ≫ hesseMulHom.{u} = Pa := by
          rw [hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 2) ha3 (by ring) (by simp) (by simp)
            (by simpa [hesseA1] using neg_ne_zero.mpr ha_ne)]
          refine hessePointInChart_eq _ _ _ _ ?_ ?_ ?_ <;>
            simp only [hesseA1] <;> field_simp [ha_ne] <;> ring
        have h : P123 ≫ p1_23 = Limits.pullback.lift (f := hesseGX.{u}.hom)
            (g := hesseGX.{u}.hom) P1 Pa (hP1c.trans hPac.symm) := by
          apply Limits.pullback.hom_ext
          · dsimp only [p1_23]
            rw [Limits.pullback.lift_fst, Category.assoc, Over.comp_left, Category.assoc,
              Over.whiskerLeft_left_fst, hesse_assoc_fst]
            simp only [P123, P12, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
          · have h21 : P123 ≫ (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
                Limits.pullback.snd hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom =
                Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
                  P2 P1 (hP2c.trans hP1c.symm) := by
              apply Limits.pullback.hom_ext
              · rw [Limits.pullback.lift_fst, Category.assoc, Category.assoc, hesse_assoc_snd_fst]
                simp only [P123, P12, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]
              · rw [Limits.pullback.lift_snd, Category.assoc, Category.assoc, hesse_assoc_snd_snd]
                exact Limits.pullback.lift_snd _ _ _
            dsimp only [p1_23]
            rw [Limits.pullback.lift_snd, Category.assoc, Over.comp_left, Category.assoc,
              Over.whiskerLeft_left_snd, ← Category.assoc, ← Category.assoc]
            change (P123 ≫ (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
              Limits.pullback.snd _ _) ≫ hesseMulHom.{u} = Pa
            rw [h21]
            exact hmul21
        rw [h]
        exact (mem_assocGoodPairOpen_iff P1 Pa hP1c hPac).mpr
          ⟨-1, 0, a⁻¹, a⁻¹, by ring, ha_inv_cub, rfl, rfl, by
            simpa using mul_ne_zero (inv_ne_zero ha_ne) (inv_ne_zero ha_ne)⟩
    have : LocallyOfFiniteType
        ((hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) := by
      change LocallyOfFiniteType
        ((hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseGX.{u}.hom)
      rw [Over.w]; dsimp; infer_instance
    refine AlgebraicGeometry.ext_of_apply_eq (hesseToSpec BaseField.{u}) S
      hS_open.isLocallyClosed (dense_of_isOpen_nonempty hS_open hS_ne) (fun x hxS hx ↦ ?_)
      (by
        change (hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseGX.{u}.hom =
          ((α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom ≫
            (hesseGX.{u} ◁ hesseMulOver) ≫ hesseMulOver).left ≫ hesseGX.{u}.hom
        rw [Over.w, Over.w])
    let Q := pointOfClosedPoint
      ((hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
    have hQ_toSpec : Q ≫ ((hesseGX.{u} ⊗ hesseGX.{u}) ⊗ hesseGX.{u}).hom = 𝟙 _ := by
      have h := pointOfClosedPoint_comp
        ((hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseToSpec BaseField.{u}) x hx
      change Q ≫ (hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left ≫ hesseGX.{u}.hom = 𝟙 _ at h
      rwa [Over.w] at h
    let P1 : Spec (.of BaseField.{u}) ⟶ hesseCurve BaseField.{u} :=
      Q ≫ p12 ≫ Limits.pullback.fst _ _
    let P2 : Spec (.of BaseField.{u}) ⟶ hesseCurve BaseField.{u} :=
      Q ≫ p12 ≫ Limits.pullback.snd _ _
    let P3 : Spec (.of BaseField.{u}) ⟶ hesseCurve BaseField.{u} :=
      Q ≫ Limits.pullback.snd _ _
    have hP1s : P1 ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
      simpa [P1, p12] using hQ_toSpec
    have hP2s : P2 ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
      have : Limits.pullback.snd (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) ≫
          hesseToSpec BaseField.{u} =
          Limits.pullback.fst (hesseToSpec BaseField.{u}) (hesseToSpec BaseField.{u}) ≫
          hesseToSpec BaseField.{u} := Limits.pullback.condition.symm
      simpa [P2, p12, Category.assoc, this] using hQ_toSpec
    have hP3s : P3 ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
      dsimp only [P3]
      rw [Category.assoc]
      change Q ≫ Limits.pullback.snd (hesseGX.{u} ⊗ hesseGX.{u}).hom hesseGX.{u}.hom ≫
        hesseGX.{u}.hom = 𝟙 _
      rw [← Limits.pullback.condition]
      exact hQ_toSpec
    have hQ12 : Q ≫ p12 =
        Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
          P1 P2 (hP1s.trans hP2s.symm) := by
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]; rfl
      · rw [Limits.pullback.lift_snd]; rfl
    have hQ23 : Q ≫ p23 =
        Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
          P2 P3 (hP2s.trans hP3s.symm) := by
      apply Limits.pullback.hom_ext
      · dsimp only [p23]
        rw [Limits.pullback.lift_fst, Category.assoc, Over.comp_left, Category.assoc]
        change Q ≫ (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
            Limits.pullback.snd hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom ≫
            Limits.pullback.fst hesseGX.{u}.hom hesseGX.{u}.hom = P2
        rw [hesse_assoc_snd_fst]; rfl
      · dsimp only [p23]
        rw [Limits.pullback.lift_snd, Category.assoc, Over.comp_left, Category.assoc]
        change Q ≫ (α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom.left ≫
            Limits.pullback.snd hesseGX.{u}.hom (hesseGX.{u} ⊗ hesseGX.{u}).hom ≫
            Limits.pullback.snd hesseGX.{u}.hom hesseGX.{u}.hom = P3
        rw [hesse_assoc_snd_snd]
    have hQx : Q (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
    rcases hxS with ⟨⟨⟨hx12, hx23⟩, hx12_3⟩, hx1_23⟩
    have hmem12 : Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
        P1 P2 (hP1s.trans hP2s.symm)
        (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u} := by
      have hpt : (Q ≫ p12) (IsLocalRing.closedPoint BaseField.{u}) = p12 x := by
        rw [spec_comp_apply, hQx]
      rw [← hQ12, hpt]; exact hx12
    have hmem23 : Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
        P2 P3 (hP2s.trans hP3s.symm)
        (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u} := by
      have hpt : (Q ≫ p23) (IsLocalRing.closedPoint BaseField.{u}) = p23 x := by
        rw [spec_comp_apply, hQx]
      rw [← hQ23, hpt]; exact hx23
    obtain ⟨x₁, y₁, x₂, y₂, h₁, h₂, hP1_eq, hP2_eq, hz12⟩ :=
      (mem_assocGoodPairOpen_iff P1 P2 hP1s hP2s).mp hmem12
    obtain ⟨x₂', y₂', x₃, y₃, h₂', h₃, hP2_eq', hP3_eq, hz23'⟩ :=
      (mem_assocGoodPairOpen_iff P2 P3 hP2s hP3s).mp hmem23
    -- Since both `hP2_eq` and `hP2_eq'` normalize `z₂ = 1`, `(x₂', y₂') = (x₂, y₂)`!
    have hx2_eq : x₂ = x₂' ∧ y₂ = y₂' := by
      have hp := hessePointInChart_coords_prop h₂ h₂' (by simp) (by simp)
        (hP2_eq.symm.trans hP2_eq')
      exact ⟨by linear_combination hp.2.1, by linear_combination hp.2.2⟩
    rcases hx2_eq with ⟨rfl, rfl⟩
    let p₁₂ := hesseA1 x₁ y₁ 1 x₂ y₂ 1
    let p₂₃ := hesseA1 x₂ y₂ 1 x₃ y₃ 1
    let lhs := hesseA1 p₁₂.1 p₁₂.2.1 p₁₂.2.2 x₃ y₃ 1
    let rhs := hesseA1 x₁ y₁ 1 p₂₃.1 p₂₃.2.1 p₂₃.2.2
    have hp12_z : p₁₂.2.2 ≠ 0 := by simpa [p₁₂, hesseA1] using hz12
    have hp23_z : p₂₃.2.2 ≠ 0 := by simpa [p₂₃, hesseA1] using hz23'
    have hP12_mul : Q ≫ p12 ≫ hesseMulHom.{u} =
        hessePointInChart (2 : Fin 3) p₁₂.1 p₁₂.2.1 p₁₂.2.2 (hesseA1_on_curve h₁ h₂)
          (by simpa using hp12_z) := by
      rw [← Category.assoc, hQ12, pullback_lift_congr hP1_eq hP2_eq]
      exact hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 2) h₁ h₂ (by simp) (by simp)
        (by simpa using hp12_z)
    have hP23_mul : Q ≫ p23 ≫ hesseMulHom.{u} =
        hessePointInChart (2 : Fin 3) p₂₃.1 p₂₃.2.1 p₂₃.2.2 (hesseA1_on_curve h₂ h₃)
          (by simpa using hp23_z) := by
      rw [← Category.assoc, hQ23, pullback_lift_congr hP2_eq hP3_eq]
      exact hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 2) h₂ h₃ (by simp) (by simp)
        (by simpa using hp23_z)
    -- Extract `lhs.2.2 ≠ 0` from `hx12_3` and `rhs.2.2 ≠ 0` from `hx1_23`
    have hQ12_3 : Q ≫ p12_3 =
        Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
          (hessePointInChart (2 : Fin 3) p₁₂.1 p₁₂.2.1 p₁₂.2.2 (hesseA1_on_curve h₁ h₂)
            (by simpa using hp12_z))
          P3 ((hessePointInChart_comp_toSpec ..).trans hP3s.symm) := by
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, Category.assoc, Over.whiskerRight_left_fst, ← Category.assoc]
        exact hP12_mul
      · rw [Limits.pullback.lift_snd, Category.assoc, Over.whiskerRight_left_snd]
    have hmem_lhs : Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
        (hessePointInChart (2 : Fin 3) p₁₂.1 p₁₂.2.1 p₁₂.2.2 (hesseA1_on_curve h₁ h₂)
          (by simpa using hp12_z))
        P3 ((hessePointInChart_comp_toSpec ..).trans hP3s.symm)
        (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u} := by
      have hpt : (Q ≫ p12_3) (IsLocalRing.closedPoint BaseField.{u}) = p12_3 x := by
        rw [spec_comp_apply, hQx]
      rw [← hQ12_3, hpt]; exact hx12_3
    obtain ⟨u₁, v₁, x₃', y₃', hu₁, h₃', h12_norm, hP3_norm, hzlhs_norm⟩ :=
      (mem_assocGoodPairOpen_iff _ P3 (hessePointInChart_comp_toSpec ..) hP3s).mp hmem_lhs
    have hnorm12 : u₁ = p₁₂.1 / p₁₂.2.2 ∧ v₁ = p₁₂.2.1 / p₁₂.2.2 := by
      have hp := hessePointInChart_coords_prop (hesseA1_on_curve h₁ h₂) hu₁
        (by simpa using hp12_z) (by simp) h12_norm
      exact ⟨by field_simp [hp12_z]; linear_combination -hp.2.1,
        by field_simp [hp12_z]; linear_combination -hp.2.2⟩
    have hx3_norm : x₃ = x₃' ∧ y₃ = y₃' := by
      have hp := hessePointInChart_coords_prop h₃ h₃' (by simp) (by simp)
        (hP3_eq.symm.trans hP3_norm)
      exact ⟨by linear_combination hp.2.1, by linear_combination hp.2.2⟩
    have hlhs_z : lhs.2.2 ≠ 0 := by
      rcases hnorm12 with ⟨rfl, rfl⟩; rcases hx3_norm with ⟨rfl, rfl⟩
      have hfac : x₃ * y₃ - (p₁₂.1 / p₁₂.2.2) * (p₁₂.2.1 / p₁₂.2.2) =
          lhs.2.2 / p₁₂.2.2 ^ 2 := by
        simp only [lhs, hesseA1]; field_simp [hp12_z]
      rw [hfac] at hzlhs_norm
      intro h0; rw [h0, zero_div] at hzlhs_norm; exact hzlhs_norm rfl
    have hQ1_23 : Q ≫ p1_23 =
        Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom) P1
          (hessePointInChart (2 : Fin 3) p₂₃.1 p₂₃.2.1 p₂₃.2.2 (hesseA1_on_curve h₂ h₃)
            (by simpa using hp23_z))
          (hP1s.trans (hessePointInChart_comp_toSpec ..).symm) := by
      apply Limits.pullback.hom_ext
      · dsimp only [p1_23]
        rw [Limits.pullback.lift_fst, Category.assoc, Over.comp_left, Category.assoc,
          Over.whiskerLeft_left_fst, hesse_assoc_fst]
        rfl
      · dsimp only [p1_23]
        rw [Limits.pullback.lift_snd, Category.assoc, Over.comp_left, Category.assoc,
          Over.whiskerLeft_left_snd, ← Category.assoc, ← Category.assoc]
        exact hP23_mul
    have hmem_rhs : Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom) P1
        (hessePointInChart (2 : Fin 3) p₂₃.1 p₂₃.2.1 p₂₃.2.2 (hesseA1_on_curve h₂ h₃)
          (by simpa using hp23_z))
        (hP1s.trans (hessePointInChart_comp_toSpec ..).symm)
        (IsLocalRing.closedPoint BaseField.{u}) ∈ assocGoodPairOpen.{u} := by
      have hpt : (Q ≫ p1_23) (IsLocalRing.closedPoint BaseField.{u}) = p1_23 x := by
        rw [spec_comp_apply, hQx]
      rw [← hQ1_23, hpt]; exact hx1_23
    obtain ⟨x₁', y₁', u₂, v₂, h₁', hu₂, hP1_norm, h23_norm, hzrhs_norm⟩ :=
      (mem_assocGoodPairOpen_iff P1 _ hP1s (hessePointInChart_comp_toSpec ..)).mp hmem_rhs
    have hnorm23 : u₂ = p₂₃.1 / p₂₃.2.2 ∧ v₂ = p₂₃.2.1 / p₂₃.2.2 := by
      have hp := hessePointInChart_coords_prop (hesseA1_on_curve h₂ h₃) hu₂
        (by simpa using hp23_z) (by simp) h23_norm
      exact ⟨by field_simp [hp23_z]; linear_combination -hp.2.1,
        by field_simp [hp23_z]; linear_combination -hp.2.2⟩
    have hx1_norm : x₁ = x₁' ∧ y₁ = y₁' := by
      have hp := hessePointInChart_coords_prop h₁ h₁' (by simp) (by simp)
        (hP1_eq.symm.trans hP1_norm)
      exact ⟨by linear_combination hp.2.1, by linear_combination hp.2.2⟩
    have hrhs_z : rhs.2.2 ≠ 0 := by
      rcases hnorm23 with ⟨rfl, rfl⟩; rcases hx1_norm with ⟨rfl, rfl⟩
      have hfac : (p₂₃.1 / p₂₃.2.2) * (p₂₃.2.1 / p₂₃.2.2) - x₁ * y₁ =
          rhs.2.2 / p₂₃.2.2 ^ 2 := by
        simp only [rhs, hesseA1]; field_simp [hp23_z]
      rw [hfac] at hzrhs_norm
      intro h0; rw [h0, zero_div] at hzrhs_norm; exact hzrhs_norm rfl
    have hPtEq : Q ≫ (hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left =
        Q ≫ ((α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom ≫
          (hesseGX.{u} ◁ hesseMulOver) ≫ hesseMulOver).left := by
      have hLHS : Q ≫ (hesseMulOver ▷ hesseGX.{u} ≫ hesseMulOver).left =
          hessePointInChart (2 : Fin 3) lhs.1 lhs.2.1 lhs.2.2
            (hesseA1_on_curve (hesseA1_on_curve h₁ h₂) h₃) (by simpa using hlhs_z) := by
        rw [Over.comp_left, ← Category.assoc]
        change (Q ≫ p12_3) ≫ hesseMulHom.{u} = _
        rw [hQ12_3, pullback_lift_congr rfl hP3_eq]
        exact hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 2) (hesseA1_on_curve h₁ h₂) h₃
          (by simpa using hp12_z) (by simp) (by simpa using hlhs_z)
      have hRHS : Q ≫ ((α_ hesseGX.{u} hesseGX.{u} hesseGX.{u}).hom ≫
          (hesseGX.{u} ◁ hesseMulOver) ≫ hesseMulOver).left =
          hessePointInChart (2 : Fin 3) rhs.1 rhs.2.1 rhs.2.2
            (hesseA1_on_curve h₁ (hesseA1_on_curve h₂ h₃)) (by simpa using hrhs_z) := by
        rw [Over.comp_left, Over.comp_left, ← Category.assoc, ← Category.assoc]
        change (Q ≫ p1_23) ≫ hesseMulHom.{u} = _
        rw [hQ1_23, pullback_lift_congr hP1_eq rfl]
        exact hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 2) h₁ (hesseA1_on_curve h₂ h₃)
          (by simp) (by simpa using hp23_z) (by simpa using hrhs_z)
      rw [hLHS, hRHS]
      have h02 := hesseA1_assoc_02 (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
      have h12 := hesseA1_assoc_12 (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
      have h01 : lhs.1 * rhs.2.1 = lhs.2.1 * rhs.1 := by
        have h : rhs.2.2 * (lhs.1 * rhs.2.1 - lhs.2.1 * rhs.1) = 0 := by
          linear_combination rhs.2.1 * h02 - rhs.1 * h12
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hrhs_z)
      exact hessePointInChart_eq _ _ _ _ h01 h02 h12
    have hq_pt : Q (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
    have happ := congrArg (fun f ↦ f (IsLocalRing.closedPoint BaseField.{u})) hPtEq
    rw [spec_comp_apply, spec_comp_apply, hq_pt] at happ
    exact happ

noncomputable instance hesseGrpObj : GrpObj hesseGX.{u} where
  toMonObj := hesseMonObj
  inv := hesseInvOver
  left_inv := by
    ext1
    let g : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) :=
      awayCoord BaseField.{u} 2 0 ^ 3 - awayCoord BaseField.{u} 2 1 ^ 3
    let ιg := Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) ≫
      Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
        (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one
    let S : Set (hesseCurve BaseField.{u}) := ιg.opensRange.1
    have hS_open : IsOpen S := ιg.opensRange.2
    have hS_ne : S.Nonempty := by
      let χ : Localization.Away g →+* BaseField.{u} :=
        IsLocalization.Away.lift (x := g) (g := evalAway 2 (-1) 0 1 (by ring) (by simp))
          (by
            have hv : evalAway 2 (-1 : BaseField.{u}) 0 1 (by ring) (by simp) g = -1 := by
              have h0 : evalAway (2 : Fin 3) (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
                  (awayCoord BaseField.{u} 2 0) = -1 := by
                simpa using evalAway_awayCoord 2 0 (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
              have h1 : evalAway (2 : Fin 3) (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
                  (awayCoord BaseField.{u} 2 1) = 0 := by
                simpa using evalAway_awayCoord 2 1 (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
              dsimp only [g]
              rw [RingHom.map_sub, RingHom.map_pow, RingHom.map_pow, h0, h1]
              norm_num
            rw [hv]; exact isUnit_iff_ne_zero.mpr (by norm_num))
      exact ⟨(Spec.map (CommRingCat.ofHom χ) ≫ ιg) (IsLocalRing.closedPoint BaseField.{u}),
        ⟨_, rfl⟩⟩
    have : LocallyOfFiniteType
        ((lift hesseInvOver (𝟙 hesseGX.{u}) ≫ MonObj.mul).left ≫ hesseToSpec BaseField.{u}) := by
      change LocallyOfFiniteType
        ((lift hesseInvOver (𝟙 hesseGX.{u}) ≫ MonObj.mul).left ≫ hesseGX.{u}.hom)
      rw [Over.w]; dsimp; infer_instance
    refine AlgebraicGeometry.ext_of_apply_eq (hesseToSpec BaseField.{u}) S
      hS_open.isLocallyClosed (dense_of_isOpen_nonempty hS_open hS_ne) (fun x hxS hx ↦ ?_)
      (by
        change (lift hesseInvOver (𝟙 hesseGX.{u}) ≫ MonObj.mul).left ≫ hesseGX.{u}.hom =
          (toUnit hesseGX.{u} ≫ MonObj.one).left ≫ hesseGX.{u}.hom
        rw [Over.w, Over.w])
    let P := pointOfClosedPoint
      ((lift hesseInvOver (𝟙 hesseGX.{u}) ≫ MonObj.mul).left ≫ hesseToSpec BaseField.{u}) x hx
    have hP_toSpec : P ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
      have h := pointOfClosedPoint_comp
        ((lift hesseInvOver (𝟙 hesseGX.{u}) ≫ MonObj.mul).left ≫ hesseToSpec BaseField.{u}) x hx
      change P ≫ (lift hesseInvOver (𝟙 hesseGX.{u}) ≫ MonObj.mul).left ≫ hesseGX.{u}.hom = 𝟙 _ at h
      rwa [Over.w] at h
    have hrange : Set.range P ⊆ Set.range ιg := by
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a (IsLocalRing.closedPoint BaseField.{u})]
      have hPx : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
      rw [hPx]; exact hxS
    let P' := IsOpenImmersion.lift ιg P hrange
    have hP'_fac : P' ≫ ιg = P := IsOpenImmersion.lift_fac ..
    have hmemZ : P (IsLocalRing.closedPoint BaseField.{u}) ∈
        Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) := by
      rw [← hP'_fac, ← Proj.opensRange_awayι (hesseGraded BaseField.{u})
        (hesseVar BaseField.{u} 2) (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one]
      exact ⟨_, rfl⟩
    obtain ⟨a, b, hab, hP_eq⟩ := hessePoint_in_DZ P hP_toSpec hmemZ
    have hne : a ^ 3 - b ^ 3 ≠ 0 := by
      let χ : Localization.Away g →+* BaseField.{u} := (Spec.preimage P').hom
      have hχ : χ.comp (algebraMap _ (Localization.Away g)) =
          evalAway (2 : Fin 3) a b 1 hab (by simp) := by
        have h1 : Spec.map (CommRingCat.ofHom (χ.comp (algebraMap _ (Localization.Away g)))) ≫
            Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
              (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one =
            hessePointInChart (2 : Fin 3) a b 1 hab (by simp) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
          change Spec.map (Spec.preimage P') ≫ _ ≫ _ = _
          rw [Spec.map_preimage]
          exact hP'_fac.trans hP_eq
        exact congrArg CommRingCat.Hom.hom (Spec.map_injective
          ((cancel_mono (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
            (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one)).mp h1))
      have hu : IsUnit (evalAway (2 : Fin 3) a b 1 hab (by simp) g) := by
        rw [← hχ]; exact (IsLocalization.Away.algebraMap_isUnit g).map χ
      have hv : evalAway (2 : Fin 3) a b 1 hab (by simp) g = a ^ 3 - b ^ 3 := by
        have h0 : evalAway (2 : Fin 3) a b 1 hab (by simp) (awayCoord BaseField.{u} 2 0) = a := by
          simpa using evalAway_awayCoord 2 0 a b 1 hab (by simp)
        have h1 : evalAway (2 : Fin 3) a b 1 hab (by simp) (awayCoord BaseField.{u} 2 1) = b := by
          simpa using evalAway_awayCoord 2 1 a b 1 hab (by simp)
        dsimp only [g]
        rw [RingHom.map_sub, RingHom.map_pow, RingHom.map_pow, h0, h1]
      rw [hv] at hu; exact hu.ne_zero
    have hPtEq : P ≫ (lift hesseInvOver (𝟙 hesseGX.{u}) ≫ MonObj.mul).left =
        P ≫ (toUnit hesseGX.{u} ≫ MonObj.one).left := by
      change P ≫ (lift hesseInvOver (𝟙 hesseGX.{u}) ≫ hesseMulOver).left =
        P ≫ (toUnit hesseGX.{u} ≫ hesseOneOver).left
      have h1ne : ![a, b, 1] (2 : Fin 3) ≠ 0 := one_ne_zero
      have h1ne' : ![b, a, 1] (2 : Fin 3) ≠ 0 := one_ne_zero
      have hL : P ≫ (lift hesseInvOver (𝟙 hesseGX.{u})).left =
          Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
            (hessePointInChart (2 : Fin 3) b a 1 (by linear_combination hab) h1ne')
            (hessePointInChart (2 : Fin 3) a b 1 hab h1ne)
            ((hessePointInChart_comp_toSpec ..).trans
              (hessePointInChart_comp_toSpec ..).symm) := by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst, Category.assoc]
          change P ≫ Limits.pullback.lift hesseInvOver.left (𝟙 _)
              (by rw [Over.w, Category.id_comp]) ≫ Limits.pullback.fst _ _ = _
          rw [Limits.pullback.lift_fst, hP_eq]
          exact hessePointInChart_comp_inv a b 1 hab one_ne_zero
        · rw [Limits.pullback.lift_snd, Category.assoc]
          change P ≫ Limits.pullback.lift hesseInvOver.left (𝟙 _)
              (by rw [Over.w, Category.id_comp]) ≫ Limits.pullback.snd _ _ = _
          rw [Limits.pullback.lift_snd, Category.comp_id]
          exact hP_eq
      rw [Over.comp_left, ← Category.assoc, hL]
      change Limits.pullback.lift _ _ _ ≫ hesseMulHom.{u} = _
      have hA1 := hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 0)
        (x₁ := b) (y₁ := a) (z₁ := 1) (x₂ := a) (y₂ := b) (z₂ := 1)
        (by linear_combination hab) hab h1ne' h1ne
        (by
          intro h0
          simp only [hesseA1, Matrix.cons_val_zero] at h0
          exact hne (by linear_combination h0))
      rw [hA1]
      have hR : P ≫ (toUnit hesseGX.{u} ≫ hesseOneOver).left =
          hessePointInChart (0 : Fin 3) 1 (-1) 0 (by ring) (by simp) := by
        rw [Over.comp_left, ← Category.assoc, ← hesseOne_eq_pointInChart]
        have htu : P ≫ (toUnit hesseGX.{u}).left = 𝟙 HesseBase.{u} := hP_toSpec
        rw [htu, Category.id_comp]; rfl
      rw [hR]
      refine hessePointInChart_eq _ _ _ _ ?_ ?_ ?_ <;> (simp only [hesseA1]; ring)
    have hq_pt : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
    have happ := congrArg (fun f ↦ f (IsLocalRing.closedPoint BaseField.{u})) hPtEq
    rw [spec_comp_apply, spec_comp_apply, hq_pt] at happ
    exact happ
  right_inv := by
    ext1
    let g : HomogeneousLocalization.Away (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) :=
      awayCoord BaseField.{u} 2 0 ^ 3 - awayCoord BaseField.{u} 2 1 ^ 3
    let ιg := Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) ≫
      Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
        (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one
    let S : Set (hesseCurve BaseField.{u}) := ιg.opensRange.1
    have hS_open : IsOpen S := ιg.opensRange.2
    have hS_ne : S.Nonempty := by
      let χ : Localization.Away g →+* BaseField.{u} :=
        IsLocalization.Away.lift (x := g) (g := evalAway 2 (-1) 0 1 (by ring) (by simp))
          (by
            have hv : evalAway 2 (-1 : BaseField.{u}) 0 1 (by ring) (by simp) g = -1 := by
              have h0 : evalAway (2 : Fin 3) (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
                  (awayCoord BaseField.{u} 2 0) = -1 := by
                simpa using evalAway_awayCoord 2 0 (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
              have h1 : evalAway (2 : Fin 3) (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
                  (awayCoord BaseField.{u} 2 1) = 0 := by
                simpa using evalAway_awayCoord 2 1 (-1 : BaseField.{u}) 0 1 (by ring) (by simp)
              dsimp only [g]
              rw [RingHom.map_sub, RingHom.map_pow, RingHom.map_pow, h0, h1]
              norm_num
            rw [hv]; exact isUnit_iff_ne_zero.mpr (by norm_num))
      exact ⟨(Spec.map (CommRingCat.ofHom χ) ≫ ιg) (IsLocalRing.closedPoint BaseField.{u}),
        ⟨_, rfl⟩⟩
    have : LocallyOfFiniteType
        ((lift (𝟙 hesseGX.{u}) hesseInvOver ≫ MonObj.mul).left ≫ hesseToSpec BaseField.{u}) := by
      change LocallyOfFiniteType
        ((lift (𝟙 hesseGX.{u}) hesseInvOver ≫ MonObj.mul).left ≫ hesseGX.{u}.hom)
      rw [Over.w]; dsimp; infer_instance
    refine AlgebraicGeometry.ext_of_apply_eq (hesseToSpec BaseField.{u}) S
      hS_open.isLocallyClosed (dense_of_isOpen_nonempty hS_open hS_ne) (fun x hxS hx ↦ ?_)
      (by
        change (lift (𝟙 hesseGX.{u}) hesseInvOver ≫ MonObj.mul).left ≫ hesseGX.{u}.hom =
          (toUnit hesseGX.{u} ≫ MonObj.one).left ≫ hesseGX.{u}.hom
        rw [Over.w, Over.w])
    let P := pointOfClosedPoint
      ((lift (𝟙 hesseGX.{u}) hesseInvOver ≫ MonObj.mul).left ≫ hesseToSpec BaseField.{u}) x hx
    have hP_toSpec : P ≫ hesseToSpec BaseField.{u} = 𝟙 _ := by
      have h := pointOfClosedPoint_comp
        ((lift (𝟙 hesseGX.{u}) hesseInvOver ≫ MonObj.mul).left ≫ hesseToSpec BaseField.{u}) x hx
      change P ≫ (lift (𝟙 hesseGX.{u}) hesseInvOver ≫ MonObj.mul).left ≫ hesseGX.{u}.hom = 𝟙 _ at h
      rwa [Over.w] at h
    have hrange : Set.range P ⊆ Set.range ιg := by
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a (IsLocalRing.closedPoint BaseField.{u})]
      have hPx : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
      rw [hPx]; exact hxS
    let P' := IsOpenImmersion.lift ιg P hrange
    have hP'_fac : P' ≫ ιg = P := IsOpenImmersion.lift_fac ..
    have hmemZ : P (IsLocalRing.closedPoint BaseField.{u}) ∈
        Proj.basicOpen (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2) := by
      rw [← hP'_fac, ← Proj.opensRange_awayι (hesseGraded BaseField.{u})
        (hesseVar BaseField.{u} 2) (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one]
      exact ⟨_, rfl⟩
    obtain ⟨a, b, hab, hP_eq⟩ := hessePoint_in_DZ P hP_toSpec hmemZ
    have hne : b ^ 3 - a ^ 3 ≠ 0 := by
      let χ : Localization.Away g →+* BaseField.{u} := (Spec.preimage P').hom
      have hχ : χ.comp (algebraMap _ (Localization.Away g)) =
          evalAway (2 : Fin 3) a b 1 hab (by simp) := by
        have h1 : Spec.map (CommRingCat.ofHom (χ.comp (algebraMap _ (Localization.Away g)))) ≫
            Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
              (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one =
            hessePointInChart (2 : Fin 3) a b 1 hab (by simp) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
          change Spec.map (Spec.preimage P') ≫ _ ≫ _ = _
          rw [Spec.map_preimage]
          exact hP'_fac.trans hP_eq
        exact congrArg CommRingCat.Hom.hom (Spec.map_injective
          ((cancel_mono (Proj.awayι (hesseGraded BaseField.{u}) (hesseVar BaseField.{u} 2)
            (hesseVar_mem_one BaseField.{u} 2) Nat.zero_lt_one)).mp h1))
      have hu : IsUnit (evalAway (2 : Fin 3) a b 1 hab (by simp) g) := by
        rw [← hχ]; exact (IsLocalization.Away.algebraMap_isUnit g).map χ
      have hv : evalAway (2 : Fin 3) a b 1 hab (by simp) g = a ^ 3 - b ^ 3 := by
        have h0 : evalAway (2 : Fin 3) a b 1 hab (by simp) (awayCoord BaseField.{u} 2 0) = a := by
          simpa using evalAway_awayCoord 2 0 a b 1 hab (by simp)
        have h1 : evalAway (2 : Fin 3) a b 1 hab (by simp) (awayCoord BaseField.{u} 2 1) = b := by
          simpa using evalAway_awayCoord 2 1 a b 1 hab (by simp)
        dsimp only [g]
        rw [RingHom.map_sub, RingHom.map_pow, RingHom.map_pow, h0, h1]
      rw [hv] at hu
      have hne' : a ^ 3 - b ^ 3 ≠ 0 := hu.ne_zero
      intro h0; exact hne' (by linear_combination -h0)
    have hPtEq : P ≫ (lift (𝟙 hesseGX.{u}) hesseInvOver ≫ MonObj.mul).left =
        P ≫ (toUnit hesseGX.{u} ≫ MonObj.one).left := by
      change P ≫ (lift (𝟙 hesseGX.{u}) hesseInvOver ≫ hesseMulOver).left =
        P ≫ (toUnit hesseGX.{u} ≫ hesseOneOver).left
      have h1ne : ![a, b, 1] (2 : Fin 3) ≠ 0 := one_ne_zero
      have h1ne' : ![b, a, 1] (2 : Fin 3) ≠ 0 := one_ne_zero
      have hL : P ≫ (lift (𝟙 hesseGX.{u}) hesseInvOver).left =
          Limits.pullback.lift (f := hesseGX.{u}.hom) (g := hesseGX.{u}.hom)
            (hessePointInChart (2 : Fin 3) a b 1 hab h1ne)
            (hessePointInChart (2 : Fin 3) b a 1 (by linear_combination hab) h1ne')
            ((hessePointInChart_comp_toSpec ..).trans
              (hessePointInChart_comp_toSpec ..).symm) := by
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst, Category.assoc]
          change P ≫ Limits.pullback.lift (𝟙 _) hesseInvOver.left
              (by rw [Category.id_comp, Over.w]) ≫ Limits.pullback.fst _ _ = _
          rw [Limits.pullback.lift_fst, Category.comp_id]
          exact hP_eq
        · rw [Limits.pullback.lift_snd, Category.assoc]
          change P ≫ Limits.pullback.lift (𝟙 _) hesseInvOver.left
              (by rw [Category.id_comp, Over.w]) ≫ Limits.pullback.snd _ _ = _
          rw [Limits.pullback.lift_snd, hP_eq]
          exact hessePointInChart_comp_inv a b 1 hab one_ne_zero
      rw [Over.comp_left, ← Category.assoc, hL]
      change Limits.pullback.lift _ _ _ ≫ hesseMulHom.{u} = _
      have hA1 := hesseMulHom_apply_A1 (i := 2) (j := 2) (c := 0)
        (x₁ := a) (y₁ := b) (z₁ := 1) (x₂ := b) (y₂ := a) (z₂ := 1)
        hab (by linear_combination hab) h1ne h1ne'
        (by
          intro h0
          simp only [hesseA1, Matrix.cons_val_zero] at h0
          exact hne (by linear_combination h0))
      rw [hA1]
      have hR : P ≫ (toUnit hesseGX.{u} ≫ hesseOneOver).left =
          hessePointInChart (0 : Fin 3) 1 (-1) 0 (by ring) (by simp) := by
        rw [Over.comp_left, ← Category.assoc, ← hesseOne_eq_pointInChart]
        have htu : P ≫ (toUnit hesseGX.{u}).left = 𝟙 HesseBase.{u} := hP_toSpec
        rw [htu, Category.id_comp]; rfl
      rw [hR]
      refine hessePointInChart_eq _ _ _ _ ?_ ?_ ?_ <;> (simp only [hesseA1]; ring)
    have hq_pt : P (IsLocalRing.closedPoint BaseField.{u}) = x := pointOfClosedPoint_apply ..
    have happ := congrArg (fun f ↦ f (IsLocalRing.closedPoint BaseField.{u})) hPtEq
    rw [spec_comp_apply, spec_comp_apply, hq_pt] at happ
    exact happ

instance hesseToSpec_smooth : Smooth (hesseToSpec BaseField.{u}) :=
  AlgebraicGeometry.smooth_of_grpObj (hesseToSpec BaseField.{u})

instance : Smooth hesseGX.{u}.hom := inferInstanceAs (Smooth (hesseToSpec BaseField.{u}))

instance : IsProper (𝟙_ (Over HesseBase.{u})).hom :=
  inferInstanceAs (IsProper (𝟙 (Spec (.of BaseField.{u}))))

instance : Smooth (𝟙_ (Over HesseBase.{u})).hom :=
  inferInstanceAs (Smooth (𝟙 (Spec (.of BaseField.{u}))))

instance : AlgebraicGeometry.IsIntegral (𝟙_ (Over HesseBase.{u})).left :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of BaseField.{u})))

end GroupLaw

/-! ### Standalone mirror of `OMA.S_mo_389948` and full Tier-1 proof -/

/-- Exact standalone mirror of `OMA.S_mo_389948.AbelianPushforwardData`. -/
structure AbelianPushforwardData where
  K : Type u
  [fieldK : Field K]
  GX : Over (Spec (.of K))
  [grpX : GrpObj GX]
  [properX : IsProper GX.hom]
  [smoothX : Smooth GX.hom]
  [integralX : AlgebraicGeometry.IsIntegral GX.left]
  GY : Over (Spec (.of K))
  [grpY : GrpObj GY]
  [properY : IsProper GY.hom]
  [smoothY : Smooth GY.hom]
  [integralY : AlgebraicGeometry.IsIntegral GY.left]
  f : GX ⟶ GY
  hom_mul : MonObj.mul ≫ f = MonoidalCategory.tensorHom f f ≫ MonObj.mul
  proper_f : IsProper f.left
  surj_f : Surjective f.left
  flat_f : Flat f.left
  K0Q : Type u
  [addCommK0Q : AddCommGroup K0Q]
  [moduleK0Q : Module ℚ K0Q]
  pushQ : K0Q
  rankQ : K0Q →ₗ[ℚ] ℚ
  deg : ℕ
  rank_of_dim_lt :
    topologicalKrullDim GY.left < topologicalKrullDim GX.left →
      rankQ pushQ = 0
  rank_of_dim_eq :
    topologicalKrullDim GX.left = topologicalKrullDim GY.left →
      rankQ pushQ = (deg : ℚ)
  degree_pos :
    topologicalKrullDim GX.left = topologicalKrullDim GY.left → 0 < deg
  push_eq_zero_of_rank_eq_zero : rankQ pushQ = 0 → pushQ = 0

instance (D : AbelianPushforwardData) : AddCommGroup D.K0Q := D.addCommK0Q

instance (D : AbelianPushforwardData) : Module ℚ D.K0Q := D.moduleK0Q

open MonoidalCategory in
/-- Concrete dimension-dropping abelian variety homomorphism `E ⟶ Spec K`. -/
noncomputable def hessePushforwardData : AbelianPushforwardData.{u} where
  K := BaseField.{u}
  GX := hesseGX.{u}
  GY := 𝟙_ (Over HesseBase.{u})
  f := CartesianMonoidalCategory.toUnit hesseGX.{u}
  hom_mul := CartesianMonoidalCategory.toUnit_unique _ _
  proper_f := by
    change IsProper (hesseToSpec BaseField.{u})
    infer_instance
  surj_f := by
    change Surjective (hesseToSpec BaseField.{u})
    infer_instance
  flat_f := by
    change Flat (hesseToSpec BaseField.{u})
    infer_instance
  K0Q := ULift.{u} ℚ
  pushQ := 0
  rankQ := ULift.moduleEquiv.toLinearMap
  deg := 1
  rank_of_dim_lt := fun _ ↦ map_zero _
  rank_of_dim_eq := fun h ↦ absurd h.symm (ne_of_lt hesseCurve_dim_pos)
  degree_pos := fun _ ↦ Nat.zero_lt_one
  push_eq_zero_of_rank_eq_zero := fun _ ↦ rfl

/-- Full Tier-1 theorem matching `OMA.S_mo_389948.main` verbatim. -/
theorem main :
    (∃ D : AbelianPushforwardData.{u},
      topologicalKrullDim D.GY.left < topologicalKrullDim D.GX.left ∧
      D.pushQ = 0) ∧
    (∀ D : AbelianPushforwardData.{u},
      topologicalKrullDim D.GX.left = topologicalKrullDim D.GY.left →
      D.pushQ ≠ 0) := by
  refine ⟨⟨hessePushforwardData.{u}, hesseCurve_dim_pos, rfl⟩, fun D hdim h0 ↦ ?_⟩
  have hrank0 : D.rankQ D.pushQ = 0 := by rw [h0, map_zero]
  have hdeg0 : (D.deg : ℚ) = 0 := (D.rank_of_dim_eq hdim).symm.trans hrank0
  have hnat0 : D.deg = 0 := Nat.cast_eq_zero.mp hdeg0
  exact (D.degree_pos hdim).ne' hnat0

end MathResearch.Wave18Tier1Closer.Mo389948
