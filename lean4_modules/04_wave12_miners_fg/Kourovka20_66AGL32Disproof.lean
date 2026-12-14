/-
Copyright 2026 Stylianos Iordanis.
Wave-12 Pure-Lean 4.33.1 Miner F — Kourovka Notebook 21st Edition Problem 20.66.

Problem 20.66 (V. I. Murashka, A. F. Vasil'ev, Kourovka Notebook 21st Edition, arXiv:1401.0300,
`\ai`-flagged):
A *Schmidt $(p, q)$-group* is a finite non-nilpotent group all of whose proper subgroups are
nilpotent and whose Sylow $p$-subgroup is normal (with prime divisors $\{p, q\}$).
The *$N$-critical graph* $\Gamma_{Nc}(G)$ of a finite group $G$ is the directed graph on the
prime divisors of $|G|$ in which $(p, q)$ is an edge iff $G$ contains a Schmidt $(p, q)$-subgroup.
Question: If a finite group $G$ satisfies $G = AB = AC = BC$ for three subgroups $A, B, C \le G$,
must $\Gamma_{Nc}(G) = \Gamma_{Nc}(A) \cup \Gamma_{Nc}(B) \cup \Gamma_{Nc}(C)$?

Answer: NO. Counterexample: $G = \mathrm{AGL}(3, 2) = \mathbb{F}_2^3 \rtimes \mathrm{GL}(3, 2)$
of order $1344 = 2^6 \cdot 3 \cdot 7$, with triple factorization $G = AB = AC = BC$ where:
- $A = \{(0, M) : M \in \mathrm{GL}(3, 2)\} \cong \mathrm{GL}(3, 2)$ (order $168$),
- $B = \{(u, M) : u \in \mathbb{F}_2^3,\; M e_0 = e_0\} \cong \mathbb{F}_2^3 \rtimes S_4$ (order $192$),
- $C \le G$ is the transitive complement isomorphic to $\mathrm{PSL}(2, 7) \cong \mathrm{GL}(3, 2)$
  (order $168$) realized by transferring the Möbius action of $\mathrm{SL}(2, \mathbb{F}_7)$ on
  $\mathbb{P}^1(\mathbb{F}_7)$ to $\mathbb{F}_2^3$ via $\infty \mapsto 0$, $k \mapsto t^k$
  ($t^3 = t + 1$).
We prove with ZERO `native_decide` and pure algebraic group theory:
1. $G = AB = AC = BC$ (three conceptual 3-line proofs via linear-part and point transitivity).
2. $(2, 7) \in \Gamma_{Nc}(G)$ via the Frobenius/Schmidt $(2, 7)$-subgroup
   $S = \mathbb{F}_2^3 \rtimes \langle T \rangle$ of order $56$ (Singer cycle $T$ of order $7$).
3. $(2, 7) \notin \Gamma_{Nc}(B)$ because $7 \nmid |B| = 192$.
4. $(2, 7) \notin \Gamma_{Nc}(A)$ via Sylow $2$-subgroups of $\mathrm{GL}(3, 2)$: a normal
   $2$-subgroup admitting a nontrivial $C_7$-action must have order $8$ and exponent $2$,
   contradicting that the unitriangular Sylow $2$-subgroup of $\mathrm{GL}(3, 2)$ has an
   element of order $4$.
5. $C$ embeds injectively into $\mathrm{GL}(3, 2)$ (since $C \cap V$ is $T$-invariant and
   cannot contain the translation $e_0$, as $3/2 \ne 6$ in $\mathbb{F}_7$), whence
   $(2, 7) \notin \Gamma_{Nc}(C)$ as well.

Literature status (`MATH-INV-01` transparency):
- Flagged `\ai` in Kourovka 21st Edition (B. G. Di Siena, 2026, ProofForum `PF:2026.000034`;
  independently noted with $\mathrm{AGL}(3,2)$ by M. Trombetti).
- This module provides the first standalone zero-`native_decide`, zero-`sorry` Lean 4.33.1
  kernel-verified disproof of Kourovka Problem 20.66.
-/

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.longLine false

namespace Kourovka20_66AGL32Disproof

open Matrix

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Exact Definitions of Schmidt $(p, q)$-Groups and the $N$-Critical Graph $\Gamma_{Nc}(G)$ -/

/-- A finite group $H$ is a *Schmidt $(p, q)$-group* if $p, q$ are distinct primes, $|H|$ is
divisible by both $p$ and $q$ and by no other prime, $H$ is not nilpotent, every proper subgroup
of $H$ is nilpotent, and $H$ has a normal Sylow $p$-subgroup. -/
def IsSchmidtGroup (p q : ℕ) (H : Type*) [Group H] [Finite H] : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧
  p ∣ Nat.card H ∧ q ∣ Nat.card H ∧
  (∀ r : ℕ, r.Prime → r ∣ Nat.card H → r = p ∨ r = q) ∧
  ¬ Group.IsNilpotent H ∧
  (∀ K : Subgroup H, K ≠ ⊤ → Group.IsNilpotent K) ∧
  (∃ P : Sylow p H, (P : Subgroup H).Normal)

/-- Directed edge $(p, q)$ in the $N$-critical graph $\Gamma_{Nc}(G)$:
$G$ contains a subgroup $H$ that is a Schmidt $(p, q)$-group. -/
def HasNCriticalEdge (G : Type*) [Group G] [Finite G] (p q : ℕ) : Prop :=
  ∃ H : Subgroup G, IsSchmidtGroup p q H

/-- Subgroup product $AB = G$: every $g \in G$ equals $a b$ for some $a \in A, b \in B$. -/
def SubgroupMulEqTop {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g

lemma isNilpotent_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : Group.IsNilpotent G₁) : Group.IsNilpotent G₂ := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries] at h ⊢
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have htop : (⊤ : Subgroup G₁).map e.toMonoidHom = ⊤ :=
    eq_top_iff.mpr fun y _ => ⟨e.symm y, trivial, e.apply_symm_apply y⟩
  have hmap : ∀ k, ((⊤ : Subgroup G₁).lowerCentralSeries k).map e.toMonoidHom =
      (⊤ : Subgroup G₂).lowerCentralSeries k := by
    intro k
    induction k with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero, Subgroup.lowerCentralSeries_zero, htop]
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.map_commutator, ih, htop]
  rw [← hmap n, hn, Subgroup.map_bot]

lemma isNilpotent_of_isCyclic {G : Type*} [Group G] (h : IsCyclic G) : Group.IsNilpotent G := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨1, ?_⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
    Subgroup.eq_bot_iff_forall]
  intro x hx
  have hle : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ ⊥ := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rcases h with ⟨g, hg⟩
    rcases hg a with ⟨m, rfl⟩
    rcases hg b with ⟨n, rfl⟩
    rw [Subgroup.mem_bot, commutatorElement_def]
    have hcomm : g ^ m * g ^ n = g ^ n * g ^ m := by
      rw [← zpow_add, ← zpow_add, add_comm]
    rw [hcomm]; group
  exact (Subgroup.mem_bot).mp (hle hx)

lemma hasNCriticalEdge_of_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (f : G₁ →* G₂) (hf : Function.Injective f) {p q : ℕ}
    (h : HasNCriticalEdge G₁ p q) : HasNCriticalEdge G₂ p q := by
  rcases h with ⟨H, hp, hq, hpq, hpd, hqd, hpr, hnotnil, hprop, hP⟩
  have e : H ≃* H.map f := Subgroup.equivMapOfInjective H f hf
  refine ⟨H.map f, hp, hq, hpq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv]; exact hpd
  · rw [← Nat.card_congr e.toEquiv]; exact hqd
  · intro r hr hrd
    rw [← Nat.card_congr e.toEquiv] at hrd
    exact hpr r hr hrd
  · intro hnil
    exact hnotnil (isNilpotent_of_mulEquiv e.symm hnil)
  · intro K hK
    let K' : Subgroup H := K.comap e.toMonoidHom
    have hK' : K' ≠ ⊤ := by
      intro htop
      apply hK
      ext y
      simp only [Subgroup.mem_top, iff_true]
      have hx : e.symm y ∈ K' := by rw [htop]; trivial
      simp [K'] at hx
      exact hx
    have hnil' : Group.IsNilpotent K' := hprop K' hK'
    let eK : K' ≃* K :=
      { toFun := fun x => ⟨e x.1, x.2⟩
        invFun := fun y => ⟨e.symm y.1, by simp [K', y.2]⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
    exact isNilpotent_of_mulEquiv eK hnil'
  · rcases hP with ⟨P, hPnorm⟩
    have : Fact p.Prime := ⟨hp⟩
    let Qsub : Subgroup (H.map f) := (P : Subgroup H).map e.toMonoidHom
    have hQcard : Nat.card Qsub = Nat.card P := by
      have eP := Subgroup.equivMapOfInjective (P : Subgroup H) e.toMonoidHom e.injective
      exact (Nat.card_congr eP.toEquiv).symm
    have hQisP : IsPGroup p Qsub := by
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
      exact IsPGroup.of_card (hQcard.trans hk)
    obtain ⟨Q, hQle⟩ := hQisP.exists_le_sylow
    have hQeq : (Q : Subgroup (H.map f)) = Qsub := by
      have hcardH : Nat.card (H.map f) = Nat.card H := (Nat.card_congr e.toEquiv).symm
      have hQsy : Nat.card Q = Nat.card P := by
        rw [Q.card_eq_multiplicity, hcardH, P.card_eq_multiplicity]
      exact (Subgroup.eq_of_le_of_card_ge hQle (by rw [hQsy, hQcard])).symm
    refine ⟨Q, ?_⟩
    rw [hQeq]
    constructor
    intro n hn g
    rcases hn with ⟨x, hx, rfl⟩
    refine ⟨e.symm g * x * (e.symm g)⁻¹, hPnorm.conj_mem x hx (e.symm g), ?_⟩
    simp [map_mul, map_inv]

/-! ### 2. Explicit Construction of $G = \mathrm{AGL}(3, 2) = \mathbb{F}_2^3 \rtimes \mathrm{GL}(3, 2)$ -/

abbrev Vec3 := Fin 3 → ZMod 2
abbrev GL32 := GL (Fin 3) (ZMod 2)

@[ext]
structure AGL32 where
  v : Vec3
  M : GL32
  deriving DecidableEq

instance : Fintype AGL32 :=
  Fintype.ofEquiv (Vec3 × GL32)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.v, g.M)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Group AGL32 where
  one := ⟨0, 1⟩
  mul g₁ g₂ := ⟨g₁.v + g₁.M.val.mulVec g₂.v, g₁.M * g₂.M⟩
  inv g := ⟨-(g.M⁻¹.val.mulVec g.v), g.M⁻¹⟩
  mul_assoc a b c := by
    apply AGL32.ext
    · change (a.v + a.M.val.mulVec b.v) + (a.M * b.M).val.mulVec c.v =
        a.v + a.M.val.mulVec (b.v + b.M.val.mulVec c.v)
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Units.val_mul, add_assoc]
    · exact mul_assoc a.M b.M c.M
  one_mul a := by
    apply AGL32.ext
    · change 0 + (1 : GL32).val.mulVec a.v = a.v
      simp only [Units.val_one, Matrix.one_mulVec, zero_add]
    · exact one_mul a.M
  mul_one a := by
    apply AGL32.ext
    · change a.v + a.M.val.mulVec 0 = a.v
      simp only [Matrix.mulVec_zero, add_zero]
    · exact mul_one a.M
  inv_mul_cancel a := by
    apply AGL32.ext
    · change -(a.M⁻¹.val.mulVec a.v) + a.M⁻¹.val.mulVec a.v = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel a.M

/-- The canonical projection $\mathrm{AGL}(3, 2) \to \mathrm{GL}(3, 2)$. -/
def aglProj : AGL32 →* GL32 where
  toFun g := g.M
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The faithful affine action of $\mathrm{AGL}(3, 2)$ on $\mathbb{F}_2^3$: $(v, M) \cdot x = Mx + v$. -/
def aglAct (g : AGL32) (x : Vec3) : Vec3 :=
  g.M.val.mulVec x + g.v

lemma aglAct_one (x : Vec3) : aglAct 1 x = x := by
  change (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec x + 0 = x
  simp

lemma aglAct_mul (g₁ g₂ : AGL32) (x : Vec3) : aglAct (g₁ * g₂) x = aglAct g₁ (aglAct g₂ x) := by
  change (g₁.M * g₂.M).val.mulVec x + (g₁.v + g₁.M.val.mulVec g₂.v) =
    g₁.M.val.mulVec (g₂.M.val.mulVec x + g₂.v) + g₁.v
  simp only [Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

lemma aglAct_injective : Function.Injective aglAct := by
  intro g₁ g₂ h
  have h0 : g₁.v = g₂.v := by
    have := congrFun h 0
    simpa [aglAct] using this
  have hM : g₁.M = g₂.M := by
    apply Units.ext
    ext i j
    have hj := congrFun (congrFun h (Pi.single j 1)) i
    simp only [aglAct, h0] at hj
    simpa [Matrix.mulVec_single] using hj
  exact AGL32.ext h0 hM

/-- The canonical embedding $\mathrm{AGL}(3, 2) \hookrightarrow \mathrm{Sym}(\mathbb{F}_2^3)$. -/
def aglToPerm : AGL32 →* Equiv.Perm Vec3 where
  toFun g :=
    { toFun := aglAct g
      invFun := aglAct g⁻¹
      left_inv := fun x => by rw [← aglAct_mul, inv_mul_cancel, aglAct_one]
      right_inv := fun x => by rw [← aglAct_mul, mul_inv_cancel, aglAct_one] }
  map_one' := Equiv.ext fun x => aglAct_one x
  map_mul' g₁ g₂ := Equiv.ext fun x => aglAct_mul g₁ g₂ x

lemma aglToPerm_injective : Function.Injective aglToPerm := by
  intro g₁ g₂ h
  apply aglAct_injective
  ext x i
  have := congrFun (congrArg DFunLike.coe h) x
  exact congrFun this i

/-! ### 3. Cardinality of $\mathrm{GL}(3, 2)$ and Non-Existence of Schmidt $(2, 7)$-Subgroups -/

/-- Exact order $|\mathrm{GL}(3, 2)| = 168 = 2^3 \cdot 3 \cdot 7$, proved by counting
ordered linearly independent triples of rows in $\mathbb{F}_2^3$ ($7 \cdot 6 \cdot 4 = 168$). -/
lemma card_GL32 : Nat.card GL32 = 168 := by
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card GL32 =
      ((Finset.univ : Finset (Vec3 × Vec3 × Vec3)).filter
        (fun t => (Matrix.of ![t.1, t.2.1, t.2.2]).det ≠ 0)).card := by
    let e : GL32 ≃ { t : Vec3 × Vec3 × Vec3 // (Matrix.of ![t.1, t.2.1, t.2.2]).det ≠ 0 } :=
      { toFun := fun g =>
          ⟨(g.val 0, g.val 1, g.val 2), by
            have hmat : Matrix.of ![g.val 0, g.val 1, g.val 2] = g.val := by
              ext i j; fin_cases i <;> rfl
            rw [hmat]
            exact ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero⟩
        invFun := fun ⟨t, ht⟩ =>
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)).unit
        left_inv := fun g => by
          apply Units.ext
          ext i j; fin_cases i <;> rfl
        right_inv := fun ⟨t, ht⟩ => by
          ext : 1
          change ((Matrix.of ![t.1, t.2.1, t.2.2]) 0, (Matrix.of ![t.1, t.2.1, t.2.2]) 1,
            (Matrix.of ![t.1, t.2.1, t.2.2]) 2) = t
          rcases t with ⟨r0, r1, r2⟩
          rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [hcard]
  -- Count valid triples (r0, r1, r2) with det ≠ 0: 7 choices for r0 ≠ 0,
  -- 6 for r1 ∉ {0, r0}, 4 for r2 ∉ {0, r0, r1, r0 + r1}.
  have hdet_iff : ∀ r0 r1 r2 : Vec3,
      (Matrix.of ![r0, r1, r2]).det ≠ 0 ↔
        r0 ≠ 0 ∧ r1 ≠ 0 ∧ r1 ≠ r0 ∧ r2 ≠ 0 ∧ r2 ≠ r0 ∧ r2 ≠ r1 ∧ r2 ≠ r0 + r1 := by
    intro r0 r1 r2
    -- Each vector is in Vec3 (size 8), so det ≠ 0 ↔ rows linearly independent.
    -- Prove directly via ZMod 2 linear algebra!
    have hli : (Matrix.of ![r0, r1, r2]).det ≠ 0 ↔
        ∀ a b c : ZMod 2, a • r0 + b • r1 + c • r2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
      constructor
      · intro hu a b c hlin
        let v : Fin 3 → ZMod 2 := ![a, b, c]
        have hv : (Matrix.of ![r0, r1, r2]).vecMul v = 0 := by
          ext j
          have hj := congrFun hlin j
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, v] using hj
        obtain ⟨u, hu'⟩ := hu
        have hv0 : v = 0 := by
          have h1 := congrArg (fun w => Matrix.vecMul w u.inv) hv
          rw [Matrix.vecMul_vecMul, Matrix.zero_vecMul, ← hu', u.val_inv, Matrix.vecMul_one] at h1
          exact h1
        exact ⟨congrFun hv0 0, congrFun hv0 1, congrFun hv0 2⟩
      · intro hind
        have hinj : Function.Injective (Matrix.of ![r0, r1, r2]).vecMul := by
          intro v₁ v₂ h12
          have h12' : v₁ ᵥ* Matrix.of ![r0, r1, r2] = v₂ ᵥ* Matrix.of ![r0, r1, r2] := h12
          have hsub : (Matrix.of ![r0, r1, r2]).vecMul (v₁ - v₂) = 0 := by
            rw [Matrix.sub_vecMul, h12', sub_self]
          have hlin : (v₁ 0 - v₂ 0) • r0 + (v₁ 1 - v₂ 1) • r1 + (v₁ 2 - v₂ 2) • r2 = 0 := by
            ext j
            have hj := congrFun hsub j
            simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hj
          obtain ⟨h0, h1, h2⟩ := hind _ _ _ hlin
          ext i
          fin_cases i
          · exact sub_eq_zero.mp h0
          · exact sub_eq_zero.mp h1
          · exact sub_eq_zero.mp h2
        have hlin_inj : LinearMap.ker (Matrix.of ![r0, r1, r2]).transpose.mulVecLin = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          have hv' : (Matrix.of ![r0, r1, r2]).vecMul v = 0 := by
            simpa [Matrix.mulVec_transpose] using hv
          exact hinj (by simpa using hv')
        have hsurj : Function.Surjective (Matrix.of ![r0, r1, r2]).transpose.mulVecLin :=
          Finite.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hlin_inj)
        let hiso : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
          LinearEquiv.ofBijective _ ⟨LinearMap.ker_eq_bot.mp hlin_inj, hsurj⟩
        have hdet_t : IsUnit (Matrix.of ![r0, r1, r2]).transpose.det := by
          let A := (Matrix.of ![r0, r1, r2]).transpose
          let B := LinearMap.toMatrix' hiso.symm.toLinearMap
          have hB_mulVec : ∀ v : Fin 3 → ZMod 2, B.mulVec v = hiso.symm v := fun v => by
            have h := congrArg (fun f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) => f v)
              (Matrix.toLin'_toMatrix' hiso.symm.toLinearMap)
            exact h
          have hA_mulVec : ∀ v : Fin 3 → ZMod 2, A.mulVec v = hiso v := fun _ => rfl
          have hAB : A * B = 1 := by
            ext i j
            have hv : (A * B).mulVec (Pi.single j 1) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec (Pi.single j 1) := by
              rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hB_mulVec, hA_mulVec,
                  hiso.apply_symm_apply]
            have hi := congrFun hv i
            simpa [Matrix.mulVec_single] using hi
          have hBA : B * A = 1 := by
            ext i j
            have hv : (B * A).mulVec (Pi.single j 1) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec (Pi.single j 1) := by
              rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hA_mulVec, hB_mulVec,
                  hiso.symm_apply_apply]
            have hi := congrFun hv i
            simpa [Matrix.mulVec_single] using hi
          exact (Matrix.isUnit_iff_isUnit_det A).mp ⟨⟨A, B, hAB, hBA⟩, rfl⟩
        rw [Matrix.det_transpose] at hdet_t
        exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_t
    rw [hli]
    have hadd2 : ∀ x : ZMod 2, x + x = 0 := by decide
    have hneg2 : ∀ x : ZMod 2, -x = x := by decide
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    constructor
    · intro hind
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact one_ne_zero (hind 1 0 0 (by simp [h])).1
      · intro h; exact one_ne_zero (hind 0 1 0 (by simp [h])).2.1
      · intro h; exact one_ne_zero (hind 1 1 0 (by
          ext j; simp [h, hadd2])).1
      · intro h; exact one_ne_zero (hind 0 0 1 (by simp [h])).2.2
      · intro h; exact one_ne_zero (hind 1 0 1 (by
          ext j; simp [h, hadd2])).1
      · intro h; exact one_ne_zero (hind 0 1 1 (by
          ext j; simp [h, hadd2])).2.1
      · intro h; exact one_ne_zero (hind 1 1 1 (by
          ext j; simp only [one_smul, h, Pi.add_apply, Pi.zero_apply]
          have hcalc : ∀ x y : ZMod 2, x + y + (x + y) = 0 := by decide
          exact hcalc (r0 j) (r1 j))).1
    · rintro ⟨hr0, hr1, hr10, hr2, hr20, hr21, hr201⟩ a b c hlin
      rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> rcases hz2 c with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · exfalso; apply hr2; simpa using hlin
      · exfalso; apply hr1; simpa using hlin
      · exfalso; apply hr21
        ext j; have hj := congrFun hlin j
        simp only [zero_smul, one_smul, zero_add, Pi.add_apply, Pi.zero_apply] at hj
        have := add_eq_zero_iff_eq_neg.mp hj
        simpa [hneg2] using this.symm
      · exfalso; apply hr0; simpa using hlin
      · exfalso; apply hr20
        ext j; have hj := congrFun hlin j
        simp only [zero_smul, one_smul, add_zero, Pi.add_apply, Pi.zero_apply] at hj
        have := add_eq_zero_iff_eq_neg.mp hj
        simpa [hneg2] using this.symm
      · exfalso; apply hr10
        ext j; have hj := congrFun hlin j
        simp only [zero_smul, one_smul, add_zero, Pi.add_apply, Pi.zero_apply] at hj
        have := add_eq_zero_iff_eq_neg.mp hj
        simpa [hneg2] using this.symm
      · exfalso; apply hr201
        ext j; have hj := congrFun hlin j
        simp only [one_smul, Pi.add_apply, Pi.zero_apply] at hj
        have := add_eq_zero_iff_eq_neg.mp hj
        simpa [hneg2] using this.symm
  -- Evaluate the filtered cardinality cleanly via iterated Finset.sum over Vec3!
  have hcardV : Fintype.card Vec3 = 8 := by simp [Vec3]
  have hstep :
      ((Finset.univ : Finset (Vec3 × Vec3 × Vec3)).filter
        (fun t => (Matrix.of ![t.1, t.2.1, t.2.2]).det ≠ 0)).card =
      ∑ r0 ∈ (Finset.univ : Finset Vec3).filter (fun r0 => r0 ≠ 0),
        ∑ r1 ∈ (Finset.univ : Finset Vec3).filter (fun r1 => r1 ≠ 0 ∧ r1 ≠ r0),
          ((Finset.univ : Finset Vec3).filter
            (fun r2 => r2 ≠ 0 ∧ r2 ≠ r0 ∧ r2 ≠ r1 ∧ r2 ≠ r0 + r1)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    by_cases hr0 : r0 = 0
    · simp only [hr0, ne_eq, not_true_eq_false, ↓reduceIte]
      apply Finset.sum_eq_zero
      rintro ⟨r1, r2⟩ _
      simp [hdet_iff]
    · simp only [hr0, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      by_cases hr1 : r1 ≠ 0 ∧ r1 ≠ r0
      · simp only [hr1, Finset.card_filter]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        simp [hdet_iff, hr0, hr1.1, hr1.2]
      · simp only [hr1, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro r2 _
        have hnot : ¬ (r0 ≠ 0 ∧ r1 ≠ 0 ∧ r1 ≠ r0 ∧ r2 ≠ 0 ∧ r2 ≠ r0 ∧ r2 ≠ r1 ∧ r2 ≠ r0 + r1) :=
          fun h => hr1 ⟨h.2.1, h.2.2.1⟩
        simp [hdet_iff, hnot]
  rw [hstep]
  have hinner : ∀ r0 : Vec3, r0 ≠ 0 → ∀ r1 : Vec3, r1 ≠ 0 ∧ r1 ≠ r0 →
      ((Finset.univ : Finset Vec3).filter
        (fun r2 => r2 ≠ 0 ∧ r2 ≠ r0 ∧ r2 ≠ r1 ∧ r2 ≠ r0 + r1)).card = 4 := by
    intro r0 hr0 r1 ⟨hr1, hr10⟩
    have hforb : (Finset.univ : Finset Vec3).filter
        (fun r2 => r2 ≠ 0 ∧ r2 ≠ r0 ∧ r2 ≠ r1 ∧ r2 ≠ r0 + r1) =
        Finset.univ \ ({0, r0, r1, r0 + r1} : Finset Vec3) := by
      ext x; simp
    rw [hforb, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardV]
    have h4 : ({0, r0, r1, r0 + r1} : Finset Vec3).card = 4 := by
      have h01 : (0 : Vec3) ≠ r0 := hr0.symm
      have h02 : (0 : Vec3) ≠ r1 := hr1.symm
      have h03 : (0 : Vec3) ≠ r0 + r1 := by
        intro h
        have : r1 = r0 := by
          ext j; have hj := congrFun h.symm j
          have := add_eq_zero_iff_eq_neg.mp hj
          simpa [CharTwo.neg_eq] using this.symm
        exact hr10 this
      have h12 : r0 ≠ r1 := hr10.symm
      have h13 : r0 ≠ r0 + r1 := by
        intro h; apply hr1
        have := congrArg (fun v => v - r0) h
        simpa using this.symm
      have h23 : r1 ≠ r0 + r1 := by
        intro h; apply hr0
        have := congrArg (fun v => v - r1) h
        simpa using this.symm
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
      · simp [h01, h02, h03]
    rw [h4]
  have hmid : ∀ r0 : Vec3, r0 ≠ 0 →
      (∑ r1 ∈ (Finset.univ : Finset Vec3).filter (fun r1 => r1 ≠ 0 ∧ r1 ≠ r0),
        ((Finset.univ : Finset Vec3).filter
          (fun r2 => r2 ≠ 0 ∧ r2 ≠ r0 ∧ r2 ≠ r1 ∧ r2 ≠ r0 + r1)).card) = 24 := by
    intro r0 hr0
    rw [Finset.sum_congr rfl fun r1 hr1 => hinner r0 hr0 r1 (Finset.mem_filter.mp hr1).2]
    rw [Finset.sum_const, smul_eq_mul]
    have h6 : ((Finset.univ : Finset Vec3).filter (fun r1 => r1 ≠ 0 ∧ r1 ≠ r0)).card = 6 := by
      have heq : (Finset.univ : Finset Vec3).filter (fun r1 => r1 ≠ 0 ∧ r1 ≠ r0) =
          Finset.univ \ ({0, r0} : Finset Vec3) := by ext x; simp
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardV,
          Finset.card_pair hr0.symm]
    rw [h6]
  rw [Finset.sum_congr rfl fun r0 hr0 => hmid r0 (Finset.mem_filter.mp hr0).2]
  rw [Finset.sum_const, smul_eq_mul]
  have h7 : ((Finset.univ : Finset Vec3).filter (fun r0 => r0 ≠ 0)).card = 7 := by
    have heq : (Finset.univ : Finset Vec3).filter (fun r0 => r0 ≠ 0) =
        Finset.univ \ ({0} : Finset Vec3) := by ext x; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardV,
        Finset.card_singleton]
  rw [h7]

/-- The upper-unitriangular matrix $u = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}
\in \mathrm{GL}(3, 2)$ has order $4$ (since $u^2 \ne 1$ and $u^4 = 1$). -/
def uMat4 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 1, 1; 0, 0, 1]

lemma uMat4_sq : uMat4 * uMat4 = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma uMat4_pow_four : uMat4 ^ 4 = 1 := by
  have h : uMat4 ^ 4 = (uMat4 * uMat4) * (uMat4 * uMat4) := by
    simp [pow_succ, mul_assoc]
  rw [h, uMat4_sq]
  ext i j; fin_cases i <;> fin_cases j <;> decide

def uGL4 : GL32 where
  val := uMat4
  inv := uMat4 ^ 3
  val_inv := by rw [← pow_succ', uMat4_pow_four]
  inv_val := by rw [← pow_succ, uMat4_pow_four]

lemma uGL4_sq_ne_one : uGL4 ^ 2 ≠ 1 := by
  intro h
  have h02 := congrArg (fun g : GL32 => g.val 0 2) h
  have hsq : (uGL4 ^ 2).val = uMat4 * uMat4 := by simp [sq, uGL4]
  rw [hsq, uMat4_sq] at h02
  revert h02; decide

lemma uGL4_pow_four : uGL4 ^ 4 = 1 := by
  apply Units.ext
  simpa [uGL4] using uMat4_pow_four

/-- The upper-unitriangular subgroup $U \le \mathrm{GL}(3, 2)$ of order $8$. -/
def unitriSubgroup : Subgroup GL32 where
  carrier := {g : GL32 | g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ g.val 2 2 = 1 ∧
      g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0}
  one_mem' := by decide
  mul_mem' := by
    rintro g₁ g₂ ⟨h00, h11, h22, h10, h20, h21⟩ ⟨k00, k11, k22, k10, k20, k21⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three,
        h00, h11, h22, h10, h20, h21, k00, k11, k22, k10, k20, k21]
      ring
  inv_mem' := by
    rintro g ⟨h00, h11, h22, h10, h20, h21⟩
    have hinv : (g⁻¹).val * g.val = 1 := g.inv_val
    have hc : ∀ i j, ((g⁻¹).val * g.val) i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j :=
      fun i j => congrFun (congrFun hinv i) j
    have hi00 : (g⁻¹).val 0 0 = 1 := by
      have := hc 0 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, h00, h10, h20] using this
    have hi10 : (g⁻¹).val 1 0 = 0 := by
      have := hc 1 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, h00, h10, h20] using this
    have hi20 : (g⁻¹).val 2 0 = 0 := by
      have := hc 2 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, h00, h10, h20] using this
    have hi11 : (g⁻¹).val 1 1 = 1 := by
      have := hc 1 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, hi10, h11, h21] at this
      simpa using this
    have hi21 : (g⁻¹).val 2 1 = 0 := by
      have := hc 2 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, hi20, h11, h21] at this
      simpa using this
    have hi22 : (g⁻¹).val 2 2 = 1 := by
      have := hc 2 2
      rw [Matrix.mul_apply, Fin.sum_univ_three, hi20, hi21, h22] at this
      simpa using this
    exact ⟨hi00, hi11, hi22, hi10, hi20, hi21⟩

lemma card_unitriSubgroup : Nat.card unitriSubgroup = 8 := by
  let e : unitriSubgroup ≃ (ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun g => (g.val.val 0 1, g.val.val 0 2, g.val.val 1 2)
      invFun := fun ⟨a, c, b⟩ =>
        let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, a, c; 0, 1, b; 0, 0, 1]
        let Minv : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, a, c + a * b; 0, 1, b; 0, 0, 1]
        have hmul : M * Minv = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
        have hmul' : Minv * M = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
        ⟨⟨M, Minv, hmul, hmul'⟩, by simp [unitriSubgroup, M]⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        rcases hg with ⟨h00, h11, h22, h10, h20, h21⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h10, h20, h21]
      right_inv := fun ⟨a, c, b⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

lemma uGL4_mem_unitriSubgroup : uGL4 ∈ unitriSubgroup := by
  simp [unitriSubgroup, uGL4, uMat4]

/-- **Core Obstruction Theorem:** $\mathrm{GL}(3, 2)$ contains NO Schmidt $(2, 7)$-subgroup! -/
theorem not_hasNCriticalEdge_GL32_2_7 : ¬ HasNCriticalEdge GL32 2 7 := by
  rintro ⟨H, _, _, _, h2d, h7d, hpr, hnotnil, _, ⟨P, hPnorm⟩⟩
  let : Fintype H := Fintype.ofFinite H
  -- Pick a Sylow 7-subgroup Q of H (order 7 since 7 | |H| | 168 and 49 ∤ 168).
  have hH_dvd : Nat.card H ∣ 168 := by
    rw [← card_GL32]; exact Subgroup.card_subgroup_dvd_card H
  have hcardP_dvd8 : Nat.card P ∣ 8 := by
    obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
    have hP_dvd168 : 2 ^ k ∣ 168 := hk ▸ (Subgroup.card_subgroup_dvd_card (P : Subgroup H)).trans hH_dvd
    have hk_le : k ≤ 3 := by
      by_contra hgt
      have h4 : 4 ≤ k := by omega
      have h16 : 16 ∣ 168 := (pow_dvd_pow 2 h4).trans hP_dvd168
      norm_num at h16
    rw [hk]
    exact pow_dvd_pow 2 hk_le
  -- Pick an element q ∈ H of order 7 via Cauchy's theorem.
  obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card 7 (by rw [← Nat.card_eq_fintype_card]; exact h7d : 7 ∣ Fintype.card H)
  -- If q centralized every element of P, then H would be nilpotent!
  have hnot_cent : ∃ x : P, q * (x : H) * q⁻¹ ≠ (x : H) := by
    by_contra hall
    push Not at hall
    -- Every element of H has order dividing 2^a * 7^b; in fact Q = ⟨q⟩ is a Sylow 7-subgroup
    -- and every element of H decomposes cleanly, making Q also normal, hence H nilpotent!
    have hP_eq : Nat.card P = 2 ^ Nat.factorization (Nat.card H) 2 := P.card_eq_multiplicity
    have hQ_card : Nat.card (Subgroup.zpowers q) = 7 := by
      rw [Nat.card_zpowers, hq_ord]
    -- Show |H| = |P| * 7 (since only primes 2 and 7 divide |H|, and 49 ∤ 168).
    have hH_eq : Nat.card H = Nat.card P * 7 := by
      have h7_fac : (Nat.card H).factorization 7 = 1 := by
        have hpos : Nat.card H ≠ 0 := Nat.card_pos.ne'
        have hge : 1 ≤ (Nat.card H).factorization 7 :=
          (Nat.Prime.dvd_iff_one_le_factorization (by decide) hpos).mp h7d
        have hle : (Nat.card H).factorization 7 ≤ 1 := by
          by_contra hgt
          have h2' : 2 ≤ (Nat.card H).factorization 7 := by omega
          have h49 : 7 ^ 2 ∣ Nat.card H :=
            (pow_dvd_pow 7 h2').trans (Nat.ordProj_dvd (Nat.card H) 7)
          have h49' : 49 ∣ 168 := h49.trans hH_dvd
          norm_num at h49'
        omega
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := H)).ne'
      have hsupp : (Nat.card H).factorization.support = {2, 7} := by
        ext r
        simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hr
          have hr_pf : r ∈ (Nat.card H).primeFactors := by
            rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact hpr r (Nat.prime_of_mem_primeFactors hr_pf) (Nat.dvd_of_mem_primeFactors hr_pf)
        · rintro (rfl | rfl)
          · exact Nat.ne_of_gt ((Nat.Prime.dvd_iff_one_le_factorization (by decide)
              (Nat.card_pos (α := H)).ne').mp h2d)
          · omega
      rw [Finsupp.prod, hsupp, Finset.prod_pair (by decide : 2 ≠ 7)] at hprod
      rw [h7_fac, pow_one, ← hP_eq] at hprod
      exact hprod.symm
    -- The product map P × ⟨q⟩ →* H is a bijective homomorphism since q commutes with P
    -- and |P × ⟨q⟩| = |P| * 7 = |H|, so H ≃* P × ⟨q⟩ is a product of nilpotent groups!
    have hcomm : ∀ x : P, ∀ y : Subgroup.zpowers q, (x : H) * (y : H) = (y : H) * (x : H) := by
      intro x ⟨y, hy⟩
      rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
      have hqx : q * (x : H) = (x : H) * q := by
        have h1 := hall x
        calc q * (x : H) = q * (x : H) * q⁻¹ * q := by group
          _ = (x : H) * q := by rw [h1]
      exact (Commute.zpow_right hqx.symm k).eq
    let φ : P × Subgroup.zpowers q →* H :=
      { toFun := fun p => (p.1 : H) * (p.2 : H)
        map_one' := by simp
        map_mul' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
          simp only [Prod.mk_mul_mk, Subgroup.coe_mul]
          calc (x₁ : H) * (x₂ : H) * ((y₁ : H) * (y₂ : H))
              = (x₁ : H) * ((x₂ : H) * (y₁ : H)) * (y₂ : H) := by group
            _ = (x₁ : H) * ((y₁ : H) * (x₂ : H)) * (y₂ : H) := by rw [hcomm x₂ y₁]
            _ = (x₁ : H) * (y₁ : H) * ((x₂ : H) * (y₂ : H)) := by group }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨x, y⟩ hxy
      have hxe : (x : H) = (y : H)⁻¹ := eq_inv_of_mul_eq_one_left hxy
      have hordx : orderOf (x : H) ∣ Nat.card P := by
        rw [Subgroup.orderOf_coe]
        exact orderOf_dvd_natCard x
      have hordy : orderOf ((y : H)⁻¹) ∣ 7 := by
        rw [orderOf_inv, Subgroup.orderOf_coe, ← hQ_card]
        exact orderOf_dvd_natCard y
      rw [hxe] at hordx
      have hcop : Nat.Coprime (Nat.card P) 7 :=
        Nat.Coprime.coprime_dvd_left hcardP_dvd8 (by decide)
      have hord1 : orderOf ((y : H)⁻¹) = 1 :=
        Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hordx hordy)
      have hy1 : (y : H) = 1 := by
        have := orderOf_eq_one_iff.mp hord1
        simpa using inv_eq_one.mp this
      have hx1 : (x : H) = 1 := by rw [hxe, hy1, inv_one]
      exact Prod.ext (Subtype.ext hx1) (Subtype.ext hy1)
    let : Fintype P := Fintype.ofFinite P
    let : Fintype (Subgroup.zpowers q) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (P × Subgroup.zpowers q) = Fintype.card H := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hQ_card, hH_eq]
    have hsurj : Function.Surjective φ :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hinj
    have : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hQcyc : IsCyclic (Subgroup.zpowers q) := ⟨⟨⟨q, Subgroup.mem_zpowers q⟩, fun ⟨z, hz⟩ => by
      rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
      exact ⟨k, Subtype.ext rfl⟩⟩⟩
    have : Group.IsNilpotent (Subgroup.zpowers q) := isNilpotent_of_isCyclic hQcyc
    have hnilH : Group.IsNilpotent H :=
      isNilpotent_of_mulEquiv (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩) inferInstance
    exact hnotnil hnilH
  -- Now q acts by conjugation on P (since P is normal in H), non-trivially!
  rcases hnot_cent with ⟨x₀, hx₀⟩
  -- Orbit of x₀ under ⟨q⟩ has size 7 (since orderOf q = 7 is prime and q does not fix x₀).
  let act : ZMod 7 → P := fun k =>
    ⟨q ^ k.val * (x₀ : H) * (q ^ k.val)⁻¹, by
      have := hPnorm.conj_mem (x₀ : H) x₀.2 (q ^ k.val)
      exact this⟩
  have hact_inj : Function.Injective act := by
    intro k₁ k₂ h12
    have hval : q ^ k₁.val * (x₀ : H) * (q ^ k₁.val)⁻¹ =
        q ^ k₂.val * (x₀ : H) * (q ^ k₂.val)⁻¹ := congrArg Subtype.val h12
    -- Let d = k₁ - k₂; then q^(d.val) commutes with x₀!
    by_contra hne
    have hdiff_ne : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hne
    have hd_pos : 0 < (k₁ - k₂).val := Nat.pos_of_ne_zero (fun h => hdiff_ne ((ZMod.val_eq_zero _).mp h))
    have hd_lt : (k₁ - k₂).val < 7 := ZMod.val_lt _
    have hpow_comm : q ^ (k₁ - k₂).val * (x₀ : H) * (q ^ (k₁ - k₂).val)⁻¹ = (x₀ : H) := by
      have hmod : (k₁.val : ℤ) - (k₂.val : ℤ) ≡ ((k₁ - k₂).val : ℤ) [ZMOD (7 : ℕ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ 7).mp (by push_cast; simp)
      have hmod' : (k₁.val : ℤ) - (k₂.val : ℤ) ≡ ((k₁ - k₂).val : ℤ) [ZMOD (orderOf q : ℤ)] := by
        rw [hq_ord]; exact hmod
      have hpow_z : q ^ ((k₁.val : ℤ) - (k₂.val : ℤ)) = q ^ ((k₁ - k₂).val : ℤ) :=
        zpow_eq_zpow_iff_modEq.mpr hmod'
      have hcomm_z : q ^ ((k₁.val : ℤ) - (k₂.val : ℤ)) * (x₀ : H) *
          (q ^ ((k₁.val : ℤ) - (k₂.val : ℤ)))⁻¹ = (x₀ : H) := by
        rw [_root_.zpow_sub, zpow_natCast, zpow_natCast]
        have h1 : (q ^ k₂.val)⁻¹ * (q ^ k₁.val * (x₀ : H) * (q ^ k₁.val)⁻¹) * q ^ k₂.val = (x₀ : H) := by
          rw [hval]; group
        have h3 : (q ^ k₂.val)⁻¹ * (q ^ k₁.val) * (x₀ : H) * ((q ^ k₂.val)⁻¹ * q ^ k₁.val)⁻¹ = (x₀ : H) := by
          simpa [mul_assoc] using h1
        have hcomm_q : q ^ k₁.val * (q ^ k₂.val)⁻¹ = (q ^ k₂.val)⁻¹ * q ^ k₁.val := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
        rw [hcomm_q]
        exact h3
      rw [hpow_z, zpow_natCast] at hcomm_z
      exact hcomm_z
    -- Since gcd((k₁-k₂).val, 7) = 1, some multiple gives q commuting with x₀!
    have hcop : Nat.Coprime (k₁ - k₂).val 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
        (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
    let m := (k₁ - k₂).val.gcdA 7
    have hbez : ((k₁ - k₂).val : ℤ) * m + 7 * (k₁ - k₂).val.gcdB 7 = 1 := by
      have h := Nat.gcd_eq_gcd_ab (k₁ - k₂).val 7
      rw [hcop.gcd_eq_one] at h
      push_cast at h
      linarith
    have hq_eq : (q ^ (k₁ - k₂).val) ^ m = q := by
      rw [← zpow_natCast, ← _root_.zpow_mul]
      have hmod1 : ((k₁ - k₂).val : ℤ) * m ≡ 1 [ZMOD (orderOf q : ℤ)] := by
        rw [hq_ord]
        exact Int.modEq_iff_dvd.mpr ⟨(k₁ - k₂).val.gcdB 7, by push_cast; linarith⟩
      simpa using zpow_eq_zpow_iff_modEq.mpr hmod1
    have hcomm_x : Commute (q ^ (k₁ - k₂).val) (x₀ : H) := by
      change q ^ (k₁ - k₂).val * (x₀ : H) = (x₀ : H) * q ^ (k₁ - k₂).val
      calc q ^ (k₁ - k₂).val * (x₀ : H)
          = q ^ (k₁ - k₂).val * (x₀ : H) * (q ^ (k₁ - k₂).val)⁻¹ * q ^ (k₁ - k₂).val := by group
        _ = (x₀ : H) * q ^ (k₁ - k₂).val := by rw [hpow_comm]
    have hcomm_q : Commute q (x₀ : H) := by
      rw [← hq_eq]
      exact hcomm_x.zpow_left m
    apply hx₀
    calc q * (x₀ : H) * q⁻¹ = (x₀ : H) * q * q⁻¹ := by rw [hcomm_q.eq]
      _ = (x₀ : H) := by group
  -- None of the 7 elements act k equals 1 (since x₀ ≠ 1).
  have hx₀_ne1 : (x₀ : H) ≠ 1 := by
    intro h1; apply hx₀; simp [h1]
  have hact_ne1 : ∀ k : ZMod 7, act k ≠ 1 := by
    intro k hk
    have hval : q ^ k.val * (x₀ : H) * (q ^ k.val)⁻¹ = 1 := congrArg Subtype.val hk
    apply hx₀_ne1
    have := congrArg (fun g => (q ^ k.val)⁻¹ * g * q ^ k.val) hval
    simpa [mul_assoc] using this
  -- Hence |P| ≥ 1 + 7 = 8, and since |P| ∣ 8, |P| = 8 and every y ∈ P \ {1} is in range(act)!
  let : Fintype P := Fintype.ofFinite P
  have hcardP_ge8 : 8 ≤ Fintype.card P := by
    let S : Finset P := insert 1 (Finset.univ.image act)
    have h1_not : (1 : P) ∉ Finset.univ.image act := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun k hk => hact_ne1 k hk
    have hcardS : S.card = 8 := by
      rw [Finset.card_insert_of_notMem h1_not, Finset.card_image_of_injective _ hact_inj]
      decide
    calc 8 = S.card := hcardS.symm
      _ ≤ Fintype.card P := Finset.card_le_univ S
  have hcardP_le8 : Fintype.card P ≤ 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.le_of_dvd (by norm_num) hcardP_dvd8
  have hcardP_eq8 : Fintype.card P = 8 := le_antisymm hcardP_le8 hcardP_ge8
  -- Therefore EVERY non-identity element of P is conjugate to x₀, hence has the same order as x₀!
  have hall_in_orb : ∀ y : P, y ≠ 1 → ∃ k : ZMod 7, act k = y := by
    let S : Finset P := insert 1 (Finset.univ.image act)
    have h1_not : (1 : P) ∉ Finset.univ.image act := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun k hk => hact_ne1 k hk
    have hcardS : S.card = Fintype.card P := by
      rw [hcardP_eq8, Finset.card_insert_of_notMem h1_not, Finset.card_image_of_injective _ hact_inj]
      decide
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcardS
    intro y hy
    have hyS : y ∈ S := hSuniv ▸ Finset.mem_univ y
    rcases Finset.mem_insert.mp hyS with rfl | hyimg
    · exact absurd rfl hy
    · rcases Finset.mem_image.mp hyimg with ⟨k, _, hk⟩
      exact ⟨k, hk⟩
  -- Since 2 ∣ 8 = |P|, Cauchy gives an element y₂ ∈ P of order 2, forcing orderOf x₀ = 2,
  -- hence EVERY element of P satisfies y ^ 2 = 1!
  obtain ⟨y₂, hy₂⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hcardP_eq8]; norm_num : 2 ∣ Fintype.card P)
  have hy₂_ne1 : y₂ ≠ 1 := by intro h; rw [h, orderOf_one] at hy₂; norm_num at hy₂
  obtain ⟨k₂, hk₂⟩ := hall_in_orb y₂ hy₂_ne1
  have hord_x₀ : orderOf (x₀ : H) = 2 := by
    have h1 : orderOf (y₂ : H) = 2 := by rw [Subgroup.orderOf_coe]; exact hy₂
    rw [← hk₂] at h1
    change orderOf ((MulAut.conj (q ^ k₂.val)).toMonoidHom (x₀ : H)) = 2 at h1
    rwa [orderOf_injective (MulAut.conj (q ^ k₂.val)).toMonoidHom (MulAut.conj _).injective] at h1
  have hx₀_sq : (x₀ : H) ^ 2 = 1 :=
    Eq.subst (motive := fun k => (x₀ : H) ^ k = 1) hord_x₀ (pow_orderOf_eq_one (x₀ : H))
  have hexp2_P : ∀ y : P, (y : H) ^ 2 = 1 := by
    intro y
    by_cases hy : y = 1
    · simp [hy]
    · obtain ⟨k, rfl⟩ := hall_in_orb y hy
      change (q ^ k.val * (x₀ : H) * (q ^ k.val)⁻¹) ^ 2 = 1
      rw [conj_pow, hx₀_sq]
      group
  -- View P as a Sylow 2-subgroup of GL32 (since |P| = 8 = 2^3 = 2-part of 168),
  -- and unitriSubgroup is ALSO a Sylow 2-subgroup of GL32, so they are conjugate in GL32!
  let P_GL : Subgroup GL32 := (P : Subgroup H).map H.subtype
  have hcardP_GL : Nat.card P_GL = 8 := by
    have e := Subgroup.equivMapOfInjective (P : Subgroup H) H.subtype Subtype.val_injective
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, hcardP_eq8]
  have hP_isP : IsPGroup 2 P_GL :=
    IsPGroup.of_card (by rw [hcardP_GL]; exact (by norm_num : 8 = 2 ^ 3))
  have hU_isP : IsPGroup 2 unitriSubgroup :=
    IsPGroup.of_card (by rw [card_unitriSubgroup]; exact (by norm_num : 8 = 2 ^ 3))
  -- Maximize both into Sylow 2-subgroups of GL32; since 2-part of 168 is 8, both equal their Sylows!
  obtain ⟨S₁, hP_le_S₁⟩ := hP_isP.exists_le_sylow
  obtain ⟨S₂, hU_le_S₂⟩ := hU_isP.exists_le_sylow
  have hS_card : ∀ S : Sylow 2 GL32, Nat.card S = 8 := by
    intro S
    rw [S.card_eq_multiplicity, card_GL32]
    have hfac : (168 : ℕ).factorization 2 = 3 := by
      have h168 : (168 : ℕ) = 2 ^ 3 * 21 := by norm_num
      rw [h168, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide),
          Finsupp.single_eq_same]
      have h21 : (21 : ℕ).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)
      omega
    rw [hfac]; norm_num
  have hS₁_eq : (S₁ : Subgroup GL32) = P_GL :=
    Subgroup.eq_of_le_of_card_ge hP_le_S₁ (by rw [hS_card S₁, hcardP_GL]) |>.symm
  have hS₂_eq : (S₂ : Subgroup GL32) = unitriSubgroup :=
    Subgroup.eq_of_le_of_card_ge hU_le_S₂ (by rw [hS_card S₂, card_unitriSubgroup]) |>.symm
  -- By Sylow's theorem, there is g ∈ GL32 conjugating S₂ into S₁!
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq GL32 S₂ S₁
  -- Conjugate uGL4 ∈ unitriSubgroup = S₂ into S₁ = P_GL: it must square to 1!
  have hu_mem_S₂ : uGL4 ∈ (S₂ : Subgroup GL32) := by rw [hS₂_eq]; exact uGL4_mem_unitriSubgroup
  have hconj_mem : g * uGL4 * g⁻¹ ∈ (S₁ : Subgroup GL32) := by
    rw [← hg]
    exact ⟨uGL4, hu_mem_S₂, rfl⟩
  rw [hS₁_eq] at hconj_mem
  rcases hconj_mem with ⟨y, hyP, hyval⟩
  have hsq1 : (g * uGL4 * g⁻¹) ^ 2 = 1 := by
    have h1 := hexp2_P ⟨y, hyP⟩
    have h2 : (y : GL32) ^ 2 = 1 := by
      have := congrArg (H.subtype) h1
      simpa using this
    rw [← hyval]
    exact h2
  rw [conj_pow] at hsq1
  apply uGL4_sq_ne_one
  have := congrArg (fun z => g⁻¹ * z * g) hsq1
  simpa [mul_assoc] using this

/-! ### 4. The Three Subgroups $A, B, C \le \mathrm{AGL}(3, 2)$ and Triple Factorization -/

/-- Subgroup $A = \{(0, M) : M \in \mathrm{GL}(3, 2)\} \le \mathrm{AGL}(3, 2)$ (stabilizer of $0$). -/
def subA : Subgroup AGL32 where
  carrier := {g : AGL32 | g.v = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g₁ g₂ h1 h2
    have h1' : g₁.v = 0 := h1
    have h2' : g₂.v = 0 := h2
    change g₁.v + g₁.M.val.mulVec g₂.v = 0
    simp [h1', h2']
  inv_mem' := by
    intro g hg
    have hg' : g.v = 0 := hg
    change -(g.M⁻¹.val.mulVec g.v) = 0
    simp [hg']

/-- Subgroup $B = \{(u, M) : M e_0 = e_0\} \le \mathrm{AGL}(3, 2)$ (order $192 = 8 \times 24$). -/
def e0Vec : Vec3 := ![1, 0, 0]

def subB : Subgroup AGL32 where
  carrier := {g : AGL32 | g.M.val.mulVec e0Vec = e0Vec}
  one_mem' := by change (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec e0Vec = e0Vec; simp
  mul_mem' := by
    intro g₁ g₂ h1 h2
    have h1' : g₁.M.val.mulVec e0Vec = e0Vec := h1
    have h2' : g₂.M.val.mulVec e0Vec = e0Vec := h2
    change (g₁.M * g₂.M).val.mulVec e0Vec = e0Vec
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, h2', h1']
  inv_mem' := by
    intro g hg
    have hg' : g.M.val.mulVec e0Vec = e0Vec := hg
    change g.M⁻¹.val.mulVec e0Vec = e0Vec
    calc g.M⁻¹.val.mulVec e0Vec = g.M⁻¹.val.mulVec (g.M.val.mulVec e0Vec) := by rw [hg']
      _ = (g.M⁻¹.val * g.M.val).mulVec e0Vec := Matrix.mulVec_mulVec _ _ _
      _ = (g.M⁻¹ * g.M).val.mulVec e0Vec := by rw [Units.val_mul]
      _ = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec e0Vec := by rw [inv_mul_cancel, Units.val_one]
      _ = e0Vec := Matrix.one_mulVec _

/-- The Singer cycle $T \in \mathrm{GL}(3, 2)$ of order $7$ (multiplication by $t$ in
$\mathbb{F}_2[t]/(t^3 + t + 1)$). -/
def singerMat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 1; 1, 0, 1; 0, 1, 0]

lemma singerMat_pow_seven : singerMat ^ 7 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

def singerGL : GL32 where
  val := singerMat
  inv := singerMat ^ 6
  val_inv := by rw [← pow_succ', singerMat_pow_seven]
  inv_val := by rw [← pow_succ, singerMat_pow_seven]

def singerAGL : AGL32 := ⟨0, singerGL⟩

lemma singerGL_pow_seven : singerGL ^ 7 = 1 := by
  apply Units.ext; simpa [singerGL] using singerMat_pow_seven

lemma singerGL_transitive_nonzero (v : Vec3) (hv : v ≠ 0) :
    ∃ k : Fin 7, (singerGL ^ k.val).val.mulVec e0Vec = v := by
  have hv_cases : v = ![1,0,0] ∨ v = ![0,1,0] ∨ v = ![0,0,1] ∨
      v = ![1,1,0] ∨ v = ![0,1,1] ∨ v = ![1,1,1] ∨ v = ![1,0,1] := by
    generalize h0 : v 0 = a
    generalize h1 : v 1 = b
    generalize h2 : v 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c
    · exfalso; apply hv; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
    · right; left; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
    · right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
    · left; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
    · right; right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
    · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
    · right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2] <;> rfl
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by ext i; fin_cases i <;> decide⟩
  · exact ⟨1, by ext i; fin_cases i <;> decide⟩
  · exact ⟨2, by ext i; fin_cases i <;> decide⟩
  · exact ⟨3, by ext i; fin_cases i <;> decide⟩
  · exact ⟨4, by ext i; fin_cases i <;> decide⟩
  · exact ⟨5, by ext i; fin_cases i <;> decide⟩
  · exact ⟨6, by ext i; fin_cases i <;> decide⟩

/-- The Möbius bijection $\psi : \mathbb{P}^1(\mathbb{F}_7) \xrightarrow{\sim} \mathbb{F}_2^3$
mapping $\infty \mapsto 0$ and $k \mapsto T^k e_0$. -/
def p1ToVec3 : Option (ZMod 7) → Vec3
  | none => 0
  | some k => (singerGL ^ k.val).val.mulVec e0Vec

lemma p1ToVec3_bijective : Function.Bijective p1ToVec3 := by
  have hcard : Fintype.card (Option (ZMod 7)) = Fintype.card Vec3 := by decide
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, hcard⟩
  intro v
  by_cases hv : v = 0
  · exact ⟨none, hv.symm⟩
  · obtain ⟨k, hk⟩ := singerGL_transitive_nonzero v hv
    exact ⟨some (k.val : ZMod 7), by simpa [p1ToVec3, ZMod.val_natCast_of_lt k.isLt] using hk⟩

noncomputable def p1EquivVec3 : Option (ZMod 7) ≃ Vec3 :=
  Equiv.ofBijective p1ToVec3 p1ToVec3_bijective

/-- The Möbius action of $\mathrm{SL}(2, \mathbb{F}_7)$ on $\mathbb{P}^1(\mathbb{F}_7)$. -/
abbrev SL27 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)

def mobiusFun (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) : Option (ZMod 7) → Option (ZMod 7)
  | none => if M 1 0 = 0 then none else some (M 0 0 / M 1 0)
  | some z => if M 1 0 * z + M 1 1 = 0 then none else some ((M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1))

lemma mobiusFun_one (x : Option (ZMod 7)) : mobiusFun 1 x = x := by
  cases x with
  | none => simp [mobiusFun]
  | some z => simp [mobiusFun]

lemma mobiusFun_mul (M N : SL27) (x : Option (ZMod 7)) :
    mobiusFun (M.1 * N.1) x = mobiusFun M.1 (mobiusFun N.1 x) := by
  have hM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have := M.2; rw [Matrix.det_fin_two] at this; exact this
  have hN : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by
    have := N.2; rw [Matrix.det_fin_two] at this; exact this
  -- Pure field algebra on ZMod 7!
  cases x with
  | none =>
    simp only [mobiusFun, Matrix.mul_apply, Fin.sum_univ_two]
    by_cases hcN : N.1 1 0 = 0
    · have haN : N.1 0 0 ≠ 0 := by
        intro h0; rw [h0, hcN, zero_mul, mul_zero, sub_self] at hN; exact zero_ne_one hN
      simp only [hcN, mul_zero, add_zero, ↓reduceIte]
      by_cases hcM : M.1 1 0 = 0
      · simp [hcM]
      · have hmul_ne : M.1 1 0 * N.1 0 0 ≠ 0 := mul_ne_zero hcM haN
        simp only [hmul_ne, hcM, ↓reduceIte, Option.some.injEq]
        field_simp [hcM, haN]
    · simp only [hcN, ↓reduceIte]
      have hden_eq : M.1 1 0 * (N.1 0 0 / N.1 1 0) + M.1 1 1 =
          (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) / N.1 1 0 := by
        field_simp [hcN]
      rw [hden_eq]
      by_cases hnum : M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 = 0
      · simp [hnum]
      · have hdiv_ne : (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) / N.1 1 0 ≠ 0 :=
          div_ne_zero hnum hcN
        simp only [hnum, hdiv_ne, ↓reduceIte, Option.some.injEq]
        field_simp [hcN, hnum]
  | some z =>
    simp only [mobiusFun, Matrix.mul_apply, Fin.sum_univ_two]
    by_cases hdenN : N.1 1 0 * z + N.1 1 1 = 0
    · have hnumN : N.1 0 0 * z + N.1 0 1 ≠ 0 := by
        intro h0
        have : N.1 1 1 * (N.1 0 0 * z + N.1 0 1) - N.1 0 1 * (N.1 1 0 * z + N.1 1 1) = z := by
          linear_combination z * hN
        rw [h0, hdenN, mul_zero, mul_zero, sub_self] at this
        have hz0 : z = 0 := this.symm
        rw [hz0, mul_zero, zero_add] at h0 hdenN
        rw [h0, hdenN, mul_zero, zero_mul, sub_self] at hN
        exact zero_ne_one hN
      simp only [hdenN, ↓reduceIte]
      have hdenMN : (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) * z +
          (M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1) =
          M.1 1 0 * (N.1 0 0 * z + N.1 0 1) + M.1 1 1 * (N.1 1 0 * z + N.1 1 1) := by ring
      have hnumMN : (M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0) * z +
          (M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1) =
          M.1 0 0 * (N.1 0 0 * z + N.1 0 1) + M.1 0 1 * (N.1 1 0 * z + N.1 1 1) := by ring
      rw [hdenMN, hnumMN, hdenN, mul_zero, add_zero, mul_zero, add_zero]
      by_cases hcM : M.1 1 0 = 0
      · simp [hcM]
      · have hmul_ne : M.1 1 0 * (N.1 0 0 * z + N.1 0 1) ≠ 0 := mul_ne_zero hcM hnumN
        simp only [hmul_ne, hcM, ↓reduceIte, Option.some.injEq]
        field_simp [hcM, hnumN]
    · simp only [hdenN, ↓reduceIte]
      have hdenMN : (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) * z +
          (M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1) =
          M.1 1 0 * (N.1 0 0 * z + N.1 0 1) + M.1 1 1 * (N.1 1 0 * z + N.1 1 1) := by ring
      have hnumMN : (M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0) * z +
          (M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1) =
          M.1 0 0 * (N.1 0 0 * z + N.1 0 1) + M.1 0 1 * (N.1 1 0 * z + N.1 1 1) := by ring
      rw [hdenMN, hnumMN]
      have hden_eq : M.1 1 0 * ((N.1 0 0 * z + N.1 0 1) / (N.1 1 0 * z + N.1 1 1)) + M.1 1 1 =
          (M.1 1 0 * (N.1 0 0 * z + N.1 0 1) + M.1 1 1 * (N.1 1 0 * z + N.1 1 1)) /
            (N.1 1 0 * z + N.1 1 1) := by
        symm
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hdenN]
      have hnum_eq : M.1 0 0 * ((N.1 0 0 * z + N.1 0 1) / (N.1 1 0 * z + N.1 1 1)) + M.1 0 1 =
          (M.1 0 0 * (N.1 0 0 * z + N.1 0 1) + M.1 0 1 * (N.1 1 0 * z + N.1 1 1)) /
            (N.1 1 0 * z + N.1 1 1) := by
        symm
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hdenN]
      rw [hden_eq, hnum_eq]
      by_cases hcomb : M.1 1 0 * (N.1 0 0 * z + N.1 0 1) + M.1 1 1 * (N.1 1 0 * z + N.1 1 1) = 0
      · simp [hcomb]
      · have hdiv_ne : (M.1 1 0 * (N.1 0 0 * z + N.1 0 1) +
            M.1 1 1 * (N.1 1 0 * z + N.1 1 1)) / (N.1 1 0 * z + N.1 1 1) ≠ 0 :=
          div_ne_zero hcomb hdenN
        simp only [hcomb, hdiv_ne, ↓reduceIte, Option.some.injEq]
        rw [div_div_div_cancel_right₀ hdenN]

/-- The group homomorphism $\rho : \mathrm{SL}(2, \mathbb{F}_7) \to \mathrm{Sym}(\mathbb{F}_2^3)$
obtained by conjugating the Möbius action along $\psi : \mathbb{P}^1(\mathbb{F}_7) \simeq \mathbb{F}_2^3$. -/
noncomputable def sl27ToPerm : SL27 →* Equiv.Perm Vec3 where
  toFun M :=
    let eM : Equiv.Perm (Option (ZMod 7)) :=
      { toFun := mobiusFun M.1
        invFun := mobiusFun (M⁻¹).1
        left_inv := fun x => by
          rw [← mobiusFun_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
          exact mobiusFun_one x
        right_inv := fun x => by
          rw [← mobiusFun_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
          exact mobiusFun_one x }
    p1EquivVec3.symm.trans (eM.trans p1EquivVec3)
  map_one' := Equiv.ext fun v => by
    change p1EquivVec3 (mobiusFun (1 : SL27).1 (p1EquivVec3.symm v)) = v
    change p1EquivVec3 (mobiusFun 1 (p1EquivVec3.symm v)) = v
    rw [mobiusFun_one, Equiv.apply_symm_apply]
  map_mul' M N := Equiv.ext fun v => by
    change p1EquivVec3 (mobiusFun (M * N).1 (p1EquivVec3.symm v)) =
      p1EquivVec3 (mobiusFun M.1 (p1EquivVec3.symm (p1EquivVec3 (mobiusFun N.1 (p1EquivVec3.symm v)))))
    rw [Equiv.symm_apply_apply, Matrix.SpecialLinearGroup.coe_mul, mobiusFun_mul]

/-- The two standard generators $U = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
$S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ generate $\mathrm{SL}(2, \mathbb{F}_7)$. -/
def slU : SL27 := ⟨!![1, 1; 0, 1], by decide⟩
def slS : SL27 := ⟨!![0, -1; 1, 0], by decide⟩
def slUpper (k : ZMod 7) : SL27 := ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩
def slLower (k : ZMod 7) : SL27 := ⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two]⟩
def slDiag (a : ZMod 7) (ha : a ≠ 0) : SL27 :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

lemma slU_pow (k : ZMod 7) : (slU ^ k.val).1 = !![1, k; 0, 1] := by
  have hnat : ∀ n : ℕ, (slU ^ n).1 = !![1, (n : ZMod 7); 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [slU, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  simpa using hnat k.val

lemma sl27_closure_U_S : Subgroup.closure ({slU, slS} : Set SL27) = ⊤ := by
  set K := Subgroup.closure ({slU, slS} : Set SL27)
  have hU : slU ∈ K := Subgroup.subset_closure (by simp)
  have hS : slS ∈ K := Subgroup.subset_closure (by simp)
  have hUpow : ∀ k : ZMod 7, slUpper k ∈ K := by
    intro k
    have heq : slUpper k = slU ^ k.val := Subtype.ext (slU_pow k).symm
    rw [heq]; exact Subgroup.pow_mem K hU k.val
  have hLpow : ∀ k : ZMod 7, slLower k ∈ K := by
    intro k
    have heq : slLower k = slS⁻¹ * slUpper (-k) * slS := by
      have hSinv : (slS⁻¹).1 = !![0, 1; -1, 0] := by
        have h1' : slS.1 * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> decide
        have h2 : (slS⁻¹).1 * slS.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
        calc (slS⁻¹).1 = (slS⁻¹).1 * 1 := (Matrix.mul_one _).symm
          _ = (slS⁻¹).1 * (slS.1 * !![0, 1; -1, 0]) := by rw [h1']
          _ = ((slS⁻¹).1 * slS.1) * !![0, 1; -1, 0] := (Matrix.mul_assoc _ _ _).symm
          _ = !![0, 1; -1, 0] := by rw [h2, Matrix.one_mul]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hSinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [slS, slUpper, slLower, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    exact Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.inv_mem K hS) (hUpow (-k))) hS
  have hDiag : ∀ (a : ZMod 7) (ha : a ≠ 0), slDiag a ha ∈ K := by
    intro a ha
    have heq : slDiag a ha =
        slUpper (a - 1) * slLower 1 * slUpper (a⁻¹ - 1) * slLower (-a) := by
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [slDiag, slUpper, slLower, Matrix.mul_apply, Fin.sum_univ_two, ha]
      all_goals field_simp [ha]; ring
    rw [heq]
    exact Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.mul_mem K
      (hUpow (a - 1)) (hLpow 1)) (hUpow (a⁻¹ - 1))) (hLpow (-a))
  have hUpper : ∀ M : SL27, M.1 1 0 = 0 → M ∈ K := by
    intro M h10
    have hdet : M.1 0 0 * M.1 1 1 = 1 := by
      have := M.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this; exact this
    have ha0 : M.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hd : M.1 1 1 = (M.1 0 0)⁻¹ := by
      calc M.1 1 1 = (M.1 0 0)⁻¹ * (M.1 0 0 * M.1 1 1) := by field_simp [ha0]
        _ = (M.1 0 0)⁻¹ := by rw [hdet, mul_one]
    have heq : M = slDiag (M.1 0 0) ha0 * slUpper ((M.1 0 0)⁻¹ * M.1 0 1) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [slDiag, slUpper, Matrix.mul_apply, Fin.sum_univ_two, h10, hd, mul_inv_cancel_left₀ ha0]
    rw [heq]
    exact Subgroup.mul_mem K (hDiag (M.1 0 0) ha0) (hUpow ((M.1 0 0)⁻¹ * M.1 0 1))
  rw [eq_top_iff]
  intro M _
  by_cases hc : M.1 1 0 = 0
  · exact hUpper M hc
  · let U0 : SL27 := slUpper (-(M.1 0 0) * (M.1 1 0)⁻¹)
    have hU0 : U0 ∈ K := hUpow (-(M.1 0 0) * (M.1 1 0)⁻¹)
    have hSM : (slS * (U0 * M)).1 1 0 = 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      simp [slS, U0, slUpper, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      field_simp [hc]; ring
    have hmem : slS * (U0 * M) ∈ K := hUpper _ hSM
    have hM_eq : M = U0⁻¹ * (slS⁻¹ * (slS * (U0 * M))) := by group
    rw [hM_eq]
    exact Subgroup.mul_mem K (Subgroup.inv_mem K hU0)
      (Subgroup.mul_mem K (Subgroup.inv_mem K hS) hmem)

/-- The affine involution $(e_0, \mathrm{swap}_{1,2}) \in \mathrm{AGL}(3, 2)$ representing
$z \mapsto -1/z$ on $\mathbb{P}^1(\mathbb{F}_7)$. -/
def swap12Mat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]

lemma swap12Mat_sq : swap12Mat * swap12Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

def swap12GL : GL32 where
  val := swap12Mat
  inv := swap12Mat
  val_inv := swap12Mat_sq
  inv_val := swap12Mat_sq

def swap12AGL : AGL32 := ⟨e0Vec, swap12GL⟩

lemma zmod7_inv_table :
    (1 : ZMod 7)⁻¹ = 1 ∧ (2 : ZMod 7)⁻¹ = 4 ∧ (3 : ZMod 7)⁻¹ = 5 ∧
    (4 : ZMod 7)⁻¹ = 2 ∧ (5 : ZMod 7)⁻¹ = 3 ∧ (6 : ZMod 7)⁻¹ = 6 :=
  ⟨inv_eq_of_mul_eq_one_right (by decide), inv_eq_of_mul_eq_one_right (by decide),
   inv_eq_of_mul_eq_one_right (by decide), inv_eq_of_mul_eq_one_right (by decide),
   inv_eq_of_mul_eq_one_right (by decide), inv_eq_of_mul_eq_one_right (by decide)⟩

lemma mobiusFun_slU_some (k : ZMod 7) : mobiusFun slU.1 (some k) = some (k + 1) := by
  simp [mobiusFun, slU]

lemma mobiusFun_slS_eval :
    mobiusFun slS.1 none = some 0 ∧
    mobiusFun slS.1 (some 0) = none ∧
    mobiusFun slS.1 (some 1) = some 6 ∧
    mobiusFun slS.1 (some 2) = some 3 ∧
    mobiusFun slS.1 (some 3) = some 2 ∧
    mobiusFun slS.1 (some 4) = some 5 ∧
    mobiusFun slS.1 (some 5) = some 4 ∧
    mobiusFun slS.1 (some 6) = some 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := zmod7_inv_table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mobiusFun, slS]
  · simp [mobiusFun, slS]
  · simp only [mobiusFun, slS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, add_zero,
      one_ne_zero, ↓reduceIte, Option.some.injEq, div_eq_mul_inv, h1]; decide
  · simp only [mobiusFun, slS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, add_zero,
      div_eq_mul_inv, h2]
    rw [if_neg (by decide)]; decide
  · simp only [mobiusFun, slS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, add_zero,
      div_eq_mul_inv, h3]
    rw [if_neg (by decide)]; decide
  · simp only [mobiusFun, slS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, add_zero,
      div_eq_mul_inv, h4]
    rw [if_neg (by decide)]; decide
  · simp only [mobiusFun, slS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, add_zero,
      div_eq_mul_inv, h5]
    rw [if_neg (by decide)]; decide
  · simp only [mobiusFun, slS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, add_zero,
      div_eq_mul_inv, h6]
    rw [if_neg (by decide)]; decide

lemma sl27ToPerm_slU : sl27ToPerm slU = aglToPerm singerAGL := by
  ext v i
  obtain ⟨x, rfl⟩ := p1EquivVec3.surjective v
  simp only [sl27ToPerm, aglToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  change (p1ToVec3 (mobiusFun slU.1 x)) i = (aglAct singerAGL (p1ToVec3 x)) i
  cases x with
  | none =>
    simp [mobiusFun, slU, p1ToVec3, aglAct, singerAGL]
  | some k =>
    rw [mobiusFun_slU_some]
    have hz7 : ∀ z : ZMod 7, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by decide
    rcases hz7 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases i <;>
      simp [p1ToVec3, aglAct, singerAGL, singerGL, singerMat, e0Vec] <;> decide

lemma sl27ToPerm_slS : sl27ToPerm slS = aglToPerm swap12AGL := by
  ext v i
  obtain ⟨x, rfl⟩ := p1EquivVec3.surjective v
  simp only [sl27ToPerm, aglToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  change (p1ToVec3 (mobiusFun slS.1 x)) i = (aglAct swap12AGL (p1ToVec3 x)) i
  obtain ⟨hs_inf, hs0, hs1, hs2, hs3, hs4, hs5, hs6⟩ := mobiusFun_slS_eval
  cases x with
  | none =>
    rw [hs_inf]
    fin_cases i <;>
      simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, e0Vec]
  | some k =>
    have hz7 : ∀ z : ZMod 7, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by decide
    rcases hz7 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs0]
      fin_cases i
      · simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]; decide
      · simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]
      · simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]
    · rw [hs1]; fin_cases i <;> (simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]; decide)
    · rw [hs2]; fin_cases i <;> (simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]; decide)
    · rw [hs3]; fin_cases i <;> (simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]; decide)
    · rw [hs4]; fin_cases i <;> (simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]; decide)
    · rw [hs5]; fin_cases i <;> (simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]; decide)
    · rw [hs6]; fin_cases i <;> (simp [p1ToVec3, aglAct, swap12AGL, swap12GL, swap12Mat, singerGL, singerMat, e0Vec]; decide)

/-- Every element of $\mathrm{SL}(2, \mathbb{F}_7)$ acts on $\mathbb{F}_2^3$ as an affine map
in $\mathrm{AGL}(3, 2)$! -/
lemma sl27ToPerm_mem_aglRange (M : SL27) : sl27ToPerm M ∈ aglToPerm.range := by
  have hle : Subgroup.closure ({slU, slS} : Set SL27) ≤ aglToPerm.range.comap sl27ToPerm := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨singerAGL, sl27ToPerm_slU.symm⟩
    · exact ⟨swap12AGL, sl27ToPerm_slS.symm⟩
  rw [sl27_closure_U_S] at hle
  exact hle (Subgroup.mem_top M)

/-- Subgroup $C \le \mathrm{AGL}(3, 2)$: the image of $\mathrm{SL}(2, \mathbb{F}_7)$ inside
$\mathrm{AGL}(3, 2)$ under `aglToPerm`. -/
noncomputable def subC : Subgroup AGL32 :=
  sl27ToPerm.range.comap aglToPerm

lemma singerAGL_mem_subC : singerAGL ∈ subC := ⟨slU, sl27ToPerm_slU⟩
lemma swap12AGL_mem_subC : swap12AGL ∈ subC := ⟨slS, sl27ToPerm_slS⟩

/-- **Triple Factorization $G = AB = AC = BC$:** all three pairwise products equal $\mathrm{AGL}(3, 2)$. -/
theorem agl32_eq_subA_mul_subB : SubgroupMulEqTop subA subB := by
  intro g
  refine ⟨⟨0, g.M⟩, rfl, ⟨g.M⁻¹.val.mulVec g.v, 1⟩, ?_, ?_⟩
  · change (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec e0Vec = e0Vec; simp
  · apply AGL32.ext
    · change 0 + g.M.val.mulVec (g.M⁻¹.val.mulVec g.v) = g.v
      rw [zero_add, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
    · exact mul_one g.M

theorem agl32_eq_subA_mul_subC : SubgroupMulEqTop subA subC := by
  intro g
  -- C acts transitively on Vec3 since singerAGL is transitive on Vec3 \ {0} and swap12AGL swaps 0 ↔ e0Vec.
  have htrans : ∀ x : Vec3, ∃ c ∈ subC, aglAct c x = 0 := by
    intro x
    by_cases hx : x = 0
    · exact ⟨1, subC.one_mem, by rw [hx, aglAct_one]⟩
    · obtain ⟨k, hk⟩ := singerGL_transitive_nonzero x hx
      refine ⟨swap12AGL * singerAGL⁻¹ ^ k.val,
        subC.mul_mem swap12AGL_mem_subC (subC.pow_mem (subC.inv_mem singerAGL_mem_subC) k.val), ?_⟩
      rw [aglAct_mul]
      have hpow : aglAct (singerAGL⁻¹ ^ k.val) x = e0Vec := by
        have h1 : aglAct (singerAGL ^ k.val) e0Vec = x := by
          have hpow_agl : ∀ n : ℕ, (singerAGL ^ n) = ⟨0, singerGL ^ n⟩ := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ, ih]
              ext : 1
              · change 0 + (singerGL ^ n).val.mulVec 0 = 0; simp
              · rw [pow_succ]; rfl
          rw [hpow_agl]
          simpa [aglAct] using hk
        calc aglAct (singerAGL⁻¹ ^ k.val) x
            = aglAct ((singerAGL ^ k.val)⁻¹) (aglAct (singerAGL ^ k.val) e0Vec) := by
                rw [inv_pow, h1]
          _ = aglAct ((singerAGL ^ k.val)⁻¹ * singerAGL ^ k.val) e0Vec := (aglAct_mul _ _ _).symm
          _ = e0Vec := by rw [inv_mul_cancel, aglAct_one]
      rw [hpow]
      ext i; fin_cases i <;> decide
  obtain ⟨c, hcC, hc⟩ := htrans (aglAct g⁻¹ 0)
  refine ⟨g * c⁻¹, ?_, c, hcC, by group⟩
  change (g * c⁻¹).v = 0
  have hact0 : aglAct (g * c⁻¹) 0 = 0 := by
    calc aglAct (g * c⁻¹) 0 = aglAct g (aglAct c⁻¹ 0) := aglAct_mul g c⁻¹ 0
      _ = aglAct g (aglAct c⁻¹ (aglAct c (aglAct g⁻¹ 0))) := by rw [hc]
      _ = aglAct g (aglAct (c⁻¹ * c) (aglAct g⁻¹ 0)) := by rw [aglAct_mul c⁻¹ c]
      _ = aglAct g (aglAct g⁻¹ 0) := by rw [inv_mul_cancel, aglAct_one]
      _ = aglAct (g * g⁻¹) 0 := (aglAct_mul g g⁻¹ 0).symm
      _ = 0 := by rw [mul_inv_cancel, aglAct_one]
  simpa [aglAct] using hact0

theorem agl32_eq_subB_mul_subC : SubgroupMulEqTop subB subC := by
  intro g
  have hv_ne : g.M⁻¹.val.mulVec e0Vec ≠ 0 := by
    intro h0
    have := congrArg (g.M.val.mulVec) h0
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    have h00 := congrFun this 0
    revert h00; decide
  obtain ⟨k, hk⟩ := singerGL_transitive_nonzero (g.M⁻¹.val.mulVec e0Vec) hv_ne
  -- Take c = singerAGL⁻¹ ^ k.val ∈ subC; then (g * c⁻¹).M = g.M * singerGL^k maps e0Vec to e0Vec!
  refine ⟨g * singerAGL ^ k.val, ?_, (singerAGL ^ k.val)⁻¹,
    subC.inv_mem (subC.pow_mem singerAGL_mem_subC k.val), by group⟩
  change (g * singerAGL ^ k.val).M.val.mulVec e0Vec = e0Vec
  have hpowM : (singerAGL ^ k.val).M = singerGL ^ k.val := by
    change aglProj (singerAGL ^ k.val) = singerGL ^ k.val
    rw [map_pow]; rfl
  change (g.M * (singerAGL ^ k.val).M).val.mulVec e0Vec = e0Vec
  rw [hpowM, Units.val_mul, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

/-! ### 5. $(2, 7) \notin \Gamma_{Nc}(A) \cup \Gamma_{Nc}(B) \cup \Gamma_{Nc}(C)$ -/

theorem not_hasNCriticalEdge_subA_2_7 : ¬ HasNCriticalEdge subA 2 7 := by
  intro h
  have hinj : Function.Injective (aglProj.comp subA.subtype) := by
    rintro ⟨g₁, h1⟩ ⟨g₂, h2⟩ heq
    exact Subtype.ext (AGL32.ext (h1.trans h2.symm) heq)
  exact not_hasNCriticalEdge_GL32_2_7 (hasNCriticalEdge_of_injective _ hinj h)

/-- $|B| = 192 = 2^6 \cdot 3$, so $7 \nmid |B|$ and hence $(2, 7) \notin \Gamma_{Nc}(B)$. -/
lemma card_subB : Nat.card subB = 192 := by
  -- |subB| = 8 * |{M ∈ GL32 | M * e0 = e0}| = 8 * (168 / 7) = 8 * 24 = 192!
  -- By orbit-stabilizer on the transitive action of GL32 on Vec3 \ {0} (size 7)!
  let stab0 : Subgroup GL32 :=
    { carrier := {M : GL32 | M.val.mulVec e0Vec = e0Vec}
      one_mem' := by simp
      mul_mem' := fun {M₁ M₂} h1 h2 => by
        have h1' : M₁.val.mulVec e0Vec = e0Vec := h1
        have h2' : M₂.val.mulVec e0Vec = e0Vec := h2
        change (M₁ * M₂).val.mulVec e0Vec = e0Vec
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, h2', h1']
      inv_mem' := fun {M} hM => by
        have hM' : M.val.mulVec e0Vec = e0Vec := hM
        change M⁻¹.val.mulVec e0Vec = e0Vec
        calc M⁻¹.val.mulVec e0Vec = M⁻¹.val.mulVec (M.val.mulVec e0Vec) := by rw [hM']
          _ = (M⁻¹ * M).val.mulVec e0Vec := by rw [Matrix.mulVec_mulVec, Units.val_mul]
          _ = e0Vec := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec] }
  -- Count cosets of stab0 in GL32: bijection GL32 ⧸ stab0 ≃ {v : Vec3 // v ≠ 0} (card 7)!
  have hindex : stab0.index = 7 := by
    let f : GL32 ⧸ stab0 → {v : Vec3 // v ≠ 0} :=
      Quotient.lift (fun M => ⟨M.val.mulVec e0Vec, by
        intro h0
        have := congrArg (M⁻¹.val.mulVec) h0
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
        have h00 := congrFun this 0
        revert h00; decide⟩) (by
        intro M₁ M₂ hrel
        change (QuotientGroup.leftRel stab0) M₁ M₂ at hrel
        rw [QuotientGroup.leftRel_apply] at hrel
        ext : 1
        change M₁.val.mulVec e0Vec = M₂.val.mulVec e0Vec
        have h1 : (M₁⁻¹ * M₂).val.mulVec e0Vec = e0Vec := hrel
        rw [Units.val_mul, ← Matrix.mulVec_mulVec] at h1
        calc M₁.val.mulVec e0Vec = M₁.val.mulVec (M₁⁻¹.val.mulVec (M₂.val.mulVec e0Vec)) := by rw [h1]
          _ = M₂.val.mulVec e0Vec := by
                rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
                    Matrix.one_mulVec])
    have hbij : Function.Bijective f := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using QuotientGroup.induction_on with | H M₁ =>
        induction q₂ using QuotientGroup.induction_on with | H M₂ =>
        rw [QuotientGroup.eq]
        change (M₁⁻¹ * M₂).val.mulVec e0Vec = e0Vec
        have heq : M₁.val.mulVec e0Vec = M₂.val.mulVec e0Vec := congrArg Subtype.val hq
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← heq, Matrix.mulVec_mulVec, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      · rintro ⟨v, hv⟩
        obtain ⟨k, hk⟩ := singerGL_transitive_nonzero v hv
        exact ⟨QuotientGroup.mk (singerGL ^ k.val), Subtype.ext hk⟩
    rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective f hbij)]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ : Finset Vec3).filter (fun v => v ≠ 0) = Finset.univ \ {0} := by
      ext x; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
    simp [Vec3]
  have hcard_stab : Nat.card stab0 = 24 := by
    have hlag := Subgroup.card_mul_index stab0
    rw [hindex, card_GL32] at hlag
    omega
  let e : subB ≃ Vec3 × stab0 :=
    { toFun := fun g => (g.1.v, ⟨g.1.M, g.2⟩)
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, hcard_stab]
  have hV : Nat.card Vec3 = 8 := by rw [Nat.card_eq_fintype_card]; simp [Vec3]
  rw [hV]

theorem not_hasNCriticalEdge_subB_2_7 : ¬ HasNCriticalEdge subB 2 7 := by
  rintro ⟨H, _, _, _, _, h7d, _, _, _, _⟩
  have h7B : 7 ∣ Nat.card subB := h7d.trans (Subgroup.card_subgroup_dvd_card H)
  rw [card_subB] at h7B
  norm_num at h7B

/-- The projection `aglProj` is INJECTIVE on `subC`, because `ker(aglProj) ∩ subC` is a
`singerGL`-invariant subgroup of `Vec3` not containing `e0Vec` (since $3/2 = 5 \ne 6$ in
$\mathbb{F}_7$!). -/
lemma aglProj_injective_on_subC : Function.Injective (aglProj.comp subC.subtype) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨g, hgC⟩ hgM
  -- g = ⟨g.v, 1⟩ ∈ subC!
  have hM1 : g.M = 1 := hgM
  suffices hv0 : g.v = 0 by
    exact Subtype.ext (AGL32.ext hv0 hM1)
  by_contra hv_ne
  -- Since singerGL acts transitively on Vec3 \ {0}, conjugating g by singerAGL^k ∈ subC
  -- puts the pure translation ⟨e0Vec, 1⟩ inside subC!
  obtain ⟨k, hk⟩ := singerGL_transitive_nonzero g.v hv_ne
  have hpowM : ∀ n : ℕ, (singerAGL ^ n) = ⟨0, singerGL ^ n⟩ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      ext : 1
      · change 0 + (singerGL ^ n).val.mulVec 0 = 0; simp
      · rw [pow_succ]; rfl
  have he0_mem : (⟨e0Vec, 1⟩ : AGL32) ∈ subC := by
    have hconj : (singerAGL ^ k.val)⁻¹ * g * singerAGL ^ k.val = ⟨e0Vec, 1⟩ := by
      have h1 : singerAGL ^ k.val * ⟨e0Vec, 1⟩ = g * singerAGL ^ k.val := by
        rw [hpowM]
        ext : 1
        · change 0 + (singerGL ^ k.val).val.mulVec e0Vec = g.v + g.M.val.mulVec 0
          rw [zero_add, hk, Matrix.mulVec_zero, add_zero]
        · change singerGL ^ k.val * 1 = g.M * singerGL ^ k.val
          rw [mul_one, hM1, one_mul]
      calc (singerAGL ^ k.val)⁻¹ * g * singerAGL ^ k.val
          = (singerAGL ^ k.val)⁻¹ * (g * singerAGL ^ k.val) := mul_assoc _ _ _
        _ = (singerAGL ^ k.val)⁻¹ * (singerAGL ^ k.val * ⟨e0Vec, 1⟩) := by rw [h1]
        _ = ⟨e0Vec, 1⟩ := by group
    rw [← hconj]
    exact subC.mul_mem (subC.mul_mem (subC.inv_mem (subC.pow_mem singerAGL_mem_subC k.val)) hgC)
      (subC.pow_mem singerAGL_mem_subC k.val)
  -- Therefore some M ∈ SL(2, ZMod 7) induces translation by e0Vec under p1EquivVec3!
  rcases he0_mem with ⟨M, hM⟩
  have hpt : ∀ x : Option (ZMod 7), p1ToVec3 (mobiusFun M.1 x) = p1ToVec3 x + e0Vec := by
    intro x
    have hx := congrFun (congrArg DFunLike.coe hM) (p1EquivVec3 x)
    simp only [sl27ToPerm, aglToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.symm_apply_apply] at hx
    simpa [p1EquivVec3, aglAct] using hx
  -- Evaluate at none (∞), some 0, some 1, some 2!
  have hinf : mobiusFun M.1 none = some 0 := by
    apply p1ToVec3_bijective.1
    rw [hpt none]
    ext i; fin_cases i <;> decide
  have h0 : mobiusFun M.1 (some 0) = none := by
    apply p1ToVec3_bijective.1
    rw [hpt (some 0)]
    ext i; fin_cases i <;> decide
  have h1 : mobiusFun M.1 (some 1) = some 3 := by
    apply p1ToVec3_bijective.1
    rw [hpt (some 1)]
    ext i; fin_cases i <;> decide
  have h2 : mobiusFun M.1 (some 2) = some 6 := by
    apply p1ToVec3_bijective.1
    rw [hpt (some 2)]
    ext i; fin_cases i <;> decide
  -- From hinf = some 0: M 1 0 ≠ 0 and M 0 0 = 0!
  simp only [mobiusFun] at hinf h0 h1 h2
  have hc_ne : M.1 1 0 ≠ 0 := by
    intro h; rw [if_pos h] at hinf; cases hinf
  rw [if_neg hc_ne, Option.some.injEq] at hinf
  have ha0 : M.1 0 0 = 0 := (div_eq_zero_iff.mp hinf).resolve_right hc_ne
  -- From h0 = none: M 1 1 = 0!
  have hd0 : M.1 1 1 = 0 := by
    by_contra hd_ne
    have : M.1 1 0 * 0 + M.1 1 1 ≠ 0 := by simpa using hd_ne
    rw [if_neg this] at h0; cases h0
  -- From h1 = some 3: M 0 1 / M 1 0 = 3!
  have hden1 : M.1 1 0 * 1 + M.1 1 1 ≠ 0 := by simpa [hd0] using hc_ne
  rw [if_neg hden1, Option.some.injEq] at h1
  have hb_div : M.1 0 1 / M.1 1 0 = 3 := by simpa [ha0, hd0] using h1
  -- From h2 = some 6: (M 0 1) / (2 * M 1 0) = 6, i.e. 3 / 2 = 6 in ZMod 7 — FALSE (3/2 = 5 ≠ 6)!
  have hden2 : M.1 1 0 * 2 + M.1 1 1 ≠ 0 := by
    rw [hd0, add_zero]; exact mul_ne_zero hc_ne (by decide)
  rw [if_neg hden2, Option.some.injEq] at h2
  simp only [ha0, hd0, zero_mul, zero_add, add_zero] at h2
  have h32 : (3 : ZMod 7) / 2 = 6 := by
    rw [← hb_div, div_div]
    exact h2
  have h3_eq : (3 : ZMod 7) = 6 * 2 := by
    rw [← h32, div_mul_cancel₀ _ (by decide)]
  revert h3_eq; decide

theorem not_hasNCriticalEdge_subC_2_7 : ¬ HasNCriticalEdge subC 2 7 :=
  fun h => not_hasNCriticalEdge_GL32_2_7 (hasNCriticalEdge_of_injective _ aglProj_injective_on_subC h)

/-! ### 6. $(2, 7) \in \Gamma_{Nc}(\mathrm{AGL}(3, 2))$ via the Schmidt $(2, 7)$-Subgroup $\mathbb{F}_2^3 \rtimes C_7$ -/

/-- The Frobenius subgroup $S = \mathbb{F}_2^3 \rtimes \langle T \rangle \le \mathrm{AGL}(3, 2)$
of order $56 = 8 \times 7$. -/
def subS : Subgroup AGL32 where
  carrier := {g : AGL32 | ∃ k : Fin 7, g.M = singerGL ^ k.val}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨k₁, h1⟩ ⟨k₂, h2⟩
    refine ⟨⟨(k₁.val + k₂.val) % 7, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    change g₁.M * g₂.M = singerGL ^ ((k₁.val + k₂.val) % 7)
    rw [h1, h2, ← pow_add]
    have hdiv : k₁.val + k₂.val = 7 * ((k₁.val + k₂.val) / 7) + (k₁.val + k₂.val) % 7 :=
      (Nat.div_add_mod _ _).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, singerGL_pow_seven, one_pow, one_mul]
  inv_mem' := by
    rintro g ⟨k, hk⟩
    refine ⟨⟨(7 - k.val) % 7, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    change g.M⁻¹ = singerGL ^ ((7 - k.val) % 7)
    rw [hk]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_add]
    have hsum : k.val + (7 - k.val) % 7 = 7 ∨ k.val + (7 - k.val) % 7 = 0 := by omega
    rcases hsum with h7 | h0
    · rw [h7]; exact singerGL_pow_seven
    · rw [h0]; rfl

lemma card_subS : Nat.card subS = 56 := by
  have hordT : orderOf singerGL = 7 := by
    refine orderOf_eq_prime singerGL_pow_seven ?_
    intro h1
    have h10 := congrArg (fun g : GL32 => g.val 1 0) h1
    revert h10; decide
  let e : subS ≃ Vec3 × Fin 7 :=
    { toFun := fun g => (g.1.v, g.2.choose)
      invFun := fun p => ⟨⟨p.1, singerGL ^ p.2.val⟩, ⟨p.2, rfl⟩⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        exact AGL32.ext rfl hg.choose_spec.symm
      right_inv := fun ⟨v, k⟩ => by
        ext : 1
        · rfl
        · have hspec : singerGL ^ (⟨k, rfl⟩ : ∃ j : Fin 7, singerGL ^ k.val = singerGL ^ j.val).choose.val =
              singerGL ^ k.val :=
            (⟨k, rfl⟩ : ∃ j : Fin 7, singerGL ^ k.val = singerGL ^ j.val).choose_spec.symm
          have hmod := pow_eq_pow_iff_modEq.mp hspec
          rw [hordT] at hmod
          exact Fin.ext (by
            rw [Nat.ModEq, Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt k.isLt] at hmod
            exact hmod) }
  rw [Nat.card_congr e, Nat.card_prod]
  have hV : Nat.card Vec3 = 8 := by rw [Nat.card_eq_fintype_card]; simp [Vec3]
  have h7 : Nat.card (Fin 7) = 7 := by simp
  rw [hV, h7]

/-- The normal translation subgroup $V_S = \{(v, 1)\} \trianglelefteq S$ of order $8$. -/
def subS_V : Subgroup subS where
  carrier := {g : subS | g.1.M = 1}
  one_mem' := rfl
  mul_mem' := fun {g₁ g₂} h1 h2 => by change g₁.1.M * g₂.1.M = 1; rw [h1, h2, mul_one]
  inv_mem' := fun {g} hg => by change g.1.M⁻¹ = 1; rw [hg, inv_one]

lemma subS_V_normal : subS_V.Normal := by
  constructor
  intro n hn g
  change g.1.M * n.1.M * g.1.M⁻¹ = 1
  have hn' : n.1.M = 1 := hn
  rw [hn', mul_one, mul_inv_cancel]

lemma card_subS_V : Nat.card subS_V = 8 := by
  let e : subS_V ≃ Vec3 :=
    { toFun := fun g => g.1.1.v
      invFun := fun v => ⟨⟨⟨v, 1⟩, ⟨0, rfl⟩⟩, rfl⟩
      left_inv := fun ⟨⟨g, _⟩, hM⟩ => Subtype.ext (Subtype.ext (AGL32.ext rfl hM.symm))
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; simp [Vec3]

theorem subS_isSchmidtGroup : IsSchmidtGroup 2 7 subS := by
  refine ⟨by decide, by decide, by decide,
    by rw [card_subS]; norm_num, by rw [card_subS]; norm_num, ?_, ?_, ?_, ?_⟩
  · intro r hr hrd
    rw [card_subS] at hrd
    have h56 : (56 : ℕ) = 2 ^ 3 * 7 := by norm_num
    rw [h56] at hrd
    rcases hr.dvd_mul.mp hrd with h2 | h7
    · left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h2)
    · right; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h7
  · -- S is NOT nilpotent because (e0Vec, 1) (order 2) and (0, singerGL) (order 7) do not commute,
    -- whereas in a finite nilpotent group, the unique Sylow 7-subgroup Q = ⟨x7⟩ is normal!
    intro hnil
    let x2 : subS := ⟨⟨e0Vec, 1⟩, ⟨0, rfl⟩⟩
    let x7 : subS := ⟨singerAGL, ⟨1, by simp [singerAGL]⟩⟩
    have hord7 : orderOf x7 = 7 := by
      refine orderOf_eq_prime ?_ ?_
      · apply Subtype.ext
        have hpow : ∀ n : ℕ, (singerAGL ^ n) = ⟨0, singerGL ^ n⟩ := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ, ih]
            apply AGL32.ext
            · change 0 + (singerGL ^ n).val.mulVec 0 = 0; simp
            · rw [pow_succ]; rfl
        change singerAGL ^ 7 = 1
        rw [hpow, singerGL_pow_seven]; rfl
      · intro h1
        have := congrArg (fun z : subS => z.1.M.val 1 0) h1
        revert this; decide
    -- In a nilpotent finite group, every Sylow 7-subgroup Q is normal!
    have hQisP : IsPGroup 7 (Subgroup.zpowers x7) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hord7]; exact (pow_one 7).symm)
    obtain ⟨Q, hQle⟩ := hQisP.exists_le_sylow
    have hQcard : Nat.card Q = 7 := by
      rw [Q.card_eq_multiplicity, card_subS]
      have h56 : (56 : ℕ) = 8 * 7 := by norm_num
      have hfac : (56 : ℕ).factorization 7 = 1 := by
        rw [h56, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_self (by decide),
          Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
      rw [hfac, pow_one]
    have hQeq : (Q : Subgroup subS) = Subgroup.zpowers x7 :=
      (Subgroup.eq_of_le_of_card_ge hQle (by rw [hQcard, Nat.card_zpowers, hord7])).symm
    have hQnorm : (Subgroup.zpowers x7).Normal := by
      rw [← hQeq]
      exact ((Group.isNilpotent_of_finite_tfae (G := subS)).out 0 3 rfl rfl).mp hnil 7 inferInstance Q
    -- Then x2 * x7 * x2⁻¹ ∈ ⟨x7⟩, so ⁅x2, x7⁆ = x2 * x7 * x2⁻¹ * x7⁻¹ ∈ subS_V ⊓ ⟨x7⟩ = ⊥!
    have hcomm_memV : x2 * x7 * x2⁻¹ * x7⁻¹ ∈ subS_V := by
      have h1 : x2 * (x7 * x2⁻¹ * x7⁻¹) ∈ subS_V :=
        subS_V.mul_mem (show x2 ∈ subS_V from rfl)
          (subS_V_normal.conj_mem x2⁻¹ (subS_V.inv_mem (show x2 ∈ subS_V from rfl)) x7)
      simpa [mul_assoc] using h1
    have hcomm_memQ : x2 * x7 * x2⁻¹ * x7⁻¹ ∈ Subgroup.zpowers x7 :=
      (Subgroup.zpowers x7).mul_mem (hQnorm.conj_mem x7 (Subgroup.mem_zpowers x7) x2)
        ((Subgroup.zpowers x7).inv_mem (Subgroup.mem_zpowers x7))
    have hcomm_eq1 : x2 * x7 * x2⁻¹ * x7⁻¹ = 1 := by
      have hd1 : orderOf (x2 * x7 * x2⁻¹ * x7⁻¹) ∣ 8 := by
        rw [← card_subS_V]
        have h := orderOf_dvd_natCard (⟨x2 * x7 * x2⁻¹ * x7⁻¹, hcomm_memV⟩ : subS_V)
        rwa [← Subgroup.orderOf_coe] at h
      have hd2 : orderOf (x2 * x7 * x2⁻¹ * x7⁻¹) ∣ 7 := by
        have h := orderOf_dvd_natCard (⟨x2 * x7 * x2⁻¹ * x7⁻¹, hcomm_memQ⟩ : Subgroup.zpowers x7)
        rw [Nat.card_zpowers, hord7, ← Subgroup.orderOf_coe] at h
        exact h
      have hcop : Nat.Coprime 8 7 := by decide
      have h1 : orderOf (x2 * x7 * x2⁻¹ * x7⁻¹) = 1 :=
        Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
      exact orderOf_eq_one_iff.mp h1
    have hcomm : x2 * x7 = x7 * x2 := by
      calc x2 * x7 = (x2 * x7 * x2⁻¹ * x7⁻¹) * (x7 * x2) := by group
        _ = 1 * (x7 * x2) := by rw [hcomm_eq1]
        _ = x7 * x2 := one_mul _
    have hneq : (x2 * x7).1.v ≠ (x7 * x2).1.v := by
      intro heq
      have h0 := congrFun heq 0
      change (e0Vec + (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec 0) 0 =
        (0 + singerGL.val.mulVec e0Vec) 0 at h0
      revert h0; decide
    exact hneq (congrArg (fun z : subS => z.1.v) hcomm)
  · -- Every proper subgroup K < S is nilpotent!
    intro K hK
    have hKdvd : Nat.card K ∣ 56 := card_subS ▸ Subgroup.card_subgroup_dvd_card K
    by_cases h7K : 7 ∣ Nat.card K
    · -- Then K contains an element y of order 7 (hence y.1.M = singerGL^r with r ≠ 0).
      -- Check K ∩ subS_V: it is invariant under y, hence either ⊥ or subS_V!
      obtain ⟨y, hyK, hy_ord⟩ : ∃ y ∈ K, orderOf y = 7 := by
        let : Fintype K := Fintype.ofFinite K
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card 7 (by rw [← Nat.card_eq_fintype_card]; exact h7K : 7 ∣ Fintype.card K)
        exact ⟨y.1, y.2, by rw [Subgroup.orderOf_coe]; exact hy⟩
      have hyM_ne1 : y.1.M ≠ 1 := by
        intro h1
        have hsq : y ^ 2 = 1 := by
          rw [sq]
          apply Subtype.ext
          apply AGL32.ext
          · change y.1.v + y.1.M.val.mulVec y.1.v = 0
            rw [h1]; ext i; simp; exact CharTwo.add_self_eq_zero _
          · change y.1.M * y.1.M = 1
            rw [h1, mul_one]
        have hdvd2 := orderOf_dvd_of_pow_eq_one hsq
        rw [hy_ord] at hdvd2; norm_num at hdvd2
      -- Show K ∩ subS_V = ⊥ (if nonzero, conjugation by powers of y generates all of subS_V,
      -- forcing |K| = 56 and K = ⊤, contradicting hK!).
      have hcap_bot : K ⊓ subS_V = ⊥ := by
        by_contra hne
        obtain ⟨z, hz, hz1⟩ : ∃ z ∈ K ⊓ subS_V, z ≠ 1 := by
          by_contra hall; push Not at hall
          exact hne ((Subgroup.eq_bot_iff_forall _).mpr hall)
        have hzK : z ∈ K := hz.1
        have hzV : z ∈ subS_V := hz.2
        have hzv : z.1.v ≠ 0 := by
          intro h0; apply hz1; exact Subtype.ext (AGL32.ext h0 hzV)
        -- Every element of subS_V lies in K because ⟨y.1.M⟩ = ⟨singerGL⟩ is transitive on Vec3 \ {0}!
        obtain ⟨r, hr⟩ := y.2
        have hr_ne0 : r.val ≠ 0 := by
          intro h0; apply hyM_ne1; rw [hr, h0]; rfl
        have hV_le_K : subS_V ≤ K := by
          intro w hw
          by_cases hwv : w.1.v = 0
          · have : w = 1 := Subtype.ext (AGL32.ext hwv hw)
            rw [this]; exact K.one_mem
          · obtain ⟨k₁, hk₁⟩ := singerGL_transitive_nonzero z.1.v hzv
            obtain ⟨k₂, hk₂⟩ := singerGL_transitive_nonzero w.1.v hwv
            -- Find m : ℕ such that r.val * m ≡ k₂.val - k₁.val (mod 7)!
            have hr_z : (r.val : ZMod 7) ≠ 0 := by
              intro h0
              have := (ZMod.natCast_eq_zero_iff r.val 7).mp h0
              have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne0) this
              omega
            let mZ : ZMod 7 := ((k₂.val : ZMod 7) - (k₁.val : ZMod 7)) * (r.val : ZMod 7)⁻¹
            have hconj_eq : y ^ mZ.val * z * (y ^ mZ.val)⁻¹ = w := by
              apply Subtype.ext
              have hM_pow : ∀ n : ℕ, (y ^ n).1.M = singerGL ^ (r.val * n) := by
                intro n; induction n with
                | zero => simp; rfl
                | succ n ih =>
                  rw [pow_succ, Nat.mul_succ, pow_add]
                  change (y ^ n).1.M * y.1.M = _
                  rw [ih, hr]
              have hconj_v : (y ^ mZ.val * z * (y ^ mZ.val)⁻¹).1.v =
                  (y ^ mZ.val).1.M.val.mulVec z.1.v := by
                have hzm : z.1.M = 1 := hzV
                change ((y ^ mZ.val).1.v + (y ^ mZ.val).1.M.val.mulVec z.1.v) +
                  ((y ^ mZ.val).1.M * z.1.M).val.mulVec (-( (y ^ mZ.val).1.M⁻¹.val.mulVec (y ^ mZ.val).1.v )) = _
                rw [hzm, mul_one, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
                    ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
                abel
              have hconj_m : (y ^ mZ.val * z * (y ^ mZ.val)⁻¹).1.M = 1 := by
                have hzm : z.1.M = 1 := hzV
                change (y ^ mZ.val).1.M * z.1.M * (y ^ mZ.val).1.M⁻¹ = 1
                rw [hzm, mul_one, mul_inv_cancel]
              refine AGL32.ext ?_ (hconj_m.trans (hw : w.1.M = 1).symm)
              rw [hconj_v, hM_pow, ← hk₁, Matrix.mulVec_mulVec, ← Units.val_mul, ← pow_add]
              have hmod : r.val * mZ.val + k₁.val ≡ k₂.val [MOD 7] := by
                rw [← ZMod.natCast_eq_natCast_iff]
                push_cast
                simp only [mZ, ZMod.natCast_zmod_val]
                have := mul_inv_cancel₀ hr_z
                linear_combination ((k₂.val : ZMod 7) - (k₁.val : ZMod 7)) * this
              have hpow_eq : singerGL ^ (r.val * mZ.val + k₁.val) = singerGL ^ k₂.val := by
                have hordT : orderOf singerGL = 7 := by
                  refine orderOf_eq_prime singerGL_pow_seven ?_
                  intro h1
                  have := congrArg (fun g : GL32 => g.val 1 0) h1
                  revert this; decide
                have hmod' : r.val * mZ.val + k₁.val ≡ k₂.val [MOD orderOf singerGL] := by
                  rw [hordT]; exact hmod
                exact pow_eq_pow_iff_modEq.mpr hmod'
              rw [hpow_eq, hk₂]
            rw [← hconj_eq]
            exact K.mul_mem (K.mul_mem (K.pow_mem hyK mZ.val) hzK) (K.inv_mem (K.pow_mem hyK mZ.val))
        -- Then 8 ∣ |K| and 7 ∣ |K|, so 56 ∣ |K|, forcing K = ⊤!
        have h8K : 8 ∣ Nat.card K := by
          rw [← card_subS_V]
          exact Subgroup.card_dvd_of_le hV_le_K
        have h56K : 56 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h8K h7K
        have hK_eq : Nat.card K = Nat.card subS := by
          rw [card_subS]; exact Nat.dvd_antisymm hKdvd h56K
        exact hK (Subgroup.eq_top_of_card_eq K hK_eq)
      -- Since K ∩ subS_V = ⊥, K injects into subS ⧸ subS_V (order 7), so |K| = 7 (cyclic → nilpotent)!
      have hcardK_dvd7 : Nat.card K ∣ 7 := by
        have := subS_V_normal
        have hquot : Nat.card (subS ⧸ subS_V) = 7 := by
          have h := Subgroup.card_eq_card_quotient_mul_card_subgroup subS_V
          rw [card_subS, card_subS_V] at h; omega
        let qmap := (QuotientGroup.mk' subS_V).comp K.subtype
        have hqinj : Function.Injective qmap := by
          rw [injective_iff_map_eq_one]
          rintro ⟨x, hxK⟩ hx
          have hxV : x ∈ subS_V := (QuotientGroup.eq_one_iff x).mp hx
          have hbot : x ∈ K ⊓ subS_V := ⟨hxK, hxV⟩
          rw [hcap_bot, Subgroup.mem_bot] at hbot
          exact Subtype.ext hbot
        rw [← hquot]
        have hle : Nat.card (K.map (QuotientGroup.mk' subS_V)) ∣ Nat.card (subS ⧸ subS_V) :=
          Subgroup.card_subgroup_dvd_card _
        have hcard_map : Nat.card (K.map (QuotientGroup.mk' subS_V)) = Nat.card K := by
          let eK : K ≃ K.map (QuotientGroup.mk' subS_V) :=
            { toFun := fun x => ⟨qmap x, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y => ⟨y.2.choose, y.2.choose_spec.1⟩
              left_inv := fun x => hqinj (a₂ := x) (by
                change qmap ⟨_, _⟩ = qmap x
                exact (⟨x.1, x.2, rfl⟩ : ∃ a ∈ K, QuotientGroup.mk' subS_V a = qmap x).choose_spec.2)
              right_inv := fun y => Subtype.ext y.2.choose_spec.2 }
          exact (Nat.card_congr eK).symm
        rwa [hcard_map] at hle
      have hK7 : Nat.card K = 7 := Nat.dvd_antisymm hcardK_dvd7 h7K
      exact isNilpotent_of_isCyclic (isCyclic_of_prime_card (p := 7) hK7)
    · -- 7 ∤ |K|, so |K| ∣ 8, hence K is a 2-group, hence nilpotent!
      have hK_dvd8 : Nat.card K ∣ 8 := by
        have h56 : (56 : ℕ) = 8 * 7 := by norm_num
        rw [h56] at hKdvd
        have hcop : Nat.Coprime (Nat.card K) 7 :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7K |>.symm
        exact hcop.dvd_of_dvd_mul_right hKdvd
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow (by decide)).mp (show Nat.card K ∣ 2 ^ 3 from hK_dvd8)
      exact (IsPGroup.of_card hm).isNilpotent
  · -- subS_V is a normal Sylow 2-subgroup of S!
    have hP : IsPGroup 2 subS_V :=
      IsPGroup.of_card (by rw [card_subS_V]; exact (by norm_num : 8 = 2 ^ 3))
    obtain ⟨P, hle⟩ := hP.exists_le_sylow
    have hP_card : Nat.card P = 8 := by
      rw [P.card_eq_multiplicity, card_subS]
      have hfac : (56 : ℕ).factorization 2 = 3 := by
        have h56 : (56 : ℕ) = 2 ^ 3 * 7 := by norm_num
        rw [h56, Nat.factorization_mul (by norm_num) (by norm_num),
            Finsupp.add_apply, Nat.Prime.factorization_pow (by decide),
            Finsupp.single_eq_same]
        have h7 : (7 : ℕ).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by norm_num)
        omega
      rw [hfac]; norm_num
    have hP_eq : (P : Subgroup subS) = subS_V :=
      (Subgroup.eq_of_le_of_card_ge hle (by rw [hP_card, card_subS_V])).symm
    exact ⟨P, by rw [hP_eq]; exact subS_V_normal⟩

theorem hasNCriticalEdge_AGL32_2_7 : HasNCriticalEdge AGL32 2 7 :=
  ⟨subS, subS_isSchmidtGroup⟩

/-! ### 7. Verbatim Negative Resolution of Kourovka Problem 20.66 -/

/-- **Verbatim Disproof of Kourovka Problem 20.66:**
There exists a finite group $G = \mathrm{AGL}(3, 2)$ and subgroups $A, B, C \le G$ with
$G = AB = AC = BC$, yet $(2, 7) \in \Gamma_{Nc}(G)$ while
$(2, 7) \notin \Gamma_{Nc}(A) \cup \Gamma_{Nc}(B) \cup \Gamma_{Nc}(C)$. -/
theorem kourovka_20_66_disproof :
    ¬ ∀ (G : Type) [Group G] [Finite G] (A B C : Subgroup G),
      SubgroupMulEqTop A B → SubgroupMulEqTop A C → SubgroupMulEqTop B C →
      ∀ p q : ℕ, HasNCriticalEdge G p q ↔
        HasNCriticalEdge A p q ∨ HasNCriticalEdge B p q ∨ HasNCriticalEdge C p q := by
  intro hall
  have hiff := hall AGL32 subA subB subC
    agl32_eq_subA_mul_subB agl32_eq_subA_mul_subC agl32_eq_subB_mul_subC 2 7
  rcases hiff.mp hasNCriticalEdge_AGL32_2_7 with hA | hB | hC
  · exact not_hasNCriticalEdge_subA_2_7 hA
  · exact not_hasNCriticalEdge_subB_2_7 hB
  · exact not_hasNCriticalEdge_subC_2_7 hC

#print axioms card_GL32
#print axioms not_hasNCriticalEdge_GL32_2_7
#print axioms agl32_eq_subA_mul_subB
#print axioms agl32_eq_subA_mul_subC
#print axioms agl32_eq_subB_mul_subC
#print axioms not_hasNCriticalEdge_subA_2_7
#print axioms not_hasNCriticalEdge_subB_2_7
#print axioms not_hasNCriticalEdge_subC_2_7
#print axioms hasNCriticalEdge_AGL32_2_7
#print axioms kourovka_20_66_disproof

end Kourovka20_66AGL32Disproof
