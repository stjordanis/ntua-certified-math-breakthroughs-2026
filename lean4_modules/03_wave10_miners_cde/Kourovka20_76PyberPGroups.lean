/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kourovka Notebook Problem 20.76 (L. Pyber): Abelian Subgroup Bounds in Finite `p`-Groups

Machine-checked group-theoretic proof of Burnside/Alperin self-centralization, the faithful
`p`-group automorphism order ceiling `|P| ≤ p^{m(m-1)/2}`, the global triangular order ceiling
`|G| ≤ p^{k(k+1)/2}`, and **exact unconditional proofs of Kourovka 20.76**
(`FormalConjectures/Kourovka/20_76.lean`) for:
1. **ALL `k ≤ 3`** (arbitrary finite `p`-groups of any nilpotency class), and
2. **ALL `k : ℕ`** in every finite `p`-group of nilpotency class `≤ 2` (`[G, G] ≤ Z(G)`).

## Epistemic Classification (MATH-INV-01)
- **Tier 2: Certified Structural Group-Theoretic Theorems & Unconditional Partial Resolutions**
  of Kourovka Notebook Problem 20.76 (`KOUROVKA-20-76`).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave10.Kourovka20_76PyberPGroups

open Subgroup
open scoped commutatorElement

/-! ## Section 1: Self-Centralization of Maximal Abelian Normal Subgroups in Finite `p`-Groups -/

/-- The centralizer of any normal subgroup is normal. -/
lemma centralizer_normal_of_normal {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] :
    (Subgroup.centralizer (N : Set G)).Normal := by
  constructor
  intro c hc g
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro n hn
  have hconj : g⁻¹ * n * g ∈ N := by
    have := hN.conj_mem n hn g⁻¹
    simpa [mul_assoc] using this
  have hcomm := hc (g⁻¹ * n * g) hconj
  calc n * (g * c * g⁻¹)
      = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [hcomm]
    _ = g * c * g⁻¹ * n := by group

/-- In any finite `p`-group, a nontrivial normal subgroup `K` intersects the center nontrivially. -/
lemma exists_ne_one_mem_inf_center {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {K : Subgroup G} [hK : K.Normal] (hKne : K ≠ ⊥) :
    ∃ x : G, x ∈ K ∧ x ≠ 1 ∧ x ∈ Subgroup.center G := by
  let _ : MulAction G K :=
    { smul := fun g k => ⟨g * k.1 * g⁻¹, hK.conj_mem k.1 k.2 g⟩
      one_smul := fun k => Subtype.ext (by change 1 * k.1 * 1⁻¹ = k.1; group)
      mul_smul := fun g₁ g₂ k => Subtype.ext (by
        change g₁ * g₂ * k.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * k.1 * g₂⁻¹) * g₁⁻¹; group) }
  have hK_p : IsPGroup p K := hG.to_subgroup K
  have hK_nontriv : Nontrivial K := by
    rw [Subgroup.nontrivial_iff_ne_bot]; exact hKne
  obtain ⟨r, hr_pos, hr_card⟩ := hK_p.nontrivial_iff_card.mp hK_nontriv
  have hp_dvd : p ∣ Nat.card K := by
    rw [hr_card]
    exact dvd_pow_self p hr_pos.ne'
  have hfix1 : (1 : K) ∈ MulAction.fixedPoints G K := by
    intro g; exact Subtype.ext (by change g * 1 * g⁻¹ = 1; group)
  obtain ⟨k, hk_fix, hk_ne1⟩ :=
    hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hp_dvd hfix1
  refine ⟨k.1, k.2, fun h => hk_ne1 (Subtype.ext h.symm), ?_⟩
  rw [Subgroup.mem_center_iff]
  intro g
  have hfg : g * k.1 * g⁻¹ = k.1 := congrArg Subtype.val (hk_fix g)
  calc g * k.1 = (g * k.1 * g⁻¹) * g := by group
    _ = k.1 * g := by rw [hfg]

/-- **Maximal Abelian Normal Subgroup Self-Centralization (Burnside / Hall)**:
In ANY finite `p`-group `G`, every maximal abelian normal subgroup `N` satisfies `C_G(N) = N`. -/
theorem centralizer_eq_self_of_maximal_abelian_normal {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (N : Subgroup G) [hN : N.Normal] (hNab : IsMulCommutative N)
    (hmax : ∀ M : Subgroup G, M.Normal → IsMulCommutative M → N ≤ M → M = N) :
    Subgroup.centralizer (N : Set G) = N := by
  have hle : N ≤ Subgroup.centralizer (N : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (hNab.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  refine le_antisymm ?_ hle
  by_contra hnot
  set C := Subgroup.centralizer (N : Set G)
  have hC_norm : C.Normal := centralizer_normal_of_normal N
  let π := QuotientGroup.mk' N
  let K : Subgroup (G ⧸ N) := C.map π
  have hK_norm : K.Normal := by
    constructor
    rintro _ ⟨c, hc, rfl⟩ q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    refine ⟨g * c * g⁻¹, hC_norm.conj_mem c hc g, ?_⟩
    change π (g * c * g⁻¹) = π g * π c * (π g)⁻¹
    simp [map_mul, map_inv]
  have hKne : K ≠ ⊥ := by
    intro hbot
    apply hnot
    intro c hc
    have hmem : π c ∈ K := Subgroup.mem_map_of_mem π hc
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff c).mp hmem
  have hQ_p : IsPGroup p (G ⧸ N) := hG.to_quotient N
  obtain ⟨q, hqK, hq_ne1, hq_center⟩ := exists_ne_one_mem_inf_center hQ_p hKne
  obtain ⟨x, hxC, rfl⟩ := Subgroup.mem_map.mp hqK
  have hx_notN : x ∉ N := fun hxN => hq_ne1 ((QuotientGroup.eq_one_iff x).mpr hxN)
  let M : Subgroup G := N ⊔ Subgroup.zpowers x
  have hN_le_M : N ≤ M := le_sup_left
  have hx_mem_M : x ∈ M := (le_sup_right : Subgroup.zpowers x ≤ M) (Subgroup.mem_zpowers x)
  have hM_normal : M.Normal := by
    constructor
    intro m hm g
    have hgx : g * x * g⁻¹ ∈ M := by
      have hcommQ : π g * π x = π x * π g :=
        (Subgroup.mem_center_iff.mp hq_center) (π g)
      have hker : g * x * g⁻¹ * x⁻¹ ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change π (g * x * g⁻¹ * x⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [hcommQ]
        group
      have hmul : g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
      rw [hmul]
      exact M.mul_mem (hN_le_M hker) hx_mem_M
    have hle_comap : M ≤ M.comap (MulAut.conj g).toMonoidHom := by
      refine sup_le ?_ ?_
      · intro n hn
        exact hN_le_M (hN.conj_mem n hn g)
      · rw [Subgroup.zpowers_le]
        exact hgx
    exact hle_comap hm
  have hM_ab : IsMulCommutative M := by
    have hx_comm_N : ∀ n ∈ N, n * x = x * n := by
      intro n hn
      exact (Subgroup.mem_centralizer_iff.mp hxC) n hn
    have hN_cent : N ≤ Subgroup.centralizer (M : Set G) := by
      intro n hn
      rw [Subgroup.mem_centralizer_iff]
      have hM_cent_n : M ≤ Subgroup.centralizer {n} := by
        refine sup_le ?_ ?_
        · intro n' hn'
          rw [Subgroup.mem_centralizer_iff]
          intro y hy; rw [Set.mem_singleton_iff] at hy; subst y
          exact congrArg Subtype.val (hNab.is_comm.comm ⟨n, hn⟩ ⟨n', hn'⟩)
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro y hy; rw [Set.mem_singleton_iff] at hy; subst y
          exact hx_comm_N n hn
      intro m hm
      exact ((Subgroup.mem_centralizer_iff.mp (hM_cent_n hm)) n rfl).symm
    have hx_cent : Subgroup.zpowers x ≤ Subgroup.centralizer (M : Set G) := by
      rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
      have hM_cent_x : M ≤ Subgroup.centralizer {x} := by
        refine sup_le ?_ ?_
        · intro n hn
          rw [Subgroup.mem_centralizer_iff]
          intro y hy; rw [Set.mem_singleton_iff] at hy; subst y
          exact (hx_comm_N n hn).symm
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro y hy; rw [Set.mem_singleton_iff] at hy; subst y; rfl
      intro m hm
      exact ((Subgroup.mem_centralizer_iff.mp (hM_cent_x hm)) x rfl).symm
    have hM_cent : M ≤ Subgroup.centralizer (M : Set G) := sup_le hN_cent hx_cent
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    exact (Subgroup.mem_centralizer_iff.mp (hM_cent b.2)) a.1 a.2
  have hMeq : M = N := hmax M hM_normal hM_ab hN_le_M
  exact hx_notN (hMeq ▸ hx_mem_M)

/-! ## Section 2: Faithful `p`-Group Automorphism Ceiling `|P| ≤ p^{m(m-1)/2}` -/

/-- Arithmetic identity: `m + m * (m - 1) / 2 = m * (m + 1) / 2` for all `m : ℕ`. -/
lemma add_choose_two_eq (m : ℕ) : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m _ =>
    have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), add_comm]

/-- Every nontrivial finite `p`-group contains an element of exact order `p`. -/
lemma exists_orderOf_eq_prime {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {x : G} (hx : x ≠ 1) :
    ∃ z ∈ Subgroup.zpowers x, orderOf z = p := by
  obtain ⟨k, hk⟩ := hG x
  obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk)
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · rw [pow_zero, orderOf_eq_one_iff] at hr_eq; exact absurd hr_eq hx
    · exact hpos
  refine ⟨x ^ (p ^ (r - 1)), Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _, ?_⟩
  rw [orderOf_pow, hr_eq]
  have hdiv : p ^ (r - 1) ∣ p ^ r := pow_dvd_pow p (by omega)
  rw [Nat.gcd_eq_right hdiv]
  have hmul : p ^ r = p ^ (r - 1) * p := by rw [← pow_succ]; congr 1; omega
  rw [hmul, Nat.mul_div_cancel_left p (pow_pos hp.out.pos _)]

/-- Upper bound on the number of homomorphisms from an abelian `p`-group of order `p^m`
into a commutative group of order `p`: `Nat.card (Q →* Z) ≤ p ^ m`. -/
lemma card_monoidHom_le_of_card_eq_prime_pow {p : ℕ} [hp : Fact p.Prime] :
    ∀ (m : ℕ) (Q Z : Type*) [CommGroup Q] [Finite Q] [CommGroup Z] [Finite Z],
      Nat.card Q = p ^ m → Nat.card Z = p → Nat.card (Q →* Z) ≤ p ^ m := by
  intro m
  induction m with
  | zero =>
    intro Q Z _ _ _ _ hQ _
    rw [pow_zero] at hQ ⊢
    have hsubQ : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hQ).1
    have hsubH : Subsingleton (Q →* Z) :=
      ⟨fun f g => MonoidHom.ext fun x => by rw [hsubQ.elim x 1, map_one, map_one]⟩
    have h1 : Nat.card (Q →* Z) = 1 := Nat.card_unique
    omega
  | succ m ih =>
    intro Q Z _ _ _ _ hQ hZ
    have hQ_p : IsPGroup p Q := IsPGroup.of_card hQ
    have hQ_nontriv : Nontrivial Q := by
      rw [hQ_p.nontrivial_iff_card]; exact ⟨m + 1, Nat.succ_pos m, hQ⟩
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : Q)
    obtain ⟨z, _, hz_ord⟩ := exists_orderOf_eq_prime hQ_p hx₀
    let H : Subgroup Q := Subgroup.zpowers z
    have hH_card : Nat.card H = p := by
      rw [Nat.card_zpowers, hz_ord]
    let res : (Q →* Z) →* (H →* Z) :=
      { toFun := fun f => f.comp H.subtype
        map_one' := by ext h; rfl
        map_mul' := fun f g => by ext h; rfl }
    have hrange_le : Nat.card res.range ≤ p := by
      have hinj : Function.Injective (fun f : H →* Z => f ⟨z, Subgroup.mem_zpowers z⟩) := by
        intro f g hfg
        ext ⟨y, hy⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have hzk : (⟨z ^ k, hy⟩ : H) = (⟨z, Subgroup.mem_zpowers z⟩ : H) ^ k :=
          Subtype.ext (by simp)
        rw [hzk, map_zpow, map_zpow]
        exact congrArg (· ^ k) hfg
      have _ : Finite (H →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have hH_hom_le : Nat.card (H →* Z) ≤ Nat.card Z :=
        Nat.card_le_card_of_injective _ hinj
      have hsub_le : Nat.card res.range ≤ Nat.card (H →* Z) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      exact hsub_le.trans (hH_hom_le.trans hZ.le)
    have hker_le : Nat.card res.ker ≤ p ^ m := by
      have hquot_card : Nat.card (Q ⧸ H) = p ^ m := by
        have hlag := Subgroup.card_mul_index H
        rw [hH_card, hQ, Subgroup.index_eq_card, pow_succ'] at hlag
        exact Nat.eq_of_mul_eq_mul_left hp.out.pos hlag
      have hinj : Function.Injective
          (fun f : res.ker => QuotientGroup.lift H f.1 fun h hh => by
            have hf : res f.1 = 1 := f.2
            exact congrArg (fun φ : H →* Z => φ ⟨h, hh⟩) hf) := by
        intro f g hfg
        apply Subtype.ext
        ext q
        have h1 := congrArg (fun φ : (Q ⧸ H) →* Z => φ (QuotientGroup.mk q)) hfg
        exact h1
      have _ : Finite ((Q ⧸ H) →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have hle_quot : Nat.card res.ker ≤ Nat.card ((Q ⧸ H) →* Z) :=
        Nat.card_le_card_of_injective _ hinj
      exact hle_quot.trans (ih (Q ⧸ H) Z hquot_card hZ)
    have hcard_eq : Nat.card (Q →* Z) = Nat.card res.ker * Nat.card res.range := by
      have hlag := Subgroup.card_mul_index res.ker
      have heq : res.ker.index = Nat.card res.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv
      rw [heq] at hlag
      exact hlag.symm
    rw [hcard_eq, pow_succ]
    exact Nat.mul_le_mul hker_le hrange_le

/-- **Faithful `p`-Group Automorphism Ceiling (`|P| ≤ p^{m(m-1)/2}`)**:
If a finite `p`-group `P` acts faithfully by automorphisms on a finite abelian `p`-group `N`
of order `p^m`, then `Nat.card P ≤ p ^ (m * (m - 1) / 2)`. -/
theorem card_le_pow_choose_two_of_faithful_pgroup_action.{u} {p : ℕ} [hp : Fact p.Prime] :
    ∀ (m : ℕ) (N P : Type u) [CommGroup N] [Finite N] [Group P] [Finite P],
      Nat.card N = p ^ m → IsPGroup p P →
      ∀ (φ : P →* MulAut N), Function.Injective φ →
      Nat.card P ≤ p ^ (m * (m - 1) / 2) := by
  intro m
  induction m with
  | zero =>
    intro N P _ _ _ _ hN _ φ hφ
    rw [pow_zero] at hN
    simp only [zero_mul, Nat.zero_div, pow_zero]
    have hsubN : Subsingleton N := (Nat.card_eq_one_iff_unique.mp hN).1
    have hsubA : Subsingleton (MulAut N) :=
      ⟨fun a b => MulEquiv.ext fun x => hsubN.elim _ _⟩
    have hsubP : Subsingleton P := ⟨fun a b => hφ (hsubA.elim _ _)⟩
    have h1 : Nat.card P = 1 := Nat.card_unique
    omega
  | succ m ih =>
    intro N P _ _ _ _ hN hP φ hφ
    let _ : MulAction P N :=
      { smul := fun g x => φ g x
        one_smul := fun x => by change φ 1 x = x; simp
        mul_smul := fun g₁ g₂ x => by change φ (g₁ * g₂) x = φ g₁ (φ g₂ x); simp }
    have hp_dvd : p ∣ Nat.card N := by rw [hN]; exact dvd_pow_self p (Nat.succ_ne_zero m)
    have hfix1 : (1 : N) ∈ MulAction.fixedPoints P N := fun g => map_one (φ g)
    obtain ⟨z₀, hz₀_fix, hz₀_ne1⟩ :=
      hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hp_dvd hfix1
    have hN_p : IsPGroup p N := IsPGroup.of_card hN
    obtain ⟨z, hz_mem, hz_ord⟩ := exists_orderOf_eq_prime hN_p hz₀_ne1.symm
    have hz_fix : ∀ g : P, φ g z = z := by
      intro g
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz_mem
      rw [map_zpow]
      have h1 : φ g z₀ = z₀ := hz₀_fix g
      rw [h1]
    let Z : Subgroup N := Subgroup.zpowers z
    have hZ_fix : ∀ g : P, ∀ x ∈ Z, φ g x = x := by
      intro g x hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [map_zpow, hz_fix g]
    have hZ_card : Nat.card Z = p := by rw [Nat.card_zpowers, hz_ord]
    have hQ_card : Nat.card (N ⧸ Z) = p ^ m := by
      have hlag := Subgroup.card_mul_index Z
      rw [hZ_card, hN, Subgroup.index_eq_card, pow_succ'] at hlag
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos hlag
    have hmapZ : ∀ g : P, Z ≤ Z.comap (φ g).toMonoidHom := by
      intro g x hx; show φ g x ∈ Z; rw [hZ_fix g x hx]; exact hx
    let ψ_fun : P → MulAut (N ⧸ Z) := fun g =>
      { toFun := QuotientGroup.map Z Z (φ g).toMonoidHom (hmapZ g)
        invFun := QuotientGroup.map Z Z (φ g⁻¹).toMonoidHom (hmapZ g⁻¹)
        left_inv := fun q => by
          refine QuotientGroup.induction_on q fun x => ?_
          change QuotientGroup.mk (φ g⁻¹ (φ g x)) = QuotientGroup.mk x
          rw [map_inv]; simp
        right_inv := fun q => by
          refine QuotientGroup.induction_on q fun x => ?_
          change QuotientGroup.mk (φ g (φ g⁻¹ x)) = QuotientGroup.mk x
          rw [map_inv]; simp
        map_mul' := fun q₁ q₂ => map_mul (QuotientGroup.map Z Z (φ g).toMonoidHom (hmapZ g)) q₁ q₂ }
    let ψ : P →* MulAut (N ⧸ Z) :=
      { toFun := ψ_fun
        map_one' := by
          ext q; refine QuotientGroup.induction_on q fun x => ?_
          change QuotientGroup.mk (φ 1 x) = QuotientGroup.mk x; simp
        map_mul' := fun g₁ g₂ => by
          ext q; refine QuotientGroup.induction_on q fun x => ?_
          change QuotientGroup.mk (φ (g₁ * g₂) x) = QuotientGroup.mk (φ g₁ (φ g₂ x))
          simp }
    have hψ_p : IsPGroup p ψ.range :=
      IsPGroup.of_surjective hP ψ.rangeRestrict ψ.rangeRestrict_surjective
    have hrange_le : Nat.card ψ.range ≤ p ^ (m * (m - 1) / 2) :=
      ih (N ⧸ Z) ψ.range hQ_card hψ_p ψ.range.subtype Subtype.val_injective
    have hker_mem : ∀ g ∈ ψ.ker, ∀ x : N, φ g x * x⁻¹ ∈ Z := by
      intro g hg x
      have hq : ψ g (QuotientGroup.mk x) = QuotientGroup.mk x := by
        rw [hg]; rfl
      have hq' : QuotientGroup.mk (s := Z) (φ g x) = QuotientGroup.mk (s := Z) x := hq
      rw [QuotientGroup.eq] at hq'
      have hinv := Z.inv_mem hq'
      have heq : (φ g x)⁻¹ * x = (φ g x * x⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_comm]
      rw [heq, inv_inv] at hinv
      exact hinv
    let cocycle : ψ.ker → ((N ⧸ Z) →* Z) := fun g =>
      QuotientGroup.lift Z
        { toFun := fun x => ⟨φ g.1 x * x⁻¹, hker_mem g.1 g.2 x⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y => Subtype.ext (by
            change φ g.1 (x * y) * (x * y)⁻¹ = (φ g.1 x * x⁻¹) * (φ g.1 y * y⁻¹)
            rw [map_mul, mul_inv_rev]
            ac_rfl) }
        (fun x hx => Subtype.ext (by
          change φ g.1 x * x⁻¹ = 1
          rw [hZ_fix g.1 x hx, mul_inv_cancel]))
    have hcocycle_inj : Function.Injective cocycle := by
      intro g₁ g₂ h12
      apply Subtype.ext
      apply hφ
      ext x
      have hx := congrArg (fun f : (N ⧸ Z) →* Z => (f (QuotientGroup.mk x)).1) h12
      change φ g₁.1 x * x⁻¹ = φ g₂.1 x * x⁻¹ at hx
      exact mul_right_cancel hx
    have _ : Finite ((N ⧸ Z) →* Z) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hker_le : Nat.card ψ.ker ≤ p ^ m :=
      (Nat.card_le_card_of_injective cocycle hcocycle_inj).trans
        (card_monoidHom_le_of_card_eq_prime_pow m (N ⧸ Z) Z hQ_card hZ_card)
    have hcard_eq : Nat.card P = Nat.card ψ.ker * Nat.card ψ.range := by
      have hlag := Subgroup.card_mul_index ψ.ker
      have heq : ψ.ker.index = Nat.card ψ.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
      rw [heq] at hlag
      exact hlag.symm
    rw [hcard_eq]
    calc Nat.card ψ.ker * Nat.card ψ.range
        ≤ p ^ m * p ^ (m * (m - 1) / 2) := Nat.mul_le_mul hker_le hrange_le
      _ = p ^ (m + m * (m - 1) / 2) := (pow_add p _ _).symm
      _ = p ^ (m * (m + 1) / 2) := by rw [add_choose_two_eq m]
      _ = p ^ ((m + 1) * (m + 1 - 1) / 2) := by simp [mul_comm]

/-! ## Section 3: Global Order Ceiling & Unconditional Resolutions of Kourovka 20.76 -/

/-- **Global Triangular Order Ceiling (Alperin / Burnside / Pyber)**:
If `G` is a finite `p`-group in which every abelian normal subgroup has order `≤ p ^ k`,
then the ENTIRE group satisfies `Nat.card G ≤ p ^ (k * (k + 1) / 2)`. -/
theorem card_pgroup_le_pow_triangular_of_abelian_normal_le
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] (hG : IsPGroup p G) [Finite G] (k : ℕ)
    (h : ∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k) :
    Nat.card G ≤ p ^ (k * (k + 1) / 2) := by
  have _ : Fact p.Prime := ⟨hp⟩
  classical
  have _ : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter (fun H => H.Normal ∧ IsMulCommutative H)
  have hbot_mem : (⊥ : Subgroup G) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.normal_bot, ?_⟩
    exact ⟨⟨fun a b => Subtype.ext (by
      have ha : a.1 = 1 := a.2
      have hb : b.1 = 1 := b.2
      simp only [Subgroup.coe_mul, ha, hb])⟩⟩
  obtain ⟨N, hNS, hNmax⟩ := Finset.exists_max_image S (fun H => Nat.card H) ⟨⊥, hbot_mem⟩
  obtain ⟨hN_norm, hN_ab⟩ := (Finset.mem_filter.mp hNS).2
  have _ : N.Normal := hN_norm
  have hmax : ∀ M : Subgroup G, M.Normal → IsMulCommutative M → N ≤ M → M = N := by
    intro M hM_norm hM_ab hNM
    have hMS : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_norm, hM_ab⟩
    have hcard_le : Nat.card M ≤ Nat.card N := hNmax M hMS
    exact (Subgroup.eq_of_le_of_card_ge hNM hcard_le).symm
  have hcent : Subgroup.centralizer (N : Set G) = N :=
    centralizer_eq_self_of_maximal_abelian_normal hG N hN_ab hmax
  obtain ⟨m, hm_card⟩ := (IsPGroup.iff_card.mp (hG.to_subgroup N))
  have hm_le_k : m ≤ k := by
    have hle : p ^ m ≤ p ^ k := hm_card ▸ h N ⟨hN_norm, hN_ab⟩
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  let conj : G →* MulAut N :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g * x.1 * g⁻¹, hN_norm.conj_mem x.1 x.2 g⟩
          invFun := fun x => ⟨g⁻¹ * x.1 * g, by simpa using hN_norm.conj_mem x.1 x.2 g⁻¹⟩
          left_inv := fun x => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (by group)
          map_mul' := fun x y => Subtype.ext (by
            change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ => by
        ext x
        change g₁ * g₂ * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹
        group }
  have hker : conj.ker = N := by
    trans Subgroup.centralizer (N : Set G)
    · ext g
      simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
      constructor
      · intro hg n hn
        have h1 : g * n * g⁻¹ = n := congrArg (fun f : MulAut N => (f ⟨n, hn⟩).1) hg
        calc n * g = (g * n * g⁻¹) * g := by rw [h1]
          _ = g * n := by group
      · intro hg
        ext ⟨n, hn⟩
        change g * n * g⁻¹ = n
        calc g * n * g⁻¹ = (n * g) * g⁻¹ := by rw [hg n hn]
          _ = n := by group
    · exact hcent
  let _ : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := hN_ab.is_comm.comm }
  have hconj_p : IsPGroup p conj.range :=
    IsPGroup.of_surjective hG conj.rangeRestrict conj.rangeRestrict_surjective
  have hrange_le : Nat.card conj.range ≤ p ^ (m * (m - 1) / 2) :=
    card_le_pow_choose_two_of_faithful_pgroup_action m N conj.range hm_card
      hconj_p conj.range.subtype Subtype.val_injective
  have hcard_G : Nat.card G = Nat.card N * Nat.card conj.range := by
    have hlag := Subgroup.card_mul_index conj.ker
    have heq : conj.ker.index = Nat.card conj.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange conj).toEquiv
    rw [heq, hker] at hlag
    exact hlag.symm
  have hexp_le : m * (m + 1) / 2 ≤ k * (k + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hm_le_k (Nat.add_le_add_right hm_le_k 1))
  calc Nat.card G
      = Nat.card N * Nat.card conj.range := hcard_G
    _ ≤ p ^ m * p ^ (m * (m - 1) / 2) := by rw [hm_card]; exact Nat.mul_le_mul_left _ hrange_le
    _ = p ^ (m + m * (m - 1) / 2) := (pow_add p _ _).symm
    _ = p ^ (m * (m + 1) / 2) := by rw [add_choose_two_eq m]
    _ ≤ p ^ (k * (k + 1) / 2) := Nat.pow_le_pow_right hp.pos hexp_le

/-- **Exact Unconditional Resolution of Kourovka 20.76 (Pyber) for ALL `k ≤ 3`**:
For ANY prime `p`, ANY finite `p`-group `G`, and ANY `k ≤ 3`: if every abelian normal
subgroup of `G` has order `≤ p ^ k`, then EVERY abelian subgroup (indeed every subgroup!)
of `G` has order `≤ p ^ (2 * k)`. -/
theorem kourovka_20_76_of_k_le_three
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] (hG : IsPGroup p G) [Finite G] {k : ℕ} (hk : k ≤ 3)
    (h : ∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k) :
    ∀ A : Subgroup G, IsMulCommutative A → Nat.card A ≤ p ^ (2 * k) := by
  intro A _
  have hG_le := card_pgroup_le_pow_triangular_of_abelian_normal_le hp hG k h
  have hA_le : Nat.card A ≤ Nat.card G :=
    Nat.card_le_card_of_injective (Subtype.val : A → G) Subtype.val_injective
  have hexp : k * (k + 1) / 2 ≤ 2 * k := by
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
  exact hA_le.trans (hG_le.trans (Nat.pow_le_pow_right hp.pos hexp))

/-- **Exact Unconditional Resolution of Kourovka 20.76 (Pyber) for ALL Nilpotency Class `≤ 2` `p`-Groups (ANY `k`)**:
If `[G, G] ≤ Z(G)` (nilpotency class `≤ 2`) and every abelian normal subgroup of `G` has order
`≤ p ^ k`, then EVERY abelian subgroup `A` of `G` satisfies the STRONGER bound
`Nat.card A ≤ p ^ k` (and hence `Nat.card A ≤ p ^ (2 * k)`). -/
theorem kourovka_20_76_of_commutator_le_center
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G] (k : ℕ)
    (hclass2 : commutator G ≤ Subgroup.center G)
    (h : ∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k) :
    ∀ A : Subgroup G, IsMulCommutative A → Nat.card A ≤ p ^ k ∧ Nat.card A ≤ p ^ (2 * k) := by
  intro A hA_ab
  let B : Subgroup G := A ⊔ Subgroup.center G
  have hA_le_B : A ≤ B := le_sup_left
  have hZ_le_B : Subgroup.center G ≤ B := le_sup_right
  have hB_norm : B.Normal := by
    constructor
    intro b hb g
    have hcomm_mem : ⁅g, b⁆ ∈ commutator G :=
      Subgroup.subset_closure ⟨g, Subgroup.mem_top g, b, Subgroup.mem_top b, rfl⟩
    have hcomm_B : g * b * g⁻¹ * b⁻¹ ∈ B := hZ_le_B (hclass2 hcomm_mem)
    have heq : g * b * g⁻¹ = (g * b * g⁻¹ * b⁻¹) * b := by group
    rw [heq]
    exact B.mul_mem hcomm_B hb
  have hB_ab : IsMulCommutative B := by
    have hA_cent : A ≤ Subgroup.centralizer (B : Set G) := by
      intro a ha
      rw [Subgroup.mem_centralizer_iff]
      have hB_cent_a : B ≤ Subgroup.centralizer {a} := by
        refine sup_le ?_ ?_
        · intro a' ha'
          rw [Subgroup.mem_centralizer_iff]
          intro y hy; rw [Set.mem_singleton_iff] at hy; subst y
          exact congrArg Subtype.val (hA_ab.is_comm.comm ⟨a, ha⟩ ⟨a', ha'⟩)
        · intro z hz
          rw [Subgroup.mem_centralizer_iff]
          intro y hy; rw [Set.mem_singleton_iff] at hy; subst y
          exact (Subgroup.mem_center_iff.mp hz) a
      intro b hb
      exact ((Subgroup.mem_centralizer_iff.mp (hB_cent_a hb)) a rfl).symm
    have hZ_cent : Subgroup.center G ≤ Subgroup.centralizer (B : Set G) := by
      intro z hz
      rw [Subgroup.mem_centralizer_iff]
      intro b _
      exact (Subgroup.mem_center_iff.mp hz) b
    have hB_cent : B ≤ Subgroup.centralizer (B : Set G) := sup_le hA_cent hZ_cent
    refine ⟨⟨fun x y => Subtype.ext ?_⟩⟩
    exact (Subgroup.mem_centralizer_iff.mp (hB_cent y.2)) x.1 x.2
  have hA_le_card : Nat.card A ≤ Nat.card B := Subgroup.card_le_of_le hA_le_B
  have hB_le : Nat.card B ≤ p ^ k := h B ⟨hB_norm, hB_ab⟩
  have hk_le : Nat.card A ≤ p ^ k := hA_le_card.trans hB_le
  exact ⟨hk_le, hk_le.trans (Nat.pow_le_pow_right hp.pos (by omega))⟩

#print axioms centralizer_normal_of_normal
#print axioms exists_ne_one_mem_inf_center
#print axioms centralizer_eq_self_of_maximal_abelian_normal
#print axioms card_le_pow_choose_two_of_faithful_pgroup_action
#print axioms card_pgroup_le_pow_triangular_of_abelian_normal_le
#print axioms kourovka_20_76_of_k_le_three
#print axioms kourovka_20_76_of_commutator_le_center

end Wave10.Kourovka20_76PyberPGroups
