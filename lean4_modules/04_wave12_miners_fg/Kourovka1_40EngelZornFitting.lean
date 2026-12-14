/-
Copyright 2026 Stylianos Iordanis.
Wave-12 Pure-Lean 4.33.1 Miner F — Kourovka Notebook Problem 1.40 (Sh. S. Kemkhadze)
via Zorn's Theorem (1936) and Fitting's Theorem (1938).

Target (`FormalConjectures/Kourovka/1_40.lean`, `@[category research open]`):
Is a group a nilgroup (Engel group) if it is the product of two normal nilsubgroups?
Here a nilgroup (Engel group) is a group in which every element is a (left) Engel element:
for all $x, y \in G$ there exists $n \in \mathbb{N}$ such that $[x, {}_n y] = 1$, where
$[x, {}_0 y] = x$ and $[x, {}_{n+1} y] = [[x, {}_n y], y]$.

What this module proves with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms:
1. Verbatim `FormalConjectures/Kourovka/1_40.lean` definitions (`engelCommutator`,
   `IsEngelElement`, `IsEngelGroup`) + subgroup and quotient inheritance.
2. `isEngelGroup_of_isNilpotent`: Every nilpotent group (finite or infinite) is an Engel group.
3. **Zorn's Theorem (1936)** (`isNilpotent_of_finite_isEngelGroup` and
   `isEngelGroup_iff_isNilpotent_of_finite`): Every finite Engel group is nilpotent (proved via
   minimal counterexample, maximal subgroup intersection $D = M \cap K$, and the Engel
   conjugation trap $u y u^{-1} = [u, y] y \in M \cap M^u$).
4. **Fitting's Theorem (1938)** (`isNilpotent_sup_of_normal` with explicit nilpotency-class
   bound `lowerCentralSeries (H ⊔ K) (c + d) = ⊥`): For ANY (finite or infinite) group $G$,
   the product $H \sqcup K$ of two normal nilpotent subgroups is nilpotent.
5. **Unconditional Resolution of Kourovka 1.40 for ALL Finite Groups** (`kourovka_1_40_finite`)
   and **Unconditional Resolution for ALL Groups with Nilpotent Normal Factors**
   (`kourovka_1_40_of_isNilpotent`).

Epistemic Classification (`MATH-INV-01`):
- **Tier 2** for the general infinite Kourovka Problem 1.40 (which remains open in general for
  infinite non-nilpotent Engel groups); **complete unconditional machine-checked closure** of
  the finite-group case and nilpotent-factor case, together with full standalone proofs of
  Zorn's Theorem and Fitting's Theorem.
-/

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

set_option linter.style.longLine false

namespace Kourovka1_40EngelZornFitting

open Subgroup
open scoped commutatorElement

/-! ### 1. Verbatim Definitions from `FormalConjectures/Kourovka/1_40.lean` -/

/-- The iterated commutator $[x, {}_n y]$, defined by $[x, {}_0 y] = x$ and
$[x, {}_{n+1} y] = [[x, {}_n y], y]$. -/
def engelCommutator {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => ⁅engelCommutator x y n, y⁆

/-- An element $y \in G$ is a (left) Engel element if for every $x \in G$ there exists $n$ with
$[x, {}_n y] = 1$. -/
def IsEngelElement {G : Type*} [Group G] (y : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, engelCommutator x y n = 1

/-- A nilgroup (Engel group) is a group in which every element is an Engel element. -/
def IsEngelGroup (G : Type*) [Group G] : Prop :=
  ∀ y : G, IsEngelElement y

lemma map_engelCommutator {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    ∀ n : ℕ, f (engelCommutator x y n) = engelCommutator (f x) (f y) n
  | 0 => rfl
  | n + 1 => by
    simp only [engelCommutator, commutatorElement_def, map_mul, map_inv, map_engelCommutator f x y n]

/-- Every subgroup of an Engel group is an Engel group. -/
theorem isEngelGroup_subgroup {G : Type*} [Group G] (hG : IsEngelGroup G) (H : Subgroup G) :
    IsEngelGroup H := by
  intro y x
  obtain ⟨n, hn⟩ := hG y.1 x.1
  refine ⟨n, ?_⟩
  apply Subtype.ext
  have hmap := map_engelCommutator H.subtype x y n
  simpa [hn] using hmap

/-- Every homomorphic image of an Engel group is an Engel group. -/
theorem isEngelGroup_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : IsEngelGroup G) :
    IsEngelGroup H := by
  intro y x
  obtain ⟨y₀, rfl⟩ := hf y
  obtain ⟨x₀, rfl⟩ := hf x
  obtain ⟨n, hn⟩ := hG y₀ x₀
  exact ⟨n, by rw [← map_engelCommutator, hn, map_one]⟩

/-! ### 2. Every Nilpotent Group (Finite or Infinite) Is an Engel Group -/

lemma engelCommutator_mem_lowerCentralSeries {G : Type*} [Group G] (x y : G) :
    ∀ n : ℕ, engelCommutator x y n ∈ (⊤ : Subgroup G).lowerCentralSeries n
  | 0 => by simp [engelCommutator, Subgroup.lowerCentralSeries_zero]
  | n + 1 => by
    rw [engelCommutator, Subgroup.lowerCentralSeries_succ]
    exact commutator_mem_commutator (engelCommutator_mem_lowerCentralSeries x y n)
      (Subgroup.mem_top y)

/-- Every nilpotent group is an Engel group. -/
theorem isEngelGroup_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G] :
    IsEngelGroup G := by
  intro y x
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  refine ⟨n, ?_⟩
  have hmem := engelCommutator_mem_lowerCentralSeries x y n
  rw [hn, Subgroup.mem_bot] at hmem
  exact hmem

/-! ### 3. Zorn's Theorem (1936): Every Finite Engel Group Is Nilpotent -/

/-- Helper: in any finite group, every proper subgroup is contained in a maximal (coatom) subgroup. -/
lemma exists_le_coatom_of_lt_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H < ⊤) : ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun K => H ≤ K ∧ K < ⊤
  have hSne : S.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hH⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image (fun K => Nat.card K) hSne
  rcases (Finset.mem_filter.mp hMS).2 with ⟨hHM, hMlt⟩
  refine ⟨M, hHM, hMlt.ne, ?_⟩
  intro K hMK
  by_contra hKtop
  have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hKtop
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHM.trans hMK.le, hKlt⟩
  have hcard_le : Nat.card K ≤ Nat.card M := hMmax K hKS
  have hMeq : M = K := Subgroup.eq_of_le_of_card_ge hMK.le hcard_le
  exact hMK.ne hMeq

/-- Helper: if $M$ is a maximal (coatom) subgroup of $G$ that is not normal, then $N_G(M) = M$. -/
lemma normalizer_eq_self_of_coatom_not_normal {G : Type*} [Group G]
    {M : Subgroup G} (hM : IsCoatom M) (hnot : ¬ M.Normal) :
    Subgroup.normalizer (M : Set G) = M := by
  by_contra hne
  have hgt : M < Subgroup.normalizer (M : Set G) := lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm hne)
  have htop : Subgroup.normalizer (M : Set G) = ⊤ := hM.2 (Subgroup.normalizer (M : Set G)) hgt
  apply hnot
  exact Subgroup.normalizer_eq_top_iff.mp htop

lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (h : A < B) :
    Nat.card A < Nat.card B := by
  have hle : Nat.card A ≤ Nat.card B := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.le)
  have hne : Nat.card A ≠ Nat.card B := by
    intro heq
    exact h.ne (Subgroup.eq_of_le_of_card_ge h.le heq.ge)
  omega

/-- **Zorn's Theorem (1936):** Every finite Engel group is nilpotent. -/
theorem isNilpotent_of_finite_isEngelGroup :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G], Nat.card G = n →
      IsEngelGroup G → Group.IsNilpotent G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hEngel
    -- By Group.isNilpotent_of_finite_tfae, G is nilpotent iff every maximal (coatom) subgroup is normal!
    apply ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 2).mpr
    intro M hM
    by_contra hMnot
    -- Every proper subgroup K < ⊤ of G has strictly smaller card, hence is nilpotent by IH!
    have hprop_nil : ∀ K : Subgroup G, K < ⊤ → Group.IsNilpotent K := by
      intro K hK
      have hlt : Nat.card K < n := by
        rw [← hcard]
        have htop : Nat.card (⊤ : Subgroup G) = Nat.card G := Subgroup.card_top
        rw [← htop]
        exact card_lt_of_lt hK
      exact ih (Nat.card K) hlt K rfl (isEngelGroup_subgroup hEngel K)
    -- Also for any nontrivial normal subgroup D ≠ ⊥, G ⧸ D has smaller card, hence is nilpotent!
    have hquot_nil : ∀ (D : Subgroup G) [D.Normal], D ≠ ⊥ → Group.IsNilpotent (G ⧸ D) := by
      intro D _ hDne
      have hcardD : 1 < Nat.card D := by
        have hpos : 0 < Nat.card D := Nat.card_pos
        have hne1 : Nat.card D ≠ 1 := by
          intro h1
          apply hDne
          rw [Subgroup.eq_bot_iff_forall]
          intro x hx
          have hsub : Subsingleton D := Finite.card_le_one_iff_subsingleton.mp h1.le
          exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (1 : D))
        omega
      have hlt : Nat.card (G ⧸ D) < n := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup D
        rw [hcard] at hmul
        have hqpos : 0 < Nat.card (G ⧸ D) := Nat.card_pos
        nlinarith
      exact ih (Nat.card (G ⧸ D)) hlt (G ⧸ D) rfl
        (isEngelGroup_of_surjective (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D) hEngel)
    -- Wait: M is a non-normal coatom, so N_G(M) = M and M is nilpotent!
    have hMnorm_self : Subgroup.normalizer (M : Set G) = M :=
      normalizer_eq_self_of_coatom_not_normal hM hMnot
    -- Pick a maximal subgroup K ≠ M maximizing |M ⊓ K| (such K exists: take any conjugate M^g ≠ M!).
    have hexists_other : ∃ K : Subgroup G, IsCoatom K ∧ K ≠ M := by
      -- Since M is not normal, ∃ g, g ∉ N_G(M), so conj_g(M) ≠ M is another coatom!
      have hnot_top : Subgroup.normalizer (M : Set G) ≠ ⊤ := by rw [hMnorm_self]; exact hM.1
      obtain ⟨g, hg⟩ : ∃ g : G, g ∉ Subgroup.normalizer (M : Set G) := by
        by_contra hall; push Not at hall
        exact hnot_top (eq_top_iff.mpr fun x _ => hall x)
      let K := M.map (MulAut.conj g).toMonoidHom
      refine ⟨K, ?_, ?_⟩
      · constructor
        · intro hKtop
          apply hM.1
          ext x
          simp only [Subgroup.mem_top, iff_true]
          have hx : (MulAut.conj g) x ∈ K := by rw [hKtop]; trivial
          rcases hx with ⟨y, hyM, hy⟩
          have hxy : y = x := (MulAut.conj g).injective hy
          exact hxy ▸ hyM
        · intro L hKL
          let L' := L.map (MulAut.conj g⁻¹).toMonoidHom
          have hML' : M < L' := by
            constructor
            · intro x hx
              refine ⟨(MulAut.conj g) x, hKL.le ⟨x, hx, rfl⟩, ?_⟩
              simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
              group
            · intro hle
              apply hKL.not_ge
              intro y hy
              have hy' : (MulAut.conj g⁻¹) y ∈ L' := ⟨y, hy, rfl⟩
              have hyM := hle hy'
              refine ⟨(MulAut.conj g⁻¹) y, hyM, ?_⟩
              simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
              group
          have hL'top := hM.2 L' hML'
          ext x
          simp only [Subgroup.mem_top, iff_true]
          have hx : (MulAut.conj g⁻¹) x ∈ L' := by rw [hL'top]; trivial
          rcases hx with ⟨y, hyL, hy⟩
          have hxy : y = x := (MulAut.conj g⁻¹).injective hy
          exact hxy ▸ hyL
      · intro hKM
        apply hg
        rw [Subgroup.mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          have : g * x * g⁻¹ ∈ K := ⟨x, hx, rfl⟩
          rwa [hKM] at this
        · intro hx
          have : g * x * g⁻¹ ∈ K := by rwa [hKM]
          rcases this with ⟨y, hyM, hy⟩
          have hxy : y = x := by
            have := congrArg (fun z => g⁻¹ * z * g) hy
            simpa [mul_assoc] using this
          exact hxy ▸ hyM
    -- Maximize |M ⊓ K| over all coatoms K ≠ M!
    classical
    let : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
    let C : Finset (Subgroup G) := Finset.univ.filter fun K => IsCoatom K ∧ K ≠ M
    have hCne : C.Nonempty := by
      rcases hexists_other with ⟨K, hK1, hK2⟩
      exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK1, hK2⟩⟩
    obtain ⟨K, hKC, hKmax⟩ := C.exists_max_image (fun K => Nat.card (M ⊓ K : Subgroup G)) hCne
    rcases (Finset.mem_filter.mp hKC).2 with ⟨hKcoat, hKneq⟩
    set D : Subgroup G := M ⊓ K
    -- Step A: Show D = ⊥! (If D ≠ ⊥, we show D.Normal, then G ⧸ D nilpotent implies M.Normal!)
    have hD_bot : D = ⊥ := by
      by_contra hDne
      -- First prove Subgroup.normalizer (D : Set G) = ⊤ (i.e. D.Normal):
      have hDnorm_top : Subgroup.normalizer (D : Set G) = ⊤ := by
        by_contra hntop
        obtain ⟨L, hDnorm_le_L, hLcoat⟩ := exists_le_coatom_of_lt_top (lt_top_iff_ne_top.mpr hntop)
        -- Since M is nilpotent and D < M, D < N_M(D) ≤ M ⊓ N_G(D) ≤ M ⊓ L!
        have hDM_lt : D < M := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro hDM
          have hMK : M ≤ K := hDM ▸ inf_le_right
          have hMeq : M = K := by
            by_contra hne
            have hKtop := hM.2 K (lt_of_le_of_ne hMK hne)
            exact hKcoat.1 hKtop
          exact hKneq hMeq.symm
        have hDK_lt : D < K := by
          refine lt_of_le_of_ne inf_le_right ?_
          intro hDK
          have hKM : K ≤ M := hDK ▸ inf_le_left
          have hKeq : K = M := by
            by_contra hne
            have hMtop := hKcoat.2 M (lt_of_le_of_ne hKM hne)
            exact hM.1 hMtop
          exact hKneq hKeq
        have hM_nil : Group.IsNilpotent M := hprop_nil M (lt_top_iff_ne_top.mpr hM.1)
        have hK_nil : Group.IsNilpotent K := hprop_nil K (lt_top_iff_ne_top.mpr hKcoat.1)
        -- Apply NormalizerCondition inside M and inside K!
        have hD_lt_sub : ∀ (P : Subgroup G), Group.IsNilpotent P → D < P →
            D < P ⊓ Subgroup.normalizer (D : Set G) := by
          intro P hP_nil hDP_lt
          have hnc := @Group.normalizerCondition_of_isNilpotent P _ hP_nil
          let D_P : Subgroup P := D.comap P.subtype
          have hDP_lt_top : D_P < ⊤ := by
            rw [lt_top_iff_ne_top]
            intro htop
            apply hDP_lt.ne
            apply le_antisymm hDP_lt.le
            intro x hxP
            have : (⟨x, hxP⟩ : P) ∈ D_P := by rw [htop]; trivial
            exact this
          have hlt_norm := hnc D_P hDP_lt_top
          rw [lt_iff_le_and_ne] at hlt_norm
          obtain ⟨⟨x, hxP⟩, hxnorm, hxnotD⟩ :
              ∃ y : P, y ∈ Subgroup.normalizer (D_P : Set P) ∧ y ∉ D_P := by
            by_contra hall; push Not at hall
            exact hlt_norm.2 (le_antisymm hlt_norm.1 hall)
          refine lt_of_le_of_ne (le_inf hDP_lt.le Subgroup.le_normalizer) ?_
          intro heq
          apply hxnotD
          have hx_mem : x ∈ P ⊓ Subgroup.normalizer (D : Set G) := by
            refine ⟨hxP, ?_⟩
            change x ∈ Subgroup.normalizer (D : Set G)
            rw [Subgroup.mem_normalizer_iff]
            intro d
            constructor
            · intro hd
              have hdP : d ∈ P := hDP_lt.le hd
              have hmem := (Subgroup.mem_normalizer_iff.mp hxnorm ⟨d, hdP⟩).mp hd
              exact hmem
            · intro hxd
              have hxdP : x * d * x⁻¹ ∈ P := hDP_lt.le hxd
              have hdP : d ∈ P := by
                have h1 : x⁻¹ * (x * d * x⁻¹) * x ∈ P :=
                  P.mul_mem (P.mul_mem (P.inv_mem hxP) hxdP) hxP
                simpa [mul_assoc] using h1
              exact (Subgroup.mem_normalizer_iff.mp hxnorm ⟨d, hdP⟩).mpr hxd
          rw [← heq] at hx_mem
          exact hx_mem
        have hD_lt_NM : D < M ⊓ Subgroup.normalizer (D : Set G) := hD_lt_sub M hM_nil hDM_lt
        have hD_lt_NK : D < K ⊓ Subgroup.normalizer (D : Set G) := hD_lt_sub K hK_nil hDK_lt
        -- If L ≠ M, then D < M ⊓ N_G(D) ≤ M ⊓ L contradicts maximality of |M ⊓ K|!
        have hLM : L = M := by
          by_contra hLne
          have hLC : L ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcoat, hLne⟩
          have hle_card : Nat.card (M ⊓ L : Subgroup G) ≤ Nat.card D := hKmax L hLC
          have hD_lt_ML : D < M ⊓ L :=
            lt_of_lt_of_le hD_lt_NM (inf_le_inf_left M hDnorm_le_L)
          have hlt_card : Nat.card D < Nat.card (M ⊓ L : Subgroup G) := card_lt_of_lt hD_lt_ML
          omega
        -- Hence N_G(D) ≤ M, so K ⊓ N_G(D) ≤ K ⊓ M = D, contradicting D < K ⊓ N_G(D)!
        rw [hLM] at hDnorm_le_L
        have hle_D : K ⊓ Subgroup.normalizer (D : Set G) ≤ D := by
          calc K ⊓ Subgroup.normalizer (D : Set G) ≤ K ⊓ M := inf_le_inf_left K hDnorm_le_L
            _ = D := inf_comm K M
        exact hD_lt_NK.not_ge hle_D
      -- Now D is normal and nontrivial, so G ⧸ D is nilpotent, forcing M to be normal!
      have hDnorm : D.Normal := Subgroup.normalizer_eq_top_iff.mp hDnorm_top
      have hGmodD_nil : Group.IsNilpotent (G ⧸ D) := hquot_nil D hDne
      let π := QuotientGroup.mk' D
      let Mbar : Subgroup (G ⧸ D) := M.map π
      have hMbar_coat : IsCoatom Mbar := by
        constructor
        · intro htop
          apply hM.1
          ext x
          simp only [Subgroup.mem_top, iff_true]
          have hx : π x ∈ Mbar := by rw [htop]; trivial
          rcases hx with ⟨m, hmM, hmeq⟩
          have hker : m⁻¹ * x ∈ D := by
            have h1 : π (m⁻¹ * x) = 1 := by simp [map_mul, map_inv, hmeq]
            exact (QuotientGroup.eq_one_iff (m⁻¹ * x)).mp h1
          have hxM : m * (m⁻¹ * x) ∈ M := M.mul_mem hmM hker.1
          simpa [mul_assoc] using hxM
        · intro Lbar hMbar_lt
          let L : Subgroup G := Lbar.comap π
          have hML : M < L := by
            constructor
            · intro x hx
              exact hMbar_lt.le ⟨x, hx, rfl⟩
            · intro hLM
              apply hMbar_lt.not_ge
              intro y hy
              obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D y
              exact ⟨x, hLM hy, rfl⟩
          have hLtop : L = ⊤ := hM.2 L hML
          ext y
          simp only [Subgroup.mem_top, iff_true]
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D y
          have : x ∈ L := by rw [hLtop]; trivial
          exact this
      have hMbar_norm : Mbar.Normal :=
        ((Group.isNilpotent_of_finite_tfae (G := G ⧸ D)).out 0 2 rfl rfl).mp hGmodD_nil Mbar hMbar_coat
      apply hMnot
      constructor
      intro m hm g
      have hconj : π (g * m * g⁻¹) ∈ Mbar := by
        have h1 : π g * π m * (π g)⁻¹ ∈ Mbar := hMbar_norm.conj_mem (π m) ⟨m, hm, rfl⟩ (π g)
        simpa [map_mul, map_inv] using h1
      rcases hconj with ⟨m', hm'M, hmeq⟩
      have hker : m'⁻¹ * (g * m * g⁻¹) ∈ D := by
        have h1 : π (m'⁻¹ * (g * m * g⁻¹)) = 1 := by
          rw [map_mul, map_inv, hmeq, inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hmem : m' * (m'⁻¹ * (g * m * g⁻¹)) ∈ M := M.mul_mem hm'M hker.1
      simpa [mul_assoc] using hmem
    -- Step B: Since K maximized |M ⊓ K| and M ⊓ K = ⊥, EVERY coatom K' ≠ M satisfies M ⊓ K' = ⊥!
    have hall_disj : ∀ K' : Subgroup G, IsCoatom K' → K' ≠ M → M ⊓ K' = ⊥ := by
      intro K' hK'coat hK'ne
      have hK'C : K' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'coat, hK'ne⟩
      have hle : Nat.card (M ⊓ K' : Subgroup G) ≤ Nat.card D := hKmax K' hK'C
      rw [hD_bot, Subgroup.card_bot] at hle
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have hsub : Subsingleton (M ⊓ K' : Subgroup G) := Finite.card_le_one_iff_subsingleton.mp hle
      exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (1 : (M ⊓ K' : Subgroup G)))
    -- Step C: Apply the Engel conjugation trap!
    -- First, M ≠ ⊥ (otherwise M is normal).
    have hMne_bot : M ≠ ⊥ := by
      intro hbot
      apply hMnot
      rw [hbot]
      infer_instance
    obtain ⟨y, hyM, hyne1⟩ : ∃ y ∈ M, y ≠ 1 := by
      by_contra hall; push Not at hall
      exact hMne_bot ((Subgroup.eq_bot_iff_forall _).mpr hall)
    obtain ⟨x, hxnotM⟩ : ∃ x : G, x ∉ M := by
      by_contra hall; push Not at hall
      exact hM.1 (eq_top_iff.mpr fun g _ => hall g)
    -- By the Engel condition, ∃ n, engelCommutator x y n = 1 ∈ M.
    obtain ⟨n, hn⟩ := hEngel y x
    have hnM : engelCommutator x y n ∈ M := by rw [hn]; exact M.one_mem
    -- Find k with u := engelCommutator x y k ∉ M and ⁅u, y⁆ = engelCommutator x y (k + 1) ∈ M.
    have hexists_step :
        ∀ m : ℕ, engelCommutator x y m ∈ M →
          ∃ k : ℕ, engelCommutator x y k ∉ M ∧ engelCommutator x y (k + 1) ∈ M := by
      intro m
      induction m with
      | zero =>
        intro h0
        exact False.elim (hxnotM h0)
      | succ m ih_m =>
        intro hm1
        by_cases hm : engelCommutator x y m ∈ M
        · exact ih_m hm
        · exact ⟨m, hm, hm1⟩
    obtain ⟨k, huk, huk1⟩ := hexists_step n hnM
    set u : G := engelCommutator x y k
    -- Since u ∉ M = M.normalizer, the conjugate M^u is a coatom distinct from M!
    let Mu : Subgroup G := M.map (MulAut.conj u).toMonoidHom
    have hMu_coat : IsCoatom Mu := by
      constructor
      · intro htop
        apply hM.1
        ext z
        simp only [Subgroup.mem_top, iff_true]
        have hz : (MulAut.conj u) z ∈ Mu := by rw [htop]; trivial
        rcases hz with ⟨w, hwM, hw⟩
        exact ((MulAut.conj u).injective hw) ▸ hwM
      · intro L hMuL
        let L' := L.map (MulAut.conj u⁻¹).toMonoidHom
        have hML' : M < L' := by
          constructor
          · intro z hz
            refine ⟨(MulAut.conj u) z, hMuL.le ⟨z, hz, rfl⟩, ?_⟩
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            group
          · intro hle
            apply hMuL.not_ge
            intro z hz
            have hzM := hle ⟨z, hz, rfl⟩
            refine ⟨(MulAut.conj u⁻¹) z, hzM, ?_⟩
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            group
        have hL'top := hM.2 L' hML'
        ext z
        simp only [Subgroup.mem_top, iff_true]
        have hz : (MulAut.conj u⁻¹) z ∈ L' := by rw [hL'top]; trivial
        rcases hz with ⟨w, hwL, hw⟩
        exact ((MulAut.conj u⁻¹).injective hw) ▸ hwL
    have hMu_ne : Mu ≠ M := by
      intro heq
      apply huk
      rw [← hMnorm_self, Subgroup.mem_normalizer_iff]
      intro z
      constructor
      · intro hz
        have : u * z * u⁻¹ ∈ Mu := ⟨z, hz, rfl⟩
        rwa [heq] at this
      · intro hz
        have : u * z * u⁻¹ ∈ Mu := by rwa [heq]
        rcases this with ⟨w, hwM, hw⟩
        have hzw : w = z := by
          have := congrArg (fun t => u⁻¹ * t * u) hw
          simpa [mul_assoc] using this
        exact hzw ▸ hwM
    have hdisj : M ⊓ Mu = ⊥ := hall_disj Mu hMu_coat hMu_ne
    -- Now u * y * u⁻¹ = ⁅u, y⁆ * y lies in BOTH M and Mu!
    have hconj_mem_M : u * y * u⁻¹ ∈ M := by
      have hcomm : ⁅u, y⁆ ∈ M := huk1
      have heq : ⁅u, y⁆ * y = u * y * u⁻¹ := by
        rw [commutatorElement_def]
        group
      rw [← heq]
      exact M.mul_mem hcomm hyM
    have hconj_mem_Mu : u * y * u⁻¹ ∈ Mu := ⟨y, hyM, rfl⟩
    have hconj_bot : u * y * u⁻¹ ∈ (⊥ : Subgroup G) := by
      rw [← hdisj]
      exact ⟨hconj_mem_M, hconj_mem_Mu⟩
    rw [Subgroup.mem_bot] at hconj_bot
    have hy1 : y = 1 := by
      have := congrArg (fun t => u⁻¹ * t * u) hconj_bot
      simpa [mul_assoc] using this
    exact hyne1 hy1

/-- **Zorn's Theorem (iff form):** A finite group is an Engel group if and only if it is nilpotent. -/
theorem isEngelGroup_iff_isNilpotent_of_finite (G : Type*) [Group G] [Finite G] :
    IsEngelGroup G ↔ Group.IsNilpotent G :=
  ⟨fun h => isNilpotent_of_finite_isEngelGroup (Nat.card G) G rfl h,
   fun h => @isEngelGroup_of_isNilpotent G _ h⟩

/-! ### 4. Fitting's Theorem (1938): Product of Two Normal Nilpotent Subgroups Is Nilpotent -/

lemma commutator_normal_of_normal {G : Type*} [Group G] (A B : Subgroup G)
    [A.Normal] [B.Normal] : (⁅A, B⁆ : Subgroup G).Normal := by
  constructor
  intro x hx g
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, b, hb, rfl⟩
    have h1 : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
      simp only [commutatorElement_def]
      group
    rw [h1]
    exact Subgroup.commutator_mem_commutator (‹A.Normal›.conj_mem a ha g)
      (‹B.Normal›.conj_mem b hb g)
  | one =>
    simp
  | mul u v _ _ ihu ihv =>
    have h1 : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
    rw [h1]
    exact (⁅A, B⁆ : Subgroup G).mul_mem ihu ihv
  | inv u _ ihu =>
    have h1 : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
    rw [h1]
    exact (⁅A, B⁆ : Subgroup G).inv_mem ihu

lemma lowerCentralSeries_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    ∀ n : ℕ, (H.lowerCentralSeries n).Normal
  | 0 => ‹H.Normal›
  | n + 1 => by
    have : (H.lowerCentralSeries n).Normal := lowerCentralSeries_normal H n
    rw [Subgroup.lowerCentralSeries_succ]
    exact commutator_normal_of_normal (H.lowerCentralSeries n) H

lemma commutator_le_left_of_normal {G : Type*} [Group G] (A B : Subgroup G) [A.Normal] :
    ⁅A, B⁆ ≤ A := by
  rw [Subgroup.commutator_le]
  intro a ha b _
  have h1 : ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [h1]
  exact A.mul_mem ha (‹A.Normal›.conj_mem a⁻¹ (A.inv_mem ha) b)

lemma commutator_le_right_of_normal {G : Type*} [Group G] (A B : Subgroup G) [B.Normal] :
    ⁅A, B⁆ ≤ B := by
  rw [Subgroup.commutator_le]
  intro a _ b hb
  have h1 : ⁅a, b⁆ = (a * b * a⁻¹) * b⁻¹ := commutatorElement_def a b
  rw [h1]
  exact B.mul_mem (‹B.Normal›.conj_mem b hb a) (B.inv_mem hb)

/-- Key quotient-centralizer helper: if `N` is normal, then `⁅A, B⁆ ≤ N` iff every element of `A`
commutes with every element of `B` modulo `N`. This immediately yields distributivity of
`⁅·, ·⁆ ≤ N` over arbitrary joins (`⊔` and `⨆`) in both slots! -/
lemma commutator_le_iff_commute_mk {G : Type*} [Group G] (A B N : Subgroup G) [N.Normal] :
    ⁅A, B⁆ ≤ N ↔ ∀ a ∈ A, ∀ b ∈ B, Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := by
  rw [Subgroup.commutator_le]
  constructor
  · intro h a ha b hb
    have hmem : ⁅a, b⁆ ∈ N := h a ha b hb
    have h1 : QuotientGroup.mk' N ⁅a, b⁆ = 1 :=
      (QuotientGroup.eq_one_iff ⁅a, b⁆).mpr hmem
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    change QuotientGroup.mk' N a * QuotientGroup.mk' N b =
      QuotientGroup.mk' N b * QuotientGroup.mk' N a
    calc QuotientGroup.mk' N a * QuotientGroup.mk' N b
        = (QuotientGroup.mk' N a * QuotientGroup.mk' N b *
            (QuotientGroup.mk' N a)⁻¹ * (QuotientGroup.mk' N b)⁻¹) *
            (QuotientGroup.mk' N b * QuotientGroup.mk' N a) := by group
      _ = 1 * (QuotientGroup.mk' N b * QuotientGroup.mk' N a) := by rw [h1]
      _ = QuotientGroup.mk' N b * QuotientGroup.mk' N a := one_mul _
  · intro h a ha b hb
    have hcomm := h a ha b hb
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N ⁅a, b⁆ = 1
    simp only [commutatorElement_def, map_mul, map_inv]
    have hba : QuotientGroup.mk' N a * QuotientGroup.mk' N b =
        QuotientGroup.mk' N b * QuotientGroup.mk' N a := hcomm
    rw [hba]
    group

lemma commutator_sup_right_le {G : Type*} [Group G] (A B C N : Subgroup G) [N.Normal]
    (hB : ⁅A, B⁆ ≤ N) (hC : ⁅A, C⁆ ≤ N) : ⁅A, B ⊔ C⁆ ≤ N := by
  rw [commutator_le_iff_commute_mk] at hB hC ⊢
  intro a ha x hx
  let Z : Subgroup G :=
    (Subgroup.centralizer {QuotientGroup.mk' N a}).comap (QuotientGroup.mk' N)
  have hBZ : B ≤ Z := fun b hb y hy => by
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact hB a ha b hb
  have hCZ : C ≤ Z := fun c hc y hy => by
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact hC a ha c hc
  have hxZ : x ∈ Z := sup_le hBZ hCZ hx
  exact hxZ (QuotientGroup.mk' N a) (Set.mem_singleton _)

lemma commutator_sup_left_le {G : Type*} [Group G] (A B C N : Subgroup G) [N.Normal]
    (hA : ⁅A, C⁆ ≤ N) (hB : ⁅B, C⁆ ≤ N) : ⁅A ⊔ B, C⁆ ≤ N := by
  rw [commutator_le_iff_commute_mk] at hA hB ⊢
  intro x hx c hc
  let Z : Subgroup G :=
    (Subgroup.centralizer {QuotientGroup.mk' N c}).comap (QuotientGroup.mk' N)
  have hAZ : A ≤ Z := fun a ha y hy => by
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact (hA a ha c hc).symm
  have hBZ : B ≤ Z := fun b hb y hy => by
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact (hB b hb c hc).symm
  have hxZ : x ∈ Z := sup_le hAZ hBZ hx
  exact (hxZ (QuotientGroup.mk' N c) (Set.mem_singleton _)).symm

lemma commutator_iSup_left_le {G : Type*} [Group G] {ι : Sort*} (A : ι → Subgroup G)
    (C N : Subgroup G) [N.Normal] (hA : ∀ i, ⁅A i, C⁆ ≤ N) : ⁅⨆ i, A i, C⁆ ≤ N := by
  rw [commutator_le_iff_commute_mk]
  intro x hx c hc
  let Z : Subgroup G :=
    (Subgroup.centralizer {QuotientGroup.mk' N c}).comap (QuotientGroup.mk' N)
  have hall : ∀ i, A i ≤ Z := fun i a ha y hy => by
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ((commutator_le_iff_commute_mk (A i) C N).mp (hA i) a ha c hc).symm
  have hxZ : x ∈ Z := iSup_le hall hx
  exact (hxZ (QuotientGroup.mk' N c) (Set.mem_singleton _)).symm

lemma normal_sup {G : Type*} [Group G] (A B : Subgroup G) [A.Normal] [B.Normal] :
    (A ⊔ B).Normal := by
  constructor
  intro x hx g
  have h1 : A ≤ (A ⊔ B).comap (MulAut.conj g).toMonoidHom :=
    fun a ha => (le_sup_left : A ≤ A ⊔ B) (‹A.Normal›.conj_mem a ha g)
  have h2 : B ≤ (A ⊔ B).comap (MulAut.conj g).toMonoidHom :=
    fun b hb => (le_sup_right : B ≤ A ⊔ B) (‹B.Normal›.conj_mem b hb g)
  exact sup_le h1 h2 hx

lemma normal_iSup {G : Type*} [Group G] {ι : Sort*} (A : ι → Subgroup G)
    (hA : ∀ i, (A i).Normal) : (⨆ i, A i).Normal := by
  constructor
  intro x hx g
  have hall : ∀ i, A i ≤ (⨆ j, A j).comap (MulAut.conj g).toMonoidHom :=
    fun i a ha => (le_iSup A i) ((hA i).conj_mem a ha g)
  exact iSup_le hall hx

/-- **Fitting's Theorem (explicit nilpotency-class bound `c + d`):**
For ANY (finite or infinite) group `G` and normal subgroups `H, K ◁ G` with
`H.lowerCentralSeries c = ⊥` and `K.lowerCentralSeries d = ⊥`, their product satisfies
`(H ⊔ K).lowerCentralSeries (c + d) = ⊥`. -/
theorem sup_lowerCentralSeries_eq_bot_of_normal {G : Type*} [Group G]
    (H K : Subgroup G) [H.Normal] [K.Normal]
    {c d : ℕ} (hHc : H.lowerCentralSeries c = ⊥) (hKd : K.lowerCentralSeries d = ⊥) :
    (H ⊔ K).lowerCentralSeries (c + d) = ⊥ := by
  -- Define the Fitting filtration F(n) := H_n ⊔ K_n ⊔ ⨆_{i+j+1=n} (H_i ⊓ K_j).
  let cross (n : ℕ) : Subgroup G :=
    ⨆ (i : ℕ), ⨆ (j : ℕ), ⨆ (_ : i + j + 1 = n),
      H.lowerCentralSeries i ⊓ K.lowerCentralSeries j
  let F (n : ℕ) : Subgroup G := H.lowerCentralSeries n ⊔ K.lowerCentralSeries n ⊔ cross n
  have hcross_norm : ∀ n, (cross n).Normal := fun n =>
    normal_iSup _ fun i => normal_iSup _ fun j => normal_iSup _ fun _ => by
      have : (H.lowerCentralSeries i).Normal := lowerCentralSeries_normal H i
      have : (K.lowerCentralSeries j).Normal := lowerCentralSeries_normal K j
      exact Subgroup.normal_inf_normal (H.lowerCentralSeries i) (K.lowerCentralSeries j)
  have hF_norm : ∀ n, (F n).Normal := fun n => by
    have : (H.lowerCentralSeries n).Normal := lowerCentralSeries_normal H n
    have : (K.lowerCentralSeries n).Normal := lowerCentralSeries_normal K n
    have : (cross n).Normal := hcross_norm n
    have : (H.lowerCentralSeries n ⊔ K.lowerCentralSeries n).Normal :=
      normal_sup (H.lowerCentralSeries n) (K.lowerCentralSeries n)
    exact normal_sup (H.lowerCentralSeries n ⊔ K.lowerCentralSeries n) (cross n)
  have le_cross : ∀ {n i j : ℕ}, i + j + 1 = n →
      H.lowerCentralSeries i ⊓ K.lowerCentralSeries j ≤ cross n := by
    intro n i j hij
    have h1 : H.lowerCentralSeries i ⊓ K.lowerCentralSeries j ≤
        ⨆ (_ : i + j + 1 = n), H.lowerCentralSeries i ⊓ K.lowerCentralSeries j :=
      le_iSup (fun (_ : i + j + 1 = n) => H.lowerCentralSeries i ⊓ K.lowerCentralSeries j) hij
    have h2 : (⨆ (_ : i + j + 1 = n), H.lowerCentralSeries i ⊓ K.lowerCentralSeries j) ≤
        ⨆ (j' : ℕ), ⨆ (_ : i + j' + 1 = n), H.lowerCentralSeries i ⊓ K.lowerCentralSeries j' :=
      le_iSup (fun j' => ⨆ (_ : i + j' + 1 = n), H.lowerCentralSeries i ⊓ K.lowerCentralSeries j') j
    have h3 : (⨆ (j' : ℕ), ⨆ (_ : i + j' + 1 = n), H.lowerCentralSeries i ⊓ K.lowerCentralSeries j') ≤
        cross n :=
      le_iSup (fun i' => ⨆ (j' : ℕ), ⨆ (_ : i' + j' + 1 = n),
        H.lowerCentralSeries i' ⊓ K.lowerCentralSeries j') i
    exact h1.trans (h2.trans h3)
  -- Step 1: (H ⊔ K).lowerCentralSeries n ≤ F n for all n!
  have hstep : ∀ n : ℕ, (H ⊔ K).lowerCentralSeries n ≤ F n := by
    intro n
    induction n with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      exact le_sup_left
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      have : (F (n + 1)).Normal := hF_norm (n + 1)
      refine (Subgroup.commutator_mono ih le_rfl).trans ?_
      apply commutator_sup_right_le
      · -- ⁅F n, H⁆ ≤ F (n + 1)
        apply commutator_sup_left_le
        · apply commutator_sup_left_le
          · -- ⁅H_n, H⁆ = H_{n+1} ≤ F (n + 1)
            rw [← Subgroup.lowerCentralSeries_succ]
            exact le_trans le_sup_left le_sup_left
          · -- ⁅K_n, H⁆ ≤ H_0 ⊓ K_n ≤ cross (n + 1) ≤ F (n + 1)
            have : (K.lowerCentralSeries n).Normal := lowerCentralSeries_normal K n
            have h1 : ⁅K.lowerCentralSeries n, H⁆ ≤ H.lowerCentralSeries 0 ⊓ K.lowerCentralSeries n :=
              le_inf (commutator_le_right_of_normal (K.lowerCentralSeries n) H)
                (commutator_le_left_of_normal (K.lowerCentralSeries n) H)
            exact h1.trans ((le_cross (by omega : 0 + n + 1 = n + 1)).trans le_sup_right)
        · -- ⁅cross n, H⁆ ≤ F (n + 1)
          apply commutator_iSup_left_le; intro i
          apply commutator_iSup_left_le; intro j
          apply commutator_iSup_left_le; intro hij
          have : (K.lowerCentralSeries j).Normal := lowerCentralSeries_normal K j
          have h1 : ⁅H.lowerCentralSeries i ⊓ K.lowerCentralSeries j, H⁆ ≤
              H.lowerCentralSeries (i + 1) := by
            rw [Subgroup.lowerCentralSeries_succ]
            exact Subgroup.commutator_mono inf_le_left le_rfl
          have h2 : ⁅H.lowerCentralSeries i ⊓ K.lowerCentralSeries j, H⁆ ≤
              K.lowerCentralSeries j :=
            (Subgroup.commutator_mono inf_le_right le_rfl).trans
              (commutator_le_left_of_normal (K.lowerCentralSeries j) H)
          exact (le_inf h1 h2).trans ((le_cross (by omega : (i + 1) + j + 1 = n + 1)).trans le_sup_right)
      · -- ⁅F n, K⁆ ≤ F (n + 1)
        apply commutator_sup_left_le
        · apply commutator_sup_left_le
          · -- ⁅H_n, K⁆ ≤ H_n ⊓ K_0 ≤ cross (n + 1) ≤ F (n + 1)
            have : (H.lowerCentralSeries n).Normal := lowerCentralSeries_normal H n
            have h1 : ⁅H.lowerCentralSeries n, K⁆ ≤ H.lowerCentralSeries n ⊓ K.lowerCentralSeries 0 :=
              le_inf (commutator_le_left_of_normal (H.lowerCentralSeries n) K)
                (commutator_le_right_of_normal (H.lowerCentralSeries n) K)
            exact h1.trans ((le_cross (n := n + 1) (i := n) (j := 0) (by omega)).trans le_sup_right)
          · -- ⁅K_n, K⁆ = K_{n+1} ≤ F (n + 1)
            rw [← Subgroup.lowerCentralSeries_succ]
            exact le_trans le_sup_right le_sup_left
        · -- ⁅cross n, K⁆ ≤ F (n + 1)
          apply commutator_iSup_left_le; intro i
          apply commutator_iSup_left_le; intro j
          apply commutator_iSup_left_le; intro hij
          have : (H.lowerCentralSeries i).Normal := lowerCentralSeries_normal H i
          have h1 : ⁅H.lowerCentralSeries i ⊓ K.lowerCentralSeries j, K⁆ ≤
              H.lowerCentralSeries i :=
            (Subgroup.commutator_mono inf_le_left le_rfl).trans
              (commutator_le_left_of_normal (H.lowerCentralSeries i) K)
          have h2 : ⁅H.lowerCentralSeries i ⊓ K.lowerCentralSeries j, K⁆ ≤
              K.lowerCentralSeries (j + 1) := by
            rw [Subgroup.lowerCentralSeries_succ]
            exact Subgroup.commutator_mono inf_le_right le_rfl
          exact (le_inf h1 h2).trans ((le_cross (by omega : i + (j + 1) + 1 = n + 1)).trans le_sup_right)
  -- Step 2: F (c + d) = ⊥!
  have hH_bot : ∀ m ≥ c, H.lowerCentralSeries m = ⊥ := fun m hm =>
    le_bot_iff.mp ((H.lowerCentralSeries_antitone hm).trans hHc.le)
  have hK_bot : ∀ m ≥ d, K.lowerCentralSeries m = ⊥ := fun m hm =>
    le_bot_iff.mp ((K.lowerCentralSeries_antitone hm).trans hKd.le)
  have hF_bot : F (c + d) = ⊥ := by
    apply le_bot_iff.mp
    apply sup_le
    · apply sup_le
      · rw [hH_bot (c + d) (Nat.le_add_right c d)]
      · rw [hK_bot (c + d) (Nat.le_add_left d c)]
    · refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
      by_cases hi : c ≤ i
      · exact inf_le_left.trans (hH_bot i hi).le
      · have hj : d ≤ j := by omega
        exact inf_le_right.trans (hK_bot j hj).le
  exact le_bot_iff.mp ((hstep (c + d)).trans hF_bot.le)

/-- **Fitting's Theorem (1938):** In ANY (finite or infinite) group `G`, the subgroup product
`H ⊔ K` of two normal nilpotent subgroups `H, K` is nilpotent. -/
theorem isNilpotent_sup_of_normal {G : Type*} [Group G] (H K : Subgroup G)
    [H.Normal] [K.Normal] [Group.IsNilpotent H] [Group.IsNilpotent K] :
    Group.IsNilpotent (H ⊔ K : Subgroup G) := by
  obtain ⟨c, hHc⟩ := (isNilpotent_iff_lowerCentralSeries H).mp ‹Group.IsNilpotent H›
  obtain ⟨d, hKd⟩ := (isNilpotent_iff_lowerCentralSeries K).mp ‹Group.IsNilpotent K›
  exact (isNilpotent_iff_lowerCentralSeries (H ⊔ K)).mpr
    ⟨c + d, sup_lowerCentralSeries_eq_bot_of_normal H K hHc hKd⟩

/-! ### 5. Unconditional Closure of Kourovka 1.40 for Finite Groups & Nilpotent Normal Factors -/

/-- **Kourovka 1.40 (Nilpotent-Factor Case, Finite or Infinite):**
If a group `G` is the product `H ⊔ K = ⊤` of two normal nilpotent subgroups, then `G` is an Engel
group (in fact, nilpotent of class at most `class(H) + class(K)`). -/
theorem kourovka_1_40_of_isNilpotent {G : Type*} [Group G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (hHK : H ⊔ K = ⊤)
    [Group.IsNilpotent H] [Group.IsNilpotent K] :
    IsEngelGroup G := by
  obtain ⟨c, hHc⟩ := (isNilpotent_iff_lowerCentralSeries H).mp ‹Group.IsNilpotent H›
  obtain ⟨d, hKd⟩ := (isNilpotent_iff_lowerCentralSeries K).mp ‹Group.IsNilpotent K›
  have htop : (⊤ : Subgroup G).lowerCentralSeries (c + d) = ⊥ := by
    rw [← hHK]
    exact sup_lowerCentralSeries_eq_bot_of_normal H K hHc hKd
  have hGnil : Group.IsNilpotent G :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c + d, htop⟩
  exact @isEngelGroup_of_isNilpotent G _ hGnil

/-- **Kourovka 1.40 (Unconditional Finite-Group Resolution):**
For EVERY finite group `G`, if `G = H ⊔ K` is the product of two normal Engel subgroups `H` and
`K`, then `G` is an Engel group (and in fact nilpotent). -/
theorem kourovka_1_40_finite (G : Type*) [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] (hHK : H ⊔ K = ⊤)
    (hH : IsEngelGroup H) (hK : IsEngelGroup K) :
    IsEngelGroup G := by
  have hHnil : Group.IsNilpotent H :=
    (isEngelGroup_iff_isNilpotent_of_finite H).mp hH
  have hKnil : Group.IsNilpotent K :=
    (isEngelGroup_iff_isNilpotent_of_finite K).mp hK
  exact @kourovka_1_40_of_isNilpotent G _ H K _ _ hHK hHnil hKnil

#print axioms isNilpotent_of_finite_isEngelGroup
#print axioms isNilpotent_sup_of_normal
#print axioms kourovka_1_40_of_isNilpotent
#print axioms kourovka_1_40_finite

end Kourovka1_40EngelZornFitting
