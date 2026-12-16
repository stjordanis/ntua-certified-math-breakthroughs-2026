/-
Wave-18F OpenCode Pure-Math Discovery — Module #139
Conjecture: Frankl's Union-Closed Sets Conjecture (1979; open in general).
Epistemic Tier: Tier 2 (Certified Structural Lemmas, Duality, Product Closure & Sharpness).
Drafted with OpenCode Go (`opencode-go/gpt-6-luna`) and verified by Lean 4.33.1.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Wave18OpenCode.FranklUnionClosedStructuralBounds

variable {α : Type*} [DecidableEq α]

/-- A finite family of finite sets is union-closed if `A, B ∈ F → A ∪ B ∈ F`. -/
def IsUnionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- A finite family of finite sets is intersection-closed if `A, B ∈ F → A ∩ B ∈ F`. -/
def IsIntersectionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F

/-- Frequency of an element `x` in `F`: number of sets `A ∈ F` containing `x`. -/
def elemFreq (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (fun A => x ∈ A)).card

/-- `F` satisfies Frankl's `1 / 2` abundant-element bound. -/
def SatisfiesFrankl (F : Finset (Finset α)) : Prop :=
  ∃ x : α, F.card ≤ 2 * elemFreq F x

/-- Exact partition of `F.card` into sets containing `x` and sets missing `x`. -/
theorem card_eq_freq_add_notMem (F : Finset (Finset α)) (x : α) :
    F.card = elemFreq F x + (F.filter (fun A => x ∉ A)).card := by
  unfold elemFreq
  have hdisj : Disjoint (F.filter (fun A => x ∈ A)) (F.filter (fun A => x ∉ A)) := by
    rw [Finset.disjoint_filter]
    intro A _ h1 h2
    exact h2 h1
  have hunion : F = F.filter (fun A => x ∈ A) ∪ F.filter (fun A => x ∉ A) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

/-- Singleton theorem: if `F` is union-closed and `{x} ∈ F`, then `F.card ≤ 2 * elemFreq F x`. -/
theorem frankl_of_singleton {F : Finset (Finset α)} (huc : IsUnionClosed F) {x : α}
    (hx : ({x} : Finset α) ∈ F) : F.card ≤ 2 * elemFreq F x := by
  let F0 := F.filter (fun A => x ∉ A)
  let F1 := F.filter (fun A => x ∈ A)
  have hmap : F0.image (fun A => A ∪ {x}) ⊆ F1 := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨A, hA, rfl⟩
    have hAF := (Finset.mem_filter.1 hA).1
    rw [Finset.mem_filter]
    exact ⟨huc A hAF {x} hx, Finset.mem_union_right A (Finset.mem_singleton_self x)⟩
  have hinj : Set.InjOn (fun A => A ∪ {x}) (F0 : Set (Finset α)) := by
    intro A hA B hB heq
    dsimp only at heq
    have hxA : x ∉ A := (Finset.mem_filter.1 hA).2
    have hxB : x ∉ B := (Finset.mem_filter.1 hB).2
    ext y
    by_cases hyx : y = x
    · subst hyx
      simp [hxA, hxB]
    · have hmem : y ∈ A ∪ {x} ↔ y ∈ B ∪ {x} := by rw [heq]
      simpa [Finset.mem_union, Finset.mem_singleton, hyx] using hmem
  have hle : F0.card ≤ F1.card := by
    calc F0.card = (F0.image (fun A => A ∪ {x})).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ F1.card := Finset.card_le_card hmap
  have hsum := card_eq_freq_add_notMem F x
  have hF0 : F0.card = (F.filter (fun A => x ∉ A)).card := rfl
  have hF1 : F1.card = elemFreq F x := rfl
  omega

/-- Sarvate–Renaud / Poonen 2-element theorem: if `F` is union-closed and `{x, y} ∈ F`
with `x ≠ y`, then `F.card ≤ elemFreq F x + elemFreq F y`, hence `SatisfiesFrankl F`. -/
theorem frankl_of_pair_sum {F : Finset (Finset α)} (huc : IsUnionClosed F) {x y : α}
    (hxy : x ≠ y) (hpair : ({x, y} : Finset α) ∈ F) :
    F.card ≤ elemFreq F x + elemFreq F y ∧ SatisfiesFrankl F := by
  let F00 := F.filter (fun A => x ∉ A ∧ y ∉ A)
  let F11 := F.filter (fun A => x ∈ A ∧ y ∈ A)
  let F10 := F.filter (fun A => x ∈ A ∧ y ∉ A)
  let F01 := F.filter (fun A => x ∉ A ∧ y ∈ A)
  have hmap : F00.image (fun A => A ∪ {x, y}) ⊆ F11 := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨A, hA, rfl⟩
    have hAF := (Finset.mem_filter.1 hA).1
    rw [Finset.mem_filter]
    refine ⟨huc A hAF {x, y} hpair, ?_, ?_⟩
    · exact Finset.mem_union_right A (by simp)
    · exact Finset.mem_union_right A (by simp)
  have hinj : Set.InjOn (fun A => A ∪ {x, y}) (F00 : Set (Finset α)) := by
    intro A hA B hB heq
    dsimp only at heq
    have hxA : x ∉ A := (Finset.mem_filter.1 hA).2.1
    have hyA : y ∉ A := (Finset.mem_filter.1 hA).2.2
    have hxB : x ∉ B := (Finset.mem_filter.1 hB).2.1
    have hyB : y ∉ B := (Finset.mem_filter.1 hB).2.2
    ext z
    by_cases hzx : z = x
    · subst hzx; simp [hxA, hxB]
    · by_cases hzy : z = y
      · subst hzy; simp [hyA, hyB]
      · have hmem : z ∈ A ∪ {x, y} ↔ z ∈ B ∪ {x, y} := by rw [heq]
        simpa [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hzx, hzy] using hmem
  have h00_le_11 : F00.card ≤ F11.card := by
    calc F00.card = (F00.image (fun A => A ∪ {x, y})).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ F11.card := Finset.card_le_card hmap
  have hFx : elemFreq F x = F11.card + F10.card := by
    unfold elemFreq
    have hdisj : Disjoint F11 F10 := by
      rw [Finset.disjoint_filter]
      intro A _ h1 h2
      exact h2.2 h1.2
    have hunion : F.filter (fun A => x ∈ A) = F11 ∪ F10 := by
      ext A
      simp only [F11, F10, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hFy : elemFreq F y = F11.card + F01.card := by
    unfold elemFreq
    have hdisj : Disjoint F11 F01 := by
      rw [Finset.disjoint_filter]
      intro A _ h1 h2
      exact h2.1 h1.1
    have hunion : F.filter (fun A => y ∈ A) = F11 ∪ F01 := by
      ext A
      simp only [F11, F01, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hFnotx : (F.filter (fun A => x ∉ A)).card = F01.card + F00.card := by
    have hdisj : Disjoint F01 F00 := by
      rw [Finset.disjoint_filter]
      intro A _ h1 h2
      exact h2.2 h1.2
    have hunion : F.filter (fun A => x ∉ A) = F01 ∪ F00 := by
      ext A
      simp only [F01, F00, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard : F.card = F11.card + F10.card + F01.card + F00.card := by
    have h := card_eq_freq_add_notMem F x
    omega
  have hsum : F.card ≤ elemFreq F x + elemFreq F y := by omega
  refine ⟨hsum, ?_⟩
  by_cases hle : elemFreq F x ≤ elemFreq F y
  · exact ⟨y, by omega⟩
  · exact ⟨x, by omega⟩

/-- Exact small-family theorem: any union-closed family of cardinality at most `4`
containing at least one nonempty set satisfies Frankl's conjecture. -/
theorem frankl_of_card_le_four {F : Finset (Finset α)} (huc : IsUnionClosed F)
    (hne : ∃ S ∈ F, S.Nonempty) (hcard : F.card ≤ 4) : SatisfiesFrankl F := by
  -- Pick a minimal nonempty set `M ∈ F`
  let Fne := F.filter (fun A => A.Nonempty)
  have hFne : Fne.Nonempty := by
    rcases hne with ⟨S, hSF, hSne⟩
    exact ⟨S, Finset.mem_filter.2 ⟨hSF, hSne⟩⟩
  obtain ⟨M, hMFne, hMmin⟩ := Finset.exists_min_image Fne Finset.card hFne
  have hMF : M ∈ F := (Finset.mem_filter.1 hMFne).1
  have hMne : M.Nonempty := (Finset.mem_filter.1 hMFne).2
  obtain ⟨x, hxM⟩ := hMne
  -- Note: the top element `U = F.biUnion id` is in `F` (by induction, or simply take `M`:
  -- Wait: EVERY set in `F` is either empty, equals `M`, or has card ≥ 1; wait —
  -- even cleaner! Look at the maximum element `U := ⋃_{A ∈ F} A` which lies in `F`!)
  have hU_mem : F.biUnion id ∈ F := by
    have hgen : ∀ G : Finset (Finset α), G.Nonempty → G ⊆ F → G.biUnion id ∈ F := by
      intro G hGne hGsub
      induction G using Finset.induction_on with
      | empty => exact absurd hGne (by simp)
      | @insert A G' hAG' ih =>
        by_cases hG' : G'.Nonempty
        · have h1 : A ∈ F := hGsub (Finset.mem_insert_self A G')
          have h2 : G'.biUnion id ∈ F :=
            ih hG' (fun B hB => hGsub (Finset.mem_insert_of_mem hB))
          simpa [Finset.biUnion_insert] using huc A h1 (G'.biUnion id) h2
        · rw [Finset.not_nonempty_iff_eq_empty] at hG'
          subst hG'
          simpa using hGsub (Finset.mem_insert_self A ∅)
    exact hgen F ⟨M, hMF⟩ Finset.Subset.rfl
  set U := F.biUnion id
  have hxU : x ∈ U := Finset.mem_biUnion.2 ⟨M, hMF, hxM⟩
  -- Case 1: F.card ≤ 2 => U contains x, so elemFreq F x ≥ 1 and 2*1 ≥ F.card!
  by_cases hc2 : F.card ≤ 2
  · refine ⟨x, ?_⟩
    have h1 : 1 ≤ elemFreq F x := by
      unfold elemFreq
      exact Finset.card_pos.2 ⟨U, Finset.mem_filter.2 ⟨hU_mem, hxU⟩⟩
    omega
  -- Now F.card ∈ {3, 4}, so we just need `∃ y, 2 ≤ elemFreq F y`!
  -- If `M ≠ U`, then BOTH `M` and `U` lie in `F` and contain `x`, giving `elemFreq F x ≥ 2`!
  by_cases hMU : M = U
  · -- Then every nonempty `A ∈ F` satisfies `A ⊆ U = M` AND `M.card ≤ A.card`, so `A = M`!
    -- Hence `F ⊆ {∅, M}`, contradicting `F.card ≥ 3`!
    exfalso
    have hsub : F ⊆ {∅, M} := by
      intro A hAF
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hAne : A.Nonempty
      · right
        have hAsub : A ⊆ M := by
          rw [hMU]
          exact Finset.subset_biUnion_of_mem id hAF
        have hcardle : M.card ≤ A.card := hMmin A (Finset.mem_filter.2 ⟨hAF, hAne⟩)
        exact Finset.eq_of_subset_of_card_le hAsub hcardle
      · left
        exact Finset.not_nonempty_iff_eq_empty.1 hAne
    have hle2 : F.card ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    omega
  · refine ⟨x, ?_⟩
    have hpair : ({M, U} : Finset (Finset α)) ⊆ F.filter (fun A => x ∈ A) := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hMF, hxM⟩
      · exact Finset.mem_filter.2 ⟨hU_mem, hxU⟩
    have h2 : 2 ≤ elemFreq F x := by
      unfold elemFreq
      calc 2 = ({M, U} : Finset (Finset α)).card := (Finset.card_pair hMU).symm
        _ ≤ (F.filter (fun A => x ∈ A)).card := Finset.card_le_card hpair
    omega

/-- Exact complement duality between union-closed and intersection-closed families of
subsets of a universe `U : Finset α`, with exact frequency complementarity. -/
theorem unionClosed_iff_complement_interClosed (U : Finset α) (F : Finset (Finset α))
    (hsub : ∀ A ∈ F, A ⊆ U) :
    let F' := F.image (fun A => U \ A)
    (IsUnionClosed F ↔ IsIntersectionClosed F') ∧
    F'.card = F.card ∧
    (∀ x ∈ U, elemFreq F' x + elemFreq F x = F.card) := by
  dsimp only
  let comp : Finset α → Finset α := fun A => U \ A
  have hinj : Set.InjOn comp (F : Set (Finset α)) := by
    intro A hA B hB heq
    have hAU := hsub A hA
    have hBU := hsub B hB
    have h1 : U \ (U \ A) = A := Finset.sdiff_sdiff_eq_self hAU
    have h2 : U \ (U \ B) = B := Finset.sdiff_sdiff_eq_self hBU
    rw [← h1, ← h2]
    exact congrArg (fun S => U \ S) heq
  have hcard : (F.image comp).card = F.card := Finset.card_image_of_injOn hinj
  refine ⟨?_, hcard, ?_⟩
  · constructor
    · intro huc A' hA' B' hB'
      rcases Finset.mem_image.1 hA' with ⟨A, hAF, rfl⟩
      rcases Finset.mem_image.1 hB' with ⟨B, hBF, rfl⟩
      rw [Finset.mem_image]
      refine ⟨A ∪ B, huc A hAF B hBF, ?_⟩
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    · intro hic A hAF B hBF
      have hA' : comp A ∈ F.image comp := Finset.mem_image_of_mem comp hAF
      have hB' : comp B ∈ F.image comp := Finset.mem_image_of_mem comp hBF
      have hAB' := hic (comp A) hA' (comp B) hB'
      rcases Finset.mem_image.1 hAB' with ⟨C, hCF, hCeq⟩
      have hABeq : C = A ∪ B := by
        have hCU := hsub C hCF
        have hABU : A ∪ B ⊆ U := Finset.union_subset (hsub A hAF) (hsub B hBF)
        have h1 : U \ (U \ C) = C := Finset.sdiff_sdiff_eq_self hCU
        have h2 : U \ (U \ (A ∪ B)) = A ∪ B := Finset.sdiff_sdiff_eq_self hABU
        have h3 : U \ C = U \ (A ∪ B) := by
          rw [hCeq]
          ext z
          simp only [comp, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          tauto
        rw [← h1, h3, h2]
      rwa [← hABeq]
  · intro x hxU
    have hfilt : (F.image comp).filter (fun B => x ∈ B) =
        (F.filter (fun A => x ∉ A)).image comp := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_image, comp]
      constructor
      · rintro ⟨⟨A, hAF, rfl⟩, hx⟩
        refine ⟨A, ⟨hAF, (Finset.mem_sdiff.1 hx).2⟩, rfl⟩
      · rintro ⟨A, ⟨hAF, hxA⟩, rfl⟩
        exact ⟨⟨A, hAF, rfl⟩, Finset.mem_sdiff.2 ⟨hxU, hxA⟩⟩
    have hinj' : Set.InjOn comp ((F.filter (fun A => x ∉ A)) : Set (Finset α)) :=
      hinj.mono (by intro A hA; exact (Finset.mem_filter.1 hA).1)
    unfold elemFreq
    rw [hfilt, Finset.card_image_of_injOn hinj']
    have hpart := card_eq_freq_add_notMem F x
    unfold elemFreq at hpart
    omega

/-- Disjoint union-product closure: if `F₁` and `F₂` are union-closed families supported on
disjoint ground sets `U₁` and `U₂`, and `F₁` satisfies Frankl's `1/2` bound (with `F₂` nonempty),
then their pairwise union product `{A ∪ B | A ∈ F₁, B ∈ F₂}` is union-closed and satisfies
Frankl's `1/2` bound. -/
theorem frankl_disjoint_union_product {F₁ F₂ : Finset (Finset α)} {U₁ U₂ : Finset α}
    (hdisj : Disjoint U₁ U₂)
    (hsub₁ : ∀ A ∈ F₁, A ⊆ U₁) (hsub₂ : ∀ B ∈ F₂, B ⊆ U₂)
    (huc₁ : IsUnionClosed F₁) (huc₂ : IsUnionClosed F₂)
    (hF₂ : F₂.Nonempty) (hfr₁ : SatisfiesFrankl F₁) :
    let P := (F₁ ×ˢ F₂).image (fun p => p.1 ∪ p.2)
    IsUnionClosed P ∧ SatisfiesFrankl P := by
  dsimp only
  let join : Finset α × Finset α → Finset α := fun p => p.1 ∪ p.2
  let prod := F₁ ×ˢ F₂
  have hinj : Set.InjOn join (prod : Set (Finset α × Finset α)) := by
    rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
    rcases Finset.mem_product.1 (Finset.mem_coe.1 h1) with ⟨hA₁, hB₁⟩
    rcases Finset.mem_product.1 (Finset.mem_coe.1 h2) with ⟨hA₂, hB₂⟩
    dsimp only [join] at heq
    have hAeq : A₁ = A₂ := by
      ext z
      have hmem : z ∈ A₁ ∪ B₁ ↔ z ∈ A₂ ∪ B₂ := by rw [heq]
      constructor
      · intro hz
        have hzU₁ : z ∈ U₁ := hsub₁ A₁ hA₁ hz
        have hznotB₂ : z ∉ B₂ := fun h =>
          Finset.disjoint_left.1 hdisj hzU₁ (hsub₂ B₂ hB₂ h)
        rcases Finset.mem_union.1 (hmem.1 (Finset.mem_union_left B₁ hz)) with h | h
        · exact h
        · exact absurd h hznotB₂
      · intro hz
        have hzU₁ : z ∈ U₁ := hsub₁ A₂ hA₂ hz
        have hznotB₁ : z ∉ B₁ := fun h =>
          Finset.disjoint_left.1 hdisj hzU₁ (hsub₂ B₁ hB₁ h)
        rcases Finset.mem_union.1 (hmem.2 (Finset.mem_union_left B₂ hz)) with h | h
        · exact h
        · exact absurd h hznotB₁
    have hBeq : B₁ = B₂ := by
      ext z
      have hmem : z ∈ A₁ ∪ B₁ ↔ z ∈ A₂ ∪ B₂ := by rw [heq]
      constructor
      · intro hz
        have hzU₂ : z ∈ U₂ := hsub₂ B₁ hB₁ hz
        have hznotA₂ : z ∉ A₂ := fun h =>
          Finset.disjoint_right.1 hdisj hzU₂ (hsub₁ A₂ hA₂ h)
        rcases Finset.mem_union.1 (hmem.1 (Finset.mem_union_right A₁ hz)) with h | h
        · exact absurd h hznotA₂
        · exact h
      · intro hz
        have hzU₂ : z ∈ U₂ := hsub₂ B₂ hB₂ hz
        have hznotA₁ : z ∉ A₁ := fun h =>
          Finset.disjoint_right.1 hdisj hzU₂ (hsub₁ A₁ hA₁ h)
        rcases Finset.mem_union.1 (hmem.2 (Finset.mem_union_right A₂ hz)) with h | h
        · exact absurd h hznotA₁
        · exact h
    exact Prod.ext hAeq hBeq
  constructor
  · intro X hX Y hY
    rcases Finset.mem_image.1 hX with ⟨⟨A₁, B₁⟩, h1, rfl⟩
    rcases Finset.mem_image.1 hY with ⟨⟨A₂, B₂⟩, h2, rfl⟩
    rcases Finset.mem_product.1 h1 with ⟨hA₁, hB₁⟩
    rcases Finset.mem_product.1 h2 with ⟨hA₂, hB₂⟩
    rw [Finset.mem_image]
    refine ⟨(A₁ ∪ A₂, B₁ ∪ B₂),
      Finset.mem_product.2 ⟨huc₁ A₁ hA₁ A₂ hA₂, huc₂ B₁ hB₁ B₂ hB₂⟩, ?_⟩
    dsimp only [join]
    ext z
    simp only [Finset.mem_union]
    tauto
  · rcases hfr₁ with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hPcard : ((F₁ ×ˢ F₂).image join).card = F₁.card * F₂.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    let prodx := (F₁.filter (fun A => x ∈ A)) ×ˢ F₂
    have hsub_x : prodx.image join ⊆
        (prod.image join).filter (fun S => x ∈ S) := by
      intro S hS
      rcases Finset.mem_image.1 hS with ⟨⟨A, B⟩, hAB, rfl⟩
      rcases Finset.mem_product.1 hAB with ⟨hAx, hB⟩
      rcases Finset.mem_filter.1 hAx with ⟨hA, hxA⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem join (Finset.mem_product.2 ⟨hA, hB⟩),
        Finset.mem_union_left B hxA⟩
    have hinj_x : Set.InjOn join (prodx : Set (Finset α × Finset α)) :=
      hinj.mono (by
        rintro ⟨A, B⟩ hAB
        rcases Finset.mem_product.1 (Finset.mem_coe.1 hAB) with ⟨hAx, hB⟩
        exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(Finset.mem_filter.1 hAx).1, hB⟩))
    have hfreq : elemFreq F₁ x * F₂.card ≤ elemFreq (prod.image join) x := by
      unfold elemFreq
      calc (F₁.filter (fun A => x ∈ A)).card * F₂.card
          = prodx.card := (Finset.card_product _ _).symm
        _ = (prodx.image join).card := (Finset.card_image_of_injOn hinj_x).symm
        _ ≤ ((prod.image join).filter (fun S => x ∈ S)).card :=
            Finset.card_le_card hsub_x
    have _ := hF₂
    rw [hPcard]
    calc F₁.card * F₂.card ≤ (2 * elemFreq F₁ x) * F₂.card := Nat.mul_le_mul_right _ hx
      _ = 2 * (elemFreq F₁ x * F₂.card) := by ring
      _ ≤ 2 * elemFreq ((F₁ ×ˢ F₂).image join) x := Nat.mul_le_mul_left 2 hfreq

/-- Sharpness of Frankl's `1 / 2` constant: for every finite ground set `U`, `U.powerset`
is union-closed and every element `x ∈ U` achieves exact equality
`2 * elemFreq U.powerset x = U.powerset.card`. -/
theorem frankl_powerset_sharpness (U : Finset α) :
    IsUnionClosed U.powerset ∧
    ∀ x ∈ U, 2 * elemFreq U.powerset x = U.powerset.card := by
  constructor
  · intro A hA B hB
    exact Finset.mem_powerset.2 (Finset.union_subset (Finset.mem_powerset.1 hA)
      (Finset.mem_powerset.1 hB))
  · intro x hxU
    let F0 := U.powerset.filter (fun A => x ∉ A)
    let F1 := U.powerset.filter (fun A => x ∈ A)
    have hbij : F0.image (fun A => insert x A) = F1 := by
      ext B
      simp only [F0, F1, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨A, ⟨hAU, hxA⟩, rfl⟩
        exact ⟨Finset.insert_subset hxU hAU, Finset.mem_insert_self x A⟩
      · rintro ⟨hBU, hxB⟩
        refine ⟨B.erase x, ⟨le_trans (Finset.erase_subset x B) hBU, Finset.notMem_erase x B⟩,
          Finset.insert_erase hxB⟩
    have hinj : Set.InjOn (fun A => insert x A) (F0 : Set (Finset α)) := by
      intro A hA B hB heq
      dsimp only at heq
      have hxA : x ∉ A := (Finset.mem_filter.1 hA).2
      have hxB : x ∉ B := (Finset.mem_filter.1 hB).2
      have h1 : (insert x A).erase x = A := Finset.erase_insert hxA
      have h2 : (insert x B).erase x = B := Finset.erase_insert hxB
      rw [← h1, ← h2, heq]
    have heq_card : F0.card = F1.card := by
      rw [← hbij, Finset.card_image_of_injOn hinj]
    have hpart := card_eq_freq_add_notMem U.powerset x
    have hF0 : F0.card = (U.powerset.filter (fun A => x ∉ A)).card := rfl
    have hF1 : F1.card = elemFreq U.powerset x := rfl
    omega

#print axioms frankl_of_singleton
#print axioms frankl_of_pair_sum
#print axioms frankl_of_card_le_four
#print axioms unionClosed_iff_complement_interClosed
#print axioms frankl_disjoint_union_product
#print axioms frankl_powerset_sharpness

end Wave18OpenCode.FranklUnionClosedStructuralBounds
