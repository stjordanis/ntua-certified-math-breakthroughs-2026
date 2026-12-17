import OMAStatements.S_oeis_a383047
import Mathlib

namespace OMA.R_oeis_a383047_R1

private lemma eq_twelve_of_cube_eq {d : ℕ} (X : OMA.S_oeis_a383047.quadraticField d)
    (h : X ^ 3 = 12 ^ 3) : X = 12 := by
  apply Subtype.ext
  have hR : (X : ℝ) ^ 3 = (12 : ℝ) ^ 3 := by
    have h1 := congrArg (OMA.S_oeis_a383047.quadraticField d).subtype h
    simpa only [map_pow, map_ofNat, Subfield.coe_subtype] using h1
  have hfac : ((X : ℝ) - 12) * (((X : ℝ) + 6) ^ 2 + 108) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h0 | hpos
  · change (X : ℝ) = ((12 : OMA.S_oeis_a383047.quadraticField d) : ℝ)
    rw [show ((12 : OMA.S_oeis_a383047.quadraticField d) : ℝ) = (12 : ℝ) from
      map_ofNat (OMA.S_oeis_a383047.quadraticField d).subtype 12]
    linarith
  · exfalso
    nlinarith [sq_nonneg ((X : ℝ) + 6)]

/-- Exact birational Weierstrass equivalence over `ℚ(√d)`: nontrivial projective points on the
Fermat cubic `x^3 + y^3 = z^3` correspond to non-torsion affine points on `Y^2 = X^3 - 432`
with `X ≠ 12`. -/
theorem hasSolution_iff_weierstrass (d : ℕ) :
    OMA.S_oeis_a383047.HasSolution d ↔
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12 := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    have hxy : x + y ≠ 0 := by
      intro h0
      have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
      rw [hyx] at heq
      have hz3 : z ^ 3 = 0 := by linear_combination -heq
      exact hz (eq_zero_of_pow_eq_zero hz3)
    refine ⟨12 * z / (x + y), 36 * (x - y) / (x + y), ?_, ?_⟩
    · field_simp [hxy]
      linear_combination 1728 * heq
    · intro h12
      have hzxy : 12 * z = 12 * (x + y) := by
        have h := (div_eq_iff hxy).mp h12
        simpa [mul_comm] using h
      have h12ne : (12 : OMA.S_oeis_a383047.quadraticField d) ≠ 0 := by norm_num
      have hz_eq : z = x + y := mul_left_cancel₀ h12ne hzxy
      rw [hz_eq] at heq
      have hprod : (3 : OMA.S_oeis_a383047.quadraticField d) * x * y * (x + y) = 0 := by
        linear_combination -heq
      have h3ne : (3 : OMA.S_oeis_a383047.quadraticField d) ≠ 0 := by norm_num
      rcases mul_eq_zero.mp hprod with h3xy | hxy0
      · rcases mul_eq_zero.mp h3xy with h3x | hy0
        · rcases mul_eq_zero.mp h3x with h3 | hx0
          · exact h3ne h3
          · exact hx hx0
        · exact hy hy0
      · exact hxy hxy0
  · rintro ⟨X, Y, hcurve, hX12⟩
    refine ⟨36 + Y, 36 - Y, 6 * X, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hY : Y = -36 := by linear_combination h0
      have hX3 : X ^ 3 = 12 ^ 3 := by
        rw [hY] at hcurve
        linear_combination -hcurve
      exact hX12 (eq_twelve_of_cube_eq X hX3)
    · intro h0
      have hY : Y = 36 := by linear_combination -h0
      have hX3 : X ^ 3 = 12 ^ 3 := by
        rw [hY] at hcurve
        linear_combination -hcurve
      exact hX12 (eq_twelve_of_cube_eq X hX3)
    · intro h0
      have h6ne : (6 : OMA.S_oeis_a383047.quadraticField d) ≠ 0 := by norm_num
      have hX0 : X = 0 := (mul_eq_zero.mp h0).resolve_left h6ne
      rw [hX0] at hcurve
      have hR : (Y : ℝ) ^ 2 = -432 := by
        rw [zero_pow (by norm_num : 3 ≠ 0), zero_sub] at hcurve
        have h1 := congrArg (OMA.S_oeis_a383047.quadraticField d).subtype hcurve
        simpa only [map_pow, map_neg, map_ofNat, Subfield.coe_subtype] using h1
      nlinarith [sq_nonneg (Y : ℝ)]
    · linear_combination 216 * hcurve

private lemma quadraticField_one_eq_bot :
    OMA.S_oeis_a383047.quadraticField 1 = ⊥ := by
  unfold OMA.S_oeis_a383047.quadraticField
  rw [Nat.cast_one, Real.sqrt_one, le_antisymm_iff]
  refine ⟨Subfield.closure_le.mpr ?_, bot_le⟩
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx]
  exact one_mem ⊥

/-- Base case `d = 1`: `x^3 + y^3 = z^3` has no nontrivial solution in `ℚ(√1) = ℚ` by
Fermat's Last Theorem for exponent 3. -/
theorem not_hasSolution_one : ¬ OMA.S_oeis_a383047.HasSolution 1 := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  have hmem : ∀ u : OMA.S_oeis_a383047.quadraticField 1, ∃ q : ℚ, (q : ℝ) = (u : ℝ) := by
    intro u
    have hu : (u : ℝ) ∈ (⊥ : Subfield ℝ) := by
      rw [← quadraticField_one_eq_bot]
      exact u.2
    have hrange : (u : ℝ) ∈ (Rat.castHom ℝ).fieldRange :=
      (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hu
    rcases hrange with ⟨q, hq⟩
    exact ⟨q, by simpa using hq⟩
  rcases hmem x with ⟨a, ha⟩
  rcases hmem y with ⟨b, hb⟩
  rcases hmem z with ⟨c, hc⟩
  have hR : (x : ℝ) ^ 3 + (y : ℝ) ^ 3 = (z : ℝ) ^ 3 := by
    have := congrArg (fun u : OMA.S_oeis_a383047.quadraticField 1 => (u : ℝ)) heq
    simpa using this
  have hQ : a ^ 3 + b ^ 3 = c ^ 3 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [ha, hb, hc]
    exact hR
  have ha0 : a ≠ 0 := by
    intro h0
    apply hx
    apply Subtype.ext
    rw [← ha, h0]
    simp
  have hb0 : b ≠ 0 := by
    intro h0
    apply hy
    apply Subtype.ext
    rw [← hb, h0]
    simp
  have hc0 : c ≠ 0 := by
    intro h0
    apply hz
    apply Subtype.ext
    rw [← hc, h0]
    simp
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b c ha0 hb0 hc0 hQ

/-- Base case `d = 1`: the two ternary representation counts disagree (`4 ≠ 2`). -/
theorem not_countsAgree_one : ¬ OMA.S_oeis_a383047.CountsAgree 1 := by
  unfold OMA.S_oeis_a383047.CountsAgree OMA.S_oeis_a383047.representations
  have h3 : ¬ (3 ∣ 1) := by decide
  rw [if_neg h3]
  have hs1 :
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + 7 * v.2.2 ^ 2 + v.1 * v.2.2 = (1 : ℕ)} =
        {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Nat.cast_one]
    constructor
    · intro h
      have hsq : (2 * x + z) ^ 2 + 4 * y ^ 2 + 27 * z ^ 2 = 4 := by linarith
      have hz0 : z = 0 := by nlinarith [sq_nonneg (2 * x + z), sq_nonneg y]
      subst hz0
      have hxy : x ^ 2 + y ^ 2 = 1 := by linarith
      have hx_le : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      have hx_b : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hx_cases : x = 1 ∨ x = 0 ∨ x = -1 := by omega
      rcases hx_cases with rfl | rfl | rfl
      · left; exact ⟨rfl, by nlinarith, rfl⟩
      · have hy_b : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        have hy_ne : y ≠ 0 := by intro h0; subst h0; norm_num at hxy
        have hy_cases : y = 1 ∨ y = -1 := by omega
        rcases hy_cases with rfl | rfl
        · right; right; left; exact ⟨rfl, rfl, rfl⟩
        · right; right; right; exact ⟨rfl, rfl, rfl⟩
      · right; left; exact ⟨rfl, by nlinarith, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  have hs2 :
      {v : ℤ × ℤ × ℤ |
          v.1 ^ 2 + 2 * v.2.1 ^ 2 + 4 * v.2.2 ^ 2 + v.1 * v.2.1 + v.2.1 * v.2.2 = (1 : ℕ)} =
        {(1, 0, 0), (-1, 0, 0)} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Nat.cast_one]
    constructor
    · intro h
      have hsq : 2 * (2 * x + y) ^ 2 + 13 * y ^ 2 + (y + 4 * z) ^ 2 + 16 * z ^ 2 = 8 := by
        linarith
      have hy0 : y = 0 := by
        nlinarith [sq_nonneg (2 * x + y), sq_nonneg (y + 4 * z), sq_nonneg z]
      have hz0 : z = 0 := by
        nlinarith [sq_nonneg (2 * x + y), sq_nonneg (y + 4 * z), sq_nonneg y]
      subst hy0; subst hz0
      have hx_b : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hx_ne : x ≠ 0 := by intro h0; subst h0; norm_num at h
      have hx_cases : x = 1 ∨ x = -1 := by omega
      rcases hx_cases with rfl | rfl
      · left; exact ⟨rfl, rfl, rfl⟩
      · right; exact ⟨rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  rw [hs1, hs2]
  have hc1 : Set.ncard ({(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)} : Set (ℤ × ℤ × ℤ)) = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_singleton]
  have hc2 : Set.ncard ({(1, 0, 0), (-1, 0, 0)} : Set (ℤ × ℤ × ℤ)) = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp) (by simp), Set.ncard_singleton]
  rw [hc1, hc2]
  norm_num

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → Squarefree d →
    (∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12) →
      OMA.S_oeis_a383047.CountsAgree d

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → Squarefree d →
    OMA.S_oeis_a383047.CountsAgree d →
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383047.main := by
  intro h1 h2 d hdpos hsqf
  by_cases hd1 : d = 1
  · subst hd1
    exact iff_of_false not_hasSolution_one not_countsAgree_one
  · have hd2 : 2 ≤ d := by omega
    rw [hasSolution_iff_weierstrass d]
    exact ⟨h1 d hd2 hsqf, h2 d hd2 hsqf⟩

end OMA.R_oeis_a383047_R1
