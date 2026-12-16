/-
Wave-18F OpenCode Pure-Math Discovery — Module #136
Conjecture: Wills–Cusick Lonely Runner Conjecture (1967/1973; open for k ≥ 8 runners).
Epistemic Tier: Tier 2 (Certified Structural Lemmas & Universal Infinite Families).
Drafted with OpenCode Go (`opencode-go/claude-haiku-5-5`) and verified by Lean 4.33.1.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Wave18OpenCode.LonelyRunnerStructuralBounds

/-- Distance from a real number `x` to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (⌊x + 1 / 2⌋ : ℝ)|

/-- `t` is a lonely time for `k` runners of integer speeds `v` if every runner has
distance at least `1 / (k + 1)` from the origin on the unit circle `ℝ / ℤ`. -/
def IsLonelyAt {k : ℕ} (v : Fin k → ℕ) (t : ℝ) : Prop :=
  ∀ i : Fin k, (1 : ℝ) / ((k : ℝ) + 1) ≤ distToInt (t * (v i : ℝ))

/-- Speed vector `v` satisfies the Lonely Runner bound `1 / (k + 1)`. -/
def SatisfiesLonelyRunner {k : ℕ} (v : Fin k → ℕ) : Prop :=
  ∃ t : ℝ, IsLonelyAt v t

theorem distToInt_le_abs (x : ℝ) (z : ℤ) : distToInt x ≤ |x - z| := by
  unfold distToInt
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hd : |x - (⌊x + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_trichotomy z ⌊x + 1 / 2⌋ with h | h | h
  · have h3 : z + 1 ≤ ⌊x + 1 / 2⌋ := by omega
    have h4 : (z : ℝ) + 1 ≤ (⌊x + 1 / 2⌋ : ℝ) := by exact_mod_cast h3
    have h5 := le_abs_self (x - (z : ℝ))
    linarith
  · rw [h]
  · have h3 : ⌊x + 1 / 2⌋ + 1 ≤ z := by omega
    have h4 : (⌊x + 1 / 2⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast h3
    have h5 := le_abs_self ((z : ℝ) - x)
    have h6 : |x - (z : ℝ)| = |(z : ℝ) - x| := abs_sub_comm _ _
    linarith

theorem distToInt_ge_iff (x δ : ℝ) : δ ≤ distToInt x ↔ ∀ z : ℤ, δ ≤ |x - z| := by
  constructor
  · intro h z
    exact le_trans h (distToInt_le_abs x z)
  · intro h
    exact h ⌊x + 1 / 2⌋

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

theorem distToInt_add_int (x : ℝ) (n : ℤ) : distToInt (x + n) = distToInt x := by
  unfold distToInt
  rw [show x + (n : ℝ) + 1 / 2 = (x + 1 / 2) + n by ring, Int.floor_add_intCast]
  congr 1
  push_cast
  ring

theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  have h1 : ∀ y : ℝ, distToInt (-y) ≤ distToInt y := by
    intro y
    have h := distToInt_le_abs (-y) (-⌊y + 1 / 2⌋)
    have e : -y - ((-⌊y + 1 / 2⌋ : ℤ) : ℝ) = -(y - (⌊y + 1 / 2⌋ : ℝ)) := by
      push_cast
      ring
    rw [e, abs_neg] at h
    exact h
  have h2 := h1 (-x)
  rw [neg_neg] at h2
  exact le_antisymm (h1 x) h2

theorem distToInt_ge_of_mem_Icc {x δ : ℝ} {n : ℤ}
    (hlo : (n : ℝ) + δ ≤ x) (hhi : x ≤ (n : ℝ) + 1 - δ) : δ ≤ distToInt x := by
  rw [distToInt_ge_iff]
  intro z
  rcases le_or_gt z n with h | h
  · have hz : (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have habs : x - (z : ℝ) ≤ |x - (z : ℝ)| := le_abs_self _
    linarith
  · have h' : n + 1 ≤ z := by omega
    have hz : (n : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast h'
    have habs : (z : ℝ) - x ≤ |x - (z : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith

theorem distToInt_half : (1 / 2 : ℝ) ≤ distToInt (1 / 2) :=
  distToInt_ge_of_mem_Icc (n := 0) (by norm_num) (by norm_num)

theorem lonely_runner_one (v : Fin 1 → ℕ) (hv : 0 < v 0) :
    IsLonelyAt v (1 / (2 * (v 0 : ℝ))) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have hr : (v 0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have e : 1 / (2 * (v 0 : ℝ)) * (v 0 : ℝ) = 1 / 2 := by field_simp
  rw [e]
  have e2 : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 := by norm_num
  rw [e2]
  exact distToInt_half

theorem lonely_runner_one_sat (v : Fin 1 → ℕ) (hv : 0 < v 0) :
    SatisfiesLonelyRunner v :=
  ⟨_, lonely_runner_one v hv⟩

/-- Any closed interval `[u, w]` of length at least `2 / 3` contains a point at distance
at least `1 / 3` from every integer. -/
theorem exists_mem_Icc_distToInt_ge_third {u w : ℝ} (hlen : 2 / 3 ≤ w - u) :
    ∃ x ∈ Set.Icc u w, (1 : ℝ) / 3 ≤ distToInt x := by
  set n : ℤ := ⌊u⌋
  have h1 : (n : ℝ) ≤ u := Int.floor_le u
  have h2 : u < (n : ℝ) + 1 := Int.lt_floor_add_one u
  by_cases hc1 : u ≤ (n : ℝ) + 1 / 3
  · refine ⟨(n : ℝ) + 1 / 3, ⟨hc1, by linarith⟩, ?_⟩
    exact distToInt_ge_of_mem_Icc (n := n) (by linarith) (by linarith)
  · push Not at hc1
    by_cases hc2 : u ≤ (n : ℝ) + 2 / 3
    · refine ⟨u, ⟨le_rfl, by linarith⟩, ?_⟩
      exact distToInt_ge_of_mem_Icc (n := n) (by linarith) (by linarith)
    · push Not at hc2
      refine ⟨(n : ℝ) + 1 + 1 / 3, ⟨by linarith, by linarith⟩, ?_⟩
      refine distToInt_ge_of_mem_Icc (n := n + 1) ?_ ?_ <;> (push_cast; linarith)

/-- Exact Lonely Runner theorem for `k = 2` distinct positive integer speeds. -/
theorem lonely_runner_two (v : Fin 2 → ℕ) (h0 : 0 < v 0) (h1 : 0 < v 1) (hne : v 0 ≠ v 1) :
    SatisfiesLonelyRunner v := by
  suffices hord : ∀ a b : ℕ, 0 < a → a < b →
      ∃ t : ℝ, (1 : ℝ) / 3 ≤ distToInt (t * (a : ℝ)) ∧ (1 : ℝ) / 3 ≤ distToInt (t * (b : ℝ)) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, ha, hb⟩ := hord (v 0) (v 1) h0 hlt
      refine ⟨t, fun i => ?_⟩
      have e : (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) = 1 / 3 := by norm_num
      rw [e]
      fin_cases i
      · exact ha
      · exact hb
    · obtain ⟨t, hb, ha⟩ := hord (v 1) (v 0) h1 hgt
      refine ⟨t, fun i => ?_⟩
      have e : (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) = 1 / 3 := by norm_num
      rw [e]
      fin_cases i
      · exact ha
      · exact hb
  intro a b ha hab
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  by_cases h2 : b < 2 * a
  · have h2R : (b : ℝ) < 2 * (a : ℝ) := by exact_mod_cast h2
    refine ⟨1 / ((a : ℝ) + (b : ℝ)), ?_, ?_⟩
    · have hsum : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by linarith
      have hlo : (1 : ℝ) / 3 ≤ 1 / ((a : ℝ) + (b : ℝ)) * (a : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hsum]
        linarith
      have hhi : 1 / ((a : ℝ) + (b : ℝ)) * (a : ℝ) ≤ 2 / 3 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hsum]
        linarith
      exact distToInt_ge_of_mem_Icc (n := 0) (by linarith) (by linarith)
    · have hsum : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by linarith
      have hlo : (1 : ℝ) / 3 ≤ 1 / ((a : ℝ) + (b : ℝ)) * (b : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hsum]
        linarith
      have hhi : 1 / ((a : ℝ) + (b : ℝ)) * (b : ℝ) ≤ 2 / 3 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hsum]
        linarith
      exact distToInt_ge_of_mem_Icc (n := 0) (by linarith) (by linarith)
  · push Not at h2
    have h2R : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
    have hlen : 2 / 3 ≤ 2 * (b : ℝ) / (3 * (a : ℝ)) - (b : ℝ) / (3 * (a : ℝ)) := by
      have h3a : (0 : ℝ) < 3 * (a : ℝ) := by linarith
      have hsub : 2 * (b : ℝ) / (3 * (a : ℝ)) - (b : ℝ) / (3 * (a : ℝ)) =
          (b : ℝ) / (3 * (a : ℝ)) := by ring
      rw [hsub, le_div_iff₀ h3a]
      linarith
    obtain ⟨x, ⟨hxlo, hxhi⟩, hxdist⟩ := exists_mem_Icc_distToInt_ge_third hlen
    refine ⟨x / (b : ℝ), ?_, ?_⟩
    · have h3a : (0 : ℝ) < 3 * (a : ℝ) := by linarith
      have hlo : (1 : ℝ) / 3 ≤ x / (b : ℝ) * (a : ℝ) := by
        have h1 : (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) / (b : ℝ) = 1 / 3 := by field_simp
        have h2' : (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) / (b : ℝ) ≤ x * (a : ℝ) / (b : ℝ) := by
          gcongr
        linarith [show x / (b : ℝ) * (a : ℝ) = x * (a : ℝ) / (b : ℝ) by ring]
      have hhi : x / (b : ℝ) * (a : ℝ) ≤ 2 / 3 := by
        have h1 : 2 * (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) / (b : ℝ) = 2 / 3 := by field_simp
        have h2' : x * (a : ℝ) / (b : ℝ) ≤ 2 * (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) / (b : ℝ) := by
          gcongr
        linarith [show x / (b : ℝ) * (a : ℝ) = x * (a : ℝ) / (b : ℝ) by ring]
      exact distToInt_ge_of_mem_Icc (n := 0) (by linarith) (by linarith)
    · have e : x / (b : ℝ) * (b : ℝ) = x := by field_simp
      rw [e]
      exact hxdist

theorem lonely_runner_scaling_invariance {k : ℕ} (v : Fin k → ℕ) (c : ℕ) (hc : 0 < c) :
    SatisfiesLonelyRunner v ↔ SatisfiesLonelyRunner (fun i => c * v i) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold SatisfiesLonelyRunner IsLonelyAt
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t / c, fun i => ?_⟩
    have h := ht i
    dsimp only
    have e : t / (c : ℝ) * ((c * v i : ℕ) : ℝ) = t * (v i : ℝ) := by
      push_cast
      field_simp
    rw [e]
    exact h
  · rintro ⟨t, ht⟩
    refine ⟨t * c, fun i => ?_⟩
    have h := ht i
    dsimp only at h
    have e : t * (c : ℝ) * (v i : ℝ) = t * ((c * v i : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    exact h

/-- Any closed interval `[u, w]` of length at least `4 / 3` contains a full translated
subinterval `[m + 1 / 3, m + 2 / 3]` on which `distToInt ≥ 1 / 3` everywhere. -/
theorem exists_subinterval_distToInt_ge_third {u w : ℝ} (hlen : 4 / 3 ≤ w - u) :
    ∃ m : ℤ, u ≤ (m : ℝ) + 1 / 3 ∧ (m : ℝ) + 2 / 3 ≤ w := by
  set n : ℤ := ⌊u⌋
  have h1 : (n : ℝ) ≤ u := Int.floor_le u
  have h2 : u < (n : ℝ) + 1 := Int.lt_floor_add_one u
  by_cases hc : u ≤ (n : ℝ) + 1 / 3
  · exact ⟨n, hc, by linarith⟩
  · push Not at hc
    refine ⟨n + 1, ?_, ?_⟩ <;> (push_cast; linarith)

/-- Universal infinite-family theorem (all `k : ℕ`): any `4`-lacunary positive speed
sequence (`4 * v i ≤ v (i + 1)`) admits a time `t` keeping EVERY runner at distance
`≥ 1 / 3` from `0` on `ℝ / ℤ`. -/
theorem lonely_runner_four_lacunary_third :
    ∀ (k : ℕ) (v : Fin k → ℕ),
      (∀ i : Fin k, 0 < v i) →
      (∀ (i : ℕ) (hi : i + 1 < k), 4 * v ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ v ⟨i + 1, hi⟩) →
      ∃ t : ℝ, ∀ i : Fin k, (1 : ℝ) / 3 ≤ distToInt (t * (v i : ℝ)) := by
  suffices hnest : ∀ (k : ℕ) (v : Fin k → ℕ),
      (∀ i : Fin k, 0 < v i) →
      (∀ (i : ℕ) (hi : i + 1 < k), 4 * v ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ v ⟨i + 1, hi⟩) →
      ∃ a b : ℝ, a ≤ b ∧
        (∀ hk : 0 < k, 1 / (3 * (v ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ)) ≤ b - a) ∧
        (∀ t ∈ Set.Icc a b, ∀ i : Fin k, (1 : ℝ) / 3 ≤ distToInt (t * (v i : ℝ))) by
    intro k v hpos hlac
    obtain ⟨a, b, hab, _, hdist⟩ := hnest k v hpos hlac
    exact ⟨a, hdist a ⟨le_rfl, hab⟩⟩
  intro k
  induction k with
  | zero =>
    intro v _ _
    exact ⟨0, 1, by norm_num, fun hk => absurd hk (Nat.not_lt_zero _), fun _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    intro v hpos hlac
    by_cases hk0 : k = 0
    · subst hk0
      have hv0 : (0 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hpos 0
      refine ⟨1 / (3 * (v 0 : ℝ)), 2 / (3 * (v 0 : ℝ)), ?_, ?_, ?_⟩
      · have h3 : (0 : ℝ) < 3 * (v 0 : ℝ) := by linarith
        exact div_le_div_of_nonneg_right (by norm_num) h3.le
      · intro _
        change 1 / (3 * (v 0 : ℝ)) ≤ 2 / (3 * (v 0 : ℝ)) - 1 / (3 * (v 0 : ℝ))
        ring_nf
        exact le_rfl
      · intro t ⟨htlo, hthi⟩ i
        have hi : i = 0 := by
          ext
          have := i.isLt
          omega
        subst hi
        have hlo : (1 : ℝ) / 3 ≤ t * (v 0 : ℝ) := by
          have h1 : 1 / (3 * (v 0 : ℝ)) * (v 0 : ℝ) = 1 / 3 := by field_simp
          have h2 : 1 / (3 * (v 0 : ℝ)) * (v 0 : ℝ) ≤ t * (v 0 : ℝ) := by gcongr
          linarith
        have hhi : t * (v 0 : ℝ) ≤ 2 / 3 := by
          have h1 : 2 / (3 * (v 0 : ℝ)) * (v 0 : ℝ) = 2 / 3 := by field_simp
          have h2 : t * (v 0 : ℝ) ≤ 2 / (3 * (v 0 : ℝ)) * (v 0 : ℝ) := by gcongr
          linarith
        exact distToInt_ge_of_mem_Icc (n := 0) (by linarith) (by linarith)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let v' : Fin k → ℕ := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hpos' : ∀ i : Fin k, 0 < v' i := fun i => hpos ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have hlac' : ∀ (i : ℕ) (hi : i + 1 < k),
          4 * v' ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ v' ⟨i + 1, hi⟩ :=
        fun i hi => hlac i (Nat.lt_succ_of_lt hi)
      obtain ⟨a, b, _, hlen, hdist⟩ := ih v' hpos' hlac'
      have hlen' := hlen hkpos
      have hstep : 4 * v ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hkpos Nat.one_pos)⟩ ≤
          v ⟨k, Nat.lt_succ_self k⟩ := by
        have hksub : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
        have h := hlac (k - 1) (by omega)
        convert h using 2
        ext
        exact hksub.symm
      let vp : ℝ := (v ⟨k - 1, Nat.lt_succ_of_lt (Nat.sub_lt hkpos Nat.one_pos)⟩ : ℝ)
      let vl : ℝ := (v ⟨k, Nat.lt_succ_self k⟩ : ℝ)
      have hvprev : (0 : ℝ) < vp := by dsimp only [vp]; exact_mod_cast hpos _
      have hvlast : (0 : ℝ) < vl := by dsimp only [vl]; exact_mod_cast hpos _
      have hstepR : 4 * vp ≤ vl := by dsimp only [vp, vl]; exact_mod_cast hstep
      have hscaled : 4 / 3 ≤ b * vl - a * vl := by
        have h1 : (b - a) * vl ≥ (1 / (3 * vp)) * (4 * vp) := by
          gcongr
        have h2 : (1 / (3 * vp)) * (4 * vp) = 4 / 3 := by
          field_simp
        linarith
      obtain ⟨m, hmlo, hmhi⟩ := exists_subinterval_distToInt_ge_third hscaled
      let a' : ℝ := ((m : ℝ) + 1 / 3) / (v ⟨k, Nat.lt_succ_self k⟩ : ℝ)
      let b' : ℝ := ((m : ℝ) + 2 / 3) / (v ⟨k, Nat.lt_succ_self k⟩ : ℝ)
      refine ⟨a', b', ?_, ?_, ?_⟩
      · exact div_le_div_of_nonneg_right (by linarith) hvlast.le
      · intro _
        change 1 / (3 * (v ⟨k, Nat.lt_succ_self k⟩ : ℝ)) ≤ b' - a'
        dsimp only [a', b']
        have e : ((m : ℝ) + 2 / 3) / (v ⟨k, Nat.lt_succ_self k⟩ : ℝ) -
            ((m : ℝ) + 1 / 3) / (v ⟨k, Nat.lt_succ_self k⟩ : ℝ) =
            1 / (3 * (v ⟨k, Nat.lt_succ_self k⟩ : ℝ)) := by
          field_simp
          ring
        linarith
      · intro t ⟨htlo, hthi⟩ i
        have hta : a ≤ t := by
          have ha' : a ≤ a' := by
            rw [le_div_iff₀ hvlast]
            exact hmlo
          linarith
        have htb : t ≤ b := by
          have hb' : b' ≤ b := by
            rw [div_le_iff₀ hvlast]
            exact hmhi
          linarith
        by_cases hilt : i.1 < k
        · exact hdist t ⟨hta, htb⟩ ⟨i.1, hilt⟩
        · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext (by have := i.isLt; change i.1 = k; omega)
          subst hieq
          have hlo : (m : ℝ) + 1 / 3 ≤ t * (v ⟨k, Nat.lt_succ_self k⟩ : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right htlo hvlast.le
            dsimp only [a'] at h1
            rwa [div_mul_cancel₀ _ hvlast.ne'] at h1
          have hhi : t * (v ⟨k, Nat.lt_succ_self k⟩ : ℝ) ≤ (m : ℝ) + 2 / 3 := by
            have h1 := mul_le_mul_of_nonneg_right hthi hvlast.le
            dsimp only [b'] at h1
            rwa [div_mul_cancel₀ _ hvlast.ne'] at h1
          exact distToInt_ge_of_mem_Icc (n := m) hlo (by linarith)

/-- Universal corollary: every `4`-lacunary speed vector with `k ≥ 2` runners satisfies
the Lonely Runner Conjecture. -/
theorem lonely_runner_four_lacunary {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 0 < v i)
    (hlac : ∀ (i : ℕ) (hi : i + 1 < k), 4 * v ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ v ⟨i + 1, hi⟩) :
    SatisfiesLonelyRunner v := by
  obtain ⟨t, ht⟩ := lonely_runner_four_lacunary_third k v hpos hlac
  refine ⟨t, fun i => le_trans ?_ (ht i)⟩
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (3 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- Sharpness of `1 / (k + 1)` at `k = 2`: speeds `(1, 2)` cannot achieve strict gap `> 1 / 3`. -/
theorem lonely_runner_sharpness_two :
    ¬ ∃ t : ℝ, ∀ i : Fin 2, (1 : ℝ) / 3 < distToInt (t * ((![1, 2] : Fin 2 → ℕ) i : ℝ)) := by
  rintro ⟨t, ht⟩
  have h0 : (1 : ℝ) / 3 < distToInt (t * ((1 : ℕ) : ℝ)) := ht 0
  have h1 : (1 : ℝ) / 3 < distToInt (t * ((2 : ℕ) : ℝ)) := ht 1
  rw [show t * ((1 : ℕ) : ℝ) = t by push_cast; ring] at h0
  rw [show t * ((2 : ℕ) : ℝ) = 2 * t by push_cast; ring] at h1
  have A : ∀ z : ℤ, (1 : ℝ) / 3 < |t - z| := fun z => lt_of_lt_of_le h0 (distToInt_le_abs t z)
  have B : ∀ z : ℤ, (1 : ℝ) / 3 < |2 * t - z| :=
    fun z => lt_of_lt_of_le h1 (distToInt_le_abs (2 * t) z)
  have hf0 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hf1 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have a1 := A ⌊t⌋
  have a2 := A (⌊t⌋ + 1)
  have b1 := B (2 * ⌊t⌋ + 1)
  push_cast at a2 b1
  rcases lt_abs.mp a1 with h | h <;> rcases lt_abs.mp a2 with h' | h' <;>
    rcases lt_abs.mp b1 with h'' | h'' <;> linarith

#print axioms distToInt_ge_iff
#print axioms distToInt_nonneg
#print axioms distToInt_le_half
#print axioms distToInt_add_int
#print axioms distToInt_neg
#print axioms lonely_runner_one
#print axioms lonely_runner_one_sat
#print axioms lonely_runner_two
#print axioms lonely_runner_scaling_invariance
#print axioms lonely_runner_four_lacunary_third
#print axioms lonely_runner_four_lacunary
#print axioms lonely_runner_sharpness_two

end Wave18OpenCode.LonelyRunnerStructuralBounds
